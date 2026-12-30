/-
Euclidean prices: from Strassen spectral points on Euclidean configurations to Anthropic's flat case,
with OpenAI's operations written on Anthropic's tensors. "Anthropic" is anthropics/formal-math, folder `vp-vnp`, commit
11b6c7e. "OpenAI" is openai/math, commit 3344da5.

Part 1 copies definitions and lemmas from `lean/OAI/LinearAlgebra/SpectralBooks/`:
`SiteTensor/SumDef.lean` (pushCoeff, sumCoeff), `Crossing.lean` (IsRestriction), `SiteFlattening.lean`,
`SiteFlatteningOperations.lean`, `SiteFlatteningProduct.lean`, `BlockDiagRank.lean`, `KroneckerRank.lean`.
Statements and proofs are copied. The changes are: namespaces (OAI.… ↦ Ov.Oai); four private lemmas made
public; `[DecidableEq I]` added where OpenAI relies on `Classical`, so that the instances on pi types agree
with Anthropic's tensors (the values are the same); the factor matrices in `cutMatrix_factor_of_restriction`
given explicit types (with all of Mathlib imported, `*` otherwise resolves to `CStarMatrix`); and
`Submodule.prodEquiv`, absent in this version of Mathlib, replaced by `prodSubEquiv`.

Part 2 compares the operations. OpenAI's `Raw.add`, `Raw.zero`, `Raw.mul`, `Raw.one`, `Raw.group` and
`Raw.diagonal` are written out on Anthropic's `Ten` (`Ten.oadd`, `ozero`, `omul`, `oone`, `ogroup`,
`odiagonal`). By `rfl`: `omul = (· * ·)`, `oone = 1`, `ogroup = push`. Anthropic's `Restr` is equivalent to
OpenAI's `IsRestriction` (`Ten.restr_iff_isRestriction`). OpenAI's binary wire (the two-label diagonal grouped
at p, q) is equivalent to `Ten.wire K 2 p q` (`Ten.odiagonal_group_equi_wire`). `StrassenPoint` has exactly
the fields of OpenAI's `normalizedSpectrum`; `StrassenPoint.toSpec` proves each one is an Anthropic `Spec`
(the family case of `le_sum` by induction from binary additivity).

Part 3 shows that Strassen points exist. `StrassenPoint.cutPoint` is OpenAI's `cutSpectrum` (flattening rank across a
proper cut) on Anthropic's tensors, with wire exponent 1 across the cut and 0 on one side
(`cutPoint_e`). Hence `StrassenPoint K I` is nonempty for at least two parties.

Part 4 proves `EuclideanStrassenFlats K → Flat K`.

Part 5 shows that the conclusion does not follow from the cut metrics of Part 3 alone: prices are not closed under addition.
-/
import Paper.Alternative

set_option linter.unusedSectionVars false

/-! ## Part 1. OpenAI's definitions and lemmas -/

namespace Ov
namespace Oai

open scoped BigOperators Classical Kronecker

noncomputable section

section Push

variable {X Y Z K : Type*} [Fintype X]

/-- Push coefficients forward by summing on fibers. (OpenAI `SiteTensor.pushCoeff`.) -/
def pushCoeff [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ x, if f x = y then T x else 0

/-- Contracting a pushed tensor pulls the test coefficients back. (OpenAI `SiteTensor.sum_pushCoeff_mul`.) -/
theorem sum_pushCoeff_mul [Semiring K] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, pushCoeff f T y * g y = ∑ x, T x * g (f x) := by
  simp only [pushCoeff, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

end Push

section Sum

variable {K : Type*} {I : Type*} [Fintype I] [DecidableEq I] {A B : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [AddCommMonoid K]

/-- Block direct sum, with a copy of the summand label at every site. (OpenAI `SiteTensor.sumCoeff`.) -/
def sumCoeff (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (y : ∀ i, A i ⊕ B i) : K :=
  pushCoeff (fun x i => Sum.inl (x i)) T y + pushCoeff (fun x i => Sum.inr (x i)) U y

/-- The all-left block carries the first tensor. (OpenAI `SiteTensor.sumCoeff_inl`.) -/
theorem sumCoeff_inl [Nonempty I] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, A i) : sumCoeff T U (fun i => Sum.inl (x i)) = T x := by
  have hl (y : ∀ i, A i) : (fun i => (Sum.inl (y i) : A i ⊕ B i)) =
      (fun i => Sum.inl (x i)) ↔ y = x := by
    simp [funext_iff]
  have hr (y : ∀ i, B i) : (fun i => (Sum.inr (y i) : A i ⊕ B i)) ≠
      (fun i => Sum.inl (x i)) := by
    intro h
    cases congrFun h (Classical.arbitrary I)
  simp [sumCoeff, pushCoeff, hl, hr]

/-- The all-right block carries the second tensor. (OpenAI `SiteTensor.sumCoeff_inr`.) -/
theorem sumCoeff_inr [Nonempty I] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, B i) : sumCoeff T U (fun i => Sum.inr (x i)) = U x := by
  have hr (y : ∀ i, B i) : (fun i => (Sum.inr (y i) : A i ⊕ B i)) =
      (fun i => Sum.inr (x i)) ↔ y = x := by
    simp [funext_iff]
  have hl (y : ∀ i, A i) : (fun i => (Sum.inl (y i) : A i ⊕ B i)) ≠
      (fun i => Sum.inr (x i)) := by
    intro h
    cases congrFun h (Classical.arbitrary I)
  simp [sumCoeff, pushCoeff, hl, hr]

/-- Every mixed block has zero coefficient. (OpenAI `SiteTensor.sumCoeff_mixed`.) -/
theorem sumCoeff_mixed (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (y : ∀ i, A i ⊕ B i)
    (hl : ∀ x : ∀ i, A i, (fun i => Sum.inl (x i)) ≠ y)
    (hr : ∀ x : ∀ i, B i, (fun i => Sum.inr (x i)) ≠ y) :
    sumCoeff T U y = 0 := by
  simp [sumCoeff, pushCoeff, hl, hr]

end Sum

section Restriction

variable {I : Type*} [Fintype I] [DecidableEq I] {F : Type*} [CommSemiring F]

/-- The matrix-coefficient definition of restriction by local linear maps. (OpenAI `Crossing.IsRestriction`.) -/
def IsRestriction {A B : I → Type*} [∀ i, Fintype (A i)]
    (X : (∀ i, B i) → F) (Y : (∀ i, A i) → F) : Prop :=
  ∃ M : ∀ i, B i → A i → F, ∀ x,
    X x = ∑ a, Y a * ∏ i, M i (x i) (a i)

end Restriction

section Flattening

variable {I : Type*} (s : I → Prop) [DecidablePred s]

/-- Separate the indices across the two sides of a cut. (OpenAI `Crossing.cutEquiv`.) -/
abbrev cutEquiv (B : I → Type*) := Equiv.piEquivPiSubtypeProd s B

theorem cut_symm_left {D : I → Type*} (u : ∀ i : {i // s i}, D i)
      (v : ∀ i : {i // ¬ s i}, D i) (i : {i // s i}) :
      (cutEquiv s D).symm (u,v) i = u i := by
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]

theorem cut_symm_right {D : I → Type*} (u : ∀ i : {i // s i}, D i)
      (v : ∀ i : {i // ¬ s i}, D i) (i : {i // ¬ s i}) :
      (cutEquiv s D).symm (u,v) i = v i := by
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]

/-- Flattening places the indices from the first side of the cut in the rows and those from the other
side in the columns. (OpenAI `Crossing.cutMatrix`.) -/
def cutMatrix {K : Type*} {B : I → Type*} (T : (∀ i, B i) → K) :
    Matrix (∀ i : {i // s i}, B i) (∀ i : {i // ¬ s i}, B i) K :=
  fun r c ↦ T ((cutEquiv s B).symm (r, c))

variable {K : Type*} [Field K] [Fintype I] [DecidableEq I] {A B : I → Type*}
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [∀ i, Fintype (B i)] in
/-- Local linear maps multiply the flattened matrix on its left and right.
(OpenAI `Crossing.cutMatrix_factor_of_restriction`.) -/
theorem cutMatrix_factor_of_restriction (X : (∀ i, B i) → K) (Y : (∀ i, A i) → K)
    (h : IsRestriction X Y) :
    ∃ (P : Matrix (∀ i : {i // s i}, B i) (∀ i : {i // s i}, A i) K)
      (Q : Matrix (∀ i : {i // ¬ s i}, A i) (∀ i : {i // ¬ s i}, B i) K),
      cutMatrix s X = P * cutMatrix s Y * Q := by
  classical
  obtain ⟨M, hm⟩ := h
  let P : Matrix (∀ i : {i // s i}, B i) (∀ i : {i // s i}, A i) K :=
    fun r a ↦ ∏ i : {i // s i}, M i.val (r i) (a i)
  let Q : Matrix (∀ i : {i // ¬ s i}, A i) (∀ i : {i // ¬ s i}, B i) K :=
    fun a c ↦ ∏ i : {i // ¬ s i}, M i.val (c i) (a i)
  refine ⟨P, Q, ?_⟩
  ext r c
  rw [cutMatrix, hm, ← Equiv.sum_comp (cutEquiv s A).symm, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype s]
  simp only [cut_symm_left, cut_symm_right, P, Q, cutMatrix]
  ring

/-- Matrix rank across any cut decreases under tensor restriction.
(OpenAI `Crossing.cutMatrix_rank_le_of_restriction`.) -/
theorem cutMatrix_rank_le_of_restriction (X : (∀ i, B i) → K) (Y : (∀ i, A i) → K)
    (h : IsRestriction X Y) : (cutMatrix s X).rank ≤ (cutMatrix s Y).rank := by
  obtain ⟨P, Q, e⟩ := cutMatrix_factor_of_restriction s X Y h
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Flattening

/-- A product of submodules is linearly equivalent to the product of the submodules. (Added for the port:
OpenAI uses `Submodule.prodEquiv`, which is not in Mathlib in this version.) -/
def prodSubEquiv {F M N : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (p : Submodule F M) (q : Submodule F N) : (p.prod q) ≃ₗ[F] p × q where
  toFun x := (⟨x.1.1, (Submodule.mem_prod.1 x.2).1⟩, ⟨x.1.2, (Submodule.mem_prod.1 x.2).2⟩)
  invFun y := ⟨(y.1.1, y.2.1), Submodule.mem_prod.2 ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rank of a rectangular block diagonal matrix is the sum of its block ranks.
(OpenAI `rank_fromBlocks_diagonal`; `Submodule.prodEquiv` replaced by `prodSubEquiv`.) -/
theorem rank_fromBlocks_diagonal {F I J I' J' : Type*} [Field F] [Fintype J] [Fintype J']
    (A : Matrix I J F) (B : Matrix I' J' F) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow I I' F F
  let d := LinearEquiv.sumArrowLequivProdArrow J J' F F
  have h : (Matrix.fromBlocks A 0 0 B).mulVecLin =
      e.symm.toLinearMap ∘ₗ (A.mulVecLin.prodMap B.mulVecLin) ∘ₗ d.toLinearMap := by
    apply LinearMap.ext
    intro x
    ext (i | i) <;> simp [Matrix.fromBlocks_mulVec, e, d] <;> rfl
  rw [Matrix.rank, h, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearEquiv.finrank_map_eq, LinearMap.range_prodMap,
    (prodSubEquiv _ _).finrank_eq, Module.finrank_prod]
  rfl

/-- Matrix rank is multiplicative for Kronecker products over every field. (OpenAI `rank_kronecker`.) -/
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]

/-- Deleting all-zero rows and columns preserves the rank. (OpenAI, private `rank_eq_rank_on_support`.) -/
theorem rank_eq_rank_on_support {K R C R' C' : Type*} [Field K]
    [Fintype R'] [Fintype C'] [Fintype C] (M : Matrix R C K)
    (r : R' ↪ R) (c : C' ↪ C)
    (hr : ∀ x ∉ Set.range r, ∀ y, M x y = 0)
    (hc : ∀ y ∉ Set.range c, ∀ x, M x y = 0) :
    M.rank = (M.submatrix r c).rank := by
  classical
  let P : Matrix R R' K := fun i a => if i = r a then 1 else 0
  let Q : Matrix C' C K := fun b j => if c b = j then 1 else 0
  have left (x : R) (b : C') : (P * M.submatrix r c) x b = M x (c b) := by
    rw [Matrix.mul_apply]
    by_cases hx : x ∈ Set.range r
    · obtain ⟨a, rfl⟩ := hx
      simp [P, Matrix.submatrix, r.injective.eq_iff, ite_mul]
    · have h (a : R') : x ≠ r a := fun e => hx ⟨a, e.symm⟩
      simp [P, h, hr _ hx]
  have eq : M = P * M.submatrix r c * Q := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [left]
    by_cases hy : y ∈ Set.range c
    · obtain ⟨b, rfl⟩ := hy
      simp [Q, c.injective.eq_iff, mul_ite]
    · have h (b : C') : c b ≠ y := fun e => hy ⟨b, e⟩
      simp [Q, h, hc _ hy]
  exact le_antisymm (calc
    M.rank = (P * M.submatrix r c * Q).rank := congrArg Matrix.rank eq
    _ ≤ (P * M.submatrix r c).rank := Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_mul_le_right _ _) (Matrix.rank_submatrix_le M r c)

/-- Include the two homogeneous tag assignments in all assignments on one side.
(OpenAI, private `SiteTensor.homogeneousTags`.) -/
def homogeneousTags {J : Type*} [Nonempty J] (A B : J → Type*) :
    ((∀ j, A j) ⊕ (∀ j, B j)) ↪ (∀ j, A j ⊕ B j) where
  toFun := Sum.elim (fun a j => Sum.inl (a j)) (fun b j => Sum.inr (b j))
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (funext fun j => Sum.inl.inj (congrFun h j))
    · cases congrFun h (Classical.arbitrary J)
    · cases congrFun h (Classical.arbitrary J)
    · exact congrArg Sum.inr (funext fun j => Sum.inr.inj (congrFun h j))

/-- (OpenAI, private `SiteTensor.homogeneousTags_inl`.) -/
@[simp] theorem homogeneousTags_inl {J : Type*} [Nonempty J] (A B : J → Type*)
    (a : ∀ j, A j) (j : J) : homogeneousTags A B (Sum.inl a) j = Sum.inl (a j) := rfl

/-- (OpenAI, private `SiteTensor.homogeneousTags_inr`.) -/
@[simp] theorem homogeneousTags_inr {J : Type*} [Nonempty J] (A B : J → Type*)
    (b : ∀ j, B j) (j : J) : homogeneousTags A B (Sum.inr b) j = Sum.inr (b j) := rfl

section Operations

variable {I K : Type*} {A B : I → Type*}
variable (s : I → Prop) [DecidablePred s] [Fintype I] [DecidableEq I] [Field K]
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- Across a cut with sites on each side the two summands give independent diagonal blocks.
(OpenAI `SiteTensor.cutMatrix_rank_sumCoeff`.) -/
theorem cutMatrix_rank_sumCoeff [Nonempty {i // s i}] [Nonempty {i // ¬ s i}]
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    (cutMatrix s (sumCoeff T U)).rank = (cutMatrix s T).rank + (cutMatrix s U).rank := by
  classical
  let : Nonempty I := ⟨(Classical.arbitrary {i // s i}).val⟩
  let r := homogeneousTags (fun i : {i // s i} => A i) (fun i => B i)
  let c := homogeneousTags (fun i : {i // ¬ s i} => A i) (fun i => B i)
  let M := cutMatrix s (sumCoeff T U)
  have support (x y) (h : x ∉ Set.range r ∨ y ∉ Set.range c) : M x y = 0 := by
    apply sumCoeff_mixed
    · intro a he
      have e := (cutEquiv s (fun i => A i ⊕ B i)).apply_symm_apply (x,y)
      rw [← he] at e
      exact h.elim (fun hx => hx ⟨Sum.inl (fun i => a i), congrArg Prod.fst e⟩)
        (fun hy => hy ⟨Sum.inl (fun i => a i), congrArg Prod.snd e⟩)
    · intro b he
      have e := (cutEquiv s (fun i => A i ⊕ B i)).apply_symm_apply (x,y)
      rw [← he] at e
      exact h.elim (fun hx => hx ⟨Sum.inr (fun i => b i), congrArg Prod.fst e⟩)
        (fun hy => hy ⟨Sum.inr (fun i => b i), congrArg Prod.snd e⟩)
  have block : M.submatrix r c = Matrix.fromBlocks (cutMatrix s T) 0 0 (cutMatrix s U) := by
    ext x y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change sumCoeff T U _ = T _
        convert sumCoeff_inl T U ((cutEquiv s A).symm (x,y)) using 1
        congr 1
        funext i
        by_cases hi : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
          r, c, hi]
      | inr y =>
        apply sumCoeff_mixed
        · intro a he
          have h := congrFun he (Classical.arbitrary {i // ¬ s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // ¬ s i}).property] at h
        · intro b he
          have h := congrFun he (Classical.arbitrary {i // s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // s i}).property] at h
    | inr x =>
      cases y with
      | inl y =>
        apply sumCoeff_mixed
        · intro a he
          have h := congrFun he (Classical.arbitrary {i // s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // s i}).property] at h
        · intro b he
          have h := congrFun he (Classical.arbitrary {i // ¬ s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // ¬ s i}).property] at h
      | inr y =>
        change sumCoeff T U _ = U _
        convert sumCoeff_inr T U ((cutEquiv s B).symm (x,y)) using 1
        congr 1
        funext i
        by_cases hi : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
          r, c, hi]
  change M.rank = _
  rw [rank_eq_rank_on_support M r c (fun x hx y => support x y (Or.inl hx))
    (fun y hy x => support x y (Or.inr hy)), block, rank_fromBlocks_diagonal]

end Operations

section Product

variable {I K : Type*} (s : I → Prop) [DecidablePred s] {A B : I → Type*}

/-- Flattening a sitewise tensor product pairs the row coordinates of its two factors, and likewise
their column coordinates. (OpenAI `SiteTensor.cutMatrix_product`.) -/
theorem cutMatrix_product [Mul K] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    cutMatrix s (fun z : ∀ i, A i × B i ↦ T (fun i ↦ (z i).1) * U (fun i ↦ (z i).2)) =
      ((cutMatrix s T) ⊗ₖ (cutMatrix s U)).submatrix
        (Equiv.arrowProdEquivProdArrow {i // s i} (fun i ↦ A i.val) (fun i ↦ B i.val))
        (Equiv.arrowProdEquivProdArrow {i // ¬s i} (fun i ↦ A i.val) (fun i ↦ B i.val)) := by
  ext r c
  change T _ * U _ = T _ * U _
  apply congrArg₂ (· * ·)
  · apply congrArg T
    funext i
    by_cases h : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, h,
      Equiv.arrowProdEquivProdArrow]
  · apply congrArg U
    funext i
    by_cases h : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, h,
      Equiv.arrowProdEquivProdArrow]

/-- The flattening rank across any fixed cut is multiplicative under sitewise tensor product.
(OpenAI `SiteTensor.cutMatrix_rank_product`.) -/
theorem cutMatrix_rank_product [Field K] [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    (cutMatrix s (fun z : ∀ i, A i × B i ↦ T (fun i ↦ (z i).1) * U (fun i ↦ (z i).2))).rank =
      (cutMatrix s T).rank * (cutMatrix s U).rank := by
  rw [cutMatrix_product, Matrix.rank_submatrix, rank_kronecker]

end Product

end

end Oai

/-! ## Part 2. The operations compared; Strassen points are spectral points -/

namespace Ten

variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]

/-- OpenAI's `Raw.add` written on Anthropic's tensors: legs `s.ι p ⊕ t.ι p`, coefficients `sumCoeff`. -/
noncomputable def oadd (s t : Ten K I) : Ten K I where
  ι p := s.ι p ⊕ t.ι p
  fin _ := inferInstance
  dec _ := inferInstance
  val := Oai.sumCoeff s.val t.val

/-- OpenAI's `Raw.zero` written on Anthropic's tensors: empty legs, coefficient 0. -/
def ozero : Ten K I where
  ι _ := PEmpty
  fin _ := inferInstance
  dec _ := inferInstance
  val _ := 0

/-- OpenAI's `Raw.mul` written on Anthropic's tensors. -/
def omul (s t : Ten K I) : Ten K I where
  ι p := s.ι p × t.ι p
  fin _ := inferInstance
  dec _ := inferInstance
  val x := s.val (fun p => (x p).1) * t.val (fun p => (x p).2)

/-- **OpenAI's product is Anthropic's product**, by definition. -/
theorem omul_eq_mul (s t : Ten K I) : omul s t = s * t := rfl

/-- OpenAI's `Raw.one` written on Anthropic's tensors. -/
def oone : Ten K I where
  ι _ := PUnit
  fin _ := inferInstance
  dec _ := inferInstance
  val _ := 1

/-- **OpenAI's unit is Anthropic's unit**, by definition. -/
theorem oone_eq_one : (oone : Ten K I) = 1 := rfl

/-- OpenAI's `Raw.group` written on Anthropic's tensors: the legs over each fibre of σ grouped at one site. -/
def ogroup {J : Type} [Fintype J] [DecidableEq J] (t : Ten K J) (σ : J → I) : Ten K I where
  ι j := ∀ i : {i // σ i = j}, t.ι i.1
  fin _ := inferInstance
  dec _ := inferInstance
  val x := t.val (fun i => x (σ i) ⟨i, rfl⟩)

/-- **OpenAI's grouping is Anthropic's `push`**, by definition. -/
theorem ogroup_eq_push {J : Type} [Fintype J] [DecidableEq J] (t : Ten K J) (σ : J → I) :
    ogroup t σ = Ten.push σ t := rfl

/-- OpenAI's `Raw.diagonal` written on Anthropic's tensors: one label in α shared by all legs. -/
def odiagonal (J : Type) [Fintype J] [DecidableEq J] (α : Type) [Fintype α] [DecidableEq α] :
    Ten K J where
  ι _ := α
  fin _ := inferInstance
  dec _ := inferInstance
  val x := ∑ a : α, if x = fun _ => a then 1 else 0

/-- With at least one leg, OpenAI's diagonal sum and Anthropic's unit tensor have the same entries. (With
no legs they differ: the sum is r, the unit entry 1.) -/
theorem diag_sum_eq_unit_val {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {r : ℕ}
    (y : J → Fin r) : (∑ a : Fin r, if y = (fun _ => a) then (1 : K) else 0) = (unit K J r).val y := by
  by_cases h : ∀ i j, y i = y j
  · rw [unit_val_of h]
    obtain ⟨j0⟩ := ‹Nonempty J›
    have hy : y = fun _ => y j0 := funext fun i => h i j0
    rw [Finset.sum_eq_single (y j0)]
    · rw [if_pos hy]
    · intro b _ hb
      rw [if_neg]
      intro hb'
      exact hb (by simpa using (congrFun hb' j0).symm)
    · simp
  · rw [unit_val_not h]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    intro ha
    exact h fun i j => by rw [ha]

/-- **OpenAI's binary wire is Anthropic's**: the two-leg, two-label diagonal grouped at p and q is
equivalent to `wire K 2 p q`. -/
theorem odiagonal_group_equi_wire (p q : I) :
    Equi (ogroup (odiagonal (K := K) (Fin 2) (Fin 2)) ![p, q]) (wire K 2 p q) :=
  Equi.of_equiv (fun _ => Equiv.refl _) fun x =>
    diag_sum_eq_unit_val (K := K) (J := Fin 2) (fun j => (x (![p, q] j) ⟨j, rfl⟩ : Fin 2))

/-- **The two restriction orders agree**: Anthropic's `Restr` is OpenAI's `IsRestriction` on the arrays. -/
theorem restr_iff_isRestriction {s t : Ten K I} : Restr s t ↔ Oai.IsRestriction s.val t.val := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, fun x => ?_⟩
    rw [hL x]
    unfold app
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rw [hM x]
    unfold app
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- A tensor whose array is 0 is a restriction of OpenAI's zero tensor. -/
theorem restr_ozero {t : Ten K I} (h : ∀ x, t.val x = 0) : Restr t ozero := by
  refine ⟨fun _ _ _ => 0, fun x => ?_⟩
  rw [h x]
  unfold app
  simp [ozero]

/-- Two arrays on the same legs: their sum is a restriction of the block direct sum. -/
theorem restr_withVal_add_oadd (s : Ten K I) (f g : (∀ p, s.ι p) → K) :
    Restr (s.withVal fun x => f x + g x) (oadd (s.withVal f) (s.withVal g)) := by
  let G : (∀ p, s.ι p ⊕ s.ι p) → (∀ p, s.ι p) → K := fun y x =>
    ∏ p, Sum.elim (fun a' => if a' = x p then (1 : K) else 0)
      (fun a' => if a' = x p then (1 : K) else 0) (y p)
  have hGl (x z : ∀ p, s.ι p) : G (fun p => Sum.inl (z p)) x = if z = x then 1 else 0 := by
    simp only [G, Sum.elim_inl, Finset.prod_boole, Finset.mem_univ, true_imp_iff, funext_iff]
  have hGr (x z : ∀ p, s.ι p) : G (fun p => Sum.inr (z p)) x = if z = x then 1 else 0 := by
    simp only [G, Sum.elim_inr, Finset.prod_boole, Finset.mem_univ, true_imp_iff, funext_iff]
  refine ⟨fun p a c => Sum.elim (fun a' => if a' = a then (1 : K) else 0)
    (fun a' => if a' = a then (1 : K) else 0) c, fun (x : ∀ p, s.ι p) => ?_⟩
  show f x + g x = ∑ y, G y x * Oai.sumCoeff f g y
  have key (y : ∀ p, s.ι p ⊕ s.ι p) : G y x * Oai.sumCoeff f g y =
      Oai.pushCoeff (fun z p => Sum.inl (z p)) f y * G y x +
        Oai.pushCoeff (fun z p => Sum.inr (z p)) g y * G y x := by
    unfold Oai.sumCoeff; ring
  rw [Finset.sum_congr rfl fun y _ => key y, Finset.sum_add_distrib, Oai.sum_pushCoeff_mul,
    Oai.sum_pushCoeff_mul]
  simp [hGl, hGr]

end Ten

/-- A Strassen spectral point over the parties I: the fields of OpenAI's `normalizedSpectrum`
(f 0 = 0, f 1 = 1, additive under `Raw.add`, multiplicative under `Raw.mul`, monotone under restriction,
values ≥ 0), with OpenAI's operations written on Anthropic's tensors as above. -/
structure StrassenPoint (K : Type) [Field K] (I : Type) [Fintype I] [DecidableEq I] where
  F : Ten K I → ℝ
  nonneg : ∀ t, 0 ≤ F t
  zero : F Ten.ozero = 0
  one : F 1 = 1
  add : ∀ s t, F (Ten.oadd s t) = F s + F t
  mul : ∀ s t, F (Ten.omul s t) = F s * F t
  mono : ∀ {s t : Ten K I}, Ten.Restr s t → F s ≤ F t

namespace StrassenPoint

variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I]

/-- A Strassen point vanishes on every tensor whose array is 0. -/
theorem F_eq_zero (φ : StrassenPoint K I) {t : Ten K I} (h : ∀ x, t.val x = 0) : φ.F t = 0 :=
  le_antisymm ((φ.mono (Ten.restr_ozero h)).trans φ.zero.le) (φ.nonneg t)

/-- Subadditivity over a finite set of terms of a cover. -/
theorem le_sum_finset (φ : StrassenPoint K I) {κ : Type} (s : Ten K I) (b : κ → Ten K I)
    (L : ∀ k, Ten.Loc s (b k)) (T : Finset κ) :
    φ.F (s.withVal fun x => ∑ k ∈ T, Ten.app (L k) x) ≤ ∑ k ∈ T, φ.F (b k) := by
  classical
  refine Finset.induction_on T ?_ ?_
  · simp only [Finset.sum_empty]
    exact (φ.F_eq_zero fun x => rfl).le
  · intro a T ha ih
    have h1 := φ.mono (Ten.restr_withVal_add_oadd s (fun x => Ten.app (L a) x)
      (fun x => ∑ k ∈ T, Ten.app (L k) x))
    have h2 : φ.F (s.withVal fun x => Ten.app (L a) x) ≤ φ.F (b a) := φ.mono ⟨L a, fun x => rfl⟩
    calc φ.F (s.withVal fun x => ∑ k ∈ insert a T, Ten.app (L k) x)
        = φ.F (s.withVal fun x => Ten.app (L a) x + ∑ k ∈ T, Ten.app (L k) x) := by
          simp only [Finset.sum_insert ha]
      _ ≤ _ := h1
      _ = _ := φ.add _ _
      _ ≤ φ.F (b a) + ∑ k ∈ T, φ.F (b k) := add_le_add h2 ih
      _ = ∑ k ∈ insert a T, φ.F (b k) := by rw [Finset.sum_insert ha]

/-- **Every Strassen point is a spectral point** in the sense of the paper. -/
def toSpec (φ : StrassenPoint K I) : Spec K I where
  F := φ.F
  nonneg := φ.nonneg
  one := φ.one
  mul := φ.mul
  le_sum {κ} _ s b h := by
    obtain ⟨L, hL⟩ := h
    calc φ.F s ≤ φ.F (s.withVal fun x => ∑ k ∈ Finset.univ, Ten.app (L k) x) :=
          φ.mono (Ten.Restr.of_map' (fun _ a => a) fun x => hL x)
      _ ≤ ∑ k, φ.F (b k) := φ.le_sum_finset s b L Finset.univ

@[simp] theorem toSpec_F (φ : StrassenPoint K I) (t : Ten K I) : φ.toSpec.F t = φ.F t := rfl

theorem toSpec_e (φ : StrassenPoint K I) (p q : I) :
    φ.toSpec.e p q = Real.logb 2 (φ.F (Ten.wire K 2 p q)) := rfl

/-! ## Part 3. Strassen points exist: OpenAI's cut spectrum -/

section Cut

open Oai

variable (s : I → Prop) [DecidablePred s] [Nonempty {i // s i}] [Nonempty {i // ¬ s i}]

/-- **OpenAI's `cutSpectrum` on Anthropic's tensors**: the rank of the flattening across a proper cut. -/
noncomputable def cutPoint : StrassenPoint K I where
  F t := ((cutMatrix s t.val).rank : ℝ)
  nonneg _ := Nat.cast_nonneg _
  zero := by
    have h : cutMatrix s (Ten.ozero (K := K) (I := I)).val = 0 := rfl
    simp [h]
  one := by
    let r : (∀ i : {i // s i}, (1 : Ten K I).ι i) ≃ Unit :=
      ⟨fun _ => (), fun _ _ => (), fun _ => funext fun _ => rfl, fun _ => rfl⟩
    let c : (∀ i : {i // ¬ s i}, (1 : Ten K I).ι i) ≃ Unit :=
      ⟨fun _ => (), fun _ _ => (), fun _ => funext fun _ => rfl, fun _ => rfl⟩
    have eq : cutMatrix s (1 : Ten K I).val = (1 : Matrix Unit Unit K).submatrix r c := by
      ext x y
      exact (Matrix.one_apply_eq ()).symm
    show ((cutMatrix s (1 : Ten K I).val).rank : ℝ) = 1
    rw [eq, Matrix.rank_submatrix, Matrix.rank_one, Fintype.card_unit, Nat.cast_one]
  add a b := by exact_mod_cast cutMatrix_rank_sumCoeff s a.val b.val
  mul a b := by exact_mod_cast cutMatrix_rank_product s a.val b.val
  mono h := by exact_mod_cast cutMatrix_rank_le_of_restriction s _ _ (Ten.restr_iff_isRestriction.1 h)

theorem cutPoint_F (t : Ten K I) : (cutPoint (K := K) s).F t = ((cutMatrix s t.val).rank : ℝ) := rfl

/-- Across the cut the binary wire has flattening rank at least 2: rows and columns with one value on
each side of the cut select the 2 × 2 identity. -/
theorem two_le_cutPoint_wire {p q : I} (hp : s p) (hq : ¬ s q) :
    (2 : ℝ) ≤ (cutPoint (K := K) s).F (Ten.wire K 2 p q) := by
  rw [cutPoint_F]
  let M := cutMatrix s (Ten.wire K 2 p q).val
  let row : Fin 2 → (∀ i : {i // s i}, (Ten.wire K 2 p q).ι i) := fun a _ _ => a
  let col : Fin 2 → (∀ i : {i // ¬ s i}, (Ten.wire K 2 p q).ι i) := fun b _ _ => b
  have hsub : M.submatrix row col = 1 := by
    ext a b
    let X := (cutEquiv s (Ten.wire K 2 p q).ι).symm (row a, col b)
    have e0 : @Eq (Fin 2) (X p ⟨0, rfl⟩) a := by
      simp [X, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, hp, row]
    have e1 : @Eq (Fin 2) (X q ⟨1, rfl⟩) b := by
      simp [X, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, hq, col]
    rw [Matrix.one_apply]
    by_cases hab : a = b
    · rw [if_pos hab]
      exact Ten.unit_val_of (K := K) (x := fun j : Fin 2 => (X (![p, q] j) ⟨j, rfl⟩ : Fin 2))
        fun i j => by
          fin_cases i <;> fin_cases j
          · rfl
          · exact e0.trans (hab.trans e1.symm)
          · exact (e0.trans (hab.trans e1.symm)).symm
          · rfl
    · rw [if_neg hab]
      exact Ten.unit_val_not (K := K) (x := fun j : Fin 2 => (X (![p, q] j) ⟨j, rfl⟩ : Fin 2))
        fun hall => hab (e0.symm.trans ((hall 0 1).trans e1))
  have := Matrix.rank_submatrix_le M row col
  rw [hsub, Matrix.rank_one, Fintype.card_fin] at this
  exact_mod_cast this

/-- On one side of the cut the binary wire has flattening rank at most 1. -/
theorem cutPoint_wire_le_one {p q : I} (h : s p ↔ s q) :
    (cutPoint (K := K) s).F (Ten.wire K 2 p q) ≤ 1 := by
  rw [cutPoint_F]
  have key : ∀ (t : I → Prop) (ht : t p ∧ t q) (i : {i // ¬ t i}),
      IsEmpty {j : Fin 2 // ![p, q] j = i.1} := fun t ht i =>
    ⟨fun ⟨j, hj⟩ => by
      fin_cases j
      · exact i.2 (by simpa [← hj] using ht.1)
      · exact i.2 (by simpa [← hj] using ht.2)⟩
  by_cases hs : s p
  · have hq : s q := h.1 hs
    have : Subsingleton (∀ i : {i // ¬ s i}, (Ten.wire K 2 p q).ι i) :=
      ⟨fun f g => funext fun i => funext fun j => ((key s ⟨hs, hq⟩ i).false j).elim⟩
    have hr := (cutMatrix s (Ten.wire K 2 p q).val).rank_le_card_width
    have hc := Fintype.card_le_one_iff_subsingleton.2 this
    exact_mod_cast hr.trans hc
  · have hq : ¬ s q := fun hq => hs (h.2 hq)
    have : Subsingleton (∀ i : {i // s i}, (Ten.wire K 2 p q).ι i) :=
      ⟨fun f g => funext fun i => funext fun j =>
        ((key (fun x => ¬ s x) ⟨hs, hq⟩ ⟨i.1, not_not.2 i.2⟩).false j).elim⟩
    have hr := (cutMatrix s (Ten.wire K 2 p q).val).rank_le_card_height
    have hc := Fintype.card_le_one_iff_subsingleton.2 this
    exact_mod_cast hr.trans hc

/-- **The cut point's wire exponents**: 1 across the cut, 0 on one side. Its metric is the cut metric. -/
theorem cutPoint_e (p q : I) :
    (cutPoint (K := K) s).toSpec.e p q = if (s p ↔ s q) then 0 else 1 := by
  split_ifs with h
  · refine le_antisymm ?_ ((cutPoint s).toSpec.e_nonneg p q)
    rw [toSpec_e]
    have h1 := cutPoint_wire_le_one (K := K) s h
    have h0 : 0 < (cutPoint (K := K) s).F (Ten.wire K 2 p q) := by
      have := (cutPoint (K := K) s).toSpec.wire_two p q
      rw [toSpec_F] at this
      rw [this]; positivity
    calc Real.logb 2 ((cutPoint (K := K) s).F (Ten.wire K 2 p q)) ≤ Real.logb 2 1 :=
          Real.logb_le_logb_of_le (by norm_num) h0 h1
      _ = 0 := Real.logb_one
  · refine le_antisymm ((cutPoint s).toSpec.e_le_one p q) ?_
    have cross : ∀ {a b : I}, s a → ¬ s b → 1 ≤ (cutPoint (K := K) s).toSpec.e a b := by
      intro a b ha hb
      rw [toSpec_e]
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (two_le_cutPoint_wire (K := K) s ha hb)
    by_cases hp : s p
    · exact cross hp fun hq => h ⟨fun _ => hq, fun _ => hp⟩
    · have hq : s q := by
        by_contra hq
        exact h ⟨fun hp' => (hp hp').elim, fun hq' => (hq hq').elim⟩
      rw [(cutPoint s).toSpec.e_comm]
      exact cross hq hp

end Cut

/-- With at least two parties there is a Strassen point. -/
theorem nonempty_of_nontrivial [Nontrivial I] : Nonempty (StrassenPoint K I) := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  have : Nonempty {x // x = i} := ⟨⟨i, rfl⟩⟩
  have : Nonempty {x // ¬ x = i} := ⟨⟨j, Ne.symm hij⟩⟩
  exact ⟨cutPoint fun x => x = i⟩

end StrassenPoint

end Ov

/-! ## Part 4. Euclidean Strassen flats give the flat case -/

namespace Paper

open Ov Nc.Price Nc.Flag Finset

/-- **OpenAI's flats theorem, restated here.** Over K, every injective placement x of a finite set S of at
least two sites in a Euclidean space carries a Strassen point φ on S and a scale c ≥ 0 such that each binary
wire costs the distance: dist (x a) (x b) = c · log₂ φ(wire a b). (In OpenAI's `SpectralPlacementPrices`,
φ comes from `normalized` at x, c is the price of the binary diagonal on S, and the wire value from
`wire` and `group`.) -/
def EuclideanStrassenFlats (K : Type) [Field K] : Prop :=
  ∀ (d : ℕ) (S : Type) [Fintype S] [DecidableEq S] [Nontrivial S] (x : S → EuclideanSpace ℝ (Fin d)),
    Function.Injective x →
    ∃ (φ : StrassenPoint K S) (c : ℝ), 0 ≤ c ∧
      ∀ a b, dist (x a) (x b) = c * Real.logb 2 (φ.F (Ten.wire K 2 a b))

/-- **Euclidean prices give the flat case.** -/
theorem flat_of_euclideanStrassenFlats {K : Type} [Field K] (h : EuclideanStrassenFlats K) : Flat K := by
  intro d V _ E
  classical
  have : Fintype V := Fintype.ofFinite V
  let S := (Finset.univ : Finset V).image E
  let g : V → S := fun v => ⟨E v, Finset.mem_image_of_mem E (Finset.mem_univ v)⟩
  by_cases hS : Nontrivial S
  · obtain ⟨φ, c, hc, hφ⟩ := h d S (fun a => a.1) Subtype.val_injective
    have hmem : (fun a b : S => dist a.1 b.1) ∈ Prices K S :=
      subset_closure ⟨φ.toSpec, c, hc, by funext a b; rw [hφ a b]; rfl⟩
    exact fun n f => isPrice_of_mem hmem n (g ∘ f)
  · rw [not_nontrivial_iff_subsingleton] at hS
    have h0 : ∀ a b, dist (E a) (E b) = 0 := fun a b => by
      have := congrArg Subtype.val (Subsingleton.elim (g a) (g b))
      simp only [g] at this
      simp [this]
    simp only [h0]
    exact isPrice_zero

/-- With the restatement of OpenAI's theorem for every field, the flat case holds over every field. -/
theorem flat_of_euclideanStrassenFlats_all (h : ∀ (K : Type) [Field K], EuclideanStrassenFlats K)
    (K : Type) [Field K] : Flat K :=
  flat_of_euclideanStrassenFlats (h K)

end Paper

/-! ## Part 5. Prices are not closed under addition -/

namespace Paper

open Ov Nc.Price

/-- The 4-cycle 0–1–2–3–0: adjacent vertices at distance 1, opposite vertices at distance 2. -/
def c4 (i j : Fin 4) : ℝ := if i = j then 0 else if (i.val + j.val) % 2 = 1 then 1 else 2

/-- **The 4-cycle is not a price**, over any field: every price is the pull-back of a CAT(0) metric
(`prop_space`), and in a CAT(0) space the two vertices at distance 1 from both ends of the diagonal 0–2 must
both be its midpoint, contradicting their distance 2. -/
theorem not_isPrice_c4 (K : Type) [Field K] : ¬ IsPrice K c4 := by
  intro hw
  obtain ⟨X, _, hX, f, -, hf⟩ := prop_space hw
  obtain ⟨m, hm⟩ := hX.exists_mid (f 0) (f 2)
  have d02 : dist (f 0) (f 2) = 2 := by rw [hf]; norm_num [c4]; decide
  have at_mid : ∀ z : Fin 4, dist (f z) (f 0) = 1 → dist (f z) (f 2) = 1 → dist (f z) m = 0 := by
    intro z h0 h2
    have := hm (f z)
    rw [h0, h2, d02] at this
    nlinarith [dist_nonneg (x := f z) (y := m), sq_nonneg (dist (f z) m)]
  have h1 := at_mid 1 (by rw [hf]; norm_num [c4]) (by rw [hf]; norm_num [c4]; decide)
  have h3 := at_mid 3 (by rw [hf]; norm_num [c4]; decide) (by rw [hf]; norm_num [c4]; decide)
  have d13 : dist (f 1) (f 3) = 2 := by rw [hf]; norm_num [c4]; decide
  have := dist_triangle_right (f 1) (f 3) m
  linarith

/-- **Prices are not closed under addition.** The 4-cycle is the
sum of the cut metrics of the cuts {0,1}|{2,3} and {1,2}|{3,0}; both are prices (`cutPoint`), the sum is not.
So `Flat K` does not follow from cut metrics alone: if prices were closed under sums, cut metrics would give
every ℓ¹ metric, hence every finite Euclidean metric. -/
theorem prices_not_add_closed (K : Type) [Field K] :
    ¬ ∀ w w' : Fin 4 → Fin 4 → ℝ, IsPrice K w → IsPrice K w' → IsPrice K fun a b => w a b + w' a b := by
  intro hadd
  let sA : Fin 4 → Prop := fun x => x.val < 2
  let sB : Fin 4 → Prop := fun x => x = 1 ∨ x = 2
  have : Nonempty {i // sA i} := ⟨⟨0, by decide⟩⟩
  have : Nonempty {i // ¬ sA i} := ⟨⟨2, by decide⟩⟩
  have : Nonempty {i // sB i} := ⟨⟨1, by decide⟩⟩
  have : Nonempty {i // ¬ sB i} := ⟨⟨0, by decide⟩⟩
  have hA := isPrice_spec (StrassenPoint.cutPoint (K := K) sA).toSpec
  have hB := isPrice_spec (StrassenPoint.cutPoint (K := K) sB).toSpec
  have hsum := hadd _ _ hA hB
  have heq : (fun a b => (StrassenPoint.cutPoint (K := K) sA).toSpec.e a b +
      (StrassenPoint.cutPoint (K := K) sB).toSpec.e a b) = c4 := by
    funext a b
    rw [StrassenPoint.cutPoint_e, StrassenPoint.cutPoint_e]
    fin_cases a <;> fin_cases b <;> simp [sA, sB, c4] <;> norm_num
  rw [heq] at hsum
  exact not_isPrice_c4 K hsum

end Paper

/-! ### Axioms -/

#print axioms Ov.Ten.restr_iff_isRestriction
#print axioms Ov.StrassenPoint.toSpec
#print axioms Ov.StrassenPoint.cutPoint
#print axioms Ov.StrassenPoint.cutPoint_e
#print axioms Ov.StrassenPoint.nonempty_of_nontrivial
#print axioms Paper.flat_of_euclideanStrassenFlats
#print axioms Ov.Ten.odiagonal_group_equi_wire
#print axioms Paper.not_isPrice_c4
#print axioms Paper.prices_not_add_closed
