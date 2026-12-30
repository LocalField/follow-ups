/-
Field restriction for spectral points and prices.

For any ring hom φ : k →+* K of fields (automatically injective):
* a spectral point F over K gives one over k, `F.restrict φ`, with F(t) read at the tensor whose entries are
  mapped by φ (`Ov.Spec.restrict`);
* the wire exponents agree exactly, (F.restrict φ).e = F.e (`Ov.Spec.restrict_e`), because wires have entries
  0 and 1;
* hence every price over K is a price over k (`Nc.Price.IsPrice.restrict`).
For the two cases of Theorem thm:alt (`Paper.Flat`, `Paper.Contracting`) this gives: the flat case passes
from K down to k, the contracting case passes from k up to K. In particular contracting over ℚ gives
contracting in every field of characteristic 0, and contracting over ZMod p gives it in every field of
characteristic p.

Nothing here decides which case holds over any field.
-/
import Paper.Alternative

set_option linter.unusedSectionVars false

namespace Ov

open Finset

variable {k K : Type} [Field k] [Field K] (φ : k →+* K)
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Ten

/-- Base change of a tensor along φ: the same legs, every entry mapped by φ. -/
def baseChange (t : Ten k I) : Ten K I where
  ι := t.ι
  fin := t.fin
  dec := t.dec
  val x := φ (t.val x)

@[simp] theorem baseChange_val (t : Ten k I) (x : ∀ p, t.ι p) :
    (t.baseChange φ).val x = φ (t.val x) := rfl

/-- Base change keeps 1. -/
theorem Equi.baseChange_one : Equi ((1 : Ten k I).baseChange φ) 1 :=
  Equi.of_equiv (fun _ => Equiv.refl _) fun _ => map_one φ

/-- Base change commutes with the product. -/
theorem Equi.baseChange_mul (s t : Ten k I) :
    Equi ((s * t).baseChange φ) (s.baseChange φ * t.baseChange φ) :=
  Equi.of_equiv (fun _ => Equiv.refl _) fun _ => map_mul φ _ _

/-- Covers over k are covers over K: map the matrices of the local maps by φ. -/
theorem SumRestr.baseChange {κ : Type} [Fintype κ] {s : Ten k I} {b : κ → Ten k I}
    (h : SumRestr s b) : SumRestr (s.baseChange φ) (fun j => (b j).baseChange φ) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨fun j p a c => φ (L j p a c), fun x => ?_⟩
  show φ (s.val x) = ∑ j, ∑ y : ∀ p, (b j).ι p, (∏ p, φ (L j p (x p) (y p))) * φ ((b j).val y)
  rw [hL x]
  simp only [app, map_sum, map_mul, map_prod]

/-- Base change commutes with giving legs to parties. -/
theorem Equi.baseChange_push {J : Type} [Fintype J] [DecidableEq J] (π : J → I) (t : Ten k J) :
    Equi ((Ten.push π t).baseChange φ) (Ten.push π (t.baseChange φ)) :=
  Equi.of_equiv (fun _ => Equiv.refl _) fun _ => rfl

/-- Unit tensors have entries 0 and 1, so base change sends the unit tensor over k to the one over K. -/
theorem Equi.baseChange_unit (J : Type) [Fintype J] [DecidableEq J] (r : ℕ) :
    Equi ((Ten.unit k J r).baseChange φ) (Ten.unit K J r) :=
  Equi.of_equiv (fun _ => Equiv.refl _) fun _ => by
    have h : ∀ (c : Prop) (d : Decidable c),
        φ (@ite k c d 1 0) = @ite K c d 1 0 := by
      intro c d
      split_ifs <;> simp
    exact h _ _

/-- Wires have entries 0 and 1, so base change sends the wire over k to the wire over K. -/
theorem Equi.baseChange_wire (n : ℕ) (p q : I) :
    Equi ((wire k n p q).baseChange φ) (wire K n p q) :=
  (Equi.baseChange_push φ ![p, q] (Ten.unit k (Fin 2) n)).trans
    (Equi.push ![p, q] (Equi.baseChange_unit φ (Fin 2) n))

end Ten

namespace Spec

/-- **Field restriction.** A spectral point over K gives a spectral point over k: price a tensor over k
by its base change to K. -/
def restrict (F : Spec K I) : Spec k I where
  F t := F.F (t.baseChange φ)
  nonneg _ := F.nonneg _
  one := by rw [F.congr (Ten.Equi.baseChange_one φ), F.one]
  mul s t := by rw [F.congr (Ten.Equi.baseChange_mul φ s t), F.mul]
  le_sum s b h := F.le_sum _ _ (h.baseChange φ)

@[simp] theorem restrict_F (F : Spec K I) (t : Ten k I) :
    (F.restrict φ).F t = F.F (t.baseChange φ) := rfl

/-- The restricted point has the same wire exponents: the metric is kept exactly. -/
@[simp] theorem restrict_e (F : Spec K I) (p q : I) : (F.restrict φ).e p q = F.e p q := by
  unfold Spec.e
  rw [restrict_F, F.congr (Ten.Equi.baseChange_wire φ 2 p q)]

end Spec

end Ov

namespace Nc.Price

open Ov

variable {k K : Type} [Field k] [Field K]

theorem specCone_subset (φ : k →+* K) (V : Type) [Fintype V] [DecidableEq V] :
    specCone K V ⊆ specCone k V := by
  rintro _ ⟨F, c, hc, rfl⟩
  exact ⟨F.restrict φ, c, hc, by funext a b; rw [Spec.restrict_e]⟩

/-- A subfield has at least as many prices. -/
theorem prices_subset (φ : k →+* K) (V : Type) [Fintype V] [DecidableEq V] :
    Prices K V ⊆ Prices k V :=
  closure_mono (specCone_subset φ V)

/-- Every price over K is a price over k. -/
theorem IsPrice.restrict (φ : k →+* K) {Y : Type*} {w : Y → Y → ℝ} (h : IsPrice K w) :
    IsPrice k w :=
  fun n f => prices_subset φ (Fin n) (h n f)

end Nc.Price

namespace Paper

open Nc.Price Nc.Flag

variable {k K : Type} [Field k] [Field K]

/-- The flat case passes from K down to k. -/
theorem Flat.restrict (φ : k →+* K) (h : Flat K) : Flat k :=
  fun n V _ E => (h n V E).restrict φ

/-- The contracting case passes from k up to K. -/
theorem Contracting.lift (φ : k →+* K) (h : Contracting k) : Contracting K := by
  obtain ⟨μ, s, hμ, hs1, hs2, hw⟩ := h
  exact ⟨μ, s, hμ, hs1, hs2, fun w hwK => hw w (hwK.restrict φ)⟩

/-- With Theorem thm:alt over k: for fields k → K, k is flat or K is contracting. -/
theorem flat_or_contracting (φ : k →+* K) : Flat k ∨ Contracting K :=
  (thm_alt k).imp id (Contracting.lift φ)

/-- Contracting over ℚ gives contracting in every field of characteristic 0. -/
theorem Contracting.of_rat (h : Contracting ℚ) (K : Type) [Field K] [CharZero K] : Contracting K :=
  h.lift (Rat.castHom K)

/-- Contracting over ZMod p gives contracting in every field of characteristic p. -/
theorem Contracting.of_zmod (p : ℕ) [Fact p.Prime] (h : Contracting (ZMod p)) (K : Type) [Field K]
    [CharP K p] : Contracting K :=
  h.lift (ZMod.castHom (dvd_refl p) K)

/-- The test metric descends: if √rk is a price on Mat_μ(F₂) over K, it is one over every k → K. -/
theorem rank_price_restrict (φ : k →+* K) {μ : ℕ} {w : Mt μ → Mt μ → ℝ} (hw : IsPrice K w)
    (hrk : ∀ a a', w a a' ^ 2 = (a - a').rank) : IsPrice k w ∧ ∀ a a', w a a' ^ 2 = (a - a').rank :=
  ⟨hw.restrict φ, hrk⟩

end Paper

/-! ### Axioms -/

#print axioms Ov.Spec.restrict
#print axioms Ov.Spec.restrict_e
#print axioms Nc.Price.IsPrice.restrict
#print axioms Paper.Flat.restrict
#print axioms Paper.Contracting.lift
#print axioms Paper.flat_or_contracting
#print axioms Paper.Contracting.of_rat
#print axioms Paper.Contracting.of_zmod
