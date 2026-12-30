/-
The contracting case and the test metric √rk.

Statement (`Paper.not_contracting_iff_sqrtRk`). For every field K:
    ¬ Contracting K  ↔  for every μ ≥ 2, √rk(a − a') is a price on Mat_μ(F₂) over K.

* (⇐) For w = √rk, D(r)² is exactly r whenever a matrix of rank r exists (`meanSq_sqrtRk`). So
  D(μ) ≤ s·D(1) reads √μ ≤ s, against s² < μ.
* (⇒) For μ ≥ 3 this is the paper's `thm_alt_rank_price`: some price w has w² = rk, and prices are
  nonnegative, so w = √rk. For μ = 2, pull √rk on Mat_3 back along zero-padding Mat_2 → Mat_3, which keeps
  the rank of every difference (`rank_pad`); prices are closed under pull-back (`IsPrice.comp`).

`distAtRank_sqrtRk` gives D(1) = 1 and D(μ) = √μ for √rk, so the contracting inequality is a
real constraint on this metric (neither side is 0), and the contradiction in (⇐) comes from s² < μ alone.

Nothing here decides which case holds over any field.
-/
import Paper.Alternative

set_option linter.unusedSectionVars false

namespace Paper

open Finset Nc.Price Nc.Flag

variable {K : Type} [Field K]

/-! ### The test metric -/

/-- The test metric on Mat_μ(F₂): the square root of the rank of the difference. -/
noncomputable def sqrtRk (μ : ℕ) (a a' : Mt μ) : ℝ := √((a - a').rank : ℝ)

theorem sqrtRk_sq (μ : ℕ) (a a' : Mt μ) : sqrtRk μ a a' ^ 2 = (a - a').rank :=
  Real.sq_sqrt (Nat.cast_nonneg _)

/-- Some matrix in Mat_μ(F₂) has rank r, for every r ≤ μ. -/
theorem exists_rank {μ r : ℕ} (hr : r ≤ μ) :
    ((univ : Finset (Mt μ)).filter fun W => W.rank = r).Nonempty := by
  refine ⟨X 1 1 ((univ : Finset (Fin μ)).filter fun i => i.1 < r), mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  rw [rank_X]
  have : ((univ : Finset (Fin μ)).filter fun i => i.1 < r) = (univ : Finset (Fin r)).map (Fin.castLEEmb hr) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨i.1, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- For √rk, the paper's D(r)² is exactly r, whenever a matrix of rank r exists. -/
theorem meanSq_sqrtRk {μ r : ℕ} (hr : r ≤ μ) : meanSq (sqrtRk μ) r = r := by
  have hne := exists_rank (μ := μ) hr
  unfold meanSq
  have h : ∀ a : Mt μ, ∀ W ∈ (univ : Finset (Mt μ)).filter (fun W => W.rank = r),
      sqrtRk μ a (a + W) ^ 2 = r := by
    intro a W hW
    have e : a - (a + W) = W := by
      ext i j
      rw [Matrix.sub_apply, Matrix.add_apply, sub_add_cancel_left]
      exact CharTwo.neg_eq _
    rw [sqrtRk_sq, e, (mem_filter.1 hW).2]
  rw [sum_congr rfl fun a _ => sum_congr rfl (h a)]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have h1 : (0 : ℝ) < Fintype.card (Mt μ) := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < ((univ : Finset (Mt μ)).filter fun W => W.rank = r).card := by
    exact_mod_cast hne.card_pos
  field_simp

/-- For √rk, the paper's D(r) is √r for every r ≤ μ: D(1) = 1 and D(μ) = √μ. -/
theorem distAtRank_sqrtRk {μ r : ℕ} (hr : r ≤ μ) : distAtRank (sqrtRk μ) r = √(r : ℝ) := by
  rw [distAtRank, meanSq_sqrtRk hr]

/-! ### (⇐): √rk refutes the contracting case -/

/-- If √rk is a price on Mat_μ(F₂) for every μ ≥ 2, the field is not contracting. -/
theorem not_contracting_of_sqrtRk (h : ∀ μ, 2 ≤ μ → IsPrice K (sqrtRk μ)) : ¬ Contracting K := by
  rintro ⟨μ, s, hμ, hs, hs2, hc⟩
  have hle := hc (sqrtRk μ) (h μ hμ)
  rw [distAtRank_sqrtRk le_rfl, distAtRank_sqrtRk (by omega : 1 ≤ μ), Nat.cast_one, Real.sqrt_one,
    mul_one] at hle
  have : (μ : ℝ) ≤ s ^ 2 := by
    calc (μ : ℝ) = √(μ : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  linarith

/-! ### (⇒): outside the contracting case, √rk is a price -/

/-- For μ ≥ 3 this is the paper's `thm_alt_rank_price`, read as an equation of functions. -/
theorem sqrtRk_isPrice_of_three_le (hK : ¬ Contracting K) {μ : ℕ} (hμ : 3 ≤ μ) :
    IsPrice K (sqrtRk μ) := by
  obtain ⟨w, hw, hrk⟩ := thm_alt_rank_price hK hμ
  have e : w = sqrtRk μ := by
    funext a a'
    rw [sqrtRk, ← hrk, Real.sqrt_sq (hw.nonneg a a')]
  exact e ▸ hw

/-- Zero-padding Mat_2(F₂) into the top-left corner of Mat_3(F₂). -/
def padP : Matrix (Fin 3) (Fin 2) F2 := Matrix.of fun i j => if i = j.castSucc then 1 else 0

theorem padP_tr_mul : padP.transpose * padP = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [padP, Matrix.mul_apply]

/-- The padding map Mat_2 → Mat_3, a ↦ P a Pᵀ. -/
def pad (a : Mt 2) : Mt 3 := padP * a * padP.transpose

theorem pad_sub (a a' : Mt 2) : pad a - pad a' = pad (a - a') := by
  simp only [pad, Matrix.mul_sub, Matrix.sub_mul]

/-- Padding keeps the rank: P b Pᵀ has rank at most rk b, and b = Pᵀ (P b Pᵀ) P. -/
theorem rank_pad (b : Mt 2) : (pad b).rank = b.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have e : b = padP.transpose * pad b * padP := by
      simp only [pad, ← Matrix.mul_assoc, padP_tr_mul, Matrix.one_mul]
      rw [Matrix.mul_assoc, padP_tr_mul, Matrix.mul_one]
    calc b.rank = (padP.transpose * pad b * padP).rank := by rw [← e]
      _ ≤ (padP.transpose * pad b).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (pad b).rank := Matrix.rank_mul_le_right _ _

/-- √rk on Mat_2 is the pull-back of √rk on Mat_3 along padding. -/
theorem sqrtRk_two_of_three (h : IsPrice K (sqrtRk 3)) : IsPrice K (sqrtRk 2) := by
  have e : sqrtRk 2 = fun a b => sqrtRk 3 (pad a) (pad b) := by
    funext a b
    rw [sqrtRk, sqrtRk, pad_sub, rank_pad]
  rw [e]
  exact h.comp pad

theorem sqrtRk_isPrice_of_not_contracting (hK : ¬ Contracting K) {μ : ℕ} (hμ : 2 ≤ μ) :
    IsPrice K (sqrtRk μ) := by
  rcases Nat.lt_or_ge μ 3 with h | h
  · obtain rfl : μ = 2 := by omega
    exact sqrtRk_two_of_three (sqrtRk_isPrice_of_three_le hK le_rfl)
  · exact sqrtRk_isPrice_of_three_le hK h

/-! ### The equivalence -/

/-- **¬Contracting ⟺ √rk.** A field is not contracting if and only if √rk(a − a') is a price on Mat_μ(F₂)
for every μ ≥ 2. -/
theorem not_contracting_iff_sqrtRk :
    ¬ Contracting K ↔ ∀ μ, 2 ≤ μ → IsPrice K (sqrtRk μ) :=
  ⟨fun hK _ hμ => sqrtRk_isPrice_of_not_contracting hK hμ, not_contracting_of_sqrtRk⟩

/-- With `thm_alt`: if √rk is a price on every Mat_μ(F₂), μ ≥ 2, the field is flat. -/
theorem flat_of_sqrtRk (h : ∀ μ, 2 ≤ μ → IsPrice K (sqrtRk μ)) : Flat K :=
  (thm_alt K).resolve_right (not_contracting_of_sqrtRk h)

end Paper

/-! ### Axioms -/

#print axioms Paper.meanSq_sqrtRk
#print axioms Paper.distAtRank_sqrtRk
#print axioms Paper.rank_pad
#print axioms Paper.not_contracting_iff_sqrtRk
#print axioms Paper.flat_of_sqrtRk
