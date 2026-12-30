/-
An embedding of the p-adic numbers into the complex numbers, and why it is not continuous.

This file uses Mathlib only.

Statements, for every prime p:
* `PadicEmbedding.mk_padic : #ℚ_[p] = 𝔠`. Upper bound: `ℚ_[p]` is by definition a quotient of the Cauchy
  sequences ℕ → ℚ, so #ℚ_[p] ≤ ℵ₀ ^ ℵ₀ = 𝔠. Lower bound: Mathlib's
  `continuum_le_cardinal_of_nontriviallyNormedField` for a complete nontrivially normed field.
* `PadicEmbedding.mk_padicAlgCl : #(AlgebraicClosure ℚ_[p]) = 𝔠`, since an algebraic extension adds at most
  max(#K, ℵ₀).
* `PadicEmbedding.nonempty_ringEquiv : Nonempty (AlgebraicClosure ℚ_[p] ≃+* ℂ)`: two algebraically closed fields
  of characteristic 0 and the same uncountable cardinality (Mathlib's `ringEquiv_of_equiv_of_charZero`).
* **`PadicEmbedding.nonempty_ringHom : Nonempty (ℚ_[p] →+* ℂ)`**: compose with the inclusion.
* **`PadicEmbedding.not_continuous`**: no ring hom ℚ_[p] →+* ℂ is continuous: pⁿ → 0 in ℚ_[p], while
  |pⁿ| ≥ 1 in ℂ.

The embedding is a choice made through transcendence bases (the axiom of choice). It is a field map, not a
morphism of normed or topological fields. Anything that moves a p-adic norm, limit or metric across it is wrong
(`not_continuous`). Mathlib's `ℂ_[p]` (`Mathlib/NumberTheory/Padics/Complex.lean`) is the p-adic completion of the
algebraic closure, a different field from ℂ, which this file does not use beyond `PadicAlgCl`.
-/
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.SetTheory.Cardinal.Rat

open Cardinal Filter Topology

namespace PadicEmbedding

variable (p : ℕ) [Fact p.Prime]

/-- `ℚ_[p]` has the cardinality of the continuum. -/
theorem mk_padic : #ℚ_[p] = 𝔠 := by
  apply le_antisymm
  · calc #ℚ_[p] ≤ #(CauSeq ℚ (padicNorm p)) :=
          mk_le_of_surjective (f := fun f : CauSeq ℚ (padicNorm p) => (CauSeq.Completion.mk f : ℚ_[p]))
            Quotient.mk''_surjective
      _ = #{f : ℕ → ℚ // IsCauSeq (padicNorm p) f} := rfl
      _ ≤ #(ℕ → ℚ) := mk_subtype_le _
      _ = 𝔠 := by rw [← power_def, Cardinal.mkRat, mk_nat, aleph0_power_aleph0]
  · exact continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]

/-- The algebraic closure of `ℚ_[p]` has the cardinality of the continuum. -/
theorem mk_padicAlgCl : #(PadicAlgCl p) = 𝔠 := by
  apply le_antisymm
  · calc #(PadicAlgCl p) ≤ max #ℚ_[p] ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)
      _ = 𝔠 := by rw [mk_padic, max_eq_left aleph0_le_continuum]
  · calc 𝔠 = #ℚ_[p] := (mk_padic p).symm
      _ ≤ #(PadicAlgCl p) := mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective

/-- The algebraic closure of `ℚ_[p]` is isomorphic to `ℂ` as a field. -/
theorem nonempty_ringEquiv : Nonempty (PadicAlgCl p ≃+* ℂ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [mk_padicAlgCl]; exact aleph0_lt_continuum)
    (Cardinal.eq.1 ((mk_padicAlgCl p).trans mk_complex.symm))

/-- **An embedding of `ℚ_[p]` into `ℂ`.** -/
theorem nonempty_ringHom : Nonempty (ℚ_[p] →+* ℂ) :=
  (nonempty_ringEquiv p).map fun e => e.toRingHom.comp (algebraMap ℚ_[p] (PadicAlgCl p))

/-- **No such embedding is continuous**: `pⁿ → 0` in `ℚ_[p]`, but `|pⁿ| ≥ 1` in `ℂ`. -/
theorem not_continuous (f : ℚ_[p] →+* ℂ) : ¬ Continuous f := by
  intro hf
  have h0 : Tendsto (fun n : ℕ => (p : ℚ_[p]) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  have h1 : Tendsto (fun n : ℕ => ‖(p : ℂ) ^ n‖) atTop (𝓝 0) := by
    have := ((hf.tendsto 0).comp h0).norm
    simpa [Function.comp_def, map_pow, map_natCast] using this
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h2 : ∀ n : ℕ, (1 : ℝ) ≤ ‖(p : ℂ) ^ n‖ := fun n => by
    rw [norm_pow, Complex.norm_natCast]
    exact one_le_pow₀ hp
  have := ge_of_tendsto' h1 h2
  norm_num at this

end PadicEmbedding

#print axioms PadicEmbedding.mk_padic
#print axioms PadicEmbedding.mk_padicAlgCl
#print axioms PadicEmbedding.nonempty_ringEquiv
#print axioms PadicEmbedding.nonempty_ringHom
#print axioms PadicEmbedding.not_continuous
