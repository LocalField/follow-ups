/-
The hyperfinite II₁ factor embeds in its ultrapower.

`exists_II1_factor_not_embeddable` in levene-math/connes-embedding-lean says that some II₁ factor has `¬ TracialEmbedding M τ ω`
for every nonprincipal ultrafilter ω. That means something only if `TracialEmbedding` can hold. Here it does: R embeds into
R^ω by constant sequences, preserving the trace, for every ultrafilter ω. The definitions are those of the library's
statement file, `NonmatricialTrace.ConnesChallenge`.
-/
import NonmatricialTrace.ConnesChallenge

open NonmatricialTrace.ConnesChallenge Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace CEPVacuity

/-- The constant sequence at `a`. -/
def diag (a : R.toStarSubalgebra) : Ell :=
  ⟨fun _ => (a : HR →L[ℂ] HR), fun _ => a.2, ‖(a : HR →L[ℂ] HR)‖, fun _ => le_rfl⟩

/-- Constant sequences, as a unital `*`-homomorphism `R → ℓ^∞(R)`. -/
def diagHom : R.toStarSubalgebra →⋆ₐ[ℂ] Ell where
  toFun := diag
  map_one' := Subtype.ext (funext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ => rfl)
  map_zero' := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)
  commutes' _ := Subtype.ext (funext fun _ => rfl)
  map_star' _ := Subtype.ext (funext fun _ => rfl)

/-- The quotient map `ℓ^∞(R) → R^ω`. -/
def toQuot (ω : Ultrafilter ℕ) : Ell →⋆ₐ[ℂ] Rω ω where
  toFun f := (f : (nullIdeal ω).ringCon.Quotient)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem tracialEmbedding_R (ω : Ultrafilter ℕ) :
    TracialEmbedding R (fun a => τR (a : HR →L[ℂ] HR)) ω := by
  refine ⟨(toQuot ω).comp diagHom, fun a f hf => ?_⟩
  have hrel : (nullIdeal ω).ringCon f (diag a) := Quotient.exact hf
  have hmem : f - diag a ∈ nullIdeal ω := (TwoSidedIdeal.rel_iff _ _ _).1 hrel
  have h0 := (mem_nullIdeal _).1 hmem
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := h0.const_mul ‖Ω‖
  rw [mul_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
  have e : τR (f.1 n) - τR (a : HR →L[ℂ] HR) = ⟪Ω, (f.1 n - (a : HR →L[ℂ] HR)) Ω⟫_ℂ := by
    simp [τR, inner_sub_right]
  rw [e]
  exact (norm_inner_le_norm _ _).trans le_rfl

end CEPVacuity
