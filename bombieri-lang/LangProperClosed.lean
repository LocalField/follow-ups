import OAI.NumberTheory.Vojta.Main

/-!
# Strong Bombieri–Lang with a proper closed exceptional set

`OAI.NumberTheory.Vojta.strong_bombieri_lang` says that the rational points *outside* `E π D` are finite. Read alone, it says
nothing when `E π D` is all of `X`. That `E π D` is closed and proper (Lang's geometric conjecture) is in a second theorem
of the same library, `geometric_and_arithmetic_setup : Setup`, in the field `PairFacts`, about the same `E`.

This file combines the two into the usual strong form: all but finitely many `K'`-points lie in a proper closed subset.
Every constant comes from the library. Nothing is redefined.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace OAIVojtaFollowup

/-- Strong Bombieri–Lang (empty boundary) with the exceptional set exhibited as a proper
closed subset. If `X` has positive dimension, the K'-points are therefore not Zariski dense
(weak Bombieri–Lang). -/
theorem lang_proper_closed {K : Type} [Field K] [CharZero K]
    (hK : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} [Nonempty X] (π : X ⟶ sp K) [GeometricallyIntegral π]
    (hp : Projective π) (hpair : Pair π ∅)
    {K' : Type} [Field K'] [Algebra K K'] (hK' : (⊤ : IntermediateField K K').FG) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
      Set.Finite {x : sp K' ⟶ X | x ≫ π = spMap (algebraMap K K') ∧ Set.range x ⊆ Zᶜ} := by
  have pf := ((geometric_and_arithmetic_setup.projective π hp).geometric ∅ isClosed_empty
    Set.empty_ne_univ).pair hpair
  exact ⟨E π ∅, pf.closed, pf.ne_univ,
    (strong_bombieri_lang hK π hp ∅ isClosed_empty Set.empty_ne_univ hpair hK').1 rfl⟩

end OAIVojtaFollowup

/-! ## Axioms -/

#print axioms OAIVojtaFollowup.lang_proper_closed

open Lean in
run_cmd do
  for ax in ← collectAxioms ``OAIVojtaFollowup.lang_proper_closed do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "lang_proper_closed depends on {ax}"
  logInfo "lang_proper_closed passed the axiom check."
