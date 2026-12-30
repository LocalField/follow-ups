import Transfer.Challenge
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# What `HasPerfectSet` says

`VaughtChallenge.not_complete` gives a complete theory with `ℵ₁` countable models up to isomorphism for which `HasPerfectSet`
fails. This file checks that `HasPerfectSet` is the usual perfect-set property. It imports `Transfer.Challenge` and
redefines none of its constants.

* `hasPerfectSet_of_cantorFamily`, `cantorFamily_of_hasPerfectSet`: for a countable language, `HasPerfectSet T` is
  equivalent to a continuous family `(ℕ → Bool) → NatModel T` of pairwise non-isomorphic models.
* `card_isoClasses_eq_of_hasPerfectSet`: a perfect set gives exactly `2 ^ ℵ₀` isomorphism classes, without the continuum
  hypothesis. Hence `statement_imp_cardinal : Statement → CardinalStatement`.
* `witness_W0`: the property can hold. The empty theory in countably many unary predicates has a perfect set and `2 ^ ℵ₀`
  classes.
* `witness_fail`: the property can fail for a trivial reason. The empty theory of the empty language has countably many
  classes and no perfect set.

The theory in `witness_W0` is not complete. An example of a complete theory with a perfect set is not given here.
-/

open FirstOrder Cardinal Function Set Topology Filter

namespace VaughtChallenge

variable {L : Language.{0, 0}} {T : L.Theory}

/-! ## The Cantor space has no isolated points -/

theorem exists_ne_mem_nhds (x : ℕ → Bool) {V : Set (ℕ → Bool)} (hV : V ∈ 𝓝 x) :
    ∃ y ∈ V, y ≠ x := by
  have ht : Tendsto (fun n : ℕ => Function.update x n (!x n)) atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    exact (Function.update_of_ne hn.ne _ x).symm
  obtain ⟨n, hn⟩ := (ht.eventually_mem hV).exists
  refine ⟨_, hn, fun h => ?_⟩
  have := congrFun h n
  simp at this

/-! ## The Cantor-family form of `HasPerfectSet` -/

/-- A continuous family of pairwise non-isomorphic models, indexed by the Cantor space. -/
def CantorFamily (T : L.Theory) : Prop :=
  ∃ f : (ℕ → Bool) → NatModel T, Continuous (tables ∘ f) ∧
    ∀ a b, a ≠ b → ¬ Isomorphic (f a) (f b)

theorem hasPerfectSet_of_cantorFamily (h : CantorFamily T) : HasPerfectSet T := by
  obtain ⟨f, hc, hni⟩ := h
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    exact hni a b hne (by rw [hab]; exact ⟨@Language.Equiv.refl L ℕ (f b).val⟩)
  have hginj : Function.Injective (tables ∘ f) := (tables_injective T).comp hinj
  refine ⟨Set.range f, Set.range_nonempty f, ?_, ?_⟩
  · rw [← Set.range_comp]
    refine ⟨(isCompact_range hc).isClosed, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨y, hy, hyx⟩ := exists_ne_mem_nhds x (hc.continuousAt.preimage_mem_nhds hU)
    exact ⟨(tables ∘ f) y, ⟨hy, ⟨y, rfl⟩⟩, fun h => hyx (hginj h)⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact hni a b (fun h => hab (congrArg f h))

/-- In a countable language every coordinate type is countable. -/
theorem countable_functions_of_symbols [Countable L.Symbols] (n : ℕ) : Countable (L.Functions n) :=
  Function.Injective.countable (f := fun g : L.Functions n => (Sum.inl ⟨n, g⟩ : L.Symbols))
    (fun _ _ h => by simpa using h)

theorem countable_relations_of_symbols [Countable L.Symbols] (n : ℕ) : Countable (L.Relations n) :=
  Function.Injective.countable (f := fun r : L.Relations n => (Sum.inr ⟨n, r⟩ : L.Symbols))
    (fun _ _ h => by simpa using h)

theorem countable_coordinates_functions [Countable L.Symbols] : Countable (Coordinates L.Functions) := by
  have := countable_functions_of_symbols (L := L)
  infer_instance

theorem countable_coordinates_relations [Countable L.Symbols] : Countable (Coordinates L.Relations) := by
  have := countable_relations_of_symbols (L := L)
  infer_instance

theorem cantorFamily_of_hasPerfectSet [Countable L.Symbols] (h : HasPerfectSet T) :
    CantorFamily T := by
  obtain ⟨P, hne, hperf, hpw⟩ := h
  have := countable_coordinates_functions (L := L)
  have := countable_coordinates_relations (L := L)
  let := TopologicalSpace.upgradeIsCompletelyMetrizable
    ((Coordinates L.Functions → ℕ) × (Coordinates L.Relations → Bool))
  obtain ⟨g, hgP, hgc, hginj⟩ := hperf.exists_nat_bool_injection (hne.image tables)
  have hmem : ∀ a, ∃ M ∈ P, tables M = g a := fun a => hgP ⟨a, rfl⟩
  choose f hfP hfg using hmem
  refine ⟨f, ?_, ?_⟩
  · have : tables ∘ f = g := funext hfg
    rw [this]
    exact hgc
  · intro a b hab
    have hfab : f a ≠ f b := fun h => hab (hginj (by rw [← hfg a, ← hfg b, h]))
    exact hpw (hfP a) (hfP b) hfab

/-! ## A perfect set forces exactly `2 ^ ℵ₀` classes -/

theorem card_isoClasses_eq_of_hasPerfectSet [Countable L.Symbols] (h : HasPerfectSet T) :
    Cardinal.mk (IsoClasses T) = 2 ^ Cardinal.aleph0 := by
  have := countable_coordinates_functions (L := L)
  have := countable_coordinates_relations (L := L)
  apply le_antisymm
  · -- upper bound: classes ≤ models ≤ tables ≤ 𝔠
    calc Cardinal.mk (IsoClasses T) ≤ Cardinal.mk (NatModel T) := Cardinal.mk_quotient_le
      _ ≤ Cardinal.mk ((Coordinates L.Functions → ℕ) × (Coordinates L.Relations → Bool)) :=
          Cardinal.mk_le_of_injective (tables_injective T)
      _ ≤ 2 ^ Cardinal.aleph0 := by
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, ← Cardinal.power_def,
            ← Cardinal.power_def, Cardinal.mk_nat, Cardinal.mk_bool, Cardinal.two_power_aleph0]
          calc Cardinal.aleph0 ^ Cardinal.mk (Coordinates L.Functions) *
                2 ^ Cardinal.mk (Coordinates L.Relations)
              ≤ Cardinal.aleph0 ^ Cardinal.aleph0 * 2 ^ Cardinal.aleph0 := by
                exact mul_le_mul'
                  (Cardinal.power_le_power_left Cardinal.aleph0_ne_zero Cardinal.mk_le_aleph0)
                  (Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0)
            _ = Cardinal.continuum := by
                rw [Cardinal.aleph0_power_aleph0, Cardinal.two_power_aleph0,
                  Cardinal.continuum_mul_self]
  · -- lower bound: a Cantor family injects into the classes
    obtain ⟨f, -, hni⟩ := cantorFamily_of_hasPerfectSet h
    have hinj : Function.Injective (fun a => (Quotient.mk (isoSetoid T) (f a) : IsoClasses T)) := by
      intro a b hab
      by_contra hne
      exact hni a b hne (Quotient.exact hab)
    calc (2 : Cardinal) ^ Cardinal.aleph0 = Cardinal.mk (ℕ → Bool) := by
          rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat]
      _ ≤ Cardinal.mk (IsoClasses T) := Cardinal.mk_le_of_injective hinj

/-- The perfect-set formulation implies the cardinal one (in ZFC, no CH). -/
theorem statement_imp_cardinal : Statement → CardinalStatement := by
  intro h L _ T
  rcases h L T with hc | hp
  · exact Or.inl hc
  · exact Or.inr (card_isoClasses_eq_of_hasPerfectSet hp)

/-! ## The property can hold: countably many unary predicates, the empty theory -/

/-- One unary relation symbol `P_m` for each `m : ℕ`, nothing else. -/
def Lu : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 0 => Empty
    | 1 => ℕ
    | _ + 2 => Empty

instance : Lu.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

instance (n : ℕ) : Countable (Lu.Functions n) := inferInstanceAs (Countable Empty)

instance (n : ℕ) : Countable (Lu.Relations n) := by
  match n with
  | 0 => exact inferInstanceAs (Countable Empty)
  | 1 => exact inferInstanceAs (Countable ℕ)
  | _ + 2 => exact inferInstanceAs (Countable Empty)

instance : Countable Lu.Symbols := by
  unfold Language.Symbols
  infer_instance

/-- `P_m` holds of every element iff `x m`. -/
@[instance_reducible]
def Sx (x : ℕ → Bool) : Lu.Structure ℕ where
  funMap f := isEmptyElim f
  RelMap {n} := match n with
    | 0 => fun r _ => (r : Empty).elim
    | 1 => fun m _ => x m = true
    | _ + 2 => fun r _ => (r : Empty).elim

def Mx (x : ℕ → Bool) : NatModel (∅ : Lu.Theory) :=
  ⟨Sx x, by let _ := Sx x; exact ⟨fun φ hφ => absurd hφ (Set.notMem_empty φ)⟩⟩

theorem decide_self_eq (b : Bool) (inst : Decidable (b = true)) : @decide (b = true) inst = b := by
  cases b <;> simp

theorem Mx_continuous : Continuous (tables ∘ Mx) := by
  have h1 : Continuous fun x => (tables (Mx x)).1 :=
    continuous_pi fun c => (c.2.1 : Empty).elim
  have h2 : Continuous fun x => (tables (Mx x)).2 := by
    refine continuous_pi fun c => ?_
    obtain ⟨n, r, a⟩ := c
    match n, r with
    | 0, r => exact (r : Empty).elim
    | 1, m =>
      have e : (fun x => (tables (Mx x)).2 ⟨1, m, a⟩) = fun x => x m := by
        funext x
        exact decide_self_eq (x m) _
      rw [e]
      exact continuous_apply m
    | _ + 2, r => exact (r : Empty).elim
  exact h1.prodMk h2

theorem Mx_not_iso {a b : ℕ → Bool} (h : a ≠ b) : ¬ Isomorphic (Mx a) (Mx b) := by
  rintro ⟨e⟩
  apply h
  funext m
  have hm := @Language.Equiv.map_rel Lu ℕ ℕ (Mx a).val (Mx b).val e 1 m (fun _ => 0)
  change (b m = true ↔ a m = true) at hm
  cases ha : a m <;> cases hb : b m <;> simp_all

/-- `HasPerfectSet` can hold, with continuum many classes. -/
theorem witness_W0 :
    HasPerfectSet (∅ : Lu.Theory) ∧
      Cardinal.mk (IsoClasses (∅ : Lu.Theory)) = 2 ^ Cardinal.aleph0 := by
  have h : HasPerfectSet (∅ : Lu.Theory) :=
    hasPerfectSet_of_cantorFamily ⟨Mx, Mx_continuous, fun _ _ => Mx_not_iso⟩
  exact ⟨h, card_isoClasses_eq_of_hasPerfectSet h⟩

/-! ## The property can fail: the empty language -/

/-- The empty language, at universe levels `0, 0`. -/
abbrev Le : Language.{0, 0} := Language.empty

theorem subsingleton_natModel_empty : Subsingleton (NatModel (∅ : Le.Theory)) := by
  constructor
  intro M N
  apply Subtype.ext
  apply Language.Structure.ext
  · funext n f
    exact (f : Empty).elim
  · funext n r
    exact (r : Empty).elim

/-- In the empty language there are countably many classes and no perfect set. -/
theorem witness_fail :
    Countable (IsoClasses (∅ : Le.Theory)) ∧
      ¬ HasPerfectSet (∅ : Le.Theory) := by
  have := subsingleton_natModel_empty
  refine ⟨inferInstance, ?_⟩
  rintro ⟨P, ⟨M, hM⟩, hperf, -⟩
  have hacc := hperf.2 (tables M) ⟨M, hM, rfl⟩
  rw [accPt_iff_nhds] at hacc
  obtain ⟨y, ⟨-, N, -, rfl⟩, hne⟩ := hacc univ univ_mem
  exact hne (congrArg tables (Subsingleton.elim N M))

end VaughtChallenge

/-! ## Axioms -/

#print axioms VaughtChallenge.hasPerfectSet_of_cantorFamily
#print axioms VaughtChallenge.cantorFamily_of_hasPerfectSet
#print axioms VaughtChallenge.card_isoClasses_eq_of_hasPerfectSet
#print axioms VaughtChallenge.statement_imp_cardinal
#print axioms VaughtChallenge.witness_W0
#print axioms VaughtChallenge.witness_fail

open Lean in
run_cmd do
  for name in [``VaughtChallenge.hasPerfectSet_of_cantorFamily, ``VaughtChallenge.cantorFamily_of_hasPerfectSet,
      ``VaughtChallenge.card_isoClasses_eq_of_hasPerfectSet, ``VaughtChallenge.statement_imp_cardinal,
      ``VaughtChallenge.witness_W0, ``VaughtChallenge.witness_fail] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  logInfo "All six vacuity-witness statements passed the axiom check."
