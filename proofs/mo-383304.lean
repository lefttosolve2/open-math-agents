import OMAStatements.S_mo_383304
import Mathlib

open OMA.S_mo_383304 Filter Topology

theorem OMA.mem383304 (G : Type) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (a : ℕ → ℕ → G) : Tendsto a atTop (𝓝 0) ↔ ∀ m, {n | a n m ≠ 0}.Finite := by
  rw [tendsto_pi_nhds]
  refine forall_congr' fun m => ?_
  rw [Pi.zero_apply, nhds_discrete, tendsto_pure, ← Nat.cofinite_eq_atTop, eventually_cofinite]

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  have hmem : ∀ a : ℕ → ℕ → G, a ∈ nullSequences G ↔ ∀ m, {n | a n m ≠ 0}.Finite :=
    fun a => OMA.mem383304 G a
  refine ⟨{ toFun := fun a m => Finsupp.ofSupportFinite (fun n => a.1 n m) ((hmem a.1).1 a.2 m)
            invFun := fun b => ⟨fun n m => b m n, (hmem _).2 fun m => (b m).finite_support⟩
            left_inv := ?_
            right_inv := ?_
            map_add' := ?_ }⟩
  · intro a
    apply Subtype.ext
    funext n m
    rfl
  · intro b
    funext m
    ext n
    rfl
  · intro a b
    funext m
    ext n
    rfl
