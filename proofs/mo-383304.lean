import OMAStatements.S_mo_383304
import Mathlib

open Filter Topology

theorem opus43_tend_iff (G : Type) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (a : ℕ → ℕ → G) :
    Tendsto a atTop (𝓝 0) ↔ ∀ k, (Set.Finite {n | a n k ≠ 0}) := by
  rw [tendsto_pi_nhds]
  apply forall_congr'
  intro k
  rw [nhds_discrete, tendsto_pure, ← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  refine ⟨{
    toFun := fun a k => Finsupp.ofSupportFinite (fun n => a.1 n k)
      (((opus43_tend_iff G a.1).mp a.2 k).subset (by intro n hn; simpa using hn))
    invFun := fun f => ⟨fun n k => f k n, by
      change Tendsto _ _ _
      rw [opus43_tend_iff]
      intro k
      exact (f k).finite_support⟩
    left_inv := by
      intro a
      rfl
    right_inv := by
      intro f
      funext k
      ext n
      rfl
    map_add' := by
      intro a b
      funext k
      ext n
      rfl }⟩
