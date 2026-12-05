import OMAStatements.S_mo_383304

open Filter OMA.S_mo_383304
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  classical
  have ht (f : ℕ → ℕ → G) :
      Tendsto f atTop (𝓝 0) ↔ ∀ j, (Function.support (fun i => f i j)).Finite := by
    rw [tendsto_pi_nhds]
    apply forall_congr'
    intro j
    change Tendsto (fun i => f i j) atTop (𝓝 (0 : G)) ↔ _
    rw [nhds_discrete, tendsto_pure, eventually_atTop]
    constructor
    · rintro ⟨N, hN⟩
      apply (Set.finite_lt_nat N).subset
      intro i hi
      change f i j ≠ 0 at hi
      exact lt_of_not_ge (fun h => hi (hN i h))
    · intro h
      obtain ⟨N, hN⟩ := h.bddAbove
      refine ⟨N + 1, fun i hi => ?_⟩
      by_contra hn
      have := hN (a := i) hn
      omega
  refine ⟨{
    toFun := fun a j => Finsupp.ofSupportFinite (fun i => a.1 i j) ((ht a.1).1 a.2 j)
    invFun := fun f => ⟨fun i j => f j i, (ht _).2 (fun j => (f j).hasFiniteSupport)⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => funext (fun _ => Finsupp.ext (fun _ => rfl))
    map_add' := by
      intro a b
      funext j
      ext i
      rfl }⟩
