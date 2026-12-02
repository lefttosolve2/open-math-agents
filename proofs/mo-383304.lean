import OMAStatements.S_mo_383304

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  have hiff : ∀ a : ℕ → ℕ → G,
      Tendsto a atTop (𝓝 (0 : ℕ → G)) ↔ ∀ k : ℕ, (Function.support fun n => a n k).Finite := by
    intro a
    rw [tendsto_pi_nhds]
    constructor
    · intro h k
      have hk := h k
      rw [nhds_discrete, tendsto_pure] at hk
      rw [Filter.eventually_atTop] at hk
      obtain ⟨N, hN⟩ := hk
      refine (Set.finite_lt_nat N).subset ?_
      intro n hn
      simp only [Function.mem_support] at hn
      by_contra hlt
      exact hn (hN n (Nat.le_of_not_lt hlt))
    · intro h k
      rw [nhds_discrete, tendsto_pure, Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := (h k).bddAbove
      refine ⟨N + 1, fun n hn => ?_⟩
      by_contra hne
      have hmem : n ∈ Function.support (fun m => a m k) := hne
      have hle : n ≤ N := hN hmem
      omega
  refine ⟨{
    toFun := fun a k => Finsupp.ofSupportFinite (fun n => a.val n k) ((hiff a.val).mp a.property k)
    invFun := fun f => ⟨fun n k => f k n, (hiff (fun n k => f k n)).mpr fun k => (f k).finite_support⟩
    left_inv := fun a => by
      apply Subtype.ext
      ext n k
      rfl
    right_inv := fun f => by
      ext k n
      rfl
    map_add' := fun a b => by
      ext k n
      rfl
  }⟩
