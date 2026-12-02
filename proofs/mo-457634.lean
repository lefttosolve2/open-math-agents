import OMAStatements.S_mo_457634
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  obtain ⟨x, hxdef⟩ : ∃ x : Fin 8 → ℝ, ∀ i, x i = if i = 0 then -1 else if i = 1 then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hx : x ∈ OMA.S_mo_457634.E8 := by
    refine ⟨Or.inl fun i => ⟨if i = 0 then -1 else if i = 1 then 1 else 0, ?_⟩, 0, ?_⟩
    · rw [hxdef]
      split_ifs <;> simp
    · rw [Fin.sum_univ_eight]
      simp [hxdef]
  have hnorm : ∑ i, x i ^ 2 ≤ 10 := by
    rw [Fin.sum_univ_eight]
    simp [hxdef]
    norm_num
  have hev := h x hx hnorm
  have hfilt : (Finset.univ.filter (fun i => x i < 0)) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hxdef]
    constructor
    · intro hlt
      by_contra hi
      rw [if_neg hi] at hlt
      split_ifs at hlt <;> linarith
    · intro hi
      rw [if_pos hi]
      norm_num
  rw [hfilt, Finset.card_singleton] at hev
  exact Nat.not_even_one hev
