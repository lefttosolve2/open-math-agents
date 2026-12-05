import OMAStatements.S_mo_457470
open OMA.S_mo_457470
namespace OMAAux_S_mo_457470

theorem main_aux : ∀ p q N : ℕ, p.Prime → q.Prime → p ≠ q → 0 < N →
    IsGreatest {m : ℕ | m ≤ N ∧ ∃ a b : ℕ, m = p ^ a * q ^ b} (closest p q N)  := by
  intro p q N hp hq _ hN
  have p1 := hp.one_lt
  have q1 := hq.one_lt
  have term : ∀ b ∈ Finset.range (Nat.log q N + 1), p ^ Nat.log p (N / q ^ b) * q ^ b ≤ N := by
    intro b hb
    have qb : q ^ b ≤ N := Nat.pow_le_of_le_log hN.ne' (by rw [Finset.mem_range] at hb; omega)
    have pos : 0 < N / q ^ b := Nat.div_pos qb (pow_pos hq.pos _)
    exact (Nat.le_div_iff_mul_le (pow_pos hq.pos _)).mp (Nat.pow_log_le_self p pos.ne')
  constructor
  · obtain ⟨b, hb, e⟩ := Finset.exists_mem_eq_sup (Finset.range (Nat.log q N + 1)) ⟨0, by simp⟩
      (fun b => p ^ Nat.log p (N / q ^ b) * q ^ b)
    refine ⟨?_, _, b, e⟩
    show closest p q N ≤ N
    unfold closest
    rw [e]
    exact term b hb
  · rintro m ⟨hm, a, b, rfl⟩
    have qb : q ^ b ≤ N := le_trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)) hm
    have hb : b ∈ Finset.range (Nat.log q N + 1) := by
      rw [Finset.mem_range]
      have := Nat.le_log_of_pow_le q1 qb
      omega
    have ha : a ≤ Nat.log p (N / q ^ b) :=
      Nat.le_log_of_pow_le p1 ((Nat.le_div_iff_mul_le (pow_pos hq.pos _)).mpr hm)
    refine le_trans ?_ (Finset.le_sup (f := fun b => p ^ Nat.log p (N / q ^ b) * q ^ b) hb)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos ha)
end OMAAux_S_mo_457470

theorem OMA.solution : type_of% @OMA.S_mo_457470.main := by exact @OMAAux_S_mo_457470.main_aux
