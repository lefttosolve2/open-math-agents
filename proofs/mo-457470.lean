import OMAStatements.S_mo_457470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_457470.main := by
  intro p q N hp hq _ hN
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.mp hN
  have key : ∀ b, b ≤ Nat.log q N → p ^ Nat.log p (N / q ^ b) * q ^ b ≤ N := by
    intro b hb
    have h1 : q ^ b ≤ N := Nat.pow_le_of_le_log hN0 hb
    have hqb : 0 < q ^ b := Nat.pow_pos (by omega)
    have h2 : 0 < N / q ^ b := Nat.div_pos h1 hqb
    have h3 : p ^ Nat.log p (N / q ^ b) ≤ N / q ^ b :=
      Nat.pow_log_le_self p (Nat.pos_iff_ne_zero.mp h2)
    calc p ^ Nat.log p (N / q ^ b) * q ^ b ≤ (N / q ^ b) * q ^ b := Nat.mul_le_mul_right _ h3
      _ ≤ N := Nat.div_mul_le_self N (q ^ b)
  unfold OMA.S_mo_457470.closest
  constructor
  · obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (Nat.log q N + 1))
      Finset.nonempty_range_add_one (fun b => p ^ Nat.log p (N / q ^ b) * q ^ b)
    have hb' : b ≤ Nat.log q N := by
      have := Finset.mem_range.mp hb
      omega
    refine ⟨?_, Nat.log p (N / q ^ b), b, hsup⟩
    rw [hsup]
    exact key b hb'
  · rintro m ⟨hm, a, b, rfl⟩
    have hqb : 0 < q ^ b := Nat.pow_pos (by omega)
    have hpa : 0 < p ^ a := Nat.pow_pos (by omega)
    have h1 : q ^ b ≤ N := le_trans (Nat.le_mul_of_pos_left _ hpa) hm
    have hb : b ≤ Nat.log q N := Nat.le_log_of_pow_le hq1 h1
    have h2 : p ^ a ≤ N / q ^ b := (Nat.le_div_iff_mul_le hqb).mpr hm
    have ha : a ≤ Nat.log p (N / q ^ b) := Nat.le_log_of_pow_le hp1 h2
    have h3 : p ^ a ≤ p ^ Nat.log p (N / q ^ b) := Nat.pow_le_pow_right (by omega) ha
    calc p ^ a * q ^ b ≤ p ^ Nat.log p (N / q ^ b) * q ^ b := Nat.mul_le_mul_right _ h3
      _ ≤ _ := Finset.le_sup (f := fun b => p ^ Nat.log p (N / q ^ b) * q ^ b)
        (Finset.mem_range.mpr (by omega))
