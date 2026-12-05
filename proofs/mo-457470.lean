import OMAStatements.S_mo_457470
import Mathlib

/-!
The supremum is attained at some b at most log q N, and for that b the candidate is at most
(N / q ^ b) * q ^ b, hence at most N. Conversely, if p ^ a * q ^ b is at most N, then b is at
most log q N and a is at most log p (N / q ^ b), so the product is at most the candidate for b.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457470.main := by
  intro p q N hp hq _ hN
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hN0 : N ≠ 0 := by omega
  unfold OMA.S_mo_457470.closest
  constructor
  · obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (Nat.log q N + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun b => p ^ Nat.log p (N / q ^ b) * q ^ b)
    rw [hsup]
    have hb' : b ≤ Nat.log q N := by
      have h0 := Finset.mem_range.mp hb
      omega
    have hqb : q ^ b ≤ N := Nat.pow_le_of_le_log hN0 hb'
    have hqpos : 0 < q ^ b := pow_pos (by omega) b
    have hdiv : N / q ^ b ≠ 0 := (Nat.div_pos hqb hqpos).ne'
    refine ⟨?_, Nat.log p (N / q ^ b), b, rfl⟩
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self p hdiv)).trans
      (Nat.div_mul_le_self N (q ^ b))
  · rintro m ⟨hm, a, b, rfl⟩
    have hqpos : 0 < q ^ b := pow_pos (by omega) b
    have hppos : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
    have hqb : q ^ b ≤ N :=
      calc q ^ b = 1 * q ^ b := (one_mul _).symm
        _ ≤ p ^ a * q ^ b := Nat.mul_le_mul_right _ hppos
        _ ≤ N := hm
    have hb : b ∈ Finset.range (Nat.log q N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hq1 hqb))
    have hpa : p ^ a ≤ N / q ^ b := (Nat.le_div_iff_mul_le hqpos).mpr hm
    have ha : a ≤ Nat.log p (N / q ^ b) := Nat.le_log_of_pow_le hp1 hpa
    have h1 : p ^ a * q ^ b ≤ p ^ Nat.log p (N / q ^ b) * q ^ b :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ha)
    exact h1.trans
      (Finset.le_sup (f := fun b => p ^ Nat.log p (N / q ^ b) * q ^ b) hb)
