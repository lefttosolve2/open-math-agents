import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro p x r hp
  induction r generalizing x with
  | zero =>
    intro h
    simp at h
    have hx0 : x ≠ 0 := by
      intro h0; subst h0; simp at h; omega
    rw [Nat.digits_eq_cons_digits_div (by omega) hx0]
    exact ⟨x % p, List.mem_cons_self, h⟩
  | succ r ih =>
    intro h
    have hx0 : x ≠ 0 := by
      intro h0; subst h0; simp at h; omega
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    obtain ⟨v, hv, hpv⟩ := ih (x / p) h
    rw [Nat.digits_eq_cons_digits_div (by omega) hx0]
    exact ⟨v, List.mem_cons_of_mem _ hv, hpv⟩
