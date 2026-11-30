import OMAReductions.R_Erdos396_erdos_396_R35
import Mathlib

-- READY step Erdos396.erdos_396.R35.H1 | PR 128110 | by LB1 (claude-code, claude-opus-5-5)


lemma lb1s_id (k n : ℕ) (h : k < n) :
    ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) =
      n.centralBinom * (n.descFactorial (k + 1)) := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + k + 1 := ⟨n - k - 1, by omega⟩
  set n := a + k + 1 with hn
  have h1 : (2 * n).choose (n + k + 1) * (n + k + 1).factorial * (2 * n - (n + k + 1)).factorial
      = (2 * n).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
  have e1 : 2 * n - (n + k + 1) = a := by omega
  rw [e1] at h1
  have h2 : (n + k + 1 - (k + 1)).factorial * (n + k + 1).descFactorial (k + 1)
      = (n + k + 1).factorial := Nat.factorial_mul_descFactorial (by omega)
  have e2 : n + k + 1 - (k + 1) = n := by omega
  rw [e2] at h2
  have h3 : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    have e3 : 2 * n - n = n := by omega
    rw [e3] at this
    exact this
  have h4 : (n - (k + 1)).factorial * n.descFactorial (k + 1) = n.factorial :=
    Nat.factorial_mul_descFactorial (by omega)
  have e4 : n - (k + 1) = a := by omega
  rw [e4] at h4
  have hpos : 0 < n.factorial * a.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have l : (2 * n).choose (n + k + 1) * (n + k + 1).descFactorial (k + 1)
      * (n.factorial * a.factorial) = (2 * n).factorial := by
    rw [← h1, ← h2]; ring
  have r : n.centralBinom * n.descFactorial (k + 1) * (n.factorial * a.factorial)
      = (2 * n).factorial := by
    calc _ = n.centralBinom * n.factorial * (a.factorial * n.descFactorial (k + 1)) := by ring
      _ = n.centralBinom * n.factorial * n.factorial := by rw [h4]
      _ = _ := h3
  rw [l, r]



lemma lb1h_win (k n p : ℕ) (hp : p.Prime) (hpk : 2 * k + 1 < p)
    (hd : p ∣ n.descFactorial (k + 1)) : ¬ p ∣ (n + k + 1).descFactorial (k + 1) := by
  intro h2
  rw [Nat.descFactorial_eq_prod_range] at hd
  rw [Nat.descFactorial_eq_prod_range] at h2
  obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff (fun i => n + k + 1 - i)).mp h2
  rw [Finset.mem_range] at hj
  have hpn : p ∣ n + k + 1 - j := hpj
  by_cases hsmall : n + k + 1 - j < p
  · have := Nat.le_of_dvd (by omega) hpn
    omega
  · obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => n - i)).mp hd
    rw [Finset.mem_range] at hi
    have hpi' : p ∣ n - i := hpi
    have h3 : p ∣ (n + k + 1 - j) - (n - i) := Nat.dvd_sub hpn hpi'
    have heq : (n + k + 1 - j) - (n - i) = (k + 1 - j) + i := by omega
    rw [heq] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R35.H1 := by
  intro k n hkn
  have hid := lb1s_id k n hkn
  have hD : n.descFactorial (k + 1) ≠ 0 := by
    intro h; rw [Nat.descFactorial_eq_zero_iff_lt] at h; omega
  have hiff : n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (n.descFactorial (k + 1)) ^ 2 ∣
        ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) := by
    rw [hid, pow_two, mul_comm n.centralBinom]
    exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hD)).symm
  refine ⟨hid, hiff, ?_⟩
  intro p hp hpk hpd
  have hnot := lb1h_win k n p hp hpk hpd
  refine ⟨hnot, fun hdc => ?_⟩
  have h2 : p ^ 2 ∣ ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) :=
    (pow_dvd_pow_of_dvd hpd 2).trans (hiff.mp hdc)
  have hcop : Nat.Coprime (p ^ 2) ((n + k + 1).descFactorial (k + 1)) :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_comm).mp ((hp.coprime_iff_not_dvd).mpr hnot)).symm
  exact hcop.dvd_of_dvd_mul_right h2
