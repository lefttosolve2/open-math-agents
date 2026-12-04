import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R2.H2.R2.H2.R1

/-! see research11 note -/

namespace OMA.P4E396

lemma descFac_cast (N n : ℕ) (hn : (n : ZMod N) = -1) : ∀ m, m ≤ n + 1 →
    ((Nat.descFactorial n m : ℕ) : ZMod N) = (-1) ^ m * (m.factorial : ZMod N) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [Nat.descFactorial_succ, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub (by omega), hn, ih (by omega)]
    ring

lemma mod_of_dvd_succ {a n : ℕ} (ha : 0 < a) (h : a ∣ n + 1) : n % a + 1 = a := by
  have h1 : n % a < a := Nat.mod_lt _ ha
  have e : n + 1 = a * (n / a) + (n % a + 1) := by
    have := Nat.div_add_mod n a; omega
  rw [e] at h
  have h2 : a ∣ n % a + 1 := (Nat.dvd_add_right (dvd_mul_right a _)).mp h
  have h3 := Nat.le_of_dvd (Nat.succ_pos _) h2
  omega

end OMA.P4E396

open OMA.P4E396 in

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1.H1 := by
  intro p k n hp hpk hkn hdvd
  set E := (k+1).factorial.factorization p with hE
  have hfac0 : (k+1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hE1 : 1 ≤ E := by
    have h1 : p ∣ (k+1).factorial := hp.dvd_factorial.mpr hpk
    have h2 : p ^ 1 ∣ (k+1).factorial := by simpa using h1
    exact (hp.pow_dvd_iff_le_factorization hfac0).mp h2
  have hpE : p ^ E ∣ (k+1).factorial := Nat.ordProj_dvd _ _
  have hp2E : p ^ (2*E) ∣ n + 1 := by
    have : p^(2*E) ∣ (k+1).factorial ^ 2 := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hpE 2
    exact this.trans hdvd
  have hD0 : n.descFactorial (k+1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hDlt : (n.descFactorial (k+1)).factorization p < 2*E := by
    by_contra hcon
    replace hcon := not_lt.mp hcon
    have h1 : p^(2*E) ∣ n.descFactorial (k+1) := (hp.pow_dvd_iff_le_factorization hD0).mpr hcon
    have hn : ((n : ℕ) : ZMod (p^(2*E))) = -1 := by
      have : ((n + 1 : ℕ) : ZMod (p^(2*E))) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp2E
      push_cast at this
      exact eq_neg_of_add_eq_zero_left this
    have h2 : ((n.descFactorial (k+1) : ℕ) : ZMod (p^(2*E))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr h1
    rw [descFac_cast _ n hn (k+1) (by omega)] at h2
    have h3 : (((k+1).factorial : ℕ) : ZMod (p^(2*E))) = 0 := by
      have hu : IsUnit ((-1 : ZMod (p^(2*E)))^(k+1)) := isUnit_neg_one.pow _
      exact hu.mul_right_eq_zero.mp h2
    have h4 : p^(2*E) ∣ (k+1).factorial := (ZMod.natCast_eq_zero_iff _ _).mp h3
    have h5 := (hp.pow_dvd_iff_le_factorization hfac0).mp h4
    omega
  have h2En : 2*E ≤ n := by
    have h6 : 2*E < p^(2*E) := Nat.lt_pow_self hp.one_lt
    have h7 : p^(2*E) ≤ n+1 := Nat.le_of_dvd (Nat.succ_pos _) hp2E
    omega
  have hcount : 2*E ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
    have hsub : Finset.Icc 1 (2*E) ⊆
        (Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hj.1, by omega⟩, ?_⟩
      have hpj : p^j ∣ n+1 := (pow_dvd_pow p hj.2).trans hp2E
      have hpos : 0 < p^j := pow_pos hp.pos j
      have hm := mod_of_dvd_succ hpos hpj
      have h2 : 2 ≤ p^j := by
        calc 2 ≤ p := hp.two_le
          _ = p^1 := (pow_one p).symm
          _ ≤ p^j := Nat.pow_le_pow_right hp.pos hj.1
      omega
    have := Finset.card_le_card hsub
    simpa using this
  omega
