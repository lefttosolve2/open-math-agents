import OMAReductions.R_oeis_a172253_R1

open OMA.S_oeis_a172253 Finset

private theorem nine_eq (k : ℕ) : ∃ t : ℕ, 9 ^ k = 8 * t + 1 := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨9*t+1, by rw [pow_succ, ht]; ring⟩

theorem OMA.solution : OMA.R_oeis_a172253_R1.H1 := by
  intro k hk hsf
  obtain ⟨t, ht⟩ := nine_eq k
  let q : ℕ := (9 ^ k - 1) / 4
  have e : 9 ^ k - 1 = 4 * q := by dsimp [q]; omega
  have htwo : 2 ∣ q := ⟨t, by dsimp [q]; omega⟩
  have hq : q ≠ 0 := hsf.ne_zero
  have hp3 : Nat.Prime 3 := by decide
  have hd9 : 3 ∣ (9 : ℕ) ^ k := dvd_trans (by decide : 3 ∣ 9) (dvd_pow_self 9 (by omega))
  have h3 : 3 ∉ q.primeFactors := by
    intro hp
    have hd : 3 ∣ q := (Nat.mem_primeFactors.mp hp).2.1
    have h4 : 3 ∣ 4*q := dvd_mul_of_dvd_right hd 4
    have ee : 4*q+1 = 9^k := by omega
    rw [← ee] at hd9
    exact hp3.not_dvd_one ((Nat.dvd_add_iff_right h4).mpr hd9)
  have pf4 : (4 : ℕ).primeFactors = {2} := by
    change (2 ^ 2 : ℕ).primeFactors = _
    rw [Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0), Nat.Prime.primeFactors (by decide : Nat.Prime 2)]
  have pf9 : (9 : ℕ).primeFactors = {3} := by
    change (3 ^ 2 : ℕ).primeFactors = _
    rw [Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0), Nat.Prime.primeFactors hp3]
  have ht2 : 2 ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, htwo, hq⟩
  have hp4q : (4*q).primeFactors = q.primeFactors := by
    rw [Nat.primeFactors_mul (by decide : 4 ≠ 0) hq, pf4]
    exact union_eq_right.mpr (singleton_subset_iff.mpr ht2)
  have hpf : (9 ^ k * (9 ^ k - 1)).primeFactors = insert 3 q.primeFactors := by
    rw [e, Nat.primeFactors_mul (by positivity) (by positivity), Nat.primeFactors_pow _ (by omega),
      pf9, hp4q, singleton_union]
  refine ⟨hk, ?_⟩
  rw [rad, hpf, prod_insert h3, Nat.prod_primeFactors_of_squarefree hsf, e]
  rw [show 3 * (4*q) = (3*q)*4 by ring]
  simp
