import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H3_R3

namespace OMACbA6de

theorem kum_eq (p X : ℕ) (hp : p.Prime) : (Nat.centralBinom X).factorization p =
    ((Finset.Icc 1 (Nat.log p (2 * X))).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : X ≤ 2 * X) (Nat.lt_succ_self _)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, Nat.lt_succ_iff.mp h2⟩, ?_⟩
    rw [show 2 * X - X = X by omega] at h3
    omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, Nat.lt_succ_iff.mpr h2⟩, ?_⟩
    rw [show 2 * X - X = X by omega]
    omega

theorem cb_dvd_of_carry (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) (h : p ^ j ≤ 2 * (n % p ^ j)) :
    p ∣ n.centralBinom := by
  have hpos : 0 < (Nat.centralBinom n).factorization p := by
    rw [kum_eq p n hp]
    apply Finset.card_pos.mpr
    refine ⟨j, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hj, Nat.le_log_of_pow_le hp.one_lt ?_⟩, h⟩
    calc p ^ j ≤ 2 * (n % p ^ j) := h
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.mod_le _ _)
  exact Nat.dvd_of_factorization_pos hpos.ne'

theorem cb_dvd_of_digit (n p r : ℕ) (hp : p.Prime) (hr : p ≤ 2 * ((n / p ^ r) % p)) :
    p ∣ n.centralBinom := by
  apply cb_dvd_of_carry n p (r + 1) hp (Nat.le_add_left 1 r)
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ r * p = p * p ^ r := by ring
    _ ≤ 2 * (n / p ^ r % p) * p ^ r := Nat.mul_le_mul_right _ hr
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

theorem cb_dvd_of_floor (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) (h : 2 * (n / p ^ j) < (2 * n) / p ^ j) :
    p ∣ n.centralBinom := by
  apply cb_dvd_of_carry n p j hp hj
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have he : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
    have := Nat.div_add_mod n (p ^ j)
    calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [this]
      _ = _ := by ring
  rw [he, Nat.mul_add_div hq] at h
  by_contra hc
  push Not at hc
  rw [Nat.div_eq_of_lt hc] at h
  omega

theorem desc9_zero (m p : ℕ) (hm : 9 ≤ m) (hp : p.Prime) (hmp : m < p) :
    (m.descFactorial 9).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have h2 : p ∣ m.factorial := by
    rw [← Nat.factorial_mul_descFactorial (by omega : 9 ≤ m)]
    exact Dvd.dvd.mul_left hd _
  have := (Nat.Prime.dvd_factorial hp).mp h2
  omega

end OMACbA6de

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H3_R3.H2 := OMACbA6de.desc9_zero
