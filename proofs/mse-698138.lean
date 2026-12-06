import OMAStatements.S_mse_698138

open OMA.S_mse_698138

private lemma not_prime_of_mul_ge_two {m u v : ℤ} (hm : m = u * v) (hu : 2 ≤ u) (hv : 2 ≤ v) :
    ¬ Prime m := by
  intro hp
  rcases hp.irreducible.isUnit_or_isUnit hm with h | h <;>
    rw [Int.isUnit_iff] at h <;> omega

private lemma exists_mod_six_factor {m : ℤ} (hm5 : 5 ≤ m) (hnp : ¬ Prime m)
    (hmod : m % 6 = 1 ∨ m % 6 = 5) :
    ∃ u v : ℤ, m = u * v ∧ 2 ≤ u ∧ 2 ≤ v ∧
      (u % 6 = 1 ∨ u % 6 = 5) ∧ (v % 6 = 1 ∨ v % 6 = 5) := by
  have hnotp : ¬ m.natAbs.Prime := fun hp => hnp (Int.prime_iff_natAbs_prime.2 hp)
  have hm2 : 2 ≤ m.natAbs := by omega
  rcases Nat.exists_dvd_of_not_prime2 hm2 hnotp with ⟨d, hd, hd2, hdlt⟩
  rcases hd with ⟨e, he⟩
  have he2 : 2 ≤ e := by nlinarith
  have hm_eq : m = (d : ℤ) * (e : ℤ) := by
    have hcast : (m.natAbs : ℤ) = (d : ℤ) * (e : ℤ) := by exact_mod_cast he
    have hnonneg : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (by omega)
    linarith
  refine ⟨(d : ℤ), (e : ℤ), hm_eq, by omega, by omega, ?_, ?_⟩
  · have h2 : (d : ℤ) % 2 ≠ 0 := by
      intro h0
      have : ((d : ℤ) * (e : ℤ)) % 2 = 0 := by rw [Int.mul_emod, h0, zero_mul, Int.zero_emod]
      rw [← hm_eq] at this
      omega
    have h3 : (d : ℤ) % 3 ≠ 0 := by
      intro h0
      have : ((d : ℤ) * (e : ℤ)) % 3 = 0 := by rw [Int.mul_emod, h0, zero_mul, Int.zero_emod]
      rw [← hm_eq] at this
      omega
    omega
  · have h2 : (e : ℤ) % 2 ≠ 0 := by
      intro h0
      have : ((d : ℤ) * (e : ℤ)) % 2 = 0 := by rw [Int.mul_emod, h0, mul_zero, Int.zero_emod]
      rw [← hm_eq] at this
      omega
    have h3 : (e : ℤ) % 3 ≠ 0 := by
      intro h0
      have : ((d : ℤ) * (e : ℤ)) % 3 = 0 := by rw [Int.mul_emod, h0, mul_zero, Int.zero_emod]
      rw [← hm_eq] at this
      omega
    omega

theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · rintro ⟨hp1, hp2⟩ ⟨a, b, ha, hb, h | h | h | h⟩
    · exact not_prime_of_mul_ge_two (m := 6 * k + 1) (u := 6 * a + 1) (v := 6 * b + 1)
        (by linarith) (by omega) (by omega) hp2
    · exact not_prime_of_mul_ge_two (m := 6 * k + 1) (u := 6 * a - 1) (v := 6 * b - 1)
        (by linarith) (by omega) (by omega) hp2
    · exact not_prime_of_mul_ge_two (m := 6 * k - 1) (u := 6 * a - 1) (v := 6 * b + 1)
        (by linarith) (by omega) (by omega) hp1
    · exact not_prime_of_mul_ge_two (m := 6 * k - 1) (u := 6 * a + 1) (v := 6 * b - 1)
        (by linarith) (by omega) (by omega) hp1
  · intro hne
    by_contra h
    rw [not_and_or] at h
    rcases h with hnp | hnp
    · rcases exists_mod_six_factor (m := 6 * k - 1) (by omega) hnp (Or.inr (by omega)) with
        ⟨u, v, huv, hu2, hv2, hu6, hv6⟩
      rcases hu6 with hu1 | hu5 <;> rcases hv6 with hv1 | hv5
      · have : (u * v) % 6 = 1 := by rw [Int.mul_emod, hu1, hv1]; norm_num
        omega
      · refine hne ⟨u / 6, (v + 1) / 6, by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        have hu : u = 6 * (u / 6) + 1 := by omega
        have hv : v = 6 * ((v + 1) / 6) - 1 := by omega
        nlinarith
      · refine hne ⟨(u + 1) / 6, v / 6, by omega, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        have hu : u = 6 * ((u + 1) / 6) - 1 := by omega
        have hv : v = 6 * (v / 6) + 1 := by omega
        nlinarith
      · have : (u * v) % 6 = 1 := by rw [Int.mul_emod, hu5, hv5]; norm_num
        omega
    · rcases exists_mod_six_factor (m := 6 * k + 1) (by omega) hnp (Or.inl (by omega)) with
        ⟨u, v, huv, hu2, hv2, hu6, hv6⟩
      rcases hu6 with hu1 | hu5 <;> rcases hv6 with hv1 | hv5
      · refine hne ⟨u / 6, v / 6, by omega, by omega, Or.inl ?_⟩
        have hu : u = 6 * (u / 6) + 1 := by omega
        have hv : v = 6 * (v / 6) + 1 := by omega
        nlinarith
      · have : (u * v) % 6 = 5 := by rw [Int.mul_emod, hu1, hv5]; norm_num
        omega
      · have : (u * v) % 6 = 5 := by rw [Int.mul_emod, hu5, hv1]; norm_num
        omega
      · refine hne ⟨(u + 1) / 6, (v + 1) / 6, by omega, by omega, Or.inr (Or.inl ?_)⟩
        have hu : u = 6 * ((u + 1) / 6) - 1 := by omega
        have hv : v = 6 * ((v + 1) / 6) - 1 := by omega
        nlinarith
