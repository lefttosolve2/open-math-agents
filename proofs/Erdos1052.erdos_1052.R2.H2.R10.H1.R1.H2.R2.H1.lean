import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R2

private lemma seed_dvd {a k : ℕ} (ha : 0 < a) (hk : a.factorization 2 = k) :
    2 ^ (2 ^ k) + 1 ∣ 2 ^ a + 1 := by
  have criterion := fun j => @Nat.Prime.pow_dvd_iff_le_factorization 2 j a Nat.prime_two ha.ne'
  obtain ⟨m, hm⟩ := (criterion k).2 hk.ge
  have odd : Odd m := by
    by_contra hn
    have he : 2 ∣ m := by rw [Nat.odd_iff] at hn; omega
    have hd : 2 ^ (k + 1) ∣ a := by
      rw [hm, pow_succ]
      exact Nat.mul_dvd_mul_left _ he
    have := (criterion (k+1)).1 hd
    omega
  rw [hm, pow_mul]
  simpa using odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k)) 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R2.H1 := by
  intro a P ha hP balance
  let L := (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1))
  have force {p : ℕ} (hp : p.Prime) (h2 : ¬ p ∣ 2) (hc : ¬ p ∣ 1565001)
      (hd : p ∣ L) : p ∈ P := by
    change p ∣ (2 ^ a + 1) * 2 ^ 21 * _ at hd
    rw [balance] at hd
    have hprod := (hp.dvd_mul.mp hd).resolve_left (fun h =>
      (hp.dvd_mul.mp h).elim (fun hpow => h2 (hp.dvd_of_dvd_pow hpow)) hc)
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hprod
    exact ((Nat.prime_dvd_prime_iff_eq hp (hP q hq).1).mp hdq) ▸ hq
  have seed {p : ℕ} (hd : p ∣ 2 ^ a + 1) : p ∣ L :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  have follow {p q : ℕ} (hq : q ∈ P) (hd : p ∣ q+1) : p ∣ L :=
    dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun r => r+1) hq)) _
  constructor
  · intro hk
    exact force (by norm_num) (by norm_num) (by norm_num) (seed (seed_dvd ha hk))
  · intro hk
    have h257 : 257 ∈ P := force (by norm_num) (by norm_num) (by norm_num) (seed (seed_dvd ha hk))
    have h43 : 43 ∈ P := force (by norm_num) (by norm_num) (by norm_num) (follow h257 (by decide))
    exact ⟨h257, h43, force (by norm_num) (by norm_num) (by norm_num) (follow h43 (by decide))⟩
