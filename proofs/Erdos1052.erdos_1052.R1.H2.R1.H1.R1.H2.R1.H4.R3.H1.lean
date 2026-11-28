import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3

namespace H4R3H1Proof

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

def beta (q : ℕ) : ℚ :=
  if q = 3 then 4 / 3 else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem beta_default {p : ℕ}
    (h : ¬ (p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777)) :
    beta p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  push_neg at h
  rcases h with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777⟩
  simp only [beta, h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, if_false]

set_option maxHeartbeats 2000000 in
theorem beta_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ beta p ∧ beta p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [beta]
  · rw [beta_default h]
    exact ⟨one_add_le_B hp, le_rfl⟩

set_option maxHeartbeats 4000000 in
theorem beta_edge {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hno3 : ¬ 3 ∣ p + 1) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
  have hB := (beta_bounds hp.two_le).2
  have hmod : p % 3 ≠ 2 := by omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  by_cases hs : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 ∨ c = 1777
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hd hno3
    · by_cases hbig : 24 ≤ p
      · exact step_ge (c := 7) (t := 24) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 14 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (omega)
    · by_cases hbig : 181 ≤ p
      · exact step_ge (c := 13) (t := 181) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 26 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (omega)
    · by_cases hbig : 1415 ≤ p
      · exact step_ge (c := 103) (t := 1415) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 206 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (omega)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 823) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 1646 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (omega)
    · by_cases hbig : 108 ≤ p
      · exact step_ge (c := 31) (t := 108) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 62 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (omega)
    · by_cases hbig : 853 ≤ p
      · exact step_ge (c := 61) (t := 853) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 122 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (omega)
    · by_cases hbig : 9739 ≤ p
      · exact step_ge (c := 487) (t := 9739) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 974 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (omega)
    · by_cases hbig : 2539 ≤ p
      · exact step_ge (c := 127) (t := 2539) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 254 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (omega)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 1777) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 2 := by omega
        have hpeq : p = 3554 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (omega)
  · rw [beta_default hs]
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans
      (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

def betaZ (z q : ℕ) : ℚ := if q = z then 1 else beta q

private theorem betaZ_ge_one {z q : ℕ} (hq : 2 ≤ q) : 1 ≤ betaZ z q := by
  dsimp only [betaZ]
  split_ifs
  · exact le_rfl
  · have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(beta_bounds hq).1]

private theorem zleaf_k6_bound {z : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (S : Finset ℕ)
    (hS : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ S)
    {L : Finset ℕ} {β : ℕ → ℚ}
    (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hLz : ∀ q ∈ L, z ∣ q + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hS1 : ∀ q ∈ S, 1 ≤ β q) :
    ∏ q ∈ L, β q ≤ (∏ q ∈ S, β q) * (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) *
      ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) := by
  have hz2 : z ≠ 2 := by omega
  have hkj : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
    zleaf_form hz hz2 (hLp q hq).1 (hLp q hq).2
      (fun c hc hc2 hcd => Finset.mem_singleton.mpr ((hLz q hq).2 c hc hc2 hcd))
      (fun ⟨k, hk⟩ => by
        have hzk : z ∣ 2 ^ k := hk ▸ (hLz q hq).1
        exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hzk)))
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ¬ z ^ 2 ∣ q + 1)]
  have hpart2 : ∏ q ∈ L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1), β q ≤
      (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) := by
    have hB : ∏ q ∈ L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le)
        (fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).2)
    refine hB.trans (zleaf_bound (z := z) (by omega) 2 (by norm_num) _ (fun q hq => ?_))
    obtain ⟨hqL, hdiv⟩ := Finset.mem_filter.mp hq
    push_neg at hdiv
    obtain ⟨k, j, hk1, hj1, heq⟩ := hkj q hqL
    refine ⟨k, j, hk1, ?_, heq⟩
    by_contra hjlt
    have hj : j = 1 := by omega
    rw [heq, hj, pow_one] at hdiv
    have hz2k : z ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right hz.pos (by simpa [sq] using hdiv)
    exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hz2k))
  have hpart1 : ∏ q ∈ L.filter (fun q => ¬ z ^ 2 ∣ q + 1), β q ≤
      (∏ q ∈ S, β q) * (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun q => q ∈ S)]
    have hsmall : ∏ q ∈ (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => q ∈ S), β q ≤
        ∏ q ∈ S, β q := by
      have hsub : (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => q ∈ S) ⊆ S :=
        fun q hq => (Finset.mem_filter.mp hq).2
      exact Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
        (fun q hq _ => hS1 q hq)
    have hgt : ∏ q ∈ (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ q ∈ S), β q ≤
        ((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2) := by
      have hB : ∏ q ∈ (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ q ∈ S), β q ≤
          ∏ q ∈ (L.filter (fun q => ¬ z ^ 2 ∣ q + 1)).filter (fun q => ¬ q ∈ S),
            (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod
          (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
          (fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2)
      refine hB.trans (fiber_bound (u := 64 * z) (by omega) _ (fun q hq => ?_))
      obtain ⟨hq1, hnotS⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hndiv⟩ := Finset.mem_filter.mp hq1
      obtain ⟨k, j, hk1, hj1, heq⟩ := hkj q hqL
      have hj : j = 1 := by
        by_contra hne1
        apply hndiv
        rw [heq]
        exact dvd_mul_of_dvd_right (pow_dvd_pow z (by omega : 2 ≤ j)) _
      rw [hj, pow_one] at heq
      have hk7 : 7 ≤ k := by
        by_contra hklt
        have hqeq : q = 2 ^ k * z - 1 := by omega
        have hmem := hS k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩) (hqeq ▸ (hLp q hqL).1)
        exact hnotS (hqeq.symm ▸ hmem)
      refine ⟨k - 6, by omega, ?_⟩
      have hk_eq : (k - 6) + 6 = k := by omega
      have heq' : q + 1 = 2 ^ ((k - 6) + 6) * z := by rwa [hk_eq]
      rw [heq', pow_add]
      ring
    exact mul_le_mul hsmall hgt
      (Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
      (Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS1 q hq))
  have hSpos : (0 : ℚ) ≤ ∏ q ∈ S, β q := Finset.prod_nonneg fun q hq => le_trans zero_le_one (hS1 q hq)
  have h64pos : (0 : ℚ) ≤ ((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2) := by
    have : (7 : ℚ) ≤ z := by exact_mod_cast hz7
    push_cast; exact div_nonneg (by nlinarith) (by nlinarith)
  exact mul_le_mul hpart1 hpart2
    (Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le)
    (mul_nonneg hSpos h64pos)

private theorem graham_contra10 {m e z e0 : ℕ} {P : Finset ℕ} {zB : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz7 : 7 ≤ z) (hzP : z ∉ P)
    (h5P : 5 ∉ P) (hno3 : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (hm : 10 ≤ m) (he : e0 ≤ e)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzL : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) →
        (∀ q ∈ L, z ∣ q + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z) →
        (∀ q ∈ L, 0 < betaZ z q ∧ betaZ z q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) →
        ∏ q ∈ L, betaZ z q ≤ zB)
    (hnum : (1 + 1 / (2 : ℚ) ^ 10) * (1 + 1 / (z : ℚ) ^ e0) *
        ((betaZ z 3 * betaZ z 7 * betaZ z 31 * betaZ z 127) * (2048 / 2047) * zB) < 2) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hK0 : 0 < z ^ e := pow_pos hz.pos e
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ betaZ z p ∧ betaZ z p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hpz : p ≠ z := fun h => hzP (h ▸ hp)
    simpa [betaZ, hpz] using beta_bounds (hP p hp).1.two_le
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      betaZ z c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * betaZ z p ≤ betaZ z c := by
    intro p hp c hcP hcd _ _
    have hpz : p ≠ z := fun h => hzP (h ▸ hp)
    have hcz : c ≠ z := fun h => hzP (h ▸ hcP)
    have hp5 : p ≠ 5 := fun h => h5P (h ▸ hp)
    simp only [betaZ, hpz, hcz, ↓reduceIte]
    exact beta_edge (hP p hp).1 (hP p hp).2 hp5 (hno3 p hp) (hP c hcP).1 (hP c hcP).2 hcd
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK hK0 E (betaZ z) hB h4
  have hLpos : ∀ q ∈ L, 0 < betaZ z q ∧ betaZ z q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
    have hb := hB q (hLP hq)
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    exact ⟨by linarith [hb.1], hb.2⟩
  have h1 : 1 ≤ betaZ z 3 ∧ 1 ≤ betaZ z 7 ∧ 1 ≤ betaZ z 31 ∧ 1 ≤ betaZ z 127 :=
    ⟨betaZ_ge_one (by norm_num), betaZ_ge_one (by norm_num),
      betaZ_ge_one (by norm_num), betaZ_ge_one (by norm_num)⟩
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ¬ z ∣ q + 1)] at hmain
  have hM : ∏ q ∈ L.filter (fun q => ¬ z ∣ q + 1), betaZ z q ≤
      (betaZ z 3 * betaZ z 7 * betaZ z 31 * betaZ z 127) * (2048 / 2047) := by
    refine mersenne_bound (betaZ z) _ (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd => by
        obtain ⟨hqL, hnd⟩ := Finset.mem_filter.mp hq
        have hcz : c = z := Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)
        exact hnd (hcz ▸ hcd)))
      (fun q hq => hLpos q (Finset.mem_filter.mp hq).1) h1
  have hZ : ∏ q ∈ L.filter (fun q => ¬ ¬ z ∣ q + 1), betaZ z q ≤ zB := by
    refine hzL _ (fun q hq => hP q (hLP (Finset.mem_filter.mp hq).1))
      (fun q hq => by
        obtain ⟨hqL, hd⟩ := Finset.mem_filter.mp hq
        push_neg at hd
        exact ⟨hd, fun c hc hc2 hcd => Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)⟩)
      (fun q hq => hLpos q (Finset.mem_filter.mp hq).1)
  have hprod : (∏ q ∈ L.filter (fun q => ¬ z ∣ q + 1), betaZ z q) *
      (∏ q ∈ L.filter (fun q => ¬ ¬ z ∣ q + 1), betaZ z q) ≤
      (betaZ z 3 * betaZ z 7 * betaZ z 31 * betaZ z 127) * (2048 / 2047) * zB :=
    mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hLpos q (Finset.mem_filter.mp hq).1).1.le)
      (by have := h1.1; have := h1.2.1; have := h1.2.2.1; have := h1.2.2.2; positivity)
  have h2m : (1 + 1 / (2 : ℚ) ^ m) ≤ 1 + 1 / (2 : ℚ) ^ 10 := by
    have hpow : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 10) hpow
    linarith
  have hze : ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ 1 + 1 / (z : ℚ) ^ e0 := by
    have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hz.one_le
    have hpow : (z : ℚ) ^ e0 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ hz1 he
    have hpos : (0 : ℚ) < (z : ℚ) ^ e0 := by positivity
    have hpos2 : (0 : ℚ) < (z : ℚ) ^ e := by positivity
    have hdiv := one_div_le_one_div_of_le hpos hpow
    push_cast
    rw [add_div, div_self hpos2.ne']
    linarith
  have hfac : (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 10) * (1 + 1 / (z : ℚ) ^ e0) :=
    mul_le_mul h2m hze (by positivity) (by positivity)
  have htot := mul_le_mul hfac hprod
    (mul_nonneg (Finset.prod_nonneg fun q hq => (hLpos q (Finset.mem_filter.mp hq).1).1.le)
      (Finset.prod_nonneg fun q hq => (hLpos q (Finset.mem_filter.mp hq).1).1.le))
    (by positivity)
  linarith

private theorem kill_ge_29 {m e z : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz29 : 29 ≤ z) (hzP : z ∉ P)
    (h5P : 5 ∉ P) (hno3 : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (hm : 10 ≤ m) (he2 : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) :
    False := by
  have hz2 : z ≠ 2 := by omega
  refine graham_contra10 (e0 := 2) (zB := (z : ℚ) / ((z : ℚ) - 3))
    hP hz (by omega) hzP h5P hno3 hm he2 E ?_ ?_
  · intro L hLp hLz hLβ
    have hB : ∏ q ∈ L, betaZ z q ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q hq).1.le) (fun q hq => (hLβ q hq).2)
    refine (hB.trans (zleaf_bound (z := z) (by omega) 1 (by norm_num) L (fun q hq => ?_))).trans_eq (by simp)
    exact zleaf_form hz hz2 (hLp q hq).1 (hLp q hq).2
      (fun c hc hc2 hcd => Finset.mem_singleton.mpr ((hLz q hq).2 c hc hc2 hcd))
      (fun ⟨k, hk⟩ => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp
        (hz.dvd_of_dvd_pow (hk ▸ (hLz q hq).1))))
  · have hz29q : (29 : ℚ) ≤ z := by exact_mod_cast hz29
    have hz_e : 1 + 1 / (z : ℚ) ^ 2 ≤ 842 / 841 := by
      have hpow : (841 : ℚ) ≤ (z : ℚ) ^ 2 := by nlinarith
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 841) hpow
      linarith
    have hz_b : (z : ℚ) / ((z : ℚ) - 3) ≤ 29 / 26 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hb3 : betaZ z 3 = beta 3 := by dsimp only [betaZ]; rw [if_neg (by omega)]
    have hb7 : betaZ z 7 = beta 7 := by dsimp only [betaZ]; rw [if_neg (by omega)]
    have hb31 : betaZ z 31 ≤ beta 31 := by dsimp only [betaZ]; split_ifs <;> norm_num [beta]
    have hb127 : betaZ z 127 ≤ beta 127 := by dsimp only [betaZ]; split_ifs <;> norm_num [beta]
    have h1_pos : (0 : ℚ) ≤ betaZ z 3 := (betaZ_ge_one (by norm_num)).trans' (by norm_num)
    have h7_pos : (0 : ℚ) ≤ betaZ z 7 := (betaZ_ge_one (by norm_num)).trans' (by norm_num)
    have h31_pos : (0 : ℚ) ≤ betaZ z 31 := (betaZ_ge_one (by norm_num)).trans' (by norm_num)
    have h127_pos : (0 : ℚ) ≤ betaZ z 127 := (betaZ_ge_one (by norm_num)).trans' (by norm_num)
    have h31_le : betaZ z 3 * betaZ z 7 * betaZ z 31 * betaZ z 127 ≤
        beta 3 * beta 7 * beta 31 * beta 127 := by
      rw [hb3, hb7]
      have h12 : 0 ≤ beta 3 * beta 7 := by norm_num [beta]
      have h34 : betaZ z 31 * betaZ z 127 ≤ beta 31 * beta 127 :=
        mul_le_mul hb31 hb127 h127_pos (by norm_num [beta])
      have : beta 3 * beta 7 * (betaZ z 31 * betaZ z 127) ≤
          beta 3 * beta 7 * (beta 31 * beta 127) :=
        mul_le_mul_of_nonneg_left h34 h12
      linarith
    have hzb_pos : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
    have hmain_pos : (0 : ℚ) ≤ (betaZ z 3 * betaZ z 7 * betaZ z 31 * betaZ z 127) * (2048 / 2047) := by
      positivity
    have hmid : (betaZ z 3 * betaZ z 7 * betaZ z 31 * betaZ z 127) * (2048 / 2047) * ((z : ℚ) / ((z : ℚ) - 3)) ≤
        (beta 3 * beta 7 * beta 31 * beta 127) * (2048 / 2047) * (29 / 26) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h31_le (by norm_num)) hz_b hzb_pos
        (by norm_num [beta])
    have hleft : (1 + 1 / (2 : ℚ) ^ 10) * (1 + 1 / (z : ℚ) ^ 2) ≤ (1 + 1 / (2 : ℚ) ^ 10) * (842 / 841) :=
      mul_le_mul_of_nonneg_left hz_e (by norm_num)
    have htot := mul_le_mul hleft hmid (mul_nonneg hmain_pos hzb_pos) (by norm_num)
    have hlt2 : (1 + 1 / (2 : ℚ) ^ 10) * (842 / 841) * ((beta 3 * beta 7 * beta 31 * beta 127) * (2048 / 2047) * (29 / 26)) < 2 := by
      norm_num [beta]
    linarith

private theorem kill_small {m e z e0 : ℕ} {P : Finset ℕ} (S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz7 : 7 ≤ z) (hzP : z ∉ P)
    (h5P : 5 ∉ P) (hno3 : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (hm : 10 ≤ m) (he : e0 ≤ e)
    (hS : ∀ k ∈ Finset.Icc 1 6, (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ S)
    (hS_gt1 : ∀ q ∈ S, 2 ≤ q)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hnum : (1 + 1 / (2 : ℚ) ^ 10) * (1 + 1 / (z : ℚ) ^ e0) *
        ((betaZ z 3 * betaZ z 7 * betaZ z 31 * betaZ z 127) * (2048 / 2047) *
          ((∏ q ∈ S, betaZ z q) * (((64 * z : ℕ) : ℚ) / ((64 * z : ℕ) - 2)) *
            ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)))) < 2) :
    False := by
  refine graham_contra10 (e0 := e0) hP hz hz7 hzP h5P hno3 hm he E
    (fun L hLp hLz hLβ => zleaf_k6_bound hz hz7 S hS hLp hLz hLβ
      (fun q hq => betaZ_ge_one (hS_gt1 q hq))) hnum

end H4R3H1Proof

open H4R3H1Proof in
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main in
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3.H1 := by
  refine ⟨9, fun n hn z hz h7 hlt hs _ hz7 _ _ _ _ _ _ _ _ _ _ ho hf5 _ => ?_⟩
  by_cases ha : padicValNat 2 n ≤ 9
  · exact ha
  exfalso
  have ha10 : 10 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hz_dvd, hsimple⟩ := simple_of_unique_repeated hn0 hs
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hz_dvd, hn0⟩
  have hz2 : z ≠ 2 := ((hs z).mpr rfl).2.1
  have hzsq : z ^ 2 ∣ n := ((hs z).mpr rfl).2.2
  have he2 : 2 ≤ n.factorization z := (hz.pow_dvd_iff_le_factorization hn0).mp hzsq
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf hz2 hsimple
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have hzP : z ∉ P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self z)
  have h5P : 5 ∉ P := fun h => hf5 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  have hm10 : 10 ≤ n.factorization 2 := h2_eq ▸ ha10
  have hm_odd : n.factorization 2 % 2 = 1 := by
    rw [h2_eq]
    exact Nat.odd_iff.mp ho
  have h3m : 3 ∣ 2 ^ n.factorization 2 + 1 := three_dvd_two_pow_add_one hm_odd
  have hK := prime_dvd_prime_pow (e := n.factorization z) hz
  have hnz : 3 ∉ ({z} : Finset ℕ) := by simp; omega
  obtain ⟨-, -, -, S4, -, -, -, -⟩ := facts hP hK E
  have hno3 : ∀ p ∈ P, ¬ 3 ∣ p + 1 := S4 3 Nat.prime_three (by norm_num) hnz h3m
  by_cases hz29 : 29 ≤ z
  · exact kill_ge_29 hP hz hz29 hzP h5P hno3 hm10 he2 E
  · interval_cases z <;> first | (norm_num at hz; done) | skip
    · -- z = 7
      have he41 : 41 ≤ n.factorization 7 := (hz7 rfl).1
      exact kill_small {13, 223} hP hz (by norm_num) hzP h5P hno3 hm10 he41
        (fun k hk hp => by
          obtain ⟨hk1, hk6⟩ := Finset.mem_Icc.mp hk
          interval_cases k <;> first | (norm_num at hp; done) | norm_num)
        (by decide) E (by norm_num [betaZ, beta])
    · -- z = 11
      exact kill_small {43} hP hz (by norm_num) hzP h5P hno3 hm10 he2
        (fun k hk hp => by
          obtain ⟨hk1, hk6⟩ := Finset.mem_Icc.mp hk
          interval_cases k <;> first | (norm_num at hp; done) | norm_num)
        (by decide) E (by norm_num [betaZ, beta])
    · -- z = 13
      exact kill_small {103} hP hz (by norm_num) hzP h5P hno3 hm10 he2
        (fun k hk hp => by
          obtain ⟨hk1, hk6⟩ := Finset.mem_Icc.mp hk
          interval_cases k <;> first | (norm_num at hp; done) | norm_num)
        (by decide) E (by norm_num [betaZ, beta])
    · -- z = 17
      exact kill_small {67, 271, 1087} hP hz (by norm_num) hzP h5P hno3 hm10 he2
        (fun k hk hp => by
          obtain ⟨hk1, hk6⟩ := Finset.mem_Icc.mp hk
          interval_cases k <;> first | (norm_num at hp; done) | norm_num)
        (by decide) E (by norm_num [betaZ, beta])
    · -- z = 19
      exact kill_small {37, 151, 607} hP hz (by norm_num) hzP h5P hno3 hm10 he2
        (fun k hk hp => by
          obtain ⟨hk1, hk6⟩ := Finset.mem_Icc.mp hk
          interval_cases k <;> first | (norm_num at hp; done) | norm_num)
        (by decide) E (by norm_num [betaZ, beta])
    · -- z = 23
      exact kill_small {367, 1471} hP hz (by norm_num) hzP h5P hno3 hm10 he2
        (fun k hk hp => by
          obtain ⟨hk1, hk6⟩ := Finset.mem_Icc.mp hk
          interval_cases k <;> first | (norm_num at hp; done) | norm_num)
        (by decide) E (by norm_num [betaZ, beta])
