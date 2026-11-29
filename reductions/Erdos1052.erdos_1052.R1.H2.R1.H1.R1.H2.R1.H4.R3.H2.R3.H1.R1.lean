import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3
import Mathlib

/-!
# Elimination of 31 of 44 primes in R3.H2.R3.H1 (z % 3 = 1, 13 <= z <= 499, m % 4 = 2)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H1` from all 44 primes
`z ∈ [13, 499]` with `z % 3 = 1` to only the 13 remaining primes
`{13, 19, 31, 37, 43, 61, 79, 97, 103, 127, 139, 157, 229}`, split into three hypotheses:
- `H1`: `z ∈ {13, 19, 31, 37}`
- `H2`: `z ∈ {43, 61, 79, 97}`
- `H3`: `z ∈ {103, 127, 139, 157, 229}`

All 31 eliminated primes (`67, 73, 109, 151, 163, 181, 193, 199, 211, 223, 241, 271, 277, 283,
307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499`) close for
`22 ≤ padicValNat 2 n` via a single uniform 4-branch Mersenne weight theorem with `8191`
separated (`32768 / 32767`), `3 ≤ e` whenever `z % 5 ∈ {2, 3}`, and at most one `z`-leaf push.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H1
-- Credit: @jack-uf

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (mersenne_small tail_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen zleaf_bound
  fiber_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem balance_q {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
      ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < ((z ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hz.pos e
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * ((1 + z ^ e : ℕ) : ℚ) * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * ((z ^ e : ℕ) : ℚ) * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h
  have eprod : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [eprod]
  field_simp
  rw [pow_succ] at hcast
  linarith

private theorem lower_kill {m e z : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h2 : (2 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ))) : False := by
  have hb := balance_q hP hz E
  have hle : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hS (fun p _ => by positivity) (fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have ht : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
  have hzq : (0 : ℚ) < ((z ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hz.pos e
  have hK : (1 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) := by
    rw [le_div_iff₀ hzq, Nat.cast_add, Nat.cast_one]
    linarith
  have hP2 : (2 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := h2.trans hle
  have h3 : (1 + 1 / (2 : ℚ) ^ m) * 1 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have h4 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) * 2 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    mul_le_mul_of_nonneg_left hP2 (by positivity)
  linarith

private theorem five_dvd_two_pow_add_one {m : ℕ} (hm : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have h : (2 ^ (4 * j + 2) + 1) % 5 = 0 := by
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  exact Nat.dvd_of_mod_eq_zero h

private theorem setup5 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz7 : 7 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) :
    3 ∈ P ∧ 5 ∈ P ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, F2, F3, F4, -, -, -, -⟩ := facts hP hK E
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm
  have h5P : 5 ∈ P := F2 5 (by norm_num) (by norm_num) h5z h5
  have h3P : 3 ∈ P := F1 3 Nat.prime_three (by norm_num) h3z 5 h5P (by norm_num)
  exact ⟨h3P, h5P, F4 5 (by norm_num) (by norm_num) h5z h5,
    fun p hp h3 => F3 3 Nat.prime_three (by norm_num) h3z p hp 5 h5P h3 (by norm_num)⟩


private theorem three_le_of_not_five_dvd_sq {z e : ℕ} (hz5 : z % 5 = 2 ∨ z % 5 = 3)
    (he2 : 2 ≤ e) (h5 : ¬ 5 ∣ 1 + z ^ e) : 3 ≤ e := by
  by_contra hlt
  have he : e = 2 := by omega
  subst he
  apply h5
  have hmod : (1 + z ^ 2) % 5 = 0 := by
    rw [pow_two, Nat.add_mod, Nat.mul_mod]
    rcases hz5 with h | h <;> rw [h]
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem kk_le_const {z e b : ℕ} (hz : 1 ≤ z) (he : b ≤ e) :
    ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ (1 + (z : ℚ) ^ b) / (z : ℚ) ^ b := by
  have hab : z ^ b ≤ z ^ e := Nat.pow_le_pow_right hz he
  have ha0 : 0 < z ^ b := pow_pos hz b
  have hab' : ((z ^ b : ℕ) : ℚ) ≤ ((z ^ e : ℕ) : ℚ) := by exact_mod_cast hab
  have ha0' : (0 : ℚ) < ((z ^ b : ℕ) : ℚ) := by exact_mod_cast ha0
  have hcast : ((z ^ b : ℕ) : ℚ) = (z : ℚ) ^ b := by push_cast; rfl
  rw [← hcast, div_le_div_iff₀ (lt_of_lt_of_le ha0' hab') ha0', Nat.cast_add, Nat.cast_one]
  linarith

private theorem step_ge {c t p : ℕ} {wp bc : ℚ} (ht : 2 ≤ t) (htp : t ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti ht htp)) (by positivity)).trans hw

private theorem mersenne_small5 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 131071) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  by_cases h8 : q < 8191
  · rcases mersenne_small hq hk h8 with rfl | rfl | rfl | rfl <;> omega
  · have hk13 : 13 ≤ k := by
      by_contra h
      have : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hk17 : k < 17 := by
      by_contra h
      have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k
    · omega
    · have hq14 : q = 16383 := by omega
      subst hq14; norm_num at hq
    · have hq15 : q = 32767 := by omega
      subst hq15; norm_num at hq
    · have hq16 : q = 65535 := by omega
      subst hq16; norm_num at hq

private theorem mersenne_bound5 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 131071), β q ≤ β 3 * β 7 * β 31 * β 127 * β 8191 := by
    have hsub : L.filter (fun q => q < 131071) ⊆ ({3, 7, 31, 127, 8191} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small5 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2.1
      · exact h1.2.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤ 32768 / 32767 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 131071), q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hq
      exact ⟨h1', by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 131071), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d, e⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith
    positivity

private theorem child_cases_z {z N c : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcN : c ∣ N) (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ N → c ≤ c') :
    (∃ i, N = c * 2 ^ i) ∨ 2 * c * c ≤ N ∨ 2 * c * z ∣ N := by
  obtain ⟨k, rfl⟩ := hcN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo; rw [h] at h'; exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2c).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    by_cases hqz : (k / 2 ^ k.factorization 2).minFac = z
    · right
      have hzk : z ∣ k := hqz ▸ hqo.trans hok
      have hz2 : z ≠ 2 := hqz ▸ hq2
      have hzp : z.Prime := hqz ▸ hq
      have hcop2z : Nat.Coprime 2 z := (Nat.coprime_primes Nat.prime_two hzp).mpr (Ne.symm hz2)
      have h2zk : 2 * z ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2z h2k hzk
      have hmuld : c * (2 * z) ∣ c * k := Nat.mul_dvd_mul_left c h2zk
      have heq : 2 * c * z = c * (2 * z) := by ring
      rwa [heq]
    · left
      have hcq : c ≤ (k / 2 ^ k.factorization 2).minFac :=
        hmin _ hq hq2 hqz ((hqo.trans hok).mul_left c)
      have hco : c ≤ k / 2 ^ k.factorization 2 := hcq.trans (Nat.minFac_le hopos)
      calc 2 * c * c = c * (2 * c) := by ring
        _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hco)
        _ ≤ c * k := Nat.mul_le_mul_left _ h2o


private theorem R61_z {z p : ℕ} (hz : 29 ≤ z) (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 61 ≤ c') :
    487 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 61 * 2 ^ 3 ≤ 61 * 2 ^ i := Nat.mul_le_mul_left 61 h1
      omega
    have hp_eq : p = 61 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 11 ⟨11, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨81, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 61 * 29 ≤ 2 * 61 * z := Nat.mul_le_mul_left (2 * 61) hz
    clear h hz h2 hp2; omega

private theorem R127_z {z p : ℕ} (hz : 29 ≤ z) (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 127 ≤ c') :
    7365 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 127 * 2 ^ 6 ≤ 127 * 2 ^ i := Nat.mul_le_mul_left 127 h1
      omega
    have hp_eq : p = 127 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 11 ⟨23, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨169, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨203, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨677, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 17 ⟨239, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 127 * 29 ≤ 2 * 127 * z := Nat.mul_le_mul_left (2 * 127) hz
    clear h hz h2 hp2; omega

private theorem R103_no823_z {z p : ℕ} (hz : 29 ≤ z) (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 103 ≤ c') (hne0 : p ≠ 823) :
    5973 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 103 * 2 ^ 6 ≤ 103 * 2 ^ i := Nat.mul_le_mul_left 103 h1
      omega
    have hp_eq : p = 103 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨41, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨137, by omega⟩ with h | h <;> omega
    · rw [hp_eq] at hne0; norm_num at hne0
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨549, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨659, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 103 * 29 ≤ 2 * 103 * z := Nat.mul_le_mul_left (2 * 103) hz
    clear h hz h2 hp2 hne0; omega

private theorem R823_z {z p : ℕ} (hz : 29 ≤ z) (hp : p.Prime) (hd : 823 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 823 ≤ c') :
    47733 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 823 * 2 ^ 6 ≤ 823 * 2 ^ i := Nat.mul_le_mul_left 823 h1
      omega
    have hp_eq : p = 823 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨329, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨1097, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 29 ⟨227, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨4389, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨5267, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 823 * 29 ≤ 2 * 823 * z := Nat.mul_le_mul_left (2 * 823) hz
    clear h hz h2 hp2; omega

private theorem R8191_z {z p : ℕ} (hz : 29 ≤ z) (hp : p.Prime) (hd : 8191 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 8191 ≤ c') :
    16381 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have h1 : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi0
    have h2' : 8191 * 2 ^ 1 ≤ 8191 * 2 ^ i := Nat.mul_le_mul_left 8191 h1
    clear hz h2 hp2; omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 8191 * 29 ≤ 2 * 8191 * z := Nat.mul_le_mul_left (2 * 8191) hz
    clear h hz h2 hp2; omega

private theorem R397_z {z p : ℕ} (hz : 199 ≤ z) (hp : p.Prime) (hd : 397 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 397 ≤ c') :
    12703 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 397 * 2 ^ 5 ≤ 397 * 2 ^ i := Nat.mul_le_mul_left 397 h1
      omega
    have hp_eq : p = 397 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 13 ⟨61, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨529, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨635, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨2117, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 397 * 199 ≤ 2 * 397 * z := Nat.mul_le_mul_left (2 * 397) hz
    clear h hz h2 hp2; omega

private theorem R421_z {z p : ℕ} (hz : 211 ≤ z) (hp : p.Prime) (hd : 421 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 421 ≤ c') :
    53887 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 421 * 2 ^ 7 ≤ 421 * 2 ^ i := Nat.mul_le_mul_left 421 h1
      omega
    have hp_eq : p = 421 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 29 ⟨29, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨561, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 7 ⟨481, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨2245, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 19 ⟨709, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨8981, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 421 * 211 ≤ 2 * 421 * z := Nat.mul_le_mul_left (2 * 421) hz
    clear h hz h2 hp2; omega

private theorem R541_z {z p : ℕ} (hz : 271 ≤ z) (hp : p.Prime) (hd : 541 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 541 ≤ c') :
    4327 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 541 * 2 ^ 3 ≤ 541 * 2 ^ i := Nat.mul_le_mul_left 541 h1
      omega
    have hp_eq : p = 541 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 23 ⟨47, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨721, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 541 * 271 ≤ 2 * 541 * z := Nat.mul_le_mul_left (2 * 541) hz
    clear h hz h2 hp2; omega

private theorem R613_z {z p : ℕ} (hz : 307 ≤ z) (hp : p.Prime) (hd : 613 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 613 ≤ c') :
    4903 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 613 * 2 ^ 3 ≤ 613 * 2 ^ i := Nat.mul_le_mul_left 613 h1
      omega
    have hp_eq : p = 613 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨245, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨817, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 613 * 307 ≤ 2 * 613 * z := Nat.mul_le_mul_left (2 * 613) hz
    clear h hz h2 hp2; omega

private theorem R661_no1321_z {z p : ℕ} (hz : 331 ≤ z) (hp : p.Prime) (hd : 661 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 661 ≤ c') (hne0 : p ≠ 1321) :
    10575 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 4 := by
      by_contra hcon
      have h1 : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 661 * 2 ^ 4 ≤ 661 * 2 ^ i := Nat.mul_le_mul_left 661 h1
      omega
    have hp_eq : p = 661 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · rw [hp_eq] at hne0; norm_num at hne0
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨881, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 17 ⟨311, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 661 * 331 ≤ 2 * 661 * z := Nat.mul_le_mul_left (2 * 661) hz
    clear h hz h2 hp2 hne0; omega

private theorem R1321_z {z p : ℕ} (hz : 331 ≤ z) (hp : p.Prime) (hd : 1321 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 1321 ≤ c') :
    10567 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 1321 * 2 ^ 3 ≤ 1321 * 2 ^ i := Nat.mul_le_mul_left 1321 h1
      omega
    have hp_eq : p = 1321 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 19 ⟨139, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨1761, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 1321 * 331 ≤ 2 * 1321 * z := Nat.mul_le_mul_left (2 * 1321) hz
    clear h hz h2 hp2; omega

private theorem R673_z {z p : ℕ} (hz : 337 ≤ z) (hp : p.Prime) (hd : 673 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 673 ≤ c') :
    10767 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 4 := by
      by_contra hcon
      have h1 : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 673 * 2 ^ 4 ≤ 673 * 2 ^ i := Nat.mul_le_mul_left 673 h1
      omega
    have hp_eq : p = 673 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨269, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨897, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 7 ⟨769, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 673 * 337 ≤ 2 * 673 * z := Nat.mul_le_mul_left (2 * 673) hz
    clear h hz h2 hp2; omega

private theorem R733_z {z p : ℕ} (hz : 367 ≤ z) (hp : p.Prime) (hd : 733 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 733 ≤ c') :
    46911 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 733 * 2 ^ 6 ≤ 733 * 2 ^ i := Nat.mul_le_mul_left 733 h1
      omega
    have hp_eq : p = 733 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨293, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨977, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 11 ⟨533, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨3909, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨4691, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 733 * 367 ≤ 2 * 733 * z := Nat.mul_le_mul_left (2 * 733) hz
    clear h hz h2 hp2; omega

private theorem R757_z {z p : ℕ} (hz : 379 ≤ z) (hp : p.Prime) (hd : 757 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 757 ≤ c') :
    24223 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 757 * 2 ^ 5 ≤ 757 * 2 ^ i := Nat.mul_le_mul_left 757 h1
      omega
    have hp_eq : p = 757 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 17 ⟨89, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨1009, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨1211, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨4037, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 757 * 379 ≤ 2 * 757 * z := Nat.mul_le_mul_left (2 * 757) hz
    clear h hz h2 hp2; omega

private theorem R877_z {z p : ℕ} (hz : 439 ≤ z) (hp : p.Prime) (hd : 877 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 877 ≤ c') :
    1753 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have h1 : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi0
    have h2' : 877 * 2 ^ 1 ≤ 877 * 2 ^ i := Nat.mul_le_mul_left 877 h1
    clear hz h2 hp2; omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 877 * 439 ≤ 2 * 877 * z := Nat.mul_le_mul_left (2 * 877) hz
    clear h hz h2 hp2; omega

private theorem R997_z {z p : ℕ} (hz : 499 ≤ z) (hp : p.Prime) (hd : 997 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 997 ≤ c') :
    1993 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have h1 : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi0
    have h2' : 997 * 2 ^ 1 ≤ 997 * 2 ^ i := Nat.mul_le_mul_left 997 h1
    clear hz h2 hp2; omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 997 * 499 ≤ 2 * 997 * z := Nat.mul_le_mul_left (2 * 997) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R7_no13 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1) (h49 : ¬ 7 * 7 ∣ p + 1)
    (hne : p ≠ 13) : 223 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk_ub : k < 32 := by omega
  have hp_eq : p = 7 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h5; rw [hk]; norm_num; done)
    | (exfalso; apply h13; rw [hk]; norm_num; done)
    | (exfalso; apply h49; rw [hk]; norm_num; done)
    | (rw [hp_eq] at hp; norm_num at hp; done)

set_option maxHeartbeats 800000 in
private theorem R13_no103 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1)
    (h17 : ¬ 17 ∣ p + 1) (h43 : ¬ 43 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hne : p ≠ 103) : 1663 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd h3 h5 h7 h11 h17 h43 hsq hne hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have h26 : 26 ∣ p + 1 :=
    (show (26 : ℕ) = 2 * 13 by norm_num) ▸ Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 hd
  obtain ⟨k, hk⟩ := h26
  have hk_ub : k < 64 := by omega
  have hp_eq : p = 26 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h5; rw [hk]; norm_num; done)
    | (exfalso; apply h7; rw [hk]; norm_num; done)
    | (exfalso; apply h11; rw [hk]; norm_num; done)
    | (exfalso; apply h17; rw [hk]; norm_num; done)
    | (exfalso; apply h43; rw [hk]; norm_num; done)
    | (exfalso; apply hsq; rw [hk]; norm_num; done)
    | (rw [hp_eq] at hp; norm_num at hp; done)

set_option maxHeartbeats 800000 in
private theorem R31_no61 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hne : p ≠ 61) : 991 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk_ub : k < 32 := by omega
  have hp_eq : p = 31 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h5; rw [hk]; norm_num; done)
    | (exfalso; apply h7; rw [hk]; norm_num; done)
    | (exfalso; apply h13; rw [hk]; norm_num; done)
    | (rw [hp_eq] at hp; norm_num at hp; done)

private theorem master_z_q0 {m e z q0 : ℕ} {P : Finset ℕ} {Z_rest K_ub : ℚ}
    (hz : z.Prime) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m)
    (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191 ∧ 1 ≤ β q0)
    (hZrest : ∀ L : Finset ℕ, L ⊆ P →
      (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) →
      ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ Z_rest)
    (hKub : ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ K_ub)
    (hfin : (4194305 / 4194304 : ℚ) * (K_ub *
      (((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) * (β q0 * Z_rest))) < 2) :
    False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (pow_pos hz.pos e) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) :=
    mersenne_bound5 β _ (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd)))
      (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, hBq x (Finset.mem_filter.mp hx).1⟩)
      ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩
  have hZq0 : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x = q0), β x ≤ β q0 := by
    have hsub : (L.filter (fun x => z ∣ x + 1)).filter (fun x => x = q0) ⊆ ({q0} : Finset ℕ) :=
      fun x hx => by rw [Finset.mem_singleton]; exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx _ => by rw [Finset.mem_singleton.mp hx]; exact h1.2.2.2.2.2)
    rwa [Finset.prod_singleton] at h
  have hZrest_le : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0), β x ≤ Z_rest := by
    have hle : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0), β x ≤
        ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0),
          (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
        (fun x hx => hBq x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    exact hle.trans (hZrest L hLP hleaf)
  have hZ : ∏ x ∈ L.filter (fun x => z ∣ x + 1), β x ≤ β q0 * Z_rest := by
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => z ∣ x + 1))
      (fun x => x = q0) β]
    refine mul_le_mul hZq0 hZrest_le ?_ (by linarith [h1.2.2.2.2.2])
    exact Finset.prod_nonneg fun x hx =>
      (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le
  have hX : ∏ x ∈ L, β x ≤
      ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) * (β q0 * Z_rest) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    refine mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) ?_
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2.1]
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith [h1.2.2.2.2.1]
    positivity
  have h2m : 1 + 1 / (2 : ℚ) ^ m ≤ 4194305 / 4194304 := by
    have hp22 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 22 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
    norm_num at hp22 ⊢; linarith
  have hK0 : (0 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) := by positivity
  have hKub0 : (0 : ℚ) ≤ K_ub := hK0.trans hKub
  have hL0 : (0 : ℚ) ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have hKX : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) * ∏ x ∈ L, β x ≤
      K_ub * (((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) * (β q0 * Z_rest)) :=
    mul_le_mul hKub hX hL0 hKub0
  have hprod_le : (1 + 1 / (2 : ℚ) ^ m) * ((((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) * ∏ x ∈ L, β x) ≤
      (4194305 / 4194304 : ℚ) * (K_ub * (((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) * (β q0 * Z_rest))) :=
    mul_le_mul h2m hKX (mul_nonneg hK0 hL0) (by norm_num)
  linarith [mul_assoc (1 + 1 / (2 : ℚ) ^ m) (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) (∏ x ∈ L, β x)]


set_option maxHeartbeats 1600000 in
private theorem eliminate_m2_q01 {m e z q0 q1 : ℕ} {P : Finset ℕ} {bq0 bq1 R K_ub Z_rest : ℚ}
    (hz : z.Prime) (hz67 : 67 ≤ z) (hz499 : z ≤ 499) (hz103 : z ≠ 103) (hz127 : z ≠ 127)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (hq0_disj : q0 ∉ ({3, 5, 7, 13, 31, 61, 103, 127, 823, 8191} : Finset ℕ))
    (hq1_disj : q1 ∉ ({3, 5, 7, 13, 31, 61, 103, 127, 823, 8191} : Finset ℕ))
    (hq01 : q0 = 2 ∨ q0 ≠ q1)
    (hbq0_B : q0 ∈ P → 1 + 1 / (q0 : ℚ) ≤ bq0 ∧ bq0 ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1))
    (hbq1_B : q1 ∈ P → 1 + 1 / (q1 : ℚ) ≤ bq1 ∧ bq1 ≤ ((q1 : ℚ) + 1) / ((q1 : ℚ) - 1))
    (hbq0_1 : 1 ≤ bq0) (hbq1_1 : 1 ≤ bq1)
    (hstep_q0 : ∀ q ∈ P, q0 ∈ P → ∀ wq : ℚ, q0 ∣ q + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ q + 1 → q0 ≤ c') →
      (q = q1 → wq = bq1) → wq ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) → (1 + 1 / (q0 : ℚ)) * wq ≤ bq0)
    (hstep_q1 : ∀ q ∈ P, q1 ∈ P → ∀ wq : ℚ, q1 ∣ q + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ q + 1 → q1 ≤ c') →
      (q = q0 → wq = bq0) → wq ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) → (1 + 1 / (q1 : ℚ)) * wq ≤ bq1)
    (hZrest : ∀ L : Finset ℕ, L ⊆ P →
      (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) →
      ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ Z_rest)
    (hKub : ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ K_ub)
    (hR : R = K_ub * Z_rest)
    (hfin : (4194305 / 4194304 : ℚ) * (R * (bq0 *
      (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 *
        (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)))) < 2) :
    False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hZ0 : (0 : ℚ) ≤ Z_rest := by
    have h0 := hZrest ∅ (Finset.empty_subset P) (by simp)
    simp at h0; linarith
  have hK0 : (0 : ℚ) ≤ K_ub := le_trans (by positivity) hKub
  have hR0 : (0 : ℚ) ≤ R := by rw [hR]; exact mul_nonneg hK0 hZ0
  have hbq0_0 : (0 : ℚ) ≤ bq0 := by linarith
  have hq0_ne : ∀ r ∈ ({3, 5, 7, 13, 31, 61, 103, 127, 823, 8191} : Finset ℕ), q0 ≠ r :=
    fun r hr heq => hq0_disj (heq ▸ hr)
  have hq1_ne : ∀ r ∈ ({3, 5, 7, 13, 31, 61, 103, 127, 823, 8191} : Finset ℕ), q1 ≠ r :=
    fun r hr heq => hq1_disj (heq ▸ hr)
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h11z : (11 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h13z : (13 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h17z : (17 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h31z : (31 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h103z : (103 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h11 : 11 ∉ P := fun h => by have := T3 11 h (by norm_num); omega
  have h17 : 17 ∉ P := fun h => by have := T3 17 h (by norm_num); omega
  have h43 : 43 ∉ P := fun h => h11 (F1 11 (by norm_num) (by decide) h11z 43 h (by norm_num))
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by decide) h7z 13 h13 (by norm_num)
    have h31 : 31 ∉ P := fun h => lower_kill hP hz E (S := {3, 5, 7, 13, 31})
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
    by_cases h103 : 103 ∈ P
    · have h127 : 127 ∉ P := fun h => lower_kill hP hz E (S := {3, 5, 7, 13, 103, 127})
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
        (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
      by_cases h823 : 823 ∈ P
      · -- Branch C2: 13, 103, 823 ∈ P; 31, 127 ∉ P
        obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x =
            if x = 3 then 8 / 5
            else if x = 5 then 6 / 5
            else if x = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))
            else if x = 13 then 14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732)))
            else if x = 103 then 104 / 103 * (824 / 823 * (47734 / 47732))
            else if x = 823 then 824 / 823 * (47734 / 47732)
            else if x = 31 then 1
            else if x = 127 then 1
            else if x = 8191 then 8192 / 8191 * (16382 / 16380)
            else if x = q0 then bq0
            else if x = q1 then bq1
            else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
        have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
        have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
        have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732)))) := by rw [hβ]; norm_num
        have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))) := by rw [hβ]; norm_num
        have b103 : β 103 = 104 / 103 * (824 / 823 * (47734 / 47732)) := by rw [hβ]; norm_num
        have b823 : β 823 = 824 / 823 * (47734 / 47732) := by rw [hβ]; norm_num
        have b31 : β 31 = 1 := by rw [hβ]; norm_num
        have b127 : β 127 = 1 := by rw [hβ]; norm_num
        have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
        have bq0e : β q0 = bq0 := by
          rw [hβ, if_neg (hq0_ne 3 (by decide)), if_neg (hq0_ne 5 (by decide)),
            if_neg (hq0_ne 7 (by decide)), if_neg (hq0_ne 13 (by decide)),
            if_neg (hq0_ne 103 (by decide)), if_neg (hq0_ne 823 (by decide)),
            if_neg (hq0_ne 31 (by decide)), if_neg (hq0_ne 127 (by decide)),
            if_neg (hq0_ne 8191 (by decide)), if_pos rfl]
        have bq1e : q1 ∈ P → β q1 = bq1 := fun hq1P => by
          have hne : q1 ≠ q0 := fun heq => by
            rcases hq01 with h2 | hne'
            · exact (hP 2 (h2 ▸ heq ▸ hq1P)).2 rfl
            · exact hne' heq.symm
          rw [hβ, if_neg (hq1_ne 3 (by decide)), if_neg (hq1_ne 5 (by decide)),
            if_neg (hq1_ne 7 (by decide)), if_neg (hq1_ne 13 (by decide)),
            if_neg (hq1_ne 103 (by decide)), if_neg (hq1_ne 823 (by decide)),
            if_neg (hq1_ne 31 (by decide)), if_neg (hq1_ne 127 (by decide)),
            if_neg (hq1_ne 8191 (by decide)), if_neg hne, if_pos rfl]
        have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 823 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ q0 → c ≠ q1 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
          fun c e3 e5 e7 e13 e103 e823 e31 e127 e8191 eq0 eq1 => by
            rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e823, if_neg e31, if_neg e127, if_neg e8191, if_neg eq0, if_neg eq1]
        have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3
          · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5
          · subst e5; rw [b5]; norm_num
          by_cases e7 : p = 7
          · subst e7; rw [b7]; norm_num
          by_cases e13 : p = 13
          · subst e13; rw [b13]; norm_num
          by_cases e103 : p = 103
          · subst e103; rw [b103]; norm_num
          by_cases e823 : p = 823
          · subst e823; rw [b823]; norm_num
          by_cases e31 : p = 31
          · subst e31; exact absurd hp h31
          by_cases e127 : p = 127
          · subst e127; exact absurd hp h127
          by_cases e8191 : p = 8191
          · subst e8191; rw [b8191]; norm_num
          by_cases eq0 : p = q0
          · subst eq0; rw [bq0e]; exact hbq0_B hp
          by_cases eq1 : p = q1
          · subst eq1; rw [bq1e hp]; exact hbq1_B hp
          rw [bd p e3 e5 e7 e13 e103 e823 e31 e127 e8191 eq0 eq1]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
        refine master_z_q0 hz hP E hm β hB ?_ ?_ hZrest hKub ?_
        · intro q hq c hc hd hmin hne
          by_cases e3 : c = 3
          · subst e3; obtain rfl : q = 5 := T3 q hq hd; rw [b3, b5]; norm_num
          by_cases e5 : c = 5
          · subst e5; exact absurd hd (h5c q hq)
          by_cases e7 : c = 7
          · subst e7; obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) h7z q hq 13 h13 hd (by norm_num); rw [b7, b13]; norm_num
          by_cases e13 : c = 13
          · subst e13; obtain rfl : q = 103 := F3 13 (by norm_num) (by decide) h13z q hq 103 h103 hd (by norm_num); rw [b13, b103]; norm_num
          by_cases e103 : c = 103
          · subst e103; obtain rfl : q = 823 := F3 103 (by norm_num) (by decide) h103z q hq 823 h823 hd (by norm_num); rw [b103, b823]; norm_num
          by_cases e823 : c = 823
          · subst e823
            have hge : 47733 ≤ q := R823_z (by omega : 29 ≤ z) (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
            rw [b823]; exact step_ge (t := 47733) (by norm_num) hge (hB q hq).2 (by norm_num)
          by_cases e31 : c = 31
          · subst e31; exact absurd hc h31
          by_cases e127 : c = 127
          · subst e127; exact absurd hc h127
          by_cases e8191 : c = 8191
          · subst e8191
            have hge : 16381 ≤ q := R8191_z (by omega : 29 ≤ z) (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
            rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
          by_cases eq0 : c = q0
          · subst eq0; rw [bq0e]; exact hstep_q0 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq1e (h ▸ hq)) (hB q hq).2
          by_cases eq1 : c = q1
          · subst eq1; rw [bq1e hc]; exact hstep_q1 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq0e) (hB q hq).2
          exact absurd (bd c e3 e5 e7 e13 e103 e823 e31 e127 e8191 eq0 eq1) hne
        · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [bq0e]; exact hbq0_1⟩
        · rw [b3, b7, b31, b127, b8191, bq0e]
          calc (4194305 / 4194304 : ℚ) * (K_ub * (((8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) * (bq0 * Z_rest)))
              = (4194305 / 4194304 : ℚ) * ((K_ub * Z_rest) * (bq0 * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)))) := by ring
            _ < 2 := by rw [← hR]; exact hfin
      · -- Branch C1: 13, 103 ∈ P; 31, 127, 823 ∉ P
        obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x =
            if x = 3 then 8 / 5
            else if x = 5 then 6 / 5
            else if x = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (5974 / 5972)))
            else if x = 13 then 14 / 13 * (104 / 103 * (5974 / 5972))
            else if x = 103 then 104 / 103 * (5974 / 5972)
            else if x = 31 then 1
            else if x = 127 then 1
            else if x = 8191 then 8192 / 8191 * (16382 / 16380)
            else if x = q0 then bq0
            else if x = q1 then bq1
            else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
        have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
        have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
        have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (5974 / 5972))) := by rw [hβ]; norm_num
        have b13 : β 13 = 14 / 13 * (104 / 103 * (5974 / 5972)) := by rw [hβ]; norm_num
        have b103 : β 103 = 104 / 103 * (5974 / 5972) := by rw [hβ]; norm_num
        have b31 : β 31 = 1 := by rw [hβ]; norm_num
        have b127 : β 127 = 1 := by rw [hβ]; norm_num
        have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
        have bq0e : β q0 = bq0 := by
          rw [hβ, if_neg (hq0_ne 3 (by decide)), if_neg (hq0_ne 5 (by decide)),
            if_neg (hq0_ne 7 (by decide)), if_neg (hq0_ne 13 (by decide)),
            if_neg (hq0_ne 103 (by decide)), if_neg (hq0_ne 31 (by decide)),
            if_neg (hq0_ne 127 (by decide)), if_neg (hq0_ne 8191 (by decide)), if_pos rfl]
        have bq1e : q1 ∈ P → β q1 = bq1 := fun hq1P => by
          have hne : q1 ≠ q0 := fun heq => by
            rcases hq01 with h2 | hne'
            · exact (hP 2 (h2 ▸ heq ▸ hq1P)).2 rfl
            · exact hne' heq.symm
          rw [hβ, if_neg (hq1_ne 3 (by decide)), if_neg (hq1_ne 5 (by decide)),
            if_neg (hq1_ne 7 (by decide)), if_neg (hq1_ne 13 (by decide)),
            if_neg (hq1_ne 103 (by decide)), if_neg (hq1_ne 31 (by decide)),
            if_neg (hq1_ne 127 (by decide)), if_neg (hq1_ne 8191 (by decide)), if_neg hne, if_pos rfl]
        have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ q0 → c ≠ q1 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
          fun c e3 e5 e7 e13 e103 e31 e127 e8191 eq0 eq1 => by
            rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127, if_neg e8191, if_neg eq0, if_neg eq1]
        have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          intro p hp
          by_cases e3 : p = 3
          · subst e3; rw [b3]; norm_num
          by_cases e5 : p = 5
          · subst e5; rw [b5]; norm_num
          by_cases e7 : p = 7
          · subst e7; rw [b7]; norm_num
          by_cases e13 : p = 13
          · subst e13; rw [b13]; norm_num
          by_cases e103 : p = 103
          · subst e103; rw [b103]; norm_num
          by_cases e31 : p = 31
          · subst e31; exact absurd hp h31
          by_cases e127 : p = 127
          · subst e127; exact absurd hp h127
          by_cases e8191 : p = 8191
          · subst e8191; rw [b8191]; norm_num
          by_cases eq0 : p = q0
          · subst eq0; rw [bq0e]; exact hbq0_B hp
          by_cases eq1 : p = q1
          · subst eq1; rw [bq1e hp]; exact hbq1_B hp
          rw [bd p e3 e5 e7 e13 e103 e31 e127 e8191 eq0 eq1]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
        refine master_z_q0 hz hP E hm β hB ?_ ?_ hZrest hKub ?_
        · intro q hq c hc hd hmin hne
          by_cases e3 : c = 3
          · subst e3; obtain rfl : q = 5 := T3 q hq hd; rw [b3, b5]; norm_num
          by_cases e5 : c = 5
          · subst e5; exact absurd hd (h5c q hq)
          by_cases e7 : c = 7
          · subst e7; obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) h7z q hq 13 h13 hd (by norm_num); rw [b7, b13]; norm_num
          by_cases e13 : c = 13
          · subst e13; obtain rfl : q = 103 := F3 13 (by norm_num) (by decide) h13z q hq 103 h103 hd (by norm_num); rw [b13, b103]; norm_num
          by_cases e103 : c = 103
          · subst e103
            have hge : 5973 ≤ q := R103_no823_z (by omega : 29 ≤ z) (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) (fun h => h823 (h ▸ hq))
            rw [b103]; exact step_ge (t := 5973) (by norm_num) hge (hB q hq).2 (by norm_num)
          by_cases e31 : c = 31
          · subst e31; exact absurd hc h31
          by_cases e127 : c = 127
          · subst e127; exact absurd hc h127
          by_cases e8191 : c = 8191
          · subst e8191
            have hge : 16381 ≤ q := R8191_z (by omega : 29 ≤ z) (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
            rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
          by_cases eq0 : c = q0
          · subst eq0; rw [bq0e]; exact hstep_q0 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq1e (h ▸ hq)) (hB q hq).2
          by_cases eq1 : c = q1
          · subst eq1; rw [bq1e hc]; exact hstep_q1 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq0e) (hB q hq).2
          exact absurd (bd c e3 e5 e7 e13 e103 e31 e127 e8191 eq0 eq1) hne
        · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [bq0e]; exact hbq0_1⟩
        · rw [b3, b7, b31, b127, b8191, bq0e]
          have hcmp : ((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (104 / 103 * (5974 / 5972)))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767) ≤
              ((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767) := by norm_num
          have hle : (4194305 / 4194304 : ℚ) * (K_ub * (((8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * (5974 / 5972)))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) * (bq0 * Z_rest))) ≤
              (4194305 / 4194304 : ℚ) * (R * (bq0 * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)))) := by
            rw [hR]
            have h1' := mul_le_mul_of_nonneg_left hcmp (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 4194305 / 4194304) (mul_nonneg hK0 hZ0)) hbq0_0)
            calc _ = ((4194305 / 4194304 : ℚ) * (K_ub * Z_rest) * bq0) * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (104 / 103 * (5974 / 5972)))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) := by ring
              _ ≤ ((4194305 / 4194304 : ℚ) * (K_ub * Z_rest) * bq0) * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) := h1'
              _ = _ := by ring
          exact lt_of_le_of_lt hle hfin
    · -- Branch B: 13 ∈ P; 31, 103 ∉ P
      obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x =
          if x = 3 then 8 / 5
          else if x = 5 then 6 / 5
          else if x = 7 then 8 / 7 * (14 / 13 * (1664 / 1662))
          else if x = 13 then 14 / 13 * (1664 / 1662)
          else if x = 31 then 1
          else if x = 127 then 128 / 127 * (7366 / 7364)
          else if x = 8191 then 8192 / 8191 * (16382 / 16380)
          else if x = q0 then bq0
          else if x = q1 then bq1
          else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
      have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
      have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
      have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by rw [hβ]; norm_num
      have b13 : β 13 = 14 / 13 * (1664 / 1662) := by rw [hβ]; norm_num
      have b31 : β 31 = 1 := by rw [hβ]; norm_num
      have b127 : β 127 = 128 / 127 * (7366 / 7364) := by rw [hβ]; norm_num
      have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
      have bq0e : β q0 = bq0 := by
        rw [hβ, if_neg (hq0_ne 3 (by decide)), if_neg (hq0_ne 5 (by decide)),
          if_neg (hq0_ne 7 (by decide)), if_neg (hq0_ne 13 (by decide)),
          if_neg (hq0_ne 31 (by decide)), if_neg (hq0_ne 127 (by decide)),
          if_neg (hq0_ne 8191 (by decide)), if_pos rfl]
      have bq1e : q1 ∈ P → β q1 = bq1 := fun hq1P => by
        have hne : q1 ≠ q0 := fun heq => by
          rcases hq01 with h2 | hne'
          · exact (hP 2 (h2 ▸ heq ▸ hq1P)).2 rfl
          · exact hne' heq.symm
        rw [hβ, if_neg (hq1_ne 3 (by decide)), if_neg (hq1_ne 5 (by decide)),
          if_neg (hq1_ne 7 (by decide)), if_neg (hq1_ne 13 (by decide)),
          if_neg (hq1_ne 31 (by decide)), if_neg (hq1_ne 127 (by decide)),
          if_neg (hq1_ne 8191 (by decide)), if_neg hne, if_pos rfl]
      have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ q0 → c ≠ q1 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
        fun c e3 e5 e7 e13 e31 e127 e8191 eq0 eq1 => by
          rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127, if_neg e8191, if_neg eq0, if_neg eq1]
      have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3
        · subst e3; rw [b3]; norm_num
        by_cases e5 : p = 5
        · subst e5; rw [b5]; norm_num
        by_cases e7 : p = 7
        · subst e7; rw [b7]; norm_num
        by_cases e13 : p = 13
        · subst e13; rw [b13]; norm_num
        by_cases e31 : p = 31
        · subst e31; exact absurd hp h31
        by_cases e127 : p = 127
        · subst e127; rw [b127]; norm_num
        by_cases e8191 : p = 8191
        · subst e8191; rw [b8191]; norm_num
        by_cases eq0 : p = q0
        · subst eq0; rw [bq0e]; exact hbq0_B hp
        by_cases eq1 : p = q1
        · subst eq1; rw [bq1e hp]; exact hbq1_B hp
        rw [bd p e3 e5 e7 e13 e31 e127 e8191 eq0 eq1]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
      refine master_z_q0 hz hP E hm β hB ?_ ?_ hZrest hKub ?_
      · intro q hq c hc hd hmin hne
        by_cases e3 : c = 3
        · subst e3; obtain rfl : q = 5 := T3 q hq hd; rw [b3, b5]; norm_num
        by_cases e5 : c = 5
        · subst e5; exact absurd hd (h5c q hq)
        by_cases e7 : c = 7
        · subst e7; obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) h7z q hq 13 h13 hd (by norm_num); rw [b7, b13]; norm_num
        by_cases e13 : c = 13
        · subst e13
          have h43z : (43 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
          have hge : 1663 ≤ q := R13_no103 (hP q hq).1 hd
            (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
            (h5c q hq)
            (fun h => by have := hmin 7 (by norm_num) (by decide) h7z h; omega)
            (fun h => by have := hmin 11 (by norm_num) (by decide) h11z h; omega)
            (fun h => h17 (F1 17 (by norm_num) (by decide) h17z q hq h))
            (fun h => h43 (F1 43 (by norm_num) (by decide) h43z q hq h))
            (F6 13 (by norm_num) (by decide) h13z q hq)
            (fun h => h103 (h ▸ hq))
          rw [b13]; exact step_ge (t := 1663) (by norm_num) hge (hB q hq).2 (by norm_num)
        by_cases e31 : c = 31
        · subst e31; exact absurd hc h31
        by_cases e127 : c = 127
        · subst e127
          have hge : 7365 ≤ q := R127_z (by omega : 29 ≤ z) (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
          rw [b127]; exact step_ge (t := 7365) (by norm_num) hge (hB q hq).2 (by norm_num)
        by_cases e8191 : c = 8191
        · subst e8191
          have hge : 16381 ≤ q := R8191_z (by omega : 29 ≤ z) (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
          rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
        by_cases eq0 : c = q0
        · subst eq0; rw [bq0e]; exact hstep_q0 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq1e (h ▸ hq)) (hB q hq).2
        by_cases eq1 : c = q1
        · subst eq1; rw [bq1e hc]; exact hstep_q1 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq0e) (hB q hq).2
        exact absurd (bd c e3 e5 e7 e13 e31 e127 e8191 eq0 eq1) hne
      · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [bq0e]; exact hbq0_1⟩
      · rw [b3, b7, b31, b127, b8191, bq0e]
        have hcmp : ((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 * (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767) ≤
            ((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767) := by norm_num
        have hle : (4194305 / 4194304 : ℚ) * (K_ub * (((8 / 5 * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 * (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) * (bq0 * Z_rest))) ≤
            (4194305 / 4194304 : ℚ) * (R * (bq0 * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)))) := by
          rw [hR]
          have h1' := mul_le_mul_of_nonneg_left hcmp (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 4194305 / 4194304) (mul_nonneg hK0 hZ0)) hbq0_0)
          calc _ = ((4194305 / 4194304 : ℚ) * (K_ub * Z_rest) * bq0) * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 * (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) := by ring
            _ ≤ ((4194305 / 4194304 : ℚ) * (K_ub * Z_rest) * bq0) * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) := h1'
            _ = _ := by ring
        exact lt_of_le_of_lt hle hfin
  · -- Branch A: 13 ∉ P
    obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x =
        if x = 3 then 8 / 5
        else if x = 5 then 6 / 5
        else if x = 7 then 8 / 7 * (224 / 222)
        else if x = 31 then 32 / 31 * (62 / 61 * (488 / 486))
        else if x = 61 then 62 / 61 * (488 / 486)
        else if x = 127 then 128 / 127 * (7366 / 7364)
        else if x = 8191 then 8192 / 8191 * (16382 / 16380)
        else if x = q0 then bq0
        else if x = q1 then bq1
        else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
    have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
    have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
    have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
    have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by rw [hβ]; norm_num
    have b61 : β 61 = 62 / 61 * (488 / 486) := by rw [hβ]; norm_num
    have b127 : β 127 = 128 / 127 * (7366 / 7364) := by rw [hβ]; norm_num
    have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
    have bq0e : β q0 = bq0 := by
      rw [hβ, if_neg (hq0_ne 3 (by decide)), if_neg (hq0_ne 5 (by decide)),
        if_neg (hq0_ne 7 (by decide)), if_neg (hq0_ne 31 (by decide)),
        if_neg (hq0_ne 61 (by decide)), if_neg (hq0_ne 127 (by decide)),
        if_neg (hq0_ne 8191 (by decide)), if_pos rfl]
    have bq1e : q1 ∈ P → β q1 = bq1 := fun hq1P => by
      have hne : q1 ≠ q0 := fun heq => by
        rcases hq01 with h2 | hne'
        · exact (hP 2 (h2 ▸ heq ▸ hq1P)).2 rfl
        · exact hne' heq.symm
      rw [hβ, if_neg (hq1_ne 3 (by decide)), if_neg (hq1_ne 5 (by decide)),
        if_neg (hq1_ne 7 (by decide)), if_neg (hq1_ne 31 (by decide)),
        if_neg (hq1_ne 61 (by decide)), if_neg (hq1_ne 127 (by decide)),
        if_neg (hq1_ne 8191 (by decide)), if_neg hne, if_pos rfl]
    have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 31 → c ≠ 61 → c ≠ 127 → c ≠ 8191 → c ≠ q0 → c ≠ q1 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
      fun c e3 e5 e7 e31 e61 e127 e8191 eq0 eq1 => by
        rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e61, if_neg e127, if_neg e8191, if_neg eq0, if_neg eq1]
    have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3
      · subst e3; rw [b3]; norm_num
      by_cases e5 : p = 5
      · subst e5; rw [b5]; norm_num
      by_cases e7 : p = 7
      · subst e7; rw [b7]; norm_num
      by_cases e31 : p = 31
      · subst e31; rw [b31]; norm_num
      by_cases e61 : p = 61
      · subst e61; rw [b61]; norm_num
      by_cases e127 : p = 127
      · subst e127; rw [b127]; norm_num
      by_cases e8191 : p = 8191
      · subst e8191; rw [b8191]; norm_num
      by_cases eq0 : p = q0
      · subst eq0; rw [bq0e]; exact hbq0_B hp
      by_cases eq1 : p = q1
      · subst eq1; rw [bq1e hp]; exact hbq1_B hp
      rw [bd p e3 e5 e7 e31 e61 e127 e8191 eq0 eq1]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    refine master_z_q0 hz hP E hm β hB ?_ ?_ hZrest hKub ?_
    · intro q hq c hc hd hmin hne
      by_cases e3 : c = 3
      · subst e3; obtain rfl : q = 5 := T3 q hq hd; rw [b3, b5]; norm_num
      by_cases e5 : c = 5
      · subst e5; exact absurd hd (h5c q hq)
      by_cases e7 : c = 7
      · subst e7
        have hge : 223 ≤ q := R7_no13 (hP q hq).1 hd
          (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
          (h5c q hq)
          (fun h => h13 (F1 13 (by norm_num) (by decide) h13z q hq h))
          (F6 7 (by norm_num) (by decide) h7z q hq)
          (fun h => h13 (h ▸ hq))
        rw [b7]; exact step_ge (t := 223) (by norm_num) hge (hB q hq).2 (by norm_num)
      by_cases e31 : c = 31
      · subst e31
        by_cases h61 : 61 ∈ P
        · obtain rfl : q = 61 := F3 31 (by norm_num) (by decide) h31z q hq 61 h61 hd (by norm_num)
          rw [b31, b61]; norm_num
        · have hge : 991 ≤ q := R31_no61 (hP q hq).1 hd
            (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
            (h5c q hq)
            (fun h => by have := hmin 7 (by norm_num) (by decide) h7z h; omega)
            (fun h => by have := hmin 13 (by norm_num) (by decide) h13z h; omega)
            (fun h => h61 (h ▸ hq))
          rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB q hq).2 (by norm_num)
      by_cases e61 : c = 61
      · subst e61
        have hge : 487 ≤ q := R61_z (by omega : 29 ≤ z) (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
        rw [b61]; exact step_ge (t := 487) (by norm_num) hge (hB q hq).2 (by norm_num)
      by_cases e127 : c = 127
      · subst e127
        have hge : 7365 ≤ q := R127_z (by omega : 29 ≤ z) (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
        rw [b127]; exact step_ge (t := 7365) (by norm_num) hge (hB q hq).2 (by norm_num)
      by_cases e8191 : c = 8191
      · subst e8191
        have hge : 16381 ≤ q := R8191_z (by omega : 29 ≤ z) (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
        rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
      by_cases eq0 : c = q0
      · subst eq0; rw [bq0e]; exact hstep_q0 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq1e (h ▸ hq)) (hB q hq).2
      by_cases eq1 : c = q1
      · subst eq1; rw [bq1e hc]; exact hstep_q1 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq0e) (hB q hq).2
      exact absurd (bd c e3 e5 e7 e31 e61 e127 e8191 eq0 eq1) hne
    · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [bq0e]; exact hbq0_1⟩
    · rw [b3, b7, b31, b127, b8191, bq0e]
      have hcmp : ((8 / 5 : ℚ) * (8 / 7 * (224 / 222)) * (32 / 31 * (62 / 61 * (488 / 486))) * (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767) ≤
          ((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767) := by norm_num
      have hle : (4194305 / 4194304 : ℚ) * (K_ub * (((8 / 5 * (8 / 7 * (224 / 222)) * (32 / 31 * (62 / 61 * (488 / 486))) * (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) * (bq0 * Z_rest))) ≤
          (4194305 / 4194304 : ℚ) * (R * (bq0 * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)))) := by
        rw [hR]
        have h1' := mul_le_mul_of_nonneg_left hcmp (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 4194305 / 4194304) (mul_nonneg hK0 hZ0)) hbq0_0)
        calc _ = ((4194305 / 4194304 : ℚ) * (K_ub * Z_rest) * bq0) * (((8 / 5 : ℚ) * (8 / 7 * (224 / 222)) * (32 / 31 * (62 / 61 * (488 / 486))) * (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) := by ring
          _ ≤ ((4194305 / 4194304 : ℚ) * (K_ub * Z_rest) * bq0) * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) := h1'
          _ = _ := by ring
      exact lt_of_le_of_lt hle hfin


private theorem zleaf_67 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 67) :
    ∏ x ∈ (L.filter (fun x => 67 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (300763 / 300760 : ℚ) * ((4489 / 4487) * (536 / 534)) := by
  have hz : Nat.Prime 67 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 67 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 67 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 67 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 67 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 67) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (67 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 67 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      300763 / 300760 := by
    have h := zleaf_bound (z := 67) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 67 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (67 ^ 3 : ℕ) = 67 ^ 2 * 67 by ring] at h3
          exact hzpow k ((by norm_num : (67 : ℕ) ∣ 67 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (67 ^ 3 : ℕ) = 67 * 67 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 67 ^ 3 ∣ x + 1)).filter (fun x => 67 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 4489 / 4487 := by
    have h := fiber_bound (u := 67 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 67 ^ 3 ∣ x + 1)).filter (fun x => 67 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 67 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 67 ^ 3 ∣ x + 1)).filter (fun x => ¬ 67 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 536 / 534 := by
    have h := fiber_bound (u := 2 ^ 3 * 67) (by norm_num)
      ((S.filter (fun x => ¬ 67 ^ 3 ∣ x + 1)).filter (fun x => ¬ 67 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 67 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 4 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 67 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 67 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 67 ^ 3 ∣ x + 1))
    (fun x => 67 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_67 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 67 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 67 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 67 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 67) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 67) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (300764 / 300763 : ℚ) * ((300763 / 300760) * ((4489 / 4487) * (536 / 534))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_67 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 67) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_73 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 73) :
    ∏ x ∈ (L.filter (fun x => 73 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (389017 / 389014 : ℚ) * ((5329 / 5327) * (584 / 582)) := by
  have hz : Nat.Prime 73 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 73 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 73 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 73 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 73 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 73) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (73 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 73 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      389017 / 389014 := by
    have h := zleaf_bound (z := 73) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 73 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (73 ^ 3 : ℕ) = 73 ^ 2 * 73 by ring] at h3
          exact hzpow k ((by norm_num : (73 : ℕ) ∣ 73 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (73 ^ 3 : ℕ) = 73 * 73 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 73 ^ 3 ∣ x + 1)).filter (fun x => 73 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 5329 / 5327 := by
    have h := fiber_bound (u := 73 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 73 ^ 3 ∣ x + 1)).filter (fun x => 73 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 73 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 73 ^ 3 ∣ x + 1)).filter (fun x => ¬ 73 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 584 / 582 := by
    have h := fiber_bound (u := 2 ^ 3 * 73) (by norm_num)
      ((S.filter (fun x => ¬ 73 ^ 3 ∣ x + 1)).filter (fun x => ¬ 73 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 73 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 4 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 73 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 73 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 73 ^ 3 ∣ x + 1))
    (fun x => 73 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_73 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 73 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 73 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 73 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 73) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 73) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (389018 / 389017 : ℚ) * ((389017 / 389014) * ((5329 / 5327) * (584 / 582))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_73 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 73) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_109 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 109) :
    ∏ x ∈ (L.filter (fun x => 109 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (1295029 / 1295026 : ℚ) * ((11881 / 11879) * (872 / 870)) := by
  have hz : Nat.Prime 109 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 109 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 109 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 109 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 109 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 109) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (109 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 109 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      1295029 / 1295026 := by
    have h := zleaf_bound (z := 109) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 109 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (109 ^ 3 : ℕ) = 109 ^ 2 * 109 by ring] at h3
          exact hzpow k ((by norm_num : (109 : ℕ) ∣ 109 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (109 ^ 3 : ℕ) = 109 * 109 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 109 ^ 3 ∣ x + 1)).filter (fun x => 109 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 11881 / 11879 := by
    have h := fiber_bound (u := 109 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 109 ^ 3 ∣ x + 1)).filter (fun x => 109 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 109 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 109 ^ 3 ∣ x + 1)).filter (fun x => ¬ 109 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 872 / 870 := by
    have h := fiber_bound (u := 2 ^ 3 * 109) (by norm_num)
      ((S.filter (fun x => ¬ 109 ^ 3 ∣ x + 1)).filter (fun x => ¬ 109 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 109 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 4 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 109 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 109 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 109 ^ 3 ∣ x + 1))
    (fun x => 109 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_109 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 109 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 109 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 109 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 109) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (11882 / 11881 : ℚ) * ((1295029 / 1295026) * ((11881 / 11879) * (872 / 870))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_109 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 109) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_151 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 151) :
    ∏ x ∈ (L.filter (fun x => 151 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (3442951 / 3442948 : ℚ) * ((22801 / 22799) * (604 / 602)) := by
  have hz : Nat.Prime 151 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 151 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 151 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 151 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 151 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 151) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (151 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 151 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      3442951 / 3442948 := by
    have h := zleaf_bound (z := 151) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 151 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (151 ^ 3 : ℕ) = 151 ^ 2 * 151 by ring] at h3
          exact hzpow k ((by norm_num : (151 : ℕ) ∣ 151 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (151 ^ 3 : ℕ) = 151 * 151 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 151 ^ 3 ∣ x + 1)).filter (fun x => 151 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 22801 / 22799 := by
    have h := fiber_bound (u := 151 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 151 ^ 3 ∣ x + 1)).filter (fun x => 151 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 151 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 151 ^ 3 ∣ x + 1)).filter (fun x => ¬ 151 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 604 / 602 := by
    have h := fiber_bound (u := 2 ^ 2 * 151) (by norm_num)
      ((S.filter (fun x => ¬ 151 ^ 3 ∣ x + 1)).filter (fun x => ¬ 151 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 151 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 151 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 151 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 151 ^ 3 ∣ x + 1))
    (fun x => 151 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_151 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 151 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 151 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 151 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 151) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (22802 / 22801 : ℚ) * ((3442951 / 3442948) * ((22801 / 22799) * (604 / 602))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_151 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 151) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_163 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 163) :
    ∏ x ∈ (L.filter (fun x => 163 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (4330747 / 4330744 : ℚ) * ((26569 / 26567) * (652 / 650)) := by
  have hz : Nat.Prime 163 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 163 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 163 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 163 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 163 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 163) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (163 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 163 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      4330747 / 4330744 := by
    have h := zleaf_bound (z := 163) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 163 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (163 ^ 3 : ℕ) = 163 ^ 2 * 163 by ring] at h3
          exact hzpow k ((by norm_num : (163 : ℕ) ∣ 163 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (163 ^ 3 : ℕ) = 163 * 163 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 163 ^ 3 ∣ x + 1)).filter (fun x => 163 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 26569 / 26567 := by
    have h := fiber_bound (u := 163 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 163 ^ 3 ∣ x + 1)).filter (fun x => 163 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 163 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 163 ^ 3 ∣ x + 1)).filter (fun x => ¬ 163 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 652 / 650 := by
    have h := fiber_bound (u := 2 ^ 2 * 163) (by norm_num)
      ((S.filter (fun x => ¬ 163 ^ 3 ∣ x + 1)).filter (fun x => ¬ 163 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 163 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 163 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 163 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 163 ^ 3 ∣ x + 1))
    (fun x => 163 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_163 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 163 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 163 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 163 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 163) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 163) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (4330748 / 4330747 : ℚ) * ((4330747 / 4330744) * ((26569 / 26567) * (652 / 650))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_163 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 163) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_181 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 181) :
    ∏ x ∈ (L.filter (fun x => 181 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (5929741 / 5929738 : ℚ) * ((32761 / 32759) * (724 / 722)) := by
  have hz : Nat.Prime 181 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 181 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 181 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 181 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 181 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 181) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (181 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 181 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      5929741 / 5929738 := by
    have h := zleaf_bound (z := 181) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 181 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (181 ^ 3 : ℕ) = 181 ^ 2 * 181 by ring] at h3
          exact hzpow k ((by norm_num : (181 : ℕ) ∣ 181 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (181 ^ 3 : ℕ) = 181 * 181 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 181 ^ 3 ∣ x + 1)).filter (fun x => 181 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 32761 / 32759 := by
    have h := fiber_bound (u := 181 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 181 ^ 3 ∣ x + 1)).filter (fun x => 181 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 181 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 181 ^ 3 ∣ x + 1)).filter (fun x => ¬ 181 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 724 / 722 := by
    have h := fiber_bound (u := 2 ^ 2 * 181) (by norm_num)
      ((S.filter (fun x => ¬ 181 ^ 3 ∣ x + 1)).filter (fun x => ¬ 181 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 181 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 181 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 181 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 181 ^ 3 ∣ x + 1))
    (fun x => 181 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_181 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 181 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 181 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 181 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 181) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (32762 / 32761 : ℚ) * ((5929741 / 5929738) * ((32761 / 32759) * (724 / 722))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_181 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 181) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_193 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 193) :
    ∏ x ∈ (L.filter (fun x => 193 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (7189057 / 7189054 : ℚ) * ((37249 / 37247) * (772 / 770)) := by
  have hz : Nat.Prime 193 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 193 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 193 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 193 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 193 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 193) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (193 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 193 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      7189057 / 7189054 := by
    have h := zleaf_bound (z := 193) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 193 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (193 ^ 3 : ℕ) = 193 ^ 2 * 193 by ring] at h3
          exact hzpow k ((by norm_num : (193 : ℕ) ∣ 193 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (193 ^ 3 : ℕ) = 193 * 193 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 193 ^ 3 ∣ x + 1)).filter (fun x => 193 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 37249 / 37247 := by
    have h := fiber_bound (u := 193 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 193 ^ 3 ∣ x + 1)).filter (fun x => 193 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 193 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 193 ^ 3 ∣ x + 1)).filter (fun x => ¬ 193 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 772 / 770 := by
    have h := fiber_bound (u := 2 ^ 2 * 193) (by norm_num)
      ((S.filter (fun x => ¬ 193 ^ 3 ∣ x + 1)).filter (fun x => ¬ 193 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 193 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 193 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 193 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 193 ^ 3 ∣ x + 1))
    (fun x => 193 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_193 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 193 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 193 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 193 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 193) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 193) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (7189058 / 7189057 : ℚ) * ((7189057 / 7189054) * ((37249 / 37247) * (772 / 770))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_193 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 193) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_199 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 199) :
    ∏ x ∈ (L.filter (fun x => 199 ∣ x + 1)).filter (fun x => x ≠ 397),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (7880599 / 7880596 : ℚ) * ((39601 / 39599) * (1592 / 1590)) := by
  have hz : Nat.Prime 199 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 199 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 199 ∣ x + 1)).filter (fun x => x ≠ 397)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 199 ∣ x + 1 ∧ x ≠ 397 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 199 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 199) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (199 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 199 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      7880599 / 7880596 := by
    have h := zleaf_bound (z := 199) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 199 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (199 ^ 3 : ℕ) = 199 ^ 2 * 199 by ring] at h3
          exact hzpow k ((by norm_num : (199 : ℕ) ∣ 199 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (199 ^ 3 : ℕ) = 199 * 199 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 199 ^ 3 ∣ x + 1)).filter (fun x => 199 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 39601 / 39599 := by
    have h := fiber_bound (u := 199 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 199 ^ 3 ∣ x + 1)).filter (fun x => 199 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 199 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 199 ^ 3 ∣ x + 1)).filter (fun x => ¬ 199 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 1592 / 1590 := by
    have h := fiber_bound (u := 2 ^ 3 * 199) (by norm_num)
      ((S.filter (fun x => ¬ 199 ^ 3 ∣ x + 1)).filter (fun x => ¬ 199 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 199 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 4 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 199 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 199 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 199 ^ 3 ∣ x + 1))
    (fun x => 199 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_199 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 199 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 199 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 199 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 199) (q0 := 397) (q1 := 2) (bq0 := 398 / 397 * (12704 / 12702)) (bq1 := 1)
    (R := (39602 / 39601 : ℚ) * ((7880599 / 7880596) * ((39601 / 39599) * (1592 / 1590))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 12703 ≤ q := R397_z (z := 199) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 12703) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_199 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 199) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_211 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 211) :
    ∏ x ∈ (L.filter (fun x => 211 ∣ x + 1)).filter (fun x => x ≠ 421),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (9393931 / 9393928 : ℚ) * ((44521 / 44519) * (1688 / 1686)) := by
  have hz : Nat.Prime 211 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 211 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 211 ∣ x + 1)).filter (fun x => x ≠ 421)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 211 ∣ x + 1 ∧ x ≠ 421 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 211 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 211) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (211 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 211 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      9393931 / 9393928 := by
    have h := zleaf_bound (z := 211) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 211 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (211 ^ 3 : ℕ) = 211 ^ 2 * 211 by ring] at h3
          exact hzpow k ((by norm_num : (211 : ℕ) ∣ 211 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (211 ^ 3 : ℕ) = 211 * 211 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 211 ^ 3 ∣ x + 1)).filter (fun x => 211 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 44521 / 44519 := by
    have h := fiber_bound (u := 211 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 211 ^ 3 ∣ x + 1)).filter (fun x => 211 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 211 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 211 ^ 3 ∣ x + 1)).filter (fun x => ¬ 211 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 1688 / 1686 := by
    have h := fiber_bound (u := 2 ^ 3 * 211) (by norm_num)
      ((S.filter (fun x => ¬ 211 ^ 3 ∣ x + 1)).filter (fun x => ¬ 211 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 211 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 4 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 211 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 211 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 211 ^ 3 ∣ x + 1))
    (fun x => 211 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_211 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 211 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 211 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 211 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 211) (q0 := 421) (q1 := 2) (bq0 := 422 / 421 * (53888 / 53886)) (bq1 := 1)
    (R := (44522 / 44521 : ℚ) * ((9393931 / 9393928) * ((44521 / 44519) * (1688 / 1686))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 53887 ≤ q := R421_z (z := 211) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 53887) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_211 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 211) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_223 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 223) :
    ∏ x ∈ (L.filter (fun x => 223 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (11089567 / 11089564 : ℚ) * ((49729 / 49727) * (892 / 890)) := by
  have hz : Nat.Prime 223 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 223 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 223 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 223 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 223 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 223) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (223 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 223 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      11089567 / 11089564 := by
    have h := zleaf_bound (z := 223) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 223 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (223 ^ 3 : ℕ) = 223 ^ 2 * 223 by ring] at h3
          exact hzpow k ((by norm_num : (223 : ℕ) ∣ 223 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (223 ^ 3 : ℕ) = 223 * 223 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 223 ^ 3 ∣ x + 1)).filter (fun x => 223 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 49729 / 49727 := by
    have h := fiber_bound (u := 223 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 223 ^ 3 ∣ x + 1)).filter (fun x => 223 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 223 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 223 ^ 3 ∣ x + 1)).filter (fun x => ¬ 223 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 892 / 890 := by
    have h := fiber_bound (u := 2 ^ 2 * 223) (by norm_num)
      ((S.filter (fun x => ¬ 223 ^ 3 ∣ x + 1)).filter (fun x => ¬ 223 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 223 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 223 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 223 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 223 ^ 3 ∣ x + 1))
    (fun x => 223 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_223 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 223 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 223 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 223 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 223) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 223) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (11089568 / 11089567 : ℚ) * ((11089567 / 11089564) * ((49729 / 49727) * (892 / 890))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_223 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 223) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_241 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 241) :
    ∏ x ∈ (L.filter (fun x => 241 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (13997521 / 13997518 : ℚ) * ((58081 / 58079) * (482 / 480)) := by
  have hz : Nat.Prime 241 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 241 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 241 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 241 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 241 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 241) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (241 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 241 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      13997521 / 13997518 := by
    have h := zleaf_bound (z := 241) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 241 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (241 ^ 3 : ℕ) = 241 ^ 2 * 241 by ring] at h3
          exact hzpow k ((by norm_num : (241 : ℕ) ∣ 241 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (241 ^ 3 : ℕ) = 241 * 241 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 241 ^ 3 ∣ x + 1)).filter (fun x => 241 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 58081 / 58079 := by
    have h := fiber_bound (u := 241 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 241 ^ 3 ∣ x + 1)).filter (fun x => 241 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 241 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 241 ^ 3 ∣ x + 1)).filter (fun x => ¬ 241 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 482 / 480 := by
    have h := fiber_bound (u := 2 ^ 1 * 241) (by norm_num)
      ((S.filter (fun x => ¬ 241 ^ 3 ∣ x + 1)).filter (fun x => ¬ 241 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 241 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 241 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 241 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 241 ^ 3 ∣ x + 1))
    (fun x => 241 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_241 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 241 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 241 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 241 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 241) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (58082 / 58081 : ℚ) * ((13997521 / 13997518) * ((58081 / 58079) * (482 / 480))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_241 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 241) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_271 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 271) :
    ∏ x ∈ (L.filter (fun x => 271 ∣ x + 1)).filter (fun x => x ≠ 541),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (19902511 / 19902508 : ℚ) * ((73441 / 73439) * (1084 / 1082)) := by
  have hz : Nat.Prime 271 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 271 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 271 ∣ x + 1)).filter (fun x => x ≠ 541)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 271 ∣ x + 1 ∧ x ≠ 541 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 271 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 271) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (271 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 271 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      19902511 / 19902508 := by
    have h := zleaf_bound (z := 271) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 271 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (271 ^ 3 : ℕ) = 271 ^ 2 * 271 by ring] at h3
          exact hzpow k ((by norm_num : (271 : ℕ) ∣ 271 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (271 ^ 3 : ℕ) = 271 * 271 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 271 ^ 3 ∣ x + 1)).filter (fun x => 271 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 73441 / 73439 := by
    have h := fiber_bound (u := 271 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 271 ^ 3 ∣ x + 1)).filter (fun x => 271 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 271 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 271 ^ 3 ∣ x + 1)).filter (fun x => ¬ 271 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 1084 / 1082 := by
    have h := fiber_bound (u := 2 ^ 2 * 271) (by norm_num)
      ((S.filter (fun x => ¬ 271 ^ 3 ∣ x + 1)).filter (fun x => ¬ 271 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 271 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 271 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 271 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 271 ^ 3 ∣ x + 1))
    (fun x => 271 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_271 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 271 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 271 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 271 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 271) (q0 := 541) (q1 := 2) (bq0 := 542 / 541 * (4328 / 4326)) (bq1 := 1)
    (R := (73442 / 73441 : ℚ) * ((19902511 / 19902508) * ((73441 / 73439) * (1084 / 1082))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 4327 ≤ q := R541_z (z := 271) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 4327) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_271 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 271) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_277 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 277) :
    ∏ x ∈ (L.filter (fun x => 277 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (21253933 / 21253930 : ℚ) * ((76729 / 76727) * (554 / 552)) := by
  have hz : Nat.Prime 277 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 277 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 277 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 277 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 277 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 277) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (277 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 277 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      21253933 / 21253930 := by
    have h := zleaf_bound (z := 277) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 277 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (277 ^ 3 : ℕ) = 277 ^ 2 * 277 by ring] at h3
          exact hzpow k ((by norm_num : (277 : ℕ) ∣ 277 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (277 ^ 3 : ℕ) = 277 * 277 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 277 ^ 3 ∣ x + 1)).filter (fun x => 277 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 76729 / 76727 := by
    have h := fiber_bound (u := 277 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 277 ^ 3 ∣ x + 1)).filter (fun x => 277 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 277 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 277 ^ 3 ∣ x + 1)).filter (fun x => ¬ 277 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 554 / 552 := by
    have h := fiber_bound (u := 2 ^ 1 * 277) (by norm_num)
      ((S.filter (fun x => ¬ 277 ^ 3 ∣ x + 1)).filter (fun x => ¬ 277 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 277 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 277 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 277 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 277 ^ 3 ∣ x + 1))
    (fun x => 277 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_277 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 277 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 277 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 277 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 277) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 277) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (21253934 / 21253933 : ℚ) * ((21253933 / 21253930) * ((76729 / 76727) * (554 / 552))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_277 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 277) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_283 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 283) :
    ∏ x ∈ (L.filter (fun x => 283 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (22665187 / 22665184 : ℚ) * ((80089 / 80087) * (566 / 564)) := by
  have hz : Nat.Prime 283 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 283 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 283 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 283 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 283 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 283) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (283 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 283 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      22665187 / 22665184 := by
    have h := zleaf_bound (z := 283) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 283 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (283 ^ 3 : ℕ) = 283 ^ 2 * 283 by ring] at h3
          exact hzpow k ((by norm_num : (283 : ℕ) ∣ 283 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (283 ^ 3 : ℕ) = 283 * 283 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 283 ^ 3 ∣ x + 1)).filter (fun x => 283 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 80089 / 80087 := by
    have h := fiber_bound (u := 283 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 283 ^ 3 ∣ x + 1)).filter (fun x => 283 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 283 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 283 ^ 3 ∣ x + 1)).filter (fun x => ¬ 283 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 566 / 564 := by
    have h := fiber_bound (u := 2 ^ 1 * 283) (by norm_num)
      ((S.filter (fun x => ¬ 283 ^ 3 ∣ x + 1)).filter (fun x => ¬ 283 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 283 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 283 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 283 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 283 ^ 3 ∣ x + 1))
    (fun x => 283 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_283 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 283 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 283 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 283 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 283) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 283) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (22665188 / 22665187 : ℚ) * ((22665187 / 22665184) * ((80089 / 80087) * (566 / 564))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_283 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 283) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_307 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 307) :
    ∏ x ∈ (L.filter (fun x => 307 ∣ x + 1)).filter (fun x => x ≠ 613),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (28934443 / 28934440 : ℚ) * ((94249 / 94247) * (1228 / 1226)) := by
  have hz : Nat.Prime 307 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 307 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 307 ∣ x + 1)).filter (fun x => x ≠ 613)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 307 ∣ x + 1 ∧ x ≠ 613 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 307 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 307) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (307 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 307 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      28934443 / 28934440 := by
    have h := zleaf_bound (z := 307) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 307 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (307 ^ 3 : ℕ) = 307 ^ 2 * 307 by ring] at h3
          exact hzpow k ((by norm_num : (307 : ℕ) ∣ 307 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (307 ^ 3 : ℕ) = 307 * 307 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 307 ^ 3 ∣ x + 1)).filter (fun x => 307 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 94249 / 94247 := by
    have h := fiber_bound (u := 307 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 307 ^ 3 ∣ x + 1)).filter (fun x => 307 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 307 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 307 ^ 3 ∣ x + 1)).filter (fun x => ¬ 307 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 1228 / 1226 := by
    have h := fiber_bound (u := 2 ^ 2 * 307) (by norm_num)
      ((S.filter (fun x => ¬ 307 ^ 3 ∣ x + 1)).filter (fun x => ¬ 307 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 307 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 307 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 307 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 307 ^ 3 ∣ x + 1))
    (fun x => 307 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_307 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 307 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 307 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 307 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 307) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 307) (q0 := 613) (q1 := 2) (bq0 := 614 / 613 * (4904 / 4902)) (bq1 := 1)
    (R := (28934444 / 28934443 : ℚ) * ((28934443 / 28934440) * ((94249 / 94247) * (1228 / 1226))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 4903 ≤ q := R613_z (z := 307) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 4903) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_307 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 307) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_313 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 313) :
    ∏ x ∈ (L.filter (fun x => 313 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (30664297 / 30664294 : ℚ) * ((97969 / 97967) * (626 / 624)) := by
  have hz : Nat.Prime 313 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 313 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 313 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 313 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 313 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 313) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (313 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 313 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      30664297 / 30664294 := by
    have h := zleaf_bound (z := 313) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 313 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (313 ^ 3 : ℕ) = 313 ^ 2 * 313 by ring] at h3
          exact hzpow k ((by norm_num : (313 : ℕ) ∣ 313 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (313 ^ 3 : ℕ) = 313 * 313 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 313 ^ 3 ∣ x + 1)).filter (fun x => 313 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 97969 / 97967 := by
    have h := fiber_bound (u := 313 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 313 ^ 3 ∣ x + 1)).filter (fun x => 313 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 313 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 313 ^ 3 ∣ x + 1)).filter (fun x => ¬ 313 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 626 / 624 := by
    have h := fiber_bound (u := 2 ^ 1 * 313) (by norm_num)
      ((S.filter (fun x => ¬ 313 ^ 3 ∣ x + 1)).filter (fun x => ¬ 313 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 313 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 313 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 313 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 313 ^ 3 ∣ x + 1))
    (fun x => 313 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_313 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 313 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 313 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 313 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 313) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 313) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (30664298 / 30664297 : ℚ) * ((30664297 / 30664294) * ((97969 / 97967) * (626 / 624))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_313 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 313) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_331 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 331) :
    ∏ x ∈ (L.filter (fun x => 331 ∣ x + 1)).filter (fun x => x ≠ 661),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (36264691 / 36264688 : ℚ) * ((109561 / 109559) * (1324 / 1322)) := by
  have hz : Nat.Prime 331 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 331 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 331 ∣ x + 1)).filter (fun x => x ≠ 661)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 331 ∣ x + 1 ∧ x ≠ 661 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 331 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 331) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (331 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 331 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      36264691 / 36264688 := by
    have h := zleaf_bound (z := 331) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 331 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (331 ^ 3 : ℕ) = 331 ^ 2 * 331 by ring] at h3
          exact hzpow k ((by norm_num : (331 : ℕ) ∣ 331 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (331 ^ 3 : ℕ) = 331 * 331 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 331 ^ 3 ∣ x + 1)).filter (fun x => 331 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 109561 / 109559 := by
    have h := fiber_bound (u := 331 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 331 ^ 3 ∣ x + 1)).filter (fun x => 331 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 331 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 331 ^ 3 ∣ x + 1)).filter (fun x => ¬ 331 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 1324 / 1322 := by
    have h := fiber_bound (u := 2 ^ 2 * 331) (by norm_num)
      ((S.filter (fun x => ¬ 331 ^ 3 ∣ x + 1)).filter (fun x => ¬ 331 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 331 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 331 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 331 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 331 ^ 3 ∣ x + 1))
    (fun x => 331 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_331 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 331 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 331 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 331 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 331) (q0 := 661) (q1 := 1321) (bq0 := 662 / 661 * (1322 / 1321 * (10568 / 10566))) (bq1 := 1322 / 1321 * (10568 / 10566))
    (R := (109562 / 109561 : ℚ) * ((36264691 / 36264688) * ((109561 / 109559) * (1324 / 1322))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin hwq hwqB => by
      by_cases hq1 : q = 1321
      · rw [hwq hq1]; norm_num
      · have hge : 10575 ≤ q := R661_no1321_z (z := 331) (le_refl _) (hP q hq).1 hd
          (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) hq1
        exact step_ge (t := 10575) (by norm_num) hge hwqB (by norm_num))
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 10567 ≤ q := R1321_z (z := 331) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 10567) (by norm_num) hge hwqB (by norm_num))
    (fun L hLP hleaf => zleaf_331 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 331) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_337 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 337) :
    ∏ x ∈ (L.filter (fun x => 337 ∣ x + 1)).filter (fun x => x ≠ 673),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (38272753 / 38272750 : ℚ) * ((113569 / 113567) * (1348 / 1346)) := by
  have hz : Nat.Prime 337 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 337 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 337 ∣ x + 1)).filter (fun x => x ≠ 673)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 337 ∣ x + 1 ∧ x ≠ 673 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 337 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 337) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (337 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 337 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      38272753 / 38272750 := by
    have h := zleaf_bound (z := 337) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 337 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (337 ^ 3 : ℕ) = 337 ^ 2 * 337 by ring] at h3
          exact hzpow k ((by norm_num : (337 : ℕ) ∣ 337 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (337 ^ 3 : ℕ) = 337 * 337 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 337 ^ 3 ∣ x + 1)).filter (fun x => 337 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 113569 / 113567 := by
    have h := fiber_bound (u := 337 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 337 ^ 3 ∣ x + 1)).filter (fun x => 337 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 337 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 337 ^ 3 ∣ x + 1)).filter (fun x => ¬ 337 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 1348 / 1346 := by
    have h := fiber_bound (u := 2 ^ 2 * 337) (by norm_num)
      ((S.filter (fun x => ¬ 337 ^ 3 ∣ x + 1)).filter (fun x => ¬ 337 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 337 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 337 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 337 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 337 ^ 3 ∣ x + 1))
    (fun x => 337 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_337 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 337 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 337 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 337 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 337) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 337) (q0 := 673) (q1 := 2) (bq0 := 674 / 673 * (10768 / 10766)) (bq1 := 1)
    (R := (38272754 / 38272753 : ℚ) * ((38272753 / 38272750) * ((113569 / 113567) * (1348 / 1346))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 10767 ≤ q := R673_z (z := 337) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 10767) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_337 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 337) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_349 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 349) :
    ∏ x ∈ (L.filter (fun x => 349 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (42508549 / 42508546 : ℚ) * ((121801 / 121799) * (698 / 696)) := by
  have hz : Nat.Prime 349 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 349 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 349 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 349 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 349 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 349) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (349 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 349 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      42508549 / 42508546 := by
    have h := zleaf_bound (z := 349) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 349 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (349 ^ 3 : ℕ) = 349 ^ 2 * 349 by ring] at h3
          exact hzpow k ((by norm_num : (349 : ℕ) ∣ 349 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (349 ^ 3 : ℕ) = 349 * 349 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 349 ^ 3 ∣ x + 1)).filter (fun x => 349 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 121801 / 121799 := by
    have h := fiber_bound (u := 349 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 349 ^ 3 ∣ x + 1)).filter (fun x => 349 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 349 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 349 ^ 3 ∣ x + 1)).filter (fun x => ¬ 349 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 698 / 696 := by
    have h := fiber_bound (u := 2 ^ 1 * 349) (by norm_num)
      ((S.filter (fun x => ¬ 349 ^ 3 ∣ x + 1)).filter (fun x => ¬ 349 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 349 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 349 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 349 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 349 ^ 3 ∣ x + 1))
    (fun x => 349 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_349 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 349 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 349 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 349 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 349) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (121802 / 121801 : ℚ) * ((42508549 / 42508546) * ((121801 / 121799) * (698 / 696))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_349 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 349) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_367 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 367) :
    ∏ x ∈ (L.filter (fun x => 367 ∣ x + 1)).filter (fun x => x ≠ 733),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (49430863 / 49430860 : ℚ) * ((134689 / 134687) * (734 / 732)) := by
  have hz : Nat.Prime 367 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 367 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 367 ∣ x + 1)).filter (fun x => x ≠ 733)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 367 ∣ x + 1 ∧ x ≠ 733 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 367 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 367) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (367 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 367 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      49430863 / 49430860 := by
    have h := zleaf_bound (z := 367) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 367 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (367 ^ 3 : ℕ) = 367 ^ 2 * 367 by ring] at h3
          exact hzpow k ((by norm_num : (367 : ℕ) ∣ 367 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (367 ^ 3 : ℕ) = 367 * 367 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 367 ^ 3 ∣ x + 1)).filter (fun x => 367 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 134689 / 134687 := by
    have h := fiber_bound (u := 367 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 367 ^ 3 ∣ x + 1)).filter (fun x => 367 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 367 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 367 ^ 3 ∣ x + 1)).filter (fun x => ¬ 367 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 734 / 732 := by
    have h := fiber_bound (u := 2 ^ 1 * 367) (by norm_num)
      ((S.filter (fun x => ¬ 367 ^ 3 ∣ x + 1)).filter (fun x => ¬ 367 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 367 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 367 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hneq0; norm_num at hneq0
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 367 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 367 ^ 3 ∣ x + 1))
    (fun x => 367 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_367 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 367 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 367 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 367 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 367) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 367) (q0 := 733) (q1 := 2) (bq0 := 734 / 733 * (46912 / 46910)) (bq1 := 1)
    (R := (49430864 / 49430863 : ℚ) * ((49430863 / 49430860) * ((134689 / 134687) * (734 / 732))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 46911 ≤ q := R733_z (z := 367) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 46911) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_367 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 367) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_373 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 373) :
    ∏ x ∈ (L.filter (fun x => 373 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (51895117 / 51895114 : ℚ) * ((139129 / 139127) * (746 / 744)) := by
  have hz : Nat.Prime 373 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 373 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 373 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 373 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 373 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 373) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (373 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 373 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      51895117 / 51895114 := by
    have h := zleaf_bound (z := 373) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 373 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (373 ^ 3 : ℕ) = 373 ^ 2 * 373 by ring] at h3
          exact hzpow k ((by norm_num : (373 : ℕ) ∣ 373 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (373 ^ 3 : ℕ) = 373 * 373 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 373 ^ 3 ∣ x + 1)).filter (fun x => 373 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 139129 / 139127 := by
    have h := fiber_bound (u := 373 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 373 ^ 3 ∣ x + 1)).filter (fun x => 373 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 373 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 373 ^ 3 ∣ x + 1)).filter (fun x => ¬ 373 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 746 / 744 := by
    have h := fiber_bound (u := 2 ^ 1 * 373) (by norm_num)
      ((S.filter (fun x => ¬ 373 ^ 3 ∣ x + 1)).filter (fun x => ¬ 373 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 373 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 373 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 373 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 373 ^ 3 ∣ x + 1))
    (fun x => 373 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_373 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 373 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 373 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 373 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 373) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 373) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (51895118 / 51895117 : ℚ) * ((51895117 / 51895114) * ((139129 / 139127) * (746 / 744))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_373 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 373) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_379 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 379) :
    ∏ x ∈ (L.filter (fun x => 379 ∣ x + 1)).filter (fun x => x ≠ 757),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (54439939 / 54439936 : ℚ) * ((143641 / 143639) * (758 / 756)) := by
  have hz : Nat.Prime 379 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 379 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 379 ∣ x + 1)).filter (fun x => x ≠ 757)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 379 ∣ x + 1 ∧ x ≠ 757 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 379 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 379) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (379 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 379 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      54439939 / 54439936 := by
    have h := zleaf_bound (z := 379) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 379 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (379 ^ 3 : ℕ) = 379 ^ 2 * 379 by ring] at h3
          exact hzpow k ((by norm_num : (379 : ℕ) ∣ 379 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (379 ^ 3 : ℕ) = 379 * 379 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 379 ^ 3 ∣ x + 1)).filter (fun x => 379 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 143641 / 143639 := by
    have h := fiber_bound (u := 379 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 379 ^ 3 ∣ x + 1)).filter (fun x => 379 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 379 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 379 ^ 3 ∣ x + 1)).filter (fun x => ¬ 379 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 758 / 756 := by
    have h := fiber_bound (u := 2 ^ 1 * 379) (by norm_num)
      ((S.filter (fun x => ¬ 379 ^ 3 ∣ x + 1)).filter (fun x => ¬ 379 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 379 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 379 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hneq0; norm_num at hneq0
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 379 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 379 ^ 3 ∣ x + 1))
    (fun x => 379 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_379 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 379 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 379 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 379 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 379) (q0 := 757) (q1 := 2) (bq0 := 758 / 757 * (24224 / 24222)) (bq1 := 1)
    (R := (143642 / 143641 : ℚ) * ((54439939 / 54439936) * ((143641 / 143639) * (758 / 756))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 24223 ≤ q := R757_z (z := 379) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 24223) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_379 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 379) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_397 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 397) :
    ∏ x ∈ (L.filter (fun x => 397 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (62570773 / 62570770 : ℚ) * ((157609 / 157607) * (794 / 792)) := by
  have hz : Nat.Prime 397 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 397 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 397 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 397 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 397 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 397) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (397 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 397 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      62570773 / 62570770 := by
    have h := zleaf_bound (z := 397) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 397 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (397 ^ 3 : ℕ) = 397 ^ 2 * 397 by ring] at h3
          exact hzpow k ((by norm_num : (397 : ℕ) ∣ 397 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (397 ^ 3 : ℕ) = 397 * 397 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 397 ^ 3 ∣ x + 1)).filter (fun x => 397 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 157609 / 157607 := by
    have h := fiber_bound (u := 397 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 397 ^ 3 ∣ x + 1)).filter (fun x => 397 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 397 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 397 ^ 3 ∣ x + 1)).filter (fun x => ¬ 397 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 794 / 792 := by
    have h := fiber_bound (u := 2 ^ 1 * 397) (by norm_num)
      ((S.filter (fun x => ¬ 397 ^ 3 ∣ x + 1)).filter (fun x => ¬ 397 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 397 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 397 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 397 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 397 ^ 3 ∣ x + 1))
    (fun x => 397 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_397 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 397 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 397 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 397 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 397) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 397) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (62570774 / 62570773 : ℚ) * ((62570773 / 62570770) * ((157609 / 157607) * (794 / 792))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_397 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 397) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_409 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 409) :
    ∏ x ∈ (L.filter (fun x => 409 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (68417929 / 68417926 : ℚ) * ((167281 / 167279) * (818 / 816)) := by
  have hz : Nat.Prime 409 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 409 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 409 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 409 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 409 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 409) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (409 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 409 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      68417929 / 68417926 := by
    have h := zleaf_bound (z := 409) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 409 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (409 ^ 3 : ℕ) = 409 ^ 2 * 409 by ring] at h3
          exact hzpow k ((by norm_num : (409 : ℕ) ∣ 409 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (409 ^ 3 : ℕ) = 409 * 409 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 409 ^ 3 ∣ x + 1)).filter (fun x => 409 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 167281 / 167279 := by
    have h := fiber_bound (u := 409 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 409 ^ 3 ∣ x + 1)).filter (fun x => 409 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 409 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 409 ^ 3 ∣ x + 1)).filter (fun x => ¬ 409 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 818 / 816 := by
    have h := fiber_bound (u := 2 ^ 1 * 409) (by norm_num)
      ((S.filter (fun x => ¬ 409 ^ 3 ∣ x + 1)).filter (fun x => ¬ 409 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 409 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 409 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 409 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 409 ^ 3 ∣ x + 1))
    (fun x => 409 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_409 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 409 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 409 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 409 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 409) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (167282 / 167281 : ℚ) * ((68417929 / 68417926) * ((167281 / 167279) * (818 / 816))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_409 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 409) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_421 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 421) :
    ∏ x ∈ (L.filter (fun x => 421 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (74618461 / 74618458 : ℚ) * ((177241 / 177239) * (842 / 840)) := by
  have hz : Nat.Prime 421 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 421 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 421 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 421 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 421 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 421) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (421 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 421 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      74618461 / 74618458 := by
    have h := zleaf_bound (z := 421) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 421 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (421 ^ 3 : ℕ) = 421 ^ 2 * 421 by ring] at h3
          exact hzpow k ((by norm_num : (421 : ℕ) ∣ 421 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (421 ^ 3 : ℕ) = 421 * 421 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 421 ^ 3 ∣ x + 1)).filter (fun x => 421 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 177241 / 177239 := by
    have h := fiber_bound (u := 421 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 421 ^ 3 ∣ x + 1)).filter (fun x => 421 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 421 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 421 ^ 3 ∣ x + 1)).filter (fun x => ¬ 421 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 842 / 840 := by
    have h := fiber_bound (u := 2 ^ 1 * 421) (by norm_num)
      ((S.filter (fun x => ¬ 421 ^ 3 ∣ x + 1)).filter (fun x => ¬ 421 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 421 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 421 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 421 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 421 ^ 3 ∣ x + 1))
    (fun x => 421 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_421 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 421 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 421 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 421 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 421) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (177242 / 177241 : ℚ) * ((74618461 / 74618458) * ((177241 / 177239) * (842 / 840))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_421 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 421) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_433 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 433) :
    ∏ x ∈ (L.filter (fun x => 433 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (81182737 / 81182734 : ℚ) * ((187489 / 187487) * (866 / 864)) := by
  have hz : Nat.Prime 433 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 433 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 433 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 433 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 433 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 433) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (433 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 433 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      81182737 / 81182734 := by
    have h := zleaf_bound (z := 433) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 433 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (433 ^ 3 : ℕ) = 433 ^ 2 * 433 by ring] at h3
          exact hzpow k ((by norm_num : (433 : ℕ) ∣ 433 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (433 ^ 3 : ℕ) = 433 * 433 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 433 ^ 3 ∣ x + 1)).filter (fun x => 433 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 187489 / 187487 := by
    have h := fiber_bound (u := 433 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 433 ^ 3 ∣ x + 1)).filter (fun x => 433 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 433 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 433 ^ 3 ∣ x + 1)).filter (fun x => ¬ 433 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 866 / 864 := by
    have h := fiber_bound (u := 2 ^ 1 * 433) (by norm_num)
      ((S.filter (fun x => ¬ 433 ^ 3 ∣ x + 1)).filter (fun x => ¬ 433 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 433 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 433 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 433 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 433 ^ 3 ∣ x + 1))
    (fun x => 433 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_433 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 433 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 433 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 433 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 433) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 433) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (81182738 / 81182737 : ℚ) * ((81182737 / 81182734) * ((187489 / 187487) * (866 / 864))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_433 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 433) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_439 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 439) :
    ∏ x ∈ (L.filter (fun x => 439 ∣ x + 1)).filter (fun x => x ≠ 877),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (84604519 / 84604516 : ℚ) * ((192721 / 192719) * (1756 / 1754)) := by
  have hz : Nat.Prime 439 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 439 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 439 ∣ x + 1)).filter (fun x => x ≠ 877)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 439 ∣ x + 1 ∧ x ≠ 877 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 439 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 439) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (439 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 439 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      84604519 / 84604516 := by
    have h := zleaf_bound (z := 439) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 439 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (439 ^ 3 : ℕ) = 439 ^ 2 * 439 by ring] at h3
          exact hzpow k ((by norm_num : (439 : ℕ) ∣ 439 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (439 ^ 3 : ℕ) = 439 * 439 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 439 ^ 3 ∣ x + 1)).filter (fun x => 439 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 192721 / 192719 := by
    have h := fiber_bound (u := 439 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 439 ^ 3 ∣ x + 1)).filter (fun x => 439 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 439 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 439 ^ 3 ∣ x + 1)).filter (fun x => ¬ 439 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 1756 / 1754 := by
    have h := fiber_bound (u := 2 ^ 2 * 439) (by norm_num)
      ((S.filter (fun x => ¬ 439 ^ 3 ∣ x + 1)).filter (fun x => ¬ 439 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 439 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 439 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 439 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 439 ^ 3 ∣ x + 1))
    (fun x => 439 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_439 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 439 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 439 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 439 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 439) (q0 := 877) (q1 := 2) (bq0 := 878 / 877 * (1754 / 1752)) (bq1 := 1)
    (R := (192722 / 192721 : ℚ) * ((84604519 / 84604516) * ((192721 / 192719) * (1756 / 1754))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 1753 ≤ q := R877_z (z := 439) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 1753) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_439 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 439) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_457 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 457) :
    ∏ x ∈ (L.filter (fun x => 457 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (95443993 / 95443990 : ℚ) * ((208849 / 208847) * (914 / 912)) := by
  have hz : Nat.Prime 457 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 457 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 457 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 457 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 457 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 457) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (457 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 457 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      95443993 / 95443990 := by
    have h := zleaf_bound (z := 457) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 457 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (457 ^ 3 : ℕ) = 457 ^ 2 * 457 by ring] at h3
          exact hzpow k ((by norm_num : (457 : ℕ) ∣ 457 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (457 ^ 3 : ℕ) = 457 * 457 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 457 ^ 3 ∣ x + 1)).filter (fun x => 457 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 208849 / 208847 := by
    have h := fiber_bound (u := 457 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 457 ^ 3 ∣ x + 1)).filter (fun x => 457 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 457 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 457 ^ 3 ∣ x + 1)).filter (fun x => ¬ 457 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 914 / 912 := by
    have h := fiber_bound (u := 2 ^ 1 * 457) (by norm_num)
      ((S.filter (fun x => ¬ 457 ^ 3 ∣ x + 1)).filter (fun x => ¬ 457 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 457 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 457 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 457 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 457 ^ 3 ∣ x + 1))
    (fun x => 457 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_457 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 457 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 457 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 457 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 457) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 457) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (95443994 / 95443993 : ℚ) * ((95443993 / 95443990) * ((208849 / 208847) * (914 / 912))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_457 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 457) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_463 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 463) :
    ∏ x ∈ (L.filter (fun x => 463 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (99252847 / 99252844 : ℚ) * ((214369 / 214367) * (926 / 924)) := by
  have hz : Nat.Prime 463 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 463 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 463 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 463 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 463 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 463) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (463 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 463 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      99252847 / 99252844 := by
    have h := zleaf_bound (z := 463) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 463 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (463 ^ 3 : ℕ) = 463 ^ 2 * 463 by ring] at h3
          exact hzpow k ((by norm_num : (463 : ℕ) ∣ 463 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (463 ^ 3 : ℕ) = 463 * 463 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 463 ^ 3 ∣ x + 1)).filter (fun x => 463 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 214369 / 214367 := by
    have h := fiber_bound (u := 463 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 463 ^ 3 ∣ x + 1)).filter (fun x => 463 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 463 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 463 ^ 3 ∣ x + 1)).filter (fun x => ¬ 463 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 926 / 924 := by
    have h := fiber_bound (u := 2 ^ 1 * 463) (by norm_num)
      ((S.filter (fun x => ¬ 463 ^ 3 ∣ x + 1)).filter (fun x => ¬ 463 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 463 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 463 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 463 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 463 ^ 3 ∣ x + 1))
    (fun x => 463 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_463 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 463 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 463 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 463 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 463) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 463) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (99252848 / 99252847 : ℚ) * ((99252847 / 99252844) * ((214369 / 214367) * (926 / 924))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_463 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 463) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_487 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 487) :
    ∏ x ∈ (L.filter (fun x => 487 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (115501303 / 115501300 : ℚ) * ((237169 / 237167) * (974 / 972)) := by
  have hz : Nat.Prime 487 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 487 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 487 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 487 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 487 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 487) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (487 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 487 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      115501303 / 115501300 := by
    have h := zleaf_bound (z := 487) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 487 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (487 ^ 3 : ℕ) = 487 ^ 2 * 487 by ring] at h3
          exact hzpow k ((by norm_num : (487 : ℕ) ∣ 487 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (487 ^ 3 : ℕ) = 487 * 487 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 487 ^ 3 ∣ x + 1)).filter (fun x => 487 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 237169 / 237167 := by
    have h := fiber_bound (u := 487 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 487 ^ 3 ∣ x + 1)).filter (fun x => 487 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 487 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 487 ^ 3 ∣ x + 1)).filter (fun x => ¬ 487 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 974 / 972 := by
    have h := fiber_bound (u := 2 ^ 1 * 487) (by norm_num)
      ((S.filter (fun x => ¬ 487 ^ 3 ∣ x + 1)).filter (fun x => ¬ 487 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 487 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 487 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 487 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 487 ^ 3 ∣ x + 1))
    (fun x => 487 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_487 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 487 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 487 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 487 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have he3 : 3 ≤ e := three_le_of_not_five_dvd_sq (z := 487) (by norm_num) he2 hno5
  exact eliminate_m2_q01 (z := 487) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (115501304 / 115501303 : ℚ) * ((115501303 / 115501300) * ((237169 / 237167) * (974 / 972))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_487 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 487) (b := 3) (by norm_num) he3)
    (by norm_num) (by norm_num)

private theorem zleaf_499 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 499) :
    ∏ x ∈ (L.filter (fun x => 499 ∣ x + 1)).filter (fun x => x ≠ 997),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (124251499 / 124251496 : ℚ) * ((249001 / 248999) * (998 / 996)) := by
  have hz : Nat.Prime 499 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 499 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 499 ∣ x + 1)).filter (fun x => x ≠ 997)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 499 ∣ x + 1 ∧ x ≠ 997 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 499 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 499) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (499 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 499 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      124251499 / 124251496 := by
    have h := zleaf_bound (z := 499) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 499 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (499 ^ 3 : ℕ) = 499 ^ 2 * 499 by ring] at h3
          exact hzpow k ((by norm_num : (499 : ℕ) ∣ 499 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (499 ^ 3 : ℕ) = 499 * 499 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 499 ^ 3 ∣ x + 1)).filter (fun x => 499 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 249001 / 248999 := by
    have h := fiber_bound (u := 499 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 499 ^ 3 ∣ x + 1)).filter (fun x => 499 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 499 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 499 ^ 3 ∣ x + 1)).filter (fun x => ¬ 499 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 998 / 996 := by
    have h := fiber_bound (u := 2 ^ 1 * 499) (by norm_num)
      ((S.filter (fun x => ¬ 499 ^ 3 ∣ x + 1)).filter (fun x => ¬ 499 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 499 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 499 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hneq0; norm_num at hneq0
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 499 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 499 ^ 3 ∣ x + 1))
    (fun x => 499 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_499 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 499 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 499 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hno5 : ¬ 5 ∣ 1 + 499 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 499) (q0 := 997) (q1 := 2) (bq0 := 998 / 997 * (1994 / 1992)) (bq1 := 1)
    (R := (249002 / 249001 : ℚ) * ((124251499 / 124251496) * ((249001 / 248999) * (998 / 996))))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 1993 ≤ q := R997_z (z := 499) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 1993) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_499 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 499) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

set_option maxHeartbeats 1600000 in
private theorem classify_z_mod3_1 {z : ℕ} (hz : z.Prime) (h13 : 13 ≤ z) (h499 : z ≤ 499)
    (h3 : z % 3 = 1) :
    (z = 13 ∨ z = 19 ∨ z = 31 ∨ z = 37) ∨
    (z = 43 ∨ z = 61 ∨ z = 79 ∨ z = 97) ∨
    (z = 103 ∨ z = 127 ∨ z = 139 ∨ z = 157 ∨ z = 229) ∨
    z = 67 ∨ z = 73 ∨ z = 109 ∨ z = 151 ∨ z = 163 ∨ z = 181 ∨ z = 193 ∨ z = 199 ∨ z = 211 ∨ z = 223 ∨ z = 241 ∨ z = 271 ∨ z = 277 ∨ z = 283 ∨ z = 307 ∨ z = 313 ∨ z = 331 ∨ z = 337 ∨ z = 349 ∨ z = 367 ∨ z = 373 ∨ z = 379 ∨ z = 397 ∨ z = 409 ∨ z = 421 ∨ z = 433 ∨ z = 439 ∨ z = 457 ∨ z = 463 ∨ z = 487 ∨ z = 499 := by
  have hz2 : z ≠ 2 := by omega
  have hodd : z % 2 = 1 := by
    rcases hz.eq_two_or_odd with h | h
    · exact absurd h hz2
    · exact h
  have ht : ∃ t, z = 6 * t + 1 := ⟨z / 6, by omega⟩
  obtain ⟨t, rfl⟩ := ht
  have ht2 : 2 ≤ t := by omega
  have ht84 : t < 84 := by omega
  interval_cases t
  · omega
  · omega
  · norm_num at hz
  · omega
  · omega
  · omega
  · norm_num at hz
  · norm_num at hz
  · omega
  · omega
  · omega
  · omega
  · norm_num at hz
  · norm_num at hz
  · omega
  · omega
  · omega
  · norm_num at hz
  · norm_num at hz
  · omega
  · norm_num at hz
  · omega
  · norm_num at hz
  · omega
  · omega
  · omega
  · norm_num at hz
  · norm_num at hz
  · omega
  · norm_num at hz
  · omega
  · omega
  · norm_num at hz
  · omega
  · norm_num at hz
  · omega
  · omega
  · norm_num at hz
  · omega
  · norm_num at hz
  · norm_num at hz
  · norm_num at hz
  · norm_num at hz
  · omega
  · omega
  · omega
  · norm_num at hz
  · norm_num at hz
  · norm_num at hz
  · omega
  · omega
  · norm_num at hz
  · norm_num at hz
  · omega
  · omega
  · norm_num at hz
  · omega
  · norm_num at hz
  · norm_num at hz
  · omega
  · omega
  · omega
  · norm_num at hz
  · norm_num at hz
  · omega
  · norm_num at hz
  · omega
  · norm_num at hz
  · omega
  · norm_num at hz
  · omega
  · omega
  · norm_num at hz
  · norm_num at hz
  · omega
  · omega
  · norm_num at hz
  · norm_num at hz
  · norm_num at hz
  · omega
  · norm_num at hz
  · omega

/-- Remaining primes `z ∈ {13, 19, 31, 37}`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 13 ≤ z → z ≤ 499 →
    z % 3 = 1 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) → (¬ 5 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n % 4 = 2 →
    (z = 13 ∨ z = 19 ∨ z = 31 ∨ z = 37) →
    padicValNat 2 n ≤ A

/-- Remaining primes `z ∈ {43, 61, 79, 97}`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 13 ≤ z → z ≤ 499 →
    z % 3 = 1 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) → (¬ 5 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n % 4 = 2 →
    (z = 43 ∨ z = 61 ∨ z = 79 ∨ z = 97) →
    padicValNat 2 n ≤ A

/-- Remaining primes `z ∈ {103, 127, 139, 157, 229}`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 13 ≤ z → z ≤ 499 →
    z % 3 = 1 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) → (¬ 5 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n % 4 = 2 →
    (z = 103 ∨ z = 127 ∨ z = 139 ∨ z = 157 ∨ z = 229) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max 21 (max A1 (max A2 A3)), ?_⟩
  intro n hn z hz hz13 hz499 hz3 hS hm20 hm28 h5n hno3 hno5 hm4
  by_cases hm22 : 22 ≤ padicValNat 2 n
  · obtain ⟨hzn, hsim⟩ := simple_of_unique_repeated hn.2.ne' hS
    have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
    have hz2 : z ≠ 2 := by omega
    obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf hz2 hsim
    rw [Nat.factorization_def n Nat.prime_two] at E
    have he2 : 2 ≤ n.factorization z :=
      (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS z).mpr rfl).2.2
    obtain ⟨h3P, h5P, h5c, T3⟩ := setup5 hP hz (by omega) E hm4
    rcases classify_z_mod3_1 hz hz13 hz499 hz3 with h_g1 | h_g2 | h_g3 | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hA1 n hn z hz hz13 hz499 hz3 hS hm20 hm28 h5n hno3 hno5 hm4 h_g1).trans
        ((le_max_left A1 _).trans (le_max_right 21 _))
    · exact (hA2 n hn z hz hz13 hz499 hz3 hS hm20 hm28 h5n hno3 hno5 hm4 h_g2).trans
        (((le_max_left A2 A3).trans (le_max_right A1 _)).trans (le_max_right 21 _))
    · exact (hA3 n hn z hz hz13 hz499 hz3 hS hm20 hm28 h5n hno3 hno5 hm4 h_g3).trans
        (((le_max_right A2 A3).trans (le_max_right A1 _)).trans (le_max_right 21 _))
    · exact False.elim (elim_67 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_73 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_109 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_151 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_163 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_181 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_193 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_199 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_211 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_223 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_241 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_271 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_277 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_283 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_307 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_313 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_331 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_337 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_349 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_367 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_373 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_379 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_397 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_409 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_421 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_433 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_439 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_457 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_463 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_487 hP E hm22 he2 hno5 h3P h5P h5c T3)
    · exact False.elim (elim_499 hP E hm22 he2 hno5 h3P h5P h5c T3)
  · exact le_trans (by omega : padicValNat 2 n ≤ 21) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1
