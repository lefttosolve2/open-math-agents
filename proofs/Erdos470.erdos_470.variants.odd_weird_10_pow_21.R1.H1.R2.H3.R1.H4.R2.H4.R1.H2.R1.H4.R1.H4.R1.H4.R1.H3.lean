import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3:
--   card = 9, not 5 | n, 7 | n, v_3(n) = 11, n < 10^21 => n.Pseudoperfect
-- Strategy:
--   1. Let E = sigma 1 n - 2 * n. Then 0 < E < sigma 1 m < n, E % 4 = 2, 7 | E, not 5 | E, and p3 <= 41.
--   2. E >= 87: 9 tiny subset-sum bitmasks on (3^4 * 7 * p3) cover [87, 400];
--      generic mul_lift_iter lifts x3 (7 times -> 874800), x7 (b-1 times), and x p3 (e3-1 times);
--      generic lift_prime_pow lifts p4^e4 .. p9^e9 to cover [87, SA] with E <= SA.
--   3. E < 87: forces E in {14, 42}. Explicit 2-to-4-divisor sums handle all covered (p3, p4);
--      remaining cases (E = 14 with p3 >= 17 and 3 not| sigma n; E = 42 with p3 = 19, p4 in {37, 43+}
--      or p3 = 37, p4 >= 43) are eliminated by a unified structural decide+kernel DFS (~21.3k nodes).

/-!
Proof of Erdos470 step: card = 9, not 5 | n, 7 | n, v_3(n) = 11, n < 10^21 implies Pseudoperfect.
-/

namespace Erdos470Card9Not5Div7V3Eq11

open ArithmeticFunction Finset

private abbrev MMAX : ℕ := 5645029269476762
private abbrev A11_2 : ℕ := 354294
private abbrev S11 : ℕ := 265720
private abbrev A10_2 : ℕ := 118098
private abbrev S10 : ℕ := 88573
private abbrev L0 : ℕ := 87
private abbrev B0 : ℕ := 400
private abbrev SA11 : ℕ := 874800

/- ### Part 1: Basic arithmetic, sigma identities, and pseudoperfectness -/

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma powSum_eq_sum_range (p e : ℕ) :
    powSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powSum]
  | succ k ih =>
    rw [powSum, ih, Finset.sum_mul, Finset.sum_range_succ' (n := k + 1)]
    simp only [pow_zero]
    congr 1

private lemma sigma_one_apply_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powSum p e := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map, powSum_eq_sum_range]
  simp

private lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

private lemma powSum_add_pow (p k : ℕ) :
    powSum p (k + 1) = powSum p k + p ^ (k + 1) := by
  rw [powSum_eq_sum_range, powSum_eq_sum_range, Finset.sum_range_succ]

private lemma powSum_ge_one_add (p e : ℕ) (he : 1 ≤ e) :
    p + 1 ≤ powSum p e := by
  cases e with
  | zero => omega
  | succ k =>
    rw [powSum_eq_sum_range]
    have h0 : 0 ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range (k + 1 + 1) := Finset.mem_range.mpr (by omega)
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1 + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => p ^ i)
    simp at hle
    omega

private lemma powSum_ge_one_add_mul (p e : ℕ) (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ p * powSum p e := by
  cases e with
  | zero => omega
  | succ k =>
    rw [powSum_eq_sum_range, Finset.mul_sum]
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 1 + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => p * p ^ i)
    rw [Finset.sum_pair (by omega)] at hle
    have hlhs : (p + 1) * p ^ (k + 1) = p * p ^ k + p * p ^ (k + 1) := by ring
    omega

private lemma powSum_mul_pred_lt (p e : ℕ) (hp : 2 ≤ p) :
    powSum p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [powSum]; omega
  | succ k ih =>
    rw [powSum]
    have h1 : (powSum p k * p + 1) * (p - 1) = powSum p k * (p - 1) * p + (p - 1) := by ring
    have h2 : powSum p k * (p - 1) + 1 ≤ p * p ^ k := ih
    have h3 : (powSum p k * (p - 1) + 1) * p ≤ p * p ^ k * p := Nat.mul_le_mul_right p h2
    have h4 : p * p ^ (k + 1) = p * p ^ k * p := by ring
    have h5 : (powSum p k * (p - 1) + 1) * p = powSum p k * (p - 1) * p + p := by ring
    omega

private lemma sigma_three_pow_identity (e : ℕ) :
    2 * sigma 1 (3 ^ e) + 1 = 3 ^ (e + 1) := by
  have hp3 : Nat.Prime 3 := by decide
  rw [sigma_one_apply_prime_pow hp3]
  induction e with
  | zero => simp [powSum]
  | succ k ih =>
    rw [powSum]
    have hpow : 3 ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) := by ring
    omega

private lemma sigma_3_11 : sigma 1 (3 ^ 11) = S11 := by
  have h := sigma_three_pow_identity 11
  have hp : (3 : ℕ) ^ 12 = 531441 := by norm_num
  rw [hp] at h
  generalize sigma 1 (3 ^ 11) = x at h ⊢
  dsimp [S11]; omega

private lemma sigma_3_10 : sigma 1 (3 ^ 10) = S10 := by
  have h := sigma_three_pow_identity 10
  have hp : (3 : ℕ) ^ 11 = 177147 := by norm_num
  rw [hp] at h
  generalize sigma 1 (3 ^ 10) = x at h ⊢
  dsimp [S10]; omega

private lemma sigma_eq_properDivisors_add_self {n : ℕ} (hn0 : n ≠ 0) :
    sigma 1 n = n.properDivisors.sum id + n := by
  have hnm : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hn0, Finset.sum_insert hnm]
  simp [add_comm]

private lemma abundant_sigma {n : ℕ} (ha : n.Abundant) : 2 * n < sigma 1 n := by
  rw [Nat.Abundant] at ha
  have hn0 : n ≠ 0 := by rintro rfl; simp at ha
  rw [sigma_eq_properDivisors_add_self hn0]
  simp only [id_eq]; omega

private lemma deficient_sigma {d : ℕ} (hd0 : d ≠ 0) (hd : d.Deficient) :
    sigma 1 d < 2 * d := by
  rw [Nat.Deficient] at hd
  rw [sigma_eq_properDivisors_add_self hd0]
  simp only [id_eq]; omega

private lemma pseudoperfect_of_excess_sum {n : ℕ} (ha : n.Abundant)
    (T : Finset ℕ) (hTsub : T ⊆ n.properDivisors) (hTsum : T.sum id = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rw [Nat.Abundant] at ha; rintro rfl; simp at ha
  have hab : 2 * n < sigma 1 n := abundant_sigma ha
  have hsum_pd : n.properDivisors.sum id = sigma 1 n - n := by
    have h := sigma_eq_properDivisors_add_self hn0; omega
  refine ⟨Nat.pos_of_ne_zero hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id :=
    Finset.sum_sdiff hTsub
  simp only [id_eq] at hadd hsum_pd hTsum ⊢
  omega

private lemma pseudoperfect_of_divisor_sum {n : ℕ} (ha : n.Abundant)
    (hElt : sigma 1 n - 2 * n < n)
    (T : Finset ℕ) (hTsub : T ⊆ n.divisors) (hTsum : T.sum id = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  apply pseudoperfect_of_excess_sum ha T _ hTsum
  intro d hd
  have hd_mem := hTsub hd
  rw [Nat.mem_properDivisors]
  rw [Nat.mem_divisors] at hd_mem
  refine ⟨hd_mem.1, ?_⟩
  have hle : d ≤ T.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
  omega

private lemma aux_E_lt_sig {m sig_m : ℕ}
    (hab : A11_2 * m < S11 * sig_m)
    (hdef : S10 * sig_m < A10_2 * m) :
    S11 * sig_m - A11_2 * m < sig_m ∧ sig_m < 2 * m := by
  dsimp [A11_2, S11, A10_2, S10] at hab hdef ⊢
  omega

private lemma aux_E_mod4_dvd7 {n s : ℕ} (ho : Odd n) (h7 : 7 ∣ n) (hnot5 : ¬ 5 ∣ n)
    (hab : 2 * n < S11 * s) :
    (S11 * s - 2 * n) % 4 = 2 ∧ 7 ∣ (S11 * s - 2 * n) ∧ ¬ 5 ∣ (S11 * s - 2 * n) := by
  rcases ho with ⟨k, rfl⟩
  rcases h7 with ⟨q, hq⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp [S11] at hab ⊢; omega
  · have h7s : 7 ∣ S11 * s := dvd_mul_of_dvd_left (by decide : 7 ∣ S11) s
    have h7n : 7 ∣ 2 * (2 * k + 1) := dvd_mul_of_dvd_right ⟨q, hq⟩ 2
    exact Nat.dvd_sub h7s h7n
  · intro h5
    have h5s : 5 ∣ S11 * s := dvd_mul_of_dvd_left (by decide : 5 ∣ S11) s
    have h5_2n : 5 ∣ 2 * (2 * k + 1) := by
      have hsub := Nat.dvd_sub h5s h5
      have heq : S11 * s - (S11 * s - 2 * (2 * k + 1)) = 2 * (2 * k + 1) := by omega
      rwa [heq] at hsub
    have hcop : Nat.Coprime 5 2 := by decide
    exact hnot5 (hcop.dvd_of_dvd_mul_left h5_2n)

private lemma aux_small_E {E : ℕ} (hpos : 0 < E) (hlt : E < 87)
    (hmod4 : E % 4 = 2) (h7 : 7 ∣ E) (hnot5 : ¬ 5 ∣ E) :
    E = 14 ∨ E = 42 := by
  rcases h7 with ⟨k, rfl⟩
  have hk : k ≤ 12 := by omega
  interval_cases k <;> omega

private lemma aux_m_bound {n m : ℕ} (hbound : n < 10 ^ 21) (heq : n = 3 ^ 11 * m) :
    m ≤ MMAX := by
  have h1 : 3 ^ 11 = 177147 := by norm_num
  have h2 : (10 : ℕ) ^ 21 = 1000000000000000000000 := by norm_num
  rw [h1] at heq
  rw [h2, heq] at hbound
  dsimp [MMAX]
  omega

private lemma aux_p3_le_41 {p3 p4 p5 p6 p7 p8 p9 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9)
    {b e3 e4 e5 e6 e7 e8 e9 : ℕ}
    (hab : A11_2 * (7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9))))))) <
           S11 * (powSum 7 b * (powSum p3 e3 * (powSum p4 e4 * (powSum p5 e5 * (powSum p6 e6 *
             (powSum p7 e7 * (powSum p8 e8 * powSum p9 e9)))))))) :
    p3 ≤ 41 := by
  by_contra! hgt
  have h3_ge : 43 ≤ p3 := by
    by_contra! hlt
    have : p3 = 42 := by omega
    subst this; exact absurd hp3 (by decide)
  have h4_ge : 47 ≤ p4 := by
    by_contra! hlt
    interval_cases p4 <;> first | omega | exact absurd hp4 (by decide)
  have h5_ge : 53 ≤ p5 := by
    by_contra! hlt
    interval_cases p5 <;> first | omega | exact absurd hp5 (by decide)
  have h6_ge : 59 ≤ p6 := by
    by_contra! hlt
    interval_cases p6 <;> first | omega | exact absurd hp6 (by decide)
  have h7_ge : 61 ≤ p7 := by
    by_contra! hlt
    interval_cases p7 <;> first | omega | exact absurd hp7 (by decide)
  have h8_ge : 67 ≤ p8 := by
    by_contra! hlt
    interval_cases p8 <;> first | omega | exact absurd hp8 (by decide)
  have h9_ge : 71 ≤ p9 := by
    by_contra! hlt
    interval_cases p9 <;> first | omega | exact absurd hp9 (by decide)
  have step : ∀ p e q, p.Prime → 2 ≤ q → q ≤ p → powSum p e * (q - 1) ≤ p ^ e * q := by
    intro p e q hp hq2 hqp
    have hlt := powSum_mul_pred_lt p e hp.two_le
    have hcross : (q - 1) * p ≤ (p - 1) * q := by
      have h1 : (q - 1) * p + p = q * p := by cases q with | zero => omega | succ q' => simp; ring
      have h2 : (p - 1) * q + q = p * q := by cases p with | zero => omega | succ p' => simp; ring
      nlinarith
    have h1 : powSum p e * (q - 1) * p ≤ p ^ e * q * p := by
      calc powSum p e * (q - 1) * p = powSum p e * ((q - 1) * p) := by ring
        _ ≤ powSum p e * ((p - 1) * q) := Nat.mul_le_mul_left _ hcross
        _ = (powSum p e * (p - 1)) * q := by ring
        _ ≤ (p * p ^ e) * q := Nat.mul_le_mul_right q (le_of_lt hlt)
        _ = p ^ e * q * p := by ring
    exact Nat.le_of_mul_le_mul_right h1 hp.pos
  have r7 := step 7 b 7 (by decide) (by decide) (le_refl 7)
  have r3 := step p3 e3 43 hp3 (by decide) h3_ge
  have r4 := step p4 e4 47 hp4 (by decide) h4_ge
  have r5 := step p5 e5 53 hp5 (by decide) h5_ge
  have r6 := step p6 e6 59 hp6 (by decide) h6_ge
  have r7' := step p7 e7 61 hp7 (by decide) h7_ge
  have r8 := step p8 e8 67 hp8 (by decide) h8_ge
  have r9 := step p9 e9 71 hp9 (by decide) h9_ge
  set P := 7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9))))))
  set S := powSum 7 b * (powSum p3 e3 * (powSum p4 e4 * (powSum p5 e5 * (powSum p6 e6 *
             (powSum p7 e7 * (powSum p8 e8 * powSum p9 e9))))))
  have hmul : S * (6 * 42 * 46 * 52 * 58 * 60 * 66 * 70) ≤
      P * (7 * 43 * 47 * 53 * 59 * 61 * 67 * 71) := by
    have hcomb := Nat.mul_le_mul r7 (Nat.mul_le_mul r3 (Nat.mul_le_mul r4
      (Nat.mul_le_mul r5 (Nat.mul_le_mul r6 (Nat.mul_le_mul r7' (Nat.mul_le_mul r8 r9))))))
    calc S * (6 * 42 * 46 * 52 * 58 * 60 * 66 * 70)
        = (powSum 7 b * (7 - 1)) * ((powSum p3 e3 * (43 - 1)) * ((powSum p4 e4 * (47 - 1)) *
          ((powSum p5 e5 * (53 - 1)) * ((powSum p6 e6 * (59 - 1)) * ((powSum p7 e7 * (61 - 1)) *
          ((powSum p8 e8 * (67 - 1)) * (powSum p9 e9 * (71 - 1)))))))) := by dsimp [S]; ring
      _ ≤ (7 ^ b * 7) * ((p3 ^ e3 * 43) * ((p4 ^ e4 * 47) * ((p5 ^ e5 * 53) *
          ((p6 ^ e6 * 59) * ((p7 ^ e7 * 61) * ((p8 ^ e8 * 67) * (p9 ^ e9 * 71))))))) := hcomb
      _ = P * (7 * 43 * 47 * 53 * 59 * 61 * 67 * 71) := by dsimp [P]; ring
  have hnum : S11 * (7 * 43 * 47 * 53 * 59 * 61 * 67 * 71) ≤
      A11_2 * (6 * 42 * 46 * 52 * 58 * 60 * 66 * 70) := by decide
  have hcontra : S11 * S * (6 * 42 * 46 * 52 * 58 * 60 * 66 * 70) ≤
      A11_2 * P * (6 * 42 * 46 * 52 * 58 * 60 * 66 * 70) := by
    calc S11 * S * (6 * 42 * 46 * 52 * 58 * 60 * 66 * 70)
        = S11 * (S * (6 * 42 * 46 * 52 * 58 * 60 * 66 * 70)) := by ring
      _ ≤ S11 * (P * (7 * 43 * 47 * 53 * 59 * 61 * 67 * 71)) := Nat.mul_le_mul_left S11 hmul
      _ = P * (S11 * (7 * 43 * 47 * 53 * 59 * 61 * 67 * 71)) := by ring
      _ ≤ P * (A11_2 * (6 * 42 * 46 * 52 * 58 * 60 * 66 * 70)) := Nat.mul_le_mul_left P hnum
      _ = A11_2 * P * (6 * 42 * 46 * 52 * 58 * 60 * 66 * 70) := by ring
  have hle := Nat.le_of_mul_le_mul_right hcontra (by decide : 0 < 6 * 42 * 46 * 52 * 58 * 60 * 66 * 70)
  omega

private lemma p3_mem_list {p3 : ℕ} (hp3 : p3.Prime) (h11 : 11 ≤ p3) (h41 : p3 ≤ 41) :
    p3 ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ) := by
  interval_cases p3 <;> first | decide | exact absurd hp3 (by decide)

/- ### Part 2: Covering lemmas (bitmask, mul_lift_iter, lift_prime_pow) -/

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private def ssBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := ssBits ds
    b ||| (b <<< d)

private lemma ssBits_sound : ∀ (ds : List ℕ), ds.Nodup →
    ∀ t, (ssBits ds).testBit t = true →
      ∃ T ⊆ ds.toFinset, T.sum id = t
  | [], _, t, ht => by
    have ht0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ k =>
        have hlt : 1 < 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [ssBits, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at ht
        simp at ht
    subst ht0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, hnd, t, ht => by
    rw [List.nodup_cons] at hnd
    simp only [ssBits, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · rcases ssBits_sound ds hnd.2 t h1 with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (by intro x hx; simp [hx]), hTsum⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases ssBits_sound ds hnd.2 (t - d) h2.2 with ⟨T, hTsub, hTsum⟩
      have hd_not : d ∉ T := fun hdT => hnd.1 (List.mem_toFinset.mp (hTsub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
      · rw [Finset.sum_insert hd_not, id_eq, hTsum]
        omega

private def divsLe (a cap : ℕ) : List ℕ :=
  (List.range (cap + 1)).filter (fun d => d ≥ 1 && a % d == 0)

private lemma divsLe_nodup (a cap : ℕ) : (divsLe a cap).Nodup :=
  (List.nodup_range).filter _

private lemma divsLe_dvd (a cap : ℕ) : ∀ d ∈ divsLe a cap, d ∣ a := by
  intro d hd
  simp only [divsLe, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hd
  exact Nat.dvd_of_mod_eq_zero hd.2.2

private def bitsCoverRange (bits L U : ℕ) : Bool :=
  (List.range (U + 1 - L)).all (fun i => bits.testBit (L + i))

private lemma bitsCoverRange_sound {a cap L U : ℕ} (ha0 : a ≠ 0)
    (hok : bitsCoverRange (ssBits (divsLe a cap)) L U = true) :
    Covers a L U := by
  intro t hL hU
  have hi : t - L ∈ List.range (U + 1 - L) := List.mem_range.mpr (by omega)
  have hbit : (ssBits (divsLe a cap)).testBit (L + (t - L)) = true :=
    List.all_eq_true.mp hok (t - L) hi
  rw [Nat.add_sub_cancel' hL] at hbit
  rcases ssBits_sound (divsLe a cap) (divsLe_nodup a cap) t hbit with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨divsLe_dvd a cap d (List.mem_toFinset.mp (hTsub hd)), ha0⟩

private def checkBaseP3s : Bool :=
  ([11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ).all (fun p3 =>
    bitsCoverRange (ssBits (divsLe (81 * 7 * p3) B0)) L0 B0)

private lemma checkBaseP3s_ok : checkBaseP3s = true := by decide +kernel

private lemma base_covers_p3 {p3 : ℕ} (hp3 : p3 ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ)) :
    Covers (7 * p3 * 3 ^ 4) L0 B0 := by
  have h := List.all_eq_true.mp checkBaseP3s_ok p3 hp3
  have hp3_pos : 0 < p3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3
    rcases hp3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hne : 81 * 7 * p3 ≠ 0 := by positivity
  have hcov := bitsCoverRange_sound hne h
  have heq : 81 * 7 * p3 = 7 * p3 * 3 ^ 4 := by ring
  rwa [heq] at hcov

private def ResCovers (u p R : ℕ) : Prop :=
  ∀ r < p, ∃ c ≤ R, c % p = r ∧ ∃ T ⊆ u.divisors, T.sum id = c

private lemma resCovers_mono_dvd {u v p R : ℕ} (hv0 : v ≠ 0) (hdvd : u ∣ v)
    (hrc : ResCovers u p R) : ResCovers v p R := by
  intro r hr
  rcases hrc r hr with ⟨c, hcR, hcmod, T, hTsub, hTsum⟩
  exact ⟨c, hcR, hcmod, T, hTsub.trans (Nat.divisors_subset_of_dvd hv0 hdvd), hTsum⟩

private def checkResBits (bits p R : ℕ) : Bool :=
  (List.range p).all (fun r =>
    (List.range (R + 1)).any (fun c => c % p == r && bits.testBit c))

private lemma checkResBits_sound {u cap p R : ℕ} (hu0 : u ≠ 0)
    (hok : checkResBits (ssBits (divsLe u cap)) p R = true) :
    ResCovers u p R := by
  intro r hr
  have h1 := List.all_eq_true.mp hok r (List.mem_range.mpr hr)
  rcases List.any_eq_true.mp h1 with ⟨c, hc_mem, hc_ok⟩
  have hcR : c ≤ R := Nat.lt_succ_iff.mp (List.mem_range.mp hc_mem)
  simp only [Bool.and_eq_true, beq_iff_eq] at hc_ok
  rcases ssBits_sound (divsLe u cap) (divsLe_nodup u cap) c hc_ok.2 with ⟨T, hTsub, hTsum⟩
  refine ⟨c, hcR, hc_ok.1, T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨divsLe_dvd u cap d (List.mem_toFinset.mp (hTsub hd)), hu0⟩

private def checkResP3s : Bool :=
  let b := ssBits (divsLe (81 * 7) 85)
  ([11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ).all (fun p3 => checkResBits b p3 85)

private lemma checkResP3s_ok : checkResP3s = true := by decide +kernel

private lemma resCovers_p3 {p3 : ℕ} (hp3 : p3 ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ)) :
    ResCovers (3 ^ 4 * 7) p3 85 := by
  have h := List.all_eq_true.mp checkResP3s_ok p3 hp3
  have hrc := checkResBits_sound (by decide : 81 * 7 ≠ 0) h
  simpa using hrc

private lemma resCovers_3_of_7 : ResCovers 7 3 8 := by
  intro r hr
  have h70 : (7 : ℕ) ≠ 0 := by decide
  have h1 : 1 ∈ (7 : ℕ).divisors := Nat.mem_divisors.mpr ⟨one_dvd 7, h70⟩
  have h7 : 7 ∈ (7 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dvd_refl 7, h70⟩
  interval_cases r
  · exact ⟨0, by omega, by omega, ∅, Finset.empty_subset _, rfl⟩
  · exact ⟨1, by omega, by omega, {1}, by simp [h1], by simp⟩
  · refine ⟨8, by omega, by omega, {1, 7}, ?_, by decide⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

private lemma resCovers_7_of_9 : ResCovers 9 7 13 := by
  intro r hr
  have h90 : (9 : ℕ) ≠ 0 := by decide
  have h1 : 1 ∈ (9 : ℕ).divisors := Nat.mem_divisors.mpr ⟨one_dvd 9, h90⟩
  have h3 : 3 ∈ (9 : ℕ).divisors := Nat.mem_divisors.mpr ⟨by decide, h90⟩
  have h9 : 9 ∈ (9 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dvd_refl 9, h90⟩
  interval_cases r
  · exact ⟨0, by omega, by omega, ∅, Finset.empty_subset _, rfl⟩
  · exact ⟨1, by omega, by omega, {1}, by simp [h1], by simp⟩
  · exact ⟨9, by omega, by omega, {9}, by simp [h9], by simp⟩
  · exact ⟨3, by omega, by omega, {3}, by simp [h3], by simp⟩
  · refine ⟨4, by omega, by omega, {1, 3}, ?_, by decide⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · refine ⟨12, by omega, by omega, {3, 9}, ?_, by decide⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · refine ⟨13, by omega, by omega, {1, 3, 9}, ?_, by decide⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption

private lemma mul_lift_step {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    Covers (u * p ^ (k + 1)) L (p * U) := by
  have hp_pos : 0 < p := hp.pos
  have hup_ne : u * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  intro t hL hU
  by_cases hle : t ≤ U
  · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
    exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hup_ne ⟨p, by ring⟩), hTsum⟩
  · push Not at hle
    rcases hrc (t % p) (Nat.mod_lt t hp_pos) with ⟨c, hcR, hcmod, T1, hT1sub, hT1sum⟩
    have hc_le : c ≤ t := by omega
    have hdvd_tc : p ∣ (t - c) := by
      have h1 : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
      have h2 : c = p * (c / p) + c % p := (Nat.div_add_mod c p).symm
      refine ⟨t / p - c / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    set x := (t - c) / p
    have htx : c + p * x = t := by
      have hmul : p * x = t - c := Nat.mul_div_cancel' hdvd_tc
      omega
    have hxL : L ≤ x := Nat.le_of_mul_le_mul_left (by omega : p * L ≤ p * x) hp_pos
    have hxU : x ≤ U := Nat.le_of_mul_le_mul_left (by omega : p * x ≤ p * U) hp_pos
    rcases hcov x hxL hxU with ⟨T2, hT2sub, hT2sum⟩
    set T2' := T2.image (p * ·)
    have hT1_sub' : T1 ⊆ (u * p ^ (k + 1)).divisors :=
      hT1sub.trans (Nat.divisors_subset_of_dvd hup_ne (dvd_mul_right u _))
    have hT2'_sub : T2' ⊆ (u * p ^ (k + 1)).divisors := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ u * p ^ k := (Nat.mem_divisors.mp (hT2sub hd)).1
      refine Nat.mem_divisors.mpr ⟨?_, hup_ne⟩
      rcases hd_dvd with ⟨q, hq⟩
      exact ⟨q, by calc u * p ^ (k + 1) = p * (u * p ^ k) := by ring
        _ = p * (d * q) := by rw [hq]
        _ = (p * d) * q := by ring⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
      have hy_dvd : p * d ∣ u := (Nat.mem_divisors.mp (hT1sub hy1)).1
      have hp_dvd_u : p ∣ u := dvd_trans (dvd_mul_right p d) hy_dvd
      have h1 : p ∣ Nat.gcd u p := Nat.dvd_gcd hp_dvd_u (dvd_refl p)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1sum]
    have hsum2 : T2'.sum id = p * x := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_pos h)]
      simp only [id_eq]
      rw [← Finset.mul_sum]
      simpa [id_eq] using congrArg (p * ·) hT2sum
    rw [hsum2, htx]

private lemma mul_lift_iter {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    ∀ j, Covers (u * p ^ (k + j)) L (p ^ j * U) := by
  intro j
  induction j with
  | zero => simpa using hcov
  | succ j ih =>
    have hp1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have hLU' : p * L + R ≤ p ^ j * U := le_trans hLU (Nat.le_mul_of_pos_left U hp1)
    have hstep := mul_lift_step hu0 hp hcop hrc hLU' ih
    have heq1 : u * p ^ (k + (j + 1)) = u * p ^ (k + j + 1) := by ring
    have heq2 : p ^ (j + 1) * U = p * (p ^ j * U) := by ring
    rwa [heq1, heq2]

private lemma lift_prime_pow {a p L SA : ℕ} (ha0 : a ≠ 0) (hp : p.Prime)
    (hcop : a.Coprime p) (hL1 : 1 ≤ L) (hLSA : L ≤ SA)
    (hcond : L * (p + 1) ≤ SA + 1)
    (hcov : Covers a L SA) :
    ∀ e, Covers (a * p ^ e) L (SA * powSum p e) := by
  intro e
  induction e with
  | zero => simpa [powSum] using hcov
  | succ k ih =>
    set M := SA * powSum p k
    set q := p ^ (k + 1)
    have hq_pos : 0 < q := pow_pos hp.pos _
    have hne : a * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero ha0 (pow_ne_zero _ hp.ne_zero)
    have hgoal_eq : SA * powSum p (k + 1) = M + SA * q := by
      rw [powSum_add_pow, mul_add]
    rw [hgoal_eq]
    have hLp : L * p ≤ SA := by
      have : L * p + L = L * (p + 1) := by ring
      omega
    have hLqL : q * L + L ≤ M + 1 := by
      cases k with
      | zero =>
        change p ^ 1 * L + L ≤ SA * powSum p 0 + 1
        simp only [pow_one, powSum, mul_one]
        linarith
      | succ k' =>
        have hmul : L * p ^ (k' + 2) ≤ SA * p ^ (k' + 1) := by
          calc L * p ^ (k' + 2) = (L * p) * p ^ (k' + 1) := by ring
            _ ≤ SA * p ^ (k' + 1) := Nat.mul_le_mul_right _ hLp
        have hps_ge : p ^ (k' + 1) + 1 ≤ powSum p (k' + 1) := by
          rw [powSum_add_pow]
          have := powSum_pos p k'
          omega
        have hM_ge : SA * p ^ (k' + 1) + SA ≤ M := by
          calc SA * p ^ (k' + 1) + SA = SA * (p ^ (k' + 1) + 1) := by ring
            _ ≤ SA * powSum p (k' + 1) := Nat.mul_le_mul_left SA hps_ge
        have hqL : q * L = L * p ^ (k' + 2) := by dsimp [q]; ring
        omega
    have hLq : L + q ≤ M + 1 := by
      have : q ≤ q * L := Nat.le_mul_of_pos_right q hL1
      omega
    intro t hL hU
    by_cases hle : t ≤ M
    · rcases ih t hL hle with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩), hTsum⟩
    · push Not at hle
      set x := min SA ((t - L) / q)
      have hx_le_SA : x ≤ SA := min_le_left _ _
      have hx_ge_L : L ≤ x := by
        apply le_min hLSA
        rw [Nat.le_div_iff_mul_le hq_pos]
        have : L * q = q * L := mul_comm L q
        omega
      have hqx_le : q * x ≤ t - L := by
        have h1 : x ≤ (t - L) / q := min_le_right _ _
        calc q * x ≤ q * ((t - L) / q) := Nat.mul_le_mul_left q h1
          _ ≤ t - L := Nat.mul_div_le (t - L) q
      have hqx_ge : t - M ≤ q * x := by
        by_cases hcase : SA ≤ (t - L) / q
        · have hx_eq : x = SA := min_eq_left hcase
          rw [hx_eq]; have : q * SA = SA * q := mul_comm q SA; omega
        · push Not at hcase
          have hx_eq : x = (t - L) / q := min_eq_right (le_of_lt hcase)
          rw [hx_eq]
          have hmod := Nat.mod_lt (t - L) hq_pos
          have hdiv := Nat.div_add_mod (t - L) q
          omega
      have hrem_L : L ≤ t - q * x := by omega
      have hrem_M : t - q * x ≤ M := by omega
      rcases ih (t - q * x) hrem_L hrem_M with ⟨T1, hT1sub, hT1sum⟩
      rcases hcov x hx_ge_L hx_le_SA with ⟨T2, hT2sub, hT2sum⟩
      set T2' := T2.image (q * ·)
      have hT1_sub' : T1 ⊆ (a * p ^ (k + 1)).divisors :=
        hT1sub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩)
      have hT2'_sub : T2' ⊆ (a * p ^ (k + 1)).divisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
        have hd_dvd : d ∣ a := (Nat.mem_divisors.mp (hT2sub hd)).1
        refine Nat.mem_divisors.mpr ⟨?_, hne⟩
        rcases hd_dvd with ⟨r, hr⟩
        exact ⟨r, by calc a * p ^ (k + 1) = (d * r) * q := by rw [hr]
          _ = (q * d) * r := by ring⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
        have hy_dvd : q * d ∣ a * p ^ k := (Nat.mem_divisors.mp (hT1sub hy1)).1
        have hq_dvd : p ^ (k + 1) ∣ a * p ^ k := dvd_trans (dvd_mul_right q d) hy_dvd
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        have hp_dvd_a : p ∣ a := by
          rcases hq_dvd with ⟨r, hr⟩
          have hr' : p ^ k * a = p ^ k * (p * r) := by
            calc p ^ k * a = a * p ^ k := mul_comm _ _
              _ = p ^ (k + 1) * r := hr
              _ = p ^ k * (p * r) := by ring
          exact ⟨r, Nat.eq_of_mul_eq_mul_left hpk_pos hr'⟩
        have h1 : p ∣ Nat.gcd a p := Nat.dvd_gcd hp_dvd_a (dvd_refl p)
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum]
      have hsum2 : T2'.sum id = q * x := by
        rw [Finset.sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left hq_pos h)]
        simp only [id_eq]
        rw [← Finset.mul_sum]
        simpa [id_eq] using congrArg (q * ·) hT2sum
      rw [hsum2]
      omega

private lemma aux_large_E_covers {p3 p4 p5 p6 p7 p8 p9 b e3 e4 e5 e6 e7 e8 e9 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp3_mem : p3 ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ))
    (h11 : 11 ≤ p3) (h41 : p3 ≤ 41)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9)
    (hb : 1 ≤ b) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hm_hi : 7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)))))) ≤ MMAX) :
    Covers (3 ^ 11 * (7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9))))))))
      L0 (powSum 7 b * (powSum p3 e3 * (powSum p4 e4 * (powSum p5 e5 * (powSum p6 e6 *
        (powSum p7 e7 * (powSum p8 e8 * powSum p9 e9))))))) := by
  have hp3_ge11 : 11 ≤ p3 := h11
  have hp4_ge13 : 13 ≤ p4 := by
    by_contra! hlt; interval_cases p4 <;> first | omega | exact absurd hp4 (by decide)
  have hp5_ge17 : 17 ≤ p5 := by
    by_contra! hlt; interval_cases p5 <;> first | omega | exact absurd hp5 (by decide)
  have hp6_ge19 : 19 ≤ p6 := by
    by_contra! hlt; interval_cases p6 <;> first | omega | exact absurd hp6 (by decide)
  have hp7_ge23 : 23 ≤ p7 := by
    by_contra! hlt; interval_cases p7 <;> first | omega | exact absurd hp7 (by decide)
  have hp8_ge29 : 29 ≤ p8 := by
    by_contra! hlt; interval_cases p8 <;> first | omega | exact absurd hp8 (by decide)
  have hp9_ge31 : 31 ≤ p9 := by
    by_contra! hlt; interval_cases p9 <;> first | omega | exact absurd hp9 (by decide)
  have h1_le_pow : ∀ x e, 1 ≤ e → x ≤ x ^ e := fun x e he => Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he) x
  have h7_le : 7 ≤ 7 ^ b := h1_le_pow 7 b hb
  have h3_le : 11 ≤ p3 ^ e3 := le_trans hp3_ge11 (h1_le_pow p3 e3 he3)
  have h4_le : 13 ≤ p4 ^ e4 := le_trans hp4_ge13 (h1_le_pow p4 e4 he4)
  have h5_le : 17 ≤ p5 ^ e5 := le_trans hp5_ge17 (h1_le_pow p5 e5 he5)
  have h6_le : 19 ≤ p6 ^ e6 := le_trans hp6_ge19 (h1_le_pow p6 e6 he6)
  have h7p_le : 23 ≤ p7 ^ e7 := le_trans hp7_ge23 (h1_le_pow p7 e7 he7)
  have h8_le : 29 ≤ p8 ^ e8 := le_trans hp8_ge29 (h1_le_pow p8 e8 he8)
  -- Prime upper bounds from hm_hi
  have hp4_lt : p4 < 264 := by
    by_contra! hge
    have hle1 : p4 ≤ p4 ^ e4 := h1_le_pow p4 e4 he4
    have hle2 : p4 ≤ p5 ^ e5 := le_trans (le_of_lt h45) (h1_le_pow p5 e5 he5)
    have hle3 : p4 ≤ p6 ^ e6 := le_trans (le_of_lt (lt_trans h45 h56)) (h1_le_pow p6 e6 he6)
    have hle4 : p4 ≤ p7 ^ e7 := le_trans (le_of_lt (lt_trans (lt_trans h45 h56) h67)) (h1_le_pow p7 e7 he7)
    have hle5 : p4 ≤ p8 ^ e8 := le_trans (le_of_lt (lt_trans (lt_trans (lt_trans h45 h56) h67) h78)) (h1_le_pow p8 e8 he8)
    have hle6 : p4 ≤ p9 ^ e9 := le_trans (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans h45 h56) h67) h78) h89)) (h1_le_pow p9 e9 he9)
    have hbig : 7 * 11 * 264 ^ 6 ≤ 7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)))))) := by
      have h264_1 : 264 ≤ p4 ^ e4 := le_trans hge hle1
      have h264_2 : 264 ≤ p5 ^ e5 := le_trans hge hle2
      have h264_3 : 264 ≤ p6 ^ e6 := le_trans hge hle3
      have h264_4 : 264 ≤ p7 ^ e7 := le_trans hge hle4
      have h264_5 : 264 ≤ p8 ^ e8 := le_trans hge hle5
      have h264_6 : 264 ≤ p9 ^ e9 := le_trans hge hle6
      calc 7 * 11 * 264 ^ 6 = 7 * (11 * (264 * (264 * (264 * (264 * (264 * 264)))))) := by ring
        _ ≤ _ := Nat.mul_le_mul h7_le (Nat.mul_le_mul h3_le (Nat.mul_le_mul h264_1 (Nat.mul_le_mul h264_2
          (Nat.mul_le_mul h264_3 (Nat.mul_le_mul h264_4 (Nat.mul_le_mul h264_5 h264_6))))))
    have hgt : MMAX < 7 * 11 * 264 ^ 6 := by decide
    omega
  have hp5_lt : p5 < 901 := by
    by_contra! hge
    have h5_1 : 901 ≤ p5 ^ e5 := le_trans hge (h1_le_pow p5 e5 he5)
    have h5_2 : 901 ≤ p6 ^ e6 := le_trans hge (le_trans (le_of_lt h56) (h1_le_pow p6 e6 he6))
    have h5_3 : 901 ≤ p7 ^ e7 := le_trans hge (le_trans (le_of_lt (lt_trans h56 h67)) (h1_le_pow p7 e7 he7))
    have h5_4 : 901 ≤ p8 ^ e8 := le_trans hge (le_trans (le_of_lt (lt_trans (lt_trans h56 h67) h78)) (h1_le_pow p8 e8 he8))
    have h5_5 : 901 ≤ p9 ^ e9 := le_trans hge (le_trans (le_of_lt (lt_trans (lt_trans (lt_trans h56 h67) h78) h89)) (h1_le_pow p9 e9 he9))
    have hbig : 7 * 11 * 13 * 901 ^ 5 ≤ 7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)))))) := by
      calc 7 * 11 * 13 * 901 ^ 5 = 7 * (11 * (13 * (901 * (901 * (901 * (901 * 901)))))) := by ring
        _ ≤ _ := Nat.mul_le_mul h7_le (Nat.mul_le_mul h3_le (Nat.mul_le_mul h4_le (Nat.mul_le_mul h5_1
          (Nat.mul_le_mul h5_2 (Nat.mul_le_mul h5_3 (Nat.mul_le_mul h5_4 h5_5))))))
    have hgt : MMAX < 7 * 11 * 13 * 901 ^ 5 := by decide
    omega
  have hp6_lt : p6 < 4261 := by
    by_contra! hge
    have h6_1 : 4261 ≤ p6 ^ e6 := le_trans hge (h1_le_pow p6 e6 he6)
    have h6_2 : 4261 ≤ p7 ^ e7 := le_trans hge (le_trans (le_of_lt h67) (h1_le_pow p7 e7 he7))
    have h6_3 : 4261 ≤ p8 ^ e8 := le_trans hge (le_trans (le_of_lt (lt_trans h67 h78)) (h1_le_pow p8 e8 he8))
    have h6_4 : 4261 ≤ p9 ^ e9 := le_trans hge (le_trans (le_of_lt (lt_trans (lt_trans h67 h78) h89)) (h1_le_pow p9 e9 he9))
    have hbig : 7 * 11 * 13 * 17 * 4261 ^ 4 ≤ 7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)))))) := by
      calc 7 * 11 * 13 * 17 * 4261 ^ 4 = 7 * (11 * (13 * (17 * (4261 * (4261 * (4261 * 4261)))))) := by ring
        _ ≤ _ := Nat.mul_le_mul h7_le (Nat.mul_le_mul h3_le (Nat.mul_le_mul h4_le (Nat.mul_le_mul h5_le
          (Nat.mul_le_mul h6_1 (Nat.mul_le_mul h6_2 (Nat.mul_le_mul h6_3 h6_4))))))
    have hgt : MMAX < 7 * 11 * 13 * 17 * 4261 ^ 4 := by decide
    omega
  have hp7_lt : p7 < 25885 := by
    by_contra! hge
    have h7_1 : 25885 ≤ p7 ^ e7 := le_trans hge (h1_le_pow p7 e7 he7)
    have h7_2 : 25885 ≤ p8 ^ e8 := le_trans hge (le_trans (le_of_lt h78) (h1_le_pow p8 e8 he8))
    have h7_3 : 25885 ≤ p9 ^ e9 := le_trans hge (le_trans (le_of_lt (lt_trans h78 h89)) (h1_le_pow p9 e9 he9))
    have hbig : 7 * 11 * 13 * 17 * 19 * 25885 ^ 3 ≤ 7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)))))) := by
      calc 7 * 11 * 13 * 17 * 19 * 25885 ^ 3 = 7 * (11 * (13 * (17 * (19 * (25885 * (25885 * 25885)))))) := by ring
        _ ≤ _ := Nat.mul_le_mul h7_le (Nat.mul_le_mul h3_le (Nat.mul_le_mul h4_le (Nat.mul_le_mul h5_le
          (Nat.mul_le_mul h6_le (Nat.mul_le_mul h7_1 (Nat.mul_le_mul h7_2 h7_3))))))
    have hgt : MMAX < 7 * 11 * 13 * 17 * 19 * 25885 ^ 3 := by decide
    omega
  have hp8_lt : p8 < 273661 := by
    by_contra! hge
    have h8_1 : 273661 ≤ p8 ^ e8 := le_trans hge (h1_le_pow p8 e8 he8)
    have h8_2 : 273661 ≤ p9 ^ e9 := le_trans hge (le_trans (le_of_lt h89) (h1_le_pow p9 e9 he9))
    have hbig : 7 * 11 * 13 * 17 * 19 * 23 * 273661 ^ 2 ≤ 7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)))))) := by
      calc 7 * 11 * 13 * 17 * 19 * 23 * 273661 ^ 2 = 7 * (11 * (13 * (17 * (19 * (23 * (273661 * 273661)))))) := by ring
        _ ≤ _ := Nat.mul_le_mul h7_le (Nat.mul_le_mul h3_le (Nat.mul_le_mul h4_le (Nat.mul_le_mul h5_le
          (Nat.mul_le_mul h6_le (Nat.mul_le_mul h7p_le (Nat.mul_le_mul h8_1 h8_2))))))
    have hgt : MMAX < 7 * 11 * 13 * 17 * 19 * 23 * 273661 ^ 2 := by decide
    omega
  have hp9_lt : p9 < 26176031 := by
    by_contra! hge
    have h9_1 : 26176031 ≤ p9 ^ e9 := le_trans hge (h1_le_pow p9 e9 he9)
    have hbig : 7 * 11 * 13 * 17 * 19 * 23 * 29 * 26176031 ≤ 7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)))))) := by
      calc 7 * 11 * 13 * 17 * 19 * 23 * 29 * 26176031 = 7 * (11 * (13 * (17 * (19 * (23 * (29 * 26176031)))))) := by ring
        _ ≤ _ := Nat.mul_le_mul h7_le (Nat.mul_le_mul h3_le (Nat.mul_le_mul h4_le (Nat.mul_le_mul h5_le
          (Nat.mul_le_mul h6_le (Nat.mul_le_mul h7p_le (Nat.mul_le_mul h8_le h9_1))))))
    have hgt : MMAX < 7 * 11 * 13 * 17 * 19 * 23 * 29 * 26176031 := by decide
    omega
  -- Coprimality helper for distinct primes
  have cop_p : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → q.Coprime r :=
    fun q r hq hr hne => hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  -- Step 1: base [87, 400] on 7 * p3 * 3^4 -> 7 ternary lifts -> 3^11 * 7 * p3 covers [87, SA11]
  have hbase := base_covers_p3 hp3_mem
  have h7p3_ne : 7 * p3 ≠ 0 := Nat.mul_ne_zero (by decide) hp3.ne_zero
  have hcop_7p3_3 : (7 * p3).Coprime 3 :=
    (cop_p 7 3 (by decide) (by decide) (by decide)).mul_left (cop_p p3 3 hp3 (by decide) (by omega))
  have hrc3 : ResCovers (7 * p3) 3 8 :=
    resCovers_mono_dvd h7p3_ne (dvd_mul_right 7 p3) resCovers_3_of_7
  have hcov11 : Covers (3 ^ 11 * p3 * 7 ^ 1) L0 SA11 := by
    have h := mul_lift_iter h7p3_ne (by decide : Nat.Prime 3) hcop_7p3_3 hrc3 (by decide) hbase 7
    have heq1 : 7 * p3 * 3 ^ (4 + 7) = 3 ^ 11 * p3 * 7 ^ 1 := by ring
    have heq2 : 3 ^ 7 * B0 = SA11 := by decide
    rwa [heq1, heq2] at h
  -- Step 2: b - 1 septenary lifts -> 3^11 * 7^b * p3 covers [87, 7^(b-1) * SA11]
  have h3p3_ne : 3 ^ 11 * p3 ≠ 0 := Nat.mul_ne_zero (by positivity) hp3.ne_zero
  have hcop_3p3_7 : (3 ^ 11 * p3).Coprime 7 :=
    ((cop_p 3 7 (by decide) (by decide) (by decide)).pow_left 11).mul_left (cop_p p3 7 hp3 (by decide) (by omega))
  have hrc7 : ResCovers (3 ^ 11 * p3) 7 13 :=
    resCovers_mono_dvd h3p3_ne (dvd_mul_of_dvd_left ⟨3 ^ 9, by ring⟩ p3) resCovers_7_of_9
  have hcov_7b : Covers (3 ^ 11 * 7 ^ b * p3 ^ 1) L0 (7 ^ (b - 1) * SA11) := by
    have h := mul_lift_iter h3p3_ne (by decide : Nat.Prime 7) hcop_3p3_7 hrc7 (by decide) hcov11 (b - 1)
    have h1b : 1 + (b - 1) = b := by omega
    rw [h1b] at h
    have heq1 : 3 ^ 11 * p3 * 7 ^ b = 3 ^ 11 * 7 ^ b * p3 ^ 1 := by ring
    rwa [heq1] at h
  -- Step 3: e3 - 1 p3-ary lifts -> 3^11 * 7^b * p3^e3 covers [87, p3^(e3-1) * 7^(b-1) * SA11]
  have h37b_ne : 3 ^ 11 * 7 ^ b ≠ 0 := by positivity
  have hcop_37b_p3 : (3 ^ 11 * 7 ^ b).Coprime p3 :=
    ((cop_p 3 p3 (by decide) hp3 (by omega)).pow_left 11).mul_left
      ((cop_p 7 p3 (by decide) hp3 (by omega)).pow_left b)
  have hrc_p3 : ResCovers (3 ^ 11 * 7 ^ b) p3 85 := by
    have hdvd : 3 ^ 4 * 7 ∣ 3 ^ 11 * 7 ^ b :=
      Nat.mul_dvd_mul ⟨3 ^ 7, by ring⟩ ⟨7 ^ (b - 1), by
        calc 7 ^ b = 7 ^ (1 + (b - 1)) := by congr 1; omega
          _ = 7 * 7 ^ (b - 1) := by ring⟩
    exact resCovers_mono_dvd h37b_ne hdvd (resCovers_p3 hp3_mem)
  set SA_base := p3 ^ (e3 - 1) * (7 ^ (b - 1) * SA11)
  have hSA11_le_7 : SA11 ≤ 7 ^ (b - 1) * SA11 :=
    Nat.le_mul_of_pos_left SA11 (pow_pos (by decide : 0 < 7) _)
  have hLU_p3 : p3 * L0 + 85 ≤ 7 ^ (b - 1) * SA11 := by
    have : p3 * L0 + 85 ≤ 41 * L0 + 85 := by nlinarith
    have : 41 * L0 + 85 ≤ SA11 := by decide
    omega
  have hcov_base : Covers (3 ^ 11 * 7 ^ b * p3 ^ e3) L0 SA_base := by
    have h := mul_lift_iter h37b_ne hp3 hcop_37b_p3 hrc_p3 hLU_p3 hcov_7b (e3 - 1)
    have h1e3 : 1 + (e3 - 1) = e3 := by omega
    rwa [h1e3] at h
  have hSA_base_ge : SA11 ≤ SA_base := by
    have h1 : 1 ≤ p3 ^ (e3 - 1) := Nat.one_le_pow _ _ hp3.pos
    calc SA11 ≤ 7 ^ (b - 1) * SA11 := hSA11_le_7
      _ ≤ p3 ^ (e3 - 1) * (7 ^ (b - 1) * SA11) := Nat.le_mul_of_pos_left _ h1
  -- Step 4: 6 lift_prime_pow calls for p4..p9!
  have hsig4_ge : 14 ≤ powSum p4 e4 := by have := powSum_ge_one_add p4 e4 he4; omega
  have hsig5_ge : 18 ≤ powSum p5 e5 := by have := powSum_ge_one_add p5 e5 he5; omega
  have hsig6_ge : 20 ≤ powSum p6 e6 := by have := powSum_ge_one_add p6 e6 he6; omega
  have hsig7_ge : 24 ≤ powSum p7 e7 := by have := powSum_ge_one_add p7 e7 he7; omega
  have hsig8_ge : 30 ≤ powSum p8 e8 := by have := powSum_ge_one_add p8 e8 he8; omega
  have ha0 : 3 ^ 11 * 7 ^ b * p3 ^ e3 ≠ 0 := by positivity
  have hcop4 : (3 ^ 11 * 7 ^ b * p3 ^ e3).Coprime p4 :=
    (((cop_p 3 p4 (by decide) hp4 (by omega)).pow_left 11).mul_left
      ((cop_p 7 p4 (by decide) hp4 (by omega)).pow_left b)).mul_left
      ((cop_p p3 p4 hp3 hp4 (by omega)).pow_left e3)
  have hcov4 := lift_prime_pow ha0 hp4 hcop4 (by decide) (by dsimp [L0, SA11] at hSA_base_ge ⊢; omega)
    (by dsimp [L0, SA11] at hSA_base_ge ⊢; omega) hcov_base e4
  set SA4 := SA_base * powSum p4 e4
  have hSA4_ge : 12247200 ≤ SA4 := by
    calc 12247200 = SA11 * 14 := by decide
      _ ≤ SA_base * powSum p4 e4 := Nat.mul_le_mul hSA_base_ge hsig4_ge
  have ha4 : 3 ^ 11 * 7 ^ b * p3 ^ e3 * p4 ^ e4 ≠ 0 := by positivity
  have hcop5 : (3 ^ 11 * 7 ^ b * p3 ^ e3 * p4 ^ e4).Coprime p5 :=
    ((((cop_p 3 p5 (by decide) hp5 (by omega)).pow_left 11).mul_left
      ((cop_p 7 p5 (by decide) hp5 (by omega)).pow_left b)).mul_left
      ((cop_p p3 p5 hp3 hp5 (by omega)).pow_left e3)).mul_left
      ((cop_p p4 p5 hp4 hp5 (by omega)).pow_left e4)
  have hcov5 := lift_prime_pow ha4 hp5 hcop5 (by decide) (by dsimp [L0] at hSA4_ge ⊢; omega)
    (by dsimp [L0] at hSA4_ge ⊢; omega) hcov4 e5
  set SA5 := SA4 * powSum p5 e5
  have hSA5_ge : 220449600 ≤ SA5 := by
    calc 220449600 = 12247200 * 18 := by decide
      _ ≤ SA4 * powSum p5 e5 := Nat.mul_le_mul hSA4_ge hsig5_ge
  have ha5 : 3 ^ 11 * 7 ^ b * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 ≠ 0 := by positivity
  have hcop6 : (3 ^ 11 * 7 ^ b * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Coprime p6 :=
    (((((cop_p 3 p6 (by decide) hp6 (by omega)).pow_left 11).mul_left
      ((cop_p 7 p6 (by decide) hp6 (by omega)).pow_left b)).mul_left
      ((cop_p p3 p6 hp3 hp6 (by omega)).pow_left e3)).mul_left
      ((cop_p p4 p6 hp4 hp6 (by omega)).pow_left e4)).mul_left
      ((cop_p p5 p6 hp5 hp6 (by omega)).pow_left e5)
  have hcov6 := lift_prime_pow ha5 hp6 hcop6 (by decide) (by dsimp [L0] at hSA5_ge ⊢; omega)
    (by dsimp [L0] at hSA5_ge ⊢; omega) hcov5 e6
  set SA6 := SA5 * powSum p6 e6
  have hSA6_ge : 4408992000 ≤ SA6 := by
    calc 4408992000 = 220449600 * 20 := by decide
      _ ≤ SA5 * powSum p6 e6 := Nat.mul_le_mul hSA5_ge hsig6_ge
  have ha6 : 3 ^ 11 * 7 ^ b * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 ≠ 0 := by positivity
  have hcop7 : (3 ^ 11 * 7 ^ b * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).Coprime p7 :=
    ((((((cop_p 3 p7 (by decide) hp7 (by omega)).pow_left 11).mul_left
      ((cop_p 7 p7 (by decide) hp7 (by omega)).pow_left b)).mul_left
      ((cop_p p3 p7 hp3 hp7 (by omega)).pow_left e3)).mul_left
      ((cop_p p4 p7 hp4 hp7 (by omega)).pow_left e4)).mul_left
      ((cop_p p5 p7 hp5 hp7 (by omega)).pow_left e5)).mul_left
      ((cop_p p6 p7 hp6 hp7 (by omega)).pow_left e6)
  have hcov7 := lift_prime_pow ha6 hp7 hcop7 (by decide) (by dsimp [L0] at hSA6_ge ⊢; omega)
    (by dsimp [L0] at hSA6_ge ⊢; omega) hcov6 e7
  set SA7 := SA6 * powSum p7 e7
  have hSA7_ge : 105815808000 ≤ SA7 := by
    calc 105815808000 = 4408992000 * 24 := by decide
      _ ≤ SA6 * powSum p7 e7 := Nat.mul_le_mul hSA6_ge hsig7_ge
  have ha7 : 3 ^ 11 * 7 ^ b * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 ≠ 0 := by positivity
  have hcop8 : (3 ^ 11 * 7 ^ b * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime p8 :=
    (((((((cop_p 3 p8 (by decide) hp8 (by omega)).pow_left 11).mul_left
      ((cop_p 7 p8 (by decide) hp8 (by omega)).pow_left b)).mul_left
      ((cop_p p3 p8 hp3 hp8 (by omega)).pow_left e3)).mul_left
      ((cop_p p4 p8 hp4 hp8 (by omega)).pow_left e4)).mul_left
      ((cop_p p5 p8 hp5 hp8 (by omega)).pow_left e5)).mul_left
      ((cop_p p6 p8 hp6 hp8 (by omega)).pow_left e6)).mul_left
      ((cop_p p7 p8 hp7 hp8 (by omega)).pow_left e7)
  have hcov8 := lift_prime_pow ha7 hp8 hcop8 (by decide) (by dsimp [L0] at hSA7_ge ⊢; omega)
    (by dsimp [L0] at hSA7_ge ⊢; omega) hcov7 e8
  set SA8 := SA7 * powSum p8 e8
  have hSA8_ge : 3174474240000 ≤ SA8 := by
    calc 3174474240000 = 105815808000 * 30 := by decide
      _ ≤ SA7 * powSum p8 e8 := Nat.mul_le_mul hSA7_ge hsig8_ge
  have ha8 : 3 ^ 11 * 7 ^ b * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 ≠ 0 := by positivity
  have hcop9 : (3 ^ 11 * 7 ^ b * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Coprime p9 :=
    ((((((((cop_p 3 p9 (by decide) hp9 (by omega)).pow_left 11).mul_left
      ((cop_p 7 p9 (by decide) hp9 (by omega)).pow_left b)).mul_left
      ((cop_p p3 p9 hp3 hp9 (by omega)).pow_left e3)).mul_left
      ((cop_p p4 p9 hp4 hp9 (by omega)).pow_left e4)).mul_left
      ((cop_p p5 p9 hp5 hp9 (by omega)).pow_left e5)).mul_left
      ((cop_p p6 p9 hp6 hp9 (by omega)).pow_left e6)).mul_left
      ((cop_p p7 p9 hp7 hp9 (by omega)).pow_left e7)).mul_left
      ((cop_p p8 p9 hp8 hp9 (by omega)).pow_left e8)
  have hcov9 := lift_prime_pow ha8 hp9 hcop9 (by decide) (by dsimp [L0] at hSA8_ge ⊢; omega)
    (by dsimp [L0] at hSA8_ge ⊢; omega) hcov8 e9
  -- Step 5: Compare powSum 7 b * powSum p3 e3 <= SA_base!
  have h7_sig_le : powSum 7 b ≤ 9 * 7 ^ (b - 1) := by
    have hlt := powSum_mul_pred_lt 7 b (by decide)
    have hpow : 7 ^ b = 7 * 7 ^ (b - 1) := by
      calc 7 ^ b = 7 ^ (1 + (b - 1)) := by congr 1; omega
        _ = 7 * 7 ^ (b - 1) := by ring
    rw [hpow] at hlt; omega
  have hp3_sig_le : powSum p3 e3 ≤ 46 * p3 ^ (e3 - 1) := by
    have hlt := powSum_mul_pred_lt p3 e3 hp3.two_le
    have hpow : p3 ^ e3 = p3 * p3 ^ (e3 - 1) := by
      calc p3 ^ e3 = p3 ^ (1 + (e3 - 1)) := by congr 1; omega
        _ = p3 * p3 ^ (e3 - 1) := by ring
    rw [hpow] at hlt
    have h46 : p3 * p3 ≤ 46 * (p3 - 1) := by
      have h1 : 11 ≤ p3 := h11
      have h2 : p3 ≤ 41 := h41
      cases p3 with
      | zero => omega
      | succ p3' =>
        simp only [Nat.add_sub_cancel]
        nlinarith only [h1, h2]
    have hmul2 : p3 * (p3 * p3 ^ (e3 - 1)) ≤ (46 * p3 ^ (e3 - 1)) * (p3 - 1) := by
      calc p3 * (p3 * p3 ^ (e3 - 1)) = (p3 * p3) * p3 ^ (e3 - 1) := by ring
        _ ≤ (46 * (p3 - 1)) * p3 ^ (e3 - 1) := Nat.mul_le_mul_right _ h46
        _ = (46 * p3 ^ (e3 - 1)) * (p3 - 1) := by ring
    exact Nat.le_of_mul_le_mul_right (le_of_lt (lt_of_lt_of_le hlt hmul2)) (Nat.sub_pos_of_lt hp3.one_lt)
  have hbase_le : powSum 7 b * powSum p3 e3 ≤ SA_base := by
    calc powSum 7 b * powSum p3 e3
        ≤ (9 * 7 ^ (b - 1)) * (46 * p3 ^ (e3 - 1)) := Nat.mul_le_mul h7_sig_le hp3_sig_le
      _ = p3 ^ (e3 - 1) * (7 ^ (b - 1) * (9 * 46)) := by ring
      _ ≤ p3 ^ (e3 - 1) * (7 ^ (b - 1) * SA11) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide))
  have hfinal_le :
      powSum 7 b * (powSum p3 e3 * (powSum p4 e4 * (powSum p5 e5 * (powSum p6 e6 *
        (powSum p7 e7 * (powSum p8 e8 * powSum p9 e9)))))) ≤ SA8 * powSum p9 e9 := by
    have h1 := Nat.mul_le_mul_right
      (powSum p4 e4 * (powSum p5 e5 * (powSum p6 e6 * (powSum p7 e7 * (powSum p8 e8 * powSum p9 e9)))))
      hbase_le
    calc powSum 7 b * (powSum p3 e3 * (powSum p4 e4 * (powSum p5 e5 * (powSum p6 e6 *
          (powSum p7 e7 * (powSum p8 e8 * powSum p9 e9))))))
        = (powSum 7 b * powSum p3 e3) * (powSum p4 e4 * (powSum p5 e5 * (powSum p6 e6 *
          (powSum p7 e7 * (powSum p8 e8 * powSum p9 e9))))) := by ring
      _ ≤ SA_base * (powSum p4 e4 * (powSum p5 e5 * (powSum p6 e6 *
          (powSum p7 e7 * (powSum p8 e8 * powSum p9 e9))))) := h1
      _ = SA8 * powSum p9 e9 := by dsimp [SA8, SA7, SA6, SA5, SA4]; ring
  have hn_eq :
      3 ^ 11 * 7 ^ b * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 =
      3 ^ 11 * (7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9))))))) := by ring
  rw [hn_eq] at hcov9
  intro t hL hU
  exact hcov9 t hL (le_trans hU hfinal_le)

/- ### Part 3: Unified structural DFS for E = 14 and E = 42 -/

private def prodVal (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun x => x.1 ^ x.2).prod
private def sigVal (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun x => powSum x.1 x.2).prod

private lemma prodVal_nil : prodVal [] = 1 := rfl
private lemma sigVal_nil : sigVal [] = 1 := rfl
private lemma prodVal_cons (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    prodVal (x :: xs) = x.1 ^ x.2 * prodVal xs := by simp [prodVal]
private lemma sigVal_cons (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    sigVal (x :: xs) = powSum x.1 x.2 * sigVal xs := by simp [sigVal]

private lemma prodVal_pos {fs : List (ℕ × ℕ)} (h : ∀ x ∈ fs, 0 < x.1) : 0 < prodVal fs := by
  induction fs with
  | nil => simp [prodVal]
  | cons x xs ih =>
    rw [prodVal_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)) _) (ih fun y hy => h y (by simp [hy]))

private lemma coprime_prodVal {p : ℕ} (hp : p.Prime) {fs : List (ℕ × ℕ)}
    (h : ∀ x ∈ fs, x.1.Prime ∧ p ≠ x.1) : Nat.Coprime p (prodVal fs) := by
  induction fs with
  | nil => simp [prodVal]
  | cons x xs ih =>
    rw [prodVal_cons]
    have hx := h x (by simp)
    exact ((hp.coprime_iff_not_dvd.mpr fun hdvd => hx.2 ((Nat.prime_dvd_prime_iff_eq hp hx.1).mp hdvd)).pow_right _).mul_right
      (ih fun y hy => h y (by simp [hy]))

private lemma sigVal_eq_sigma_prodVal {fs : List (ℕ × ℕ)}
    (hpw : fs.Pairwise (fun x y => x.1 < y.1))
    (hpr : ∀ x ∈ fs, x.1.Prime) :
    sigVal fs = sigma 1 (prodVal fs) := by
  induction fs with
  | nil => simp [sigVal, prodVal]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    rw [sigVal_cons, prodVal_cons]
    have hxp := hpr x (by simp)
    have hcop : Nat.Coprime (x.1 ^ x.2) (prodVal xs) :=
      (coprime_prodVal hxp fun y hy => ⟨hpr y (by simp [hy]), ne_of_lt (hpw.1 y hy)⟩).pow_left _
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop,
      sigma_one_apply_prime_pow hxp, ih hpw.2 (fun y hy => hpr y (by simp [hy]))]

private lemma sigVal_not_dvd_three_of_prod {fs : List (ℕ × ℕ)}
    (h : ¬ 3 ∣ sigVal fs) : ∀ x ∈ fs, powSum x.1 x.2 % 3 ≠ 0 := by
  induction fs with
  | nil => intro x hx; simp at hx
  | cons x xs ih =>
    rw [sigVal_cons] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · intro h0
      exact h (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _)
    · exact ih (fun hd => h (dvd_mul_of_dvd_right hd _)) y hy'

private lemma amgm2 (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg ((a : ℤ) - b)]

private lemma amgm3 (a b c : ℕ) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have h1 : (0 : ℤ) ≤ ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) := by
    positivity
  have h2 : (0 : ℤ) ≤ (a : ℤ) * ((b : ℤ) - c) ^ 2 + b * ((c : ℤ) - a) ^ 2 + c * ((a : ℤ) - b) ^ 2 := by
    positivity
  have h3 : 2 * (((a : ℤ) + b + c) ^ 3 - 27 * (a * b * c)) =
      ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) +
      6 * ((a : ℤ) * ((b : ℤ) - c) ^ 2 + b * ((c : ℤ) - a) ^ 2 + c * ((a : ℤ) - b) ^ 2) := by ring
  have h4 : (27 : ℤ) * (a * b * c) ≤ ((a : ℤ) + b + c) ^ 3 := by linarith
  exact_mod_cast h4

private def P14 : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
   229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
   347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
   457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577,
   587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691]

private def P37 : List ℕ :=
  [37, 43, 47, 53, 59, 61, 67, 71, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
   149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
   367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
   479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601,
   607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
   733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857,
   859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991,
   997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049]

private def P43 : List ℕ := P37.tail

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrimeSmall (n : ℕ) : Bool :=
  n ≥ 2 && smallDivs.all (fun q => q * q > n || n % q != 0)

private lemma isPrimeSmall_of_prime {p : ℕ} (hp : p.Prime) : isPrimeSmall p = true := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun q hq => ?_⟩
  by_cases hgt : p < q * q
  · exact Or.inl hgt
  · right
    intro hmod
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have hq_ge2 : 2 ≤ q := by
      simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl
    · omega
    · nlinarith

private def ListCompleteB (pCap : ℕ) (bad : ℕ → Prop) (ps : List ℕ) : Prop :=
  ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, 2 ≤ p ∧ p ≤ pCap) ∧
    match ps with
    | [] => True
    | q :: _ => ∀ p, p.Prime → q ≤ p → p ≤ pCap → ¬ bad p → p ∈ ps

private lemma P14_completeB : ListCompleteB 700 (fun p => p = 73) P14 := by
  refine ⟨by decide, by decide, ?_⟩
  have hchk : (List.range 701).all
      (fun p => p < 17 || p == 73 || !isPrimeSmall p || p ∈ P14) = true := by decide +kernel
  intro p hp h17 h700 h73
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr (by omega))
  have hps := isPrimeSmall_of_prime hp
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hps, Bool.not_true, Bool.false_eq_true,
    or_false] at h1
  rcases h1 with ((h | h) | h)
  · omega
  · exact absurd h h73
  · exact h

private lemma P37_completeB : ListCompleteB 1050 (fun p => p = 41 ∨ p = 73) P37 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have hchk : (List.range 1051).all
      (fun p => p < 37 || p == 41 || p == 73 || !isPrimeSmall p || p ∈ P37) = true := by decide +kernel
  intro p hp h37 h1050 hbad
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr (by omega))
  have hps := isPrimeSmall_of_prime hp
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hps, Bool.not_true, Bool.false_eq_true,
    or_false] at h1
  rcases h1 with (((h | h) | h) | h)
  · omega
  · exact absurd (Or.inl h) hbad
  · exact absurd (Or.inr h) hbad
  · exact h

private lemma listCompleteB_tail {pCap : ℕ} {bad : ℕ → Prop} {p : ℕ} {ps : List ℕ}
    (hc : ListCompleteB pCap bad (p :: ps)) : ListCompleteB pCap bad ps := by
  rcases hc with ⟨hpw, hbnd, hcomp⟩
  rw [List.pairwise_cons] at hpw
  refine ⟨hpw.2, fun q hq => hbnd q (by simp [hq]), ?_⟩
  cases ps with
  | nil => trivial
  | cons q tl =>
    intro x hx hqx hxcap hnb
    have hpx : p < x := lt_of_lt_of_le (hpw.1 q (by simp)) hqx
    have hmem := hcomp x hx (le_of_lt hpx) hxcap hnb
    rcases List.mem_cons.mp hmem with rfl | htl
    · omega
    · exact htl

private lemma P43_completeB : ListCompleteB 1050 (fun p => p = 41 ∨ p = 73) P43 :=
  listCompleteB_tail P37_completeB

private def prodFirst : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | _ + 1, [] => 1
  | k + 1, p :: ps => p * prodFirst k ps

private def predProdFirst : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | _ + 1, [] => 1
  | k + 1, p :: ps => (p - 1) * predProdFirst k ps

private def dropLt (lb : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => if p < lb then dropLt lb ps else p :: ps

private lemma dropLt_mem {lb : ℕ} {ps : List ℕ} {x : ℕ} (hx : x ∈ ps) (hlb : lb ≤ x) :
    x ∈ dropLt lb ps := by
  induction ps with
  | nil => simp at hx
  | cons p ps ih =>
    simp only [dropLt]
    split
    · rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact ih hx'
    · exact hx

private lemma listCompleteB_dropLt {pCap : ℕ} {bad : ℕ → Prop} {lb : ℕ} {ps : List ℕ}
    (hc : ListCompleteB pCap bad ps) : ListCompleteB pCap bad (dropLt lb ps) := by
  induction ps with
  | nil => simp only [dropLt]; exact ⟨List.Pairwise.nil, fun _ h => by simp at h, trivial⟩
  | cons p ps ih =>
    simp only [dropLt]
    split
    · exact ih (listCompleteB_tail hc)
    · exact hc

private lemma prodFirst_le_prodValB {pCap : ℕ} {bad : ℕ → Prop} :
    ∀ {k : ℕ} {ps : List ℕ} {fs : List (ℕ × ℕ)},
      ListCompleteB pCap bad ps →
      fs.length = k →
      k ≤ ps.length →
      fs.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ fs, x.1.Prime ∧ 1 ≤ x.2 ∧ ¬ bad x.1) →
      (match ps, fs with | q :: _, x :: _ => q ≤ x.1 | _, _ => True) →
      prodFirst k ps ≤ prodVal fs
  | 0, _, fs, _, hlen, _, _, _, _ => by
    cases fs with
    | nil => simp [prodFirst, prodVal]
    | cons _ _ => simp at hlen
  | k + 1, ps, fs, hcomp, hlen, hklen, hpw, hfac, hhead => by
    cases ps with
    | nil => simp at hklen
    | cons q qs =>
      cases fs with
      | nil => simp at hlen
      | cons x xs =>
        simp only [prodFirst, prodVal_cons]
        have hqx : q ≤ x.1 := hhead
        have hx := hfac x (by simp)
        have h1 : q ≤ x.1 ^ x.2 := le_trans hqx (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hx.2.1) x.1)
        have h2 : prodFirst k qs ≤ prodVal xs := by
          apply prodFirst_le_prodValB (listCompleteB_tail hcomp) (by simpa using hlen) (by simpa using hklen)
            (List.pairwise_cons.mp hpw).2 (fun y hy => hfac y (by simp [hy]))
          cases qs with
          | nil => trivial
          | cons q2 qs2 =>
            cases xs with
            | nil => trivial
            | cons y ys =>
              have hy := hfac y (by simp)
              have hxy : x.1 < y.1 := (List.pairwise_cons.mp hpw).1 y (by simp)
              by_cases hycap : y.1 ≤ pCap
              · have hmem := hcomp.2.2 y.1 hy.1 (le_trans hqx (le_of_lt hxy)) hycap hy.2.2
                rcases List.mem_cons.mp hmem with hq_eq | hmem_qs
                · omega
                · rcases List.mem_cons.mp hmem_qs with rfl | hmem_qs2
                  · exact le_refl _
                  · exact le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp hcomp.1).2).1 y.1 hmem_qs2)
              · have hq2_le : q2 ≤ pCap := (hcomp.2.1 q2 (by simp)).2
                omega
        exact Nat.mul_le_mul h1 h2

private lemma ratio_bound_list {pCap : ℕ} {bad : ℕ → Prop} :
    ∀ {k : ℕ} {ps : List ℕ} {fs : List (ℕ × ℕ)},
      ListCompleteB pCap bad ps →
      fs.length = k →
      k ≤ ps.length →
      fs.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ fs, x.1.Prime ∧ 1 ≤ x.2 ∧ ¬ bad x.1) →
      (match ps, fs with | q :: _, x :: _ => q ≤ x.1 | _, _ => True) →
      sigVal fs * predProdFirst k ps ≤ prodVal fs * prodFirst k ps
  | 0, _, fs, _, hlen, _, _, _, _ => by
    cases fs with
    | nil => simp [sigVal, predProdFirst, prodVal, prodFirst]
    | cons _ _ => simp at hlen
  | k + 1, ps, fs, hcomp, hlen, hklen, hpw, hfac, hhead => by
    cases ps with
    | nil => simp at hklen
    | cons q qs =>
      cases fs with
      | nil => simp at hlen
      | cons x xs =>
        simp only [sigVal_cons, predProdFirst, prodVal_cons, prodFirst]
        have hqx : q ≤ x.1 := hhead
        have hx := hfac x (by simp)
        have hq2 : 2 ≤ q := (hcomp.2.1 q (by simp)).1
        have hstep : powSum x.1 x.2 * (q - 1) ≤ x.1 ^ x.2 * q := by
          have hlt := powSum_mul_pred_lt x.1 x.2 hx.1.two_le
          have h1 : powSum x.1 x.2 * (q - 1) * x.1 ≤ x.1 ^ x.2 * q * x.1 := by
            have hcross : (q - 1) * x.1 ≤ (x.1 - 1) * q := by
              have h1 : (q - 1) * x.1 + x.1 = q * x.1 := by cases q with | zero => omega | succ q' => simp; ring
              have h2 : (x.1 - 1) * q + q = x.1 * q := by cases hxx : x.1 with | zero => have := hx.1.two_le; omega | succ x' => simp; ring
              nlinarith
            calc powSum x.1 x.2 * (q - 1) * x.1
                = powSum x.1 x.2 * ((q - 1) * x.1) := by ring
              _ ≤ powSum x.1 x.2 * ((x.1 - 1) * q) := Nat.mul_le_mul_left _ hcross
              _ = (powSum x.1 x.2 * (x.1 - 1)) * q := by ring
              _ ≤ (x.1 * x.1 ^ x.2) * q := Nat.mul_le_mul_right q (le_of_lt hlt)
              _ = x.1 ^ x.2 * q * x.1 := by ring
          exact Nat.le_of_mul_le_mul_right h1 hx.1.pos
        have hrest : sigVal xs * predProdFirst k qs ≤ prodVal xs * prodFirst k qs := by
          apply ratio_bound_list (listCompleteB_tail hcomp) (by simpa using hlen) (by simpa using hklen)
            (List.pairwise_cons.mp hpw).2 (fun y hy => hfac y (by simp [hy]))
          cases qs with
          | nil => trivial
          | cons q2 qs2 =>
            cases xs with
            | nil => trivial
            | cons y ys =>
              have hy := hfac y (by simp)
              have hxy : x.1 < y.1 := (List.pairwise_cons.mp hpw).1 y (by simp)
              by_cases hycap : y.1 ≤ pCap
              · have hmem := hcomp.2.2 y.1 hy.1 (le_trans hqx (le_of_lt hxy)) hycap hy.2.2
                rcases List.mem_cons.mp hmem with hq_eq | hmem_qs
                · omega
                · rcases List.mem_cons.mp hmem_qs with rfl | hmem_qs2
                  · exact le_refl _
                  · exact le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp hcomp.1).2).1 y.1 hmem_qs2)
              · have hq2_le : q2 ≤ pCap := (hcomp.2.1 q2 (by simp)).2
                omega
        calc (powSum x.1 x.2 * sigVal xs) * ((q - 1) * predProdFirst k qs)
            = (powSum x.1 x.2 * (q - 1)) * (sigVal xs * predProdFirst k qs) := by ring
          _ ≤ (x.1 ^ x.2 * q) * (prodVal xs * prodFirst k qs) := Nat.mul_le_mul hstep hrest
          _ = (x.1 ^ x.2 * prodVal xs) * (q * prodFirst k qs) := by ring

private lemma lb_prod_and_ratio {lb : ℕ} (hlb : 2 ≤ lb) :
    ∀ {k : ℕ} {fs : List (ℕ × ℕ)},
      fs.length = k →
      (∀ x ∈ fs, x.1.Prime ∧ lb ≤ x.1 ∧ 1 ≤ x.2) →
      lb ^ k ≤ prodVal fs ∧ sigVal fs * (lb - 1) ^ k ≤ prodVal fs * lb ^ k
  | 0, fs, hlen, _ => by
    cases fs with
    | nil => simp [prodVal, sigVal]
    | cons _ _ => simp at hlen
  | k + 1, fs, hlen, hfac => by
    cases fs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [prodVal_cons, sigVal_cons, pow_succ']
      have hx := hfac x (by simp)
      have hih := lb_prod_and_ratio hlb (k := k) (by simpa using hlen) (fun y hy => hfac y (by simp [hy]))
      have hp1 : lb ≤ x.1 ^ x.2 := le_trans hx.2.1 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hx.2.2) x.1)
      have hstep : powSum x.1 x.2 * (lb - 1) ≤ x.1 ^ x.2 * lb := by
        have hlt := powSum_mul_pred_lt x.1 x.2 hx.1.two_le
        have hcross : (lb - 1) * x.1 ≤ (x.1 - 1) * lb := by
          have h1 : (lb - 1) * x.1 + x.1 = lb * x.1 := by cases lb with | zero => omega | succ l' => simp; ring
          have h2 : (x.1 - 1) * lb + lb = x.1 * lb := by cases hxx : x.1 with | zero => have := hx.1.two_le; omega | succ x' => simp; ring
          nlinarith
        have h1 : powSum x.1 x.2 * (lb - 1) * x.1 ≤ x.1 ^ x.2 * lb * x.1 := by
          calc powSum x.1 x.2 * (lb - 1) * x.1
              = powSum x.1 x.2 * ((lb - 1) * x.1) := by ring
            _ ≤ powSum x.1 x.2 * ((x.1 - 1) * lb) := Nat.mul_le_mul_left _ hcross
            _ = (powSum x.1 x.2 * (x.1 - 1)) * lb := by ring
            _ ≤ (x.1 * x.1 ^ x.2) * lb := Nat.mul_le_mul_right lb (le_of_lt hlt)
            _ = x.1 ^ x.2 * lb * x.1 := by ring
        exact Nat.le_of_mul_le_mul_right h1 hx.1.pos
      refine ⟨Nat.mul_le_mul hp1 hih.1, ?_⟩
      calc (powSum x.1 x.2 * sigVal xs) * ((lb - 1) * (lb - 1) ^ k)
          = (powSum x.1 x.2 * (lb - 1)) * (sigVal xs * (lb - 1) ^ k) := by ring
        _ ≤ (x.1 ^ x.2 * lb) * (prodVal xs * lb ^ k) := Nat.mul_le_mul hstep hih.2
        _ = (x.1 ^ x.2 * prodVal xs) * (lb * lb ^ k) := by ring

private lemma lb_pruned_contra {E_val k lb P_m S_m : ℕ} {fs : List (ℕ × ℕ)}
    (hE_pos : 0 < E_val) (hlb : 2 ≤ lb)
    (hlen : fs.length = k)
    (hfac : ∀ x ∈ fs, x.1.Prime ∧ lb ≤ x.1 ∧ 1 ≤ x.2)
    (hhi : P_m * prodVal fs ≤ MMAX)
    (heq : S11 * (S_m * sigVal fs) = A11_2 * (P_m * prodVal fs) + E_val)
    (hpr : MMAX < P_m * lb ^ k ∨ S11 * S_m * lb ^ k ≤ A11_2 * P_m * (lb - 1) ^ k) :
    False := by
  have ⟨hprod, hrat⟩ := lb_prod_and_ratio hlb hlen hfac
  rcases hpr with hsz | hrt
  · have : P_m * lb ^ k ≤ P_m * prodVal fs := Nat.mul_le_mul_left P_m hprod
    omega
  · have hpos : 0 < (lb - 1) ^ k := pow_pos (by omega) k
    have h1 : S11 * (S_m * sigVal fs) * (lb - 1) ^ k ≤ A11_2 * (P_m * prodVal fs) * (lb - 1) ^ k := by
      calc S11 * (S_m * sigVal fs) * (lb - 1) ^ k
          = S11 * S_m * (sigVal fs * (lb - 1) ^ k) := by ring
        _ ≤ S11 * S_m * (prodVal fs * lb ^ k) := Nat.mul_le_mul_left _ hrat
        _ = prodVal fs * (S11 * S_m * lb ^ k) := by ring
        _ ≤ prodVal fs * (A11_2 * P_m * (lb - 1) ^ k) := Nat.mul_le_mul_left _ hrt
        _ = A11_2 * (P_m * prodVal fs) * (lb - 1) ^ k := by ring
    have h2 := Nat.le_of_mul_le_mul_right h1 hpos
    omega

private def amgmPrunedE (k P_m S_m D : ℕ) : Bool :=
  if k == 2 then
    decide (MMAX * (D * D) ≤ P_m * ((2 * S11 * S_m) * (2 * S11 * S_m)))
  else if k == 3 then
    decide (MMAX * (D * D * D) ≤ P_m * ((3 * S11 * S_m) * (3 * S11 * S_m) * (3 * S11 * S_m)))
  else false

private lemma amgmPrunedE_sound {E_val k P_m S_m : ℕ} {fs : List (ℕ × ℕ)}
    (hE : E_val < S11 * S_m)
    (hD : S11 * S_m < A11_2 * P_m)
    (hpr : amgmPrunedE k P_m S_m (A11_2 * P_m - S11 * S_m) = true)
    (hlen : fs.length = k)
    (hfac : ∀ x ∈ fs, x.1.Prime ∧ 1 ≤ x.2)
    (hhi : P_m * prodVal fs ≤ MMAX)
    (heq : S11 * (S_m * sigVal fs) = A11_2 * (P_m * prodVal fs) + E_val) :
    False := by
  set D := A11_2 * P_m - S11 * S_m
  have hP_pos : 0 < P_m := by
    by_contra! h0
    have hPm0 : P_m = 0 := by omega
    rw [hPm0, mul_zero] at hD; omega
  unfold amgmPrunedE at hpr
  by_cases hk2 : k = 2
  · subst hk2
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hpr
    rcases fs with _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩ <;> simp at hlen
    have hx1 := hfac x1 (by simp)
    have hx2 := hfac x2 (by simp)
    simp only [prodVal, sigVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hhi heq
    set Q := x1.1 * x2.1
    have hQ_pos : 0 < Q := Nat.mul_pos hx1.1.pos hx2.1.pos
    have hQ_le : Q ≤ x1.1 ^ x1.2 * x2.1 ^ x2.2 :=
      Nat.mul_le_mul (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hx1.2) x1.1)
        (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hx2.2) x2.1)
    have hmul_ps : ((x1.1 + 1) * (x2.1 + 1)) * (x1.1 ^ x1.2 * x2.1 ^ x2.2) ≤
        Q * (powSum x1.1 x1.2 * powSum x2.1 x2.2) := by
      have h1 := powSum_ge_one_add_mul x1.1 x1.2 hx1.2
      have h2 := powSum_ge_one_add_mul x2.1 x2.2 hx2.2
      calc ((x1.1 + 1) * (x2.1 + 1)) * (x1.1 ^ x1.2 * x2.1 ^ x2.2)
          = ((x1.1 + 1) * x1.1 ^ x1.2) * ((x2.1 + 1) * x2.1 ^ x2.2) := by ring
        _ ≤ (x1.1 * powSum x1.1 x1.2) * (x2.1 * powSum x2.1 x2.2) := Nat.mul_le_mul h1 h2
        _ = Q * (powSum x1.1 x1.2 * powSum x2.1 x2.2) := by dsimp [Q]; ring
    have hstrict : (S11 * S_m) * (Q + (x1.1 + x2.1)) < (A11_2 * P_m) * Q := by
      have h1 : (S11 * S_m) * (Q + (x1.1 + x2.1)) * (x1.1 ^ x1.2 * x2.1 ^ x2.2) <
          (A11_2 * P_m) * Q * (x1.1 ^ x1.2 * x2.1 ^ x2.2) := by
        have hE_lt : Q * E_val < (S11 * S_m) * (x1.1 ^ x1.2 * x2.1 ^ x2.2) := by
          calc Q * E_val < Q * (S11 * S_m) := Nat.mul_lt_mul_of_pos_left hE hQ_pos
            _ = (S11 * S_m) * Q := mul_comm _ _
            _ ≤ (S11 * S_m) * (x1.1 ^ x1.2 * x2.1 ^ x2.2) := Nat.mul_le_mul_left _ hQ_le
        have hexp : (x1.1 + 1) * (x2.1 + 1) = Q + (x1.1 + x2.1) + 1 := by dsimp [Q]; ring
        have hle_eq : (S11 * S_m) * (Q + (x1.1 + x2.1) + 1) * (x1.1 ^ x1.2 * x2.1 ^ x2.2) ≤
            (A11_2 * P_m) * Q * (x1.1 ^ x1.2 * x2.1 ^ x2.2) + Q * E_val := by
          calc (S11 * S_m) * (Q + (x1.1 + x2.1) + 1) * (x1.1 ^ x1.2 * x2.1 ^ x2.2)
              = (S11 * S_m) * (((x1.1 + 1) * (x2.1 + 1)) * (x1.1 ^ x1.2 * x2.1 ^ x2.2)) := by rw [← hexp]; ring
            _ ≤ (S11 * S_m) * (Q * (powSum x1.1 x1.2 * powSum x2.1 x2.2)) := Nat.mul_le_mul_left _ hmul_ps
            _ = Q * (S11 * (S_m * (powSum x1.1 x1.2 * powSum x2.1 x2.2))) := by ring
            _ = Q * (A11_2 * (P_m * (x1.1 ^ x1.2 * x2.1 ^ x2.2)) + E_val) := by rw [heq]
            _ = (A11_2 * P_m) * Q * (x1.1 ^ x1.2 * x2.1 ^ x2.2) + Q * E_val := by ring
        have hsplit : (S11 * S_m) * (Q + (x1.1 + x2.1) + 1) * (x1.1 ^ x1.2 * x2.1 ^ x2.2) =
            (S11 * S_m) * (Q + (x1.1 + x2.1)) * (x1.1 ^ x1.2 * x2.1 ^ x2.2) +
            (S11 * S_m) * (x1.1 ^ x1.2 * x2.1 ^ x2.2) := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hlin : (S11 * S_m) * (x1.1 + x2.1) < D * Q := by
      have h1 : D * Q + (S11 * S_m) * Q = (A11_2 * P_m) * Q := by
        dsimp [D]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hD)]
      rw [mul_add] at hstrict; omega
    have ha2 := amgm2 x1.1 x2.1
    have hsq : ((S11 * S_m) * (x1.1 + x2.1)) ^ 2 < (D * Q) ^ 2 := Nat.pow_lt_pow_left hlin (by decide)
    have hB : (2 * S11 * S_m) * (2 * S11 * S_m) * Q < (D * D) * (Q * Q) := by
      calc (2 * S11 * S_m) * (2 * S11 * S_m) * Q
          = (S11 * S_m) ^ 2 * (4 * (x1.1 * x2.1)) := by dsimp [Q]; ring
        _ ≤ (S11 * S_m) ^ 2 * (x1.1 + x2.1) ^ 2 := Nat.mul_le_mul_left _ ha2
        _ = ((S11 * S_m) * (x1.1 + x2.1)) ^ 2 := (mul_pow _ _ 2).symm
        _ < (D * Q) ^ 2 := hsq
        _ = (D * D) * (Q * Q) := by ring
    have hB1 : (2 * S11 * S_m) * (2 * S11 * S_m) < (D * D) * Q := by
      have h1 : (2 * S11 * S_m) * (2 * S11 * S_m) * Q < ((D * D) * Q) * Q := by
        calc _ < (D * D) * (Q * Q) := hB
          _ = ((D * D) * Q) * Q := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have hP_le : P_m * Q ≤ MMAX := le_trans (Nat.mul_le_mul_left P_m hQ_le) hhi
    have hfin : P_m * ((2 * S11 * S_m) * (2 * S11 * S_m)) < MMAX * (D * D) := by
      calc P_m * ((2 * S11 * S_m) * (2 * S11 * S_m))
          < P_m * ((D * D) * Q) := Nat.mul_lt_mul_of_pos_left hB1 hP_pos
        _ = (P_m * Q) * (D * D) := by ring
        _ ≤ MMAX * (D * D) := Nat.mul_le_mul_right _ hP_le
    omega
  · simp only [beq_iff_eq, hk2, ↓reduceIte] at hpr
    by_cases hk3 : k = 3
    · subst hk3
      simp only [↓reduceIte, decide_eq_true_eq] at hpr
      rcases fs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩ <;> simp at hlen
      have hx1 := hfac x1 (by simp)
      have hx2 := hfac x2 (by simp)
      have hx3 := hfac x3 (by simp)
      simp only [prodVal, sigVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hhi heq
      set Q := x1.1 * x2.1 * x3.1
      set S3 := x2.1 * x3.1 + x1.1 * x3.1 + x1.1 * x2.1
      have hQ_pos : 0 < Q := Nat.mul_pos (Nat.mul_pos hx1.1.pos hx2.1.pos) hx3.1.pos
      have hQ_le : Q ≤ x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2) := by
        have h1 := Nat.mul_le_mul (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hx1.2) x1.1)
          (Nat.mul_le_mul (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hx2.2) x2.1)
            (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hx3.2) x3.1))
        simpa [Q, mul_assoc] using h1
      have hmul_ps : ((x1.1 + 1) * (x2.1 + 1) * (x3.1 + 1)) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) ≤
          Q * (powSum x1.1 x1.2 * (powSum x2.1 x2.2 * powSum x3.1 x3.2)) := by
        have h1 := powSum_ge_one_add_mul x1.1 x1.2 hx1.2
        have h2 := powSum_ge_one_add_mul x2.1 x2.2 hx2.2
        have h3 := powSum_ge_one_add_mul x3.1 x3.2 hx3.2
        calc ((x1.1 + 1) * (x2.1 + 1) * (x3.1 + 1)) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2))
            = ((x1.1 + 1) * x1.1 ^ x1.2) * (((x2.1 + 1) * x2.1 ^ x2.2) * ((x3.1 + 1) * x3.1 ^ x3.2)) := by ring
          _ ≤ (x1.1 * powSum x1.1 x1.2) * ((x2.1 * powSum x2.1 x2.2) * (x3.1 * powSum x3.1 x3.2)) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
          _ = Q * (powSum x1.1 x1.2 * (powSum x2.1 x2.2 * powSum x3.1 x3.2)) := by dsimp [Q]; ring
      have hstrict : (S11 * S_m) * (Q + S3) < (A11_2 * P_m) * Q := by
        have h1 : (S11 * S_m) * (Q + S3) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) <
            (A11_2 * P_m) * Q * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) := by
          have hE_lt : Q * E_val < (S11 * S_m) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) := by
            calc Q * E_val < Q * (S11 * S_m) := Nat.mul_lt_mul_of_pos_left hE hQ_pos
              _ = (S11 * S_m) * Q := mul_comm _ _
              _ ≤ (S11 * S_m) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) := Nat.mul_le_mul_left _ hQ_le
          have hadd : Q + S3 + 1 ≤ (x1.1 + 1) * (x2.1 + 1) * (x3.1 + 1) := by dsimp [Q, S3]; nlinarith
          have hle_eq : (S11 * S_m) * (Q + S3 + 1) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) ≤
              (A11_2 * P_m) * Q * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) + Q * E_val := by
            calc (S11 * S_m) * (Q + S3 + 1) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2))
                ≤ (S11 * S_m) * ((x1.1 + 1) * (x2.1 + 1) * (x3.1 + 1)) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hadd)
              _ = (S11 * S_m) * (((x1.1 + 1) * (x2.1 + 1) * (x3.1 + 1)) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2))) := by ring
              _ ≤ (S11 * S_m) * (Q * (powSum x1.1 x1.2 * (powSum x2.1 x2.2 * powSum x3.1 x3.2))) :=
                Nat.mul_le_mul_left _ hmul_ps
              _ = Q * (S11 * (S_m * (powSum x1.1 x1.2 * (powSum x2.1 x2.2 * powSum x3.1 x3.2)))) := by ring
              _ = Q * (A11_2 * (P_m * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2))) + E_val) := by rw [heq]
              _ = (A11_2 * P_m) * Q * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) + Q * E_val := by ring
          have hsplit : (S11 * S_m) * (Q + S3 + 1) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) =
              (S11 * S_m) * (Q + S3) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) +
              (S11 * S_m) * (x1.1 ^ x1.2 * (x2.1 ^ x2.2 * x3.1 ^ x3.2)) := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right h1
      have hlin : (S11 * S_m) * S3 < D * Q := by
        have h1 : D * Q + (S11 * S_m) * Q = (A11_2 * P_m) * Q := by
          dsimp [D]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hD)]
        rw [mul_add] at hstrict; omega
      have ha3 := amgm3 (x2.1 * x3.1) (x1.1 * x3.1) (x1.1 * x2.1)
      have hcb : ((S11 * S_m) * S3) ^ 3 < (D * Q) ^ 3 := Nat.pow_lt_pow_left hlin (by decide)
      have hB : (3 * S11 * S_m) * (3 * S11 * S_m) * (3 * S11 * S_m) * Q ^ 2 < (D * D * D) * (Q * Q ^ 2) := by
        calc (3 * S11 * S_m) * (3 * S11 * S_m) * (3 * S11 * S_m) * Q ^ 2
            = (S11 * S_m) ^ 3 * (27 * ((x2.1 * x3.1) * (x1.1 * x3.1) * (x1.1 * x2.1))) := by dsimp [Q]; ring
          _ ≤ (S11 * S_m) ^ 3 * S3 ^ 3 := Nat.mul_le_mul_left _ ha3
          _ = ((S11 * S_m) * S3) ^ 3 := (mul_pow _ _ 3).symm
          _ < (D * Q) ^ 3 := hcb
          _ = (D * D * D) * (Q * Q ^ 2) := by ring
      have hB1 : (3 * S11 * S_m) * (3 * S11 * S_m) * (3 * S11 * S_m) < (D * D * D) * Q := by
        have h1 : (3 * S11 * S_m) * (3 * S11 * S_m) * (3 * S11 * S_m) * Q ^ 2 < ((D * D * D) * Q) * Q ^ 2 := by
          calc _ < (D * D * D) * (Q * Q ^ 2) := hB
            _ = ((D * D * D) * Q) * Q ^ 2 := by ring
        exact Nat.lt_of_mul_lt_mul_right h1
      have hP_le : P_m * Q ≤ MMAX := le_trans (Nat.mul_le_mul_left P_m hQ_le) hhi
      have hfin : P_m * ((3 * S11 * S_m) * (3 * S11 * S_m) * (3 * S11 * S_m)) < MMAX * (D * D * D) := by
        calc P_m * ((3 * S11 * S_m) * (3 * S11 * S_m) * (3 * S11 * S_m))
            < P_m * ((D * D * D) * Q) := Nat.mul_lt_mul_of_pos_left hB1 hP_pos
          _ = (P_m * Q) * (D * D * D) := by ring
          _ ≤ MMAX * (D * D * D) := Nat.mul_le_mul_right _ hP_le
      omega
    · simp [hk3] at hpr

private def checkK1E2Pow (E_val : ℕ) (reqNo3 : Bool) (P_m S_m p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (MMAX < P_m * pe)
  | fuel + 1, pe, se =>
    if MMAX < P_m * pe then true
    else
      let okCur := if reqNo3 && se % 3 == 0 then true
                   else decide (S11 * (S_m * se) != A11_2 * (P_m * pe) + E_val)
      okCur && checkK1E2Pow E_val reqNo3 P_m S_m p fuel (pe * p) (se * p + 1)

private def HeadGe1 (pCap : ℕ) (ps : List ℕ) (p : ℕ) : Prop :=
  match ps with | [] => pCap + 1 ≤ p | q :: _ => q ≤ p

private def HeadGe (pCap : ℕ) (ps : List ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  match ps, fs with
  | [], x :: _ => pCap + 1 ≤ x.1
  | q :: _, x :: _ => q ≤ x.1
  | _, [] => True

private lemma checkK1E2Pow_sound {E_val : ℕ} {reqNo3 : Bool} {P_m S_m p : ℕ} (hp : 1 ≤ p) :
    ∀ (fuel e0 : ℕ),
      checkK1E2Pow E_val reqNo3 P_m S_m p fuel (p ^ e0) (powSum p e0) = true →
      ∀ e, e0 ≤ e →
        P_m * p ^ e ≤ MMAX →
        (reqNo3 = true → powSum p e % 3 ≠ 0) →
        S11 * (S_m * powSum p e) ≠ A11_2 * (P_m * p ^ e) + E_val
  | 0, e0, hok, e, he, hhi, _ => by
    simp only [checkK1E2Pow, decide_eq_true_eq] at hok
    have hpow : p ^ e0 ≤ p ^ e := Nat.pow_le_pow_right hp he
    have : P_m * p ^ e0 ≤ P_m * p ^ e := Nat.mul_le_mul_left P_m hpow
    omega
  | fuel + 1, e0, hok, e, he, hhi, hno3 => by
    unfold checkK1E2Pow at hok
    by_cases hgt : MMAX < P_m * p ^ e0
    · have : P_m * p ^ e0 ≤ P_m * p ^ e := Nat.mul_le_mul_left P_m (Nat.pow_le_pow_right hp he)
      omega
    · simp only [hgt, ↓reduceIte, Bool.and_eq_true] at hok
      rcases hok with ⟨hcur, hnext⟩
      by_cases heq_e : e = e0
      · subst heq_e
        by_cases hr : reqNo3 = true ∧ powSum p e % 3 = 0
        · exact absurd hr.2 (hno3 hr.1)
        · simp only [beq_iff_eq, hr, ↓reduceIte] at hcur
          simpa using hcur
      · have hsucc : e0 + 1 ≤ e := by omega
        have heq_p : p ^ e0 * p = p ^ (e0 + 1) := by ring
        have heq_s : powSum p e0 * p + 1 = powSum p (e0 + 1) := rfl
        rw [heq_p, heq_s] at hnext
        exact checkK1E2Pow_sound hp fuel (e0 + 1) hnext e hsucc hhi hno3

private def checkK1E2List (E_val : ℕ) (reqNo3 : Bool) (pCap P_m S_m D : ℕ) : List ℕ → Bool
  | [] => decide (MMAX < P_m * ((pCap + 1) * (pCap + 1))) || decide (S11 * S_m ≤ D * pCap)
  | p :: ps =>
    if MMAX < P_m * (p * p) || S11 * S_m ≤ D * (p - 1) then true
    else
      checkK1E2Pow E_val reqNo3 P_m S_m p 14 (p * p) (1 + p + p * p) &&
      checkK1E2List E_val reqNo3 pCap P_m S_m D ps

private lemma checkK1E2List_sound {E_val pCap P_m S_m : ℕ} {reqNo3 : Bool} {bad : ℕ → Prop} :
    ∀ {ps : List ℕ},
      ListCompleteB pCap bad ps →
      S11 * S_m < A11_2 * P_m →
      checkK1E2List E_val reqNo3 pCap P_m S_m (A11_2 * P_m - S11 * S_m) ps = true →
      ∀ p e, p.Prime → 2 ≤ e → ¬ bad p →
        HeadGe1 pCap ps p →
        P_m * p ^ e ≤ MMAX →
        (reqNo3 = true → powSum p e % 3 ≠ 0) →
        S11 * (S_m * powSum p e) ≠ A11_2 * (P_m * p ^ e) + E_val
  | [], _, hD, hok, p, e, hp, he, _, hge, hhi, _, heq => by
    dsimp [HeadGe1] at hge
    set D := A11_2 * P_m - S11 * S_m
    simp only [checkK1E2List, Bool.or_eq_true, decide_eq_true_eq] at hok
    rcases hok with hsz | hrat
    · have hp2 : (pCap + 1) * (pCap + 1) ≤ p ^ e := by
        calc (pCap + 1) * (pCap + 1) ≤ p * p := Nat.mul_le_mul hge hge
          _ = p ^ 2 := by ring
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
      have : P_m * ((pCap + 1) * (pCap + 1)) ≤ P_m * p ^ e := Nat.mul_le_mul_left P_m hp2
      omega
    · have hlt := powSum_mul_pred_lt p e hp.two_le
      have hSpos : 0 < S11 * S_m := by
        by_contra! h0; have : S11 * S_m = 0 := by omega
        have hpos : 0 < A11_2 * (P_m * p ^ e) := by
          rw [← mul_assoc]; exact Nat.mul_pos (by omega) (pow_pos hp.pos e)
        rw [← mul_assoc] at heq; rw [this, zero_mul] at heq; omega
      have h1 : (A11_2 * P_m) * p ^ e * (p - 1) < (S11 * S_m) * (p * p ^ e) := by
        calc (A11_2 * P_m) * p ^ e * (p - 1)
            ≤ (A11_2 * (P_m * p ^ e) + E_val) * (p - 1) := Nat.mul_le_mul_right _ (by linarith)
          _ = S11 * (S_m * powSum p e) * (p - 1) := by rw [← heq]
          _ = (S11 * S_m) * (powSum p e * (p - 1)) := by ring
          _ < (S11 * S_m) * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left hlt hSpos
      have h2 : (A11_2 * P_m) * (p - 1) < (S11 * S_m) * p := by
        have h1' : (A11_2 * P_m) * (p - 1) * p ^ e < (S11 * S_m) * p * p ^ e := by
          calc _ = (A11_2 * P_m) * p ^ e * (p - 1) := by ring
            _ < (S11 * S_m) * (p * p ^ e) := h1
            _ = (S11 * S_m) * p * p ^ e := by ring
        exact Nat.lt_of_mul_lt_mul_right h1'
      have hDlt : D * (p - 1) < S11 * S_m := by
        have hadd : D * (p - 1) + (S11 * S_m) * (p - 1) = (A11_2 * P_m) * (p - 1) := by
          dsimp [D]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hD)]
        have hp_sub : (S11 * S_m) * (p - 1) + S11 * S_m = (S11 * S_m) * p := by
          cases p with | zero => have := hp.two_le; omega | succ p' => simp; ring
        omega
      have : D * pCap ≤ D * (p - 1) := Nat.mul_le_mul_left D (by omega)
      omega
  | q :: qs, hcomp, hD, hok, p, e, hp, he, hnb, hge, hhi, hno3, heq => by
    dsimp [HeadGe1] at hge
    set D := A11_2 * P_m - S11 * S_m
    unfold checkK1E2List at hok
    by_cases hstop : MMAX < P_m * (q * q) ∨ S11 * S_m ≤ D * (q - 1)
    · rcases hstop with hsz | hrat
      · have hq2 : q * q ≤ p ^ e := by
          calc q * q ≤ p * p := Nat.mul_le_mul hge hge
            _ = p ^ 2 := by ring
            _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
        have : P_m * (q * q) ≤ P_m * p ^ e := Nat.mul_le_mul_left P_m hq2
        omega
      · have hlt := powSum_mul_pred_lt p e hp.two_le
        have hSpos : 0 < S11 * S_m := by
          by_contra! h0; have : S11 * S_m = 0 := by omega
          have hpos : 0 < A11_2 * (P_m * p ^ e) := by
            rw [← mul_assoc]; exact Nat.mul_pos (by omega) (pow_pos hp.pos e)
          rw [← mul_assoc] at heq; rw [this, zero_mul] at heq; omega
        have h1 : (A11_2 * P_m) * p ^ e * (p - 1) < (S11 * S_m) * (p * p ^ e) := by
          calc (A11_2 * P_m) * p ^ e * (p - 1)
              ≤ (A11_2 * (P_m * p ^ e) + E_val) * (p - 1) := Nat.mul_le_mul_right _ (by linarith)
            _ = S11 * (S_m * powSum p e) * (p - 1) := by rw [← heq]
            _ = (S11 * S_m) * (powSum p e * (p - 1)) := by ring
            _ < (S11 * S_m) * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left hlt hSpos
        have h2 : (A11_2 * P_m) * (p - 1) < (S11 * S_m) * p := by
          have h1' : (A11_2 * P_m) * (p - 1) * p ^ e < (S11 * S_m) * p * p ^ e := by
            calc _ = (A11_2 * P_m) * p ^ e * (p - 1) := by ring
              _ < (S11 * S_m) * (p * p ^ e) := h1
              _ = (S11 * S_m) * p * p ^ e := by ring
          exact Nat.lt_of_mul_lt_mul_right h1'
        have hDlt : D * (p - 1) < S11 * S_m := by
          have hadd : D * (p - 1) + (S11 * S_m) * (p - 1) = (A11_2 * P_m) * (p - 1) := by
            dsimp [D]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hD)]
          have hp_sub : (S11 * S_m) * (p - 1) + S11 * S_m = (S11 * S_m) * p := by
            cases p with | zero => have := hp.two_le; omega | succ p' => simp; ring
          omega
        have : D * (q - 1) ≤ D * (p - 1) := Nat.mul_le_mul_left D (by omega)
        omega
    · have hstop_b : (decide (MMAX < P_m * (q * q)) || decide (S11 * S_m ≤ D * (q - 1))) = false := by
        push Not at hstop; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hstop_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      by_cases hpq : p = q
      · subst hpq
        have hs2 : 1 + p + p * p = powSum p 2 := by simp [powSum]; ring
        have hp2 : p * p = p ^ 2 := by ring
        rw [hs2, hp2] at hok
        exact checkK1E2Pow_sound hp.pos 14 2 hok.1 e he hhi hno3 heq
      · have hgt : q < p := lt_of_le_of_ne hge (Ne.symm hpq)
        have hge' : HeadGe1 pCap qs p := by
          cases qs with
          | nil =>
            dsimp [HeadGe1]
            by_contra! hle
            have hmem := hcomp.2.2 p hp hge (by omega) hnb
            simp at hmem; omega
          | cons q2 qs2 =>
            dsimp [HeadGe1]
            by_cases hpcap : p ≤ pCap
            · have hmem := hcomp.2.2 p hp hge hpcap hnb
              rcases List.mem_cons.mp hmem with rfl | hmem_qs
              · omega
              · rcases List.mem_cons.mp hmem_qs with rfl | hmem_qs2
                · exact le_refl _
                · exact le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp hcomp.1).2).1 p hmem_qs2)
            · have hq2_le : q2 ≤ pCap := (hcomp.2.1 q2 (by simp)).2
              omega
        exact checkK1E2List_sound (listCompleteB_tail hcomp) hD hok.2 p e hp he hnb hge' hhi hno3 heq

private def checkK1 (E_val : ℕ) (reqNo3 : Bool) (pCap : ℕ) (ps : List ℕ) (P_m S_m D : ℕ) : Bool :=
  let pmin := match ps with | [] => pCap + 1 | q :: _ => q
  let okE1 :=
    if S11 * S_m ≤ E_val then true
    else
      let num := S11 * S_m - E_val
      if num % D != 0 then true
      else
        let p := num / D
        if p < pmin || MMAX < P_m * p then true
        else if reqNo3 && (p + 1) % 3 == 0 then true
        else false
  let okE2 :=
    if MMAX < P_m * (pmin * pmin) || S11 * S_m ≤ D * (pmin - 1) then true
    else checkK1E2List E_val reqNo3 pCap P_m S_m D ps
  okE1 && okE2

private lemma checkK1_sound {E_val pCap P_m S_m : ℕ} {reqNo3 : Bool} {bad : ℕ → Prop}
    {ps : List ℕ} {x : ℕ × ℕ}
    (hcomp : ListCompleteB pCap bad ps)
    (hD : S11 * S_m < A11_2 * P_m)
    (hok : checkK1 E_val reqNo3 pCap ps P_m S_m (A11_2 * P_m - S11 * S_m) = true)
    (hx : x.1.Prime ∧ 1 ≤ x.2 ∧ ¬ bad x.1)
    (hge : HeadGe1 pCap ps x.1)
    (hhi : P_m * x.1 ^ x.2 ≤ MMAX)
    (hno3 : reqNo3 = true → powSum x.1 x.2 % 3 ≠ 0)
    (heq : S11 * (S_m * powSum x.1 x.2) = A11_2 * (P_m * x.1 ^ x.2) + E_val) :
    False := by
  set D := A11_2 * P_m - S11 * S_m
  set pmin := match ps with | [] => pCap + 1 | q :: _ => q
  have hxpmin : pmin ≤ x.1 := by cases ps <;> exact hge
  simp only [checkK1, Bool.and_eq_true] at hok
  rcases hok with ⟨hok1, hok2⟩
  by_cases he1 : x.2 = 1
  · rw [he1] at hhi heq hno3
    simp only [pow_one] at hhi heq
    have hps1 : powSum x.1 1 = x.1 + 1 := by simp [powSum]
    rw [hps1] at heq hno3
    have hDx : D * x.1 + E_val = S11 * S_m := by
      have h1 : D * x.1 + (S11 * S_m) * x.1 = (A11_2 * P_m) * x.1 := by
        dsimp [D]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hD)]
      have h2 : S11 * (S_m * (x.1 + 1)) = (S11 * S_m) * x.1 + S11 * S_m := by ring
      have h3 : A11_2 * (P_m * x.1) = (A11_2 * P_m) * x.1 := by ring
      omega
    have hgtE : ¬ S11 * S_m ≤ E_val := by
      have hDpos : 0 < D := by omega
      have : 0 < D * x.1 := Nat.mul_pos hDpos hx.1.pos
      omega
    have hnum : S11 * S_m - E_val = D * x.1 := by omega
    have hmod0 : (S11 * S_m - E_val) % D = 0 := by rw [hnum, Nat.mul_mod_right]
    have hdiv : (S11 * S_m - E_val) / D = x.1 := by
      rw [hnum, Nat.mul_div_cancel_left _ (by omega)]
    simp only [hgtE, ↓reduceIte, hmod0, bne_self_eq_false, Bool.false_eq_true, hdiv] at hok1
    have hnot_out : (decide (x.1 < pmin) || decide (MMAX < P_m * x.1)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    change (if (decide (x.1 < pmin) || decide (MMAX < P_m * x.1)) = true then true else _) = true at hok1
    rw [hnot_out] at hok1
    simp only [Bool.false_eq_true, ↓reduceIte] at hok1
    by_cases hr : reqNo3 = true ∧ (x.1 + 1) % 3 = 0
    · exact hno3 hr.1 hr.2
    · simp only [beq_iff_eq, hr, ↓reduceIte] at hok1; simp at hok1
  · have he2 : 2 ≤ x.2 := by omega
    by_cases hfast : MMAX < P_m * (pmin * pmin) ∨ S11 * S_m ≤ D * (pmin - 1)
    · rcases hfast with hsz | hrat
      · have hp2 : pmin * pmin ≤ x.1 ^ x.2 := by
          calc pmin * pmin ≤ x.1 * x.1 := Nat.mul_le_mul hxpmin hxpmin
            _ = x.1 ^ 2 := by ring
            _ ≤ x.1 ^ x.2 := Nat.pow_le_pow_right hx.1.pos he2
        have : P_m * (pmin * pmin) ≤ P_m * x.1 ^ x.2 := Nat.mul_le_mul_left P_m hp2
        omega
      · have hlt := powSum_mul_pred_lt x.1 x.2 hx.1.two_le
        have hSpos : 0 < S11 * S_m := by
          by_contra! h0; have : S11 * S_m = 0 := by omega
          have hpos : 0 < A11_2 * (P_m * x.1 ^ x.2) := by
            rw [← mul_assoc]; exact Nat.mul_pos (by omega) (pow_pos hx.1.pos x.2)
          rw [← mul_assoc] at heq; rw [this, zero_mul] at heq; omega
        have h1 : (A11_2 * P_m) * x.1 ^ x.2 * (x.1 - 1) < (S11 * S_m) * (x.1 * x.1 ^ x.2) := by
          calc (A11_2 * P_m) * x.1 ^ x.2 * (x.1 - 1)
              ≤ (A11_2 * (P_m * x.1 ^ x.2) + E_val) * (x.1 - 1) := Nat.mul_le_mul_right _ (by linarith)
            _ = S11 * (S_m * powSum x.1 x.2) * (x.1 - 1) := by rw [← heq]
            _ = (S11 * S_m) * (powSum x.1 x.2 * (x.1 - 1)) := by ring
            _ < (S11 * S_m) * (x.1 * x.1 ^ x.2) := Nat.mul_lt_mul_of_pos_left hlt hSpos
        have h2 : (A11_2 * P_m) * (x.1 - 1) < (S11 * S_m) * x.1 := by
          have h1' : (A11_2 * P_m) * (x.1 - 1) * x.1 ^ x.2 < (S11 * S_m) * x.1 * x.1 ^ x.2 := by
            calc _ = (A11_2 * P_m) * x.1 ^ x.2 * (x.1 - 1) := by ring
              _ < (S11 * S_m) * (x.1 * x.1 ^ x.2) := h1
              _ = (S11 * S_m) * x.1 * x.1 ^ x.2 := by ring
          exact Nat.lt_of_mul_lt_mul_right h1'
        have hDlt : D * (x.1 - 1) < S11 * S_m := by
          have hadd : D * (x.1 - 1) + (S11 * S_m) * (x.1 - 1) = (A11_2 * P_m) * (x.1 - 1) := by
            dsimp [D]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hD)]
          have hp_sub : (S11 * S_m) * (x.1 - 1) + S11 * S_m = (S11 * S_m) * x.1 := by
            cases hxx : x.1 with | zero => have := hx.1.two_le; omega | succ x' => simp; ring
          omega
        have : D * (pmin - 1) ≤ D * (x.1 - 1) := Nat.mul_le_mul_left D (by omega)
        omega
    · have hfast_b : (decide (MMAX < P_m * (pmin * pmin)) || decide (S11 * S_m ≤ D * (pmin - 1))) = false := by
        push Not at hfast; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      change (if (decide (MMAX < P_m * (pmin * pmin)) || decide (S11 * S_m ≤ D * (pmin - 1))) = true then true else _) = true at hok2
      rw [hfast_b] at hok2
      simp only [Bool.false_eq_true, ↓reduceIte] at hok2
      exact checkK1E2List_sound hcomp hD hok2 x.1 x.2 hx.1 he2 hx.2.2 hge hhi hno3 heq

private def powLoopE (reqNo3 : Bool) (step : ℕ → ℕ → Bool) (p minRest : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, P_cur, _ => decide (MMAX < P_cur * minRest)
  | fuel + 1, P_cur, S_cur =>
    if MMAX < P_cur * minRest then true
    else
      let okCur := if reqNo3 && S_cur % 3 == 0 then true else step P_cur S_cur
      okCur && powLoopE reqNo3 step p minRest fuel (P_cur * p) (S_cur * p + 1)

private lemma powLoopE_sound {reqNo3 : Bool} {step : ℕ → ℕ → Bool} {p minRest P_m : ℕ}
    (hp : 1 ≤ p) :
    ∀ (fuel e0 : ℕ),
      powLoopE reqNo3 step p minRest fuel (P_m * p ^ e0) (powSum p e0) = true →
      ∀ e, e0 ≤ e →
        P_m * p ^ e * minRest ≤ MMAX →
        (reqNo3 = true → powSum p e % 3 ≠ 0) →
        step (P_m * p ^ e) (powSum p e) = true
  | 0, e0, hok, e, he, hhi, _ => by
    simp only [powLoopE, decide_eq_true_eq] at hok
    have h1 : P_m * p ^ e0 * minRest ≤ P_m * p ^ e * minRest :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp he))
    omega
  | fuel + 1, e0, hok, e, he, hhi, hno3 => by
    unfold powLoopE at hok
    by_cases hgt : MMAX < P_m * p ^ e0 * minRest
    · have h1 : P_m * p ^ e0 * minRest ≤ P_m * p ^ e * minRest :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp he))
      omega
    · simp only [hgt, ↓reduceIte, Bool.and_eq_true] at hok
      rcases hok with ⟨hcur, hnext⟩
      by_cases heq_e : e = e0
      · subst heq_e
        by_cases hr : reqNo3 = true ∧ powSum p e % 3 = 0
        · exact absurd hr.2 (hno3 hr.1)
        · simp only [beq_iff_eq, hr, ↓reduceIte] at hcur; exact hcur
      · have hsucc : e0 + 1 ≤ e := by omega
        have heq_p : P_m * p ^ e0 * p = P_m * p ^ (e0 + 1) := by ring
        have heq_s : powSum p e0 * p + 1 = powSum p (e0 + 1) := rfl
        rw [heq_p, heq_s] at hnext
        exact powLoopE_sound hp fuel (e0 + 1) hnext e hsucc hhi hno3

private def dfsGoE (reqNo3 : Bool) (pCap k : ℕ) (step : List ℕ → ℕ → ℕ → Bool)
    (P_m S_m : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    if ps.length + 1 < k then
      decide (MMAX < P_m * p ^ k) || decide (S11 * S_m * p ^ k ≤ A11_2 * P_m * (p - 1) ^ k)
    else if MMAX < P_m * prodFirst k (p :: ps) then true
    else if S11 * S_m * prodFirst k (p :: ps) ≤ A11_2 * P_m * predProdFirst k (p :: ps) then true
    else
      let minRest := prodFirst (k - 1) ps
      powLoopE reqNo3 (fun P' S_p => step ps P' (S_m * S_p)) p minRest 14 (P_m * p) (1 + p) &&
      dfsGoE reqNo3 pCap k step P_m S_m ps

private def dfsE (E_val : ℕ) (reqNo3 : Bool) (pCap : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | 1, ps, P_m, S_m =>
    if MMAX < P_m || A11_2 * P_m ≤ S11 * S_m then true
    else checkK1 E_val reqNo3 pCap ps P_m S_m (A11_2 * P_m - S11 * S_m)
  | k + 2, ps, P_m, S_m =>
    if MMAX < P_m || A11_2 * P_m ≤ S11 * S_m then true
    else
      let D := A11_2 * P_m - S11 * S_m
      let minOk := (S11 * S_m) / D + 1
      if MMAX < P_m * minOk ^ (k + 2) then true
      else if amgmPrunedE (k + 2) P_m S_m D then true
      else
        let ps' := dropLt minOk ps
        if ps'.length < k + 2 then
          let lb := match ps' with | [] => max minOk (pCap + 1) | q :: _ => q
          decide (MMAX < P_m * lb ^ (k + 2)) ||
          decide (S11 * S_m * lb ^ (k + 2) ≤ A11_2 * P_m * (lb - 1) ^ (k + 2))
        else
          dfsGoE reqNo3 pCap (k + 2) (dfsE E_val reqNo3 pCap (k + 1)) P_m S_m ps'

private lemma dfsGoE_sound {E_val pCap k P_m S_m : ℕ} {reqNo3 : Bool} {bad : ℕ → Prop}
    {step : List ℕ → ℕ → ℕ → Bool}
    (hE_pos : 0 < E_val) (hk2 : 2 ≤ k)
    (hstep : ∀ ps' P' S' (xs : List (ℕ × ℕ)),
      ListCompleteB pCap bad ps' →
      step ps' P' S' = true →
      xs.length = k - 1 →
      xs.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ xs, x.1.Prime ∧ 1 ≤ x.2 ∧ ¬ bad x.1) →
      HeadGe pCap ps' xs →
      P' * prodVal xs ≤ MMAX →
      S11 * (S' * sigVal xs) = A11_2 * (P' * prodVal xs) + E_val →
      (∀ pref suf, xs = pref ++ suf → suf ≠ [] → S11 * (S' * sigVal pref) < A11_2 * (P' * prodVal pref)) →
      (reqNo3 = true → ∀ y ∈ xs, powSum y.1 y.2 % 3 ≠ 0) →
      False) :
    ∀ {ps : List ℕ} {fs : List (ℕ × ℕ)},
      ListCompleteB pCap bad ps →
      dfsGoE reqNo3 pCap k step P_m S_m ps = true →
      fs.length = k →
      fs.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ fs, x.1.Prime ∧ 1 ≤ x.2 ∧ ¬ bad x.1) →
      HeadGe pCap ps fs →
      ps ≠ [] →
      P_m * prodVal fs ≤ MMAX →
      S11 * (S_m * sigVal fs) = A11_2 * (P_m * prodVal fs) + E_val →
      (∀ pref suf, fs = pref ++ suf → suf ≠ [] → S11 * (S_m * sigVal pref) < A11_2 * (P_m * prodVal pref)) →
      (reqNo3 = true → ∀ x ∈ fs, powSum x.1 x.2 % 3 ≠ 0) →
      False
  | [], _, _, _, _, _, _, _, hne, _, _, _, _ => absurd rfl hne
  | p :: ps, fs, hcomp, hgo, hlen, hpw, hfac, hhead, _, hhi, heq, hdef, hno3 => by
    cases fs with
    | nil => simp at hlen; omega
    | cons x xs =>
      have hpx : p ≤ x.1 := hhead
      have hp2 : 2 ≤ p := (hcomp.2.1 p (by simp)).1
      unfold dfsGoE at hgo
      by_cases hshort : ps.length + 1 < k
      · simp only [hshort, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hgo
        have hall : ∀ y ∈ x :: xs, y.1.Prime ∧ p ≤ y.1 ∧ 1 ≤ y.2 := by
          intro y hy
          have hyf := hfac y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨hyf.1, hpx, hyf.2.1⟩
          · exact ⟨hyf.1, le_trans hpx (le_of_lt ((List.pairwise_cons.mp hpw).1 y hy')), hyf.2.1⟩
        exact lb_pruned_contra hE_pos hp2 hlen hall hhi heq hgo
      · simp only [hshort, ↓reduceIte] at hgo
        have hklen : k ≤ (p :: ps).length := by simp; omega
        by_cases hsz : MMAX < P_m * prodFirst k (p :: ps)
        · have hle := prodFirst_le_prodValB hcomp hlen hklen hpw hfac hpx
          have : P_m * prodFirst k (p :: ps) ≤ P_m * prodVal (x :: xs) := Nat.mul_le_mul_left P_m hle
          omega
        · simp only [hsz, ↓reduceIte] at hgo
          by_cases hrat : S11 * S_m * prodFirst k (p :: ps) ≤ A11_2 * P_m * predProdFirst k (p :: ps)
          · have hrb := ratio_bound_list hcomp hlen hklen hpw hfac hpx
            have hpred_pos : 0 < predProdFirst k (p :: ps) := by
              have hgen : ∀ m l, (∀ q ∈ l, 2 ≤ q) → 0 < predProdFirst m l := by
                intro m l
                induction m generalizing l with
                | zero => intro _; simp [predProdFirst]
                | succ m ih =>
                  intro hl
                  cases l with
                  | nil => simp [predProdFirst]
                  | cons a tl =>
                    simp only [predProdFirst]
                    have ha := hl a (by simp)
                    exact Nat.mul_pos (by omega) (ih tl fun b hb => hl b (by simp [hb]))
              exact hgen k (p :: ps) (fun q hq => (hcomp.2.1 q hq).1)
            have h1 : S11 * (S_m * sigVal (x :: xs)) * predProdFirst k (p :: ps) ≤
                A11_2 * (P_m * prodVal (x :: xs)) * predProdFirst k (p :: ps) := by
              calc S11 * (S_m * sigVal (x :: xs)) * predProdFirst k (p :: ps)
                  = S11 * S_m * (sigVal (x :: xs) * predProdFirst k (p :: ps)) := by ring
                _ ≤ S11 * S_m * (prodVal (x :: xs) * prodFirst k (p :: ps)) := Nat.mul_le_mul_left _ hrb
                _ = prodVal (x :: xs) * (S11 * S_m * prodFirst k (p :: ps)) := by ring
                _ ≤ prodVal (x :: xs) * (A11_2 * P_m * predProdFirst k (p :: ps)) := Nat.mul_le_mul_left _ hrat
                _ = A11_2 * (P_m * prodVal (x :: xs)) * predProdFirst k (p :: ps) := by ring
            have h2 := Nat.le_of_mul_le_mul_right h1 hpred_pos
            omega
          · simp only [hrat, ↓reduceIte, Bool.and_eq_true] at hgo
            rcases hgo with ⟨hpow, hrest⟩
            by_cases hxp : x.1 = p
            · -- x.1 = p! Use powLoopE_sound and hstep!
              have hxs_len : xs.length = k - 1 := by simp at hlen; omega
              have hxs_pw : xs.Pairwise (fun a b => a.1 < b.1) := (List.pairwise_cons.mp hpw).2
              have hxs_fac : ∀ y ∈ xs, y.1.Prime ∧ 1 ≤ y.2 ∧ ¬ bad y.1 := fun y hy => hfac y (by simp [hy])
              have hxs_head : HeadGe pCap ps xs := by
                cases xs with
                | nil => cases ps <;> trivial
                | cons y ys =>
                  have hy := hfac y (by simp)
                  have hpy : p < y.1 := by rw [← hxp]; exact (List.pairwise_cons.mp hpw).1 y (by simp)
                  cases ps with
                  | nil =>
                    dsimp [HeadGe]
                    by_contra! hle
                    have hmem := hcomp.2.2 y.1 hy.1 (le_of_lt hpy) (by omega) hy.2.2
                    simp at hmem; omega
                  | cons q qs =>
                    dsimp [HeadGe]
                    by_cases hycap : y.1 ≤ pCap
                    · have hmem := hcomp.2.2 y.1 hy.1 (le_of_lt hpy) hycap hy.2.2
                      rcases List.mem_cons.mp hmem with rfl | hmem_ps
                      · omega
                      · rcases List.mem_cons.mp hmem_ps with rfl | hmem_qs
                        · exact le_refl _
                        · exact le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp hcomp.1).2).1 y.1 hmem_qs)
                    · have hq_le : q ≤ pCap := (hcomp.2.1 q (by simp)).2
                      omega
              have hmin_le : prodFirst (k - 1) ps ≤ prodVal xs := by
                apply prodFirst_le_prodValB (listCompleteB_tail hcomp) hxs_len (by simp at hklen; omega) hxs_pw hxs_fac
                cases ps with
                | nil => trivial
                | cons q qs =>
                  cases xs with
                  | nil => trivial
                  | cons y ys => exact hxs_head
              have hPm_hi : P_m * p ^ x.2 * prodFirst (k - 1) ps ≤ MMAX := by
                rw [prodVal_cons, hxp] at hhi
                calc P_m * p ^ x.2 * prodFirst (k - 1) ps
                    ≤ P_m * p ^ x.2 * prodVal xs := Nat.mul_le_mul_left _ hmin_le
                  _ = P_m * (p ^ x.2 * prodVal xs) := by ring
                  _ ≤ MMAX := hhi
              have hp1 : P_m * p = P_m * p ^ 1 := by simp
              have hs1 : 1 + p = powSum p 1 := by simp [powSum]; ring
              rw [hp1, hs1] at hpow
              have hstep_ok := powLoopE_sound (by omega : 1 ≤ p) 14 1 hpow x.2 (hfac x (by simp)).2.1 hPm_hi
                (fun hr => by rw [← hxp]; exact hno3 hr x (by simp))
              apply hstep ps (P_m * p ^ x.2) (S_m * powSum p x.2) xs (listCompleteB_tail hcomp)
                hstep_ok hxs_len hxs_pw hxs_fac hxs_head
              · rw [prodVal_cons, hxp] at hhi; simpa [mul_assoc] using hhi
              · rw [sigVal_cons, prodVal_cons, hxp] at heq; simpa [mul_assoc] using heq
              · intro pref suf hsp hsuf
                have h := hdef (x :: pref) suf (by simp [hsp]) hsuf
                simp only [sigVal_cons, prodVal_cons, hxp] at h
                simpa [mul_assoc] using h
              · intro hr y hy; exact hno3 hr y (by simp [hy])
            · -- p < x.1! Recurse on ps!
              have hgt : p < x.1 := lt_of_le_of_ne hpx (Ne.symm hxp)
              have hps_ne : ps ≠ [] := by
                intro hnil; subst hnil; simp at hklen; omega
              have hhead' : HeadGe pCap ps (x :: xs) := by
                cases ps with
                | nil => exact absurd rfl hps_ne
                | cons q qs =>
                  dsimp [HeadGe]
                  have hx := hfac x (by simp)
                  by_cases hxcap : x.1 ≤ pCap
                  · have hmem := hcomp.2.2 x.1 hx.1 hpx hxcap hx.2.2
                    rcases List.mem_cons.mp hmem with rfl | hmem_ps
                    · omega
                    · rcases List.mem_cons.mp hmem_ps with rfl | hmem_qs
                      · exact le_refl _
                      · exact le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp hcomp.1).2).1 x.1 hmem_qs)
                  · have hq_le : q ≤ pCap := (hcomp.2.1 q (by simp)).2
                    omega
              exact dfsGoE_sound hE_pos hk2 hstep (listCompleteB_tail hcomp) hrest hlen hpw hfac hhead'
                hps_ne hhi heq hdef hno3

private lemma dfsE_sound {E_val pCap : ℕ} {reqNo3 : Bool} {bad : ℕ → Prop}
    (hE_pos : 0 < E_val) (hE_S11 : E_val < S11) (hpCap : 1 ≤ pCap) :
    ∀ (k : ℕ) {ps : List ℕ} {P_m S_m : ℕ} {fs : List (ℕ × ℕ)},
      1 ≤ k →
      ListCompleteB pCap bad ps →
      dfsE E_val reqNo3 pCap k ps P_m S_m = true →
      fs.length = k →
      fs.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ fs, x.1.Prime ∧ 1 ≤ x.2 ∧ ¬ bad x.1) →
      HeadGe pCap ps fs →
      P_m * prodVal fs ≤ MMAX →
      S11 * (S_m * sigVal fs) = A11_2 * (P_m * prodVal fs) + E_val →
      (∀ pref suf, fs = pref ++ suf → suf ≠ [] → S11 * (S_m * sigVal pref) < A11_2 * (P_m * prodVal pref)) →
      (reqNo3 = true → ∀ x ∈ fs, powSum x.1 x.2 % 3 ≠ 0) →
      False
  | 0, _, _, _, _, hk, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, ps, P_m, S_m, fs, _, hcomp, hdfs, hlen, _, hfac, hhead, hhi, heq, hdef, hno3 => by
    rcases fs with _ | ⟨x, _ | _⟩ <;> simp at hlen
    have hdef0 := hdef [] [x] rfl (by simp)
    simp only [sigVal_nil, prodVal_nil, mul_one] at hdef0
    have hPm_le : P_m ≤ MMAX := by
      have h1 : 1 ≤ prodVal [x] := prodVal_pos fun y hy => (hfac y hy).1.pos
      calc P_m = P_m * 1 := (mul_one P_m).symm
        _ ≤ P_m * prodVal [x] := Nat.mul_le_mul_left P_m h1
        _ ≤ MMAX := hhi
    simp only [dfsE] at hdfs
    have hcond : (decide (MMAX < P_m) || decide (A11_2 * P_m ≤ S11 * S_m)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hdfs
    simp only [prodVal_cons, prodVal_nil, mul_one, sigVal_cons, sigVal_nil] at hhi heq
    have hge1 : HeadGe1 pCap ps x.1 := by cases ps <;> exact hhead
    exact checkK1_sound hcomp hdef0 hdfs (hfac x (by simp)) hge1 hhi
      (fun hr => hno3 hr x (by simp)) heq
  | k + 2, ps, P_m, S_m, fs, _, hcomp, hdfs, hlen, hpw, hfac, hhead, hhi, heq, hdef, hno3 => by
    have hdef0 := hdef [] fs rfl (by intro h; rw [h] at hlen; simp at hlen)
    simp only [sigVal_nil, prodVal_nil, mul_one] at hdef0
    have hSm_pos : 1 ≤ S_m := by
      by_contra! h0
      have hSm0 : S_m = 0 := by omega
      rw [hSm0, zero_mul, mul_zero] at heq; omega
    have hE_lt : E_val < S11 * S_m := lt_of_lt_of_le hE_S11 (Nat.le_mul_of_pos_right S11 hSm_pos)
    have hPm_le : P_m ≤ MMAX := by
      have h1 : 1 ≤ prodVal fs := prodVal_pos fun y hy => (hfac y hy).1.pos
      calc P_m = P_m * 1 := (mul_one P_m).symm
        _ ≤ P_m * prodVal fs := Nat.mul_le_mul_left P_m h1
        _ ≤ MMAX := hhi
    set D := A11_2 * P_m - S11 * S_m
    set minOk := (S11 * S_m) / D + 1
    have hD_pos : 0 < D := by omega
    have hminOk_le_all : ∀ x ∈ fs, minOk ≤ x.1 := by
      cases hfs : fs with
      | nil => rw [hfs] at hlen; simp at hlen
      | cons x0 xs0 =>
        have hdef1 := hdef [x0] xs0 (by simp [hfs]) (by
          intro hxs; rw [hfs, hxs] at hlen; simp at hlen)
        simp only [sigVal_cons, sigVal_nil, prodVal_cons, prodVal_nil, mul_one] at hdef1
        have hx0 := hfac x0 (by simp [hfs])
        have hps_le := powSum_ge_one_add_mul x0.1 x0.2 hx0.2.1
        have hlt1 : (S11 * S_m) * (x0.1 + 1) < (A11_2 * P_m) * x0.1 := by
          have h1 : (S11 * S_m) * (x0.1 + 1) * x0.1 ^ x0.2 < (A11_2 * P_m) * x0.1 * x0.1 ^ x0.2 := by
            calc (S11 * S_m) * (x0.1 + 1) * x0.1 ^ x0.2
                = (S11 * S_m) * ((x0.1 + 1) * x0.1 ^ x0.2) := by ring
              _ ≤ (S11 * S_m) * (x0.1 * powSum x0.1 x0.2) := Nat.mul_le_mul_left _ hps_le
              _ = x0.1 * (S11 * (S_m * powSum x0.1 x0.2)) := by ring
              _ < x0.1 * (A11_2 * (P_m * x0.1 ^ x0.2)) := Nat.mul_lt_mul_of_pos_left hdef1 hx0.1.pos
              _ = (A11_2 * P_m) * x0.1 * x0.1 ^ x0.2 := by ring
          exact Nat.lt_of_mul_lt_mul_right h1
        have hDx0 : S11 * S_m < D * x0.1 := by
          have h1 : D * x0.1 + (S11 * S_m) * x0.1 = (A11_2 * P_m) * x0.1 := by
            dsimp [D]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef0)]
          rw [mul_add, mul_one] at hlt1; omega
        have hx0_ge : minOk ≤ x0.1 := by
          have hdiv := Nat.div_lt_of_lt_mul hDx0
          dsimp [minOk]; omega
        intro y hy
        rw [hfs] at hpw
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx0_ge
        · exact le_trans hx0_ge (le_of_lt ((List.pairwise_cons.mp hpw).1 y hy'))
    simp only [dfsE] at hdfs
    have hcond : (decide (MMAX < P_m) || decide (A11_2 * P_m ≤ S11 * S_m)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hdfs
    by_cases hsz0 : MMAX < P_m * minOk ^ (k + 2)
    · have hpow_le : ∀ {m : ℕ} {gs : List (ℕ × ℕ)}, gs.length = m →
          (∀ x ∈ gs, minOk ≤ x.1 ∧ 1 ≤ x.2) → minOk ^ m ≤ prodVal gs := by
        intro m gs
        induction m generalizing gs with
        | zero => intro hl _; cases gs <;> simp_all [prodVal]
        | succ m ih =>
          intro hl hfg
          cases gs with
          | nil => simp at hl
          | cons y ys =>
            rw [prodVal_cons, pow_succ']
            have hy := hfg y (by simp)
            exact Nat.mul_le_mul (le_trans hy.1 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hy.2) y.1))
              (ih (by simpa using hl) (fun z hz => hfg z (by simp [hz])))
      have h1 := hpow_le hlen (fun x hx => ⟨hminOk_le_all x hx, (hfac x hx).2.1⟩)
      have : P_m * minOk ^ (k + 2) ≤ P_m * prodVal fs := Nat.mul_le_mul_left P_m h1
      omega
    · change (if MMAX < P_m * minOk ^ (k + 2) then true else _) = true at hdfs
      simp only [hsz0, ↓reduceIte] at hdfs
      by_cases hamgm : amgmPrunedE (k + 2) P_m S_m D = true
      · exact amgmPrunedE_sound hE_lt hdef0 hamgm hlen (fun x hx => ⟨(hfac x hx).1, (hfac x hx).2.1⟩) hhi heq
      · change (if amgmPrunedE (k + 2) P_m S_m D = true then true else _) = true at hdfs
        rw [Bool.not_eq_true] at hamgm
        simp only [hamgm, Bool.false_eq_true, ↓reduceIte] at hdfs
        have hcomp' : ListCompleteB pCap bad (dropLt minOk ps) := listCompleteB_dropLt hcomp
        have hhead' : HeadGe pCap (dropLt minOk ps) fs := by
          cases hfs : fs with
          | nil => cases dropLt minOk ps <;> trivial
          | cons x xs =>
            have hx := hfac x (by simp [hfs])
            have hxmin := hminOk_le_all x (by simp [hfs])
            cases hdp : dropLt minOk ps with
            | nil =>
              dsimp [HeadGe]
              by_contra! hle
              cases hps : ps with
              | nil => rw [hps, hfs] at hhead; dsimp [HeadGe] at hhead; omega
              | cons q qs =>
                rw [hps, hfs] at hhead; rw [hps] at hcomp; dsimp [HeadGe] at hhead
                have hmem := hcomp.2.2 x.1 hx.1 hhead (by omega) hx.2.2
                have hmem' := dropLt_mem hmem hxmin
                rw [← hps, hdp] at hmem'; simp at hmem'
            | cons q qs =>
              dsimp [HeadGe]
              cases hps : ps with
              | nil => simp [hps, dropLt] at hdp
              | cons p0 ps0 =>
                rw [hps, hfs] at hhead; rw [hps] at hcomp; dsimp [HeadGe] at hhead
                by_cases hxcap : x.1 ≤ pCap
                · have hmem := hcomp.2.2 x.1 hx.1 hhead hxcap hx.2.2
                  have hmem' := dropLt_mem hmem hxmin
                  rw [← hps, hdp] at hmem'
                  rcases List.mem_cons.mp hmem' with rfl | htl
                  · exact le_refl _
                  · have hpw' := hcomp'.1
                    rw [hdp, List.pairwise_cons] at hpw'
                    exact le_of_lt (hpw'.1 x.1 htl)
                · have hq_le : q ≤ pCap := (hcomp'.2.1 q (by rw [hdp]; simp)).2
                  omega
        generalize dropLt minOk ps = ps' at hcomp' hhead' hdfs
        by_cases hshort : ps'.length < k + 2
        · simp only [hshort, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hdfs
          cases hps' : ps' with
          | nil =>
            rw [hps'] at hdfs hhead'
            dsimp only at hdfs
            have hlb2 : 2 ≤ max minOk (pCap + 1) := le_trans (by omega) (le_max_right _ _)
            have hall : ∀ y ∈ fs, y.1.Prime ∧ max minOk (pCap + 1) ≤ y.1 ∧ 1 ≤ y.2 := by
              cases fs with
              | nil => simp at hlen
              | cons x xs =>
                intro y hy
                have hyf := hfac y hy
                have hymin := hminOk_le_all y hy
                have hypc : pCap + 1 ≤ y.1 := by
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact hhead'
                  · exact le_trans hhead' (le_of_lt ((List.pairwise_cons.mp hpw).1 y hy'))
                exact ⟨hyf.1, max_le hymin hypc, hyf.2.1⟩
            exact lb_pruned_contra hE_pos hlb2 hlen hall hhi heq hdfs
          | cons q qs =>
            rw [hps'] at hdfs hhead' hcomp'
            dsimp only at hdfs
            have hq2 : 2 ≤ q := (hcomp'.2.1 q (by simp)).1
            have hall : ∀ y ∈ fs, y.1.Prime ∧ q ≤ y.1 ∧ 1 ≤ y.2 := by
              cases fs with
              | nil => simp at hlen
              | cons x xs =>
                intro y hy
                have hyf := hfac y hy
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact ⟨hyf.1, hhead', hyf.2.1⟩
                · exact ⟨hyf.1, le_trans hhead' (le_of_lt ((List.pairwise_cons.mp hpw).1 y hy')), hyf.2.1⟩
            exact lb_pruned_contra hE_pos hq2 hlen hall hhi heq hdfs
        · simp only [hshort, ↓reduceIte] at hdfs
          have hps'_ne : ps' ≠ [] := by intro h; rw [h] at hshort; simp at hshort
          apply dfsGoE_sound hE_pos (by omega : 2 ≤ k + 2) _ hcomp' hdfs hlen hpw hfac hhead' hps'_ne hhi heq hdef hno3
          intro ps'' P' S' xs hcomp'' hstep'' hxlen hxpw hxfac hxhead hxhi hxeq hxdef hxno3
          exact dfsE_sound hE_pos hE_S11 hpCap (k + 1) (by omega) hcomp'' hstep'' hxlen hxpw hxfac hxhead hxhi hxeq hxdef hxno3

private def checkE14 : Bool :=
  powLoopE true (fun P7 S7 => dfsE 14 true 700 7 P14 P7 S7) 7 (prodFirst 7 P14) 20 (1 * 7 ^ 1) (powSum 7 1)

private def checkE42_19 : Bool :=
  powLoopE false
    (fun P7 S7 =>
      powLoopE false (fun P719 S19 => dfsE 42 false 1050 6 P37 P719 (S7 * S19))
        19 (prodFirst 6 P37) 14 (P7 * 19 ^ 1) (powSum 19 1))
    7 (19 * prodFirst 6 P37) 20 (1 * 7 ^ 1) (powSum 7 1)

private def checkE42_37 : Bool :=
  powLoopE false
    (fun P7 S7 =>
      powLoopE false (fun P737 S37 => dfsE 42 false 1050 6 P43 P737 (S7 * S37))
        37 (prodFirst 6 P43) 14 (P7 * 37 ^ 1) (powSum 37 1))
    7 (37 * prodFirst 6 P43) 20 (1 * 7 ^ 1) (powSum 7 1)

private lemma checkE14_ok : checkE14 = true := by decide +kernel
private lemma checkE42_19_ok : checkE42_19 = true := by decide +kernel
private lemma checkE42_37_ok : checkE42_37 = true := by decide +kernel

private lemma e14_impossible {b : ℕ} {fs : List (ℕ × ℕ)}
    (hb : 1 ≤ b)
    (hlen : fs.length = 7)
    (hpw : fs.Pairwise (fun x y => x.1 < y.1))
    (hfac : ∀ x ∈ fs, x.1.Prime ∧ 17 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 ≠ 73)
    (hhi : 7 ^ b * prodVal fs ≤ MMAX)
    (heq : S11 * (powSum 7 b * sigVal fs) = A11_2 * (7 ^ b * prodVal fs) + 14)
    (hdef : ∀ pref suf, fs = pref ++ suf → suf ≠ [] →
      S11 * (powSum 7 b * sigVal pref) < A11_2 * (7 ^ b * prodVal pref)) :
    False := by
  have hno3_all : ¬ 3 ∣ (powSum 7 b * sigVal fs) := by
    intro h3
    have h3_lhs : 3 ∣ S11 * (powSum 7 b * sigVal fs) := dvd_mul_of_dvd_right h3 S11
    have h3_a : 3 ∣ A11_2 * (7 ^ b * prodVal fs) := dvd_mul_of_dvd_left (by decide : 3 ∣ A11_2) _
    have h3_14 : 3 ∣ 14 := by
      have hsub := Nat.dvd_sub h3_lhs h3_a
      have : S11 * (powSum 7 b * sigVal fs) - A11_2 * (7 ^ b * prodVal fs) = 14 := by omega
      rwa [this] at hsub
    exact absurd h3_14 (by decide)
  have hno3_7 : powSum 7 b % 3 ≠ 0 := fun h0 =>
    hno3_all (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _)
  have hno3_fs : ∀ x ∈ fs, powSum x.1 x.2 % 3 ≠ 0 :=
    sigVal_not_dvd_three_of_prod (fun h => hno3_all (dvd_mul_of_dvd_right h _))
  have hhead : HeadGe 700 P14 fs := by
    cases fs with
    | nil => simp at hlen
    | cons x xs => exact (hfac x (by simp)).2.1
  have hmin : prodFirst 7 P14 ≤ prodVal fs :=
    prodFirst_le_prodValB P14_completeB hlen (by decide +kernel) hpw
      (fun x hx => ⟨(hfac x hx).1, (hfac x hx).2.2.1, (hfac x hx).2.2.2⟩)
      (by cases fs with | nil => trivial | cons x xs => exact hhead)
  have hhi7 : 1 * 7 ^ b * prodFirst 7 P14 ≤ MMAX := by
    rw [one_mul]; exact le_trans (Nat.mul_le_mul_left _ hmin) hhi
  have hchk := checkE14_ok
  unfold checkE14 at hchk
  have hdfs := powLoopE_sound (by decide : 1 ≤ 7) 20 1 hchk b hb hhi7 (fun _ => hno3_7)
  rw [one_mul] at hdfs
  exact dfsE_sound (by decide) (by decide) (by decide) 7 (by decide) P14_completeB hdfs hlen hpw
    (fun x hx => ⟨(hfac x hx).1, (hfac x hx).2.2.1, (hfac x hx).2.2.2⟩) hhead hhi heq hdef (fun _ => hno3_fs)

private lemma e42_19_impossible {b e3 : ℕ} {fs : List (ℕ × ℕ)}
    (hb : 1 ≤ b) (he3 : 1 ≤ e3)
    (hlen : fs.length = 6)
    (hpw : fs.Pairwise (fun x y => x.1 < y.1))
    (hfac : ∀ x ∈ fs, x.1.Prime ∧ 37 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 ≠ 41 ∧ x.1 ≠ 73)
    (hhi : 7 ^ b * 19 ^ e3 * prodVal fs ≤ MMAX)
    (heq : S11 * (powSum 7 b * powSum 19 e3 * sigVal fs) = A11_2 * (7 ^ b * 19 ^ e3 * prodVal fs) + 42)
    (hdef : ∀ pref suf, fs = pref ++ suf → suf ≠ [] →
      S11 * (powSum 7 b * powSum 19 e3 * sigVal pref) < A11_2 * (7 ^ b * 19 ^ e3 * prodVal pref)) :
    False := by
  have hhead : HeadGe 1050 P37 fs := by
    cases fs with
    | nil => simp at hlen
    | cons x xs => exact (hfac x (by simp)).2.1
  have hmin : prodFirst 6 P37 ≤ prodVal fs :=
    prodFirst_le_prodValB P37_completeB hlen (by decide +kernel) hpw
      (fun x hx => ⟨(hfac x hx).1, (hfac x hx).2.2.1, fun h => by
        rcases h with h | h
        · exact (hfac x hx).2.2.2.1 h
        · exact (hfac x hx).2.2.2.2 h⟩)
      (by cases fs with | nil => trivial | cons x xs => exact hhead)
  have hhi_e3 : 7 ^ b * 19 ^ e3 * prodFirst 6 P37 ≤ MMAX :=
    le_trans (Nat.mul_le_mul_left _ hmin) hhi
  have hhi_b : 1 * 7 ^ b * (19 * prodFirst 6 P37) ≤ MMAX := by
    rw [one_mul]
    have h19 : 19 ≤ 19 ^ e3 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he3) 19
    calc 7 ^ b * (19 * prodFirst 6 P37) = 7 ^ b * 19 * prodFirst 6 P37 := by ring
      _ ≤ 7 ^ b * 19 ^ e3 * prodFirst 6 P37 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h19)
      _ ≤ MMAX := hhi_e3
  have hchk := checkE42_19_ok
  unfold checkE42_19 at hchk
  have hloop19 := powLoopE_sound (by decide : 1 ≤ 7) 20 1 hchk b hb hhi_b (by simp)
  rw [one_mul] at hloop19
  have hdfs := powLoopE_sound (by decide : 1 ≤ 19) 14 1 hloop19 e3 he3 hhi_e3 (by simp)
  exact dfsE_sound (by decide) (by decide) (by decide) 6 (by decide) P37_completeB hdfs hlen hpw
    (fun x hx => ⟨(hfac x hx).1, (hfac x hx).2.2.1, fun h => by
      rcases h with h | h
      · exact (hfac x hx).2.2.2.1 h
      · exact (hfac x hx).2.2.2.2 h⟩)
    hhead hhi heq hdef (by simp)

private lemma e42_37_impossible {b e3 : ℕ} {fs : List (ℕ × ℕ)}
    (hb : 1 ≤ b) (he3 : 1 ≤ e3)
    (hlen : fs.length = 6)
    (hpw : fs.Pairwise (fun x y => x.1 < y.1))
    (hfac : ∀ x ∈ fs, x.1.Prime ∧ 43 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 ≠ 73)
    (hhi : 7 ^ b * 37 ^ e3 * prodVal fs ≤ MMAX)
    (heq : S11 * (powSum 7 b * powSum 37 e3 * sigVal fs) = A11_2 * (7 ^ b * 37 ^ e3 * prodVal fs) + 42)
    (hdef : ∀ pref suf, fs = pref ++ suf → suf ≠ [] →
      S11 * (powSum 7 b * powSum 37 e3 * sigVal pref) < A11_2 * (7 ^ b * 37 ^ e3 * prodVal pref)) :
    False := by
  have hhead : HeadGe 1050 P43 fs := by
    cases fs with
    | nil => simp at hlen
    | cons x xs => exact (hfac x (by simp)).2.1
  have hmin : prodFirst 6 P43 ≤ prodVal fs :=
    prodFirst_le_prodValB P43_completeB hlen (by decide +kernel) hpw
      (fun x hx => ⟨(hfac x hx).1, (hfac x hx).2.2.1, fun h => by
        rcases h with h | h
        · have := (hfac x hx).2.1; omega
        · exact (hfac x hx).2.2.2 h⟩)
      (by cases fs with | nil => trivial | cons x xs => exact hhead)
  have hhi_e3 : 7 ^ b * 37 ^ e3 * prodFirst 6 P43 ≤ MMAX :=
    le_trans (Nat.mul_le_mul_left _ hmin) hhi
  have hhi_b : 1 * 7 ^ b * (37 * prodFirst 6 P43) ≤ MMAX := by
    rw [one_mul]
    have h37 : 37 ≤ 37 ^ e3 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he3) 37
    calc 7 ^ b * (37 * prodFirst 6 P43) = 7 ^ b * 37 * prodFirst 6 P43 := by ring
      _ ≤ 7 ^ b * 37 ^ e3 * prodFirst 6 P43 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h37)
      _ ≤ MMAX := hhi_e3
  have hchk := checkE42_37_ok
  unfold checkE42_37 at hchk
  have hloop37 := powLoopE_sound (by decide : 1 ≤ 7) 20 1 hchk b hb hhi_b (by simp)
  rw [one_mul] at hloop37
  have hdfs := powLoopE_sound (by decide : 1 ≤ 37) 14 1 hloop37 e3 he3 hhi_e3 (by simp)
  exact dfsE_sound (by decide) (by decide) (by decide) 6 (by decide) P43_completeB hdfs hlen hpw
    (fun x hx => ⟨(hfac x hx).1, (hfac x hx).2.2.1, fun h => by
      rcases h with h | h
      · have := (hfac x hx).2.1; omega
      · exact (hfac x hx).2.2.2 h⟩)
    hhead hhi heq hdef (by simp)

/- ### Part 4: Explicit tiny divisor-sum helpers for E = 14 and E = 42 -/

private lemma sum_pair_dvd {n a b : ℕ} (hn0 : n ≠ 0) (hab : a ≠ b) (ha : a ∣ n) (hb : b ∣ n) :
    ∃ T ⊆ n.divisors, T.sum id = a + b := by
  refine ⟨{a, b}, ?_, ?_⟩
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Nat.mem_divisors.mpr ⟨‹_›, hn0⟩
  · rw [Finset.sum_pair hab]; simp

private lemma sum_quad_dvd {n a b c d : ℕ} (hn0 : n ≠ 0)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d)
    (ha : a ∣ n) (hb : b ∣ n) (hc : c ∣ n) (hd : d ∣ n) :
    ∃ T ⊆ n.divisors, T.sum id = a + b + c + d := by
  refine ⟨{a, b, c, d}, ?_, ?_⟩
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Nat.mem_divisors.mpr ⟨‹_›, hn0⟩
  · rw [Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
      Finset.sum_pair h6]
    simp; ring

private lemma prime_ge11_of_gt7 {p : ℕ} (hp : p.Prime) (hgt : 7 < p) : 11 ≤ p := by
  by_contra! hlt; interval_cases p <;> first | omega | exact absurd hp (by decide)

private lemma prime_ge17_of_mem {p : ℕ} (hmem : p ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ))
    (h11 : p ≠ 11) (h13 : p ≠ 13) : 17 ≤ p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma prime_ge37_of_gt19 {p : ℕ} (hp : p.Prime) (hgt : 19 < p)
    (h23 : p ≠ 23) (h29 : p ≠ 29) (h31 : p ≠ 31) : 37 ≤ p := by
  by_contra! hlt; interval_cases p <;> first | omega | exact absurd hp (by decide)

private lemma prime_ge43_of_gt37 {p : ℕ} (hp : p.Prime) (hgt : 37 < p) (h41 : p ≠ 41) : 43 ≤ p := by
  by_contra! hlt; interval_cases p <;> first | omega | exact absurd hp (by decide)

private lemma chain7_ge {k a b c d e f g : ℕ}
    (h0 : k ≤ a) (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) (h5 : e < f) (h6 : f < g) :
    k ≤ a ∧ k ≤ b ∧ k ≤ c ∧ k ≤ d ∧ k ≤ e ∧ k ≤ f ∧ k ≤ g := by omega

private lemma chain6_ge {k a b c d e f : ℕ}
    (h0 : k ≤ a) (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) (h5 : e < f) :
    k ≤ a ∧ k ≤ b ∧ k ≤ c ∧ k ≤ d ∧ k ≤ e ∧ k ≤ f := by omega

/- ### Part 5: Main proof -/

private theorem main_solution
    (n : ℕ) (hbound : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hcard : n.primeFactors.card = 9) (hnot5 : ¬ 5 ∣ n) (h7 : 7 ∣ n)
    (he3 : n.factorization 3 = 11) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd ho (by decide)
  have hp3_prime : Nat.Prime 3 := by decide
  have hp7_prime : Nat.Prime 7 := by decide
  set ps := n.primeFactors.sort (· ≤ ·) with hps_def
  have hps_len : ps.length = 9 := by rw [hps_def, Finset.length_sort, hcard]
  have hps_ex : ∃ q1 q2 p3 p4 p5 p6 p7 p8 p9, ps = [q1, q2, p3, p4, p5, p6, p7, p8, p9] := by
    generalize ps = l at hps_len
    rcases l with _ | ⟨q1, _ | ⟨q2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · simp at hps_len
    · simp at hps_len
    · simp at hps_len
    · simp at hps_len
    · simp at hps_len
    · simp at hps_len
    · simp at hps_len
    · simp at hps_len
    · simp at hps_len
    · exact ⟨q1, q2, p3, p4, p5, p6, p7, p8, p9, rfl⟩
    · simp at hps_len
  rcases hps_ex with ⟨q1, q2, p3, p4, p5, p6, p7, p8, p9, hps_eq⟩
  have hps_mem : ∀ p ∈ [q1, q2, p3, p4, p5, p6, p7, p8, p9], p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 5 := by
    intro p hp
    have hmem : p ∈ n.primeFactors := by
      rw [← Finset.mem_sort (r := (· ≤ ·)), ← hps_def, hps_eq]; exact hp
    rw [Nat.mem_primeFactors] at hmem
    refine ⟨hmem.1, hmem.2.1, ?_, ?_⟩
    · rintro rfl; exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hmem.2.1)
    · rintro rfl; exact hnot5 hmem.2.1
  have hps_pw : [q1, q2, p3, p4, p5, p6, p7, p8, p9].Pairwise (· < ·) := by
    have hnd : ps.Nodup := by rw [hps_def]; exact Finset.sort_nodup _ _
    have hso : ps.Pairwise (· ≤ ·) := by rw [hps_def]; exact Finset.pairwise_sort _ _
    rw [hps_eq] at hnd hso
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hso i j hi hj hij)
        (fun h => ne_of_lt hij (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)))
  have h3_in : 3 ∈ [q1, q2, p3, p4, p5, p6, p7, p8, p9] := by
    rw [← hps_eq, hps_def, Finset.mem_sort]; exact Nat.mem_primeFactors.mpr ⟨hp3_prime, h3, hn0⟩
  have h7_in : 7 ∈ [q1, q2, p3, p4, p5, p6, p7, p8, p9] := by
    rw [← hps_eq, hps_def, Finset.mem_sort]; exact Nat.mem_primeFactors.mpr ⟨hp7_prime, h7, hn0⟩
  have hq1_eq : q1 = 3 := by
    have hq1 := hps_mem q1 (by simp)
    have hq1_le3 : q1 ≤ 3 := by
      rcases List.mem_cons.mp h3_in with rfl | htl
      · exact le_refl 3
      · exact le_of_lt ((List.pairwise_cons.mp hps_pw).1 3 htl)
    have := hq1.1.two_le; omega
  subst hq1_eq
  have hpw2 : [q2, p3, p4, p5, p6, p7, p8, p9].Pairwise (· < ·) := (List.pairwise_cons.mp hps_pw).2
  have hq2_eq : q2 = 7 := by
    have hq2 := hps_mem q2 (by simp)
    have hq2_gt3 : 3 < q2 := (List.pairwise_cons.mp hps_pw).1 q2 (by simp)
    have hq2_le7 : q2 ≤ 7 := by
      rcases List.mem_cons.mp h7_in with h37 | htl
      · omega
      · rcases List.mem_cons.mp htl with rfl | htl2
        · exact le_refl 7
        · exact le_of_lt ((List.pairwise_cons.mp hpw2).1 7 htl2)
    have : q2 ≠ 4 ∧ q2 ≠ 6 := ⟨fun h => absurd (h ▸ hq2.1) (by decide), fun h => absurd (h ▸ hq2.1) (by decide)⟩
    omega
  subst hq2_eq
  have hpw3 : [p3, p4, p5, p6, p7, p8, p9].Pairwise (· < ·) := (List.pairwise_cons.mp hpw2).2
  have hp3_gt7 : 7 < p3 := (List.pairwise_cons.mp hpw2).1 p3 (by simp)
  have hp3_prime_v : p3.Prime := (hps_mem p3 (by simp)).1
  have hp4_prime_v : p4.Prime := (hps_mem p4 (by simp)).1
  have hp5_prime_v : p5.Prime := (hps_mem p5 (by simp)).1
  have hp6_prime_v : p6.Prime := (hps_mem p6 (by simp)).1
  have hp7_prime_v : p7.Prime := (hps_mem p7 (by simp)).1
  have hp8_prime_v : p8.Prime := (hps_mem p8 (by simp)).1
  have hp9_prime_v : p9.Prime := (hps_mem p9 (by simp)).1
  have hp3_ge11 : 11 ≤ p3 := prime_ge11_of_gt7 hp3_prime_v hp3_gt7
  have h34 : p3 < p4 := (List.pairwise_cons.mp hpw3).1 p4 (by simp)
  have hpw4 := (List.pairwise_cons.mp hpw3).2
  have h45 : p4 < p5 := (List.pairwise_cons.mp hpw4).1 p5 (by simp)
  have hpw5 := (List.pairwise_cons.mp hpw4).2
  have h56 : p5 < p6 := (List.pairwise_cons.mp hpw5).1 p6 (by simp)
  have hpw6 := (List.pairwise_cons.mp hpw5).2
  have h67 : p6 < p7 := (List.pairwise_cons.mp hpw6).1 p7 (by simp)
  have hpw7 := (List.pairwise_cons.mp hpw6).2
  have h78 : p7 < p8 := (List.pairwise_cons.mp hpw7).1 p8 (by simp)
  have hpw8 := (List.pairwise_cons.mp hpw7).2
  have h89 : p8 < p9 := (List.pairwise_cons.mp hpw8).1 p9 (by simp)
  set b := n.factorization 7
  set e3 := n.factorization p3
  set e4 := n.factorization p4
  set e5 := n.factorization p5
  set e6 := n.factorization p6
  set e7 := n.factorization p7
  set e8 := n.factorization p8
  set e9 := n.factorization p9
  have hfac_ge1 : ∀ p ∈ [7, p3, p4, p5, p6, p7, p8, p9], 1 ≤ n.factorization p := by
    intro p hp
    have hmem : p ∈ n.primeFactors := by
      rw [← Finset.mem_sort (r := (· ≤ ·)), ← hps_def, hps_eq]; exact List.mem_cons_of_mem 3 hp
    exact Nat.pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hb : 1 ≤ b := hfac_ge1 7 (by simp)
  have he3_1 : 1 ≤ e3 := hfac_ge1 p3 (by simp)
  have he4 : 1 ≤ e4 := hfac_ge1 p4 (by simp)
  have he5 : 1 ≤ e5 := hfac_ge1 p5 (by simp)
  have he6 : 1 ≤ e6 := hfac_ge1 p6 (by simp)
  have he7 : 1 ≤ e7 := hfac_ge1 p7 (by simp)
  have he8 : 1 ≤ e8 := hfac_ge1 p8 (by simp)
  have he9 : 1 ≤ e9 := hfac_ge1 p9 (by simp)
  set tail7 : List (ℕ × ℕ) := [(p3, e3), (p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]
  have htail7_pw : tail7.Pairwise (fun x y => x.1 < y.1) := by
    dsimp [tail7]; simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨h34, lt_trans h34 h45, lt_trans (lt_trans h34 h45) h56,
      lt_trans (lt_trans (lt_trans h34 h45) h56) h67,
      lt_trans (lt_trans (lt_trans (lt_trans h34 h45) h56) h67) h78,
      lt_trans (lt_trans (lt_trans (lt_trans (lt_trans h34 h45) h56) h67) h78) h89⟩,
      ⟨h45, lt_trans h45 h56, lt_trans (lt_trans h45 h56) h67,
      lt_trans (lt_trans (lt_trans h45 h56) h67) h78,
      lt_trans (lt_trans (lt_trans (lt_trans h45 h56) h67) h78) h89⟩,
      ⟨h56, lt_trans h56 h67, lt_trans (lt_trans h56 h67) h78,
      lt_trans (lt_trans (lt_trans h56 h67) h78) h89⟩,
      ⟨h67, lt_trans h67 h78, lt_trans (lt_trans h67 h78) h89⟩,
      ⟨h78, lt_trans h78 h89⟩, ⟨h89, fun _ h => False.elim h⟩⟩
  have hch11 := chain7_ge hp3_ge11 h34 h45 h56 h67 h78 h89
  have htail7_fac : ∀ x ∈ tail7, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 := by
    intro x hx
    simp only [tail7, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hp3_prime_v, hch11.1, he3_1⟩
    · exact ⟨hp4_prime_v, hch11.2.1, he4⟩
    · exact ⟨hp5_prime_v, hch11.2.2.1, he5⟩
    · exact ⟨hp6_prime_v, hch11.2.2.2.1, he6⟩
    · exact ⟨hp7_prime_v, hch11.2.2.2.2.1, he7⟩
    · exact ⟨hp8_prime_v, hch11.2.2.2.2.2.1, he8⟩
    · exact ⟨hp9_prime_v, hch11.2.2.2.2.2.2, he9⟩
  set m := 7 ^ b * prodVal tail7
  have hn_eq : n = 3 ^ 11 * m := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
    rw [Finsupp.prod, hsupp] at hprod
    have hsort : (n.primeFactors.prod fun p => p ^ n.factorization p) =
        (ps.map fun p => p ^ n.factorization p).prod := by
      rw [← Finset.prod_map_toList]
      have hperm : n.primeFactors.toList.Perm ps := by rw [hps_def]; exact (Finset.sort_perm_toList _ _).symm
      exact (hperm.map _).prod_eq
    rw [hsort, hps_eq] at hprod
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, he3] at hprod
    rw [← hprod]; dsimp [m, tail7, prodVal]; simp; rfl
  have hcop_7_t7 : Nat.Coprime (7 ^ b) (prodVal tail7) :=
    (coprime_prodVal hp7_prime fun x hx => ⟨(htail7_fac x hx).1, by have := (htail7_fac x hx).2.1; omega⟩).pow_left b
  have hcop_3_m : Nat.Coprime 3 m := by
    dsimp [m]
    exact ((hp3_prime.coprime_iff_not_dvd.mpr (by decide)).pow_right b).mul_right
      (coprime_prodVal hp3_prime fun x hx => ⟨(htail7_fac x hx).1, by have := (htail7_fac x hx).2.1; omega⟩)
  have hsig_m : sigma 1 m = powSum 7 b * sigVal tail7 := by
    dsimp [m]
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_7_t7,
      sigma_one_apply_prime_pow hp7_prime,
      ← sigVal_eq_sigma_prodVal htail7_pw (fun x hx => (htail7_fac x hx).1)]
  have hm_hi : m ≤ MMAX := aux_m_bound hbound hn_eq
  have hsig_n : sigma 1 n = S11 * (powSum 7 b * sigVal tail7) := by
    rw [hn_eq, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop_3_m.pow_left 11),
      sigma_3_11, hsig_m]
  have h2n : 2 * n = A11_2 * m := by
    rw [hn_eq, ← mul_assoc]
    exact congrArg (· * m) (by norm_num [A11_2])
  have hab : 2 * n < sigma 1 n := abundant_sigma ha
  have hab_m : A11_2 * m < S11 * (powSum 7 b * sigVal tail7) := by
    rwa [h2n, hsig_n] at hab
  have hm_pos : 0 < m :=
    Nat.mul_pos (pow_pos (by decide : 0 < 7) b) (prodVal_pos fun x hx => (htail7_fac x hx).1.pos)
  have hdef3_m : S10 * (powSum 7 b * sigVal tail7) < A10_2 * m := by
    have hd_mem : 3 ^ 10 * m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨3, by rw [hn_eq]; ring⟩, ?_⟩
      have hlt : 3 ^ 10 * m < 3 * (3 ^ 10 * m) := by nlinarith only [hm_pos]
      have heq : 3 * (3 ^ 10 * m) = n := by rw [hn_eq]; ring
      rwa [heq] at hlt
    have hdef := deficient_sigma (Nat.mul_pos (pow_pos (by decide : 0 < 3) 10) hm_pos).ne' (hprim _ hd_mem)
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop_3_m.pow_left 10),
      sigma_3_10, hsig_m] at hdef
    have h2d : 2 * (3 ^ 10 * m) = A10_2 * m := by
      rw [← mul_assoc]; exact congrArg (· * m) (by norm_num [A10_2])
    rwa [h2d] at hdef
  have hE_info := aux_E_lt_sig hab_m hdef3_m
  set E := sigma 1 n - 2 * n
  have hE_eq : E = S11 * (powSum 7 b * sigVal tail7) - A11_2 * m := by
    dsimp [E]; rw [hsig_n, h2n]
  have hE_lt_sigm : E < powSum 7 b * sigVal tail7 := hE_eq ▸ hE_info.1
  have hE_lt_n : E < n := by
    have h3_11 : 2 < 3 ^ 11 := by norm_num
    have h2m_lt : 2 * m < 3 ^ 11 * m := Nat.mul_lt_mul_of_pos_right h3_11 hm_pos
    rw [← hn_eq] at h2m_lt
    have : E < 2 * m := lt_trans hE_lt_sigm hE_info.2
    exact lt_trans this h2m_lt
  have hp3_le41 : p3 ≤ 41 := by
    have hab_exp : A11_2 * (7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9))))))) <
        S11 * (powSum 7 b * (powSum p3 e3 * (powSum p4 e4 * (powSum p5 e5 * (powSum p6 e6 *
          (powSum p7 e7 * (powSum p8 e8 * powSum p9 e9))))))) := by
      simpa [m, tail7, prodVal, sigVal, mul_assoc] using hab_m
    exact aux_p3_le_41 hp3_prime_v hp4_prime_v hp5_prime_v hp6_prime_v hp7_prime_v hp8_prime_v hp9_prime_v
      h34 h45 h56 h67 h78 h89 hab_exp
  have hp3_mem : p3 ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ) :=
    p3_mem_list hp3_prime_v hp3_ge11 hp3_le41
  -- Case split: E >= 87 vs E < 87
  by_cases hE_big : 87 ≤ E
  · have hm_hi_exp : 7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9)))))) ≤ MMAX := by
      simpa [m, tail7, prodVal, mul_assoc] using hm_hi
    have hcov := aux_large_E_covers hp3_prime_v hp4_prime_v hp5_prime_v hp6_prime_v hp7_prime_v hp8_prime_v hp9_prime_v
      hp3_mem hp3_ge11 hp3_le41 h34 h45 h56 h67 h78 h89 hb he3_1 he4 he5 he6 he7 he8 he9 hm_hi_exp
    have hn_exp : 3 ^ 11 * (7 ^ b * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9))))))) = n := by
      rw [hn_eq]; dsimp [m, tail7, prodVal]; simp
    rw [hn_exp] at hcov
    have hE_le : E ≤ powSum 7 b * (powSum p3 e3 * (powSum p4 e4 * (powSum p5 e5 * (powSum p6 e6 *
        (powSum p7 e7 * (powSum p8 e8 * powSum p9 e9)))))) := by
      have : powSum 7 b * sigVal tail7 = powSum 7 b * (powSum p3 e3 * (powSum p4 e4 * (powSum p5 e5 * (powSum p6 e6 *
        (powSum p7 e7 * (powSum p8 e8 * powSum p9 e9)))))) := by dsimp [tail7, sigVal]; simp
      rw [← this]; exact le_of_lt hE_lt_sigm
    rcases hcov E hE_big hE_le with ⟨T, hTsub, hTsum⟩
    exact pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub hTsum
  · -- E < 87: forces E = 14 or E = 42!
    have hE_lt87 : E < 87 := Nat.lt_of_not_ge hE_big
    have hE_pos : 0 < E := by dsimp [E]; exact Nat.sub_pos_of_lt hab
    have hab_s : 2 * n < S11 * (powSum 7 b * sigVal tail7) := by rwa [hsig_n] at hab
    have ⟨hmod4, h7E, hnot5E⟩ := aux_E_mod4_dvd7 ho h7 hnot5 hab_s
    have hE_eq2 : E = S11 * (powSum 7 b * sigVal tail7) - 2 * n := by dsimp [E]; rw [hsig_n]
    rw [← hE_eq2] at hmod4 h7E hnot5E
    have hE_14_42 : E = 14 ∨ E = 42 := aux_small_E hE_pos hE_lt87 hmod4 h7E hnot5E
    -- Also 73 does not divide n (since 73 | S11 and 73 not| 14, 73 not| 42)
    have hnot73 : ¬ 73 ∣ n := by
      intro h73n
      have h73_sig : 73 ∣ sigma 1 n := by rw [hsig_n]; exact dvd_mul_of_dvd_left (by decide : 73 ∣ S11) _
      have h73_2n : 73 ∣ 2 * n := dvd_mul_of_dvd_right h73n 2
      have h73_E : 73 ∣ E := Nat.dvd_sub h73_sig h73_2n
      rcases hE_14_42 with h14 | h42
      · rw [h14] at h73_E; exact absurd h73_E (by decide)
      · rw [h42] at h73_E; exact absurd h73_E (by decide)
    -- Proper prefix deficiency for tail7
    have hdef_pref : ∀ pref suf, tail7 = pref ++ suf → suf ≠ [] →
        S11 * (powSum 7 b * sigVal pref) < A11_2 * (7 ^ b * prodVal pref) := by
      intro pref suf hsp hsuf
      set d := 3 ^ 11 * (7 ^ b * prodVal pref)
      have hd_pos : 0 < d :=
        Nat.mul_pos (pow_pos (by decide : 0 < 3) 11)
          (Nat.mul_pos (pow_pos (by decide : 0 < 7) b)
            (prodVal_pos fun y hy => (htail7_fac y (by rw [hsp]; exact List.mem_append_left _ hy)).1.pos))
      have hsuf_gt1 : 1 < prodVal suf := by
        cases suf with
        | nil => exact absurd rfl hsuf
        | cons x tl =>
          rw [prodVal_cons]
          have hxf := htail7_fac x (by rw [hsp]; simp)
          have hx11 : 11 ≤ x.1 ^ x.2 := hxf.2.1.trans (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hxf.2.2) x.1)
          have htl_pos : 1 ≤ prodVal tl :=
            prodVal_pos fun y hy => (htail7_fac y (by rw [hsp]; simp [hy])).1.pos
          nlinarith only [hx11, htl_pos]
      have hd_mem : d ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors]
        have hn_sp : n = d * prodVal suf := by
          rw [hn_eq]; dsimp [m, d]
          rw [hsp]; simp [prodVal, List.map_append, List.prod_append, mul_assoc]
        exact ⟨⟨prodVal suf, hn_sp⟩, by rw [hn_sp]; nlinarith only [hd_pos, hsuf_gt1]⟩
      have hdef := deficient_sigma hd_pos.ne' (hprim d hd_mem)
      have hcop_7_pref : Nat.Coprime (7 ^ b) (prodVal pref) := by
        apply hcop_7_t7.coprime_dvd_right
        rw [hsp]; simp only [prodVal, List.map_append, List.prod_append]; exact dvd_mul_right _ _
      have hcop_3_pref : Nat.Coprime (3 ^ 11) (7 ^ b * prodVal pref) := by
        apply (hcop_3_m.pow_left 11).coprime_dvd_right
        dsimp [m]; rw [hsp]; simp only [prodVal, List.map_append, List.prod_append]
        exact ⟨prodVal suf, by dsimp [prodVal]; ring⟩
      have hpref_pw : pref.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp (hsp ▸ htail7_pw)).1
      have hsig_d : sigma 1 d = S11 * (powSum 7 b * sigVal pref) := by
        change sigma 1 (3 ^ 11 * (7 ^ b * prodVal pref)) = _
        rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_3_pref,
          sigma_3_11,
          (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_7_pref,
          sigma_one_apply_prime_pow hp7_prime,
          ← sigVal_eq_sigma_prodVal hpref_pw
            (fun y hy => (htail7_fac y (by rw [hsp]; exact List.mem_append_left _ hy)).1)]
      have h2d : 2 * d = A11_2 * (7 ^ b * prodVal pref) := by
        change 2 * (3 ^ 11 * (7 ^ b * prodVal pref)) = _
        rw [← mul_assoc]; exact congrArg (· * (7 ^ b * prodVal pref)) (by norm_num [A11_2])
      rwa [hsig_d, h2d] at hdef
    -- Common divisors of n for explicit small sums
    have h1_dvd : 1 ∣ n := one_dvd n
    have h9_dvd : 9 ∣ n := by
      rw [hn_eq]; exact dvd_mul_of_dvd_left ⟨3 ^ 9, by ring⟩ m
    have h21_dvd : 21 ∣ n := by
      have hcop37 : Nat.Coprime 3 7 := by decide
      exact hcop37.mul_dvd_of_dvd_of_dvd h3 h7
    have hp3_dvd : p3 ∣ n := (hps_mem p3 (by simp)).2.1
    have hp4_dvd : p4 ∣ n := (hps_mem p4 (by simp)).2.1
    have hE_add : S11 * (powSum 7 b * sigVal tail7) = A11_2 * (7 ^ b * prodVal tail7) + E := by
      dsimp [E]; rw [hsig_n, h2n]; exact (Nat.add_sub_of_le (le_of_lt hab_m)).symm
    rcases hE_14_42 with hE14 | hE42
    · -- E = 14
      by_cases hp3_11 : p3 = 11
      · subst hp3_11
        rcases sum_pair_dvd hn0 (by decide : 3 ≠ 11) h3 hp3_dvd with ⟨T, hTsub, hTsum⟩
        exact pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub (by rw [hTsum]; change 3 + 11 = E; rw [hE14])
      · by_cases hp3_13 : p3 = 13
        · subst hp3_13
          rcases sum_pair_dvd hn0 (by decide : 1 ≠ 13) h1_dvd hp3_dvd with ⟨T, hTsub, hTsum⟩
          exact pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub (by rw [hTsum]; change 1 + 13 = E; rw [hE14])
        · have hp3_ge17 : 17 ≤ p3 := prime_ge17_of_mem hp3_mem hp3_11 hp3_13
          have hch17 := chain7_ge hp3_ge17 h34 h45 h56 h67 h78 h89
          exfalso
          apply e14_impossible hb (by rfl : tail7.length = 7) htail7_pw
          · intro x hx
            have hxf := htail7_fac x hx
            refine ⟨hxf.1, ?_, hxf.2.2, ?_⟩
            · simp only [tail7, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hch17.1
              · exact hch17.2.1
              · exact hch17.2.2.1
              · exact hch17.2.2.2.1
              · exact hch17.2.2.2.2.1
              · exact hch17.2.2.2.2.2.1
              · exact hch17.2.2.2.2.2.2
            · intro hx73
              apply hnot73
              rw [← hx73]
              simp only [tail7, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact (hps_mem p3 (by simp)).2.1
              · exact (hps_mem p4 (by simp)).2.1
              · exact (hps_mem p5 (by simp)).2.1
              · exact (hps_mem p6 (by simp)).2.1
              · exact (hps_mem p7 (by simp)).2.1
              · exact (hps_mem p8 (by simp)).2.1
              · exact (hps_mem p9 (by simp)).2.1
          · exact hm_hi
          · rw [← hE14]; exact hE_add
          · exact hdef_pref
    · -- E = 42
      have hwin42 : (∃ T ⊆ n.divisors, T.sum id = 42) → n.Pseudoperfect := fun ⟨T, hTsub, hTsum⟩ =>
        pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub (by rw [hTsum, ← hE42])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3_mem
      rcases hp3_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- p3 = 11: 42 = 9 + 33
        have h33 : 33 ∣ n := (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3 hp3_dvd
        exact hwin42 (sum_pair_dvd hn0 (by decide) h9_dvd h33)
      · -- p3 = 13: 42 = 3 + 39
        have h39 : 39 ∣ n := (by decide : Nat.Coprime 3 13).mul_dvd_of_dvd_of_dvd h3 hp3_dvd
        exact hwin42 (sum_pair_dvd hn0 (by decide) h3 h39)
      · -- p3 = 17: 42 = 1 + 3 + 17 + 21
        exact hwin42 (sum_quad_dvd hn0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h1_dvd h3 hp3_dvd h21_dvd)
      · -- p3 = 19: check p4 in {23, 29, 31} or 41 | n, else e42_19_impossible!
        by_cases h41 : 41 ∣ n
        · exact hwin42 (sum_pair_dvd hn0 (by decide) h1_dvd h41)
        · by_cases hp4_23 : p4 = 23
          · subst hp4_23; exact hwin42 (sum_pair_dvd hn0 (by decide) hp3_dvd hp4_dvd)
          · by_cases hp4_29 : p4 = 29
            · subst hp4_29
              exact hwin42 (sum_quad_dvd hn0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                h1_dvd h3 h9_dvd hp4_dvd)
            · by_cases hp4_31 : p4 = 31
              · subst hp4_31
                exact hwin42 (sum_quad_dvd hn0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  h1_dvd h3 h7 hp4_dvd)
              · have hp4_ge37 : 37 ≤ p4 := prime_ge37_of_gt19 hp4_prime_v h34 hp4_23 hp4_29 hp4_31
                have hch37 := chain6_ge hp4_ge37 h45 h56 h67 h78 h89
                set tail6 : List (ℕ × ℕ) := [(p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]
                exfalso
                apply e42_19_impossible hb he3_1 (by rfl : tail6.length = 6)
                · dsimp [tail6]; exact (List.pairwise_cons.mp htail7_pw).2
                · intro x hx
                  have hxf := htail7_fac x (by simp [tail7, tail6] at hx ⊢; exact Or.inr hx)
                  have hx_dvd : x.1 ∣ n := by
                    simp only [tail6, List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact (hps_mem p4 (by simp)).2.1
                    · exact (hps_mem p5 (by simp)).2.1
                    · exact (hps_mem p6 (by simp)).2.1
                    · exact (hps_mem p7 (by simp)).2.1
                    · exact (hps_mem p8 (by simp)).2.1
                    · exact (hps_mem p9 (by simp)).2.1
                  refine ⟨hxf.1, ?_, hxf.2.2, fun hx41 => h41 (hx41 ▸ hx_dvd), fun hx73 => hnot73 (hx73 ▸ hx_dvd)⟩
                  simp only [tail6, List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact hch37.1
                  · exact hch37.2.1
                  · exact hch37.2.2.1
                  · exact hch37.2.2.2.1
                  · exact hch37.2.2.2.2.1
                  · exact hch37.2.2.2.2.2
                · have hprod_eq : prodVal tail7 = 19 ^ e3 * prodVal tail6 := prodVal_cons (19, e3) tail6
                  have : 7 ^ b * 19 ^ e3 * prodVal tail6 = m := by dsimp [m]; rw [hprod_eq]; ring
                  rwa [this]
                · have hsig_eq : sigVal tail7 = powSum 19 e3 * sigVal tail6 := sigVal_cons (19, e3) tail6
                  have hprod_eq : prodVal tail7 = 19 ^ e3 * prodVal tail6 := prodVal_cons (19, e3) tail6
                  have h1 : powSum 7 b * powSum 19 e3 * sigVal tail6 = powSum 7 b * sigVal tail7 := by
                    rw [hsig_eq]; ring
                  have h2 : 7 ^ b * 19 ^ e3 * prodVal tail6 = 7 ^ b * prodVal tail7 := by
                    rw [hprod_eq]; ring
                  rw [h1, h2, ← hE42]; exact hE_add
                · intro pref suf hsp hsuf
                  have htail_eq : tail7 = (19, e3) :: tail6 := rfl
                  have h := hdef_pref ((19, e3) :: pref) suf (by rw [htail_eq, hsp]; rfl) hsuf
                  simp only [sigVal_cons, prodVal_cons] at h
                  simpa [mul_assoc] using h
      · -- p3 = 23: 42 = 3 + 7 + 9 + 23
        exact hwin42 (sum_quad_dvd hn0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h3 h7 h9_dvd hp3_dvd)
      · -- p3 = 29: 42 = 1 + 3 + 9 + 29
        exact hwin42 (sum_quad_dvd hn0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h1_dvd h3 h9_dvd hp3_dvd)
      · -- p3 = 31: 42 = 1 + 3 + 7 + 31
        exact hwin42 (sum_quad_dvd hn0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h1_dvd h3 h7 hp3_dvd)
      · -- p3 = 37: if 41 | n win by 1+41, else e42_37_impossible!
        by_cases h41 : 41 ∣ n
        · exact hwin42 (sum_pair_dvd hn0 (by decide) h1_dvd h41)
        · have hp4_ge43 : 43 ≤ p4 := prime_ge43_of_gt37 hp4_prime_v h34 (fun h => h41 (h ▸ hp4_dvd))
          have hch43 := chain6_ge hp4_ge43 h45 h56 h67 h78 h89
          set tail6 : List (ℕ × ℕ) := [(p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9)]
          exfalso
          apply e42_37_impossible hb he3_1 (by rfl : tail6.length = 6)
          · dsimp [tail6]; exact (List.pairwise_cons.mp htail7_pw).2
          · intro x hx
            have hxf := htail7_fac x (by simp [tail7, tail6] at hx ⊢; exact Or.inr hx)
            refine ⟨hxf.1, ?_, hxf.2.2, ?_⟩
            · simp only [tail6, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hch43.1
              · exact hch43.2.1
              · exact hch43.2.2.1
              · exact hch43.2.2.2.1
              · exact hch43.2.2.2.2.1
              · exact hch43.2.2.2.2.2
            · intro hx73
              apply hnot73; rw [← hx73]
              simp only [tail6, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
              · exact (hps_mem p4 (by simp)).2.1
              · exact (hps_mem p5 (by simp)).2.1
              · exact (hps_mem p6 (by simp)).2.1
              · exact (hps_mem p7 (by simp)).2.1
              · exact (hps_mem p8 (by simp)).2.1
              · exact (hps_mem p9 (by simp)).2.1
          · have hprod_eq : prodVal tail7 = 37 ^ e3 * prodVal tail6 := prodVal_cons (37, e3) tail6
            have : 7 ^ b * 37 ^ e3 * prodVal tail6 = m := by dsimp [m]; rw [hprod_eq]; ring
            rwa [this]
          · have hsig_eq : sigVal tail7 = powSum 37 e3 * sigVal tail6 := sigVal_cons (37, e3) tail6
            have hprod_eq : prodVal tail7 = 37 ^ e3 * prodVal tail6 := prodVal_cons (37, e3) tail6
            have h1 : powSum 7 b * powSum 37 e3 * sigVal tail6 = powSum 7 b * sigVal tail7 := by
              rw [hsig_eq]; ring
            have h2 : 7 ^ b * 37 ^ e3 * prodVal tail6 = 7 ^ b * prodVal tail7 := by
              rw [hprod_eq]; ring
            rw [h1, h2, ← hE42]; exact hE_add
          · intro pref suf hsp hsuf
            have htail_eq : tail7 = (37, e3) :: tail6 := rfl
            have h := hdef_pref ((37, e3) :: pref) suf (by rw [htail_eq, hsp]; rfl) hsuf
            simp only [sigVal_cons, prodVal_cons] at h
            simpa [mul_assoc] using h
      · -- p3 = 41: 42 = 1 + 41
        exact hwin42 (sum_pair_dvd hn0 (by decide) h1_dvd hp3_dvd)

end Erdos470Card9Not5Div7V3Eq11

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 :=
  Erdos470Card9Not5Div7V3Eq11.main_solution

