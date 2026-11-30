import OMAStatements.S_oeis_a214033
import Mathlib

open OMA.S_oeis_a214033

namespace OMA.P214033

/-! Write y for the Pell sequence with a = 4 (0, 1, 8, 63, ...), so that U (2 j) = 2 y j and
U (2 j + 1) = y (j + 1) - y j. If A030 n is n or n - 2 then z = n + 1 or n - 1 is the rank of
apparition of n in U; parity forces z = 2 j and n odd, and j is the rank of n in y, coprime to n.
For each prime p dividing n (p is at least 7), the matrix [[4, 15], [1, 4]] has order dividing
p - 1 or p + 1 modulo p (Frobenius and Euler's criterion), so p divides y h for some h with
2 h at most p + 1. Lifting the exponent gives n | y (n P) with P the product of these h, hence
j | P, and a counting inequality shows 2 j < n - 1 for composite n. -/

theorem a4 : 1 < 4 := by norm_num

theorem U_step (k : ℕ) : U (k + 2) = (if k % 2 = 0 then 2 else 3) * U (k + 1) + U k := by
  first
  | rfl
  | exact U.eq_3 k
  | rw [U]

theorem y_rec (j : ℕ) : Pell.yn a4 (j + 1 + 1) + Pell.yn a4 j = 8 * Pell.yn a4 (j + 1) := by
  have h := Pell.yn_succ_succ a4 j
  rw [show j + 2 = j + 1 + 1 from rfl] at h
  omega

theorem y_vals : Pell.yn a4 0 = 0 ∧ Pell.yn a4 1 = 1 ∧ Pell.yn a4 2 = 8 ∧ Pell.yn a4 3 = 63 ∧
    Pell.yn a4 4 = 496 ∧ Pell.yn a4 5 = 3905 := by
  have h0 : Pell.yn a4 0 = 0 := Pell.yn_zero a4
  have h1 : Pell.yn a4 1 = 1 := Pell.yn_one a4
  have r0 := y_rec 0
  have r1 := y_rec 1
  have r2 := y_rec 2
  have r3 := y_rec 3
  simp only [Nat.reduceAdd] at r0 r1 r2 r3
  omega

theorem U_y (j : ℕ) : U (2 * j) = 2 * Pell.yn a4 j ∧
    (U (2 * j + 1) : ℤ) = (Pell.yn a4 (j + 1) : ℤ) - Pell.yn a4 j := by
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · have : U 0 = 0 := rfl
      simp [this, Pell.yn_zero]
    · have : U 1 = 1 := rfl
      simp [this, Pell.yn_zero, Pell.yn_one]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have hr := y_rec j
    have e1 : U (2 * j + 2) = 2 * U (2 * j + 1) + U (2 * j) := by
      rw [U_step (2 * j), if_pos (show 2 * j % 2 = 0 by omega)]
    have e2 : U (2 * j + 1 + 2) = 3 * U (2 * j + 1 + 1) + U (2 * j + 1) := by
      rw [U_step (2 * j + 1), if_neg (show ¬ ((2 * j + 1) % 2 = 0) by omega)]
    have p1 : U (2 * (j + 1)) = 2 * Pell.yn a4 (j + 1) := by
      have : (U (2 * j + 2) : ℤ) = 2 * (Pell.yn a4 (j + 1) : ℤ) := by
        rw [e1]
        push_cast
        rw [h2, h1]
        push_cast
        ring
      rw [show 2 * (j + 1) = 2 * j + 2 by ring]
      exact_mod_cast this
    refine ⟨p1, ?_⟩
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, e2,
      show 2 * j + 1 + 1 = 2 * (j + 1) by ring]
    push_cast
    rw [p1, h2]
    have hr' : (Pell.yn a4 (j + 1 + 1) : ℤ) + Pell.yn a4 j = 8 * Pell.yn a4 (j + 1) := by
      exact_mod_cast hr
    push_cast
    linear_combination -hr'

theorem U_odd (j : ℕ) : U (2 * j + 1) % 2 = 1 := by
  have h := (U_y j).2
  have a := Pell.yn_modEq_two a4 (j + 1)
  have b := Pell.yn_modEq_two a4 j
  unfold Nat.ModEq at a b
  omega

theorem rank_dvd (N r : ℕ) (hr1 : 1 ≤ r) (hNr : N ∣ Pell.yn a4 r)
    (hmin : ∀ i, 1 ≤ i → i < r → ¬ N ∣ Pell.yn a4 i) (k : ℕ) (hk : N ∣ Pell.yn a4 k) :
    r ∣ k := by
  have hdec : r * (k / r) + k % r = k := Nat.div_add_mod k r
  have hq : N ∣ Pell.yn a4 (r * (k / r)) := dvd_trans hNr (Pell.y_mul_dvd a4 r (k / r))
  have hadd := Pell.yn_add a4 (r * (k / r)) (k % r)
  rw [hdec] at hadd
  have h2 : N ∣ Pell.yn a4 (r * (k / r)) * Pell.xn a4 (k % r) := dvd_mul_of_dvd_left hq _
  rw [hadd] at hk
  have h1 : N ∣ Pell.xn a4 (r * (k / r)) * Pell.yn a4 (k % r) := (Nat.dvd_add_left h2).mp hk
  have hcop : Nat.Coprime N (Pell.xn a4 (r * (k / r))) :=
    Nat.Coprime.coprime_dvd_left hq (Pell.xy_coprime a4 _).symm
  have h3 : N ∣ Pell.yn a4 (k % r) := hcop.dvd_of_dvd_mul_left h1
  by_contra hnd
  have hs : k % r ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  exact hmin (k % r) (by omega) (Nat.mod_lt k (by omega)) h3

theorem lift (p m : ℕ) (hp : p ∣ Pell.yn a4 m) : ∀ k, p ^ (k + 1) ∣ Pell.yn a4 (m * p ^ k) := by
  intro k
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    have hmod := (Pell.xy_modEq_yn a4 (m * p ^ k) p).2
    rw [show m * p ^ (k + 1) = m * p ^ k * p by ring]
    have hd1 : p ^ (k + 1 + 1) ∣ Pell.yn a4 (m * p ^ k) ^ 3 := by
      have h3 : p ^ ((k + 1) * 3) ∣ Pell.yn a4 (m * p ^ k) ^ 3 := by
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd ih 3
      exact dvd_trans (pow_dvd_pow p (by omega)) h3
    have hd2 : p ^ (k + 1 + 1) ∣
        p * Pell.xn a4 (m * p ^ k) ^ (p - 1) * Pell.yn a4 (m * p ^ k) := by
      rw [pow_succ, mul_comm (p ^ (k + 1)) p, mul_assoc]
      exact mul_dvd_mul_left p (Dvd.dvd.mul_left ih _)
    have hm2 := Nat.ModEq.of_dvd hd1 hmod
    exact (Nat.modEq_zero_iff_dvd).mp (hm2.trans ((Nat.modEq_zero_iff_dvd).mpr hd2))

def Yp (p m : ℕ) : ZMod p := ((Pell.yn a4 m : ℕ) : ZMod p)

def Xp (p m : ℕ) : ZMod p := Yp p (m + 1) - 4 * Yp p m

theorem Yp_rec (p m : ℕ) : Yp p (m + 1 + 1) = 8 * Yp p (m + 1) - Yp p m := by
  have h := y_rec m
  have h' : ((Pell.yn a4 (m + 1 + 1) + Pell.yn a4 m : ℕ) : ZMod p) =
      ((8 * Pell.yn a4 (m + 1) : ℕ) : ZMod p) := by rw [h]
  push_cast at h'
  unfold Yp
  linear_combination h'

theorem mat_eq {R : Type} (a b c d e f g h : R) (h1 : a = e) (h2 : b = f) (h3 : c = g)
    (h4 : d = h) : !![a, b; c, d] = !![e, f; g, h] := by
  subst h1 h2 h3 h4
  rfl

theorem Bpow (p m : ℕ) : (!![4, 15; 1, 4] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ m =
    !![Xp p m, 15 * Yp p m; Yp p m, Xp p m] := by
  induction m with
  | zero =>
    rw [pow_zero, Matrix.one_fin_two]
    apply mat_eq <;> simp [Xp, Yp, Pell.yn_zero, Pell.yn_one]
  | succ m ih =>
    rw [pow_succ, ih, Matrix.mul_fin_two]
    apply mat_eq
    · simp only [Xp]
      rw [Yp_rec]
      ring
    · simp only [Xp]
      ring
    · simp only [Xp]
      ring
    · simp only [Xp]
      rw [Yp_rec]
      ring

theorem frob (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    ∃ h, 1 ≤ h ∧ 2 * h ≤ p + 1 ∧ p ∣ Pell.yn a4 h := by
  have hp2 := hp.out.two_le
  have hp7 : 7 ≤ p := by
    by_contra hlt
    interval_cases p
    · exact h2 rfl
    · exact h3 rfl
    · exact absurd hp.out (by norm_num)
    · exact h5 rfl
    · exact absurd hp.out (by norm_num)
  have hpodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · omega
    · exact h
  have h15 : (15 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 15 := by
      rw [← ZMod.natCast_eq_zero_iff]
      exact_mod_cast h
    have : p ≤ 15 := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> first | omega | exact absurd hp.out (by norm_num)
  have h30 : (30 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 30 := by
      rw [← ZMod.natCast_eq_zero_iff]
      exact_mod_cast h
    have : p ≤ 30 := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> first | omega | exact absurd hp.out (by norm_num)
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := !![4, 15; 1, 4] with hB
  set N : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 15; 1, 0] with hN
  set C : Matrix (Fin 2) (Fin 2) (ZMod p) := !![4, -15; -1, 4] with hC
  have hBN : B = (4 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + N := by
    rw [hB, hN, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hNN : N * N = (15 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [hN, Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hBC : B * C = 1 := by
    rw [hB, hC, Matrix.mul_fin_two, Matrix.one_fin_two]
    apply mat_eq <;> ring
  have hCB : C * B = 1 := by
    rw [hB, hC, Matrix.mul_fin_two, Matrix.one_fin_two]
    apply mat_eq <;> ring
  have hcomm : Commute ((4 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) N :=
    (Commute.one_left N).smul_left 4
  have hNp : N ^ p = (15 : ZMod p) ^ (p / 2) • N := by
    have hsplit : N ^ p = N ^ (2 * (p / 2) + 1) := by
      rw [show 2 * (p / 2) + 1 = p by omega]
    rw [hsplit, pow_succ, pow_mul, sq, hNN, smul_pow, one_pow, smul_mul_assoc, one_mul]
  have hBp : B ^ p = (4 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
      (15 : ZMod p) ^ (p / 2) • N := by
    rw [hBN, add_pow_char_of_commute (p := p) (h := hcomm), hNp, smul_pow, one_pow,
      ZMod.pow_card]
  obtain ⟨e, he1, he2⟩ : ∃ e, (e = p - 1 ∨ e = p + 1) ∧ B ^ e = 1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p h15 with h | h
    · refine ⟨p - 1, Or.inl rfl, ?_⟩
      have hBp' : B ^ p = B := by
        rw [hBp, h, one_smul, ← hBN]
      calc B ^ (p - 1) = B ^ (p - 1) * (B * C) := by rw [hBC, mul_one]
        _ = B ^ (p - 1 + 1) * C := by rw [pow_succ, mul_assoc]
        _ = B ^ p * C := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
        _ = 1 := by rw [hBp', hBC]
    · refine ⟨p + 1, Or.inr rfl, ?_⟩
      have hBp' : B ^ p = C := by
        rw [hBp, h, hN, hC, Matrix.one_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [pow_succ, hBp', hCB]
  obtain ⟨h, hh⟩ : ∃ h, e = 2 * h := ⟨e / 2, by omega⟩
  refine ⟨h, by omega, by omega, ?_⟩
  have hsq : B ^ h * B ^ h = 1 := by
    rw [← pow_add, show h + h = e by omega, he2]
  rw [hB, Bpow, Matrix.mul_fin_two, Matrix.one_fin_two] at hsq
  have e00 : Xp p h * Xp p h + 15 * Yp p h * Yp p h = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 0) hsq
    first
    | exact h00
    | simpa using h00
  have hdet : Matrix.det ((!![4, 15; 1, 4] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ h) = 1 := by
    rw [Matrix.det_pow, Matrix.det_fin_two_of]
    norm_num
  rw [Bpow, Matrix.det_fin_two_of] at hdet
  have key : (30 : ZMod p) * (Yp p h * Yp p h) = 0 := by
    linear_combination e00 - hdet
  have hY0 : Yp p h = 0 := by
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' h30
    · exact mul_self_eq_zero.mp h'
  unfold Yp at hY0
  exact (ZMod.natCast_eq_zero_iff _ _).mp hY0

theorem final_ineq (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (h7 : ∀ p ∈ n.primeFactors, 7 ≤ p) :
    2 * (∏ p ∈ n.primeFactors, (p + 1) / 2) + 2 ≤ n := by
  have hrad : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hSne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  rcases Nat.lt_or_ge 1 n.primeFactors.card with hc | hc
  · have hA : ∏ p ∈ n.primeFactors, (7 * ((p + 1) / 2)) ≤ ∏ p ∈ n.primeFactors, (4 * p) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => by have := h7 p hp; omega)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_const] at hA
    have hP7 : 7 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h7
    obtain ⟨t, ht⟩ : ∃ t, n.primeFactors.card = t + 2 := ⟨n.primeFactors.card - 2, by omega⟩
    rw [ht] at hA hP7
    have h4 : 4 ^ t ≤ 7 ^ t := Nat.pow_le_pow_left (by norm_num) t
    have hkey : 7 ^ t * (49 * ∏ p ∈ n.primeFactors, (p + 1) / 2) ≤
        7 ^ t * (16 * ∏ p ∈ n.primeFactors, p) := by
      calc 7 ^ t * (49 * ∏ p ∈ n.primeFactors, (p + 1) / 2)
          = 7 ^ (t + 2) * ∏ p ∈ n.primeFactors, (p + 1) / 2 := by ring
        _ ≤ 4 ^ (t + 2) * ∏ p ∈ n.primeFactors, p := hA
        _ = 4 ^ t * (16 * ∏ p ∈ n.primeFactors, p) := by ring
        _ ≤ 7 ^ t * (16 * ∏ p ∈ n.primeFactors, p) := Nat.mul_le_mul_right _ h4
    have h49 := Nat.le_of_mul_le_mul_left hkey (by positivity)
    have h7t : 7 ^ 2 ≤ 7 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 49 ≤ ∏ p ∈ n.primeFactors, p := by
      have : (7 : ℕ) ^ 2 = 49 := by norm_num
      omega
    omega
  · have hc1 : n.primeFactors.card = 1 := by
      have := Finset.card_pos.mpr hSne
      omega
    obtain ⟨q, hSq⟩ := Finset.card_eq_one.mp hc1
    have hqS : q ∈ n.primeFactors := by
      rw [hSq]
      exact Finset.mem_singleton_self q
    have h7q : 7 ≤ q := h7 q hqS
    have hqp := Nat.prime_of_mem_primeFactors hqS
    obtain ⟨m, hm⟩ := Nat.dvd_of_mem_primeFactors hqS
    have hm1 : m ≠ 1 := by
      rintro rfl
      rw [mul_one] at hm
      exact hnp (hm ▸ hqp)
    obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
    have hrS : r ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hm ▸ dvd_mul_of_dvd_right hrm q, by omega⟩
    rw [hSq, Finset.mem_singleton] at hrS
    subst hrS
    rw [hSq, Finset.prod_singleton]
    have hm0 : m ≠ 0 := by
      rintro rfl
      omega
    have hqq : r * r ≤ n := by
      rw [hm]
      exact Nat.mul_le_mul_left r (Nat.le_of_dvd (by omega) hrm)
    have hdiv : 2 * ((r + 1) / 2) ≤ r + 1 := Nat.mul_div_le (r + 1) 2
    nlinarith

end OMA.P214033

open OMA.P214033

theorem OMA.solution : type_of% @OMA.S_oeis_a214033.main := by
  intro n hn hA
  by_contra hnp
  have hn3 : 3 ≤ n := by
    rcases (show n = 2 ∨ 3 ≤ n by omega) with h | h
    · exact absurd (h ▸ Nat.prime_two) hnp
    · exact h
  unfold A030 at hA
  by_cases hS : ({k : ℕ | 1 ≤ k ∧ n ∣ U k} : Set ℕ).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Nat.sInf_empty] at hA
    omega
  have hzmem := Nat.sInf_mem hS
  have hzmin : ∀ k, 1 ≤ k → n ∣ U k → sInf ({k : ℕ | 1 ≤ k ∧ n ∣ U k} : Set ℕ) ≤ k :=
    fun k h1 h2 => Nat.sInf_le ⟨h1, h2⟩
  generalize sInf ({k : ℕ | 1 ≤ k ∧ n ∣ U k} : Set ℕ) = z at hzmem hzmin hA
  obtain ⟨hz1, hzd⟩ := hzmem
  have hz : z = n + 1 ∨ z = n - 1 := by omega
  have hzpar : z % 2 = 0 := by
    by_contra hodd
    obtain ⟨j, hj⟩ : ∃ j, z = 2 * j + 1 := ⟨z / 2, by omega⟩
    have hUodd := U_odd j
    rw [← hj] at hUodd
    have hn_odd : n % 2 = 1 := by
      by_contra hne
      have h2n : 2 ∣ n := by omega
      have := dvd_trans h2n hzd
      omega
    omega
  obtain ⟨j, hj⟩ : ∃ j, z = 2 * j := ⟨z / 2, by omega⟩
  have hnodd : n % 2 = 1 := by omega
  have hj1 : 1 ≤ j := by omega
  have hny : n ∣ Pell.yn a4 j := by
    rw [hj, (U_y j).1] at hzd
    have hcop : Nat.Coprime n 2 := by
      rw [Nat.coprime_two_right]
      exact Nat.odd_iff.mpr hnodd
    exact hcop.dvd_of_dvd_mul_left hzd
  have hmin : ∀ i, 1 ≤ i → i < j → ¬ n ∣ Pell.yn a4 i := by
    intro i hi1 hij hdiv
    have h1 : n ∣ U (2 * i) := by
      rw [(U_y i).1]
      exact dvd_mul_of_dvd_right hdiv 2
    have := hzmin (2 * i) (by omega) h1
    omega
  have hrank := rank_dvd n j hj1 hny hmin
  have hcopjn : Nat.Coprime j n := by
    have key : ∀ d, d ∣ j → d ∣ n → d ∣ 1 := by
      intro d hdj hdn
      have h2j : d ∣ 2 * j := dvd_mul_of_dvd_right hdj 2
      rcases hz with h | h
      · have e : 2 * j = n + 1 := by omega
        rw [e] at h2j
        exact (Nat.dvd_add_right hdn).mp h2j
      · have e : n = 2 * j + 1 := by omega
        rw [e] at hdn
        exact (Nat.dvd_add_right h2j).mp hdn
    exact Nat.dvd_one.mp (key _ (Nat.gcd_dvd_left j n) (Nat.gcd_dvd_right j n))
  obtain ⟨hy0, hy1, hy2, hy3, hy4, hy5⟩ := y_vals
  have h3n : ¬ 3 ∣ n := by
    intro h3
    have hm3 : ∀ i, 1 ≤ i → i < 3 → ¬ 3 ∣ Pell.yn a4 i := by
      intro i hi1 hi3 hd
      interval_cases i
      · rw [hy1] at hd
        norm_num at hd
      · rw [hy2] at hd
        norm_num at hd
    have h3j : 3 ∣ j :=
      rank_dvd 3 3 (by norm_num) (by rw [hy3]; norm_num) hm3 j (dvd_trans h3 hny)
    have := Nat.Coprime.coprime_dvd_left h3j hcopjn
    exact absurd (Nat.Coprime.eq_one_of_dvd this h3) (by norm_num)
  have h5n : ¬ 5 ∣ n := by
    intro h5
    have hm5 : ∀ i, 1 ≤ i → i < 5 → ¬ 5 ∣ Pell.yn a4 i := by
      intro i hi1 hi5 hd
      interval_cases i
      · rw [hy1] at hd
        norm_num at hd
      · rw [hy2] at hd
        norm_num at hd
      · rw [hy3] at hd
        norm_num at hd
      · rw [hy4] at hd
        norm_num at hd
    have h5j : 5 ∣ j :=
      rank_dvd 5 5 (by norm_num) (by rw [hy5]; norm_num) hm5 j (dvd_trans h5 hny)
    have := Nat.Coprime.coprime_dvd_left h5j hcopjn
    exact absurd (Nat.Coprime.eq_one_of_dvd this h5) (by norm_num)
  have h7 : ∀ p ∈ n.primeFactors, 7 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hp2 := hpp.two_le
    by_contra hlt
    interval_cases p
    · omega
    · exact h3n hpn
    · exact absurd hpp (by norm_num)
    · exact h5n hpn
    · exact absurd hpp (by norm_num)
  have hfrob : ∀ p ∈ n.primeFactors, ∃ h, 1 ≤ h ∧ 2 * h ≤ p + 1 ∧ p ∣ Pell.yn a4 h := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h7p := h7 p hp
    haveI : Fact p.Prime := ⟨hpp⟩
    exact frob p (by omega) (by omega) (by omega)
  choose! hf hf1 hf2 hf3 using hfrob
  have hnP : n ∣ Pell.yn a4 (n * ∏ p ∈ n.primeFactors, hf p) := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k hq hqk
    rcases k with _ | k
    · simp
    · have hqn : q ∣ n := dvd_trans (dvd_pow_self q (by omega)) hqk
      have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩
      have hl := lift q (hf q) (hf3 q hqmem) k
      apply dvd_trans hl
      apply (Pell.y_dvd_iff a4 _ _).mpr
      have h1 : hf q ∣ ∏ p ∈ n.primeFactors, hf p := Finset.dvd_prod_of_mem _ hqmem
      have h2 : q ^ k ∣ n := dvd_trans (pow_dvd_pow q (by omega)) hqk
      rw [mul_comm n]
      exact mul_dvd_mul h1 h2
  have hjP : j ∣ ∏ p ∈ n.primeFactors, hf p :=
    hcopjn.dvd_of_dvd_mul_left (hrank _ hnP)
  have hPpos : 0 < ∏ p ∈ n.primeFactors, hf p :=
    Finset.prod_pos (fun p hp => by have := hf1 p hp; omega)
  have hjle := Nat.le_of_dvd hPpos hjP
  have hPle : ∏ p ∈ n.primeFactors, hf p ≤ ∏ p ∈ n.primeFactors, (p + 1) / 2 :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => by have := hf2 p hp; omega)
  have hfin := final_ineq n (by omega) hnp h7
  omega
