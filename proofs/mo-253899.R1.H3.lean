import OMAReductions.R_mo_253899_R1
import Mathlib

-- Step mo-253899.R1.H3: hypothesis H3 of reduction mo-253899.R1 (the four exceptional generators)

/-!
Write a, b, c, d for the multiplicities of 4, 5, 6, 10. Then prod M is
x4^a x5^b x6^c x10^d with x4^2 = 2, x6^2 = 3, 2 x5^2 = 3 + sqrt 5, 2 x10^2 = 5 + sqrt 5.
Squaring and clearing powers of 2 lands in the ring Z[sqrt 5]; the real embedding is injective,
and the norm (16, 36, 4, 20 for the four generators, times 4 per extra factor 2) separates the
primes 2, 3, 5, giving a, c, d. Finally x5 > 1 gives b.
-/

namespace OMA.P_mo_253899_R1_H3
open OMA.S_mo_253899

lemma c10sq : (2 * Real.cos (Real.pi / 10)) ^ 2 * 2 = 5 + √5 := by
  have h := Real.cos_sq (Real.pi / 10)
  rw [show 2 * (Real.pi / 10) = Real.pi / 5 by ring, Real.cos_pi_div_five] at h
  nlinarith [h]

lemma c5sq : (2 * Real.cos (Real.pi / 5)) ^ 2 * 2 = 3 + √5 := by
  rw [Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

lemma c4sq : (2 * Real.cos (Real.pi / 4)) ^ 2 = 2 := by
  rw [Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma c6sq : (2 * Real.cos (Real.pi / 6)) ^ 2 = 3 := by
  rw [Real.cos_pi_div_six]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma c5gt : 1 < 2 * Real.cos (Real.pi / 5) := by
  rw [Real.cos_pi_div_five]
  have : (1:ℝ) < √5 := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma cpos (n : ℕ) (hn : 4 ≤ n) : 0 < 2 * Real.cos (Real.pi / n) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hc : 0 < Real.cos (Real.pi / n) := Real.cos_pos_of_mem_Ioo ⟨by
    linarith [div_pos Real.pi_pos (by linarith : (0 : ℝ) < n), Real.pi_pos], by
    apply (div_lt_iff₀ (by linarith : (0 : ℝ) < n)).mpr
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hn')]⟩
  linarith

lemma formula (M : Multiset ℕ) (hM : ∀ n ∈ M, n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10) :
    prod M = (2 * Real.cos (Real.pi / 4)) ^ M.count 4 * (2 * Real.cos (Real.pi / 5)) ^ M.count 5 *
      (2 * Real.cos (Real.pi / 6)) ^ M.count 6 * (2 * Real.cos (Real.pi / 10)) ^ M.count 10 := by
  induction M using Multiset.induction_on with
  | empty => simp [prod]
  | cons n T ih =>
    have h := ih (fun i hi => hM i (by simp [hi]))
    have e : prod (n ::ₘ T) = 2 * Real.cos (Real.pi / n) * prod T := by simp [prod]
    rw [e, h]
    rcases hM n (by simp) with rfl | rfl | rfl | rfl <;> simp <;> ring

lemma uf {A C D A' C' D' : ℕ} (h : 2 ^ A * 3 ^ C * 5 ^ D = 2 ^ A' * 3 ^ C' * 5 ^ D') :
    A = A' ∧ C = C' ∧ D = D' := by
  have h2 := congrArg (fun n => Nat.factorization n 2) h
  have h3 := congrArg (fun n => Nat.factorization n 3) h
  have h5 := congrArg (fun n => Nat.factorization n 5) h
  simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization, Nat.prime_five.factorization] at h2 h3 h5
  exact ⟨h2, h3, h5⟩

lemma nsq : ∀ n : ℤ, (5 : ℤ) ≠ n * n := by
  intro n h
  have h1 : n ≤ 2 := by nlinarith
  have h2 : -2 ≤ n := by nlinarith
  interval_cases n <;> omega

lemma normpow (z : ℤ√5) (k : ℕ) : (z ^ k).norm = z.norm ^ k := map_pow Zsqrtd.normMonoidHom z k

end OMA.P_mo_253899_R1_H3

open OMA.S_mo_253899 OMA.P_mo_253899_R1_H3 in
theorem OMA.solution : OMA.R_mo_253899_R1.H3 := by
  unfold OMA.R_mo_253899_R1.H3
  intro M N hM hN hprod
  rw [formula M hM, formula N hN] at hprod
  set x4 := 2 * Real.cos (Real.pi / 4) with hx4
  set x5 := 2 * Real.cos (Real.pi / 5) with hx5
  set x6 := 2 * Real.cos (Real.pi / 6) with hx6
  set x10 := 2 * Real.cos (Real.pi / 10) with hx10
  set a := M.count 4
  set b := M.count 5
  set c := M.count 6
  set d := M.count 10
  set a' := N.count 4
  set b' := N.count 5
  set c' := N.count 6
  set d' := N.count 10
  have key : ∀ a b c d : ℕ, (x4 ^ a * x5 ^ b * x6 ^ c * x10 ^ d) ^ 2 * 2 ^ (b + d) =
      2 ^ a * 3 ^ c * (3 + √5) ^ b * (5 + √5) ^ d := by
    intro a b c d
    have e4 : x4 ^ 2 = 2 := c4sq
    have e5 : x5 ^ 2 * 2 = 3 + √5 := c5sq
    have e6 : x6 ^ 2 = 3 := c6sq
    have e10 : x10 ^ 2 * 2 = 5 + √5 := c10sq
    calc _ = (x4 ^ 2) ^ a * (x6 ^ 2) ^ c * (x5 ^ 2 * 2) ^ b * (x10 ^ 2 * 2) ^ d := by ring_nf
      _ = _ := by rw [e4, e6, e5, e10]
  let z : ℤ√5 := 2 ^ a * 3 ^ c * (⟨3, 1⟩ : ℤ√5) ^ b * (⟨5, 1⟩ : ℤ√5) ^ d * 2 ^ (b' + d')
  let z' : ℤ√5 := 2 ^ a' * 3 ^ c' * (⟨3, 1⟩ : ℤ√5) ^ b' * (⟨5, 1⟩ : ℤ√5) ^ d' * 2 ^ (b + d)
  have h0 : (0 : ℤ) ≤ 5 := by norm_num
  have t35 : Zsqrtd.toReal h0 ⟨3, 1⟩ = 3 + √5 := by simp [Zsqrtd.toReal_apply]
  have t55 : Zsqrtd.toReal h0 ⟨5, 1⟩ = 5 + √5 := by simp [Zsqrtd.toReal_apply]
  have hz : Zsqrtd.toReal h0 z = (x4 ^ a * x5 ^ b * x6 ^ c * x10 ^ d) ^ 2 * 2 ^ (b + d) * 2 ^ (b' + d') := by
    rw [key]
    simp only [z, map_mul, map_pow, map_ofNat, t35, t55]
  have hz' : Zsqrtd.toReal h0 z' = (x4 ^ a' * x5 ^ b' * x6 ^ c' * x10 ^ d') ^ 2 * 2 ^ (b' + d') * 2 ^ (b + d) := by
    rw [key]
    simp only [z', map_mul, map_pow, map_ofNat, t35, t55]
  have hzz : z = z' := by
    apply Zsqrtd.toReal_injective h0 nsq
    rw [hz, hz', hprod]
    ring
  have hn := congrArg Zsqrtd.norm hzz
  simp only [z, z', Zsqrtd.norm_mul, normpow] at hn
  have n2 : (2 : ℤ√5).norm = 2 ^ 2 := by rfl
  have n3 : (3 : ℤ√5).norm = 3 ^ 2 := by rfl
  have n35 : (⟨3, 1⟩ : ℤ√5).norm = 2 ^ 2 := by rfl
  have n55 : (⟨5, 1⟩ : ℤ√5).norm = 2 ^ 2 * 5 := by rfl
  rw [n2, n3, n35, n55] at hn
  have hnat : 2 ^ (2 * a + 2 * b + 2 * d + 2 * (b' + d')) * 3 ^ (2 * c) * 5 ^ d =
      2 ^ (2 * a' + 2 * b' + 2 * d' + 2 * (b + d)) * 3 ^ (2 * c') * 5 ^ d' := by
    have : ((2 ^ (2 * a + 2 * b + 2 * d + 2 * (b' + d')) * 3 ^ (2 * c) * 5 ^ d : ℕ) : ℤ) =
      ((2 ^ (2 * a' + 2 * b' + 2 * d' + 2 * (b + d)) * 3 ^ (2 * c') * 5 ^ d' : ℕ) : ℤ) := by
      push_cast
      simp only [pow_add, pow_mul, mul_pow] at hn ⊢
      linear_combination hn
    exact_mod_cast this
  obtain ⟨hA, hC, hD⟩ := uf hnat
  have ha : a = a' := by omega
  have hc : c = c' := by omega
  have hd : d = d' := by omega
  rw [ha, hc, hd] at hprod
  have p4 : 0 < x4 := cpos 4 (by norm_num)
  have p6 : 0 < x6 := cpos 6 (by norm_num)
  have p10 : 0 < x10 := cpos 10 (by norm_num)
  have h5 : x5 ^ b = x5 ^ b' := by
    have q1 : x4 ^ a' ≠ 0 := (pow_pos p4 _).ne'
    have q2 : x6 ^ c' ≠ 0 := (pow_pos p6 _).ne'
    have q3 : x10 ^ d' ≠ 0 := (pow_pos p10 _).ne'
    have := mul_right_cancel₀ q3 hprod
    have := mul_right_cancel₀ q2 this
    exact mul_left_cancel₀ q1 this
  have hb : b = b' := pow_right_injective₀ (by linarith [c5gt]) (ne_of_gt c5gt) h5
  apply Multiset.ext.mpr
  intro n
  by_cases hn4 : n = 4
  · subst hn4; exact ha
  by_cases hn5 : n = 5
  · subst hn5; exact hb
  by_cases hn6 : n = 6
  · subst hn6; exact hc
  by_cases hn10 : n = 10
  · subst hn10; exact hd
  rw [Multiset.count_eq_zero.mpr (fun h => by rcases hM n h with h | h | h | h <;> contradiction),
    Multiset.count_eq_zero.mpr (fun h => by rcases hN n h with h | h | h | h <;> contradiction)]

