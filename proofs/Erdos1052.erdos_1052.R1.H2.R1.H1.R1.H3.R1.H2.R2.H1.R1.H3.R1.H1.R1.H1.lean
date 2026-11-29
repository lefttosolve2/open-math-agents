import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1_H1_R1
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H3.R1.H1.R1.H1
by explicit odd-divisor prime successor chains checked in the Lean kernel.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

private def powMod (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let h := powMod b (e / 2) m
    if e % 2 = 0 then (h * h) % m else (h * h % m * b) % m

private lemma powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    split_ifs with h0 he
    · simp [h0]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 2) hlt, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      dsimp only
      rw [ih (e / 2) hlt, ← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ,
        show e / 2 + e / 2 + 1 = e by omega]

private lemma dvd_one_add_pow {p b e : ℕ} (hp : 1 < p) (h : powMod b e p = p - 1) :
    p ∣ 1 + b ^ e := by
  rw [powMod_eq] at h
  have : (1 + b ^ e) % p = 0 := by
    rw [Nat.add_mod, h, Nat.mod_eq_of_lt hp, show 1 + (p - 1) = p by omega, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero this

private lemma prime_of_lucas (p a : ℕ) (hp : 2 ≤ p) (ha1 : powMod a (p - 1) p = 1)
    (qs : List ℕ) (hqs : ∀ q ∈ qs, q.Prime ∧ q ∣ p - 1 ∧ powMod a ((p - 1) / q) p ≠ 1)
    (hcov : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ qs) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [powMod_eq] at ha1
    have h1 : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff]
      change a ^ (p - 1) % p = 1 % p
      rw [ha1, Nat.mod_eq_of_lt (by omega)]
    simpa using h1
  · intro q hq hqdvd
    have hmem := hcov q hq hqdvd
    have hne := (hqs q hmem).2.2
    rw [powMod_eq] at hne
    intro heq
    apply hne
    have hcast : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    change a ^ ((p - 1) / q) % p = 1 % p at hmod
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
    exact hmod

private lemma prod_dvd_cov (m : ℕ) (qs : List ℕ) (exps : List ℕ)
    (hprod : m = (List.zipWith (· ^ ·) qs exps).prod)
    (hpr : ∀ q ∈ qs, q.Prime) : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ qs := by
  intro q hq hdvd
  rw [hprod] at hdvd
  clear hprod
  induction qs generalizing exps with
  | nil => simp at hdvd; exact absurd hdvd hq.ne_one
  | cons r rs ih =>
    cases exps with
    | nil => simp at hdvd; exact absurd hdvd hq.ne_one
    | cons e es =>
      simp only [List.zipWith_cons_cons, List.prod_cons] at hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · have hr : r.Prime := hpr r (by simp)
        have heq := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h1)
        simp [heq]
      · exact List.mem_cons_of_mem r (ih es (fun x hx => hpr x (List.mem_cons_of_mem r hx)) h2)

private lemma pr_2 : Nat.Prime 2 := by decide +kernel
private lemma pr_3 : Nat.Prime 3 := by decide +kernel
private lemma pr_5 : Nat.Prime 5 := by decide +kernel
private lemma pr_7 : Nat.Prime 7 := by decide +kernel
private lemma pr_11 : Nat.Prime 11 := by decide +kernel
private lemma pr_13 : Nat.Prime 13 := by decide +kernel
private lemma pr_17 : Nat.Prime 17 := by decide +kernel
private lemma pr_19 : Nat.Prime 19 := by decide +kernel
private lemma pr_23 : Nat.Prime 23 := by decide +kernel
private lemma pr_29 : Nat.Prime 29 := by decide +kernel
private lemma pr_37 : Nat.Prime 37 := by decide +kernel
private lemma pr_41 : Nat.Prime 41 := by decide +kernel
private lemma pr_43 : Nat.Prime 43 := by decide +kernel
private lemma pr_47 : Nat.Prime 47 := by decide +kernel
private lemma pr_53 : Nat.Prime 53 := by decide +kernel
private lemma pr_61 : Nat.Prime 61 := by decide +kernel
private lemma pr_71 : Nat.Prime 71 := by decide +kernel
private lemma pr_73 : Nat.Prime 73 := by decide +kernel
private lemma pr_83 : Nat.Prime 83 := by decide +kernel
private lemma pr_89 : Nat.Prime 89 := by decide +kernel
private lemma pr_101 : Nat.Prime 101 := by decide +kernel
private lemma pr_103 : Nat.Prime 103 := by decide +kernel
private lemma pr_109 : Nat.Prime 109 := by decide +kernel
private lemma pr_157 : Nat.Prime 157 := by decide +kernel
private lemma pr_163 : Nat.Prime 163 := by decide +kernel
private lemma pr_167 : Nat.Prime 167 := by decide +kernel
private lemma pr_173 : Nat.Prime 173 := by decide +kernel
private lemma pr_181 : Nat.Prime 181 := by decide +kernel
private lemma pr_191 : Nat.Prime 191 := by decide +kernel
private lemma pr_193 : Nat.Prime 193 := by decide +kernel
private lemma pr_211 : Nat.Prime 211 := by decide +kernel
private lemma pr_233 : Nat.Prime 233 := by decide +kernel
private lemma pr_241 : Nat.Prime 241 := by decide +kernel
private lemma pr_257 : Nat.Prime 257 := by decide +kernel
private lemma pr_263 : Nat.Prime 263 := by decide +kernel
private lemma pr_271 : Nat.Prime 271 := by decide +kernel
private lemma pr_283 : Nat.Prime 283 := by decide +kernel
private lemma pr_331 : Nat.Prime 331 := by decide +kernel
private lemma pr_337 : Nat.Prime 337 := by decide +kernel
private lemma pr_367 : Nat.Prime 367 := by decide +kernel
private lemma pr_373 : Nat.Prime 373 := by decide +kernel
private lemma pr_397 : Nat.Prime 397 := by decide +kernel
private lemma pr_421 : Nat.Prime 421 := by decide +kernel
private lemma pr_433 : Nat.Prime 433 := by decide +kernel
private lemma pr_439 : Nat.Prime 439 := by decide +kernel
private lemma pr_499 : Nat.Prime 499 := by decide +kernel
private lemma pr_541 : Nat.Prime 541 := by decide +kernel
private lemma pr_571 : Nat.Prime 571 := by decide +kernel
private lemma pr_577 : Nat.Prime 577 := by decide +kernel
private lemma pr_599 : Nat.Prime 599 := by decide +kernel
private lemma pr_607 : Nat.Prime 607 := by decide +kernel
private lemma pr_661 : Nat.Prime 661 := by decide +kernel
private lemma pr_683 : Nat.Prime 683 := by decide +kernel
private lemma pr_709 : Nat.Prime 709 := by decide +kernel
private lemma pr_727 : Nat.Prime 727 := by decide +kernel
private lemma pr_751 : Nat.Prime 751 := by decide +kernel
private lemma pr_769 : Nat.Prime 769 := by decide +kernel
private lemma pr_787 : Nat.Prime 787 := by decide +kernel
private lemma pr_823 : Nat.Prime 823 := by decide +kernel
private lemma pr_853 : Nat.Prime 853 := by decide +kernel
private lemma pr_877 : Nat.Prime 877 := by decide +kernel
private lemma pr_883 : Nat.Prime 883 := by decide +kernel
private lemma pr_937 : Nat.Prime 937 := by decide +kernel
private lemma pr_967 : Nat.Prime 967 := by decide +kernel
private lemma pr_971 : Nat.Prime 971 := by decide +kernel
private lemma pr_991 : Nat.Prime 991 := by decide +kernel
private lemma pr_997 : Nat.Prime 997 := by decide +kernel
private lemma pr_1009 : Nat.Prime 1009 := by
  refine prime_of_lucas 1009 11 (by decide) (by decide +kernel) [2, 3, 7] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1008 [2, 3, 7] [4, 2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
private lemma pr_1021 : Nat.Prime 1021 := by
  refine prime_of_lucas 1021 10 (by decide) (by decide +kernel) [2, 3, 5, 17] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1020 [2, 3, 5, 17] [2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_17
private lemma pr_1039 : Nat.Prime 1039 := by
  refine prime_of_lucas 1039 3 (by decide) (by decide +kernel) [2, 3, 173] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_173, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1038 [2, 3, 173] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_173
private lemma pr_1093 : Nat.Prime 1093 := by
  refine prime_of_lucas 1093 5 (by decide) (by decide +kernel) [2, 3, 7, 13] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1092 [2, 3, 7, 13] [2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_13
private lemma pr_1153 : Nat.Prime 1153 := by
  refine prime_of_lucas 1153 5 (by decide) (by decide +kernel) [2, 3] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1152 [2, 3] [7, 2] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_3
private lemma pr_1171 : Nat.Prime 1171 := by
  refine prime_of_lucas 1171 2 (by decide) (by decide +kernel) [2, 3, 5, 13] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1170 [2, 3, 5, 13] [1, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_13
private lemma pr_1201 : Nat.Prime 1201 := by
  refine prime_of_lucas 1201 11 (by decide) (by decide +kernel) [2, 3, 5] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1200 [2, 3, 5] [4, 1, 2] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
private lemma pr_1237 : Nat.Prime 1237 := by
  refine prime_of_lucas 1237 2 (by decide) (by decide +kernel) [2, 3, 103] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_103, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1236 [2, 3, 103] [2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_103
private lemma pr_1249 : Nat.Prime 1249 := by
  refine prime_of_lucas 1249 7 (by decide) (by decide +kernel) [2, 3, 13] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1248 [2, 3, 13] [5, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_13
private lemma pr_1279 : Nat.Prime 1279 := by
  refine prime_of_lucas 1279 3 (by decide) (by decide +kernel) [2, 3, 71] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_71, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1278 [2, 3, 71] [1, 2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_71
private lemma pr_1291 : Nat.Prime 1291 := by
  refine prime_of_lucas 1291 2 (by decide) (by decide +kernel) [2, 3, 5, 43] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_43, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1290 [2, 3, 5, 43] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_43
private lemma pr_1327 : Nat.Prime 1327 := by
  refine prime_of_lucas 1327 3 (by decide) (by decide +kernel) [2, 3, 13, 17] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1326 [2, 3, 13, 17] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_13
    · exact pr_17
private lemma pr_1399 : Nat.Prime 1399 := by
  refine prime_of_lucas 1399 13 (by decide) (by decide +kernel) [2, 3, 233] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_233, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1398 [2, 3, 233] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_233
private lemma pr_1627 : Nat.Prime 1627 := by
  refine prime_of_lucas 1627 3 (by decide) (by decide +kernel) [2, 3, 271] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_271, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1626 [2, 3, 271] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_271
private lemma pr_1699 : Nat.Prime 1699 := by
  refine prime_of_lucas 1699 3 (by decide) (by decide +kernel) [2, 3, 283] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_283, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1698 [2, 3, 283] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_283
private lemma pr_1753 : Nat.Prime 1753 := by
  refine prime_of_lucas 1753 7 (by decide) (by decide +kernel) [2, 3, 73] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_73, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1752 [2, 3, 73] [3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_73
private lemma pr_1811 : Nat.Prime 1811 := by
  refine prime_of_lucas 1811 6 (by decide) (by decide +kernel) [2, 5, 181] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_181, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1810 [2, 5, 181] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_181
private lemma pr_2203 : Nat.Prime 2203 := by
  refine prime_of_lucas 2203 5 (by decide) (by decide +kernel) [2, 3, 367] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_367, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2202 [2, 3, 367] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_367
private lemma pr_2411 : Nat.Prime 2411 := by
  refine prime_of_lucas 2411 6 (by decide) (by decide +kernel) [2, 5, 241] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_241, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2410 [2, 5, 241] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_241
private lemma pr_2731 : Nat.Prime 2731 := by
  refine prime_of_lucas 2731 3 (by decide) (by decide +kernel) [2, 3, 5, 7, 13] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2730 [2, 3, 5, 7, 13] [1, 1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_7
    · exact pr_13
private lemma pr_4211 : Nat.Prime 4211 := by
  refine prime_of_lucas 4211 6 (by decide) (by decide +kernel) [2, 5, 421] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_421, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 4210 [2, 5, 421] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_421
private lemma pr_4643 : Nat.Prime 4643 := by
  refine prime_of_lucas 4643 5 (by decide) (by decide +kernel) [2, 11, 211] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_211, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 4642 [2, 11, 211] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_11
    · exact pr_211
private lemma pr_5297 : Nat.Prime 5297 := by
  refine prime_of_lucas 5297 3 (by decide) (by decide +kernel) [2, 331] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_331, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 5296 [2, 331] [4, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_331
private lemma pr_6563 : Nat.Prime 6563 := by
  refine prime_of_lucas 6563 5 (by decide) (by decide +kernel) [2, 17, 193] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_193, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 6562 [2, 17, 193] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_17
    · exact pr_193
private lemma pr_7963 : Nat.Prime 7963 := by
  refine prime_of_lucas 7963 5 (by decide) (by decide +kernel) [2, 3, 1327] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_1327, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 7962 [2, 3, 1327] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_1327
private lemma pr_9137 : Nat.Prime 9137 := by
  refine prime_of_lucas 9137 3 (by decide) (by decide +kernel) [2, 571] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_571, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 9136 [2, 571] [4, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_571
private lemma pr_10211 : Nat.Prime 10211 := by
  refine prime_of_lucas 10211 6 (by decide) (by decide +kernel) [2, 5, 1021] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_1021, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 10210 [2, 5, 1021] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_1021
private lemma pr_11287 : Nat.Prime 11287 := by
  refine prime_of_lucas 11287 3 (by decide) (by decide +kernel) [2, 3, 11, 19] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 11286 [2, 3, 11, 19] [1, 3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_11
    · exact pr_19
private lemma pr_11633 : Nat.Prime 11633 := by
  refine prime_of_lucas 11633 3 (by decide) (by decide +kernel) [2, 727] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_727, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 11632 [2, 727] [4, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_727
private lemma pr_13499 : Nat.Prime 13499 := by
  refine prime_of_lucas 13499 6 (by decide) (by decide +kernel) [2, 17, 397] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_397, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 13498 [2, 17, 397] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_17
    · exact pr_397
private lemma pr_15107 : Nat.Prime 15107 := by
  refine prime_of_lucas 15107 2 (by decide) (by decide +kernel) [2, 7, 13, 83] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_83, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 15106 [2, 7, 13, 83] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_13
    · exact pr_83
private lemma pr_18457 : Nat.Prime 18457 := by
  refine prime_of_lucas 18457 5 (by decide) (by decide +kernel) [2, 3, 769] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_769, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 18456 [2, 3, 769] [3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_769
private lemma pr_19793 : Nat.Prime 19793 := by
  refine prime_of_lucas 19793 3 (by decide) (by decide +kernel) [2, 1237] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_1237, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 19792 [2, 1237] [4, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_1237
private lemma pr_21569 : Nat.Prime 21569 := by
  refine prime_of_lucas 21569 3 (by decide) (by decide +kernel) [2, 337] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_337, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 21568 [2, 337] [6, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_337
private lemma pr_25763 : Nat.Prime 25763 := by
  refine prime_of_lucas 25763 5 (by decide) (by decide +kernel) [2, 11, 1171] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_1171, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 25762 [2, 11, 1171] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_11
    · exact pr_1171
private lemma pr_27673 : Nat.Prime 27673 := by
  refine prime_of_lucas 27673 11 (by decide) (by decide +kernel) [2, 3, 1153] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_1153, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 27672 [2, 3, 1153] [3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_1153
private lemma pr_28403 : Nat.Prime 28403 := by
  refine prime_of_lucas 28403 5 (by decide) (by decide +kernel) [2, 11, 1291] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_1291, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 28402 [2, 11, 1291] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_11
    · exact pr_1291
private lemma pr_29819 : Nat.Prime 29819 := by
  refine prime_of_lucas 29819 6 (by decide) (by decide +kernel) [2, 17, 877] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_877, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 29818 [2, 17, 877] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_17
    · exact pr_877
private lemma pr_33577 : Nat.Prime 33577 := by
  refine prime_of_lucas 33577 5 (by decide) (by decide +kernel) [2, 3, 1399] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_1399, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 33576 [2, 3, 1399] [3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_1399
private lemma pr_36913 : Nat.Prime 36913 := by
  refine prime_of_lucas 36913 5 (by decide) (by decide +kernel) [2, 3, 769] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_769, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 36912 [2, 3, 769] [4, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_769
private lemma pr_41969 : Nat.Prime 41969 := by
  refine prime_of_lucas 41969 3 (by decide) (by decide +kernel) [2, 43, 61] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_43, by decide, by decide +kernel⟩
    · exact ⟨pr_61, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 41968 [2, 43, 61] [4, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_43
    · exact pr_61
private lemma pr_42467 : Nat.Prime 42467 := by
  refine prime_of_lucas 42467 5 (by decide) (by decide +kernel) [2, 17, 1249] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_1249, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 42466 [2, 17, 1249] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_17
    · exact pr_1249
private lemma pr_43691 : Nat.Prime 43691 := by
  refine prime_of_lucas 43691 6 (by decide) (by decide +kernel) [2, 5, 17, 257] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_257, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 43690 [2, 5, 17, 257] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_17
    · exact pr_257
private lemma pr_60427 : Nat.Prime 60427 := by
  refine prime_of_lucas 60427 3 (by decide) (by decide +kernel) [2, 3, 373] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_373, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 60426 [2, 3, 373] [1, 4, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_373
private lemma pr_75011 : Nat.Prime 75011 := by
  refine prime_of_lucas 75011 6 (by decide) (by decide +kernel) [2, 5, 13, 577] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_577, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 75010 [2, 5, 13, 577] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_13
    · exact pr_577
private lemma pr_83939 : Nat.Prime 83939 := by
  refine prime_of_lucas 83939 2 (by decide) (by decide +kernel) [2, 41969] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_41969, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 83938 [2, 41969] [1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact pr_2
    · exact pr_41969
private lemma pr_86561 : Nat.Prime 86561 := by
  refine prime_of_lucas 86561 3 (by decide) (by decide +kernel) [2, 5, 541] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_541, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 86560 [2, 5, 541] [5, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_541
private lemma pr_115331 : Nat.Prime 115331 := by
  refine prime_of_lucas 115331 6 (by decide) (by decide +kernel) [2, 5, 19, 607] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
    · exact ⟨pr_607, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 115330 [2, 5, 19, 607] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_19
    · exact pr_607
private lemma pr_155851 : Nat.Prime 155851 := by
  refine prime_of_lucas 155851 10 (by decide) (by decide +kernel) [2, 3, 5, 1039] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_1039, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 155850 [2, 3, 5, 1039] [1, 1, 2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_1039
private lemma pr_158017 : Nat.Prime 158017 := by
  refine prime_of_lucas 158017 7 (by decide) (by decide +kernel) [2, 3, 823] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_823, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 158016 [2, 3, 823] [6, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_823
private lemma pr_163673 : Nat.Prime 163673 := by
  refine prime_of_lucas 163673 3 (by decide) (by decide +kernel) [2, 41, 499] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_41, by decide, by decide +kernel⟩
    · exact ⟨pr_499, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 163672 [2, 41, 499] [3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_41
    · exact pr_499
private lemma pr_174763 : Nat.Prime 174763 := by
  refine prime_of_lucas 174763 17 (by decide) (by decide +kernel) [2, 3, 7, 19, 73] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
    · exact ⟨pr_73, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 174762 [2, 3, 7, 19, 73] [1, 2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_19
    · exact pr_73
private lemma pr_274867 : Nat.Prime 274867 := by
  refine prime_of_lucas 274867 3 (by decide) (by decide +kernel) [2, 3, 61, 751] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_61, by decide, by decide +kernel⟩
    · exact ⟨pr_751, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 274866 [2, 3, 61, 751] [1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_61
    · exact pr_751
private lemma pr_294923 : Nat.Prime 294923 := by
  refine prime_of_lucas 294923 5 (by decide) (by decide +kernel) [2, 167, 883] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_167, by decide, by decide +kernel⟩
    · exact ⟨pr_883, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 294922 [2, 167, 883] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_167
    · exact pr_883
private lemma pr_306041 : Nat.Prime 306041 := by
  refine prime_of_lucas 306041 13 (by decide) (by decide +kernel) [2, 5, 7, 1093] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_1093, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 306040 [2, 5, 7, 1093] [3, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_7
    · exact pr_1093
private lemma pr_316033 : Nat.Prime 316033 := by
  refine prime_of_lucas 316033 5 (by decide) (by decide +kernel) [2, 3, 823] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_823, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 316032 [2, 3, 823] [7, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_823
private lemma pr_340321 : Nat.Prime 340321 := by
  refine prime_of_lucas 340321 13 (by decide) (by decide +kernel) [2, 3, 5, 709] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_709, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 340320 [2, 3, 5, 709] [5, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_709
private lemma pr_440953 : Nat.Prime 440953 := by
  refine prime_of_lucas 440953 17 (by decide) (by decide +kernel) [2, 3, 19, 967] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_19, by decide, by decide +kernel⟩
    · exact ⟨pr_967, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 440952 [2, 3, 19, 967] [3, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_19
    · exact pr_967
private lemma pr_481001 : Nat.Prime 481001 := by
  refine prime_of_lucas 481001 3 (by decide) (by decide +kernel) [2, 5, 13, 37] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_37, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 481000 [2, 5, 13, 37] [3, 3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_13
    · exact pr_37
private lemma pr_614153 : Nat.Prime 614153 := by
  refine prime_of_lucas 614153 5 (by decide) (by decide +kernel) [2, 7, 11, 997] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_11, by decide, by decide +kernel⟩
    · exact ⟨pr_997, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 614152 [2, 7, 11, 997] [3, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_7
    · exact pr_11
    · exact pr_997
private lemma pr_706009 : Nat.Prime 706009 := by
  refine prime_of_lucas 706009 7 (by decide) (by decide +kernel) [2, 3, 23, 1279] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_23, by decide, by decide +kernel⟩
    · exact ⟨pr_1279, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 706008 [2, 3, 23, 1279] [3, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_23
    · exact pr_1279
private lemma pr_942827 : Nat.Prime 942827 := by
  refine prime_of_lucas 942827 5 (by decide) (by decide +kernel) [2, 599, 787] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_599, by decide, by decide +kernel⟩
    · exact ⟨pr_787, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 942826 [2, 599, 787] [1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_599
    · exact pr_787
private lemma pr_962587 : Nat.Prime 962587 := by
  refine prime_of_lucas 962587 13 (by decide) (by decide +kernel) [2, 3, 53, 1009] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_53, by decide, by decide +kernel⟩
    · exact ⟨pr_1009, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 962586 [2, 3, 53, 1009] [1, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_53
    · exact pr_1009
private lemma pr_1431737 : Nat.Prime 1431737 := by
  refine prime_of_lucas 1431737 3 (by decide) (by decide +kernel) [2, 191, 937] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_191, by decide, by decide +kernel⟩
    · exact ⟨pr_937, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1431736 [2, 191, 937] [3, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_191
    · exact pr_937
private lemma pr_1924003 : Nat.Prime 1924003 := by
  refine prime_of_lucas 1924003 3 (by decide) (by decide +kernel) [2, 3, 89, 1201] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_89, by decide, by decide +kernel⟩
    · exact ⟨pr_1201, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 1924002 [2, 3, 89, 1201] [1, 2, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_89
    · exact pr_1201
private lemma pr_2350291 : Nat.Prime 2350291 := by
  refine prime_of_lucas 2350291 17 (by decide) (by decide +kernel) [2, 3, 5, 157, 499] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_157, by decide, by decide +kernel⟩
    · exact ⟨pr_499, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2350290 [2, 3, 5, 157, 499] [1, 1, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_5
    · exact pr_157
    · exact pr_499
private lemma pr_2465171 : Nat.Prime 2465171 := by
  refine prime_of_lucas 2465171 6 (by decide) (by decide +kernel) [2, 5, 17, 853] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_5, by decide, by decide +kernel⟩
    · exact ⟨pr_17, by decide, by decide +kernel⟩
    · exact ⟨pr_853, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2465170 [2, 5, 17, 853] [1, 1, 2, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_5
    · exact pr_17
    · exact pr_853
private lemma pr_2837017 : Nat.Prime 2837017 := by
  refine prime_of_lucas 2837017 15 (by decide) (by decide +kernel) [2, 3, 7, 13, 433] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_3, by decide, by decide +kernel⟩
    · exact ⟨pr_7, by decide, by decide +kernel⟩
    · exact ⟨pr_13, by decide, by decide +kernel⟩
    · exact ⟨pr_433, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 2837016 [2, 3, 7, 13, 433] [3, 2, 1, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pr_2
    · exact pr_3
    · exact pr_7
    · exact pr_13
    · exact pr_433
private lemma pr_3060209 : Nat.Prime 3060209 := by
  refine prime_of_lucas 3060209 3 (by decide) (by decide +kernel) [2, 193, 991] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_193, by decide, by decide +kernel⟩
    · exact ⟨pr_991, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 3060208 [2, 193, 991] [4, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_193
    · exact pr_991
private lemma pr_4611137 : Nat.Prime 4611137 := by
  refine prime_of_lucas 4611137 3 (by decide) (by decide +kernel) [2, 109, 661] ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨pr_2, by decide, by decide +kernel⟩
    · exact ⟨pr_109, by decide, by decide +kernel⟩
    · exact ⟨pr_661, by decide, by decide +kernel⟩
  · refine prod_dvd_cov 4611136 [2, 109, 661] [6, 1, 1] (by decide +kernel) ?_
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact pr_2
    · exact pr_109
    · exact pr_661

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H3_R1_H1_R1.H1 := by
  intro n hn S hs hcard h5 hY hOdd hSimple d hd hdvd
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra h
    have h0 : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd h
    rw [h0] at hOdd
    exact (by decide : ¬ Odd 0) hOdd
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have h2fact : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← Nat.factorization_def n Nat.prime_two, ← hprod]
    exact Finset.dvd_prod_of_mem _ h2mem
  have hpfact : ∀ p : ℕ, p.Prime → p ∣ n → 1 + p ^ n.factorization p ∣ 2 * n := by
    intro p hp hpn
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
  have hS_eq : S = {5, 14155777} := by
    have hsub : ({5, 14155777} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_pair : ({5, 14155777} : Finset ℕ).card = 2 := by decide
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have not_mem_S : ∀ p : ℕ, p ≠ 5 → p ≠ 14155777 → p ∉ S := by
    intro p h1 h2 hp
    rw [hS_eq] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  have startD : ∀ (d p : ℕ), d ∣ padicValNat 2 n → p.Prime → p ≠ 2 → p ∣ 1 + 2 ^ d → p ∣ n := by
    intro d p hdvd hp hp2 hpd
    have hdvd_pow : 1 + 2 ^ d ∣ 1 + 2 ^ padicValNat 2 n := by
      rcases hdvd with ⟨k, hk⟩
      have hk_odd : Odd k := by
        rcases hOdd with ⟨m, hm⟩
        rw [Nat.odd_iff]
        by_contra h
        have hk0 : k % 2 = 0 := by omega
        have : (d * k) % 2 = 0 := by rw [Nat.mul_mod, hk0]; simp
        omega
      rcases hk_odd with ⟨t, rfl⟩
      have hmod : padicValNat 2 n % (2 * d) = d := by
        have hdpos : 0 < d := by
          by_contra h0
          have hd0 : d = 0 := by omega
          have h0' : padicValNat 2 n = 0 := by rw [hk, hd0]; simp
          rw [h0'] at hOdd; exact (by decide : ¬ Odd 0) hOdd
        rw [hk, show d * (2 * t + 1) = d + (2 * d) * t by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      exact one_add_pow_dvd_of_odd_mul (z := 2) hmod
    have h1 : p ∣ 1 + 2 ^ padicValNat 2 n := dvd_trans hpd hdvd_pow
    have h2 : p ∣ 2 * n := dvd_trans h1 h2fact
    exact (hp.dvd_mul.mp h2).resolve_left (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have follow : ∀ (q p : ℕ), p ∣ n → p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 14155777 →
      q.Prime → q ≠ 2 → q ∣ p + 1 → q ∣ n := by
    intro q p hpn hp hp2 hp5 hpY hq hq2 hqp
    have hpS : p ∉ S := not_mem_S p hp5 hpY
    have hnsq : ¬ p ^ 2 ∣ n := fun hsq => hpS ((hs p).mpr ⟨hp, hp2, hsq⟩)
    have hval1 : n.factorization p = 1 := by
      have hpos : 0 < n.factorization p := by
        rw [Nat.factorization_def n hp]
        have : Fact p.Prime := ⟨hp⟩
        exact one_le_padicValNat_of_dvd hn0 hpn
      by_contra hne
      have hge2 : 2 ≤ n.factorization p := by omega
      have hsq : p ^ 2 ∣ n := dvd_trans (pow_dvd_pow p hge2) (Nat.ordProj_dvd n p)
      exact hnsq hsq
    have hdvd_1p : 1 + p ^ n.factorization p ∣ 2 * n := hpfact p hp hpn
    rw [hval1, pow_one, add_comm] at hdvd_1p
    have h2n : q ∣ 2 * n := dvd_trans hqp hdvd_1p
    exact (hq.dvd_mul.mp h2n).resolve_left (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  have stopBad : ∀ (q : ℕ), q ∣ n → q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ 14155777 → q % 3 = 2 → False := by
    intro q hqn hq hq2 hq3 hq5 hqY hmod
    have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
    have h1 := hSimple q hmem hq2 hq3 (not_mem_S q hq5 hqY)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h_43 := startD 7 43 hdvd pr_43 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_11 := follow 11 43 h_43 pr_43 (by decide) (by decide) (by decide) pr_11 (by decide) (by decide)
    exact stopBad 11 h_11 pr_11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_2731 := startD 13 2731 hdvd pr_2731 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_683 := follow 683 2731 h_2731 pr_2731 (by decide) (by decide) (by decide) pr_683 (by decide) (by decide)
    exact stopBad 683 h_683 pr_683 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_174763 := startD 19 174763 hdvd pr_174763 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_43691 := follow 43691 174763 h_174763 pr_174763 (by decide) (by decide) (by decide) pr_43691 (by decide) (by decide)
    exact stopBad 43691 h_43691 pr_43691 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_1753 := startD 73 1753 hdvd pr_1753 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_877 := follow 877 1753 h_1753 pr_1753 (by decide) (by decide) (by decide) pr_877 (by decide) (by decide)
    have h_439 := follow 439 877 h_877 pr_877 (by decide) (by decide) (by decide) pr_439 (by decide) (by decide)
    have h_11 := follow 11 439 h_439 pr_439 (by decide) (by decide) (by decide) pr_11 (by decide) (by decide)
    exact stopBad 11 h_11 pr_11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_971 := startD 97 971 hdvd pr_971 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 971 h_971 pr_971 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_2350291 := startD 157 2350291 hdvd pr_2350291 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_83939 := follow 83939 2350291 h_2350291 pr_2350291 (by decide) (by decide) (by decide) pr_83939 (by decide) (by decide)
    exact stopBad 83939 h_83939 pr_83939 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_1811 := startD 181 1811 hdvd pr_1811 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 1811 h_1811 pr_1811 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_6563 := startD 193 6563 hdvd pr_6563 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 6563 h_6563 pr_6563 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_4643 := startD 211 4643 hdvd pr_4643 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 4643 h_4643 pr_4643 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_2411 := startD 241 2411 hdvd pr_2411 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 2411 h_2411 pr_2411 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_1627 := startD 271 1627 hdvd pr_1627 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_11 := follow 11 1627 h_1627 pr_1627 (by decide) (by decide) (by decide) pr_11 (by decide) (by decide)
    exact stopBad 11 h_11 pr_11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_1699 := startD 283 1699 hdvd pr_1699 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_17 := follow 17 1699 h_1699 pr_1699 (by decide) (by decide) (by decide) pr_17 (by decide) (by decide)
    exact stopBad 17 h_17 pr_17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_5297 := startD 331 5297 hdvd pr_5297 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 5297 h_5297 pr_5297 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_21569 := startD 337 21569 hdvd pr_21569 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 21569 h_21569 pr_21569 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_2203 := startD 367 2203 hdvd pr_2203 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_29 := follow 29 2203 h_2203 pr_2203 (by decide) (by decide) (by decide) pr_29 (by decide) (by decide)
    exact stopBad 29 h_29 pr_29 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_60427 := startD 373 60427 hdvd pr_60427 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_15107 := follow 15107 60427 h_60427 pr_60427 (by decide) (by decide) (by decide) pr_15107 (by decide) (by decide)
    exact stopBad 15107 h_15107 pr_15107 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_13499 := startD 397 13499 hdvd pr_13499 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 13499 h_13499 pr_13499 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_4211 := startD 421 4211 hdvd pr_4211 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 4211 h_4211 pr_4211 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_2837017 := startD 433 2837017 hdvd pr_2837017 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_71 := follow 71 2837017 h_2837017 pr_2837017 (by decide) (by decide) (by decide) pr_71 (by decide) (by decide)
    exact stopBad 71 h_71 pr_71 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_163673 := startD 499 163673 hdvd pr_163673 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 163673 h_163673 pr_163673 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_86561 := startD 541 86561 hdvd pr_86561 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 86561 h_86561 pr_86561 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_9137 := startD 571 9137 hdvd pr_9137 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 9137 h_9137 pr_9137 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_75011 := startD 577 75011 hdvd pr_75011 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 75011 h_75011 pr_75011 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_115331 := startD 607 115331 hdvd pr_115331 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 115331 h_115331 pr_115331 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_4611137 := startD 661 4611137 hdvd pr_4611137 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 4611137 h_4611137 pr_4611137 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_340321 := startD 709 340321 hdvd pr_340321 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_263 := follow 263 340321 h_340321 pr_340321 (by decide) (by decide) (by decide) pr_263 (by decide) (by decide)
    exact stopBad 263 h_263 pr_263 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_11633 := startD 727 11633 hdvd pr_11633 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 11633 h_11633 pr_11633 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_274867 := startD 751 274867 hdvd pr_274867 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_11 := follow 11 274867 h_274867 pr_274867 (by decide) (by decide) (by decide) pr_11 (by decide) (by decide)
    exact stopBad 11 h_11 pr_11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_36913 := startD 769 36913 hdvd pr_36913 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_18457 := follow 18457 36913 h_36913 pr_36913 (by decide) (by decide) (by decide) pr_18457 (by decide) (by decide)
    have h_11 := follow 11 18457 h_18457 pr_18457 (by decide) (by decide) (by decide) pr_11 (by decide) (by decide)
    exact stopBad 11 h_11 pr_11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_942827 := startD 787 942827 hdvd pr_942827 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 942827 h_942827 pr_942827 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_316033 := startD 823 316033 hdvd pr_316033 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_158017 := follow 158017 316033 h_316033 pr_316033 (by decide) (by decide) (by decide) pr_158017 (by decide) (by decide)
    have h_11287 := follow 11287 158017 h_158017 pr_158017 (by decide) (by decide) (by decide) pr_11287 (by decide) (by decide)
    have h_17 := follow 17 11287 h_11287 pr_11287 (by decide) (by decide) (by decide) pr_17 (by decide) (by decide)
    exact stopBad 17 h_17 pr_17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_2465171 := startD 853 2465171 hdvd pr_2465171 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 2465171 h_2465171 pr_2465171 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_29819 := startD 877 29819 hdvd pr_29819 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 29819 h_29819 pr_29819 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_294923 := startD 883 294923 hdvd pr_294923 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 294923 h_294923 pr_294923 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_1431737 := startD 937 1431737 hdvd pr_1431737 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 1431737 h_1431737 pr_1431737 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_440953 := startD 967 440953 hdvd pr_440953 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_47 := follow 47 440953 h_440953 pr_440953 (by decide) (by decide) (by decide) pr_47 (by decide) (by decide)
    exact stopBad 47 h_47 pr_47 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_3060209 := startD 991 3060209 hdvd pr_3060209 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 3060209 h_3060209 pr_3060209 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_614153 := startD 997 614153 hdvd pr_614153 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 614153 h_614153 pr_614153 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_962587 := startD 1009 962587 hdvd pr_962587 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_11 := follow 11 962587 h_962587 pr_962587 (by decide) (by decide) (by decide) pr_11 (by decide) (by decide)
    exact stopBad 11 h_11 pr_11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_10211 := startD 1021 10211 hdvd pr_10211 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 10211 h_10211 pr_10211 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_155851 := startD 1039 155851 hdvd pr_155851 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_47 := follow 47 155851 h_155851 pr_155851 (by decide) (by decide) (by decide) pr_47 (by decide) (by decide)
    exact stopBad 47 h_47 pr_47 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_306041 := startD 1093 306041 hdvd pr_306041 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 306041 h_306041 pr_306041 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_27673 := startD 1153 27673 hdvd pr_27673 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_101 := follow 101 27673 h_27673 pr_27673 (by decide) (by decide) (by decide) pr_101 (by decide) (by decide)
    exact stopBad 101 h_101 pr_101 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_25763 := startD 1171 25763 hdvd pr_25763 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 25763 h_25763 pr_25763 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_1924003 := startD 1201 1924003 hdvd pr_1924003 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_481001 := follow 481001 1924003 h_1924003 pr_1924003 (by decide) (by decide) (by decide) pr_481001 (by decide) (by decide)
    exact stopBad 481001 h_481001 pr_481001 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_19793 := startD 1237 19793 hdvd pr_19793 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 19793 h_19793 pr_19793 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_42467 := startD 1249 42467 hdvd pr_42467 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 42467 h_42467 pr_42467 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_706009 := startD 1279 706009 hdvd pr_706009 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_17 := follow 17 706009 h_706009 pr_706009 (by decide) (by decide) (by decide) pr_17 (by decide) (by decide)
    exact stopBad 17 h_17 pr_17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_28403 := startD 1291 28403 hdvd pr_28403 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    exact stopBad 28403 h_28403 pr_28403 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_7963 := startD 1327 7963 hdvd pr_7963 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_11 := follow 11 7963 h_7963 pr_7963 (by decide) (by decide) (by decide) pr_11 (by decide) (by decide)
    exact stopBad 11 h_11 pr_11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h_33577 := startD 1399 33577 hdvd pr_33577 (by decide) (dvd_one_add_pow (by decide) (by decide +kernel))
    have h_163 := follow 163 33577 h_33577 pr_33577 (by decide) (by decide) (by decide) pr_163 (by decide) (by decide)
    have h_41 := follow 41 163 h_163 pr_163 (by decide) (by decide) (by decide) pr_41 (by decide) (by decide)
    exact stopBad 41 h_41 pr_41 (by decide) (by decide) (by decide) (by decide) (by decide)
