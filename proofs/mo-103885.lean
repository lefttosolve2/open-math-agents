import OMAStatements.S_mo_103885
import Mathlib

namespace OMA.P_mo_103885

open Finset

lemma pi_le (N : ℕ) (hN : 3 ≤ N) : Nat.primeCounting' (N + 1) ≤ N / 2 + 1 := by
  have h := Nat.primeCounting'_add_le (a := 2) (k := 3) (by norm_num) (by norm_num) (N - 2)
  have e : 3 + (N - 2) = N + 1 := by omega
  rw [e] at h
  have h3 : Nat.primeCounting' 3 = 1 := by decide
  rw [h3, Nat.totient_two] at h
  omega

lemma pow_two_smooth (m N : ℕ) (hN : 2 ≤ N) : 2 ^ m ∈ Nat.smoothNumbers (N + 1) := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hd
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
  omega

lemma sqrt_pow_le (a j : ℕ) (h : a ≤ 2 * j) : Nat.sqrt (2 ^ a) ≤ 2 ^ j := by
  calc Nat.sqrt (2 ^ a) ≤ Nat.sqrt (2 ^ j * 2 ^ j) := by
        apply Nat.sqrt_le_sqrt
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ j := Nat.sqrt_eq _

/-- the counting step: if every residue is reached, many smooth numbers exist -/
lemma count_le (A N : ℕ) (_hA : 0 < A) (_hN : 0 < N)
    (h : ∀ y : ℕ, 0 < y → y < A → ∃ s, s < N ∧ y + A * s + 1 ∈ Nat.smoothNumbers (N + 1)) :
    A - 1 ≤ #(Nat.smoothNumbersUpTo (A * N) (N + 1)) := by
  have hsub : Ioo 0 A ⊆ (Nat.smoothNumbersUpTo (A * N) (N + 1)).image (fun n ↦ (n - 1) % A) := by
    intro y hy
    rw [mem_Ioo] at hy
    obtain ⟨s, hs, hsm⟩ := h y hy.1 hy.2
    rw [mem_image]
    refine ⟨y + A * s + 1, ?_, ?_⟩
    · rw [Nat.mem_smoothNumbersUpTo]
      refine ⟨?_, hsm⟩
      have : A * s + A ≤ A * N := by
        calc A * s + A = A * (s + 1) := by ring
          _ ≤ A * N := Nat.mul_le_mul_left _ hs
      omega
    · have e : y + A * s + 1 - 1 = y + A * s := by omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy.2]
  have := (card_le_card hsub).trans card_image_le
  simpa using this

lemma exp_gt (N m : ℕ) (h0 : 0 < N) (h : Real.exp N ≤ 2 ^ m) : 4 * N < 3 * m := by
  have he : (16 : ℝ) < Real.exp 3 := by
    have := Real.exp_one_gt_d9
    have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e3]
    nlinarith [sq_nonneg (Real.exp 1)]
  have h1 : (2 : ℝ) ^ (4 * N) < 2 ^ (3 * m) := by
    have : (2:ℝ) ^ (4 * N) = 16 ^ N := by rw [pow_mul]; norm_num
    rw [this]
    have hN : (16:ℝ) ^ N ≤ Real.exp 3 ^ N := pow_le_pow_left₀ (by norm_num) he.le N
    have hN' : (16:ℝ) ^ N < Real.exp 3 ^ N := pow_lt_pow_left₀ he (by norm_num) h0.ne'
    calc (16:ℝ) ^ N < Real.exp 3 ^ N := hN'
      _ = (Real.exp N) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
      _ ≤ (2 ^ m) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h 3
      _ = 2 ^ (3 * m) := by rw [← pow_mul, mul_comm]
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h1
  exact this


lemma exists_m (N : ℕ) : ∃ m : ℕ, Real.exp N ≤ 2 ^ m ∧ (2:ℝ) ^ m ≤ 2 * Real.exp N := by
  have hex : ∃ m : ℕ, Real.exp N ≤ 2 ^ m := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.exp N) (by norm_num : (1:ℝ) < 2)
    exact ⟨n, hn.le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0]; have := Real.add_one_le_exp (N:ℝ); push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  · have hlt := Nat.find_min hex (Nat.sub_lt h0 one_pos)
    push_neg at hlt
    have e : (2:ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]; linarith

theorem disproof_body :
    ¬ ∀ c C : ℝ, 0 < c → c ≤ C → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
      ∀ A : ℕ, 0 < A → c * Real.exp (2 ^ k) ≤ (A : ℝ) →
        (A : ℝ) ≤ C * Real.exp (2 ^ k) → A ∈ Nat.smoothNumbers (2 ^ k + 1) →
      ∀ y₀ : ℕ, 0 < y₀ → y₀ < A → ∃ s : ℕ, s < 2 ^ k ∧
        (∏ j ∈ Finset.range k, (y₀ + A * s + (j+1))) ∈ Nat.smoothNumbers (2 ^ k + 1) := by
  intro H
  obtain ⟨K, hK⟩ := H 1 2 one_pos one_le_two
  set k := max K 6 with hk
  have hk6 : 6 ≤ k := le_max_right _ _
  have hkK : K ≤ k := le_max_left _ _
  set N := 2 ^ k with hN
  have hN64 : 64 ≤ N := by
    have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk6
    simpa [hN] using this
  have hNk : 3 * k + 20 ≤ N := by
    have : ∀ j, 6 ≤ j → 3 * j + 20 ≤ 2 ^ j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ j hj ih => rw [pow_succ]; omega
    exact this k hk6
  obtain ⟨m, hm1, hm2⟩ := exists_m N
  have h43 : 4 * N < 3 * m := exp_gt N m (by omega) hm1
  have hNcast : ((2:ℕ) ^ k : ℕ) = (2:ℝ) ^ k := by push_cast; rfl
  have hA0 : 0 < 2 ^ m := by positivity
  have hmain := hK k hkK (by omega) (2 ^ m) hA0
    (by rw [one_mul]; push_cast; simpa [hN] using hm1)
    (by push_cast; simpa [hN] using hm2)
    (pow_two_smooth m N (by omega))
  have hres : ∀ y : ℕ, 0 < y → y < 2 ^ m → ∃ s, s < N ∧
      y + 2 ^ m * s + 1 ∈ Nat.smoothNumbers (N + 1) := by
    intro y hy0 hy1
    obtain ⟨s, hs, hp⟩ := hmain y hy0 hy1
    refine ⟨s, hs, Nat.mem_smoothNumbers_of_dvd hp ?_⟩
    have := Finset.dvd_prod_of_mem (fun j ↦ y + 2 ^ m * s + (j + 1))
      (Finset.mem_range.mpr (show 0 < k by omega))
    simpa using this
  have hc := count_le (2 ^ m) N hA0 (by omega) hres
  have hb := Nat.smoothNumbersUpTo_card_le (2 ^ m * N) (N + 1)
  rw [Nat.primesBelow_card_eq_primeCounting'] at hb
  have hpi := pi_le N (by omega)
  have hsq : Nat.sqrt (2 ^ m * N) ≤ 2 ^ ((m + k + 1) / 2) := by
    rw [hN, ← pow_add]; exact sqrt_pow_le _ _ (by omega)
  have hle : 2 ^ Nat.primeCounting' (N + 1) * Nat.sqrt (2 ^ m * N) ≤ 2 ^ (m - 1) := by
    calc 2 ^ Nat.primeCounting' (N + 1) * Nat.sqrt (2 ^ m * N)
        ≤ 2 ^ (N / 2 + 1) * 2 ^ ((m + k + 1) / 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hpi) hsq
      _ = 2 ^ (N / 2 + 1 + (m + k + 1) / 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm2' : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : 2 ≤ 2 ^ (m - 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ m - 1 by omega)
    simpa using this
  have h2 : 2 ^ m - 1 ≤ 2 ^ (m - 1) := hc.trans (hb.trans hle)
  rw [hm2'] at h2
  generalize 2 ^ (m - 1) = P at h2 h1
  omega

end OMA.P_mo_103885

theorem OMA.solution : type_of% @OMA.S_mo_103885.main := OMA.P_mo_103885.disproof_body
