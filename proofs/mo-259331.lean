import OMAStatements.S_mo_259331
import Mathlib

/-!
With rho = c/(2n) and delta = (1-rho) rho^n, the potential 1 - rho^k contracts by 1 - delta under
the kernel: for 1 <= k the drift down (at least 2 rho) beats the drift up (at most rho). The
survival bound follows by induction on t, since the kernel is a nonnegative combination, and the
truncated mean bound by summing the geometric tail.
-/

open OMA.S_mo_259331 in
theorem OMA.solution : type_of% @OMA.S_mo_259331.main := by
  intro n c hn hc0 hc1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r n c := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = delta n c := ⟨_, rfl⟩
  have hδ : δ = (1 - ρ) * ρ ^ n := by rw [hδdef, hρ]; rfl
  have hpot : ∀ k, potential n c k = 1 - ρ ^ k := by intro k; rw [hρ]; rfl
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := hnpos.ne'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2n0 : (2:ℝ) * n ≠ 0 := (by linarith : (0:ℝ) < 2 * n).ne'
  have hkey : 2 * ρ * n = c := by
    rw [hρ]
    calc 2 * r n c * n = c / (2 * n) * (2 * n) := by unfold r; ring
      _ = c := div_mul_cancel₀ c h2n0
  have hρpos : 0 < ρ := by
    rw [hρ]; unfold r; exact div_pos hc0 (by linarith)
  have hρc : 2 * ρ ≤ c := by
    nlinarith [mul_le_mul_of_nonneg_left hn1 (by linarith : (0:ℝ) ≤ 2 * ρ)]
  have hρ1 : ρ < 1 := by linarith
  have hρle : ρ ≤ c := by linarith
  have hpow0 : ∀ k : ℕ, 0 ≤ ρ ^ k := fun k => pow_nonneg hρpos.le k
  have hpow1 : ∀ k : ℕ, ρ ^ k ≤ 1 := fun _ => pow_le_one₀ hρpos.le hρ1.le
  have hpowle : ∀ k ≤ n, ρ ^ n ≤ ρ ^ k := fun _ hk => pow_le_pow_of_le_one hρpos.le hρ1.le hk
  have hδpos : 0 < δ := by rw [hδ]; exact mul_pos (by linarith) (pow_pos hρpos n)
  have hδlt : δ < 1 := by
    rw [hδ]; nlinarith [hpow1 n, hpow0 n, mul_pos hρpos (pow_pos hρpos n)]
  have hcoef : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      0 ≤ up n c k ∧ up n c k ≤ 1 ∧ 0 ≤ 1 - up n c k - down n c k ∧ 2 * ρ ≤ down n c k := by
    intro k hk1 hkn
    have hk1' : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have hx : (k:ℝ) / n * n = k := div_mul_cancel₀ _ hn0
    have hx0 : 0 ≤ (k:ℝ) / n := by positivity
    have hx1 : (k:ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; exact hkn'
    have hu : up n c k = (1 - (k:ℝ) / n) * (1 - c) := rfl
    have hd : down n c k = c * ((k:ℝ) / n) := mul_div_assoc _ _ _
    have h2n : 2 * ρ * n ≤ c * ((k:ℝ) / n) * n := by
      rw [hkey, mul_assoc, hx]
      nlinarith [mul_le_mul_of_nonneg_left hk1' hc0.le]
    rw [hu, hd]
    refine ⟨mul_nonneg (by linarith) (by linarith), ?_, ?_, le_of_mul_le_mul_right h2n hnpos⟩
    · nlinarith [mul_nonneg hx0 (by linarith : (0:ℝ) ≤ 1 - c)]
    · nlinarith [mul_nonneg hc0.le (by linarith : (0:ℝ) ≤ 1 - (k:ℝ) / n),
        mul_nonneg hx0 (by linarith : (0:ℝ) ≤ 1 - c)]
  have h2 : ∀ k ≤ n, kernel n c (potential n c) k ≤ (1 - δ) * potential n c k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [kernel, hpot]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨_, hu1, _, hd2⟩ := hcoef (j + 1) (by omega) hk
    unfold kernel
    rw [if_neg (by omega : j + 1 ≠ 0), Nat.add_sub_cancel, hpot, hpot, hpot]
    rcases Nat.lt_or_ge (j + 1) n with hlt | hge
    · rw [min_eq_left (by omega : j + 1 + 1 ≤ n), pow_succ ρ (j + 1), pow_succ ρ j]
      have h1 : ρ ≤ down n c (j + 1) - up n c (j + 1) * ρ := by
        nlinarith [mul_le_mul_of_nonneg_right hu1 hρpos.le]
      have h3 : ρ ^ j * (1 - ρ) * ρ ≤ ρ ^ j * (1 - ρ) * (down n c (j + 1) - up n c (j + 1) * ρ) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (hpow0 j) (by linarith))
      have h4 : δ ≤ (1 - ρ) * (ρ ^ j * ρ) := by
        rw [hδ, ← pow_succ ρ j]
        exact mul_le_mul_of_nonneg_left (hpowle (j + 1) hk) (by linarith)
      have h5 : 0 ≤ δ * (ρ ^ j * ρ) := mul_nonneg hδpos.le (mul_nonneg (hpow0 j) hρpos.le)
      nlinarith [h3, h4, h5]
    · have hjn : j + 1 = n := by omega
      subst hjn
      rw [min_eq_right (by omega : j + 1 ≤ j + 1 + 1)]
      have hu : up (j + 1) c (j + 1) = 0 := by
        unfold up; rw [div_self hn0, sub_self, zero_mul]
      have hd : down (j + 1) c (j + 1) = c := by
        unfold down; rw [mul_div_assoc, div_self hn0, mul_one]
      rw [hu, hd, pow_succ ρ j]
      have hδ' : δ = (1 - ρ) * (ρ ^ j * ρ) := by rw [hδ, pow_succ]
      have h1 : ρ * (ρ ^ j * (1 - ρ)) ≤ c * (ρ ^ j * (1 - ρ)) :=
        mul_le_mul_of_nonneg_right hρle (mul_nonneg (hpow0 j) (by linarith))
      have h5 : 0 ≤ δ * (ρ ^ j * ρ) := mul_nonneg hδpos.le (mul_nonneg (hpow0 j) hρpos.le)
      nlinarith [h1, h5, hδ']
  have h3 : ∀ t k, k ≤ n → (1 - ρ) * survival n c t k ≤ (1 - ρ ^ k) * (1 - δ) ^ t := by
    intro t
    induction t with
    | zero =>
      intro k _
      show (1 - ρ) * (if k = 0 then (0:ℝ) else 1) ≤ (1 - ρ ^ k) * (1 - δ) ^ 0
      split_ifs with h0
      · subst h0; simp
      · rw [pow_zero, mul_one, mul_one]
        linarith [pow_le_of_le_one hρpos.le hρ1.le h0]
    | succ t ih =>
      intro k hk
      show (1 - ρ) * kernel n c (survival n c t) k ≤ (1 - ρ ^ k) * (1 - δ) ^ (t + 1)
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [kernel]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨hu0, _, hw0, hd2⟩ := hcoef (j + 1) (by omega) hk
      have hK := h2 (j + 1) hk
      unfold kernel at hK ⊢
      rw [if_neg (by omega : j + 1 ≠ 0)] at hK ⊢
      rw [hpot, hpot, hpot] at hK
      have hE : 0 ≤ (1 - δ) ^ t := pow_nonneg (by linarith) t
      have hd0 : 0 ≤ down n c (j + 1) := by linarith
      have a1 := mul_le_mul_of_nonneg_left (ih (min (j + 1 + 1) n) (min_le_right _ _)) hu0
      have a2 := mul_le_mul_of_nonneg_left (ih (j + 1 - 1) (by omega)) hd0
      have a3 := mul_le_mul_of_nonneg_left (ih (j + 1) hk) hw0
      have a4 := mul_le_mul_of_nonneg_left hK hE
      rw [pow_succ (1 - δ) t]
      nlinarith [a1, a2, a3, a4]
  have h4 : ∀ T k, k ≤ n → δ * (1 - ρ) * (∑ t ∈ Finset.range T, survival n c t k) ≤
      (1 - ρ ^ k) * (1 - (1 - δ) ^ T) := by
    intro T k hk
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, pow_succ (1 - δ) T]
      have := mul_le_mul_of_nonneg_left (h3 T k hk) hδpos.le
      nlinarith [ih, this]
  rw [← hδdef, ← hρ]
  refine ⟨hδpos, hδlt, h2, ?_, ?_⟩
  · intro t k hk
    rw [hpot]
    exact h3 t k hk
  · intro T k hk
    rw [hpot]
    have hE : 0 ≤ (1 - δ) ^ T := pow_nonneg (by linarith) T
    nlinarith [h4 T k hk, mul_nonneg (sub_nonneg.mpr (hpow1 k)) hE]
