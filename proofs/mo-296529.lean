import OMAStatements.S_mo_296529
import Mathlib

open OMA.S_mo_296529

theorem OMA.sq296529 (a : ℕ → ZMod 2) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.mk a) ^ 2) = if n % 2 = 0 then a (n / 2) else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal n) (fun p => p.1 = p.2)]
  have h2 : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => ¬ p.1 = p.2), a p.1 * a p.2 = 0 := by
    apply Finset.sum_involution (fun p _ => p.swap)
    · intro p hp
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm (a p.2)]
      exact CharTwo.add_self_eq_zero _
    · intro p hp _ h
      rw [Finset.mem_filter] at hp
      apply hp.2
      have h1 := congrArg Prod.fst h
      simpa using h1.symm
    · intro p hp
      exact Prod.swap_swap p
    · intro p hp
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      refine ⟨?_, ?_⟩
      · show p.2 + p.1 = n
        omega
      · show ¬ p.2 = p.1
        exact fun h => hp.2 h.symm
  rw [h2, add_zero]
  by_cases hn : n % 2 = 0
  · rw [if_pos hn, Finset.sum_eq_single (n / 2, n / 2)]
    · show a (n / 2) * a (n / 2) = a (n / 2)
      generalize a (n / 2) = x
      revert x
      decide
    · intro p hp hne
      exfalso
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨h1, h2⟩ := hp
      apply hne
      apply Prod.ext
      · show p.1 = n / 2
        omega
      · show p.2 = n / 2
        omega
    · intro h
      exfalso
      apply h
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by show n / 2 + n / 2 = n; omega, rfl⟩
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro p hp
    exfalso
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨h1, h2⟩ := hp
    omega

theorem OMA.sqmk296529 (a : ℕ → ZMod 2) :
    (PowerSeries.mk a) ^ 2 = PowerSeries.mk (fun n => if n % 2 = 0 then a (n / 2) else 0) := by
  ext n
  rw [OMA.sq296529, PowerSeries.coeff_mk]

theorem OMA.B296529 (b : ℕ) : b ∈ B ↔ b % 4 ≤ 1 ∧ b / 4 ∈ B := by
  unfold B
  show (∀ d ∈ Nat.digits 4 b, d ≤ 1) ↔ b % 4 ≤ 1 ∧ ∀ d ∈ Nat.digits 4 (b / 4), d ≤ 1
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [Nat.digits_def' (by norm_num) hb]
    simp

theorem OMA.odd296529 (n : ℕ) (hn : n % 2 = 1) : n ∈ S ↔ n % 4 = 1 ∧ n / 4 ∈ B := by
  constructor
  · rintro (h0 | ⟨a, b, hb, h⟩)
    · omega
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · rw [pow_zero, one_mul] at h
        have h4 : n / 4 = b := by omega
        rw [h4]
        exact ⟨by omega, hb⟩
      · exfalso
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        have h2 : n = 2 * (2 ^ a' * (1 + 4 * b)) := by
          rw [h, pow_succ]
          ring
        generalize 2 ^ a' * (1 + 4 * b) = t at h2
        omega
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨0, n / 4, h2, by rw [pow_zero, one_mul]; omega⟩

theorem OMA.even296529 (n : ℕ) (hn : n % 2 = 0) : n ∈ S ↔ n / 2 ∈ S := by
  constructor
  · rintro (h0 | ⟨a, b, hb, h⟩)
    · exact Or.inl (by omega)
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · exfalso
        rw [pow_zero, one_mul] at h
        omega
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        refine Or.inr ⟨a', b, hb, ?_⟩
        have h2 : n = 2 * (2 ^ a' * (1 + 4 * b)) := by
          rw [h, pow_succ]
          ring
        rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]
  · rintro (h0 | ⟨a, b, hb, h⟩)
    · exact Or.inl (by omega)
    · refine Or.inr ⟨a + 1, b, hb, ?_⟩
      have h2 : n = 2 * (n / 2) := by omega
      rw [h2, h, pow_succ]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_296529.main := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ZMod 2,
      ∀ m, r m = if m % 4 = 1 ∧ m / 4 ∈ B then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hJ : J = PowerSeries.mk (fun n => if n ∈ S then (1 : ZMod 2) else 0) := by
    unfold J
    rfl
  have hR : J + J ^ 2 = PowerSeries.mk r := by
    rw [hJ, OMA.sqmk296529]
    ext n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hr]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [if_pos hn]
      have h4 : ¬ (n % 4 = 1 ∧ n / 4 ∈ B) := by
        rintro ⟨h, -⟩
        omega
      rw [if_neg h4]
      by_cases h : n ∈ S
      · rw [if_pos h, if_pos ((OMA.even296529 n hn).1 h)]
        decide
      · rw [if_neg h, if_neg (fun h' => h ((OMA.even296529 n hn).2 h'))]
        simp
    · rw [if_neg (show ¬ n % 2 = 0 by omega), add_zero]
      by_cases h : n ∈ S
      · rw [if_pos h, if_pos ((OMA.odd296529 n hn).1 h)]
      · rw [if_neg h, if_neg (fun h' => h ((OMA.odd296529 n hn).2 h'))]
  have h4 : (PowerSeries.mk r) ^ 4
      = PowerSeries.mk (fun n => if n % 4 = 0 then r (n / 4) else 0) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, OMA.sqmk296529, OMA.sqmk296529]
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases h1 : n % 4 = 0
    · rw [if_pos h1, if_pos (by omega), if_pos (by omega)]
      congr 1
      omega
    · rw [if_neg h1]
      by_cases h2 : n % 2 = 0
      · rw [if_pos h2, if_neg (by omega)]
      · rw [if_neg h2]
  have hkey : (PowerSeries.mk r) ^ 3 * (1 + PowerSeries.X ^ 4) * PowerSeries.mk r
      = PowerSeries.X ^ 3 * PowerSeries.mk r := by
    have e : (PowerSeries.mk r) ^ 3 * (1 + PowerSeries.X ^ 4) * PowerSeries.mk r
        = (PowerSeries.mk r) ^ 4 + (PowerSeries.mk r) ^ 4 * PowerSeries.X ^ 4 := by ring
    rw [e, h4]
    ext n
    rw [map_add, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases h1 : n % 4 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
      rw [if_pos h1, Nat.mul_div_cancel_left k (by norm_num)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [hr]
      · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        have e1 : (4 * k - 4) / 4 = k - 1 := by omega
        have e2 : (4 * k - 3) / 4 = k - 1 := by omega
        have e3 : (4 * k - 3) % 4 = 1 := by omega
        rw [e1, hr, hr, hr, e2, OMA.B296529 (k - 1)]
        have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hk4 with h | h | h | h
        · have e5 : (k - 1) % 4 = 3 := by omega
          simp [h, e3, e5]
        · have e5 : (k - 1) % 4 = 0 := by omega
          have e4 : (k - 1) / 4 = k / 4 := by omega
          simp [h, e3, e5, e4]
        · have e5 : (k - 1) % 4 = 1 := by omega
          simp [h, e3, e5]
        · have e5 : (k - 1) % 4 = 2 := by omega
          simp [h, e3, e5]
    · rw [if_neg h1]
      have hz : (if 4 ≤ n then (if (n - 4) % 4 = 0 then r ((n - 4) / 4) else 0) else 0) = 0 := by
        by_cases h2 : 4 ≤ n
        · rw [if_pos h2, if_neg (by omega)]
        · rw [if_neg h2]
      rw [hz, add_zero]
      by_cases h3 : 3 ≤ n
      · rw [if_pos h3, hr, if_neg]
        rintro ⟨h5, -⟩
        omega
      · rw [if_neg h3]
  have hne : PowerSeries.mk r ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff 1) h0
    rw [PowerSeries.coeff_mk, hr] at h1
    have hB0 : (1 : ℕ) / 4 ∈ B := by
      unfold B
      simp
    rw [if_pos ⟨by norm_num, hB0⟩] at h1
    simp at h1
  rw [hR]
  exact mul_right_cancel₀ hne hkey
