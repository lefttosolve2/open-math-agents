import OMAStatements.S_mo_296529
import Mathlib
open OMA.S_mo_296529
namespace OMAAux_S_mo_296529
open PowerSeries
open scoped Classical
open Classical in
theorem main_aux : (J + J ^ 2) ^ 3 * (1 + PowerSeries.X ^ 4) = PowerSeries.X ^ 3  := by
  set S := OMA.S_mo_296529.S with hSdef
  set B := OMA.S_mo_296529.B with hBdef
  have hB : ∀ b : ℕ, b ∈ B ↔ b % 4 ≤ 1 ∧ b / 4 ∈ B := by
    intro b
    change (∀ d ∈ Nat.digits 4 b, d ≤ 1) ↔ b % 4 ≤ 1 ∧ ∀ d ∈ Nat.digits 4 (b / 4), d ≤ 1
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h
      simp
    · rw [Nat.digits_def' (by norm_num : 1 < 4) h, List.forall_mem_cons]
  have hS : ∀ n : ℕ, 0 < n → (n ∈ S ↔ (n % 4 = 1 ∧ n / 4 ∈ B) ∨ (2 ∣ n ∧ n / 2 ∈ S)) := by
    intro n hn
    constructor
    · rintro (h | ⟨a, b, hb, h⟩)
      · omega
      · cases a with
        | zero =>
          left
          rw [pow_zero, one_mul] at h
          have e1 : n % 4 = 1 := by omega
          have e2 : n / 4 = b := by omega
          exact ⟨e1, e2 ▸ hb⟩
        | succ a =>
          right
          have e : n = 2 * (2 ^ a * (1 + 4 * b)) := by rw [h, pow_succ]; ring
          have e2 : n / 2 = 2 ^ a * (1 + 4 * b) := by omega
          exact ⟨⟨_, e⟩, Or.inr ⟨a, b, hb, e2⟩⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine Or.inr ⟨0, n / 4, h2, ?_⟩
        rw [pow_zero, one_mul]
        omega
      · rcases h2 with h | ⟨a, b, hb, h⟩
        · omega
        · refine Or.inr ⟨a + 1, b, hb, ?_⟩
          have e : n = 2 * (n / 2) := by omega
          rw [e, h, pow_succ]
          ring
  have sq2 : ∀ f : PowerSeries (ZMod 2), f ^ 2 = PowerSeries.expand 2 two_ne_zero f := by
    intro f
    have h := MvPowerSeries.map_frobenius_expand (p := 2) two_ne_zero (f := f)
    rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
    exact h.symm
  have csq : ∀ (f : PowerSeries (ZMod 2)) (n : ℕ),
      coeff n (f ^ 2) = if 2 ∣ n then coeff (n / 2) f else 0 := by
    intro f n
    rw [sq2, PowerSeries.coeff_expand]
  set F : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if n ∈ B then 1 else 0 with hF
  have cF : ∀ n, coeff n F = if n ∈ B then 1 else 0 := fun n => by rw [hF, coeff_mk]
  have cF4 : ∀ n, coeff n (F ^ 4) = if n % 4 = 0 ∧ n / 4 ∈ B then 1 else 0 := by
    intro n
    rw [show F ^ 4 = (F ^ 2) ^ 2 by rw [← pow_mul], csq]
    by_cases h2 : 2 ∣ n
    · rw [if_pos h2, csq]
      by_cases h4 : 2 ∣ n / 2
      · have e1 : n % 4 = 0 := by omega
        have e2 : n / 2 / 2 = n / 4 := by omega
        rw [if_pos h4, cF, e2]
        simp only [e1, true_and]
      · have e1 : ¬ n % 4 = 0 := by omega
        rw [if_neg h4, if_neg fun h => e1 h.1]
    · have e1 : ¬ n % 4 = 0 := by omega
      rw [if_neg h2, if_neg fun h => e1 h.1]
  have eqF : F = (1 + X) * F ^ 4 := by
    ext n
    rw [add_mul, one_mul, map_add]
    cases n with
    | zero =>
      have h0 : (0 : ℕ) ∈ B := by
        change ∀ d ∈ Nat.digits 4 0, d ≤ 1
        simp
      rw [coeff_zero_X_mul, add_zero, cF, cF4, if_pos h0, if_pos ⟨rfl, h0⟩]
    | succ m =>
      rw [coeff_succ_X_mul, cF, cF4, cF4]
      have h := hB (m + 1)
      by_cases h0 : (m + 1) % 4 = 0
      · have e : ¬ m % 4 = 0 := by omega
        have : (m + 1 ∈ B) ↔ ((m + 1) % 4 = 0 ∧ (m + 1) / 4 ∈ B) := by
          rw [h]
          constructor
          · exact fun h' => ⟨h0, h'.2⟩
          · exact fun h' => ⟨by omega, h'.2⟩
        rw [if_neg (fun h' : m % 4 = 0 ∧ m / 4 ∈ B => e h'.1), add_zero]
        simp only [this]
      · rw [if_neg (fun h' : (m + 1) % 4 = 0 ∧ (m + 1) / 4 ∈ B => h0 h'.1), zero_add]
        have : (m + 1 ∈ B) ↔ (m % 4 = 0 ∧ m / 4 ∈ B) := by
          rw [h]
          constructor
          · intro h'
            have e1 : m % 4 = 0 := by omega
            have e2 : (m + 1) / 4 = m / 4 := by omega
            exact ⟨e1, e2 ▸ h'.2⟩
          · intro h'
            have e1 : (m + 1) % 4 ≤ 1 := by omega
            have e2 : (m + 1) / 4 = m / 4 := by omega
            exact ⟨e1, e2.symm ▸ h'.2⟩
        simp only [this]
  have eqG : OMA.S_mo_296529.J + OMA.S_mo_296529.J ^ 2 = X * F ^ 4 := by
    have cJ : ∀ n, coeff n OMA.S_mo_296529.J = if n ∈ S then 1 else 0 := by
      intro n
      unfold OMA.S_mo_296529.J
      rw [coeff_mk]
    have two : ∀ z : ZMod 2, z + z = 0 := by decide
    ext n
    rw [map_add, csq, cJ, cJ]
    cases n with
    | zero =>
      have h0 : (0 : ℕ) ∈ S := Or.inl rfl
      rw [coeff_zero_X_mul, if_pos (dvd_zero 2), Nat.zero_div, if_pos h0]
      exact two 1
    | succ m =>
      rw [coeff_succ_X_mul, cF4]
      have h := hS (m + 1) (Nat.succ_pos _)
      by_cases hev : 2 ∣ m + 1
      · have e : ¬ m % 4 = 0 := by omega
        have e' : ¬ (m + 1) % 4 = 1 := by omega
        have : (m + 1 ∈ S) ↔ (m + 1) / 2 ∈ S := by
          rw [h]
          constructor
          · rintro (h' | h')
            · exact absurd h'.1 e'
            · exact h'.2
          · exact fun h' => Or.inr ⟨hev, h'⟩
        rw [if_pos hev, if_neg (fun h' : m % 4 = 0 ∧ m / 4 ∈ B => e h'.1)]
        simp only [this]
        exact two _
      · rw [if_neg hev, add_zero]
        have : (m + 1 ∈ S) ↔ (m % 4 = 0 ∧ m / 4 ∈ B) := by
          rw [h]
          constructor
          · rintro (h' | h')
            · have e1 : m % 4 = 0 := by omega
              have e2 : (m + 1) / 4 = m / 4 := by omega
              exact ⟨e1, e2 ▸ h'.2⟩
            · exact absurd h'.1 hev
          · intro h'
            have e1 : (m + 1) % 4 = 1 := by omega
            have e2 : (m + 1) / 4 = m / 4 := by omega
            exact Or.inl ⟨e1, e2.symm ▸ h'.2⟩
        simp only [this]
  have hF0 : F ≠ 0 := by
    intro h
    have h0 : (0 : ℕ) ∈ B := by
      change ∀ d ∈ Nat.digits 4 0, d ≤ 1
      simp
    have := cF 0
    rw [h, map_zero, if_pos h0] at this
    exact zero_ne_one this
  have inv : (1 + X) * F ^ 3 = 1 := by
    apply mul_left_cancel₀ hF0
    rw [mul_one]
    calc F * ((1 + X) * F ^ 3) = (1 + X) * F ^ 4 := by ring
      _ = F := eqF.symm
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    have := congrArg (C (R := ZMod 2)) this
    simpa [map_ofNat] using this
  have h4 : (1 + X ^ 4 : PowerSeries (ZMod 2)) = (1 + X) ^ 4 := by
    linear_combination (-(2 * X + 3 * X ^ 2 + 2 * X ^ 3)) * h2
  rw [eqG, h4]
  calc (X * F ^ 4) ^ 3 * (1 + X) ^ 4 = X ^ 3 * ((1 + X) * F ^ 3) ^ 4 := by ring
    _ = X ^ 3 := by rw [inv, one_pow, mul_one]
end OMAAux_S_mo_296529

theorem OMA.solution : type_of% @OMA.S_mo_296529.main := by exact @OMAAux_S_mo_296529.main_aux
