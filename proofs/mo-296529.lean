import OMAStatements.S_mo_296529
import Mathlib

namespace OMA.Aux296529

open Classical
open OMA.S_mo_296529

lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by
  revert x; decide

lemma coeff_sq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) = if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0 := by
  have h : PowerSeries.map (frobenius (ZMod 2) 2) (PowerSeries.expand 2 two_ne_zero f) = f ^ 2 :=
    MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 two_ne_zero (f := f)
  rw [← h, PowerSeries.coeff_map, PowerSeries.coeff_expand]
  split_ifs
  · rw [frobenius_def, zmod2_sq]
  · simp

lemma coeff_pow4 (f : PowerSeries (ZMod 2)) (m r : ℕ) (hr : r < 4) :
    PowerSeries.coeff (4 * m + r) (f ^ 4) = if r = 0 then PowerSeries.coeff m f else 0 := by
  have e : f ^ 4 = (f ^ 2) ^ 2 := by ring
  rw [e, coeff_sq]
  by_cases h2 : 2 ∣ 4 * m + r
  · rw [if_pos h2, coeff_sq]
    by_cases h4 : 2 ∣ (4 * m + r) / 2
    · have hr0 : r = 0 := by omega
      subst hr0
      have e2 : (4 * m + 0) / 2 / 2 = m := by omega
      rw [if_pos h4, if_pos rfl, e2]
    · have hr0 : r ≠ 0 := by omega
      rw [if_neg h4, if_neg hr0]
  · have hr0 : r ≠ 0 := by omega
    rw [if_neg h2, if_neg hr0]

lemma coeff_X_pow4 (f : PowerSeries (ZMod 2)) (m r : ℕ) (hr : r < 4) :
    PowerSeries.coeff (4 * m + r) (PowerSeries.X * f ^ 4) =
      if r = 1 then PowerSeries.coeff m f else 0 := by
  rcases r with _ | r
  · rcases m with _ | m
    · simp
    · have e : 4 * (m + 1) + 0 = (4 * m + 3) + 1 := by ring
      rw [e, PowerSeries.coeff_succ_X_mul, coeff_pow4 f m 3 (by norm_num)]
      simp
  · have e : 4 * m + (r + 1) = (4 * m + r) + 1 := by ring
    rw [e, PowerSeries.coeff_succ_X_mul, coeff_pow4 f m r (by omega)]
    simp

lemma zero_mem_B : (0 : ℕ) ∈ B := by
  intro d hd
  simp at hd

lemma mem_B_iff (m r : ℕ) (hr : r < 4) : 4 * m + r ∈ B ↔ r ≤ 1 ∧ m ∈ B := by
  by_cases h0 : r ≠ 0 ∨ m ≠ 0
  · have hd : Nat.digits 4 (4 * m + r) = r :: Nat.digits 4 m := by
      rw [add_comm]
      exact Nat.digits_add 4 (by norm_num) r m hr h0
    simp only [B, Set.mem_ofPred_eq, hd, List.mem_cons, forall_eq_or_imp]
  · rw [not_or, not_not, not_not] at h0
    obtain ⟨rfl, rfl⟩ := h0
    simp [zero_mem_B]

lemma S_even (m : ℕ) : 2 * m ∈ S ↔ m ∈ S := by
  constructor
  · rintro (h | ⟨a, b, hb, h⟩)
    · exact Or.inl (by omega)
    · rcases a with _ | a
      · rw [pow_zero, one_mul] at h
        omega
      · have e : 2 ^ (a + 1) * (1 + 4 * b) = 2 * (2 ^ a * (1 + 4 * b)) := by ring
        rw [e] at h
        exact Or.inr ⟨a, b, hb, by omega⟩
  · rintro (h | ⟨a, b, hb, h⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨a + 1, b, hb, by rw [h]; ring⟩

lemma S_one (k : ℕ) : 4 * k + 1 ∈ S ↔ k ∈ B := by
  constructor
  · rintro (h | ⟨a, b, hb, h⟩)
    · omega
    · rcases a with _ | a
      · rw [pow_zero, one_mul] at h
        have hk : k = b := by omega
        rw [hk]
        exact hb
      · have e : 2 ^ (a + 1) * (1 + 4 * b) = 2 * (2 ^ a * (1 + 4 * b)) := by ring
        rw [e] at h
        omega
  · intro hk
    exact Or.inr ⟨0, k, hk, by ring⟩

lemma S_three (k : ℕ) : 4 * k + 3 ∉ S := by
  rintro (h | ⟨a, b, hb, h⟩)
  · omega
  · rcases a with _ | a
    · rw [pow_zero, one_mul] at h
      omega
    · have e : 2 ^ (a + 1) * (1 + 4 * b) = 2 * (2 ^ a * (1 + 4 * b)) := by ring
      rw [e] at h
      omega

lemma stepA (P : PowerSeries (ZMod 2))
    (hP : ∀ n, PowerSeries.coeff n P = if n ∈ B then 1 else 0) :
    P = (1 + PowerSeries.X) * P ^ 4 := by
  ext n
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ n = 4 * m + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [add_mul, one_mul, map_add, coeff_pow4 P m r hr, coeff_X_pow4 P m r hr, hP, hP]
  have h := mem_B_iff m r hr
  interval_cases r <;> simp_all

lemma stepP (P : PowerSeries (ZMod 2))
    (hP : ∀ n, PowerSeries.coeff n P = if n ∈ B then 1 else 0) :
    P ^ 3 * (1 + PowerSeries.X) = 1 := by
  have hA := stepA P hP
  have hne : P ≠ 0 := by
    intro h0
    have h := hP 0
    rw [h0, if_pos zero_mem_B] at h
    simp at h
  apply mul_left_cancel₀ hne
  calc P * (P ^ 3 * (1 + PowerSeries.X)) = (1 + PowerSeries.X) * P ^ 4 := by ring
    _ = P := hA.symm
    _ = P * 1 := by ring

lemma stepB (P : PowerSeries (ZMod 2))
    (hP : ∀ n, PowerSeries.coeff n P = if n ∈ B then 1 else 0) :
    J + J ^ 2 = PowerSeries.X * P ^ 4 := by
  have hJ : ∀ n, PowerSeries.coeff n J = if n ∈ S then 1 else 0 := fun n => by
    rw [J, PowerSeries.coeff_mk]
  ext n
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ n = 4 * m + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [map_add, coeff_sq, coeff_X_pow4 P m r hr, hJ, hJ, hP]
  interval_cases r
  · have e1 : (4 * m + 0) / 2 = 2 * m := by omega
    have e2 : 4 * m + 0 = 2 * (2 * m) := by omega
    have d : 2 ∣ 4 * m + 0 := by omega
    have h1 : 4 * m + 0 ∈ S ↔ 2 * m ∈ S := by
      rw [e2]
      exact S_even _
    rw [if_pos d, e1, if_neg (show ¬ (0 : ℕ) = 1 by norm_num)]
    by_cases hm : 2 * m ∈ S
    · rw [if_pos hm, if_pos (h1.mpr hm)]
      decide
    · rw [if_neg hm, if_neg (fun h => hm (h1.mp h))]
      simp
  · have d : ¬ 2 ∣ 4 * m + 1 := by omega
    rw [if_neg d, if_pos rfl, add_zero]
    by_cases hm : m ∈ B
    · rw [if_pos hm, if_pos ((S_one m).mpr hm)]
    · rw [if_neg hm, if_neg (fun h => hm ((S_one m).mp h))]
  · have e1 : (4 * m + 2) / 2 = 2 * m + 1 := by omega
    have e2 : 4 * m + 2 = 2 * (2 * m + 1) := by omega
    have d : 2 ∣ 4 * m + 2 := by omega
    have h1 : 4 * m + 2 ∈ S ↔ 2 * m + 1 ∈ S := by
      rw [e2]
      exact S_even _
    rw [if_pos d, e1, if_neg (show ¬ (2 : ℕ) = 1 by norm_num)]
    by_cases hm : 2 * m + 1 ∈ S
    · rw [if_pos hm, if_pos (h1.mpr hm)]
      decide
    · rw [if_neg hm, if_neg (fun h => hm (h1.mp h))]
      simp
  · have d : ¬ 2 ∣ 4 * m + 3 := by omega
    rw [if_neg d, if_neg (S_three m), if_neg (show ¬ (3 : ℕ) = 1 by norm_num)]
    simp

lemma final (P : PowerSeries (ZMod 2))
    (hP : ∀ n, PowerSeries.coeff n P = if n ∈ B then 1 else 0) :
    (J + J ^ 2) ^ 3 * (1 + PowerSeries.X ^ 4) = PowerSeries.X ^ 3 := by
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
    have h : (2 : ZMod 2) = 0 := by decide
    have h' := congrArg (PowerSeries.C (R := ZMod 2)) h
    simpa only [map_ofNat, map_zero] using h'
  have h4 : (1 + PowerSeries.X : PowerSeries (ZMod 2)) ^ 4 = 1 + PowerSeries.X ^ 4 := by
    linear_combination
      (2 * PowerSeries.X + 3 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) * h2
  rw [stepB P hP, ← h4]
  calc (PowerSeries.X * P ^ 4) ^ 3 * (1 + PowerSeries.X) ^ 4
      = PowerSeries.X ^ 3 * (P ^ 3 * (1 + PowerSeries.X)) ^ 4 := by ring
    _ = PowerSeries.X ^ 3 := by rw [stepP P hP]; ring

lemma final' : (J + J ^ 2) ^ 3 * (1 + PowerSeries.X ^ 4) = PowerSeries.X ^ 3 :=
  final (PowerSeries.mk fun n => if n ∈ B then 1 else 0) (fun n => PowerSeries.coeff_mk _ _)

end OMA.Aux296529

theorem OMA.solution : type_of% @OMA.S_mo_296529.main := by
  exact OMA.Aux296529.final'
