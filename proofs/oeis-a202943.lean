import OMAStatements.S_oeis_a202943
import Mathlib

open OMA.S_oeis_a202943 PowerSeries

namespace P202943

abbrev R2 := ZMod 2

private theorem frob (F : PowerSeries R2) (k : ℕ) :
    expand (2^k) (by positivity) F = F ^ (2^k) := by
  have h : iterateFrobenius R2 2 k = RingHom.id _ := by
    ext x
    simp [iterateFrobenius_def, R2]
  simpa [expand, h, MvPowerSeries.map_id] using
    (MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) F k)

theorem mdb_succ (n : ℕ) : IsMoserDeBruijn n ↔ (n % 4 = 0 ∨ n % 4 = 1) ∧ IsMoserDeBruijn (n / 4) := by
  unfold IsMoserDeBruijn
  constructor
  · intro h
    refine ⟨by have := h 0; simp at this; omega, fun k => ?_⟩
    have := h (k + 1)
    rwa [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by ring, pow_add, ← Nat.div_div_eq_div_mul] at this
  · rintro ⟨h0, h⟩ k
    rcases k with _ | k
    · simp; omega
    · rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by ring, pow_add, ← Nat.div_div_eq_div_mul]; exact h k

open Classical in
noncomputable def M : PowerSeries R2 := mk fun n => if IsMoserDeBruijn n then 1 else 0

theorem M0 : constantCoeff M = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp only [M, coeff_mk]
  rw [if_pos]
  intro k; simp

theorem M_eq : M = (1 + X) * expand 4 (by norm_num) M := by
  ext n
  rw [add_mul, one_mul, map_add]
  rcases n with _ | n
  · simp only [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, add_zero,
      constantCoeff_expand, M0]
  · rw [coeff_succ_X_mul, coeff_expand, coeff_expand]
    simp only [M, coeff_mk]
    rw [mdb_succ (n + 1)]
    by_cases hn : 4 ∣ n + 1
    · rw [if_pos hn, if_neg (by omega : ¬ 4 ∣ n), add_zero]
      congr 1
      apply propext
      exact and_iff_right (Or.inl (by omega))
    by_cases hm : 4 ∣ n
    · rw [if_neg hn, if_pos hm, zero_add, show n/4 = (n+1)/4 by omega]
      congr 1
      apply propext
      exact and_iff_right (Or.inr (by omega))
    · rw [if_neg hn, if_neg hm, zero_add, if_neg (by omega)]

private theorem inverse : (1 + X) * M ^ 3 = 1 := by
  have hn : M ≠ 0 := fun h => by simpa [h] using M0
  apply mul_right_cancel₀ hn
  calc
    (1 + X) * M ^ 3 * M = (1 + X) * M ^ 4 := by ring
    _ = M := by rw [← show expand 4 (by decide) M = M^4 from frob M 2]; exact M_eq.symm
    _ = 1 * M := (one_mul M).symm

end P202943

open P202943

theorem OMA.solution : type_of% @OMA.S_oeis_a202943.main := by
  classical
  intro A hA hE
  set φ := Int.castRingHom (ZMod 2)
  set B := A.map φ with hBdef
  have hC : (PowerSeries.mk (fun n =>
      if ∃ m : ℕ, IsMoserDeBruijn m ∧ n = 32 * m then (1 : ZMod 2) else 0)) =
      expand 32 (by norm_num) M := by
    ext n
    rw [coeff_expand, coeff_mk]
    by_cases hd : 32 ∣ n
    · obtain ⟨m, rfl⟩ := hd
      simp [M]
    · rw [if_neg hd, if_neg (by rintro ⟨m, -, rfl⟩; exact hd (dvd_mul_right 32 m))]
  rw [hC, show expand 32 (by decide) M = M^32 from frob M 5]
  set Y : PowerSeries R2 := 1 + X with hY
  have fresh (k : ℕ) : 1 + X ^ (2^k) = Y ^ (2^k) := by
    rw [← frob Y, hY, map_add, map_one, expand_X]
  rw [show 1 + X^2 = Y^2 from fresh 1, show 1 + X^8 = Y^8 from fresh 3]
  set C := Y * Y^2 * Y^8 * M^32 with hCdef
  have hF : F202943.map φ = Y := by
    ext n
    rw [coeff_map, F202943, coeff_mk, hY, map_add, coeff_one, coeff_X]
    rcases n with _ | _ | n
    · simp [φ]
    · simp [φ]; rfl
    · rw [if_neg (by omega), if_neg (by omega), add_zero]
      have h1 : 1 ≤ (n + 2) * (n + 2 - 1) := by rw [show n + 2 - 1 = n + 1 by omega]; nlinarith
      obtain ⟨c, hc⟩ : (2 : ℤ) ∣ 2 ^ ((n + 2) * (n + 2 - 1)) := dvd_pow_self 2 (by omega)
      rw [hc]
      simp [φ, show (2 : R2) = 0 from rfl]
  have hB3 : B ^ 3 = Y := by rw [hBdef, ← map_pow, hE, hF]
  have hC3 : C ^ 3 = Y := calc
    C ^ 3 = Y * (Y * M^3)^32 := by rw [hCdef]; ring
    _ = Y := by rw [show Y * M^3 = 1 from inverse]; simp
  have h : (B - C) * (B ^ 2 + B * C + C ^ 2) = 0 := by
    linear_combination hB3 - hC3
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hB0 : constantCoeff B = 1 := by
      rw [hBdef, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hA]
      simp
    have hC0 : constantCoeff C = 1 := by simp [hCdef, hY, M0]
    have := congrArg constantCoeff h
    rw [map_add, map_add, map_mul, map_pow, map_pow, hB0, hC0] at this
    revert this
    decide
