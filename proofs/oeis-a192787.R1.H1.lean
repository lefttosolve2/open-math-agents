import OMAReductions.R_oeis_a192787_R1
import Mathlib

-- OEIS A192787 and the classical Erdős–Straus identities. Reduction, finite bounds and
-- four witness families by @ptc-prover-bot (PR #154691). LocalSymmetry shortened the
-- integer bound proof using cancellation. OpenAI Codex, gpt-6.2-astra.

namespace OMA.EgyptianBounds

theorem nat_eq (n a b c : ℕ) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : (4 : ℚ) / n = 1 / a + 1 / b + 1 / c) : 4 * (a * b * c) = n * (b * c + a * c + a * b) := by
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have hc' : (c : ℚ) ≠ 0 := by positivity
  have e : (4 : ℚ) * (a * b * c) = n * (b * c + a * c + a * b) := by
    field_simp at h
    linarith
  exact_mod_cast e

theorem box (n a b c : ℕ) (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (e : 4 * (a * b * c) = n * (b * c + a * c + a * b)) :
    a ≤ n ∧ b ≤ 2 * n * a ∧ c ≤ n * a * b := by
  zify at *
  have hb : (0 : ℤ) < b := lt_of_lt_of_le ha hab
  have hc : (0 : ℤ) < c := lt_of_lt_of_le hb hbc
  have hbcpos := mul_pos hb hc
  have hnab := mul_pos (mul_pos hn ha) hb
  have h₁ : (a : ℤ) ≤ n := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) hbcpos,
      mul_nonneg (mul_nonneg hn.le (sub_nonneg.mpr hab)) hc.le,
      mul_nonneg (mul_nonneg hn.le ha.le) (sub_nonneg.mpr hbc)]
  have hd : (n : ℤ) < 4 * a := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hbcpos.le, mul_pos (mul_pos hn ha) hc]
  have h₂ : (b : ℤ) ≤ 2 * n * a := by
    by_contra! h
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ 4*a-n-1 by omega) hbcpos.le,
      mul_nonneg (mul_nonneg hn.le ha.le) (sub_nonneg.mpr hbc),
      mul_pos (sub_pos.mpr h) hc]
  have he : (c : ℤ) * (4*a*b - n*b - n*a) = n*a*b := by linarith
  have hp : (0 : ℤ) < 4*a*b - n*b - n*a :=
    (mul_pos_iff_of_pos_left hc).mp (he.symm ▸ hnab)
  exact ⟨h₁,h₂,by nlinarith [mul_nonneg hc.le (show (0 : ℤ) ≤ 4*a*b-n*b-n*a-1 by omega)]⟩

theorem finite (n : ℕ) (hn : 1 < n) : {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    (4 : ℚ) / n = 1 / (t.1 : ℚ) + 1 / (t.2.1 : ℚ) + 1 / (t.2.2 : ℚ)}.Finite := by
  apply Set.Finite.subset ((Set.finite_Iic n).prod ((Set.finite_Iic (2 * n * n)).prod
    (Set.finite_Iic (n * n * (2 * n * n)))))
  rintro ⟨a, b, c⟩ ⟨ha, hab, hbc, h⟩
  dsimp only at ha hab hbc h
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have e := nat_eq n a b c (by omega) ha hb hc h
  obtain ⟨h1, h2, h3⟩ := box n a b c (by omega) ha hab hbc e
  have h2' : b ≤ 2 * n * n := le_trans h2 (Nat.mul_le_mul_left _ h1)
  have h3' : c ≤ n * n * (2 * n * n) :=
    le_trans h3 (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2')
  exact ⟨Set.mem_Iic.mpr h1, Set.mem_Iic.mpr h2', Set.mem_Iic.mpr h3'⟩

theorem exist (n : ℕ) (hn : 1 < n) (h : n % 12 ≠ 1) : ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
  by_cases h2 : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    refine ⟨m, 2 * m, 2 * m, by omega, by omega, le_refl _, ?_⟩
    have hm : (m : ℚ) ≠ 0 := by
      have : 0 < m := by omega
      positivity
    push_cast
    field_simp
    ring
  by_cases h3 : n % 3 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    refine ⟨m, 6 * m, 6 * m, by omega, by omega, le_refl _, ?_⟩
    have hm : (m : ℚ) ≠ 0 := by
      have : 0 < m := by omega
      positivity
    push_cast
    field_simp
    ring
  by_cases h4 : n % 4 = 3
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    refine ⟨k + 1, 2 * (4 * k + 3) * (k + 1), 2 * (4 * k + 3) * (k + 1), by omega, ?_,
      le_refl _, ?_⟩
    · nlinarith
    · push_cast
      field_simp
      ring
  · have h32 : n % 3 = 2 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    refine ⟨k + 1, 3 * k + 2, (3 * k + 2) * (k + 1), by omega, by omega, ?_, ?_⟩
    · nlinarith
    · push_cast
      field_simp
      ring

end OMA.EgyptianBounds

theorem OMA.solution : OMA.R_oeis_a192787_R1.H1 :=
  ⟨OMA.EgyptianBounds.finite, OMA.EgyptianBounds.exist⟩

