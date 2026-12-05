import OMAStatements.S_mo_237201
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open Filter OMA.S_mo_237201
open scoped Topology

private lemma al {ξ : ℝ} (hξ : Irrational ξ) (D : ℕ) : ∃ r : ℚ, D < r.den ∧ |ξ - r| < 1 / (r.den : ℝ) ^ 2 := by
  let F := D.factorial; let j := round ((F : ℝ) * ξ); have hF : (0 : ℝ) < F := by dsimp [F]; positivity
  obtain ⟨r, hr, hb⟩ := Real.exists_rat_abs_sub_lt_and_lt_of_irrational hξ ((j : ℚ) / F)
  refine ⟨r, ?_, hr⟩; by_contra! hD
  obtain ⟨k, hk⟩ := Nat.dvd_factorial r.pos hD; change F = r.den * k at hk
  have hJ : ((r.num * (k : ℤ) : ℤ) : ℝ) = F * r := by rw [Rat.cast_def, hk]; push_cast; field_simp
  have h := round_le ((F : ℝ) * ξ) (r.num * k)
  change |(F : ℝ) * ξ - j| ≤ |(F : ℝ) * ξ - _| at h
  rw [hJ, ← mul_sub, abs_mul, abs_of_pos hF] at h; push_cast at hb
  have hsc : (F : ℝ) * |ξ - (j : ℝ) / F| = |(F : ℝ) * ξ - j| := by
    calc (F : ℝ) * |ξ - (j : ℝ) / F| = |(F : ℝ) * (ξ - (j : ℝ) / F)| := by rw [abs_mul, abs_of_pos hF]
      _ = _ := by congr 1; field_simp
  rw [← hsc] at h
  exact h.not_gt (mul_lt_mul_of_pos_left hb hF)

private lemma ah {ξ : ℝ} {r : ℚ} (hr : |ξ - r| < 1 / (r.den : ℝ) ^ 2) (hd : 5 < r.den) :
    ∃ n : ℕ, r.den ≤ n ∧ n ≤ 2 * r.den ∧ |Int.fract (n * ξ) - 1 / 2| ≤ 5 / (2 * r.den) := by
  let d := r.den; let j := d / 2
  have hc : IsCoprime r.num d := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Nat.Coprime] using r.reduced)
  have : NeZero d := ⟨r.pos.ne'⟩
  let z : ZMod d := (j : ZMod d) * ↑((ZMod.unitOfIsCoprime r.num hc)⁻¹)
  let m := z.val
  have hz : ((j : ℤ) : ZMod d) = ↑((m : ℤ) * r.num) := by
    push_cast; rw [show (m : ZMod d) = z from ZMod.natCast_zmod_val z]; exact (Units.inv_mul_cancel_right _ _).symm
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz
  have hdR : 0 < (d : ℝ) := by exact_mod_cast r.pos
  have hmk : (m : ℝ) * r = k + (j : ℝ) / d := by
    have : (m : ℝ) * r.num = k * d + j := by exact_mod_cast (show (m : ℤ) * r.num = k * d + j by rw [mul_comm k]; omega)
    rw [Rat.cast_def, ← mul_div_assoc, this, add_div, mul_div_cancel_right₀ _ (by positivity)]
  let n := m + d; let t := k + r.num
  have hn1 : d ≤ n := by dsimp [n]; omega
  have hn2 : n ≤ 2 * d := by dsimp [n]; have := z.val_lt; omega
  refine ⟨n, hn1, hn2, ?_⟩
  have hnr : (n : ℝ) * r = t + (j : ℝ) / d := by
    have : (d : ℝ) * r = r.num := by rw [Rat.cast_def]; exact mul_div_cancel₀ _ hdR.ne'
    push_cast [n, t]; linarith only [hmk, this]
  have hfl : |(j : ℝ) / d - 1 / 2| ≤ 1 / (2 * d) := by
    have h1 : 2 * (j : ℝ) ≤ d := by exact_mod_cast (show 2 * j ≤ d by dsimp [j]; omega)
    have h2 : (d : ℝ) ≤ 2 * j + 1 := by exact_mod_cast (show d ≤ 2 * j + 1 by dsimp [j]; omega)
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hdR).mpr (by linarith))), neg_sub]
    calc 1 / 2 - (j : ℝ) / d = ((d : ℝ) / 2 - j) / d := by field_simp
      _ ≤ (1 / 2) / d := div_le_div_of_nonneg_right (by linarith) hdR.le
      _ = 1 / (2 * d) := by ring
  let u := (n : ℝ) * ξ - t
  have hu : |u - 1 / 2| ≤ 5 / (2 * d) := by
    rw [show u - 1 / 2 = n * (ξ - r) + ((j : ℝ) / d - 1 / 2) by dsimp [u]; linarith only [hnr]]
    calc _ ≤ |(n : ℝ) * (ξ - r)| + |(j : ℝ) / d - 1 / 2| := abs_add_le _ _
      _ ≤ 2 * d * (1 / d ^ 2) + 1 / (2 * d) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
        exact add_le_add (mul_le_mul (by exact_mod_cast hn2) hr.le (abs_nonneg _) (by positivity)) hfl
      _ = 5 / (2 * d) := by field_simp; ring
  have hd5 : (5 : ℝ) < d := by exact_mod_cast hd
  have hb := abs_lt.mp (hu.trans_lt (show 5 / (2 * (d : ℝ)) < 1 / 2 from (div_lt_iff₀ (by positivity)).mpr (by linarith)))
  rwa [show Int.fract ((n : ℝ) * ξ) = u by
    rw [← Int.fract_sub_intCast _ t]; exact Int.fract_eq_self.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩]

theorem OMA.solution : type_of% @OMA.S_mo_237201.main := fun ξ _ hξ => by
  have hf : ∃ᶠ n in atTop, scaledFract ξ n ∈ Set.Icc (-10 : ℝ) 10 := frequently_atTop.mpr fun B => by
    obtain ⟨r, hd, he⟩ := al hξ (max B 5)
    obtain ⟨n, hn1, hn2, hg⟩ := ah he ((le_max_right B 5).trans_lt hd)
    refine ⟨n, (le_max_left B 5).trans (hd.le.trans hn1), abs_le.mp ?_⟩
    rw [scaledFract, show 2 * (n : ℝ) * Int.fract (n * ξ) - n = 2 * n * (Int.fract (n * ξ) - 1 / 2) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))]
    calc _ ≤ 4 * (r.den : ℝ) * (5 / (2 * r.den)) :=
        mul_le_mul (by
          have : (n : ℝ) ≤ 2 * r.den := by exact_mod_cast hn2
          linarith) hg (abs_nonneg _) (by positivity)
      _ = 10 := by field_simp; ring
  obtain ⟨L, -, s, hs, hT⟩ := isCompact_Icc.isSeqCompact.subseq_of_frequently_in hf
  exact ⟨L, s, hs, hT⟩
