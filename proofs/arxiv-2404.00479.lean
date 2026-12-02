import OMAStatements.S_arxiv_2404_00479
import Mathlib

/-!
Proof of arxiv-2404.00479, with `q = p - 1 ≥ 1` and `x^q = x^(p-2) x`.
If `b ≤ a`, Bernoulli's inequality `(1 - b/a)^q ≥ 1 - q b/a` gives
`a^q - (a - b)^q ≤ q a^(p-2) b`. If `a < b`, superadditivity of `t ↦ t^q` gives
`a^q + (b - a)^q ≤ b^q = b^(p-2) b ≤ q b^(p-2) b`.
-/

namespace OMA.P_arxiv_2404_00479

theorem split_pow {x p : ℝ} (hx : 0 ≤ x) (hp : 2 ≤ p) : x ^ (p - 1) = x ^ (p - 2) * x := by
  have : p - 1 = (p - 2) + 1 := by ring
  rw [this, Real.rpow_add' hx (by linarith), Real.rpow_one]

end OMA.P_arxiv_2404_00479

open OMA.P_arxiv_2404_00479 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_00479.main := by
  intro p a b hp ha hb
  have hq : 1 ≤ p - 1 := by linarith
  have hmaxa : a ^ (p - 2) ≤ max (a ^ (p - 2)) (b ^ (p - 2)) := le_max_left _ _
  have hmaxb : b ^ (p - 2) ≤ max (a ^ (p - 2)) (b ^ (p - 2)) := le_max_right _ _
  have hapos : 0 ≤ a ^ (p - 2) := Real.rpow_nonneg ha _
  have hbpos : 0 ≤ b ^ (p - 2) := Real.rpow_nonneg hb _
  rcases le_or_gt b a with hba | hab
  · rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]
    rw [← split_pow (by linarith : 0 ≤ a - b) hp]
    have key : a ^ (p - 1) - (a - b) ^ (p - 1) ≤ (p - 1) * a ^ (p - 2) * b := by
      rcases eq_or_lt_of_le ha with h0 | hapos'
      · subst h0
        have hb0 : b = 0 := by linarith
        subst hb0
        simp
      · have hs : -1 ≤ -(b / a) := by
          rw [neg_le_neg_iff, div_le_one hapos']; exact hba
        have hB := one_add_mul_self_le_rpow_one_add hs hq
        have e : (a - b) ^ (p - 1) = a ^ (p - 1) * (1 + -(b / a)) ^ (p - 1) := by
          rw [← Real.mul_rpow ha (by
            have : b / a ≤ 1 := (div_le_one hapos').2 hba
            linarith)]
          congr 1
          field_simp
          ring
        have e2 : a ^ (p - 1) * (b / a) = a ^ (p - 2) * b := by
          rw [split_pow ha hp]; field_simp
        have hapq : 0 ≤ a ^ (p - 1) := Real.rpow_nonneg ha _
        rw [e]
        have := mul_le_mul_of_nonneg_left hB hapq
        nlinarith
    calc a ^ (p - 1) - (a - b) ^ (p - 1) ≤ (p - 1) * a ^ (p - 2) * b := key
      _ ≤ (p - 1) * max (a ^ (p - 2)) (b ^ (p - 2)) * b := by
        apply mul_le_mul_of_nonneg_right _ hb
        exact mul_le_mul_of_nonneg_left hmaxa (by linarith)
  · rw [abs_of_neg (by linarith : a - b < 0)]
    have hsup := Real.add_rpow_le_rpow_add ha (by linarith : 0 ≤ b - a) hq
    rw [show a + (b - a) = b by ring, split_pow hb hp] at hsup
    have e : (-(a - b)) ^ (p - 2) * (a - b) = -((b - a) ^ (p - 1)) := by
      rw [split_pow (by linarith : 0 ≤ b - a) hp, show -(a - b) = b - a by ring]; ring
    rw [e]
    have h1 : b ^ (p - 2) * b ≤ max (a ^ (p - 2)) (b ^ (p - 2)) * b :=
      mul_le_mul_of_nonneg_right hmaxb hb
    have h2 : 0 ≤ max (a ^ (p - 2)) (b ^ (p - 2)) * b := mul_nonneg (hbpos.trans hmaxb) hb
    nlinarith
