import OMAStatements.S_mo_331764

namespace MinmodEnergy

open OMA.S_mo_331764
open scoped BigOperators

lemma minmod_le (x y : ℝ) : (x - minmod x y)^2 ≤ x * (x - minmod x y) := by
  unfold minmod
  split_ifs with h₁ h₂
  · have h := mul_nonneg (le_min h₁.1 h₁.2) (sub_nonneg.mpr (min_le_left x y))
    linarith only [h]
  · have h := mul_nonneg_of_nonpos_of_nonpos (max_le h₂.1 h₂.2)
        (sub_nonpos.mpr (le_max_left x y))
    linarith only [h]
  · simp [pow_two]

lemma minmod_comm (x y : ℝ) : minmod x y = minmod y x := by
  simp only [minmod, and_comm, min_comm, max_comm]

lemma local_energy (a p m q c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hm : (a - p - m)^2 ≤ (a - p) * (a - p - m))
    (hq : (a - p - q)^2 ≤ (a - p) * (a - p - q)) :
    (c * p + (1 - c) * a + c * (1 - c) / 2 * (q - m))^2 ≤
      a^2 - ((c * a^2 + c * (1 - c) * a * m) -
        (c * p^2 + c * (1 - c) * p * q)) := by
  let d := a - p
  let g := c * (1 - c)
  have hg : 0 ≤ g := mul_nonneg hc (sub_nonneg.mpr hc')
  have hdiss : g * (m - q)^2 ≤ d * (d - (c * m + (1 - c) * q)) := by
    calc
      _ ≤ c * (d - m)^2 + (1 - c) * (d - q)^2 := by
        have h := sq_nonneg (d - (c * m + (1 - c) * q))
        linarith only [show c * (d - m)^2 + (1 - c) * (d - q)^2 -
            g * (m - q)^2 = (d - (c * m + (1 - c) * q))^2 by dsimp [g]; ring, h]
      _ ≤ c * (d * (d - m)) + (1 - c) * (d * (d - q)) :=
        add_le_add (mul_le_mul_of_nonneg_left hm hc)
          (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hc'))
      _ = _ := by ring
  have h := mul_le_mul_of_nonneg_left hdiss hg
  have h' := mul_nonneg (sq_nonneg g) (sq_nonneg (m - q))
  dsimp [d, g] at h h' ⊢
  linarith only [h, h']

lemma sum_prev {n : ℕ} (f : ZMod (n + 1) → ℝ) :
    (∑ i, f (i - 1)) = ∑ i, f i := by
  simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-1 : ZMod (n + 1))) f

end MinmodEnergy

theorem OMA.solution : type_of% @OMA.S_mo_331764.main := by
  open OMA.S_mo_331764 MinmodEnergy in
  intro n c hc hc' u
  let flux (i : ZMod (n + 1)) := c * (u i)^2 + c * (1 - c) * u i * slope u i
  calc
    _ ≤ ∑ i, ((u i)^2 - (flux i - flux (i - 1))) := by
      apply Finset.sum_le_sum
      intro i _
      apply local_energy _ _ _ _ _ hc hc'
      · exact minmod_le (jump u i) (jump u (i + 1))
      · change (jump u i - slope u (i - 1))^2 ≤
          jump u i * (jump u i - slope u (i - 1))
        simpa only [OMA.S_mo_331764.slope, sub_add_cancel, minmod_comm (jump u (i - 1))] using
          minmod_le (jump u i) (jump u (i - 1))
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_prev, sub_self, sub_zero]
