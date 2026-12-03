import OMAStatements.S_mo_103625
import Mathlib

open Set Filter Topology

namespace D8PuncturedAction

open OMA.S_mo_103625

theorem abs_window {a x : ℝ} (h : |x - a| < |a| / 4) :
    3 * |a| < 4 * |x| ∧ 4 * |x| < 5 * |a| := by
  have h₁ := abs_add_le (a - x) x
  have h₂ := abs_add_le (x - a) a
  rw [sub_add_cancel, abs_sub_comm a x] at h₁
  rw [sub_add_cancel] at h₂
  constructor <;> nlinarith

theorem positive_growth_impossible {a x y : ℝ} {n : ℤ} (ha : a ≠ 0)
    (hx : |x - a| < |a| / 4) (hy : |y - a| < |a| / 4)
    (hxy : y = (2 : ℝ) ^ n * x) (hn : 0 < n) : False := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (show (1 : ℤ) ≤ n by omega)
  have he : |y| = (2 : ℝ) ^ n * |x| := by
    rw [hxy, abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
  have hg : 2 * |x| ≤ |y| := by
    rw [he]
    exact mul_le_mul_of_nonneg_right hpow (abs_nonneg x)
  have hx' := abs_window hx
  have hy' := abs_window hy
  have hapos := abs_pos.mpr ha
  nlinarith

theorem window_power_zero {a x y : ℝ} {n : ℤ} (ha : a ≠ 0)
    (hx : |x - a| < |a| / 4) (hy : |y - a| < |a| / 4)
    (hxy : y = (2 : ℝ) ^ n * x) : n = 0 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hc : (2 : ℝ) ^ (-n) * (2 : ℝ) ^ n = 1 := by
      rw [← zpow_add₀ (by norm_num)]
      simp
    have he : x = (2 : ℝ) ^ (-n) * y := by rw [hxy, ← mul_assoc, hc, one_mul]
    exact positive_growth_impossible ha hy hx he (by omega)
  · exact positive_growth_impossible ha hx hy hxy hpos

theorem wandering_coord (c : ℝ × ℝ → ℝ) (hc : Continuous c) (p : ℝ × ℝ)
    (hp : c p ≠ 0)
    (hscale : ∀ (n : ℤ) (z : ℝ × ℝ),
      c (F n z) = (2 : ℝ) ^ n * c z ∨ c z = (2 : ℝ) ^ n * c (F n z)) :
    ∃ U ∈ nhds p, {n : ℤ | ∃ z ∈ U, z ≠ 0 ∧ F n z ∈ U}.Finite := by
  let U : Set (ℝ × ℝ) := {z | |c z - c p| < |c p| / 4}
  have hr : 0 < |c p| / 4 := div_pos (abs_pos.mpr hp) (by norm_num)
  have hU : IsOpen U := isOpen_lt ((hc.sub continuous_const).abs) continuous_const
  refine ⟨U, hU.mem_nhds (by simpa [U] using hr), (finite_singleton (0 : ℤ)).subset ?_⟩
  rintro n ⟨z, hz, _, hzn⟩
  have he : n = 0 := by
    rcases hscale n z with h | h
    · exact window_power_zero hp hz hzn h
    · exact window_power_zero hp hzn hz h
  simpa using he

theorem wandering : ∀ p : ℝ × ℝ, p ≠ 0 → ∃ U ∈ nhds p,
    {n : ℤ | ∃ z ∈ U, z ≠ 0 ∧ F n z ∈ U}.Finite := by
  intro p hp
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := by
      intro hy
      apply hp
      exact Prod.ext hx hy
    exact wandering_coord Prod.snd continuous_snd p hy (fun _ _ => Or.inl rfl)
  · apply wandering_coord Prod.fst continuous_fst p hx
    intro n z
    right
    dsimp [F]
    field_simp

noncomputable def z (n : ℕ) : ℝ × ℝ := (1, (2 : ℝ)⁻¹ ^ n)

theorem image_z (n : ℕ) : F (n : ℤ) (z n) = ((2 : ℝ)⁻¹ ^ n, 1) := by
  ext <;> simp [F, z, zpow_natCast, inv_pow, mul_inv_cancel₀, pow_ne_zero]

theorem not_proper : ∃ p q : ℝ × ℝ, p ≠ 0 ∧ q ≠ 0 ∧
    ∀ U ∈ nhds p, ∀ V ∈ nhds q,
      {n : ℤ | ∃ z ∈ U, z ≠ 0 ∧ F n z ∈ V}.Infinite := by
  refine ⟨(1, 0), (0, 1), by simp, by simp, ?_⟩
  intro U hU V hV
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz : Tendsto z atTop (𝓝 (1, 0)) := tendsto_const_nhds.prodMk_nhds hpow
  have hi : Tendsto (fun n : ℕ => F (n : ℤ) (z n)) atTop (𝓝 (0, 1)) := by
    simpa only [image_z] using hpow.prodMk_nhds (tendsto_const_nhds (x := (1 : ℝ)))
  have hev : ∀ᶠ n : ℕ in atTop, ∃ w ∈ U, w ≠ 0 ∧ F (n : ℤ) w ∈ V := by
    filter_upwards [hz.eventually_mem hU, hi.eventually_mem hV] with n hn hn'
    refine ⟨z n, hn, ?_, hn'⟩
    intro he
    have := congrArg Prod.fst he
    norm_num [z] at this
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hf : Function.Injective (fun n : ℕ => ((n + N : ℕ) : ℤ)) := by
    intro a b he
    change ((a + N : ℕ) : ℤ) = ((b + N : ℕ) : ℤ) at he
    have he' : a + N = b + N := by exact_mod_cast he
    omega
  refine (infinite_range_of_injective hf).mono ?_
  rintro n ⟨k, rfl⟩
  exact hN (k + N) (by omega)

end D8PuncturedAction

theorem OMA.solution : type_of% @OMA.S_mo_103625.main :=
  ⟨D8PuncturedAction.wandering, D8PuncturedAction.not_proper⟩
