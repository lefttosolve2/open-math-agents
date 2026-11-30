import OMAStatements.S_mo_184768
import Mathlib

open OMA.S_mo_184768
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_184768.main := by
  intro Φ hΦ hloc f g hfg
  let φ : ℕ → ℝ → ℝ := fun n x => max 0 (min 1 (2 - 2 * ((n:ℝ) + 1) * |x|))
  have φc : ∀ n, Continuous (φ n) := by
    intro n
    exact continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul continuous_abs)))
  have φ01 : ∀ n x, 0 ≤ φ n x ∧ φ n x ≤ 1 := by
    intro n x
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let F : ℕ → C(ℝ, ℝ) := fun n =>
    ⟨fun x => g x + φ n x * (f x - g x),
      g.continuous.add ((φc n).mul (f.continuous.sub g.continuous))⟩
  have hgerm : ∀ n, Φ (F n) = Φ f := by
    intro n
    apply hloc
    have hpos : (0:ℝ) < 1 / (2 * ((n:ℝ) + 1)) := by positivity
    have hnb : ∀ᶠ x in 𝓝 (0:ℝ), |x| < 1 / (2 * ((n:ℝ) + 1)) :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hpos)
    filter_upwards [hnb] with x hx
    have hn1 : (0:ℝ) < 2 * ((n:ℝ) + 1) := by positivity
    have h1 : 2 * ((n:ℝ) + 1) * |x| < 1 := by
      rw [lt_div_iff₀ hn1] at hx; linarith
    have hφ : φ n x = 1 := by
      show max 0 (min 1 (2 - 2 * ((n:ℝ) + 1) * |x|)) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    show g x + φ n x * (f x - g x) = f x
    rw [hφ]; ring
  have hconv : Tendsto F atTop (𝓝 g) := by
    apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
    apply TendstoUniformly.tendstoLocallyUniformly
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hhc : Continuous (fun x => f x - g x) := f.continuous.sub g.continuous
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hhc 0 (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    filter_upwards [Filter.eventually_ge_atTop N] with n hn x
    show dist (g x) (g x + φ n x * (f x - g x)) < ε
    rw [Real.dist_eq, show g x - (g x + φ n x * (f x - g x)) = -(φ n x * (f x - g x)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (φ01 n x).1]
    have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
    by_cases hx : |x| < 1 / ((n:ℝ) + 1)
    · have hNn : 1 / ((n:ℝ) + 1) ≤ 1 / ((N:ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hn 1
      have hxd : dist x 0 < δ := by rw [Real.dist_eq, sub_zero]; linarith
      have := hδ' x hxd
      rw [Real.dist_eq, hfg, sub_self, sub_zero] at this
      have h2 := (φ01 n x).2
      have h3 := abs_nonneg (f x - g x)
      nlinarith
    · push_neg at hx
      have h1 : 1 ≤ ((n:ℝ) + 1) * |x| := by rw [div_le_iff₀ hn1] at hx; linarith
      have hφ : φ n x = 0 := by
        show max 0 (min 1 (2 - 2 * ((n:ℝ) + 1) * |x|)) = 0
        rw [max_eq_left]
        exact (min_le_right _ _).trans (by linarith)
      rw [hφ, zero_mul]; exact hε
  have hT : Tendsto (fun n => Φ (F n)) atTop (𝓝 (Φ g)) := (hΦ.tendsto g).comp hconv
  simp_rw [hgerm] at hT
  exact tendsto_nhds_unique tendsto_const_nhds hT
