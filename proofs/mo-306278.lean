import OMAStatements.S_mo_306278
import Mathlib

open scoped Topology
open Filter
open OMA.S_mo_306278

theorem OMA.solution : type_of% @OMA.S_mo_306278.main := by
  intro hps
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have ha0 : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have ha_le : (1 : ℝ) / (2 * Real.pi) ≤ 1 := (div_le_one hpi).2 hpi1
  have ha1 : (-1 : ℝ) ≤ (-1 : ℝ) / (2 * Real.pi) := by
    rw [neg_div]
    linarith
  have ha2 : (-1 : ℝ) / (2 * Real.pi) ≤ 1 := by
    rw [neg_div]
    linarith
  have hs0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsle : Real.sqrt 2 ≤ 2 := by nlinarith
  have htwo_pi : (2 : ℝ) ≤ 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hb0 : (0 : ℝ) ≤ Real.sqrt 2 / (2 * Real.pi) := div_nonneg hs0 hpi.le
  have hb_le : Real.sqrt 2 / (2 * Real.pi) ≤ 1 := by
    apply (div_le_one hpi).2
    linarith
  have hb1 : (-1 : ℝ) ≤ (-Real.sqrt 2) / (2 * Real.pi) := by
    rw [neg_div]
    linarith
  have hb2 : (-Real.sqrt 2) / (2 * Real.pi) ≤ 1 := by
    rw [neg_div]
    linarith
  obtain ⟨x0, hx0⟩ : ∃ x0 : ℝ,
      Real.cos (2 * Real.pi * x0) = (-1 : ℝ) / (2 * Real.pi) := by
    refine ⟨Real.arccos ((-1 : ℝ) / (2 * Real.pi)) / (2 * Real.pi), ?_⟩
    rw [show 2 * Real.pi *
        (Real.arccos ((-1 : ℝ) / (2 * Real.pi)) / (2 * Real.pi)) =
        Real.arccos ((-1 : ℝ) / (2 * Real.pi)) by
      field_simp [Real.pi_ne_zero]]
    exact Real.cos_arccos ha1 ha2
  obtain ⟨y0, hy0⟩ : ∃ y0 : ℝ,
      Real.cos (2 * Real.pi * y0) = (-Real.sqrt 2) / (2 * Real.pi) := by
    refine ⟨Real.arccos ((-Real.sqrt 2) / (2 * Real.pi)) / (2 * Real.pi), ?_⟩
    rw [show 2 * Real.pi *
        (Real.arccos ((-Real.sqrt 2) / (2 * Real.pi)) / (2 * Real.pi)) =
        Real.arccos ((-Real.sqrt 2) / (2 * Real.pi)) by
      field_simp [Real.pi_ne_zero]]
    exact Real.cos_arccos hb1 hb2
  have hcosx : ∀ k : ℤ,
      Real.cos (2 * Real.pi * (x0 + (k : ℝ))) = Real.cos (2 * Real.pi * x0) := by
    intro k
    rw [show 2 * Real.pi * (x0 + (k : ℝ)) =
        2 * Real.pi * x0 + (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_add_int_mul_two_pi _ _
  have hcosy : ∀ k : ℤ,
      Real.cos (2 * Real.pi * (y0 + (k : ℝ))) = Real.cos (2 * Real.pi * y0) := by
    intro k
    rw [show 2 * Real.pi * (y0 + (k : ℝ)) =
        2 * Real.pi * y0 + (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_add_int_mul_two_pi _ _
  have hsinx : ∀ k : ℤ,
      Real.sin (2 * Real.pi * (x0 + (k : ℝ))) = Real.sin (2 * Real.pi * x0) := by
    intro k
    rw [show 2 * Real.pi * (x0 + (k : ℝ)) =
        2 * Real.pi * x0 + (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_add_int_mul_two_pi _ _
  have hsiny : ∀ k : ℤ,
      Real.sin (2 * Real.pi * (y0 + (k : ℝ))) = Real.sin (2 * Real.pi * y0) := by
    intro k
    rw [show 2 * Real.pi * (y0 + (k : ℝ)) =
        2 * Real.pi * y0 + (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_add_int_mul_two_pi _ _
  have hcrit : ∀ a b : ℤ,
      gradF (x0 + (a : ℝ), y0 + (b : ℝ)) = 0 := by
    intro a b
    apply Prod.ext
    · change 1 + 2 * Real.pi *
        Real.cos (2 * Real.pi * (x0 + (a : ℝ))) = 0
      rw [hcosx a, hx0]
      field_simp [Real.pi_ne_zero]
      ring
    · change Real.sqrt 2 + 2 * Real.pi *
        Real.cos (2 * Real.pi * (y0 + (b : ℝ))) = 0
      rw [hcosy b, hy0]
      field_simp [Real.pi_ne_zero]
      ring
  have hFshift : ∀ a b : ℤ,
      F (x0 + (a : ℝ), y0 + (b : ℝ)) =
        F (x0, y0) + (a : ℝ) + Real.sqrt 2 * (b : ℝ) := by
    intro a b
    simp only [F]
    rw [hsinx a, hsiny b]
    ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℤ,
      m = fun n : ℕ => -⌊Real.sqrt 2 * (n : ℝ)⌋ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ × ℝ,
      z = fun n : ℕ => (x0 + (m n : ℝ), y0 + (n : ℝ)) := ⟨_, rfl⟩
  have hzF (n : ℕ) : F (z n) =
      F (x0, y0) + (m n : ℝ) + Real.sqrt 2 * (n : ℝ) := by
    simpa [hz] using hFshift (m n) (n : ℤ)
  have hzgrad (n : ℕ) : gradF (z n) = 0 := by
    simpa [hz] using hcrit (m n) (n : ℤ)
  have hmb (n : ℕ) :
      0 ≤ (m n : ℝ) + Real.sqrt 2 * (n : ℝ) ∧
        (m n : ℝ) + Real.sqrt 2 * (n : ℝ) ≤ 1 := by
    have h₁ := Int.floor_le (Real.sqrt 2 * (n : ℝ))
    have h₂ := Int.lt_floor_add_one (Real.sqrt 2 * (n : ℝ))
    rw [hm]
    simp only [Int.cast_neg]
    constructor <;> linarith
  have hbF : ∃ C : ℝ, ∀ n : ℕ, |F (z n)| ≤ C := by
    refine ⟨|F (x0, y0)| + 1, ?_⟩
    intro n
    apply (abs_le).2
    have ht := hmb n
    have hFlo : -|F (x0, y0)| ≤ F (x0, y0) := neg_abs_le _
    have hFhi : F (x0, y0) ≤ |F (x0, y0)| := le_abs_self _
    rw [hzF n]
    constructor <;> nlinarith
  have hg : Filter.Tendsto (fun n : ℕ => gradF (z n)) Filter.atTop (𝓝 0) := by
    simpa only [hzgrad] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ × ℝ))
        Filter.atTop (𝓝 0))
  obtain ⟨φ, hφ, y, hy⟩ := hps z hbF hg
  have hy2 : Filter.Tendsto (fun n : ℕ => y0 + (φ n : ℝ))
      Filter.atTop (𝓝 y.2) := by
    have h := (continuous_snd.tendsto y).comp hy
    simpa [hz, Function.comp_def] using h
  have htop : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ.tendsto_atTop
  obtain ⟨N, hN⟩ := exists_nat_gt (y.2 + 1 - y0)
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop, y.2 + 1 ≤ y0 + (φ n : ℝ) := by
    filter_upwards [tendsto_atTop.1 htop N] with n hn
    have hn' : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn
    linarith
  have hupper : ∀ᶠ n : ℕ in Filter.atTop, y0 + (φ n : ℝ) < y.2 + 1 := by
    exact hy2.eventually (Iio_mem_nhds (by linarith))
  have hfalse : ∀ᶠ _ : ℕ in Filter.atTop, False := by
    filter_upwards [hlarge, hupper] with n hn hn'
    linarith
  obtain ⟨_, hn⟩ := hfalse.exists
  exact hn
