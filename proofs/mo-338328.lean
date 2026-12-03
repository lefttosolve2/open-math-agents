import OMAStatements.S_mo_338328

namespace OMA.X_mo_338328

open Filter Set
open scoped Topology

noncomputable def rationalReals : Subfield ℝ := (Rat.castHom ℝ).fieldRange

noncomputable def step : ℝ := 5 / 4

lemma step_mem : step ∈ rationalReals := by
  exact div_mem (natCast_mem rationalReals 5) (natCast_mem rationalReals 4)

lemma ordinary (x : ℝ) : step * x ∈ rationalReals ↔ x ∈ rationalReals := by
  constructor
  · intro hx
    have h := div_mem hx step_mem
    simpa [step, show (5 / 4 : ℝ) ≠ 0 by norm_num] using h
  · exact mul_mem step_mem

lemma lower_denom (x : ℝ) (hx : 0 < x) (hx' : x < 1 / 2) :
    step * x / (1 - x) ∈ rationalReals ↔ x ∈ rationalReals := by
  constructor
  · intro h
    have h₁ : 0 < 1 - x := by linarith
    have ha : 0 < step := by norm_num [step]
    have h₂ : 0 < step + step * x / (1 - x) := by positivity
    have hi : (step * x / (1 - x)) / (step + step * x / (1 - x)) = x := by
      field_simp [h₁.ne', h₂.ne', ha.ne']
      ring
    rw [← hi]
    exact div_mem h (add_mem step_mem h)
  · intro h
    exact div_mem (mul_mem step_mem h) (sub_mem (one_mem _) h)

lemma upper_denom (x : ℝ) (hx : 0 < x) :
    step * x / (1 + x) ∈ rationalReals ↔ x ∈ rationalReals := by
  constructor
  · intro h
    have h₁ : 0 < 1 + x := by positivity
    have ha : 0 < step := by norm_num [step]
    have he : step - step * x / (1 + x) = step / (1 + x) := by
      field_simp [h₁.ne']
      ring
    have h₂ : 0 < step - step * x / (1 + x) := by rw [he]; positivity
    have hi : (step * x / (1 + x)) / (step - step * x / (1 + x)) = x := by
      field_simp [h₁.ne', h₂.ne', ha.ne']
      ring
    rw [← hi]
    exact div_mem h (sub_mem step_mem h)
  · intro h
    exact div_mem (mul_mem step_mem h) (add_mem (one_mem _) h)

open scoped Classical in
noncomputable def height (x : ℝ) : ℝ := if x ∈ rationalReals then 0 else 1

lemma solves : OMA.S_mo_338328.Solves step height height := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro x hx
  classical
  have h₁ : height (step * x) = height x := by simp only [height, ordinary]
  have h₂ : height (step * x / (1 - x)) = height x := by
    simp only [height, lower_denom x hx.1 hx.2]
  have h₃ : height (step * x / (1 + x)) = height x := by
    simp only [height, upper_denom x hx.1]
  rw [h₁, h₂, h₃]
  ring

lemma no_limit : ¬ ∃ L : ℝ, Tendsto height (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rintro ⟨L, hL⟩
  let u (n : ℕ) : ℝ := (1 / 2) ^ n
  let v (n : ℕ) : ℝ := Real.sqrt 2 * u n
  have hu : Tendsto u atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hv : Tendsto v atTop (𝓝 (0 : ℝ)) := by
    simpa [v] using hu.const_mul (Real.sqrt 2)
  have hup (n : ℕ) : 0 < u n := by dsimp [u]; positivity
  have hvp (n : ℕ) : 0 < v n := mul_pos (by positivity) (hup n)
  have hu' : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hup⟩
  have hv' : Tendsto v atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv, Eventually.of_forall hvp⟩
  have huR (n : ℕ) : u n ∈ rationalReals :=
    pow_mem (div_mem (one_mem _) (natCast_mem rationalReals 2)) n
  have hvR (n : ℕ) : v n ∉ rationalReals := by
    intro hn
    have he : v n / u n = Real.sqrt 2 := mul_div_cancel_right₀ _ (hup n).ne'
    have hi := div_mem hn (huR n)
    rw [he] at hi
    exact irrational_sqrt_two hi
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 L) := by
    simpa [Function.comp_def, height, huR] using hL.comp hu'
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 L) := by
    simpa [Function.comp_def, height, hvR] using hL.comp hv'
  have h₁ : L = 0 := tendsto_nhds_unique hzero tendsto_const_nhds
  have h₂ : L = 1 := tendsto_nhds_unique hone tendsto_const_nhds
  linarith

end OMA.X_mo_338328

open OMA.X_mo_338328

theorem OMA.solution : type_of% @OMA.S_mo_338328.main := by
  exact ⟨step, height, height, by norm_num [step], by norm_num [step], solves, no_limit⟩
