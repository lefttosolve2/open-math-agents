import OMAStatements.S_mo_218595

open Filter Topology Asymptotics
namespace OMA.S_mo_218595
noncomputable def f (x : ℝ) : ℝ := 2-Real.exp (-x)
lemma f_bounds (x : ℝ) (hx : 0≤x) : 1≤f x ∧ f x≤2 := by
  have he : Real.exp (-x)≤1 := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.2 hx)
  have hp := Real.exp_pos (-x)
  dsimp [f]
  constructor <;> linarith
lemma f_pos (x : ℝ) (hx : 0≤x) : 0<f x := lt_of_lt_of_le (by norm_num) (f_bounds x hx).1
lemma f_hasDeriv (x : ℝ) : HasDerivAt f (Real.exp (-x)) x := by
  convert! (hasDerivAt_const x (2:ℝ)).sub ((hasDerivAt_id x).neg.exp) using 1 <;> simp [f]
lemma deriv_f (x : ℝ) : deriv f x=Real.exp (-x) := (f_hasDeriv x).deriv
lemma f_orv : IsORV f := by
  refine ⟨⟨0,f_pos⟩,?_⟩
  intro c hc
  constructor
  · apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have hcx : 0≤c*x := mul_nonneg hc.le hx
    have hb1 := f_bounds x hx
    have hb2 := f_bounds (c*x) hcx
    simp only [Real.norm_eq_abs,abs_of_pos (f_pos x hx),abs_of_pos (f_pos (c*x) hcx)]
    linarith
  · apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have hcx : 0≤c*x := mul_nonneg hc.le hx
    have hb1 := f_bounds x hx
    have hb2 := f_bounds (c*x) hcx
    simp only [Real.norm_eq_abs,abs_of_pos (f_pos x hx),abs_of_pos (f_pos (c*x) hcx)]
    linarith
lemma deriv_not_orv : ¬IsORV (deriv f) := by
  intro h
  have hh := (h.2 2 (by norm_num)).isBigO_symm
  obtain ⟨C,hC⟩ := isBigO_iff.1 hh
  have he : ∀ᶠ x : ℝ in atTop, 1≤C*Real.exp (-x) := by
    filter_upwards [hC] with x hx
    simp only [deriv_f,Real.norm_eq_abs,Real.abs_exp] at hx
    have hexp : Real.exp (-(2*x))=Real.exp (-x)*Real.exp (-x) := by
      rw [←Real.exp_add]
      congr 1
      ring
    rw [hexp] at hx
    have hp := Real.exp_pos (-x)
    apply (mul_le_mul_iff_right₀ hp).1
    nlinarith
  have hl : Tendsto (fun x : ℝ => C*Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
  have hbad : (1:ℝ)≤0 := ge_of_tendsto hl he
  norm_num at hbad

theorem whole : ¬(∀ (g : ℝ → ℝ) (a : ℝ), 0≤a →
    (∀ x, a≤x → 0<g x) → (∀ x, a≤x → DifferentiableAt ℝ g x) → IsORV g →
    (∃ b : ℝ, ∀ x, b≤x → 0<deriv g x) →
    (∃ b : ℝ, MonotoneOn (deriv g) (Set.Ici b) ∨ AntitoneOn (deriv g) (Set.Ici b)) → IsORV (deriv g)) := by
  intro h
  apply deriv_not_orv
  apply h f 0 (by norm_num) f_pos (fun x _ => (f_hasDeriv x).differentiableAt) f_orv
  · exact ⟨0,fun x _ => by rw [deriv_f];exact Real.exp_pos _⟩
  · refine ⟨0,Or.inr ?_⟩
    intro x hx y hy hxy
    rw [deriv_f,deriv_f]
    exact Real.exp_le_exp.mpr (neg_le_neg hxy)
end OMA.S_mo_218595

theorem OMA.disproof : ¬(type_of% @OMA.S_mo_218595.main) := OMA.S_mo_218595.whole
