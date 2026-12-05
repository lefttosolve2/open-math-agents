import OMAStatements.S_mo_315224
open OMA.S_mo_315224
namespace OMAAux_S_mo_315224

theorem main_aux : ¬ (∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
      ∃ t : C(M, Circle), ∀ g : C(M, Circle), g * t ∈ connectedComponent t) := by
  intro h
  let M := Circle
  obtain ⟨t, ht⟩ := h 1 Circle
  let U : Set C(Circle, Circle) := {f | ∃ θ : C(Circle, ℝ), ∀ z, f z = Circle.exp (θ z)}
  have hmul : ∀ f g : C(Circle, Circle), (∀ z, ‖((f z : Circle) : ℂ) - (g z : ℂ)‖ < 2) → g ∈ U → f ∈ U := by
    intro f g hfg ⟨θ, hθ⟩
    have hs : ∀ z, (((f z / g z : Circle)) : ℂ) ∈ Complex.slitPlane := by
      intro z
      rw [Complex.mem_slitPlane_iff]
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      have hn := Circle.norm_coe (f z / g z)
      have : (((f z / g z : Circle)) : ℂ) = -1 := by
        apply Complex.ext
        · rw [Complex.norm_def, Complex.normSq_apply, h2, mul_zero, add_zero,
            Real.sqrt_mul_self_eq_abs, abs_of_nonpos h1] at hn
          show (((f z / g z : Circle)) : ℂ).re = -1
          linarith
        · simpa using h2
      have e : ((f z : Circle) : ℂ) = -(g z : ℂ) := by
        rw [Circle.coe_div, div_eq_iff (Circle.coe_ne_zero _)] at this
        rw [this]; ring
      have := hfg z
      rw [e, show -(g z : ℂ) - (g z : ℂ) = -2 * (g z : ℂ) by ring, norm_mul, Circle.norm_coe] at this
      norm_num at this
    have hcont : Continuous fun z => Complex.arg (((f z / g z : Circle)) : ℂ) := by
      rw [continuous_iff_continuousAt]
      intro z
      have hc : Continuous fun z => (((f z / g z : Circle)) : ℂ) :=
        continuous_subtype_val.comp (f.continuous.div' g.continuous)
      exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hs z)) hc.continuousAt
    refine ⟨θ + ⟨_, hcont⟩, fun z => ?_⟩
    show f z = Circle.exp (θ z + Complex.arg (((f z / g z : Circle)) : ℂ))
    rw [Circle.exp_add, Circle.exp_arg, ← hθ, mul_div_cancel]
  have hclopen : IsClopen U := by
    have hnear : ∀ g : C(Circle, Circle), ∀ᶠ f in nhds g, ∀ z, ‖((f z : Circle) : ℂ) - (g z : ℂ)‖ < 2 := by
      intro g
      let ι : C(Circle, ℂ) := ⟨fun z => (z : ℂ), continuous_subtype_val⟩
      have hc : Continuous fun f : C(Circle, Circle) => ι.comp f := ContinuousMap.continuous_postcomp ι
      have := Metric.tendsto_nhds.mp (hc.tendsto g) 2 two_pos
      filter_upwards [this] with f hf z
      have := (ContinuousMap.dist_apply_le_dist (f := ι.comp f) (g := ι.comp g) z).trans_lt hf
      rwa [dist_eq_norm] at this
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro g hg
      filter_upwards [hnear g] with f hf hfU
      exact hg (hmul g f (fun z => by rw [norm_sub_rev]; exact hf z) hfU)
    · rw [isOpen_iff_mem_nhds]
      intro g hg
      filter_upwards [hnear g] with f hf
      exact hmul f g hf hg
  let V : Set C(Circle, Circle) := (fun f => f * t⁻¹) ⁻¹' U
  have hV : IsClopen V := hclopen.preimage (continuous_id.mul continuous_const)
  have htV : t ∈ V := by
    show t * t⁻¹ ∈ U
    rw [mul_inv_cancel]
    exact ⟨0, fun z => by simp⟩
  have hid := hV.connectedComponent_subset htV (ht (ContinuousMap.id Circle))
  change ContinuousMap.id Circle * t * t⁻¹ ∈ U at hid
  rw [mul_inv_cancel_right] at hid
  obtain ⟨θ, hθ⟩ := hid
  let φ : ℝ → ℝ := fun s => θ (Circle.exp s) - s
  have hφ : Continuous φ := (θ.continuous.comp Circle.exp.continuous).sub continuous_id
  have hint : ∀ s, ∃ m : ℤ, φ s = m * (2 * Real.pi) := by
    intro s
    have h1 : Circle.exp (θ (Circle.exp s)) = Circle.exp s := (hθ (Circle.exp s)).symm
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
    exact ⟨m, by simp only [φ]; rw [hm]; ring⟩
  have h2pi : φ (2 * Real.pi) = φ 0 - 2 * Real.pi := by
    simp only [φ, Circle.exp_two_pi, Circle.exp_zero, sub_zero]
  have hpi := Real.pi_pos
  have hmid : φ 0 - Real.pi ∈ Set.Icc (φ (2 * Real.pi)) (φ 0) := by
    rw [h2pi]; constructor <;> linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (by positivity : (0:ℝ) ≤ 2 * Real.pi) hφ.continuousOn hmid
  obtain ⟨m, hm⟩ := hint s
  obtain ⟨m0, hm0⟩ := hint 0
  rw [hm, hm0] at hs
  have : (2 * (m:ℝ) - 2 * m0 + 1) * Real.pi = 0 := by linear_combination hs
  rcases mul_eq_zero.mp this with h' | h'
  · have : (2 * m - 2 * m0 + 1 : ℤ) = 0 := by exact_mod_cast h'
    omega
  · exact hpi.ne' h'
end OMAAux_S_mo_315224

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315224.main) := by exact @OMAAux_S_mo_315224.main_aux
