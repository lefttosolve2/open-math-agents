import OMAStatements.S_mo_414559
open OMA.S_mo_414559

lemma oma414559_log (f : ℂ × ℂ → ℂ) (hf : Continuous f) (hn : ∀ z, f z ≠ 0) :
    ∃ g : ℂ × ℂ → ℂ, Continuous g ∧ ∀ z, Complex.exp (g z) = f z := by
  let F : ContinuousMap (ℂ × ℂ) {z : ℂ // z ≠ 0} :=
    ⟨fun z => ⟨f z, hn z⟩, hf.subtype_mk _⟩
  have h₀ : (⟨Complex.exp (Complex.log (f (0, 0))), Complex.exp_ne_zero _⟩ :
      {z : ℂ // z ≠ 0}) = F (0, 0) :=
    Subtype.ext (Complex.exp_log (hn (0, 0)))
  obtain ⟨g, ⟨_, hg⟩, _⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F (0, 0)
      (Complex.log (f (0, 0))) h₀
  exact ⟨g, g.continuous, fun z => congrArg Subtype.val (congrFun hg z)⟩

lemma oma414559_constant (h : ℂ × ℂ → ℂ) (hc : Continuous h)
    (hh : ∀ z, Complex.exp (h z) = 1) (z : ℂ × ℂ) : h z = h (0, 0) := by
  let F : ContinuousMap (ℂ × ℂ) {z : ℂ // z ≠ 0} :=
    ⟨fun _ => ⟨1, one_ne_zero⟩, continuous_const⟩
  have he (w : ℂ × ℂ) : (⟨Complex.exp (h w), Complex.exp_ne_zero _⟩ :
      {z : ℂ // z ≠ 0}) = F w := Subtype.ext (hh w)
  obtain ⟨G, _, hG⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F (0, 0) (h (0, 0))
      (he (0, 0))
  let H : ContinuousMap (ℂ × ℂ) ℂ := ⟨h, hc⟩
  let K : ContinuousMap (ℂ × ℂ) ℂ := ⟨fun _ => h (0, 0), continuous_const⟩
  have hH : H = G := hG H ⟨rfl, funext he⟩
  have hK : K = G := hG K ⟨rfl, funext (fun _ => he (0, 0))⟩
  exact congrArg (fun k : ContinuousMap (ℂ × ℂ) ℂ => k z) (hH.trans hK.symm)

theorem OMA.solution : type_of% @OMA.S_mo_414559.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    refine ⟨?_, fun z => Complex.exp_ne_zero _⟩
    unfold factor
    fun_prop
  · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨u, v⟩
    change Complex.exp (↑(a₁ + b₁) * v) =
      Complex.exp ((a₁ : ℂ) * (v + (b₂ : ℂ) * P)) * Complex.exp ((b₁ : ℂ) * v)
    have h : Complex.exp ((a₁ : ℂ) * ((b₂ : ℂ) * P)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I (a₁ * b₂) using 1
      rw [Int.cast_mul]
      unfold P
      ring
    rw [Int.cast_add, add_mul, Complex.exp_add, mul_add, Complex.exp_add, h, mul_one]
  · rintro ⟨f, hf, hn, he⟩
    obtain ⟨g, hg, hlog⟩ := oma414559_log f hf hn
    have hx (u v : ℂ) : f (u + P, v) = Complex.exp v * f (u, v) := by
      simpa [shift, factor] using he (1, 0) (u, v)
    have hy (u v : ℂ) : f (u, v + P) = f (u, v) := by
      simpa [shift, factor] using he (0, 1) (u, v)
    have hcx : Continuous (fun z : ℂ × ℂ => g (z.1 + P, z.2) - g z - z.2) := by
      fun_prop
    have hcy : Continuous (fun z : ℂ × ℂ => g (z.1, z.2 + P) - g z) := by
      fun_prop
    have hex (z : ℂ × ℂ) : Complex.exp (g (z.1 + P, z.2) - g z - z.2) = 1 := by
      rw [Complex.exp_sub, Complex.exp_sub, hlog, hlog, hx]
      field_simp [hn z, Complex.exp_ne_zero]
    have hey (z : ℂ × ℂ) : Complex.exp (g (z.1, z.2 + P) - g z) = 1 := by
      rw [Complex.exp_sub, hlog, hlog, hy, div_self (hn z)]
    have hx₀ := oma414559_constant _ hcx hex (0, P)
    have hy₀ := oma414559_constant _ hcy hey (P, 0)
    simp only [zero_add, sub_zero] at hx₀ hy₀
    have hp : P = 0 := by linear_combination hy₀ - hx₀
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt Real.pi_pos)
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero) hp
