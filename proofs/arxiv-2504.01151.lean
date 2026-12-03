import OMAStatements.S_arxiv_2504_01151

namespace OMA.X_arxiv_2504_01151

open OMA.S_arxiv_2504_01151 unitInterval Real

noncomputable def vec (θ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (π * θ) * Real.cos (2 * π * s), Real.sin (π * θ) * Real.sin (2 * π * s),
    Real.cos (π * θ)]

theorem vec0 (θ s : ℝ) : vec θ s 0 = Real.sin (π * θ) * Real.cos (2 * π * s) := rfl
theorem vec1 (θ s : ℝ) : vec θ s 1 = Real.sin (π * θ) * Real.sin (2 * π * s) := rfl
theorem vec2 (θ s : ℝ) : vec θ s 2 = Real.cos (π * θ) := rfl

theorem vec_norm (θ s : ℝ) : ‖vec θ s‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, vec0, vec1, vec2]
  simp only [Real.norm_eq_abs, sq_abs]
  have h1 := Real.sin_sq_add_cos_sq (π * θ)
  have h2 := Real.sin_sq_add_cos_sq (2 * π * s)
  have : (Real.sin (π * θ) * Real.cos (2 * π * s)) ^ 2 + (Real.sin (π * θ) * Real.sin (2 * π * s)) ^ 2
      + Real.cos (π * θ) ^ 2 = 1 := by
    have e : (Real.sin (π * θ) * Real.cos (2 * π * s)) ^ 2 + (Real.sin (π * θ) * Real.sin (2 * π * s)) ^ 2
        = Real.sin (π * θ) ^ 2 * (Real.sin (2 * π * s) ^ 2 + Real.cos (2 * π * s) ^ 2) := by ring
    rw [e, h2, mul_one, h1]
  rw [this, Real.sqrt_one]

theorem vec_cont : Continuous fun p : ℝ × ℝ => vec p.1 p.2 := by
  unfold vec
  fun_prop

noncomputable def q (p : I × I) : S2 :=
  ⟨vec p.1 p.2, by rw [mem_sphere_zero_iff_norm]; exact vec_norm _ _⟩

theorem q_cont : Continuous q :=
  (vec_cont.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _

theorem q_val (p : I × I) : (q p : EuclideanSpace ℝ (Fin 3)) = vec p.1 p.2 := rfl

theorem coords_of_eq {θ s θ' s' : ℝ} (h : vec θ s = vec θ' s') :
    Real.sin (π * θ) * Real.cos (2 * π * s) = Real.sin (π * θ') * Real.cos (2 * π * s') ∧
    Real.sin (π * θ) * Real.sin (2 * π * s) = Real.sin (π * θ') * Real.sin (2 * π * s') ∧
    Real.cos (π * θ) = Real.cos (π * θ') := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h; simpa [vec0] using this
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h; simpa [vec1] using this
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h; simpa [vec2] using this

theorem circle_eq_of_cos_sin {x y : ℝ} (hc : Real.cos x = Real.cos y) (hs : Real.sin x = Real.sin y) :
    Circle.exp x = Circle.exp y := by
  apply Subtype.ext
  rw [Circle.coe_exp, Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hc]
  · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hs]

theorem s_cases {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1)
    (hc : Real.cos (2 * π * s) = Real.cos (2 * π * s'))
    (hsn : Real.sin (2 * π * s) = Real.sin (2 * π * s')) :
    s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (circle_eq_of_cos_sin hc hsn)
  have hpi := Real.pi_pos
  have e : s = s' + m := by
    have : 2 * π * s = 2 * π * (s' + m) := by rw [hm]; ring
    exact mul_left_cancel₀ (by positivity) this
  have h1 : (m : ℝ) ≤ 1 := by linarith [hs.2, hs'.1]
  have h2 : (-1 : ℝ) ≤ m := by linarith [hs.1, hs'.2]
  have h1' : m ≤ 1 := by exact_mod_cast h1
  have h2' : -1 ≤ m := by exact_mod_cast h2
  have hm3 : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hm3 with rfl | rfl | rfl
  · norm_num at e; right; left; constructor <;> linarith [hs.1, hs'.2]
  · left; simpa using e
  · norm_num at e; right; right; constructor <;> linarith [hs.2, hs'.1]

theorem q_surj : Function.Surjective q := by
  intro x
  have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    have := x.2; rwa [mem_sphere_zero_iff_norm] at this
  set x0 := (x : EuclideanSpace ℝ (Fin 3)) 0
  set x1 := (x : EuclideanSpace ℝ (Fin 3)) 1
  set x2 := (x : EuclideanSpace ℝ (Fin 3)) 2
  have hsum : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at hx
    simp only [Real.norm_eq_abs, sq_abs] at hx
    have h0 : 0 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by positivity
    have := Real.sqrt_eq_one.1 hx
    exact this
  have hx2 : -1 ≤ x2 ∧ x2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg (x2 - 1), sq_nonneg (x2 + 1)]
  have hpi := Real.pi_pos
  set θ := Real.arccos x2 / π
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (Real.arccos_nonneg _) hpi.le
    · rw [div_le_one hpi]; exact Real.arccos_le_pi _
  have hπθ : π * θ = Real.arccos x2 := by simp only [θ]; field_simp
  have hcos : Real.cos (π * θ) = x2 := by rw [hπθ, Real.cos_arccos hx2.1 hx2.2]
  set r := Real.sqrt (x0 ^ 2 + x1 ^ 2)
  have hsin : Real.sin (π * θ) = r := by
    rw [hπθ, Real.sin_arccos]; congr 1; linarith
  set w : ℂ := ⟨x0, x1⟩
  have hw : ‖w‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp only [w]; congr 1; ring
  by_cases hw0 : w = 0
  · have h0 : x0 = 0 := by have := congrArg Complex.re hw0; simpa [w] using this
    have h1 : x1 = 0 := by have := congrArg Complex.im hw0; simpa [w] using this
    refine ⟨(⟨θ, hθ⟩, ⟨0, by simp⟩), ?_⟩
    apply Subtype.ext
    rw [q_val]
    ext i
    fin_cases i
    · have hr0 : r = 0 := by simp only [r]; rw [h0, h1]; simp
      simp [vec0]; exact (hsin.trans hr0).trans h0.symm
    · simp [vec1]; exact h1.symm
    · simp [vec2, hcos, x2]
  · set α := Complex.arg w
    have hr : 0 < r := by rw [← hw]; exact norm_pos_iff.2 hw0
    have hcα : Real.cos α = x0 / r := by rw [Complex.cos_arg hw0, hw]
    have hsα : Real.sin α = x1 / r := by rw [Complex.sin_arg, hw]
    have hα1 := Complex.neg_pi_lt_arg w
    have hα2 := Complex.arg_le_pi w
    set s : ℝ := if 0 ≤ α then α / (2 * π) else α / (2 * π) + 1
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [s]
      split_ifs with h
      · constructor
        · positivity
        · rw [div_le_one (by positivity)]; linarith
      · push Not at h
        constructor
        · have : -π / (2 * π) < α / (2 * π) := div_lt_div_of_pos_right hα1 (by positivity)
          have e : -π / (2 * π) = -1 / 2 := by field_simp
          linarith
        · have : α / (2 * π) < 0 := div_neg_of_neg_of_pos h (by positivity)
          linarith
    have hcs : Real.cos (2 * π * s) = Real.cos α ∧ Real.sin (2 * π * s) = Real.sin α := by
      simp only [s]
      split_ifs
      · have e : 2 * π * (α / (2 * π)) = α := by field_simp
        rw [e]; exact ⟨rfl, rfl⟩
      · have e : 2 * π * (α / (2 * π) + 1) = α + 2 * π := by field_simp
        rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi]; exact ⟨rfl, rfl⟩
    refine ⟨(⟨θ, hθ⟩, ⟨s, hs⟩), ?_⟩
    apply Subtype.ext
    rw [q_val]
    ext i
    fin_cases i
    · show Real.sin (π * θ) * Real.cos (2 * π * s) = x0
      rw [hsin, hcs.1, hcα]; field_simp
    · show Real.sin (π * θ) * Real.sin (2 * π * s) = x1
      rw [hsin, hcs.2, hsα]; field_simp
    · show Real.cos (π * θ) = x2
      exact hcos

theorem X_main : ∀ f : C(S2, Circle),
    ∃ phase : C(S2, ℝ), ∀ x, f x = Circle.exp (2 * Real.pi * phase x) := by
  intro f
  have cov := Circle.isCoveringMap_exp
  have hpi := Real.pi_pos
  let H : C(I × I, Circle) := f.comp ⟨q, q_cont⟩
  obtain ⟨c, hc⟩ := Circle.exp_surjective (f (q (0, 0)))
  have hN : ∀ s : I, q (0, s) = q (0, 0) := by
    intro s; apply Subtype.ext; rw [q_val, q_val]
    ext i; fin_cases i <;> simp [vec0, vec1, vec2]
  have hSp : ∀ s s' : I, q (1, s) = q (1, s') := by
    intro s s'; apply Subtype.ext; rw [q_val, q_val]
    ext i; fin_cases i <;> simp [vec0, vec1, vec2]
  have hseamq : ∀ θ : I, q (θ, 0) = q (θ, 1) := by
    intro θ; apply Subtype.ext; rw [q_val, q_val]
    ext i; fin_cases i <;> simp [vec0, vec1, vec2]
  let f0 : C(I, ℝ) := ContinuousMap.const I c
  have H_0 : ∀ s, H (0, s) = Circle.exp (f0 s) := by
    intro s; simp only [H, ContinuousMap.comp_apply, ContinuousMap.coe_mk, f0,
      ContinuousMap.const_apply, hc]; rw [hN]
  let L := cov.liftHomotopy H f0 H_0
  have hL : ∀ p, Circle.exp (L p) = H p := fun p => congr_fun (cov.liftHomotopy_lifts H f0 H_0) p
  have hLN : ∀ s, L (0, s) = c := fun s => cov.liftHomotopy_zero H f0 H_0 s
  have hS : ∀ s s' : I, L (1, s) = L (1, s') := by
    intro s s'
    exact cov.const_of_comp (g := fun s : I => L (1, s)) (by fun_prop)
      (fun s s' => by rw [hL, hL]; simp only [H, ContinuousMap.comp_apply, ContinuousMap.coe_mk]; rw [hSp]) s s'
  have hseam : ∀ θ : I, L (θ, 0) = L (θ, 1) := by
    intro θ
    have := cov.eq_of_comp_eq (g₁ := fun θ : I => L (θ, 0)) (g₂ := fun θ : I => L (θ, 1))
      (by fun_prop) (by fun_prop)
      (funext fun θ => by
        simp only [Function.comp_apply]
        rw [hL, hL]; simp only [H, ContinuousMap.comp_apply, ContinuousMap.coe_mk]; rw [hseamq])
      0 (show L (0, 0) = L (0, 1) by rw [hLN, hLN])
    exact congr_fun this θ
  have hfiber : ∀ p p' : I × I, q p = q p' → L p = L p' := by
    rintro ⟨θ, s⟩ ⟨θ', s'⟩ h
    have hv := congrArg Subtype.val h
    rw [q_val, q_val] at hv
    obtain ⟨h0, h1, h2⟩ := coords_of_eq hv
    have hθθ : (θ : ℝ) = θ' := by
      have := Real.injOn_cos ⟨by nlinarith [θ.2.1], by nlinarith [θ.2.2]⟩
        ⟨by nlinarith [θ'.2.1], by nlinarith [θ'.2.2]⟩ h2
      exact mul_left_cancel₀ hpi.ne' this
    have hθe : θ = θ' := Subtype.ext hθθ
    subst hθe
    rcases eq_or_lt_of_le θ.2.1 with h0θ | h0θ
    · have : θ = 0 := Subtype.ext h0θ.symm
      subst this; rw [hLN, hLN]
    rcases eq_or_lt_of_le θ.2.2 with h1θ | h1θ
    · have : θ = 1 := Subtype.ext h1θ
      subst this; exact hS s s'
    have hsinpos : 0 < Real.sin (π * θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith)
    have hc' := mul_left_cancel₀ hsinpos.ne' h0
    have hs' := mul_left_cancel₀ hsinpos.ne' h1
    rcases s_cases s.2 s'.2 hc' hs' with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [Subtype.ext e]
    · rw [show s = 0 from Subtype.ext e1, show s' = 1 from Subtype.ext e2, hseam]
    · rw [show s = 1 from Subtype.ext e1, show s' = 0 from Subtype.ext e2, hseam]
  have hquot : Topology.IsQuotientMap q := .of_surjective_continuous q_surj q_cont
  let φ : S2 → ℝ := fun x => L (Function.surjInv q_surj x) / (2 * π)
  have hφq : φ ∘ q = fun p => L p / (2 * π) := by
    funext p
    simp only [Function.comp_apply, φ]
    rw [hfiber _ _ (Function.surjInv_eq q_surj (q p))]
  have hφc : Continuous φ := by
    rw [hquot.continuous_iff, hφq]
    fun_prop
  refine ⟨⟨φ, hφc⟩, fun x => ?_⟩
  show f x = Circle.exp (2 * π * φ x)
  have e : 2 * π * φ x = L (Function.surjInv q_surj x) := by simp only [φ]; field_simp
  rw [e, hL]
  simp only [H, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [Function.surjInv_eq q_surj x]

end OMA.X_arxiv_2504_01151

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_01151.main := OMA.X_arxiv_2504_01151.X_main
