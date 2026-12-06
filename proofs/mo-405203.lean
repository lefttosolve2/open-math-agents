import OMAStatements.S_mo_405203

namespace OMA.S_mo_405203

lemma part1 : (∀ (J : Set ℝ), IsOpen J → ∀ (f u v u' v' a b : ℝ → ℝ) (W : ℝ), W ≠ 0 →
      (∀ x ∈ J, HasDerivAt u (u' x) x ∧ HasDerivAt v (v' x) x ∧
        HasDerivAt u' (-f x*u x) x ∧ HasDerivAt v' (-f x*v x) x ∧
        u x*v' x-u' x*v x = W) →
      let P := fun x ↦ a x*u x+b x*v x
      (∀ x ∈ J, P x ≠ 0 ∧ HasDerivAt a (-v x/(W*P x)) x ∧
        HasDerivAt b (u x/(W*P x)) x) →
      ∀ x ∈ J, -(1/P x)*deriv (deriv P) x+(1/P x)^2 = f x) := by
  intro J hJ f u v u' v' a b W hW h1 P h2 x hx
  have hd : ∀ y ∈ J, HasDerivAt P (a y * u' y + b y * v' y) y := by
    intro y hy
    obtain ⟨hu, hv, -, -, hw⟩ := h1 y hy
    obtain ⟨hP, ha, hb⟩ := h2 y hy
    have := (ha.mul hu).add (hb.mul hv)
    show HasDerivAt (fun y => a y * u y + b y * v y) _ y
    exact this.congr_deriv (by ring)
  have heq : deriv P =ᶠ[nhds x] fun y ↦ a y * u' y + b y * v' y := by
    filter_upwards [hJ.mem_nhds hx] with y hy
    exact (hd y hy).deriv
  obtain ⟨hu, hv, hu', hv', hw⟩ := h1 x hx
  obtain ⟨hP, ha, hb⟩ := h2 x hx
  have h3 : HasDerivAt (fun y ↦ a y * u' y + b y * v' y) _ x := (ha.mul hu').add (hb.mul hv')
  rw [heq.deriv_eq, h3.deriv]
  have hP' : a x * u x + b x * v x ≠ 0 := hP
  have hin : -v x / (W * P x) * u' x + a x * (-f x * u x) + (u x / (W * P x) * v' x + b x * (-f x * v x))
      = 1 / P x - f x * P x := by
    calc _ = (u x * v' x - u' x * v x)/(W*P x) - f x * P x := by simp only [P]; ring
      _ = _ := by rw [hw]; field_simp
  rw [hin]
  field_simp
  ring

lemma h0_bd (x : ℝ) : |h₀ x| ≤ 1 + |x| := by
  unfold h₀
  have := Real.abs_cos_le_one x
  have := Real.abs_sin_le_one x
  calc |Real.cos x + x * Real.sin x| ≤ |Real.cos x| + |x| * |Real.sin x| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 + |x| * 1 := by gcongr
    _ = 1 + |x| := by ring

lemma h1_bd (x : ℝ) : |h₁ x| ≤ 1 + |x| := by
  unfold h₁
  have := Real.abs_cos_le_one x
  have := Real.abs_sin_le_one x
  calc |Real.sin x - x * Real.cos x| ≤ |Real.sin x| + |x| * |Real.cos x| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ 1 + |x| * 1 := by gcongr
    _ = 1 + |x| := by ring

lemma hd_fst {z : ℝ → ℝ×ℝ} {p : ℝ×ℝ} {x : ℝ} (h : HasDerivAt z p x) :
    HasDerivAt (fun t => (z t).1) p.1 x := by
  have := (hasFDerivAt_fst (𝕜 := ℝ) (p := z x)).comp_hasDerivAt x h
  exact this

lemma hd_snd {z : ℝ → ℝ×ℝ} {p : ℝ×ℝ} {x : ℝ} (h : HasDerivAt z p x) :
    HasDerivAt (fun t => (z t).2) p.2 x := by
  have := (hasFDerivAt_snd (𝕜 := ℝ) (p := z x)).comp_hasDerivAt x h
  exact this

lemma hd_h0 (x : ℝ) : HasDerivAt h₀ (x * Real.cos x) x := by
  have := (Real.hasDerivAt_cos x).add ((hasDerivAt_id x).mul (Real.hasDerivAt_sin x))
  unfold h₀
  exact this.congr_deriv (by simp)

lemma hd_h1 (x : ℝ) : HasDerivAt h₁ (x * Real.sin x) x := by
  have := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
  unfold h₁
  exact this.congr_deriv (by simp)

lemma den_diff (x : ℝ) (z w : ℝ×ℝ) : den x z - den x w = h₀ x * (z.1 - w.1) + h₁ x * (z.2 - w.2) := by
  unfold den; ring

lemma den_close {R x d : ℝ} (hx : |x| ≤ R) (z w : ℝ×ℝ) (h1 : |z.1 - w.1| ≤ d) (h2 : |z.2 - w.2| ≤ d) :
    |den x z - den x w| ≤ 2*(1+R)*d := by
  rw [den_diff]
  have a0 := h0_bd x
  have a1 := h1_bd x
  have hd : 0 ≤ d := le_trans (abs_nonneg _) h1
  have := abs_nonneg x
  calc |h₀ x * (z.1 - w.1) + h₁ x * (z.2 - w.2)| ≤ |h₀ x| * |z.1 - w.1| + |h₁ x| * |z.2 - w.2| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (1+R) * d + (1+R) * d := by gcongr <;> linarith
    _ = 2*(1+R)*d := by ring

lemma comp_bd {ε R m c g D : ℝ} (hm : 0 < m) (hc : |c| ≤ ε^2) (hg : |g| ≤ 1+R) (hD : m/2 ≤ D) :
    |c*g/D| ≤ 2*ε^2*(1+R)/m := by
  have hD0 : 0 < D := by linarith
  rw [abs_div, abs_mul, abs_of_pos hD0, div_le_iff₀ hD0]
  have h1 : |c| * |g| ≤ ε^2 * (1+R) := mul_le_mul hc hg (abs_nonneg _) (by positivity)
  have h2 : 0 ≤ ε^2 * (1+R) := le_trans (by positivity) h1
  calc |c| * |g| ≤ ε^2 * (1+R) := h1
    _ = 2*ε^2*(1+R)/m * (m/2) := by field_simp
    _ ≤ 2*ε^2*(1+R)/m * D := by
      gcongr
      exact div_nonneg (by linarith) hm.le

lemma comp_lip {ε R m c g D1 D2 d : ℝ} (hm : 0 < m) (hc : |c| ≤ ε^2) (hg : |g| ≤ 1+R)
    (hD1 : m/2 ≤ D1) (hD2 : m/2 ≤ D2) (hDD : |D1 - D2| ≤ 2*(1+R)*d) (hd : 0 ≤ d) :
    |c*g/D1 - c*g/D2| ≤ 8*ε^2*(1+R)^2/m^2 * d := by
  have h1 : 0 < D1 := by linarith
  have h2 : 0 < D2 := by linarith
  have hR : 0 ≤ 1 + R := le_trans (abs_nonneg _) hg
  rw [div_sub_div _ _ h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2), div_le_iff₀ (mul_pos h1 h2)]
  have e : c * g * D2 - D1 * (c * g) = c * g * (D2 - D1) := by ring
  rw [e, abs_mul, abs_mul, abs_sub_comm]
  have h3 : |c| * |g| * |D1 - D2| ≤ ε^2 * (1+R) * (2*(1+R)*d) :=
    mul_le_mul (mul_le_mul hc hg (abs_nonneg _) (by positivity)) hDD (abs_nonneg _) (by positivity)
  have h4 : (m/2)*(m/2) ≤ D1 * D2 := mul_le_mul hD1 hD2 (by positivity) h1.le
  calc |c| * |g| * |D1 - D2| ≤ ε^2 * (1+R) * (2*(1+R)*d) := h3
    _ = 8*ε^2*(1+R)^2/m^2 * d * ((m/2)*(m/2)) := by field_simp; ring
    _ ≤ 8*ε^2*(1+R)^2/m^2 * d * (D1 * D2) := by gcongr

lemma ode_exists (ε k R m : ℝ) (hε : 0 < ε) (hR : 0 < R) (hm : 0 < m)
    (hden : ∀ x, |x| ≤ R → m ≤ den x (1,k)) (hc : 8*ε^2*(1+R)^2*R ≤ m^2) :
    ∃ z : ℝ → ℝ×ℝ, z 0 = (1,k) ∧
      (∀ x ∈ Set.Icc (-R) R, HasDerivWithinAt z (reg ε x (z x)) (Set.Icc (-R) R) x) ∧
      (∀ x ∈ Set.Icc (-R) R, |(z x).1 - 1| ≤ 2*ε^2*(1+R)/m * |x| ∧
        |(z x).2 - k| ≤ 2*ε^2*(1+R)/m * |x|) := by
  set A := m/(4*(1+R)) with hA
  set Lr := 2*ε^2*(1+R)/m with hLr
  set Kr := 8*ε^2*(1+R)^2/m^2 with hKr
  have hA0 : 0 < A := by positivity
  have hL0 : 0 ≤ Lr := by positivity
  have hK0 : 0 ≤ Kr := by positivity
  have hLA : Lr * R ≤ A := by
    rw [hLr, hA, div_mul_eq_mul_div, div_le_div_iff₀ hm (by positivity)]
    nlinarith
  have hball : ∀ z : ℝ×ℝ, z ∈ Metric.closedBall ((1:ℝ),k) A ↔ |z.1-1| ≤ A ∧ |z.2-k| ≤ A := by
    intro z
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  have hDpos : ∀ x, |x| ≤ R → ∀ z : ℝ×ℝ, |z.1-1| ≤ A → |z.2-k| ≤ A → m/2 ≤ den x z := by
    intro x hx z h1 h2
    have := den_close hx z (1,k) h1 h2
    have := hden x hx
    have e : 2*(1+R)*A = m/2 := by rw [hA]; field_simp; ring
    rw [abs_le] at *
    linarith
  let c : ℝ×ℝ → ℝ×ℝ := fun z => (max (1-A) (min (1+A) z.1), max (k-A) (min (k+A) z.2))
  have hc1 : ∀ z, |(c z).1 - 1| ≤ A ∧ |(c z).2 - k| ≤ A := by
    intro z
    simp only [c]
    constructor <;> rw [abs_le] <;> constructor
    all_goals first
      | (have := le_max_left (1-A) (min (1+A) z.1); linarith)
      | (have := le_max_left (k-A) (min (k+A) z.2); linarith)
      | (rw [sub_le_iff_le_add, max_le_iff]; constructor <;> [linarith; (have := min_le_left (1+A) z.1; linarith)])
      | (rw [sub_le_iff_le_add, max_le_iff]; constructor <;> [linarith; (have := min_le_left (k+A) z.2; linarith)])
  have hcid : ∀ z, |z.1-1| ≤ A → |z.2-k| ≤ A → c z = z := by
    intro z h1 h2
    rw [abs_le] at h1 h2
    simp only [c]
    ext
    · simp only
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · simp only
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  let F : ℝ → ℝ×ℝ → ℝ×ℝ := fun t z => reg ε t (c z)
  have hFb : ∀ t ∈ Set.Icc (-R) R, ∀ z, ‖F t z‖ ≤ Lr := by
    intro t ht z
    have htR : |t| ≤ R := abs_le.mpr ht
    have hD := hDpos t htR (c z) (hc1 z).1 (hc1 z).2
    have he : |(-ε^2 : ℝ)| ≤ ε^2 := by rw [abs_neg, abs_of_nonneg (by positivity)]
    have he' : |(ε^2 : ℝ)| ≤ ε^2 := by rw [abs_of_nonneg (by positivity)]
    have g1 : |h₁ t| ≤ 1 + R := by have := h1_bd t; linarith
    have g0 : |h₀ t| ≤ 1 + R := by have := h0_bd t; linarith
    simp only [F, reg, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (comp_bd hm he g1 hD) (comp_bd hm he' g0 hD)
  have hFl : ∀ t ∈ Set.Icc (-R) R, ∀ z w, |z.1-1| ≤ A → |z.2-k| ≤ A → |w.1-1| ≤ A → |w.2-k| ≤ A →
      dist (F t z) (F t w) ≤ Kr * dist z w := by
    intro t ht z w hz1 hz2 hw1 hw2
    have htR : |t| ≤ R := abs_le.mpr ht
    simp only [F, hcid z hz1 hz2, hcid w hw1 hw2]
    have hDz := hDpos t htR z hz1 hz2
    have hDw := hDpos t htR w hw1 hw2
    have hdd : |z.1 - w.1| ≤ dist z w := by
      rw [← Real.dist_eq]; exact le_trans (le_max_left _ _) (le_of_eq Prod.dist_eq.symm)
    have hdd2 : |z.2 - w.2| ≤ dist z w := by
      rw [← Real.dist_eq]; exact le_trans (le_max_right _ _) (le_of_eq Prod.dist_eq.symm)
    have hDD := den_close htR z w hdd hdd2
    have he : |(-ε^2 : ℝ)| ≤ ε^2 := by rw [abs_neg, abs_of_nonneg (by positivity)]
    have he' : |(ε^2 : ℝ)| ≤ ε^2 := by rw [abs_of_nonneg (by positivity)]
    have g1 : |h₁ t| ≤ 1 + R := by have := h1_bd t; linarith
    have g0 : |h₀ t| ≤ 1 + R := by have := h0_bd t; linarith
    have hd0 := dist_nonneg (x := z) (y := w)
    generalize dist z w = d at hdd hdd2 hDD hd0 ⊢
    simp only [reg, Prod.dist_eq, Real.dist_eq]
    exact max_le (comp_lip hm he g1 hDz hDw hDD hd0) (comp_lip hm he' g0 hDz hDw hDD hd0)
  have hFc : ∀ z ∈ Metric.closedBall ((1:ℝ),k) A, ContinuousOn (fun t => F t z) (Set.Icc (-R) R) := by
    intro z _
    have hpos : ∀ t ∈ Set.Icc (-R) R, den t (c z) ≠ 0 := by
      intro t ht
      have := hDpos t (abs_le.mpr ht) (c z) (hc1 z).1 (hc1 z).2
      have : 0 < m/2 := by positivity
      linarith
    simp only [F, reg]
    have hc0 : Continuous h₀ := by unfold h₀; fun_prop
    have hc1' : Continuous h₁ := by unfold h₁; fun_prop
    have hcd : Continuous (fun t => den t (c z)) := by unfold den; fun_prop
    apply ContinuousOn.prodMk
    · exact ((continuous_const.mul hc1').continuousOn).div hcd.continuousOn hpos
    · exact ((continuous_const.mul hc0).continuousOn).div hcd.continuousOn hpos
  have hPL : IsPicardLindelof F (tmin := -R) (tmax := R) ⟨0, by constructor <;> linarith⟩ ((1:ℝ),k)
      (⟨A, hA0.le⟩ : NNReal) 0 (⟨Lr, hL0⟩ : NNReal) (⟨Kr, hK0⟩ : NNReal) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      have hz' := (hball z).1 hz
      have hw' := (hball w).1 hw
      exact hFl t ht z w hz'.1 hz'.2 hw'.1 hw'.2
    · exact hFc
    · intro t ht z hz
      exact hFb t ht z
    · show Lr * max (R - 0) (0 - -R) ≤ A - 0
      rw [show R - 0 = R by ring, show (0:ℝ) - -R = R by ring, max_self, sub_zero]
      exact hLA
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt (x := ((1:ℝ),k))
    (by simp)
  have hα0' : α 0 = (1,k) := hα0
  have hlip : ∀ x ∈ Set.Icc (-R) R, ‖α x - (1,k)‖ ≤ Lr * |x| := by
    intro x hx
    have := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le hα
      (fun t ht => hFb t ht (α t)) (x := 0) (y := x) (by constructor <;> linarith) hx
    rw [hα0', sub_zero, Real.norm_eq_abs] at this
    exact this
  have hin : ∀ x ∈ Set.Icc (-R) R, |(α x).1 - 1| ≤ Lr * |x| ∧ |(α x).2 - k| ≤ Lr * |x| := by
    intro x hx
    have h := hlip x hx
    rw [Prod.norm_def, max_le_iff] at h
    simpa [Real.norm_eq_abs] using h
  refine ⟨α, hα0', ?_, hin⟩
  intro x hx
  have h := hα x hx
  have hb := hin x hx
  have hxR : |x| ≤ R := abs_le.mpr hx
  have e1 : Lr * |x| ≤ A := le_trans (mul_le_mul_of_nonneg_left hxR hL0) hLA
  have : F x (α x) = reg ε x (α x) := by
    simp only [F]; rw [hcid _ (hb.1.trans e1) (hb.2.trans e1)]
  rw [← this]; exact h

lemma wr_u (x : ℝ) (hx : x ≠ 0) : HasDerivAt (fun s => h₀ s / s) ((x^2 * Real.cos x - h₀ x)/x^2) x := by
  have := (hd_h0 x).div (hasDerivAt_id x) hx
  refine this.congr_deriv ?_
  simp only [id]; field_simp

lemma wr_v (x : ℝ) (hx : x ≠ 0) : HasDerivAt (fun s => h₁ s / s) ((x^2 * Real.sin x - h₁ x)/x^2) x := by
  have := (hd_h1 x).div (hasDerivAt_id x) hx
  refine this.congr_deriv ?_
  simp only [id]; field_simp

lemma wr_u' (x : ℝ) (hx : x ≠ 0) : HasDerivAt (fun s => (s^2 * Real.cos s - h₀ s)/s^2)
    (-(1 - 2/x^2) * (h₀ x / x)) x := by
  have h1 := (((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_cos x)).sub (hd_h0 x)).div (hasDerivAt_pow 2 x) (by positivity)
  refine h1.congr_deriv ?_
  unfold h₀
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

lemma wr_v' (x : ℝ) (hx : x ≠ 0) : HasDerivAt (fun s => (s^2 * Real.sin s - h₁ s)/s^2)
    (-(1 - 2/x^2) * (h₁ x / x)) x := by
  have h1 := (((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_sin x)).sub (hd_h1 x)).div (hasDerivAt_pow 2 x) (by positivity)
  refine h1.congr_deriv ?_
  unfold h₁
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

lemma wr_w (x : ℝ) (hx : x ≠ 0) : h₀ x / x * ((x^2 * Real.sin x - h₁ x)/x^2) - (x^2 * Real.cos x - h₀ x)/x^2 * (h₁ x / x) = 1 := by
  unfold h₀ h₁
  field_simp
  linear_combination (x^3) * Real.sin_sq_add_cos_sq x

lemma solves_of (ε R : ℝ) (hε : 0 < ε) (z : ℝ → ℝ×ℝ) (hz0 : z 0 = (1, (z 0).2))
    (hz : ∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x)
    (hD : ∀ x, |x| < R → 0 < den x (z x)) (hR : 0 < R) :
    Solves ε R (branch ε z) := by
  have hden0 : den 0 (z 0) = 1 := by
    rw [hz0]; simp [den, h₀, h₁]
  have h00 : |(0:ℝ)| < R := by simpa using hR
  refine ⟨by simp [branch], ?_, ?_⟩
  · have hD0 : HasDerivAt (fun s => den s (z s)) _ 0 :=
      ((hd_h0 0).mul (hd_fst (hz 0 h00))).add ((hd_h1 0).mul (hd_snd (hz 0 h00)))
    have := ((hasDerivAt_id (0:ℝ)).const_mul ε).div hD0 (by rw [hden0]; norm_num)
    unfold branch
    refine this.congr_deriv ?_
    rw [hden0]; simp
  · let J : Set ℝ := {x | x ≠ 0} ∩ {x | |x| < R}
    have hJ : IsOpen J := (isOpen_ne).inter (isOpen_lt continuous_abs continuous_const)
    let a : ℝ → ℝ := fun s => (z s).1 / ε
    let b : ℝ → ℝ := fun s => (z s).2 / ε
    have key := part1 J hJ (fun x => 1 - 2/x^2) (fun s => h₀ s / s) (fun s => h₁ s / s)
      (fun s => (s^2 * Real.cos s - h₀ s)/s^2) (fun s => (s^2 * Real.sin s - h₁ s)/s^2) a b 1 one_ne_zero
      (by
        intro x hx
        exact ⟨wr_u x hx.1, wr_v x hx.1, wr_u' x hx.1, wr_v' x hx.1, wr_w x hx.1⟩)
    have hP : ∀ s, a s * (h₀ s / s) + b s * (h₁ s / s) = den s (z s) / (ε * s) := by
      intro s
      simp only [a, b, den]
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
      ring_nf
    have hyP : ∀ s, 1 / branch ε z s = a s * (h₀ s / s) + b s * (h₁ s / s) := by
      intro s; rw [hP, branch, one_div_div]
    intro x hx hx0
    have hxJ : x ∈ J := ⟨hx0, hx⟩
    have hDx := hD x hx
    have hyx : branch ε z x ≠ 0 := by
      unfold branch
      exact div_ne_zero (mul_ne_zero hε.ne' hx0) hDx.ne'
    refine ⟨hyx, ?_⟩
    have k2 := key (by
      intro y hy
      have hDy := hD y hy.2
      have hzy := hz y hy.2
      refine ⟨?_, ?_, ?_⟩
      · show a y * (h₀ y / y) + b y * (h₁ y / y) ≠ 0
        rw [hP]; exact div_ne_zero hDy.ne' (mul_ne_zero hε.ne' hy.1)
      · have := (hd_fst hzy).div_const ε
        refine this.congr_deriv ?_
        show (reg ε y (z y)).1 / ε = -(h₁ y / y) / (1 * (a y * (h₀ y / y) + b y * (h₁ y / y)))
        rw [hP]
        simp only [reg]
        have hy0 : y ≠ 0 := hy.1
        field_simp
      · have := (hd_snd hzy).div_const ε
        refine this.congr_deriv ?_
        show (reg ε y (z y)).2 / ε = (h₀ y / y) / (1 * (a y * (h₀ y / y) + b y * (h₁ y / y)))
        rw [hP]
        simp only [reg]
        have hy0 : y ≠ 0 := hy.1
        field_simp) x hxJ
    have hfun : (fun s => 1 / branch ε z s) = fun s => a s * (h₀ s / s) + b s * (h₁ s / s) :=
      funext hyP
    rw [hfun]
    have hbx : branch ε z x = 1 / (a x * (h₀ x / x) + b x * (h₁ x / x)) := by
      rw [← hyP, one_div_one_div]
    rw [hbx]
    exact k2

lemma part2 : ∀ (ε k R m : ℝ), 0 < ε → 0 < R → 0 < m →
      (∀ x, |x| ≤ R → m ≤ den x (1,k)) →
      8*ε^2*(1+R)^2*R ≤ m^2 →
      ∃ z : ℝ → ℝ×ℝ, z 0 = (1,k) ∧
        (∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x) ∧
        Solves ε R (branch ε z) ∧
        (∀ x, |x| ≤ R → m/2 ≤ den x (z x) ∧
          |branch ε z x - approx ε k x| ≤
            8*ε^3*(1+R)^2*|x|^2/m^3) := by
  intro ε k R m hε hR hm hden hc
  obtain ⟨z, hz0, hzd, hzb⟩ := ode_exists ε k R m hε hR hm hden hc
  set Lr := 2*ε^2*(1+R)/m with hLr
  have hL0 : 0 ≤ Lr := by positivity
  have hLA : Lr * R ≤ m/(4*(1+R)) := by
    rw [hLr, div_mul_eq_mul_div, div_le_div_iff₀ hm (by positivity)]
    nlinarith
  have hclose : ∀ x, |x| ≤ R → |den x (z x) - den x (1,k)| ≤ 2*(1+R)*(Lr*|x|) := by
    intro x hx
    have hb := hzb x (abs_le.mp hx)
    exact den_close hx (z x) (1,k) hb.1 hb.2
  have hbd : ∀ x, |x| ≤ R → m/2 ≤ den x (z x) := by
    intro x hx
    have h1 := hclose x hx
    have h2 := hden x hx
    have h3 : 2*(1+R)*(Lr*|x|) ≤ m/2 := by
      have : Lr*|x| ≤ m/(4*(1+R)) := le_trans (mul_le_mul_of_nonneg_left hx hL0) hLA
      calc 2*(1+R)*(Lr*|x|) ≤ 2*(1+R)*(m/(4*(1+R))) := by gcongr
        _ = m/2 := by field_simp; ring
    rw [abs_le] at h1
    linarith
  have hzd' : ∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x := by
    intro x hx
    have hx' := abs_lt.mp hx
    exact (hzd x ⟨hx'.1.le, hx'.2.le⟩).hasDerivAt (Icc_mem_nhds hx'.1 hx'.2)
  refine ⟨z, hz0, hzd', ?_, ?_⟩
  · apply solves_of ε R hε z (by rw [hz0]) hzd' _ hR
    intro x hx
    have := hbd x hx.le
    linarith
  · intro x hx
    refine ⟨hbd x hx, ?_⟩
    have hD := hbd x hx
    have hD0 := hden x hx
    have hcl := hclose x hx
    have hDp : 0 < den x (z x) := by linarith
    have hD0p : 0 < den x (1,k) := by linarith
    unfold branch approx
    rw [div_sub_div _ _ hDp.ne' hD0p.ne', abs_div, abs_of_pos (mul_pos hDp hD0p),
      div_le_iff₀ (mul_pos hDp hD0p)]
    have e : ε * x * den x (1, k) - den x (z x) * (ε * x) = ε * x * (den x (1,k) - den x (z x)) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos hε, abs_sub_comm]
    have hxa := abs_nonneg x
    have h4 : (m/2)*m ≤ den x (z x) * den x (1,k) := mul_le_mul hD hD0 hm.le hDp.le
    calc ε * |x| * |den x (z x) - den x (1, k)| ≤ ε * |x| * (2*(1+R)*(Lr*|x|)) := by gcongr
      _ = 8 * ε ^ 3 * (1 + R) ^ 2 * |x| ^ 2 / m ^ 3 * ((m/2)*m) := by rw [hLr]; field_simp; ring
      _ ≤ 8 * ε ^ 3 * (1 + R) ^ 2 * |x| ^ 2 / m ^ 3 * (den x (z x) * den x (1,k)) := by gcongr

lemma den_low (x k : ℝ) (hx : |x| ≤ 1/8) (hk : k ∈ Set.Icc (0:ℝ) 1) : 1/2 ≤ den x (1,k) := by
  unfold den h₀ h₁
  simp only
  have c1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have s1 := Real.abs_sin_le_abs (x := x)
  have s2 := Real.abs_sin_le_one x
  have c2 := Real.abs_cos_le_one x
  have hxs : |x * Real.sin x| ≤ |x| := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg (Real.sin x)]
  have hxc : |x * Real.cos x| ≤ |x| := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg (Real.cos x)]
  have hh1 : |Real.sin x - x * Real.cos x| ≤ 2*|x| := by
    have := abs_sub (Real.sin x) (x * Real.cos x); linarith
  have hk1 : |(Real.sin x - x * Real.cos x) * k| ≤ 2*|x| := by
    rw [abs_mul, abs_of_nonneg hk.1]
    nlinarith [abs_nonneg (Real.sin x - x * Real.cos x), hk.2, hk.1]
  have hx2 : x^2 ≤ 1/64 := by
    have : x^2 = |x|^2 := (sq_abs x).symm
    rw [this]; nlinarith [abs_nonneg x]
  rw [abs_le] at hxs hk1
  have := abs_nonneg x
  nlinarith

lemma h1_pos (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1) : 0 < h₁ x := by
  unfold h₁
  have hpi := Real.pi_gt_three
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht := Real.lt_tan h0 (by linarith)
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  linarith

lemma part3 : ∀ (ε : ℝ), 0 < ε → ∃ (R : ℝ) (Y : ℝ → ℝ → ℝ), 0 < R ∧
      (∀ k ∈ Set.Icc (0:ℝ) 1, Solves ε R (Y k)) ∧
      (∀ k ∈ Set.Icc (0:ℝ) 1, ∀ j ∈ Set.Icc (0:ℝ) 1,
        (∀ᶠ x in nhds 0, Y k x = Y j x) → k=j) := by
  intro ε hε
  set R := 1/(64*ε^2+8) with hRdef
  have hR : 0 < R := by positivity
  have hRe : R * (64*ε^2+8) = 1 := by rw [hRdef]; field_simp
  have hR8 : R ≤ 1/8 := by nlinarith [sq_nonneg ε]
  have hcond : 8*ε^2*(1+R)^2*R ≤ (1/2)^2 := by
    have h1 : (1+R)^2 ≤ 2 := by nlinarith
    have h2 : 8*ε^2*(1+R)^2*R ≤ 16*ε^2*R := by
      have : 0 ≤ ε^2 * R := by positivity
      nlinarith
    nlinarith [sq_nonneg ε]
  have hex : ∀ k : ℝ, ∃ z : ℝ → ℝ×ℝ, k ∈ Set.Icc (0:ℝ) 1 → (z 0 = (1,k) ∧
        (∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x) ∧
        Solves ε R (branch ε z) ∧
        (∀ x, |x| ≤ R → (1/2)/2 ≤ den x (z x))) := by
    intro k
    by_cases hk : k ∈ Set.Icc (0:ℝ) 1
    · obtain ⟨z, h1, h2, h3, h4⟩ := part2 ε k R (1/2) hε hR (by norm_num)
        (fun x hx => den_low x k (hx.trans hR8) hk) hcond
      exact ⟨z, fun _ => ⟨h1, h2, h3, fun x hx => (h4 x hx).1⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose zz hzz using hex
  refine ⟨R, fun k => branch ε (zz k), hR, fun k hk => (hzz k hk).2.2.1, ?_⟩
  intro k hk j hj hev
  obtain ⟨hk0, hkd, -, hkb⟩ := hzz k hk
  obtain ⟨hj0, hjd, -, hjb⟩ := hzz j hj
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set δ' := min δ R with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ hR
  have hDeq : ∀ x ∈ Metric.ball (0:ℝ) δ', den x (zz k x) = den x (zz j x) := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    have hxR : |x| < R := lt_of_lt_of_le hx (min_le_right _ _)
    have hxd : |x| < δ := lt_of_lt_of_le hx (min_le_left _ _)
    have hDk := hkb x hxR.le
    have hDj := hjb x hxR.le
    by_cases hx0 : x = 0
    · subst hx0; rw [hk0, hj0]; simp [den, h₀, h₁]
    · have he := hball x (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hxd)
      simp only [branch] at he
      rw [div_eq_div_iff (by linarith) (by linarith)] at he
      have hex : ε * x ≠ 0 := mul_ne_zero hε.ne' hx0
      apply mul_left_cancel₀ hex
      linear_combination -he
  let g : ℝ → ℝ×ℝ := fun s => zz k s - zz j s
  have hgd : ∀ x ∈ Metric.ball (0:ℝ) δ', HasDerivAt g 0 x := by
    intro x hx
    have hx' := hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx'
    have hxR : |x| < R := lt_of_lt_of_le hx' (min_le_right _ _)
    have := (hkd x hxR).sub (hjd x hxR)
    refine this.congr_deriv ?_
    simp only [reg, hDeq x hx, sub_self]
  have hconst : ∀ x ∈ Metric.ball (0:ℝ) δ', g x = g 0 := by
    intro x hx
    apply Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) δ').isPreconnected
    · intro y hy; exact (hgd y hy).differentiableAt.differentiableWithinAt
    · intro y hy; exact (hgd y hy).deriv
    · exact hx
    · exact Metric.mem_ball_self hδ'0
  set x := min (δ'/2) 1 with hxdef
  have hx0 : 0 < x := lt_min (by linarith) one_pos
  have hx1 : x ≤ 1 := min_le_right _ _
  have hxb : x ∈ Metric.ball (0:ℝ) δ' := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]
    have := min_le_left (δ'/2) 1
    linarith
  have hg := hconst x hxb
  have hdd := den_diff x (zz k x) (zz j x)
  rw [hDeq x hxb, sub_self] at hdd
  have e1 : (zz k x).1 - (zz j x).1 = 0 := by
    have := congrArg Prod.fst hg; simp only [g, Prod.fst_sub, hk0, hj0] at this; linarith
  have e2 : (zz k x).2 - (zz j x).2 = k - j := by
    have := congrArg Prod.snd hg; simp only [g, Prod.snd_sub, hk0, hj0] at this; linarith
  rw [e1, e2, mul_zero, zero_add] at hdd
  have hp := h1_pos x hx0 hx1
  have := (mul_eq_zero.mp hdd.symm).resolve_left hp.ne'
  linarith

end OMA.S_mo_405203

theorem OMA.solution : type_of% @OMA.S_mo_405203.main :=
  ⟨OMA.S_mo_405203.part1, OMA.S_mo_405203.part2, OMA.S_mo_405203.part3⟩
