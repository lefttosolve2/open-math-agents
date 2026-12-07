import OMAStatements.S_mo_297566

open Set Filter Topology Real

namespace OMA_mo_297566

private lemma hasDerivAt_tan_add (θ y : ℝ) (hcos : Real.cos (y + θ) ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.tan (t + θ)) (1 + (Real.tan (y + θ)) ^ 2) y := by
  have h1 : HasDerivAt (fun t : ℝ => t + θ) 1 y := (hasDerivAt_id y).add_const θ
  have h2 : HasDerivAt Real.tan (1 / Real.cos (y + θ) ^ 2) (y + θ) := Real.hasDerivAt_tan hcos
  have h3 := h2.comp y h1
  rw [mul_one] at h3
  have heq : 1 / Real.cos (y + θ) ^ 2 = 1 + Real.tan (y + θ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
      Real.cos_sq_add_sin_sq]
  rwa [heq] at h3

private lemma sndFDeriv_symm {u : ℝ × ℝ → ℝ}
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (fderiv ℝ u)) (p v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ u) p v w = fderiv ℝ (fderiv ℝ u) p w v :=
  second_derivative_symmetric (fun x => (hu x).hasFDerivAt)
    (hdu p).hasFDerivAt v w

private lemma hasDerivAt_comp_curve {u : ℝ × ℝ → ℝ}
    (hdu : Differentiable ℝ (fderiv ℝ u)) {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (v : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ u (γ s) v)
      (fderiv ℝ (fderiv ℝ u) (γ t) γ' v) t := by
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ u (γ s)) (fderiv ℝ (fderiv ℝ u) (γ t) γ') t :=
    (hdu (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  simpa using h1.clm_apply (hasDerivAt_const t v)

end OMA_mo_297566

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297566.main) := by
  intro hmain
  let a : ℝ × ℝ → ℝ := fun p => 1 + p.1 ^ 2
  let b : ℝ × ℝ → ℝ := fun _ => (1 : ℝ) / 2
  let c : ℝ × ℝ → ℝ := fun _ => 0
  have hsmooth : ∀ n : ℕ,
      ContDiffOn ℝ n a Set.univ ∧ ContDiffOn ℝ n b Set.univ ∧ ContDiffOn ℝ n c Set.univ := by
    intro n
    refine ⟨?_, contDiffOn_const, contDiffOn_const⟩
    exact (contDiff_const.add (contDiff_fst.pow 2)).contDiffOn
  have hhyp : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), 0 < (b p) ^ 2 - a p * c p := by
    intro p _
    simp only [a, b, c]
    norm_num
  obtain ⟨u, hu_on, hdu_on, hprop⟩ :=
    hmain Set.univ Set.univ_nonempty isOpen_univ convex_univ a b c hsmooth hhyp
  have hu : Differentiable ℝ u := differentiableOn_univ.mp hu_on
  have hdu : Differentiable ℝ (fderiv ℝ u) := differentiableOn_univ.mp hdu_on
  let ex : ℝ × ℝ := (1, 0)
  let ey : ℝ × ℝ := (0, 1)
  have hpde : ∀ p : ℝ × ℝ,
      (1 + p.1 ^ 2) * fderiv ℝ (fderiv ℝ u) p ex ex +
        fderiv ℝ (fderiv ℝ u) p ey ex = 0 := by
    intro p
    have h := (hprop p (Set.mem_univ p)).1
    simp only [a, b, c] at h
    linarith
  have hpos : ∀ p : ℝ × ℝ, ∀ w : ℝ × ℝ, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ u) p w w :=
    fun p => (hprop p (Set.mem_univ p)).2
  have hsymm : ∀ p : ℝ × ℝ, fderiv ℝ (fderiv ℝ u) p ex ey = fderiv ℝ (fderiv ℝ u) p ey ex :=
    fun p => OMA_mo_297566.sndFDeriv_symm hu hdu p ex ey
  have h_ux_eq : ∀ x : ℝ, fderiv ℝ u (x, 0) ex = fderiv ℝ u (0, -Real.arctan x) ex := by
    intro x
    let θ := Real.arctan x
    let I : Set ℝ := Set.Ioo (-θ - Real.pi / 2) (-θ + Real.pi / 2)
    let γ : ℝ → ℝ × ℝ := fun y => (Real.tan (y + θ), y)
    have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two x
    have hθ_gt : -(Real.pi / 2) < θ := Real.neg_pi_div_two_lt_arctan x
    have h0I : (0 : ℝ) ∈ I := by
      simp only [I, Set.mem_Ioo]
      constructor <;> linarith
    have hmθI : -θ ∈ I := by
      simp only [I, Set.mem_Ioo]
      constructor <;> linarith [Real.pi_pos]
    have hderiv0 : ∀ y ∈ I, deriv (fun s => fderiv ℝ u (γ s) ex) y = 0 := by
      intro y hy
      have hcos : Real.cos (y + θ) ≠ 0 := by
        apply ne_of_gt
        apply Real.cos_pos_of_mem_Ioo
        simp only [I, Set.mem_Ioo] at hy
        constructor <;> linarith
      have hγ : HasDerivAt γ (1 + Real.tan (y + θ) ^ 2, 1) y :=
        (OMA_mo_297566.hasDerivAt_tan_add θ y hcos).prodMk (hasDerivAt_id y)
      have hd := OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ex
      rw [hd.deriv]
      have hvec : ((1 + Real.tan (y + θ) ^ 2, 1) : ℝ × ℝ) =
          (1 + Real.tan (y + θ) ^ 2) • ex + ey := by
        ext <;> simp [ex, ey]
      rw [hvec, map_add, map_smul]
      simpa [γ] using hpde (γ y)
    have hdiff : DifferentiableOn ℝ (fun s => fderiv ℝ u (γ s) ex) I := by
      intro y hy
      have hcos : Real.cos (y + θ) ≠ 0 := by
        apply ne_of_gt
        apply Real.cos_pos_of_mem_Ioo
        simp only [I, Set.mem_Ioo] at hy
        constructor <;> linarith
      have hγ : HasDerivAt γ (1 + Real.tan (y + θ) ^ 2, 1) y :=
        (OMA_mo_297566.hasDerivAt_tan_add θ y hcos).prodMk (hasDerivAt_id y)
      exact (OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ex).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn (fun s => fderiv ℝ u (γ s) ex) I :=
      monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hdiff.continuousOn (hdiff.mono interior_subset)
        (fun y hy => by rw [hderiv0 y (interior_subset hy)])
    have hanti : AntitoneOn (fun s => fderiv ℝ u (γ s) ex) I :=
      antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hdiff.continuousOn (hdiff.mono interior_subset)
        (fun y hy => by rw [hderiv0 y (interior_subset hy)])
    have hconst : fderiv ℝ u (γ 0) ex = fderiv ℝ u (γ (-θ)) ex := by
      rcases le_total (-θ) 0 with hle | hle
      · exact le_antisymm (hanti hmθI h0I hle) (hmono hmθI h0I hle)
      · exact le_antisymm (hmono h0I hmθI hle) (hanti h0I hmθI hle)
    simpa [γ, θ, Real.tan_arctan] using hconst
  have h_uy_curve : ∀ x : ℝ, 0 < x → fderiv ℝ u (0, -Real.arctan x) ey < fderiv ℝ u (x, 0) ey := by
    intro x hx
    let θ := Real.arctan x
    let I : Set ℝ := Set.Ioo (-θ - Real.pi / 2) (-θ + Real.pi / 2)
    let γ : ℝ → ℝ × ℝ := fun y => (Real.tan (y + θ), y)
    have hθ_pos : 0 < θ := Real.arctan_pos.mpr hx
    have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two x
    have h0I : (0 : ℝ) ∈ I := by
      simp only [I, Set.mem_Ioo]
      constructor <;> linarith
    have hmθI : -θ ∈ I := by
      simp only [I, Set.mem_Ioo]
      constructor <;> linarith [Real.pi_pos]
    have hstrict : StrictMonoOn (fun s => fderiv ℝ u (γ s) ey) I := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      · intro y hy
        have hcos : Real.cos (y + θ) ≠ 0 := by
          apply ne_of_gt
          apply Real.cos_pos_of_mem_Ioo
          simp only [Set.mem_Ioo] at hy
          constructor <;> linarith
        have hγ : HasDerivAt γ (1 + Real.tan (y + θ) ^ 2, 1) y :=
          (OMA_mo_297566.hasDerivAt_tan_add θ y hcos).prodMk (hasDerivAt_id y)
        exact (OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ey).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ioo] at hy
        have hcos : Real.cos (y + θ) ≠ 0 := by
          apply ne_of_gt
          apply Real.cos_pos_of_mem_Ioo
          simp only [Set.mem_Ioo] at hy
          constructor <;> linarith
        have hγ : HasDerivAt γ (1 + Real.tan (y + θ) ^ 2, 1) y :=
          (OMA_mo_297566.hasDerivAt_tan_add θ y hcos).prodMk (hasDerivAt_id y)
        have hd := OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ey
        rw [hd.deriv]
        let w : ℝ × ℝ := (1 + Real.tan (y + θ) ^ 2, 1)
        have hw_ne : w ≠ 0 := by
          intro h0
          have := congrArg Prod.snd h0
          norm_num [w] at this
        have hw_eq : w = (1 + Real.tan (y + θ) ^ 2) • ex + ey := by
          ext <;> simp [w, ex, ey]
        have hHpos : 0 < fderiv ℝ (fderiv ℝ u) (γ y) w w := hpos (γ y) w hw_ne
        have hHcalc : fderiv ℝ (fderiv ℝ u) (γ y) w w = fderiv ℝ (fderiv ℝ u) (γ y) w ey := by
          have h1 : fderiv ℝ (fderiv ℝ u) (γ y) w ex = 0 := by
            rw [hw_eq, map_add, map_smul]
            simpa [γ] using hpde (γ y)
          calc fderiv ℝ (fderiv ℝ u) (γ y) w w
              = fderiv ℝ (fderiv ℝ u) (γ y) w ((1 + Real.tan (y + θ) ^ 2) • ex + ey) := by
                  rw [hw_eq]
            _ = (1 + Real.tan (y + θ) ^ 2) • fderiv ℝ (fderiv ℝ u) (γ y) w ex +
                  fderiv ℝ (fderiv ℝ u) (γ y) w ey := by
                  rw [map_add, map_smul]
            _ = fderiv ℝ (fderiv ℝ u) (γ y) w ey := by
                  rw [h1, smul_zero, zero_add]
        linarith
    have hlt := hstrict hmθI h0I (by linarith)
    simpa [γ, θ, Real.tan_arctan] using hlt
  have h_uy_yaxis : StrictMono (fun y : ℝ => fderiv ℝ u (0, y) ey) := by
    apply strictMono_of_deriv_pos
    intro y
    have hγ : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ey y :=
      (hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id y)
    have hd := OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ey
    rw [hd.deriv]
    exact hpos (0, y) ey (by simp [ey])
  have h_uy_lb : ∀ x : ℝ, 0 < x → fderiv ℝ u (0, -(Real.pi / 2)) ey < fderiv ℝ u (x, 0) ey := by
    intro x hx
    have h1 : -(Real.pi / 2) < -Real.arctan x := by linarith [Real.arctan_lt_pi_div_two x]
    exact lt_trans (h_uy_yaxis h1) (h_uy_curve x hx)
  have h_uy_xaxis_anti : Antitone (fun t : ℝ => fderiv ℝ u (t, 0) ey) := by
    apply antitone_of_deriv_nonpos
    · intro t
      have hγ : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ex t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
      exact (OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ey).differentiableAt
    · intro t
      have hγ : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ex t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
      have hd := OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ey
      rw [hd.deriv, hsymm (t, 0)]
      have h1 := hpde (t, 0)
      have h2 := hpos (t, 0) ex (by simp [ex])
      have h3 : (1 : ℝ) + t ^ 2 > 0 := by positivity
      nlinarith
  let M : ℝ := fderiv ℝ u (0, 0) ey - fderiv ℝ u (0, -(Real.pi / 2)) ey
  have h_bound : ∀ x₀ : ℝ, 0 < x₀ →
      (1 + x₀ ^ 2) * (fderiv ℝ u (0, -(Real.pi / 2)) ex - fderiv ℝ u (0, -Real.arctan x₀) ex) ≤ M := by
    intro x₀ hx₀
    let h : ℝ → ℝ := fun t => fderiv ℝ u (t, 0) ey + (1 + x₀ ^ 2) * fderiv ℝ u (t, 0) ex
    have h_anti : AntitoneOn h (Set.Ici x₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici x₀)
      · intro t _
        have hγ : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ex t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
        have hd1 := OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ey
        have hd2 := (OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ex).const_mul (1 + x₀ ^ 2)
        exact (hd1.add hd2).continuousAt.continuousWithinAt
      · intro t _
        have hγ : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ex t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
        have hd1 := OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ey
        have hd2 := (OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ex).const_mul (1 + x₀ ^ 2)
        exact (hd1.add hd2).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici, Set.mem_Ioi] at ht
        have hγ : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ex t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
        have hd1 := OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ey
        have hd2 := (OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ex).const_mul (1 + x₀ ^ 2)
        have hd : HasDerivAt h
            (fderiv ℝ (fderiv ℝ u) (t, 0) ex ey +
              (1 + x₀ ^ 2) * fderiv ℝ (fderiv ℝ u) (t, 0) ex ex) t := hd1.add hd2
        rw [hd.deriv, hsymm (t, 0)]
        have h1 := hpde (t, 0)
        have h2 := hpos (t, 0) ex (by simp [ex])
        have h3 : x₀ ^ 2 ≤ t ^ 2 := by nlinarith
        nlinarith
    have h_ev : ∀ x : ℝ, x₀ ≤ x →
        (1 + x₀ ^ 2) * (fderiv ℝ u (0, -Real.arctan x) ex - fderiv ℝ u (0, -Real.arctan x₀) ex) ≤ M := by
      intro x hx
      have hle : h x ≤ h x₀ := h_anti (le_refl x₀) hx hx
      have hlb : fderiv ℝ u (0, -(Real.pi / 2)) ey < fderiv ℝ u (x, 0) ey :=
        h_uy_lb x (lt_of_lt_of_le hx₀ hx)
      have hub : fderiv ℝ u (x₀, 0) ey ≤ fderiv ℝ u (0, 0) ey :=
        h_uy_xaxis_anti (le_of_lt hx₀)
      rw [← h_ux_eq x, ← h_ux_eq x₀]
      simp only [h, M] at hle ⊢
      linarith
    have htend : Tendsto
        (fun x : ℝ => (1 + x₀ ^ 2) *
          (fderiv ℝ u (0, -Real.arctan x) ex - fderiv ℝ u (0, -Real.arctan x₀) ex))
        atTop
        (𝓝 ((1 + x₀ ^ 2) *
          (fderiv ℝ u (0, -(Real.pi / 2)) ex - fderiv ℝ u (0, -Real.arctan x₀) ex))) := by
      have h1 : Tendsto (fun x : ℝ => -Real.arctan x) atTop (𝓝 (-(Real.pi / 2))) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).neg
      have h2 : Continuous (fun y : ℝ => fderiv ℝ u (0, y) ex) := by
        have hc : Continuous (fun q : ℝ × ℝ => fderiv ℝ u q ex) :=
          (ContinuousLinearMap.apply ℝ ℝ ex).continuous.comp hdu.continuous
        exact hc.comp (continuous_const.prodMk continuous_id)
      have h3 : Tendsto (fun x : ℝ => fderiv ℝ u (0, -Real.arctan x) ex) atTop
          (𝓝 (fderiv ℝ u (0, -(Real.pi / 2)) ex)) :=
        (h2.tendsto _).comp h1
      exact (h3.sub_const _).const_mul (1 + x₀ ^ 2)
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨x₀, h_ev⟩)
  let p0 : ℝ × ℝ := (0, -(Real.pi / 2))
  let L : ℝ := fderiv ℝ (fderiv ℝ u) p0 ex ex
  have hL_pos : 0 < L := hpos p0 ex (by simp [ex])
  have h_eps_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (ε / Real.sin ε) *
        ((fderiv ℝ u (0, -(Real.pi / 2)) ex - fderiv ℝ u (0, -(Real.pi / 2) + ε) ex) / ε) ≤
        M * Real.sin ε := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_lt : ε < Real.pi / 2 := hε.2
    have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε_pos (by linarith [Real.pi_pos])
    have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε_lt⟩
    let x₀ : ℝ := Real.tan (Real.pi / 2 - ε)
    have hx₀_pos : 0 < x₀ := by
      simp only [x₀, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      exact div_pos hcos_pos hsin_pos
    have harctan : Real.arctan x₀ = Real.pi / 2 - ε := by
      apply Real.arctan_tan
      · linarith
      · linarith
    have h1x₀ : 1 + x₀ ^ 2 = 1 / Real.sin ε ^ 2 := by
      simp only [x₀, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        div_pow]
      rw [one_add_div (pow_ne_zero 2 (ne_of_gt hsin_pos)), Real.sin_sq_add_cos_sq]
    have hb := h_bound x₀ hx₀_pos
    rw [harctan, h1x₀] at hb
    have hneg : -(Real.pi / 2 - ε) = -(Real.pi / 2) + ε := by ring
    rw [hneg] at hb
    have hmul := mul_le_mul_of_nonneg_right hb (le_of_lt hsin_pos)
    have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
    have hsin_ne : Real.sin ε ≠ 0 := ne_of_gt hsin_pos
    have hEq : (1 / Real.sin ε ^ 2) *
        (fderiv ℝ u (0, -(Real.pi / 2)) ex - fderiv ℝ u (0, -(Real.pi / 2) + ε) ex) * Real.sin ε =
        (ε / Real.sin ε) *
          ((fderiv ℝ u (0, -(Real.pi / 2)) ex - fderiv ℝ u (0, -(Real.pi / 2) + ε) ex) / ε) := by
      field_simp [hε_ne, hsin_ne]
    linarith
  have htend_lhs : Tendsto
      (fun ε : ℝ => (ε / Real.sin ε) *
        ((fderiv ℝ u (0, -(Real.pi / 2)) ex - fderiv ℝ u (0, -(Real.pi / 2) + ε) ex) / ε))
      (𝓝[>] 0) (𝓝 (1 * L)) := by
    have hsin_deriv : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hsin_ratio : Tendsto (fun ε : ℝ => Real.sin ε / ε) (𝓝[>] 0) (𝓝 1) := by
      have h := hsin_deriv.tendsto_slope_zero_right
      simpa [Real.sin_zero, div_eq_inv_mul] using h
    have hinv_ratio : Tendsto (fun ε : ℝ => ε / Real.sin ε) (𝓝[>] 0) (𝓝 1) := by
      have h := hsin_ratio.inv₀ (by norm_num)
      simpa [inv_div] using h
    have hk_deriv : HasDerivAt (fun y : ℝ => fderiv ℝ u (0, y) ex) (-L) (-(Real.pi / 2)) := by
      have hγ : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ey (-(Real.pi / 2)) :=
        (hasDerivAt_const (-(Real.pi / 2)) (0 : ℝ)).prodMk (hasDerivAt_id (-(Real.pi / 2)))
      have hd := OMA_mo_297566.hasDerivAt_comp_curve hdu hγ ex
      have heq : fderiv ℝ (fderiv ℝ u) p0 ey ex = -L := by
        have h1 := hpde p0
        simp only [p0, L] at h1 ⊢
        linarith
      simpa [p0, heq] using hd
    have hk_ratio : Tendsto
        (fun ε : ℝ => (fderiv ℝ u (0, -(Real.pi / 2)) ex - fderiv ℝ u (0, -(Real.pi / 2) + ε) ex) / ε)
        (𝓝[>] 0) (𝓝 L) := by
      have h := hk_deriv.tendsto_slope_zero_right.neg
      rw [neg_neg] at h
      exact h.congr (fun ε => by rw [smul_eq_mul]; ring)
    exact hinv_ratio.mul hk_ratio
  have htend_rhs : Tendsto (fun ε : ℝ => M * Real.sin ε) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => M * Real.sin ε) (𝓝 0) (𝓝 (M * Real.sin 0)) :=
      (Real.continuous_sin.tendsto 0).const_mul M
    simpa [Real.sin_zero] using h.mono_left nhdsWithin_le_nhds
  have hle0 : 1 * L ≤ 0 := le_of_tendsto_of_tendsto htend_lhs htend_rhs h_eps_bound
  linarith
