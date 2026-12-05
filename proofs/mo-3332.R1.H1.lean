import OMAReductions.R_mo_3332_R1
import Mathlib

/-!
# Brouwer's fixed point theorem for the closed disk

No continuous map `r : ℂ → Circle` restricts to the identity on the circle: lift `r` through the
covering `Circle.exp : ℝ → Circle` (the plane is simply connected), and look at
`g θ = F (exp θ) - θ`. It takes values in `2πℤ`, yet `g (2π) = g 0 - 2π`, so by the
intermediate value theorem it would also take the value `g 0 - π`.

If a continuous self-map of the disk had no fixed point, the ray from its value through each point
would meet the circle in a point depending continuously on the point, giving such a retraction
(after the radial projection of the plane onto the disk). The plane `ℂ` is identified with
`EuclideanSpace ℝ (Fin 2)` by `Complex.orthonormalBasisOneI`.
-/

namespace OMA.BrouwerDisk

open Real

theorem no_retraction (r : ℂ → Circle) (hr : Continuous r) (hid : ∀ z : Circle, r z = z) :
    False := by
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (r 0)
  obtain ⟨F, hF, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨r, hr⟩ 0 θ₀ hθ₀
  have hlift : ∀ w : ℂ, Circle.exp (F w) = r w := fun w => congrFun hF.2 w
  let g : ℝ → ℝ := fun θ => F (Circle.exp θ : ℂ) - θ
  have hgc : Continuous g :=
    (F.continuous.comp (continuous_subtype_val.comp Circle.exp.continuous)).sub continuous_id
  have hg1 : ∀ θ, Circle.exp (g θ) = 1 := by
    intro θ
    simp only [g, Circle.exp_sub, hlift, hid, div_self']
  have hper : g (2 * π) = g 0 - 2 * π := by
    simp only [g, Circle.exp_two_pi, Circle.exp_zero]
    ring
  have hsub : g 0 - π ∈ Set.Icc (g (2 * π)) (g 0) := by
    rw [hper]
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' (by positivity) hgc.continuousOn hsub
  have h1 : Circle.exp (g 0 - π) = 1 := by rw [← hθ]; exact hg1 θ
  rw [Circle.exp_sub, hg1 0, one_div, inv_eq_one] at h1
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h1
  have hpi := Real.pi_pos
  have h2 : (1 : ℝ) = n * 2 := by
    have := hn
    field_simp at this
    linarith
  have h3 : (1 : ℤ) = n * 2 := by exact_mod_cast h2
  omega


/-- Radial projection of the plane onto the closed unit disk. -/
noncomputable def proj (z : ℂ) : ℂ := ((max 1 ‖z‖)⁻¹ : ℝ) • z

theorem proj_continuous : Continuous proj := by
  unfold proj
  have h : Continuous (fun z : ℂ => (max 1 ‖z‖)⁻¹) :=
    (continuous_const.max continuous_norm).inv₀ fun z => by positivity
  exact h.smul continuous_id

theorem norm_proj_le (z : ℂ) : ‖proj z‖ ≤ 1 := by
  have hm : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [proj, norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_le_iff₀ hm, mul_one]
  exact le_max_right _ _

theorem proj_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : proj z = z := by
  rw [proj, max_eq_left hz, inv_one, one_smul]

theorem brouwer_complex (G : ℂ → ℂ) (hG : Continuous G) (hGb : ∀ z, ‖G z‖ ≤ 1) :
    ∃ z, G z = z := by
  by_contra hno
  push Not at hno
  let x : ℂ → ℂ := proj
  let d : ℂ → ℂ := fun z => x z - G (x z)
  let a : ℂ → ℝ := fun z => (d z).re * (d z).re + (d z).im * (d z).im
  let b : ℂ → ℝ := fun z => (x z).re * (d z).re + (x z).im * (d z).im
  let c : ℂ → ℝ := fun z => (x z).re * (x z).re + (x z).im * (x z).im
  let s : ℂ → ℝ := fun z => Real.sqrt (b z ^ 2 + a z * (1 - c z))
  let t : ℂ → ℝ := fun z => (s z - b z) / a z
  let q : ℂ → ℂ := fun z => x z + (t z : ℂ) * d z
  have hxc : Continuous x := proj_continuous
  have hdc : Continuous d := hxc.sub (hG.comp hxc)
  have hac : Continuous a := by
    have h1 := Complex.continuous_re.comp hdc
    have h2 := Complex.continuous_im.comp hdc
    exact (h1.mul h1).add (h2.mul h2)
  have hbc : Continuous b := by
    have h1 := Complex.continuous_re.comp hdc
    have h2 := Complex.continuous_im.comp hdc
    have h3 := Complex.continuous_re.comp hxc
    have h4 := Complex.continuous_im.comp hxc
    exact (h3.mul h1).add (h4.mul h2)
  have hcc : Continuous c := by
    have h3 := Complex.continuous_re.comp hxc
    have h4 := Complex.continuous_im.comp hxc
    exact (h3.mul h3).add (h4.mul h4)
  have hsc : Continuous s := ((hbc.pow 2).add (hac.mul (continuous_const.sub hcc))).sqrt
  have ha0 : ∀ z, a z ≠ 0 := by
    intro z h
    apply hno (x z)
    have hd : d z = 0 := by
      have h' : Complex.normSq (d z) = 0 := by rw [Complex.normSq_apply]; exact h
      exact Complex.normSq_eq_zero.mp h'
    have : x z - G (x z) = 0 := hd
    exact (sub_eq_zero.mp this).symm
  have hapos : ∀ z, 0 < a z := fun z =>
    lt_of_le_of_ne (by nlinarith [sq_nonneg (d z).re, sq_nonneg (d z).im]) (ha0 z).symm
  have htc : Continuous t := (hsc.sub hbc).div hac ha0
  have hqc : Continuous q := hxc.add ((Complex.continuous_ofReal.comp htc).mul hdc)
  have hc1 : ∀ z, c z ≤ 1 := by
    intro z
    have h := norm_proj_le z
    have h2 : ‖x z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x z)]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    exact h2
  have hq1 : ∀ z, ‖q z‖ = 1 := by
    intro z
    have hΔ : 0 ≤ b z ^ 2 + a z * (1 - c z) := by
      have := hc1 z; have := hapos z; nlinarith [sq_nonneg (b z)]
    have hs2 : s z ^ 2 = b z ^ 2 + a z * (1 - c z) := Real.sq_sqrt hΔ
    have hn : ‖q z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (q z).re = (x z).re + t z * (d z).re := by simp [q]
      have him : (q z).im = (x z).im + t z * (d z).im := by simp [q]
      rw [hre, him]
      have hta : t z * a z = s z - b z := by
        simp only [t]; field_simp [ha0 z]
      have key : a z * (t z) ^ 2 + 2 * b z * t z + c z - 1 = 0 := by
        have h1 : a z * (a z * (t z) ^ 2 + 2 * b z * t z + c z - 1) = 0 := by
          have e1 : a z * (a z * (t z) ^ 2 + 2 * b z * t z + c z - 1) =
              (t z * a z) ^ 2 + 2 * b z * (t z * a z) + a z * (c z - 1) := by ring
          rw [e1, hta]
          nlinarith [hs2]
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h (ha0 z)
        · exact h
      simp only [a, b, c] at key
      nlinarith [key]
    have := norm_nonneg (q z)
    nlinarith [sq_nonneg (‖q z‖ - 1), sq_nonneg (‖q z‖ + 1)]
  let r : ℂ → Circle := fun z => ⟨q z, by simpa [Submonoid.unitSphere] using hq1 z⟩
  have hrc : Continuous r := hqc.subtype_mk _
  have hid : ∀ w : Circle, r w = w := by
    intro w
    apply Circle.ext
    have hw : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
    have hxw : x w = w := proj_of_norm_le hw.le
    have hcw : c w = 1 := by
      have h2 : ‖x w‖ ^ 2 = 1 := by rw [hxw, hw]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at h2
      exact h2
    have hb : 0 ≤ b w := by
      have hy := hGb (x w)
      have hy2 : ‖G (x w)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (G (x w))]
      rw [Complex.sq_norm, Complex.normSq_apply] at hy2
      simp only [c] at hcw
      simp only [b, d, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg ((x w).re - (G (x w)).re), sq_nonneg ((x w).im - (G (x w)).im)]
    have hs : s w = b w := by
      simp only [s]
      rw [hcw, sub_self, mul_zero, add_zero, Real.sqrt_sq hb]
    have ht : t w = 0 := by simp only [t]; rw [hs, sub_self, zero_div]
    show q w = w
    simp only [q, ht, Complex.ofReal_zero, zero_mul, add_zero]
    exact hxw
  exact no_retraction r hrc hid

end OMA.BrouwerDisk

open OMA.BrouwerDisk Metric in
theorem OMA.solution : OMA.R_mo_3332_R1.H1 := by
  intro h hh
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hmem : ∀ z : ℂ, e (proj z) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro z
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact norm_proj_le z
  let G : ℂ → ℂ := fun z => e.symm (h ⟨e (proj z), hmem z⟩ : EuclideanSpace ℝ (Fin 2))
  have hGc : Continuous G := by
    refine e.symm.continuous.comp (continuous_subtype_val.comp (hh.comp ?_))
    exact (e.continuous.comp proj_continuous).subtype_mk hmem
  have hGb : ∀ z, ‖G z‖ ≤ 1 := by
    intro z
    simp only [G, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp (h ⟨e (proj z), hmem z⟩).2
  obtain ⟨z, hz⟩ := brouwer_complex G hGc hGb
  have hz1 : ‖z‖ ≤ 1 := hz ▸ hGb z
  have hpz : proj z = z := proj_of_norm_le hz1
  refine ⟨⟨e (proj z), hmem z⟩, ?_⟩
  apply Subtype.ext
  have h1 : (h ⟨e (proj z), hmem z⟩ : EuclideanSpace ℝ (Fin 2)) = e z := by
    have h2 := congrArg e hz
    simpa [G] using h2
  rw [h1]
  show e z = e (proj z)
  rw [hpz]
