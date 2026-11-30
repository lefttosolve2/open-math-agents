import OMAStatements.S_mo_383901
import Mathlib

namespace OMA.S_mo_383901

/-- The diffeomorphism `(x, y) ↦ (x * exp y, y)` of the plane. -/
noncomputable def phi : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := (p.1 * Real.exp p.2, p.2)
  invFun p := (p.1 * Real.exp (-p.2), p.2)
  left_inv p := by
    ext
    · simp only [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · rfl
  right_inv p := by
    ext
    · simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · rfl

/-- If `F` vanishes on `γ t` for `t` near `0`, then its derivative kills the velocity of `γ`. -/
lemma deriv_dir_zero {c : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U)
    {F : ℝ × ℝ → (Fin c → ℝ)} (hF : ContDiffOn ℝ 1 F U) (v : ℝ × ℝ)
    (hv : ∀ t : ℝ, t • v ∈ U → F (t • v) = 0) : fderiv ℝ F 0 v = 0 := by
  have hd : DifferentiableAt ℝ F 0 :=
    (hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds h0)
  have hγ : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hF' : HasFDerivAt F (fderiv ℝ F 0) ((fun t : ℝ => t • v) 0) := by
    simpa using hd.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => F (t • v)) (fderiv ℝ F 0 v) 0 :=
    hF'.comp_hasDerivAt (0 : ℝ) hγ
  have hcont : Continuous (fun t : ℝ => t • v) := by fun_prop
  have hnhds : (fun t : ℝ => t • v) ⁻¹' U ∈ nhds (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds h0)
  have hev : (fun t : ℝ => F (t • v)) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : Fin c → ℝ) := by
    filter_upwards [hnhds] with t ht using hv t ht
  have hzero : HasDerivAt (fun t : ℝ => F (t • v)) (0 : Fin c → ℝ) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : Fin c → ℝ)).congr_of_eventuallyEq hev
  exact hcomp.unique hzero

end OMA.S_mo_383901

open OMA.S_mo_383901 in
theorem OMA.solution : type_of% @OMA.S_mo_383901.main := by
  refine ⟨phi, ?_, ?_, (0, 0), ?_, ?_⟩
  · show ContDiff ℝ _ (fun p : ℝ × ℝ => (p.1 * Real.exp p.2, p.2))
    fun_prop
  · show ContDiff ℝ _ (fun p : ℝ × ℝ => (p.1 * Real.exp (-p.2), p.2))
    fun_prop
  · show ((0 : ℝ) * Real.exp 0, (0 : ℝ)) = (0, 0)
    simp
  · rintro c ⟨U, hU, h0, F, hF, hsurj, hS⟩
    have h0' : (0 : ℝ × ℝ) ∈ U := h0
    have hfix : ∀ q : ℝ × ℝ, q ∈ U → (q.1 * Real.exp q.2 = q.1) → F q = 0 := by
      intro q hq hq'
      have : q ∈ {q : ℝ × ℝ | phi q = q} ∩ U := ⟨Prod.ext hq' rfl, hq⟩
      rw [hS] at this
      exact this.2
    -- the derivative of `F` at the origin vanishes on both axes
    have e1 : fderiv ℝ F 0 (1, 0) = 0 :=
      deriv_dir_zero hU h0' hF (1, 0) (fun t ht => hfix _ ht (by simp))
    have e2 : fderiv ℝ F 0 (0, 1) = 0 :=
      deriv_dir_zero hU h0' hF (0, 1) (fun t ht => hfix _ ht (by simp))
    have hL : ∀ v : ℝ × ℝ, fderiv ℝ F 0 v = 0 := by
      intro v
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hv, map_add, map_smul, map_smul, e1, e2]
      simp
    -- so the codimension is zero
    have hc : c = 0 := by
      by_contra hne
      obtain ⟨v, hv⟩ := hsurj (fun _ => (1 : ℝ))
      have hv' : fderiv ℝ F 0 v = 0 := hL v
      have h1 := congrFun (hv.symm.trans hv') ⟨0, Nat.pos_of_ne_zero hne⟩
      simp at h1
    subst hc
    -- hence the fixed point set contains the neighbourhood `U` of the origin
    have hsub : ∀ q : ℝ × ℝ, q ∈ U → phi q = q := by
      intro q hq
      have : q ∈ {q : ℝ × ℝ | phi q = q} ∩ U := by
        rw [hS]
        exact ⟨hq, Subsingleton.elim _ _⟩
      exact this.1
    -- but points `(t, t)` with `t ≠ 0` are not fixed
    have hcont : Continuous (fun t : ℝ => ((t, t) : ℝ × ℝ)) := by fun_prop
    have hnhds : (fun t : ℝ => ((t, t) : ℝ × ℝ)) ⁻¹' U ∈ nhds (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds h0')
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hfixed := hsub _ (hball hmem)
    have h1 : ε / 2 * Real.exp (ε / 2) = ε / 2 := congrArg Prod.fst hfixed
    have h2 : Real.exp (ε / 2) = 1 := by
      have hpos : (ε / 2) ≠ 0 := by positivity
      exact mul_left_cancel₀ hpos (by rw [h1, mul_one])
    have h3 : ε / 2 = 0 := by
      rwa [Real.exp_eq_one_iff] at h2
    linarith
