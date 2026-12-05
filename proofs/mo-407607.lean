import OMAStatements.S_mo_407607
import Mathlib
open OMA.S_mo_407607 Set Filter Topology

open scoped ContDiff
private noncomputable abbrev f : ℝ → ℝ := expNegInvGlue

private lemma along {s : Set Plane} (hs : Convex ℝ s) {F : Plane → ℝ}
    {p q : Plane} (hp : p ∈ s) (hq : q ∈ s)
    (h : ∀ z ∈ s, DifferentiableAt ℝ F z ∧ fderiv ℝ F z (q-p) = 0) : F p = F q := by
  let L := fun t : ℝ => p + t • (q-p)
  have hL (t : ℝ) : HasDerivAt L (q-p) t := by
    simpa [L] using ((hasDerivAt_id t).smul_const (q-p)).const_add p
  have hm {t : ℝ} (ht : t ∈ Icc 0 1) : L t ∈ s := by
    have he : L t = (1-t) • p + t • q := by dsimp [L]; module
    rw [he]; exact hs hp hq (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (F ∘ L) 0 t := by
    intro t ht
    have hh := h _ (hm ht)
    simpa [hh.2] using hh.1.hasFDerivAt.comp_hasDerivAt t (hL t)
  have hh : (F ∘ L) 0 = (F ∘ L) 1 := by
    apply (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    · exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      simpa using (hd t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1) t ht)
    · norm_num
    · norm_num
  simpa [L] using hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407607.main) := by
  intro H
  have hf : ContDiff ℝ ∞ f := expNegInvGlue.contDiff
  obtain ⟨U,u,hU,h0,hu,pde,ini,ha⟩ := H 0 0 0 0 f (deriv f) contDiff_const contDiff_const contDiff_const contDiff_const hf (ContDiff.deriv' (n := ∞) (by simpa using hf))
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hU (0:Plane) (h0 0)
  let B := Metric.ball (0:Plane) r
  have ballmem (x t : ℝ) (hx : |x| < r) (ht : |t| < r) : (x,t) ∈ B := by
    simpa [B, Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using max_lt hx ht
  have hub {p} (hp : p ∈ B) : ContDiffAt ℝ 2 u p := (hu p (hB hp)).contDiffAt (hU.mem_nhds (hB hp))
  let W := fun p => D T u p - D X u p
  have hd {p} (hp : p ∈ B) (v : Plane) : HasFDerivAt (D v u) (((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) p))) p := by
    apply (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp
    exact ((hub hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hinit (x : ℝ) (hx : |x| < r) : W (x,0) = 0 := by
    have hb := ballmem x 0 hx (by simpa using hr)
    have hh : HasDerivAt (fun y : ℝ => (y,(0:ℝ))) X x := (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
    have hh' := ((hub hb).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x hh
    have he : u ∘ (fun y : ℝ => (y,(0:ℝ))) = f := funext fun y => (ini y).1
    rw [he] at hh'
    exact sub_eq_zero.mpr ((ini x).2.trans hh'.deriv)
  have hw (x t : ℝ) (hx : |x| < r) (ht : |t| < r) (hxt : |x-t| < r) : W (x,t) = 0 := by
    rw [← hinit (x-t) hxt]
    symm
    apply along (convex_ball _ _) (ballmem _ _ hxt (by simpa using hr)) (ballmem _ _ hx ht)
    intro z hz
    have hh := (hd hz T).sub (hd hz X)
    refine ⟨hh.differentiableAt, ?_⟩
    change fderiv ℝ (D T u - D X u) z _ = 0
    rw [hh.fderiv]
    have eqv : ((x,t):Plane) - (x-t,0) = t • (X+T) := by ext <;> simp [X,T] <;> ring
    rw [eqv, map_smul]; simp only [smul_eq_mul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, map_add, ContinuousLinearMap.add_apply]
    have hs := (hub hz).isSymmSndFDerivAt (by norm_num) X T
    have eqp := pde z (hB hz)
    simp only [Pi.zero_apply, zero_mul, sub_zero, add_zero] at eqp
    change fderiv ℝ (D T u) z T = fderiv ℝ (D X u) z X at eqp
    rw [(hd hz T).fderiv, (hd hz X).fderiv] at eqp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at eqp
    rw [hs,eqp]; ring
  have he : (fun t : ℝ => u (0,t)) =ᶠ[𝓝 0] f := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < r/3 by linarith)] with t ht
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
    rw [← (ini t).1]
    let S := Metric.ball (0:Plane) (r/3)
    have hm (p : Plane) : p ∈ S ↔ |p.1| < r/3 ∧ |p.2| < r/3 := by simp [S, Metric.mem_ball, Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
    apply along (convex_ball _ _) ((hm _).2 ⟨by simpa using (show 0 < r/3 by linarith),ht⟩) ((hm _).2 ⟨ht,by simpa using (show 0 < r/3 by linarith)⟩)
    intro z hz
    obtain ⟨hx,hy⟩ := (hm z).1 hz
    have hzB := ballmem z.1 z.2 (by linarith) (by linarith)
    have hzW := hw z.1 z.2 (by linarith) (by linarith) (lt_of_le_of_lt (abs_sub _ _) (by linarith))
    have eqv : ((t,0):Plane) - (0,t) = t • (X-T) := by ext <;> simp [X,T] <;> ring
    refine ⟨(hub hzB).differentiableAt (by norm_num), ?_⟩
    rw [eqv,map_smul,map_sub]; change t * (_ - _) = 0
    change D T u z - D X u z = 0 at hzW
    change t * (D X u z - D T u z) = 0
    rw [sub_eq_zero.mp hzW,sub_self,mul_zero]
  have han := (ha 0).congr he
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp h
    have := h (y := δ/2) (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (by linarith)]; linarith)
    exact (expNegInvGlue.pos_of_pos (by linarith : 0 < δ/2)).ne' this
  · have hn : ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → f t ≠ 0 := eventually_nhdsWithin_iff.mp h
    obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hn
    exact h (y := -(δ/2)) (by rw [dist_zero_right,Real.norm_eq_abs,abs_neg,abs_of_pos (by linarith)]; linarith) (by linarith) (expNegInvGlue.zero_of_nonpos (by linarith))
