import OMAStatements.S_mo_24049
import Mathlib

open MeasureTheory

private lemma symval (b z : ℝ) :
    (if 0 < z then z^2 else -b*z^2) + (if 0 < -z then (-z)^2 else -b*(-z)^2) = (1-b)*z^2 := by
  rcases lt_trichotomy z 0 with h|h|h
  · rw [if_neg (by linarith), if_pos (by linarith)]; ring
  · subst z; simp
  · rw [if_pos h, if_neg (by linarith)]; ring

private lemma midineq (b p q : ℝ) (hb : 1 ≤ b) :
    (1-b)*p^2 + (1-b)*q^2 ≤ (1-b)*((p+q)/2)^2 + (1-b)*((p+q)/2)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (p-q))]

theorem OMA.solution : type_of% @OMA.S_mo_24049.main := by
  intro Ω _ μ _ X Y s n b hs hn hS hN hb u hi a
  let z := fun (t : ℝ) (w : Ω) => t * X w + (1-t)*Y w
  let f := fun t w => u (z t w)
  let g := fun t w => f t w + f t (n w)
  have hf (t : ℝ) : Integrable (f t) μ := hi t
  have hfn (t : ℝ) : Integrable (fun w => f t (n w)) μ := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (hf t)).comp_measurePreserving hn)
  have hg (t : ℝ) : Integrable (g t) μ := (hf t).add (hfn t)
  have ig (t : ℝ) : ∫ w, g t w ∂μ = (∫ w, f t w ∂μ) + ∫ w, f t w ∂μ := by
    unfold g
    rw [integral_add (hf t) (hfn t), hn.integral_comp n.measurableEmbedding (f t)]
  have gv (t : ℝ) (w : Ω) : g t w = (1-b)*(z t w)^2 := by
    have hz : z t (n w) = -z t w := by simp only [z, (hN w).1, (hN w).2]; ring
    simp only [g, f, hz]; exact symval b _
  let m : ℝ := 1/2
  have hp (w : Ω) : g a w + g a (s w) ≤ g m w + g m w := by
    have hm : z m w = (z a w + z a (s w))/2 := by
      simp only [z,m,(hS w).1,(hS w).2]; ring
    simp only [gv, hm]; exact midineq b _ _ hb
  have hgs : Integrable (fun w => g a (s w)) μ := memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (hg a)).comp_measurePreserving hs)
  have key := integral_mono ((hg a).add hgs) ((hg m).add (hg m)) hp
  change (∫ w, g a w + g a (s w) ∂μ) ≤ ∫ w, g m w + g m w ∂μ at key
  rw [integral_add (hg a) hgs, integral_add (hg m) (hg m), hs.integral_comp s.measurableEmbedding (g a), ig, ig] at key
  change (∫ w, f a w ∂μ) ≤ ∫ w, f m w ∂μ
  linarith
