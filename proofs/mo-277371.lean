import OMAStatements.S_mo_277371
import Mathlib

open OMA.S_mo_277371

private theorem flow_iso (t : ℝ) : Isometry (flow t) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (x.val + (t : ℂ) * Complex.I) (y.val + (t : ℂ) * Complex.I) = dist x.val y.val
  rw [dist_add_right]

private theorem flow_zero (z : H) : flow 0 z = z := by
  apply Subtype.ext
  simp [flow]

private theorem flow_add (s t : ℝ) (z : H) : flow (s + t) z = flow s (flow t z) := by
  apply Subtype.ext
  simp only [flow, Complex.ofReal_add]
  ring

private theorem sqdist (x y : H) : dist x y ^ 2 = (x.val.re - y.val.re)^2 + (x.val.im - y.val.im)^2 := by
  change dist x.val y.val ^ 2 = _
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private def centered (x : H) (r : ℝ) : Prop :=
  ∀ a : H, dist x a = r → ∃ b : H, dist x b = r ∧ dist a b = 2 * r

private theorem centered_iff (x : H) (r : ℝ) (hr : 0 ≤ r) : centered x r ↔ r < x.val.re := by
  constructor
  · intro h
    let a : H := ⟨x.val + (r : ℂ), by simp [Complex.add_re]; linarith [x.property]⟩
    have hae : a.val.re = x.val.re + r := by simp [a]
    have hai : a.val.im = x.val.im := by simp [a]
    have ha : dist x a = r := by
      have hs := sqdist x a
      rw [hae, hai] at hs
      nlinarith [dist_nonneg (x := x) (y := a)]
    obtain ⟨b, hb, hab⟩ := h a ha
    have h₁ := sqdist x b
    have h₂ := sqdist a b
    rw [hb] at h₁
    rw [hab, hae, hai] at h₂
    have hre : b.val.re = x.val.re - r := by
      rcases hr.eq_or_lt with hh | hh
      · rw [← hh] at h₁ ⊢
        nlinarith [sq_nonneg (x.val.re - b.val.re), sq_nonneg (x.val.im - b.val.im)]
      · apply (mul_left_cancel₀ (ne_of_gt hh))
        nlinarith
    linarith [b.property]
  · intro h a ha
    have hs := sqdist x a
    rw [ha] at hs
    have hle : a.val.re - x.val.re ≤ r := by
      by_contra! hn
      nlinarith [sq_nonneg (x.val.im - a.val.im)]
    let b : H := ⟨x.val + (x.val - a.val), by simp only [Complex.add_re, Complex.sub_re]; linarith⟩
    have hbr : b.val.re = x.val.re + (x.val.re - a.val.re) := by simp [b]
    have hbi : b.val.im = x.val.im + (x.val.im - a.val.im) := by simp [b]
    refine ⟨b, ?_, ?_⟩
    · have hh := sqdist x b
      rw [hbr, hbi] at hh
      nlinarith [dist_nonneg (x := x) (y := b)]
    · have hh := sqdist a b
      rw [hbr, hbi] at hh
      nlinarith [dist_nonneg (x := a) (y := b)]

private theorem centered_map (f : H ≃ᵢ H) (x : H) (r : ℝ) (h : centered x r) : centered (f x) r := by
  intro a ha
  have ha' : dist x (f.symm a) = r := by rw [← f.dist_eq, f.apply_symm_apply, ha]
  obtain ⟨b, hb, hab⟩ := h (f.symm a) ha'
  refine ⟨f b, by simpa only [f.dist_eq] using hb, ?_⟩
  calc
    dist a (f b) = dist (f (f.symm a)) (f b) := by rw [f.apply_symm_apply]
    _ = 2 * r := by rw [f.dist_eq, hab]

private theorem orbits (z w : H) : (∃ f : H ≃ᵢ H, f z = w) ↔ z.val.re = w.val.re := by
  constructor
  · rintro ⟨f, rfl⟩
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hc := (centered_iff (f z) z.val.re z.property.le).2 h
      have hh := centered_map f.symm (f z) z.val.re hc
      rw [f.symm_apply_apply] at hh
      exact (lt_irrefl _) ((centered_iff z z.val.re z.property.le).1 hh)
    · have hc := (centered_iff z (f z).val.re (f z).property.le).2 h
      exact (lt_irrefl _) ((centered_iff (f z) (f z).val.re (f z).property.le).1 (centered_map f z _ hc))
  · intro h
    let t := w.val.im - z.val.im
    refine ⟨⟨⟨flow t, flow (-t), ?_, ?_⟩, flow_iso t⟩, ?_⟩
    · intro a
      rw [← flow_add, neg_add_cancel, flow_zero]
    · intro a
      rw [← flow_add, add_neg_cancel, flow_zero]
    · apply Subtype.ext
      apply Complex.ext
      · simpa [flow, Complex.mul_re] using h
      · simp [flow, Complex.mul_im, t]

theorem OMA.solution : type_of% @OMA.S_mo_277371.main := by
  refine ⟨flow_iso, flow_zero, flow_add, orbits, ?_⟩
  intro z
  let w : H := ⟨z.val + 1, by simp [Complex.add_re]; linarith [z.property]⟩
  refine ⟨w, by simp [w], ?_⟩
  rw [orbits]
  simp [w, Complex.add_re]
