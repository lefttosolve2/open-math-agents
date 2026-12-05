import OMAStatements.S_arxiv_2610_04103
import Mathlib
open OMA.S_arxiv_2610_04103 in
theorem exps_2610 (z s : ℂ) (h : Complex.exp z * (1 - Complex.exp (-s)) = 1) :
    Complex.exp z ≠ 0 ∧ Complex.exp z ≠ 1 ∧
      Complex.exp (ipi - z + s) = 1 / (1 - Complex.exp z) ∧
      Complex.exp (-s) = 1 - 1 / Complex.exp z := by
  have hE : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have hT : Complex.exp s ≠ 0 := Complex.exp_ne_zero s
  rw [Complex.exp_neg] at h
  have h1 : Complex.exp z ≠ 1 := by
    intro h1
    rw [h1] at h
    have : (Complex.exp s)⁻¹ = 0 := by linear_combination -h
    exact inv_ne_zero hT this
  have h1' : 1 - Complex.exp z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hc : Complex.exp z * Complex.exp s - Complex.exp z = Complex.exp s := by
    field_simp at h
    linear_combination h
  refine ⟨hE, h1, ?_, ?_⟩
  · have hp : Complex.exp ipi = -1 := by
      unfold ipi
      exact Complex.exp_pi_mul_I
    rw [Complex.exp_add, Complex.exp_sub, hp, div_mul_eq_mul_div, div_eq_div_iff hE h1']
    linear_combination hc
  · rw [Complex.exp_neg, ← eq_one_div_of_mul_eq_one_right h]
    ring

theorem lin_2610 {n : ℕ} (G H J : OMA.S_arxiv_2610_04103.Vec n →ₗ[ℂ] OMA.S_arxiv_2610_04103.Vec n)
    (P R Q S K e w₁ w₂ : OMA.S_arxiv_2610_04103.Vec n) (c u : ℂ)
    (h1 : (G - H) P - (J - H) R = K - H (fun _ => 1))
    (h2 : (G - H) Q - (J - H) S = e)
    (hw : (G - H) w₁ - (J - H) w₂ = 0) :
    G (c • P + u • Q + w₁) + H ((fun _ => c) - (c • P + u • Q + w₁) + (c • R + u • S + w₂))
      + J (-(c • R + u • S + w₂)) = c • K + u • e := by
  have hc : (fun _ => c : OMA.S_arxiv_2610_04103.Vec n) = c • (fun _ => (1:ℂ)) := by
    funext i; simp
  rw [hc]
  simp only [LinearMap.sub_apply, map_add, map_sub, map_neg, map_smul] at h1 h2 hw ⊢
  linear_combination (norm := module) c • h1 + u • h2 + hw

open OMA.S_arxiv_2610_04103 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04103.main := by
  intro n F _ _ G H J Φ κ u p₀ r₀ q r
  intro A B e η a b h1 h2
  have hhom : ∀ w : Vec n × Vec n, w ∈ homogeneous G H J ↔ A w.1 - B w.2 = 0 := by
    intro w
    simp only [homogeneous, LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.neg_apply]
    rw [← sub_eq_add_neg]
  have key : ∀ w : Vec n × Vec n, A w.1 - B w.2 = 0 →
      G (a + w.1) + H ((fun _ => ipi) - (a + w.1) + (b + w.2)) + J (-(b + w.2)) =
        ipi • (fun i => (κ i : ℂ)) + u • e := by
    intro w hw
    have := lin_2610 G H J (fun i => (p₀ i : ℂ)) (fun i => (r₀ i : ℂ)) (fun i => (q i : ℂ))
      (fun i => (r i : ℂ)) (fun i => (κ i : ℂ)) e w.1 w.2 ipi u h1 h2 hw
    simpa [a, b, add_assoc] using this
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hw := (hhom _).1 (Φ x).2
    refine ⟨?_, key _ hw, ?_⟩
    · funext i; simp [liftTriple]; ring
    · intro i
      have := exps_2610 _ _ (hx i)
      simpa [liftTriple] using this
  · intro x _ y _ hxy
    simp only [liftTriple, Prod.mk.injEq] at hxy
    apply Φ.injective
    apply Subtype.ext
    apply Prod.ext
    · simpa using hxy.1
    · have := hxy.2.2
      simpa using this
  · intro v hv
    obtain ⟨hs, hl, he⟩ := hv
    have hmem : (v.1 - a, -v.2.2 - b) ∈ homogeneous G H J := by
      rw [hhom]
      have hv2 : v.2.1 = (fun _ => ipi) - v.1 - v.2.2 := by
        rw [← hs]; abel
      have k0 := key (0, 0) (by simp)
      rw [hv2] at hl
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at k0
      rw [← k0] at hl
      simp only [A, B, LinearMap.sub_apply, map_add, map_sub, map_neg] at hl ⊢
      linear_combination (norm := module) hl
    refine ⟨Φ.symm ⟨_, hmem⟩, ?_, ?_⟩
    · intro i
      simp only [LinearEquiv.apply_symm_apply]
      have h := he i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, add_sub_cancel, neg_neg,
        add_neg_cancel_left] at h ⊢
      rw [h.2.2.2]
      field_simp [h.1]
      ring
    · simp only [LinearEquiv.apply_symm_apply, liftTriple]
      ext i
      · simp
      · have := congrFun hs i
        simp at this ⊢
        linear_combination -this
      · simp
