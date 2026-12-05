import OMAStatements.S_arxiv_2610_04103

open OMA.S_arxiv_2610_04103

namespace OMA.P_arxiv_2610_04103

theorem geq {n : ℕ} (G H J : Vec n →ₗ[ℂ] Vec n) (Z S c : Vec n) :
    G Z + H (c - Z + S) + J (-S) = (G - H) Z - (J - H) S + H c := by
  simp only [map_add, map_sub, map_neg, LinearMap.sub_apply]
  abel

theorem hHc {n : ℕ} (H : Vec n →ₗ[ℂ] Vec n) :
    H (fun _ => ipi : Vec n) = ipi • H (fun _ => (1 : ℂ) : Vec n) := by
  rw [← map_smul]
  congr 1
  ext i
  simp

theorem expfacts (E T : ℂ) (hE0 : E ≠ 0) (hT0 : T ≠ 0) (hx : E * (1 - T⁻¹) = 1) :
    E ≠ 1 ∧ (-1 / E) * T = 1 / (1 - E) ∧ T⁻¹ = 1 - 1 / E := by
  have hT : T * T⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hET : E * T - E = T := by linear_combination T * hx + E * hT
  have hE1 : E ≠ 1 := by
    intro h
    rw [h] at hET
    exact one_ne_zero (show (1 : ℂ) = 0 by linear_combination -hET)
  have h1E : 1 - E ≠ 0 := fun h => hE1 (by linear_combination -h)
  refine ⟨hE1, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_eq_div_iff hE0 h1E]
    linear_combination hET
  · rw [eq_sub_iff_add_eq, inv_eq_one_div, div_add_div _ _ hT0 hE0,
      div_eq_one_iff_eq (mul_ne_zero hT0 hE0)]
    linear_combination -hET

end OMA.P_arxiv_2610_04103

open OMA.P_arxiv_2610_04103 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04103.main := by
  intro n F _ _ G H J Φ κ u p₀ r₀ q r A B e η a b h1 h2
  have hab : A a - B b = ipi • η + u • e := by
    simp only [a, b, map_add, map_smul]
    rw [← h1, ← h2]
    simp only [smul_sub]
    abel
  have hΦ : ∀ x : F, A (Φ x).val.1 - B (Φ x).val.2 = 0 := by
    intro x
    have h := LinearMap.mem_ker.1 (Φ x).2
    rw [LinearMap.coprod_apply, LinearMap.neg_apply] at h
    rw [sub_eq_add_neg]
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hx' : ∀ i, Complex.exp ((a + (Φ x).val.1) i) *
        (1 - Complex.exp (-((b + (Φ x).val.2) i))) = 1 := hx
    show _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · show (a + (Φ x).val.1) + ((fun _ => ipi) - (a + (Φ x).val.1) + (b + (Φ x).val.2))
        + -(b + (Φ x).val.2) = (fun _ => ipi)
      abel
    · show G (a + (Φ x).val.1) + H ((fun _ => ipi) - (a + (Φ x).val.1) + (b + (Φ x).val.2))
        + J (-(b + (Φ x).val.2)) = ipi • (fun i => (κ i : ℂ)) + u • e
      rw [geq, hHc]
      show A (a + (Φ x).val.1) - B (b + (Φ x).val.2) + ipi • H (fun _ => (1 : ℂ)) = _
      rw [map_add A a, map_add B b]
      have e1 : A a + A (Φ x).val.1 - (B b + B (Φ x).val.2) + ipi • H (fun _ => (1 : ℂ))
          = (A a - B b) + (A (Φ x).val.1 - B (Φ x).val.2) + ipi • H (fun _ => (1 : ℂ)) := by
        abel
      rw [e1, hab, hΦ]
      simp only [η, smul_sub]
      abel
    · intro i
      have hf := expfacts (Complex.exp ((a + (Φ x).val.1) i))
        (Complex.exp ((b + (Φ x).val.2) i)) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
        (by rw [← Complex.exp_neg]; exact hx' i)
      refine ⟨Complex.exp_ne_zero _, hf.1, ?_, ?_⟩
      · show Complex.exp (ipi - (a + (Φ x).val.1) i + (b + (Φ x).val.2) i) = _
        rw [Complex.exp_add, Complex.exp_sub, ipi, Complex.exp_pi_mul_I]
        exact hf.2.1
      · show Complex.exp (-((b + (Φ x).val.2) i)) = _
        rw [Complex.exp_neg]
        exact hf.2.2
  · intro x _ y _ h
    have h1' : a + (Φ x).val.1 = a + (Φ y).val.1 := congrArg Prod.fst h
    have h3' : -(b + (Φ x).val.2) = -(b + (Φ y).val.2) := congrArg (fun v => v.2.2) h
    have k1 := add_left_cancel h1'
    have k2 := add_left_cancel (neg_injective h3')
    exact Φ.injective (Subtype.ext (Prod.ext k1 k2))
  · intro v hv
    obtain ⟨hsum, hG, hexp⟩ := hv
    have e1 : (fun _ => ipi) - v.1 + -v.2.2 = v.2.1 := by
      rw [← hsum]; abel
    have hg := geq G H J v.1 (-v.2.2) (fun _ => ipi)
    rw [e1, neg_neg, hG, hHc] at hg
    have hAB : A v.1 - B (-v.2.2) =
        ipi • (fun i => (κ i : ℂ)) + u • e - ipi • H (fun _ => (1 : ℂ)) := by
      rw [hg]
      show _ = A v.1 - B (-v.2.2) + ipi • H (fun _ => (1 : ℂ)) - ipi • H (fun _ => (1 : ℂ))
      abel
    have hmem : (v.1 - a, -v.2.2 - b) ∈ homogeneous G H J := by
      refine LinearMap.mem_ker.2 ?_
      rw [LinearMap.coprod_apply, LinearMap.neg_apply]
      show A (v.1 - a) + -(B (-v.2.2 - b)) = 0
      rw [map_sub A v.1 a, map_sub B (-v.2.2) b]
      have e2 : A v.1 - A a + -(B (-v.2.2) - B b) = (A v.1 - B (-v.2.2)) - (A a - B b) := by
        abel
      rw [e2, hAB, hab]
      simp only [η, smul_sub]
      abel
    obtain ⟨x, hx⟩ : ∃ x : F, (Φ x).val = (v.1 - a, -v.2.2 - b) :=
      ⟨Φ.symm ⟨_, hmem⟩, by rw [LinearEquiv.apply_symm_apply]⟩
    have hZ : a + (Φ x).val.1 = v.1 := by
      rw [hx]
      show a + (v.1 - a) = v.1
      abel
    have hS : b + (Φ x).val.2 = -v.2.2 := by
      rw [hx]
      show b + (-v.2.2 - b) = -v.2.2
      abel
    refine ⟨x, ?_, ?_⟩
    · show ∀ i, Complex.exp ((a + (Φ x).val.1) i) *
        (1 - Complex.exp (-((b + (Φ x).val.2) i))) = 1
      rw [hZ, hS]
      intro i
      obtain ⟨h0, -, -, h4⟩ := hexp i
      show Complex.exp (v.1 i) * (1 - Complex.exp (-(-(v.2.2 i)))) = 1
      rw [neg_neg, h4]
      field_simp
      ring
    · show liftTriple (a + (Φ x).val.1) (b + (Φ x).val.2) = v
      rw [hZ, hS]
      unfold liftTriple
      exact Prod.ext rfl (Prod.ext e1 (neg_neg _))
