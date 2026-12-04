import OMAStatements.S_arxiv_2610_04103
import Mathlib

open OMA.S_arxiv_2610_04103

theorem exp_ipi : Complex.exp ipi = -1 := by
  unfold ipi
  exact Complex.exp_pi_mul_I

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04103.main := by
  intro n F _ _ G H J Φ κ u p₀ r₀ q r A B e η a b hη he
  have hc : (fun _ : Fin (n + 1) => ipi) = ipi • (fun _ : Fin (n + 1) => (1 : ℂ)) := by
    funext i
    simp
  have hmem : ∀ x : F, (G (Φ x).val.1 - H (Φ x).val.1) - (J (Φ x).val.2 - H (Φ x).val.2) = 0 := by
    intro x
    have h := (Φ x).property
    simp only [homogeneous, LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.sub_apply,
      LinearMap.neg_apply] at h
    rw [← h]
    abel
  have hη' : (G (fun i => (p₀ i : ℂ)) - H (fun i => (p₀ i : ℂ))) -
      (J (fun i => (r₀ i : ℂ)) - H (fun i => (r₀ i : ℂ))) =
      (fun i => (κ i : ℂ)) - H (fun _ => 1) := hη
  have he' : (G (fun i => (q i : ℂ)) - H (fun i => (q i : ℂ))) -
      (J (fun i => (r i : ℂ)) - H (fun i => (r i : ℂ))) = Pi.single (Fin.last n) 1 := he
  have hab : (G a - H a) - (J b - H b) =
      ipi • ((fun i => (κ i : ℂ)) - H (fun _ => 1)) + u • (Pi.single (Fin.last n) 1 : Vec n) := by
    simp only [a, b, map_add, map_smul]
    linear_combination (norm := module) ipi • hη' + u • he'
  have hH1 : H (fun _ : Fin (n + 1) => ipi) = ipi • H (fun _ => 1) := by
    rw [hc, map_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_, ?_⟩
    · simp only [liftTriple]
      abel
    · have hm := hmem x
      simp only [liftTriple, map_add, map_sub, map_neg]
      rw [hH1]
      linear_combination (norm := module) hab + hm
    · intro i
      have hxi := hx i
      simp only [liftTriple, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hxi ⊢
      set Z := a i + ((Φ x).val.1) i with hZ
      set S := b i + ((Φ x).val.2) i with hS
      have hz : Complex.exp Z ≠ 0 := Complex.exp_ne_zero _
      have hs : Complex.exp S ≠ 0 := Complex.exp_ne_zero _
      rw [Complex.exp_neg] at hxi
      have hss : Complex.exp S * (Complex.exp S)⁻¹ = 1 := mul_inv_cancel₀ hs
      have key : Complex.exp S * (Complex.exp Z - 1) = Complex.exp Z := by
        linear_combination (Complex.exp S) * hxi + (Complex.exp Z) * hss
      have hz1 : Complex.exp Z ≠ 1 := by
        intro h1
        rw [h1, sub_self, mul_zero] at key
        exact one_ne_zero key.symm
      have hz1' : 1 - Complex.exp Z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
      have hzm1 : Complex.exp Z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have hsZ : Complex.exp S = Complex.exp Z / (Complex.exp Z - 1) := by
        rw [eq_div_iff hzm1]
        exact key
      refine ⟨hz, hz1, ?_, ?_⟩
      · rw [Complex.exp_add, Complex.exp_sub, exp_ipi, hsZ]
        field_simp
        ring
      · rw [Complex.exp_neg, hsZ]
        field_simp
  · intro x _ y _ hxy
    simp only [liftTriple, Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    apply Φ.injective
    apply Subtype.ext
    apply Prod.ext
    · exact add_left_cancel h1
    · exact add_left_cancel (neg_inj.mp h3)
  · intro v hv
    obtain ⟨hsum, hk, hexp⟩ := hv
    have hv2 : v.2.1 = (fun _ => ipi) - v.1 - v.2.2 := by
      rw [← hsum]
      abel
    have hpr : (v.1 - a, -v.2.2 - b) ∈ homogeneous G H J := by
      simp only [homogeneous, LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.sub_apply,
        LinearMap.neg_apply]
      rw [hv2] at hk
      simp only [map_add, map_sub, map_neg] at hk ⊢
      rw [hH1] at hk
      linear_combination (norm := module) hk - hab
    refine ⟨Φ.symm ⟨(v.1 - a, -v.2.2 - b), hpr⟩, ?_, ?_⟩
    · intro i
      simp only [LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      obtain ⟨hz, -, -, h3⟩ := hexp i
      have e1 : a i + (v.1 i - a i) = v.1 i := by ring
      have e2 : -(b i + (-v.2.2 i - b i)) = v.2.2 i := by ring
      rw [e1, e2, h3]
      field_simp
      ring
    · simp only [LinearEquiv.apply_symm_apply, liftTriple]
      ext
      · simp
      · rw [hv2]
        simp only [Prod.snd, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
        ring
      · simp
