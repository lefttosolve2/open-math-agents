import OMAStatements.S_arxiv_2610_04103

namespace OMA.X_arxiv_2610_04103

open OMA.S_arxiv_2610_04103

theorem exp_ipi : Complex.exp ipi = -1 := by
  unfold ipi; exact Complex.exp_pi_mul_I

theorem const_ipi (n : ℕ) : (fun _ : Fin (n + 1) => ipi) = ipi • (fun _ : Fin (n + 1) => (1 : ℂ)) := by
  funext i; simp

theorem expPart (z s : ℂ) (h : Complex.exp z * (1 - Complex.exp (-s)) = 1) :
    Complex.exp z ≠ 0 ∧ Complex.exp z ≠ 1 ∧
      Complex.exp (ipi - z + s) = 1 / (1 - Complex.exp z) ∧
      Complex.exp (-s) = 1 - 1 / Complex.exp z := by
  have hFE : Complex.exp (-s) * Complex.exp s = 1 := by
    rw [← Complex.exp_add]; simp
  have hEinv : (Complex.exp z)⁻¹ = 1 - Complex.exp (-s) := inv_eq_of_mul_eq_one_right h
  have hE1 : Complex.exp z ≠ 1 := by
    intro h1
    rw [h1, one_mul] at h
    have : Complex.exp (-s) = 0 := by linear_combination -h
    exact Complex.exp_ne_zero _ this
  refine ⟨Complex.exp_ne_zero _, hE1, ?_, ?_⟩
  · have h1E : (1 : ℂ) - Complex.exp z ≠ 0 := sub_ne_zero.mpr (Ne.symm hE1)
    rw [eq_div_iff h1E, Complex.exp_add, Complex.exp_sub, exp_ipi, div_eq_mul_inv, hEinv]
    linear_combination Complex.exp s * h + hFE
  · rw [one_div, hEinv]; ring

end OMA.X_arxiv_2610_04103

open OMA.S_arxiv_2610_04103 OMA.X_arxiv_2610_04103 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04103.main := by
  intro n F _ _ G H J Φ κ u p₀ r₀ q r A B e η a b h1 h2
  have hab : A a - B b = ipi • (fun i => (κ i : ℂ)) - ipi • H (fun _ => 1) + u • e := by
    simp only [a, b, map_add, map_smul]
    have h1' := congrArg (fun v => ipi • v) h1
    have h2' := congrArg (fun v => u • v) h2
    simp only [η, smul_sub] at h1' h2'
    rw [← h2', ← h1']
    module
  have hlin : ∀ Z S : Vec n, A Z - B S = A a - B b →
      G Z + H ((fun _ => ipi) - Z + S) + J (-S) = ipi • (fun i => (κ i : ℂ)) + u • e := by
    intro Z S hZS
    rw [hab] at hZS
    have hZS' : G Z - H Z - (J S - H S) = ipi • (fun i => (κ i : ℂ)) - ipi • H (fun _ => 1) + u • e := by
      simpa [A, B] using hZS
    rw [const_ipi, map_add, map_sub, map_smul, map_neg]
    rw [← sub_eq_zero] at hZS' ⊢
    rw [← hZS']
    module
  have hhom : ∀ x : F, A (Φ x).val.1 - B (Φ x).val.2 = 0 := by
    intro x
    have hk := (Φ x).property
    simp only [homogeneous, LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.neg_apply] at hk
    simp only [A, B]
    rw [sub_eq_add_neg]; exact hk
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    set Z := a + (Φ x).val.1 with hZ
    set S := b + (Φ x).val.2 with hS
    refine ⟨?_, ?_, ?_⟩
    · simp only [liftTriple]; abel
    · simp only [liftTriple]
      apply hlin
      simp only [map_add]
      linear_combination (norm := module) hhom x
    · intro i
      simp only [liftTriple, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      exact expPart _ _ (hx i)
  · intro x _ y _ hxy
    simp only [liftTriple, Prod.mk.injEq] at hxy
    obtain ⟨h1', -, h3'⟩ := hxy
    have e1 : (Φ x).val.1 = (Φ y).val.1 := add_left_cancel h1'
    have e2 : (Φ x).val.2 = (Φ y).val.2 := add_left_cancel (neg_inj.mp h3')
    apply Φ.injective
    exact Subtype.ext (Prod.ext e1 e2)
  · rintro ⟨v1, v2, v3⟩ ⟨hsum, hl, hexp⟩
    simp only at hsum hl hexp
    have hmem : (v1 - a, -v3 - b) ∈ homogeneous G H J := by
      simp only [homogeneous, LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.neg_apply]
      have hv2 : v2 = (fun _ => ipi) - v1 - v3 := by
        rw [← hsum]; abel
      rw [hv2] at hl
      rw [const_ipi, map_sub, map_sub, map_smul] at hl
      rw [← sub_eq_add_neg]
      have key : A v1 - B (-v3) = A a - B b := by
        rw [hab]
        simp only [A, B, LinearMap.sub_apply, map_neg]
        linear_combination (norm := module) hl
      have : (G - H) (v1 - a) - (J - H) (-v3 - b) = A v1 - B (-v3) - (A a - B b) := by
        simp only [A, B, map_sub]; abel
      rw [this, key, sub_self]
    refine ⟨Φ.symm ⟨(v1 - a, -v3 - b), hmem⟩, ?_, ?_⟩
    · intro i
      simp only [LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      have hv : a i + (v1 i - a i) = v1 i := by ring
      have hw : b i + (-v3 i - b i) = -v3 i := by ring
      rw [hv, hw, neg_neg, (hexp i).2.2.2]
      have := (hexp i).1
      field_simp
      ring
    · simp only [LinearEquiv.apply_symm_apply, liftTriple]
      have hv2 : v2 = (fun _ => ipi) - v1 - v3 := by
        rw [← hsum]; abel
      rw [hv2]
      simp only [add_sub_cancel, Prod.mk.injEq, neg_neg]
      refine ⟨trivial, ?_, trivial⟩
      abel
