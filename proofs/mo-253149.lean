import OMAStatements.S_mo_253149

open LaurentPolynomial

private lemma coeff_mul_eq (f g : LaurentPolynomial ℂ) (n : ℤ) :
    (f * g).coeff n =
      ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support, if a + b = n then f.coeff a * g.coeff b else 0 := by
  rw [AddMonoidAlgebra.coeff_mul]
  rfl

private lemma coeff_mul_max (f g : LaurentPolynomial ℂ)
    (hf : f.coeff.support.Nonempty) (hg : g.coeff.support.Nonempty) :
    (f * g).coeff (f.coeff.support.max' hf + g.coeff.support.max' hg) =
      f.coeff (f.coeff.support.max' hf) * g.coeff (g.coeff.support.max' hg) := by
  rw [coeff_mul_eq]
  let Mf := f.coeff.support.max' hf
  let Mg := g.coeff.support.max' hg
  have hMf : Mf ∈ f.coeff.support := Finset.max'_mem _ hf
  have hMg : Mg ∈ g.coeff.support := Finset.max'_mem _ hg
  rw [Finset.sum_eq_single Mf]
  · rw [Finset.sum_eq_single Mg]
    · simp only [Mf, Mg, ↓reduceIte]
    · intro b hb hne
      have hble : b ≤ Mg := Finset.le_max' _ b hb
      have hneq : Mf + b ≠ f.coeff.support.max' hf + g.coeff.support.max' hg := by
        dsimp only [Mf, Mg] at hble hne ⊢; omega
      simp [hneq]
    · intro h; exact absurd hMg h
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b hb
    have hale : a ≤ Mf := Finset.le_max' _ a ha
    have hble : b ≤ Mg := Finset.le_max' _ b hb
    have hneq : a + b ≠ f.coeff.support.max' hf + g.coeff.support.max' hg := by
      dsimp only [Mf, Mg] at hale hble hne ⊢; omega
    simp [hneq]
  · intro h; exact absurd hMf h

private lemma coeff_mul_min (f g : LaurentPolynomial ℂ)
    (hf : f.coeff.support.Nonempty) (hg : g.coeff.support.Nonempty) :
    (f * g).coeff (f.coeff.support.min' hf + g.coeff.support.min' hg) =
      f.coeff (f.coeff.support.min' hf) * g.coeff (g.coeff.support.min' hg) := by
  rw [coeff_mul_eq]
  let mf := f.coeff.support.min' hf
  let mg := g.coeff.support.min' hg
  have hmf : mf ∈ f.coeff.support := Finset.min'_mem _ hf
  have hmg : mg ∈ g.coeff.support := Finset.min'_mem _ hg
  rw [Finset.sum_eq_single mf]
  · rw [Finset.sum_eq_single mg]
    · simp only [mf, mg, ↓reduceIte]
    · intro b hb hne
      have hble : mg ≤ b := Finset.min'_le _ b hb
      have hneq : mf + b ≠ f.coeff.support.min' hf + g.coeff.support.min' hg := by
        dsimp only [mf, mg] at hble hne ⊢; omega
      simp [hneq]
    · intro h; exact absurd hmg h
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b hb
    have hale : mf ≤ a := Finset.min'_le _ a ha
    have hble : mg ≤ b := Finset.min'_le _ b hb
    have hneq : a + b ≠ f.coeff.support.min' hf + g.coeff.support.min' hg := by
      dsimp only [mf, mg] at hale hble hne ⊢; omega
    simp [hneq]
  · intro h; exact absurd hmf h

theorem OMA.solution : type_of% @OMA.S_mo_253149.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨T 1, isUnit_T 1, fun c hc => ?_⟩
    have h1 := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 1) hc
    simp at h1
  · rintro f ⟨u, rfl⟩ ⟨c, hc0, hinv⟩
    let g : LaurentPolynomial ℂ := (u⁻¹ : (LaurentPolynomial ℂ)ˣ)
    have hfg : (u : LaurentPolynomial ℂ) * g = 1 := u.mul_inv
    have hf0 : (u : LaurentPolynomial ℂ) ≠ 0 := u.ne_zero
    have hg0 : g ≠ 0 := u⁻¹.ne_zero
    have hf_ne : (u : LaurentPolynomial ℂ).coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact hf0 (LaurentPolynomial.ext fun n => by simp [h0])
    have hg_ne : g.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact hg0 (LaurentPolynomial.ext fun n => by simp [h0])
    let Mf := (u : LaurentPolynomial ℂ).coeff.support.max' hf_ne
    let mf := (u : LaurentPolynomial ℂ).coeff.support.min' hf_ne
    let Mg := g.coeff.support.max' hg_ne
    let mg := g.coeff.support.min' hg_ne
    have hMf_nz : (u : LaurentPolynomial ℂ).coeff Mf ≠ 0 :=
      Finsupp.mem_support_iff.mp (Finset.max'_mem _ hf_ne)
    have hMg_nz : g.coeff Mg ≠ 0 :=
      Finsupp.mem_support_iff.mp (Finset.max'_mem _ hg_ne)
    have hmf_nz : (u : LaurentPolynomial ℂ).coeff mf ≠ 0 :=
      Finsupp.mem_support_iff.mp (Finset.min'_mem _ hf_ne)
    have hmg_nz : g.coeff mg ≠ 0 :=
      Finsupp.mem_support_iff.mp (Finset.min'_mem _ hg_ne)
    have hMsum : Mf + Mg = 0 := by
      have h1 := coeff_mul_max (u : LaurentPolynomial ℂ) g hf_ne hg_ne
      rw [hfg] at h1
      by_contra hne
      have hzero : (1 : LaurentPolynomial ℂ).coeff (Mf + Mg) = 0 := by
        rw [show (1 : LaurentPolynomial ℂ) = C 1 from rfl, C_apply]
        simp [hne]
      rw [hzero] at h1
      exact mul_ne_zero hMf_nz hMg_nz h1.symm
    have hmsum : mf + mg = 0 := by
      have h1 := coeff_mul_min (u : LaurentPolynomial ℂ) g hf_ne hg_ne
      rw [hfg] at h1
      by_contra hne
      have hzero : (1 : LaurentPolynomial ℂ).coeff (mf + mg) = 0 := by
        rw [show (1 : LaurentPolynomial ℂ) = C 1 from rfl, C_apply]
        simp [hne]
      rw [hzero] at h1
      exact mul_ne_zero hmf_nz hmg_nz h1.symm
    have hmf_le_Mf : mf ≤ Mf := Finset.min'_le _ Mf (Finset.max'_mem _ hf_ne)
    have hmg_le_Mg : mg ≤ Mg := Finset.min'_le _ Mg (Finset.max'_mem _ hg_ne)
    have hmf_eq_Mf : mf = Mf := by omega
    have hsupp_eq : ∀ k ∈ (u : LaurentPolynomial ℂ).coeff.support, k = Mf := by
      intro k hk
      have h1 : mf ≤ k := Finset.min'_le _ k hk
      have h2 : k ≤ Mf := Finset.le_max' _ k hk
      omega
    have hinv_coeff := congrArg (fun p : LaurentPolynomial ℂ => p.coeff (-Mf)) hinv
    rw [invert_apply, neg_neg, ← smul_eq_C_mul] at hinv_coeff
    change (u : LaurentPolynomial ℂ).coeff Mf = c * (u : LaurentPolynomial ℂ).coeff (-Mf) at hinv_coeff
    have hneg_nz : (u : LaurentPolynomial ℂ).coeff (-Mf) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hinv_coeff
      exact hMf_nz hinv_coeff
    have hneg_mem : -Mf ∈ (u : LaurentPolynomial ℂ).coeff.support :=
      Finsupp.mem_support_iff.mpr hneg_nz
    have hneg_eq : -Mf = Mf := hsupp_eq (-Mf) hneg_mem
    have hMf0 : Mf = 0 := by omega
    refine ⟨(u : LaurentPolynomial ℂ).coeff 0, hMf0 ▸ hMf_nz, ?_⟩
    ext k
    rw [C_apply]
    split_ifs with hk
    · subst hk; rfl
    · by_contra hnz
      have hkmem : k ∈ (u : LaurentPolynomial ℂ).coeff.support := Finsupp.mem_support_iff.mpr hnz
      have := hsupp_eq k hkmem
      omega
