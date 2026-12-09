import OMAStatements.S_mo_426714

namespace OMA.P_mo_426714

open OMA.S_mo_426714
open scoped BigOperators

noncomputable section

/-! ### Section A: Complex Representation Ring `R(U(n)) ≅ ℤ[λ₁, ..., λₙ, λₙ⁻¹]` -/

private lemma lambdaChar_n_eq (n : ℕ) :
    lambdaChar n n = AddMonoidAlgebra.single (fun _ : Fin n => (1 : ℤ)) (1 : ℤ) := by
  unfold lambdaChar
  have h : Finset.powersetCard n (Finset.univ : Finset (Fin n)) =
      {(Finset.univ : Finset (Fin n))} := by
    simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [h, Finset.sum_singleton]
  simp

private lemma lambdaChar_mul_detInv (n : ℕ) :
    lambdaChar n n * lambdaDetInv n = 1 := by
  rw [lambdaChar_n_eq, lambdaDetInv, AddMonoidAlgebra.single_mul_single, one_mul]
  have h0 : (fun _ : Fin n => (1 : ℤ)) + (fun _ : Fin n => (-1 : ℤ)) = 0 := by
    ext j; simp
  rw [h0]
  rfl

private lemma detInv_mul_lambdaChar (n : ℕ) :
    lambdaDetInv n * lambdaChar n n = 1 := by
  rw [mul_comm, lambdaChar_mul_detInv]

private lemma permAct_single (n : ℕ) (σ : Equiv.Perm (Fin n)) (w : Fin n → ℤ) (c : ℤ) :
    permAct n σ (AddMonoidAlgebra.single w c) =
      AddMonoidAlgebra.single (fun j => w (σ j)) c := by
  simp [permAct, permWeightHom]

private lemma conjInv_single (n : ℕ) (w : Fin n → ℤ) (c : ℤ) :
    conjInv n (AddMonoidAlgebra.single w c) = AddMonoidAlgebra.single (-w) c := by
  simp [conjInv, negWeightHom]

private lemma conjInv_invol (n : ℕ) (f : TorusRing n) :
    conjInv n (conjInv n f) = f := by
  induction f using AddMonoidAlgebra.induction_on with
  | of w =>
      change conjInv n (conjInv n (AddMonoidAlgebra.single w 1)) = AddMonoidAlgebra.single w 1
      simp [conjInv_single]
  | add f g hf hg => simp [map_add, hf, hg]
  | smul r f hf =>
      change conjInv n (conjInv n ((r : ℤ) • f)) = (r : ℤ) • f
      rw [map_zsmul, map_zsmul, hf]

private lemma conjInv_lambdaChar (n i : ℕ) (hi : i ≤ n) :
    conjInv n (lambdaChar n i) = lambdaDetInv n * lambdaChar n (n - i) := by
  unfold lambdaChar lambdaDetInv
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_nbij (fun S => Sᶜ) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hS.2]
  · intro S _ T _ hST
    exact compl_injective hST
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
    refine ⟨Tᶜ, ?_, compl_compl T⟩
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hT.2, Nat.sub_sub_self hi]
  · intro S _
    rw [conjInv_single, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    ext j
    by_cases hj : j ∈ S <;> simp [hj]

private lemma conjInv_lambdaDetInv (n : ℕ) :
    conjInv n (lambdaDetInv n) = lambdaChar n n := by
  rw [lambdaDetInv, conjInv_single, lambdaChar_n_eq]
  have h : -(fun _ : Fin n => (-1 : ℤ)) = (fun _ : Fin n => (1 : ℤ)) := by ext j; simp
  rw [h]

private lemma lambdaChar_mem_complex (n i : ℕ) :
    lambdaChar n i ∈ ComplexRepRing n := by
  intro σ
  unfold lambdaChar
  rw [map_sum]
  refine Finset.sum_nbij (fun S => S.image σ.symm) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injective _ σ.symm.injective, hS.2]⟩
  · intro S _ T _ hST
    have : (S.image σ.symm).image σ = (T.image σ.symm).image σ := congrArg (Finset.image σ) hST
    simpa [Finset.image_image] using this
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
    refine ⟨T.image σ, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ σ.injective, hT.2]⟩
    · simp [Finset.image_image]
  · intro S _
    rw [permAct_single]
    congr 1
    ext j
    have hiff : σ j ∈ S ↔ j ∈ S.image σ.symm := by
      rw [Finset.mem_image]
      constructor
      · intro h; exact ⟨σ j, h, σ.symm_apply_apply j⟩
      · rintro ⟨a, ha, rfl⟩; simpa using ha
    by_cases h : σ j ∈ S
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]

private lemma lambdaDetInv_mem_complex (n : ℕ) :
    lambdaDetInv n ∈ ComplexRepRing n := by
  intro σ
  simp [lambdaDetInv, permAct_single]

/-- Embedding of polynomials `ℤ[t₁, ..., tₙ]` into `TorusRing n`. -/
private def mvToTorus (n : ℕ) : MvPolynomial (Fin n) ℤ →+* TorusRing n :=
  MvPolynomial.eval₂Hom (Int.castRingHom (TorusRing n))
    (fun j => AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : ℤ))

private lemma mvToTorus_monomial (n : ℕ) (d : Fin n →₀ ℕ) (c : ℤ) :
    mvToTorus n (MvPolynomial.monomial d c) =
      AddMonoidAlgebra.single (fun j => (d j : ℤ)) c := by
  rw [mvToTorus, MvPolynomial.eval₂Hom_monomial]
  have hprod :
      (d.prod fun j k => (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : ℤ)) ^ k) =
        AddMonoidAlgebra.single (fun j => (d j : ℤ)) (1 : ℤ) := by
    rw [Finsupp.prod]
    have hpow : ∀ (j : Fin n) (k : ℕ),
        (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : ℤ) : TorusRing n) ^ k =
          AddMonoidAlgebra.single (Pi.single j (k : ℤ)) (1 : ℤ) := by
      intro j k
      induction k with
      | zero =>
          simp only [pow_zero, Nat.cast_zero, Pi.single_zero]
          rfl
      | succ k ih =>
          rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
          congr 1
          ext i
          by_cases hi : i = j <;> simp [hi]
    have hsum : ∀ s : Finset (Fin n),
        (∏ j ∈ s, AddMonoidAlgebra.single (Pi.single j (d j : ℤ)) (1 : ℤ) : TorusRing n) =
          AddMonoidAlgebra.single (∑ j ∈ s, Pi.single j (d j : ℤ)) (1 : ℤ) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp; rfl
      | cons a s ha ih =>
          rw [Finset.prod_cons, ih, AddMonoidAlgebra.single_mul_single, one_mul, Finset.sum_cons]
    simp_rw [hpow, hsum]
    congr 1
    ext j
    rw [Finset.sum_apply]
    by_cases hj : j ∈ d.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro h; exact absurd hj h
    · rw [Finsupp.notMem_support_iff.mp hj, Nat.cast_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbj : b ≠ j := fun h => hj (h ▸ hb)
      simp [hbj.symm]
  rw [hprod]
  have hcast : (Int.castRingHom (TorusRing n) c) = AddMonoidAlgebra.single 0 c := rfl
  rw [hcast, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

private lemma mvToTorus_coeff (n : ℕ) (p : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ) :
    (mvToTorus n p).coeff (fun j => (d j : ℤ)) = MvPolynomial.coeff d p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
      rw [mvToTorus_monomial, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      by_cases h : e = d
      · subst h; simp
      · have hne : (fun j => (e j : ℤ)) ≠ (fun j => (d j : ℤ)) := by
          intro heq
          apply h
          ext j
          exact Int.ofNat.inj (congrFun heq j)
        simp [h, hne]
  | add p q hp hq =>
      simp [map_add, hp, hq]

private lemma mvToTorus_injective (n : ℕ) : Function.Injective (mvToTorus n) := by
  intro p q hpq
  ext d
  rw [← mvToTorus_coeff, ← mvToTorus_coeff, hpq]

private lemma mvToTorus_esymm (n i : ℕ) :
    mvToTorus n (MvPolynomial.esymm (Fin n) ℤ i) = lambdaChar n i := by
  rw [MvPolynomial.esymm, map_sum]
  unfold lambdaChar
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_prod]
  have h : ∀ T : Finset (Fin n),
      (∏ j ∈ T, mvToTorus n (MvPolynomial.X j)) =
        AddMonoidAlgebra.single (fun j => if j ∈ T then (1 : ℤ) else 0) (1 : ℤ) := by
    intro T
    induction T using Finset.cons_induction with
    | empty =>
        simp
        rfl
    | cons a T ha ih =>
        rw [Finset.prod_cons, ih]
        simp only [mvToTorus, MvPolynomial.eval₂Hom_X']
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
        ext j
        by_cases hja : j = a
        · subst hja; simp [ha]
        · by_cases hjT : j ∈ T <;> simp [hja, hjT]
  exact h S

private lemma permAct_mvToTorus (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) ℤ) :
    permAct n σ (mvToTorus n p) = mvToTorus n (MvPolynomial.rename σ.symm p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [mvToTorus]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.rename_X]
      congr 1
      simp only [mvToTorus, MvPolynomial.eval₂Hom_X', permAct_single]
      congr 1
      ext i
      by_cases h : σ i = j
      · have hi : i = σ.symm j := by rw [← h, Equiv.symm_apply_apply]
        simp [h, hi]
      · have hi : i ≠ σ.symm j := fun h' => h (by rw [h', Equiv.apply_symm_apply])
        simp [h, hi]

private lemma lambdaChar_n_pow (n N : ℕ) :
    (lambdaChar n n) ^ N = AddMonoidAlgebra.single (fun _ : Fin n => (N : ℤ)) (1 : ℤ) := by
  induction N with
  | zero =>
      simp only [pow_zero, Nat.cast_zero]
      rfl
  | succ N ih =>
      rw [pow_succ, ih, lambdaChar_n_eq, AddMonoidAlgebra.single_mul_single, one_mul]
      have h : (fun _ : Fin n => (N : ℤ)) + (fun _ : Fin n => (1 : ℤ)) =
          (fun _ : Fin n => ((N + 1 : ℕ) : ℤ)) := by ext j; simp
      rw [h]

private lemma complexRepRing_equiv_loc (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : Localization.Away
        (MvPolynomial.X (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n) :
          MvPolynomial (Fin n) ℤ) ≃+* ComplexRepRing n,
      ∀ i : Fin n,
        (e (algebraMap (MvPolynomial (Fin n) ℤ) _ (MvPolynomial.X i)) : TorusRing n) =
          lambdaChar n (i.1 + 1) := by
  let idxLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let dX : MvPolynomial (Fin n) ℤ := MvPolynomial.X idxLast
  let esymmEquiv := MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)
  let g : MvPolynomial (Fin n) ℤ →+* ComplexRepRing n :=
    MvPolynomial.eval₂Hom (Int.castRingHom (ComplexRepRing n))
      (fun i => ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n (i.1 + 1)⟩)
  have hg_val : ∀ P : MvPolynomial (Fin n) ℤ,
      (g P : TorusRing n) = mvToTorus n (esymmEquiv P).1 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp [g, esymmEquiv, mvToTorus]
    | add P Q hP hQ => simp [map_add, hP, hQ]
    | mul_X P i hP =>
        rw [map_mul, Subring.coe_mul, hP, map_mul, Subalgebra.coe_mul, map_mul]
        congr 1
        simp only [g, MvPolynomial.eval₂Hom_X', esymmEquiv, MvPolynomial.esymmAlgEquiv_apply,
          MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_X]
        exact (mvToTorus_esymm n (i.1 + 1)).symm
  have hg_inj : Function.Injective g := by
    intro P Q hPQ
    have hval : mvToTorus n (esymmEquiv P).1 = mvToTorus n (esymmEquiv Q).1 := by
      rw [← hg_val, ← hg_val, hPQ]
    exact esymmEquiv.injective (Subtype.ext (mvToTorus_injective n hval))
  have hgd : (g dX : TorusRing n) = lambdaChar n n := by
    simp only [g, dX, idxLast, MvPolynomial.eval₂Hom_X']
    have : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [this]
  have hunit : IsUnit (g dX) := by
    rw [isUnit_iff_exists_inv]
    refine ⟨⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩, ?_⟩
    apply Subtype.ext
    change (g dX : TorusRing n) * lambdaDetInv n = 1
    rw [hgd, lambdaChar_mul_detInv]
  let locHom : Localization.Away dX →+* ComplexRepRing n :=
    IsLocalization.Away.lift dX hunit
  have hloc_inj : Function.Injective locHom := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨P, m⟩, hzm⟩ := IsLocalization.surj (Submonoid.powers dX) z
    have hgP : g P = 0 := by
      rw [← IsLocalization.Away.lift_eq (S := Localization.Away dX) dX hunit P]
      change locHom (algebraMap _ _ P) = 0
      rw [← hzm, map_mul, hz, zero_mul]
    have hP0 : P = 0 := hg_inj (by rw [hgP, map_zero])
    rw [hP0, map_zero] at hzm
    have hu : IsUnit (algebraMap (MvPolynomial (Fin n) ℤ) (Localization.Away dX) m.1) :=
      IsLocalization.map_units (Localization.Away dX) m
    obtain ⟨u, hu_eq⟩ := hu
    rw [← hu_eq] at hzm
    have := congrArg (· * (u⁻¹ : (Localization.Away dX)ˣ).1) hzm
    simpa [mul_assoc] using this
  have hloc_surj : Function.Surjective locHom := by
    intro f
    let N : ℕ := f.1.coeff.support.sup fun w => Finset.univ.sup fun j => (w j).natAbs
    let h : ComplexRepRing n := (g dX) ^ N * f
    have h_val : h.1 = AddMonoidAlgebra.single (fun _ : Fin n => (N : ℤ)) (1 : ℤ) * f.1 := by
      change ((g dX) ^ N : ComplexRepRing n).1 * f.1 = _
      rw [Subring.coe_pow, hgd, lambdaChar_n_pow]
    have h_nonneg : ∀ w ∈ h.1.coeff.support, ∀ j : Fin n, 0 ≤ w j := by
      intro w hw j
      rw [h_val] at hw
      let w0 : Fin n → ℤ := fun i => w i - (N : ℤ)
      have hw_eq : (fun _ : Fin n => (N : ℤ)) + w0 = w := by
        ext i; simp [w0]
      have hsupp : w0 ∈ f.1.coeff.support := by
        rw [Finsupp.mem_support_iff] at hw ⊢
        have hc : (AddMonoidAlgebra.single (fun _ : Fin n => (N : ℤ)) (1 : ℤ) * f.1).coeff w =
            f.1.coeff w0 := by
          have := AddMonoidAlgebra.coeff_single_mul_apply f.1 (1 : ℤ)
            (fun _ : Fin n => (N : ℤ)) w
          have hsub : -(fun _ : Fin n => (N : ℤ)) + w = w0 := by
            ext i; simp [w0]; ring
          simpa [one_mul, hsub] using this
        rw [hc] at hw
        exact hw
      have hle1 : (w0 j).natAbs ≤ Finset.univ.sup fun i => (w0 i).natAbs :=
        Finset.le_sup (f := fun i => (w0 i).natAbs) (Finset.mem_univ j)
      have hle2 : (Finset.univ.sup fun i => (w0 i).natAbs) ≤ N :=
        Finset.le_sup (f := fun v => Finset.univ.sup fun i => (v i).natAbs) hsupp
      have hle : ((w0 j).natAbs : ℤ) ≤ (N : ℤ) :=
        Int.ofNat_le.mpr (le_trans hle1 hle2)
      have habs : -(N : ℤ) ≤ w0 j := by
        have := neg_abs_le (w0 j)
        rw [← Int.natCast_natAbs] at this
        linarith
      simp only [w0] at habs
      linarith
    let p : MvPolynomial (Fin n) ℤ :=
      ∑ w ∈ h.1.coeff.support,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (w j).toNat) (h.1.coeff w)
    have hp_eq : mvToTorus n p = h.1 := by
      simp only [p, map_sum, mvToTorus_monomial]
      have hsum : ∀ w ∈ h.1.coeff.support,
          AddMonoidAlgebra.single
            (fun j => ((Finsupp.equivFunOnFinite.symm (fun i => (w i).toNat)) j : ℤ))
            (h.1.coeff w) =
            AddMonoidAlgebra.single w (h.1.coeff w) := by
        intro w hw
        congr 1
        ext j
        change ((w j).toNat : ℤ) = w j
        exact Int.toNat_of_nonneg (h_nonneg w hw j)
      rw [Finset.sum_congr rfl hsum]
      ext w
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
      simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hw : w ∈ h.1.coeff.support
      · rw [Finset.sum_eq_single w]
        · simp
        · intro b _ hbw; simp [hbw]
        · intro h'; exact absurd hw h'
      · rw [Finsupp.notMem_support_iff.mp hw]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbw : b ≠ w := fun heq => hw (heq ▸ hb)
        simp [hbw]
    have hp_symm : p.IsSymmetric := by
      intro σ
      apply mvToTorus_injective n
      have h1 : permAct n σ.symm (mvToTorus n p) = mvToTorus n (MvPolynomial.rename σ p) := by
        have := permAct_mvToTorus n σ.symm p
        simpa using this
      rw [← h1, hp_eq]
      exact h.2 σ.symm
    let P : MvPolynomial (Fin n) ℤ := esymmEquiv.symm ⟨p, hp_symm⟩
    have hgP : g P = h := by
      apply Subtype.ext
      rw [hg_val]
      simp only [P, AlgEquiv.apply_symm_apply]
      exact hp_eq
    have hpow_mem : dX ^ N ∈ Submonoid.powers dX := ⟨N, rfl⟩
    have hu : IsUnit (algebraMap (MvPolynomial (Fin n) ℤ) (Localization.Away dX) (dX ^ N)) :=
      IsLocalization.map_units (Localization.Away dX) ⟨dX ^ N, hpow_mem⟩
    obtain ⟨u, hu_eq⟩ := hu
    refine ⟨algebraMap _ _ P * (u⁻¹ : (Localization.Away dX)ˣ).1, ?_⟩
    have hmul : locHom (algebraMap _ _ P * (u⁻¹ : (Localization.Away dX)ˣ).1) * (g dX) ^ N =
        f * (g dX) ^ N := by
      have hu_map : locHom u.1 = (g dX) ^ N := by
        rw [hu_eq, IsLocalization.Away.lift_eq, map_pow]
      rw [← hu_map, ← map_mul, mul_assoc, u.inv_mul, mul_one,
        IsLocalization.Away.lift_eq, hgP, hu_map]
      simp [h, mul_comm]
    have hpow_unit : IsUnit ((g dX) ^ N) := hunit.pow N
    obtain ⟨v, hv⟩ := hpow_unit
    rw [← hv] at hmul
    have := congrArg (· * (v⁻¹ : (ComplexRepRing n)ˣ).1) hmul
    simpa [mul_assoc] using this
  refine ⟨RingEquiv.ofBijective locHom ⟨hloc_inj, hloc_surj⟩, ?_⟩
  intro i
  change (locHom (algebraMap _ _ (MvPolynomial.X i)) : TorusRing n) = lambdaChar n (i.1 + 1)
  rw [IsLocalization.Away.lift_eq]
  simp [g]

/-! ### Section B: `UVRing m`, Free `S'_k`-Basis `{u_I}`, and Exact `ℤ`-Module Syzygy Theorem -/

/-- Laurent polynomial ring `ℤ[d, d⁻¹]`. -/
private abbrev LaurentZ : Type := AddMonoidAlgebra ℤ ℤ

/-- Base conjugate-pair ring `UVRing m = ℤ[d, d⁻¹][u₀, ..., u_{m-1}, v₀, ..., v_{m-1}]`. -/
private abbrev UVRing (m : ℕ) : Type := MvPolynomial (Fin m ⊕ Fin m) LaurentZ

/-- Symmetric polynomial base `SBase m = ℤ[s₀, ..., s_m, p₀, ..., p_{m-1}]` (with `p_m = 1`). -/
private abbrev SBase (m : ℕ) : Type := MvPolynomial (Fin (m + 1) ⊕ Fin m) ℤ

private def dElem : LaurentZ := AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)
private def dInvElem : LaurentZ := AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ)

private lemma dElem_mul_dInvElem : dElem * dInvElem = 1 := by
  rw [dElem, dInvElem, AddMonoidAlgebra.single_mul_single, one_mul, add_neg_cancel]
  rfl

private lemma dInvElem_mul_dElem : dInvElem * dElem = 1 := by
  rw [mul_comm, dElem_mul_dInvElem]

private def negIntHom : ℤ →+ ℤ where
  toFun a := -a
  map_zero' := neg_zero
  map_add' := neg_add

private def laurentConj : LaurentZ →+* LaurentZ :=
  AddMonoidAlgebra.mapDomainRingHom ℤ negIntHom

private lemma laurentConj_single (a c : ℤ) :
    laurentConj (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (-a) c := by
  change AddMonoidAlgebra.mapDomain negIntHom (AddMonoidAlgebra.single a c) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

private lemma laurentConj_invol (x : LaurentZ) : laurentConj (laurentConj x) = x := by
  induction x using AddMonoidAlgebra.induction_on with
  | of a =>
      have hof : AddMonoidAlgebra.of ℤ ℤ (Multiplicative.ofAdd a) =
          AddMonoidAlgebra.single a (1 : ℤ) := rfl
      rw [hof, laurentConj_single, laurentConj_single, neg_neg]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx =>
      change laurentConj (laurentConj ((r : ℤ) • x)) = (r : ℤ) • x
      rw [map_zsmul, map_zsmul, hx]

/-- Involution `τ_UV` on `UVRing m` swapping `u_i ↔ v_i` and `d ↔ d⁻¹`. -/
private def uvConj (m : ℕ) : UVRing m →+* UVRing m :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp laurentConj)
    (fun idx => match idx with
      | Sum.inl i => MvPolynomial.X (Sum.inr i)
      | Sum.inr i => MvPolynomial.X (Sum.inl i))

private lemma uvConj_invol (m : ℕ) (f : UVRing m) : uvConj m (uvConj m f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
      simp only [uvConj, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, laurentConj_invol]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f idx hf =>
      rw [map_mul, map_mul, hf]
      cases idx <;> simp [uvConj]

/-- Coordinate `u_i` in `UVRing m` (`i < m`: `X (inl i)`; `i = m`: `C dElem`). -/
private def uvU (m : ℕ) (i : Fin (m + 1)) : UVRing m :=
  if h : i.1 < m then MvPolynomial.X (Sum.inl ⟨i.1, h⟩) else MvPolynomial.C dElem

/-- Coordinate `v_i = τ_UV(u_i)` in `UVRing m` (`i < m`: `X (inr i)`; `i = m`: `C dInvElem`). -/
private def uvV (m : ℕ) (i : Fin (m + 1)) : UVRing m :=
  if h : i.1 < m then MvPolynomial.X (Sum.inr ⟨i.1, h⟩) else MvPolynomial.C dInvElem

private lemma uvConj_uvU (m : ℕ) (i : Fin (m + 1)) : uvConj m (uvU m i) = uvV m i := by
  unfold uvU uvV
  split_ifs with h
  · simp [uvConj]
  · rw [uvConj, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, dElem, dInvElem, laurentConj_single]

private lemma uvConj_uvV (m : ℕ) (i : Fin (m + 1)) : uvConj m (uvV m i) = uvU m i := by
  rw [← uvConj_uvU, uvConj_invol]

/-- Embedding of `SBase m = ℤ[s₀, ..., s_m, p₀, ..., p_{m-1}]` into `UVRing m`. -/
private def sBaseToUV (m : ℕ) : SBase m →+* UVRing m :=
  MvPolynomial.eval₂Hom (Int.castRingHom (UVRing m))
    (fun idx => match idx with
      | Sum.inl i => uvU m i + uvV m i
      | Sum.inr j => MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j))

private lemma sBaseToUV_X_inl (m : ℕ) (i : Fin (m + 1)) :
    sBaseToUV m (MvPolynomial.X (Sum.inl i)) = uvU m i + uvV m i :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)

private lemma sBaseToUV_X_inr (m : ℕ) (j : Fin m) :
    sBaseToUV m (MvPolynomial.X (Sum.inr j)) =
      MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inr j)

private lemma uvConj_X_inl (m : ℕ) (j : Fin m) :
    uvConj m (MvPolynomial.X (Sum.inl j)) = MvPolynomial.X (Sum.inr j) :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inl j)

private lemma uvConj_X_inr (m : ℕ) (j : Fin m) :
    uvConj m (MvPolynomial.X (Sum.inr j)) = MvPolynomial.X (Sum.inl j) :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inr j)

private lemma uvConj_sBaseToUV (m : ℕ) (P : SBase m) :
    uvConj m (sBaseToUV m P) = sBaseToUV m P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have h1 : sBaseToUV m (MvPolynomial.C c) = (c : UVRing m) := by
        rw [sBaseToUV, MvPolynomial.eval₂Hom_C, eq_intCast]
      rw [h1, map_intCast]
  | add P Q hP hQ => rw [(sBaseToUV m).map_add, (uvConj m).map_add, hP, hQ]
  | mul_X P idx hP =>
      rw [(sBaseToUV m).map_mul, (uvConj m).map_mul, hP]
      refine congrArg (sBaseToUV m P * ·) ?_
      cases idx with
      | inl i => rw [sBaseToUV_X_inl, (uvConj m).map_add, uvConj_uvU, uvConj_uvV, add_comm]
      | inr j => rw [sBaseToUV_X_inr, (uvConj m).map_mul, uvConj_X_inl, uvConj_X_inr, mul_comm]

/-- Product `u_I = ∏_{i ∈ I} uvU m i` in `UVRing m`. -/
private def uvUProd (m : ℕ) (I : Finset (Fin (m + 1))) : UVRing m :=
  ∏ i ∈ I, uvU m i

/-- Product `v_I = ∏_{i ∈ I} uvV m i` in `UVRing m`. -/
private def uvVProd (m : ℕ) (I : Finset (Fin (m + 1))) : UVRing m :=
  ∏ i ∈ I, uvV m i

/-! #### Base case `m = 0`: `LaurentZ = ℤ[d, d⁻¹]` is free over `ℤ[s₀]` with basis `{1, d}` -/

private lemma laurent_dElem_mul_coeff (f : LaurentZ) (a : ℤ) :
    (dElem * f).coeff a = f.coeff (a - 1) := by
  have := AddMonoidAlgebra.coeff_single_mul_apply f (1 : ℤ) (1 : ℤ) a
  have hsub : (-1 : ℤ) + a = a - 1 := by ring
  simpa [dElem, one_mul, hsub] using this

private lemma laurent_dInvElem_mul_coeff (f : LaurentZ) (a : ℤ) :
    (dInvElem * f).coeff a = f.coeff (a + 1) := by
  have := AddMonoidAlgebra.coeff_single_mul_apply f (1 : ℤ) (-1 : ℤ) a
  have hsub : (1 : ℤ) + a = a + 1 := add_comm 1 a
  simpa [dInvElem, one_mul, hsub] using this

private lemma laurent_s_pow_max_min (k : ℕ) :
    ((dElem + dInvElem) ^ k).coeff (k : ℤ) = 1 ∧
    ((dElem + dInvElem) ^ k).coeff (-(k : ℤ)) = 1 ∧
    ∀ a : ℤ, ((dElem + dInvElem) ^ k).coeff a ≠ 0 → -(k : ℤ) ≤ a ∧ a ≤ (k : ℤ) := by
  induction k with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp
      · simp
      · intro a ha
        have h1 : (1 : LaurentZ) = AddMonoidAlgebra.single 0 1 := rfl
        rw [pow_zero, h1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at ha
        have ha0 : a = 0 := by by_contra h; exact ha (if_neg (Ne.symm h))
        subst ha0; simp
  | succ k ih =>
      obtain ⟨hmax, hmin, hsupp⟩ := ih
      have hmul : ∀ (f : LaurentZ) (a : ℤ),
          ((dElem + dInvElem) * f).coeff a = f.coeff (a - 1) + f.coeff (a + 1) := by
        intro f a
        rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          laurent_dElem_mul_coeff, laurent_dInvElem_mul_coeff]
      have hstep : (dElem + dInvElem) ^ (k + 1) = (dElem + dInvElem) * (dElem + dInvElem) ^ k := by
        rw [pow_succ']
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep, hmul]
        have hzero : ((dElem + dInvElem) ^ k).coeff (((k + 1 : ℕ) : ℤ) + 1) = 0 := by
          by_contra hne
          have := (hsupp _ hne).2
          push_cast at this
          linarith
        have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
        rw [hsub, hmax, hzero, add_zero]
      · rw [hstep, hmul]
        have hzero : ((dElem + dInvElem) ^ k).coeff (-((k + 1 : ℕ) : ℤ) - 1) = 0 := by
          by_contra hne
          have := (hsupp _ hne).1
          push_cast at this
          linarith
        have hadd : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
        rw [hzero, hadd, hmin, zero_add]
      · intro a ha
        rw [hstep, hmul] at ha
        by_cases h1 : ((dElem + dInvElem) ^ k).coeff (a - 1) ≠ 0
        · have hb := hsupp _ h1
          push_cast; constructor <;> linarith
        · push_neg at h1
          rw [h1, zero_add] at ha
          have hb := hsupp _ ha
          push_cast; constructor <;> linarith

private lemma laurent_eval_poly_bounds (P : Polynomial ℤ) (hP : P ≠ 0) :
    (Polynomial.aeval (dElem + dInvElem) P).coeff (P.natDegree : ℤ) = P.leadingCoeff ∧
    (Polynomial.aeval (dElem + dInvElem) P).coeff (-(P.natDegree : ℤ)) = P.leadingCoeff ∧
    ∀ a : ℤ, (Polynomial.aeval (dElem + dInvElem) P).coeff a ≠ 0 →
      -(P.natDegree : ℤ) ≤ a ∧ a ≤ (P.natDegree : ℤ) := by
  have hexp : Polynomial.aeval (dElem + dInvElem) P =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i) • (dElem + dInvElem) ^ i := by
    rw [Polynomial.aeval_eq_sum_range]
  have hcoeff : ∀ a : ℤ, (Polynomial.aeval (dElem + dInvElem) P).coeff a =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((dElem + dInvElem) ^ i).coeff a := by
    intro a
    rw [hexp, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff, Finset.sum_eq_single P.natDegree]
    · rw [(laurent_s_pow_max_min P.natDegree).1, mul_one, Polynomial.leadingCoeff]
    · intro i hi hne
      have hlt : i < P.natDegree :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      have hz : ((dElem + dInvElem) ^ i).coeff (P.natDegree : ℤ) = 0 := by
        by_contra h
        have := ((laurent_s_pow_max_min i).2.2 _ h).2
        have : (i : ℤ) < (P.natDegree : ℤ) := Int.ofNat_lt.mpr hlt
        linarith
      rw [hz, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  · rw [hcoeff, Finset.sum_eq_single P.natDegree]
    · rw [(laurent_s_pow_max_min P.natDegree).2.1, mul_one, Polynomial.leadingCoeff]
    · intro i hi hne
      have hlt : i < P.natDegree :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      have hz : ((dElem + dInvElem) ^ i).coeff (-(P.natDegree : ℤ)) = 0 := by
        by_contra h
        have := ((laurent_s_pow_max_min i).2.2 _ h).1
        have : (i : ℤ) < (P.natDegree : ℤ) := Int.ofNat_lt.mpr hlt
        linarith
      rw [hz, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  · intro a ha
    rw [hcoeff] at ha
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have hci : ((dElem + dInvElem) ^ i).coeff a ≠ 0 := right_ne_zero_of_mul hne
    have hb := (laurent_s_pow_max_min i).2.2 a hci
    have hle : (i : ℤ) ≤ (P.natDegree : ℤ) :=
      Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    constructor <;> linarith

private lemma laurent_free_linear_indep (P Q : Polynomial ℤ)
    (h : Polynomial.aeval (dElem + dInvElem) P +
        dElem * Polynomial.aeval (dElem + dInvElem) Q = 0) :
    P = 0 ∧ Q = 0 := by
  by_cases hQ : Q = 0
  · subst hQ
    simp only [map_zero, mul_zero, add_zero] at h
    refine ⟨?_, rfl⟩
    by_contra hP
    have hlc := (laurent_eval_poly_bounds P hP).1
    rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hlc
    exact Polynomial.leadingCoeff_ne_zero.mpr hP hlc.symm
  · by_cases hP : P = 0
    · subst hP
      simp only [map_zero, zero_add] at h
      have hQ0 : Polynomial.aeval (dElem + dInvElem) Q = 0 := by
        have h1 := congrArg (dInvElem * ·) h
        rw [← mul_assoc, dInvElem_mul_dElem, one_mul, mul_zero] at h1
        exact h1
      have hlc := (laurent_eval_poly_bounds Q hQ).1
      rw [hQ0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hlc
      exact absurd hlc.symm (Polynomial.leadingCoeff_ne_zero.mpr hQ)
    · exfalso
      obtain ⟨hPmax, hPmin, hPsupp⟩ := laurent_eval_poly_bounds P hP
      obtain ⟨hQmax, _, hQsupp⟩ := laurent_eval_poly_bounds Q hQ
      have hdeg : P.natDegree = Q.natDegree + 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h0 : (Polynomial.aeval (dElem + dInvElem) P +
              dElem * Polynomial.aeval (dElem + dInvElem) Q).coeff ((Q.natDegree : ℤ) + 1) = 0 := by
            rw [h]; simp
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, laurent_dElem_mul_coeff,
            add_sub_cancel_right, hQmax] at h0
          have hP0 : (Polynomial.aeval (dElem + dInvElem) P).coeff ((Q.natDegree : ℤ) + 1) = 0 := by
            by_contra hc
            have := (hPsupp _ hc).2
            have : (P.natDegree : ℤ) < (Q.natDegree : ℤ) + 1 := by exact_mod_cast hlt
            linarith
          rw [hP0, zero_add] at h0
          exact Polynomial.leadingCoeff_ne_zero.mpr hQ h0
        · have h0 : (Polynomial.aeval (dElem + dInvElem) P +
              dElem * Polynomial.aeval (dElem + dInvElem) Q).coeff (P.natDegree : ℤ) = 0 := by
            rw [h]; simp
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, laurent_dElem_mul_coeff, hPmax] at h0
          have hQ0 : (Polynomial.aeval (dElem + dInvElem) Q).coeff ((P.natDegree : ℤ) - 1) = 0 := by
            by_contra hc
            have := (hQsupp _ hc).2
            have : (Q.natDegree : ℤ) + 1 < (P.natDegree : ℤ) := by exact_mod_cast hgt
            linarith
          rw [hQ0, add_zero] at h0
          exact Polynomial.leadingCoeff_ne_zero.mpr hP h0
      have h0 : (Polynomial.aeval (dElem + dInvElem) P +
          dElem * Polynomial.aeval (dElem + dInvElem) Q).coeff (-(P.natDegree : ℤ)) = 0 := by
        rw [h]; simp
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, laurent_dElem_mul_coeff, hPmin] at h0
      have hQ0 : (Polynomial.aeval (dElem + dInvElem) Q).coeff (-(P.natDegree : ℤ) - 1) = 0 := by
        by_contra hc
        have := (hQsupp _ hc).1
        rw [hdeg] at this
        push_cast at this
        linarith
      rw [hQ0, add_zero] at h0
      exact Polynomial.leadingCoeff_ne_zero.mpr hP h0

private lemma laurent_free_span (x : LaurentZ) :
    ∃ P Q : Polynomial ℤ,
      x = Polynomial.aeval (dElem + dInvElem) P +
          dElem * Polynomial.aeval (dElem + dInvElem) Q := by
  have hsingle_nat : ∀ k : ℕ, ∃ P Q : Polynomial ℤ,
      AddMonoidAlgebra.single (k : ℤ) (1 : ℤ) =
        Polynomial.aeval (dElem + dInvElem) P +
          dElem * Polynomial.aeval (dElem + dInvElem) Q := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        match k with
        | 0 => exact ⟨1, 0, by simp⟩
        | 1 => exact ⟨0, 1, by simp [dElem]⟩
        | k + 2 =>
            obtain ⟨P1, Q1, h1⟩ := ih (k + 1) (by omega)
            obtain ⟨P0, Q0, h0⟩ := ih k (by omega)
            refine ⟨Polynomial.X * P1 - P0, Polynomial.X * Q1 - Q0, ?_⟩
            have hrec : (AddMonoidAlgebra.single ((k + 2 : ℕ) : ℤ) (1 : ℤ) : LaurentZ) =
                (dElem + dInvElem) * AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) (1 : ℤ) -
                  AddMonoidAlgebra.single (k : ℤ) (1 : ℤ) := by
              rw [add_mul, dElem, dInvElem, AddMonoidAlgebra.single_mul_single,
                AddMonoidAlgebra.single_mul_single, one_mul]
              have ha1 : (1 : ℤ) + ((k + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
              have ha2 : (-1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) := by push_cast; ring
              rw [ha1, ha2, add_sub_cancel_right]
            rw [hrec, h1, h0]
            simp only [map_sub, map_mul, Polynomial.aeval_X]
            ring
  have hsingle_neg : ∀ k : ℕ, ∃ P Q : Polynomial ℤ,
      AddMonoidAlgebra.single (-(k : ℤ)) (1 : ℤ) =
        Polynomial.aeval (dElem + dInvElem) P +
          dElem * Polynomial.aeval (dElem + dInvElem) Q := by
    intro k
    obtain ⟨P, Q, h⟩ := hsingle_nat k
    have hconj_aeval : ∀ R : Polynomial ℤ,
        laurentConj (Polynomial.aeval (dElem + dInvElem) R) =
          Polynomial.aeval (dElem + dInvElem) R := by
      intro R
      induction R using Polynomial.induction_on' with
      | add R1 R2 h1 h2 => simp [map_add, h1, h2]
      | monomial i c =>
          simp only [Polynomial.aeval_monomial, map_mul, map_pow, map_add,
            dElem, dInvElem, laurentConj_single]
          have hcast : laurentConj (algebraMap ℤ LaurentZ c) = algebraMap ℤ LaurentZ c := by
            change laurentConj (c : LaurentZ) = (c : LaurentZ)
            exact map_intCast laurentConj c
          rw [hcast, neg_neg, add_comm (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ))]
    refine ⟨P + Polynomial.X * Q, -Q, ?_⟩
    have hc := congrArg laurentConj h
    rw [laurentConj_single, map_add, map_mul, hconj_aeval, hconj_aeval] at hc
    have hcd : laurentConj dElem = (dElem + dInvElem) - dElem := by
      rw [dElem, dInvElem, laurentConj_single, add_sub_cancel_left]
    rw [hc, hcd]
    simp only [map_add, map_mul, map_neg, Polynomial.aeval_X]
    ring
  induction x using AddMonoidAlgebra.induction_on with
  | of a =>
      change ∃ P Q : Polynomial ℤ, AddMonoidAlgebra.single a (1 : ℤ) = _
      cases a with
      | ofNat k => exact hsingle_nat k
      | negSucc k =>
          have : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
          rw [this]
          exact hsingle_neg (k + 1)
  | add x y hx hy =>
      obtain ⟨Px, Qx, hx⟩ := hx
      obtain ⟨Py, Qy, hy⟩ := hy
      exact ⟨Px + Py, Qx + Qy, by rw [hx, hy]; simp only [map_add]; ring⟩
  | smul r x hx =>
      obtain ⟨P, Q, hx⟩ := hx
      refine ⟨Polynomial.C r * P, Polynomial.C r * Q, ?_⟩
      change (r : ℤ) • x = _
      rw [hx]
      simp only [map_mul, Polynomial.aeval_C, Algebra.smul_def]
      have hcast : algebraMap ℤ LaurentZ r = (r : LaurentZ) := rfl
      rw [hcast]
      ring

/-! #### Inductive step: for `CommRing R`, `R[u, v]` is free over `R[s, p]` with basis `{1, u}` -/

private lemma poly2_free_over_sp {R : Type*} [CommRing R] :
    (∀ f : MvPolynomial (Fin 2) R,
      ∃ P Q : MvPolynomial (Fin 2) R,
        f = MvPolynomial.aeval (R := R) (fun i : Fin 2 =>
              if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.X 1
              else MvPolynomial.X 0 * MvPolynomial.X 1) P +
            MvPolynomial.X 0 *
            MvPolynomial.aeval (R := R) (fun i : Fin 2 =>
              if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.X 1
              else MvPolynomial.X 0 * MvPolynomial.X 1) Q) ∧
    (∀ P Q : MvPolynomial (Fin 2) R,
      MvPolynomial.aeval (R := R) (fun i : Fin 2 =>
        if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.X 1
        else MvPolynomial.X 0 * MvPolynomial.X 1) P +
      MvPolynomial.X 0 *
      MvPolynomial.aeval (R := R) (fun i : Fin 2 =>
        if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.X 1
        else MvPolynomial.X 0 * MvPolynomial.X 1) Q = 0 →
      P = 0 ∧ Q = 0) := by
  let φ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval (R := R) (fun i : Fin 2 =>
      if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.X 1
      else MvPolynomial.X 0 * MvPolynomial.X 1)
  have hφ_eq_esymm : ∀ P : MvPolynomial (Fin 2) R,
      φ P = (MvPolynomial.esymmAlgHom (Fin 2) R 2 P).1 := by
    intro P
    rw [MvPolynomial.esymmAlgHom_apply]
    have hfun : (fun i : Fin 2 =>
        if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) + MvPolynomial.X 1
        else MvPolynomial.X 0 * MvPolynomial.X 1) =
        (fun i : Fin 2 => MvPolynomial.esymm (Fin 2) R (i + 1)) := by
      ext i
      fin_cases i
      · simp [MvPolynomial.esymm_one]
      · have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) =
            {(Finset.univ : Finset (Fin 2))} := by
          have hc : (Finset.univ : Finset (Fin 2)).card = 2 := Finset.card_fin 2
          rw [← hc]
          exact Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
        simp [MvPolynomial.esymm, h2, Fin.prod_univ_two]
    exact congrArg (fun g => MvPolynomial.aeval g P) hfun
  have hφ_inj : Function.Injective φ := by
    intro P Q hPQ
    have : MvPolynomial.esymmAlgHom (Fin 2) R 2 P = MvPolynomial.esymmAlgHom (Fin 2) R 2 Q :=
      Subtype.ext (by rw [← hφ_eq_esymm, ← hφ_eq_esymm, hPQ])
    exact MvPolynomial.esymmAlgHom_fin_injective R (le_refl 2) this
  have hφ_symm : ∀ P : MvPolynomial (Fin 2) R,
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (φ P) = φ P := by
    intro P
    rw [hφ_eq_esymm]
    exact (MvPolynomial.esymmAlgHom (Fin 2) R 2 P).2 (Equiv.swap 0 1)
  constructor
  · intro f
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨MvPolynomial.C c, 0, by simp [φ]⟩
    | add f1 f2 h1 h2 =>
        obtain ⟨P1, Q1, h1⟩ := h1
        obtain ⟨P2, Q2, h2⟩ := h2
        exact ⟨P1 + P2, Q1 + Q2, by rw [h1, h2]; simp only [map_add]; ring⟩
    | mul_X f idx hf =>
        obtain ⟨P, Q, hf⟩ := hf
        fin_cases idx
        · refine ⟨-(MvPolynomial.X 1 * Q), P + MvPolynomial.X 0 * Q, ?_⟩
          have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
          rw [h0, hf]
          simp only [map_neg, map_add, map_mul, φ, MvPolynomial.aeval_X]
          simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
          ring
        · refine ⟨MvPolynomial.X 0 * P + MvPolynomial.X 1 * Q, -P, ?_⟩
          have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
          rw [h1, hf]
          simp only [map_neg, map_add, map_mul, φ, MvPolynomial.aeval_X]
          simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
          ring
  · intro P Q h
    have hswap := congrArg (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)) h
    rw [map_add, map_mul, map_zero, hφ_symm, hφ_symm, MvPolynomial.rename_X,
      Equiv.swap_apply_left] at hswap
    have hdiff : (MvPolynomial.X 0 - MvPolynomial.X 1) * φ Q = 0 := by
      linear_combination h - hswap
    let e := MvPolynomial.finSuccEquiv R 1
    have he0 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have he1 : e (MvPolynomial.X (1 : Fin 2)) = Polynomial.C (MvPolynomial.X 0) := by
      have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
      rw [h1]
      exact MvPolynomial.finSuccEquiv_X_succ
    have hmonic : (e (MvPolynomial.X 0 - MvPolynomial.X 1)).Monic := by
      rw [map_sub, he0, he1]
      exact Polynomial.monic_X_sub_C _
    have hQ0 : φ Q = 0 := by
      apply e.injective
      rw [map_zero]
      have hmul0 : e (MvPolynomial.X 0 - MvPolynomial.X 1) * e (φ Q) = 0 := by
        rw [← map_mul, hdiff, map_zero]
      generalize e (MvPolynomial.X 0 - MvPolynomial.X 1) = mPoly at hmonic hmul0
      generalize e (φ Q) = qPoly at hmul0 ⊢
      by_contra hne
      exact hmonic.mul_right_ne_zero hne hmul0
    have hQ : Q = 0 := hφ_inj (by rw [hQ0, map_zero])
    subst hQ
    simp only [map_zero, mul_zero, add_zero] at h
    exact ⟨hφ_inj (by rw [h, map_zero]), rfl⟩

/-! #### Full freeness of `UVRing m` over `SBase m` with basis `{uvUProd m I}` -/

private lemma uvRing_free_over_sBase_zero :
    (∀ f : UVRing 0,
      ∃ c : Finset (Fin 1) → SBase 0,
        f = ∑ I : Finset (Fin 1), sBaseToUV 0 (c I) * uvUProd 0 I) ∧
    (∀ c : Finset (Fin 1) → SBase 0,
      (∑ I : Finset (Fin 1), sBaseToUV 0 (c I) * uvUProd 0 I) = 0 →
      ∀ I, c I = 0) := by
  let eUV : UVRing 0 ≃+* LaurentZ :=
    MvPolynomial.isEmptyRingEquiv LaurentZ (Fin 0 ⊕ Fin 0)
  let toPoly : SBase 0 →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℤ)) (fun _ => Polynomial.X)
  let fromPoly : Polynomial ℤ →+* SBase 0 :=
    (Polynomial.aeval (MvPolynomial.X (Sum.inl (0 : Fin 1)) : SBase 0)).toRingHom
  have hleft : ∀ P : SBase 0, fromPoly (toPoly P) = P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp [toPoly, fromPoly]
    | add P Q hP hQ => simp [map_add, hP, hQ]
    | mul_X P idx hP =>
        rw [map_mul, map_mul, hP]
        congr 1
        cases idx with
        | inl i =>
            have hi : i = 0 := Fin.ext (by have := i.2; omega)
            subst hi
            simp [toPoly, fromPoly]
        | inr j => exact Fin.elim0 j
  have heUV_C : ∀ x : LaurentZ, eUV (MvPolynomial.C x) = x := fun x =>
    (MvPolynomial.isEmptyAlgEquiv LaurentZ (Fin 0 ⊕ Fin 0)).commutes x
  have hcomm : ∀ P : Polynomial ℤ,
      eUV (sBaseToUV 0 (fromPoly P)) = Polynomial.aeval (dElem + dInvElem) P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, map_add, map_add, hP, hQ]
    | monomial k c =>
        rw [Polynomial.aeval_monomial]
        change eUV (sBaseToUV 0 (Polynomial.aeval (MvPolynomial.X (Sum.inl 0))
          (Polynomial.monomial k c))) = _
        rw [Polynomial.aeval_monomial, map_mul, map_mul, map_pow, map_pow]
        have hc : eUV (sBaseToUV 0 (algebraMap ℤ (SBase 0) c)) = algebraMap ℤ LaurentZ c := by
          change eUV (sBaseToUV 0 (c : SBase 0)) = (c : LaurentZ)
          rw [map_intCast, map_intCast]
        have hx : eUV (sBaseToUV 0 (MvPolynomial.X (Sum.inl (0 : Fin 1)))) =
            dElem + dInvElem := by
          rw [sBaseToUV_X_inl]
          unfold uvU uvV
          rw [dif_neg (Nat.not_lt_zero _), dif_neg (Nat.not_lt_zero _), map_add, heUV_C, heUV_C]
        rw [hc, hx]
  have hU_empty : eUV (uvUProd 0 ∅) = 1 := by simp [uvUProd]
  have hU_sing : eUV (uvUProd 0 {0}) = dElem := by
    rw [uvUProd, Finset.prod_singleton]
    unfold uvU
    rw [dif_neg (Nat.not_lt_zero _), heUV_C]
  have hsets : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    ext I
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ I
    · right
      ext x
      have hx : x = 0 := Fin.ext (by have := x.2; omega)
      subst hx; simp [h0]
    · left
      ext x
      have hx : x = 0 := Fin.ext (by have := x.2; omega)
      subst hx; simp [h0]
  constructor
  · intro f
    obtain ⟨P, Q, hPQ⟩ := laurent_free_span (eUV f)
    refine ⟨fun I => if I = ∅ then fromPoly P else fromPoly Q, ?_⟩
    apply eUV.injective
    rw [hPQ, map_sum, hsets, Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})]
    simp only [↓reduceIte, show ({0} : Finset (Fin 1)) ≠ ∅ by decide, map_mul, hcomm,
      hU_empty, hU_sing, mul_one, mul_comm dElem]
  · intro c hc
    have hc' := congrArg eUV hc
    rw [map_sum, map_zero, hsets,
      Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})] at hc'
    simp only [map_mul, hU_empty, hU_sing, mul_one] at hc'
    rw [← hleft (c ∅), ← hleft (c {0}), hcomm, hcomm, mul_comm _ dElem] at hc'
    obtain ⟨h0, h1⟩ := laurent_free_linear_indep _ _ hc'
    intro I
    have hI : I ∈ ({∅, {0}} : Finset (Finset (Fin 1))) := by
      rw [← hsets]; exact Finset.mem_univ I
    rcases Finset.mem_insert.mp hI with rfl | hI1
    · rw [← hleft (c ∅), h0, map_zero]
    · rw [Finset.mem_singleton.mp hI1, ← hleft (c {0}), h1, map_zero]

private def uvSplitIdx (m : ℕ) : Fin (m + 1) ⊕ Fin (m + 1) ≃ Fin 2 ⊕ (Fin m ⊕ Fin m) where
  toFun
    | Sum.inl i => if h : i.1 < m then Sum.inr (Sum.inl ⟨i.1, h⟩) else Sum.inl 0
    | Sum.inr i => if h : i.1 < m then Sum.inr (Sum.inr ⟨i.1, h⟩) else Sum.inl 1
  invFun
    | Sum.inl j => if j = 0 then Sum.inl (Fin.last m) else Sum.inr (Fin.last m)
    | Sum.inr (Sum.inl i) => Sum.inl i.castSucc
    | Sum.inr (Sum.inr i) => Sum.inr i.castSucc
  left_inv x := by
    cases x with
    | inl i =>
        have hi2 := i.2
        by_cases h : i.1 < m
        · simp [h, Fin.castSucc]
        · have hi : i = Fin.last m := Fin.ext (show i.1 = m by omega)
          simp [h, hi]
    | inr i =>
        have hi2 := i.2
        by_cases h : i.1 < m
        · simp [h, Fin.castSucc]
        · have hi : i = Fin.last m := Fin.ext (show i.1 = m by omega)
          simp [h, hi]
  right_inv y := by
    rcases y with j | (i | i)
    · fin_cases j <;> simp [Fin.last]
    · simp [Fin.castSucc, i.2]
    · simp [Fin.castSucc, i.2]

private noncomputable def uvSplitEquiv (m : ℕ) :
    UVRing (m + 1) ≃+* MvPolynomial (Fin 2) (UVRing m) :=
  ((MvPolynomial.renameEquiv LaurentZ (uvSplitIdx m)).trans
    (MvPolynomial.sumAlgEquiv LaurentZ (Fin 2) (Fin m ⊕ Fin m))).toRingEquiv

private def uvSplitS (m : ℕ) :
    (Fin (m + 2) ⊕ Fin (m + 1)) ≃ Fin 2 ⊕ (Fin (m + 1) ⊕ Fin m) where
  toFun
    | Sum.inl i =>
        if h : i.1 < m then Sum.inr (Sum.inl ⟨i.1, by omega⟩)
        else if h2 : i.1 = m then Sum.inl 0
        else Sum.inr (Sum.inl (Fin.last m))
    | Sum.inr j =>
        if h : j.1 < m then Sum.inr (Sum.inr ⟨j.1, h⟩)
        else Sum.inl 1
  invFun
    | Sum.inl j =>
        if j = 0 then Sum.inl ⟨m, by omega⟩ else Sum.inr (Fin.last m)
    | Sum.inr (Sum.inl i) =>
        if h : i.1 < m then Sum.inl ⟨i.1, by omega⟩ else Sum.inl (Fin.last (m + 1))
    | Sum.inr (Sum.inr j) => Sum.inr j.castSucc
  left_inv x := by
    cases x with
    | inl i =>
        have hi2 := i.2
        by_cases h1 : i.1 < m
        · simp [h1]
        · by_cases h2 : i.1 = m
          · simp [h1, h2]; exact Fin.ext h2.symm
          · have h3 : i.1 = m + 1 := by omega
            simp [h1, h2, Fin.last]; exact Fin.ext h3.symm
    | inr j =>
        have hj2 := j.2
        by_cases h1 : j.1 < m
        · simp [h1, Fin.castSucc]
        · have h2 : j = Fin.last m := Fin.ext (show j.1 = m by omega)
          simp [h1, h2]
  right_inv y := by
    rcases y with j | (i | j)
    · fin_cases j <;> simp [Fin.last]
    · have hi2 := i.2
      by_cases h1 : i.1 < m
      · simp [h1]
      · have hi : i = Fin.last m := Fin.ext (show i.1 = m by omega)
        simp [h1, hi, Fin.last]
    · simp [Fin.castSucc, j.2]

private noncomputable def sBaseSplitEquiv (m : ℕ) :
    SBase (m + 1) ≃+* MvPolynomial (Fin 2) (SBase m) :=
  ((MvPolynomial.renameEquiv ℤ (uvSplitS m)).trans
    (MvPolynomial.sumAlgEquiv ℤ (Fin 2) (Fin (m + 1) ⊕ Fin m))).toRingEquiv

private noncomputable def uvPhi (m : ℕ) :
    MvPolynomial (Fin 2) (UVRing m) →ₐ[UVRing m] MvPolynomial (Fin 2) (UVRing m) :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    if i = 0 then MvPolynomial.X 0 + MvPolynomial.X 1
    else MvPolynomial.X 0 * MvPolynomial.X 1)

private lemma uvSplitEquiv_C (m : ℕ) (c : LaurentZ) :
    uvSplitEquiv m (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
  simp only [uvSplitEquiv, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
    AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
    MvPolynomial.sumAlgEquiv_C_inl]

private lemma uvSplitEquiv_X_inl_lt (m : ℕ) (i : Fin (m + 1)) (h : i.1 < m) :
    uvSplitEquiv m (MvPolynomial.X (Sum.inl i)) =
      MvPolynomial.C (MvPolynomial.X (Sum.inl ⟨i.1, h⟩)) := by
  simp only [uvSplitEquiv, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
    AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, uvSplitIdx,
    Equiv.coe_fn_mk, h, ↓reduceDIte, MvPolynomial.sumAlgEquiv_X_inr]

private lemma uvSplitEquiv_X_inr_lt (m : ℕ) (i : Fin (m + 1)) (h : i.1 < m) :
    uvSplitEquiv m (MvPolynomial.X (Sum.inr i)) =
      MvPolynomial.C (MvPolynomial.X (Sum.inr ⟨i.1, h⟩)) := by
  simp only [uvSplitEquiv, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
    AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, uvSplitIdx,
    Equiv.coe_fn_mk, h, ↓reduceDIte, MvPolynomial.sumAlgEquiv_X_inr]

private lemma uvSplitEquiv_X_inl_last (m : ℕ) :
    uvSplitEquiv m (MvPolynomial.X (Sum.inl (Fin.last m))) = MvPolynomial.X 0 := by
  simp only [uvSplitEquiv, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
    AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, uvSplitIdx,
    Equiv.coe_fn_mk, Fin.val_last, lt_irrefl, ↓reduceDIte, MvPolynomial.sumAlgEquiv_X_inl]

private lemma uvSplitEquiv_X_inr_last (m : ℕ) :
    uvSplitEquiv m (MvPolynomial.X (Sum.inr (Fin.last m))) = MvPolynomial.X 1 := by
  simp only [uvSplitEquiv, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
    AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, uvSplitIdx,
    Equiv.coe_fn_mk, Fin.val_last, lt_irrefl, ↓reduceDIte, MvPolynomial.sumAlgEquiv_X_inl]

private lemma uvSplitEquiv_sBaseToUV (m : ℕ) (P : SBase (m + 1)) :
    uvSplitEquiv m (sBaseToUV (m + 1) P) =
      uvPhi m (MvPolynomial.map (sBaseToUV m) (sBaseSplitEquiv m P)) := by
  have hφ_C : ∀ r : UVRing m, uvPhi m (MvPolynomial.C r) = MvPolynomial.C r := fun r =>
    MvPolynomial.aeval_C _ r
  have hφ_X0 : uvPhi m (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    simp [uvPhi]
  have hφ_X1 : uvPhi m (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    simp [uvPhi]
  have heS_X_inl_lt : ∀ (i : Fin (m + 2)) (h : i.1 < m),
      sBaseSplitEquiv m (MvPolynomial.X (Sum.inl i)) =
        MvPolynomial.C (MvPolynomial.X (Sum.inl ⟨i.1, by omega⟩)) := by
    intro i h
    simp only [sBaseSplitEquiv, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
      AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, uvSplitS,
      Equiv.coe_fn_mk, h, ↓reduceDIte, MvPolynomial.sumAlgEquiv_X_inr]
  have heS_X_inl_eq : ∀ (i : Fin (m + 2)), i.1 = m →
      sBaseSplitEquiv m (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X 0 := by
    intro i h
    have h1 : ¬ (i.1 < m) := by omega
    have hsp : uvSplitS m (Sum.inl i) = Sum.inl 0 := by simp [uvSplitS, h1, h]
    simp only [sBaseSplitEquiv, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
      AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hsp,
      MvPolynomial.sumAlgEquiv_X_inl]
  have heS_X_inl_gt : ∀ (i : Fin (m + 2)), ¬ (i.1 < m) → i.1 ≠ m →
      sBaseSplitEquiv m (MvPolynomial.X (Sum.inl i)) =
        MvPolynomial.C (MvPolynomial.X (Sum.inl (Fin.last m))) := by
    intro i h1 h2
    have hsp : uvSplitS m (Sum.inl i) = Sum.inr (Sum.inl (Fin.last m)) := by
      simp [uvSplitS, h1, h2]
    simp only [sBaseSplitEquiv, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
      AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hsp,
      MvPolynomial.sumAlgEquiv_X_inr]
  have heS_X_inr_lt : ∀ (j : Fin (m + 1)) (h : j.1 < m),
      sBaseSplitEquiv m (MvPolynomial.X (Sum.inr j)) =
        MvPolynomial.C (MvPolynomial.X (Sum.inr ⟨j.1, h⟩)) := by
    intro j h
    have hsp : uvSplitS m (Sum.inr j) = Sum.inr (Sum.inr ⟨j.1, h⟩) := by simp [uvSplitS, h]
    simp only [sBaseSplitEquiv, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
      AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hsp,
      MvPolynomial.sumAlgEquiv_X_inr]
  have heS_X_inr_last :
      sBaseSplitEquiv m (MvPolynomial.X (Sum.inr (Fin.last m))) = MvPolynomial.X 1 := by
    have hsp : uvSplitS m (Sum.inr (Fin.last m)) = Sum.inl 1 := by simp [uvSplitS, Fin.last]
    simp only [sBaseSplitEquiv, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
      AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hsp,
      MvPolynomial.sumAlgEquiv_X_inl]
  induction P using MvPolynomial.induction_on with
  | C c =>
      change uvSplitEquiv m (sBaseToUV (m + 1) (c : SBase (m + 1))) =
        uvPhi m (MvPolynomial.map (sBaseToUV m) (sBaseSplitEquiv m (c : SBase (m + 1))))
      simp only [map_intCast]
  | add P Q hP hQ => rw [map_add, map_add, map_add, map_add, map_add, hP, hQ]
  | mul_X P idx hP =>
      rw [map_mul, map_mul, hP, map_mul, map_mul, map_mul]
      congr 1
      cases idx with
      | inl i =>
          by_cases h1 : i.1 < m
          · have h1' : i.1 < m + 1 := by omega
            have hLHS : sBaseToUV (m + 1) (MvPolynomial.X (Sum.inl i)) =
                MvPolynomial.X (Sum.inl ⟨i.1, h1'⟩) + MvPolynomial.X (Sum.inr ⟨i.1, h1'⟩) := by
              rw [sBaseToUV_X_inl]; unfold uvU uvV; rw [dif_pos h1', dif_pos h1']
            have hRHS : sBaseToUV m (MvPolynomial.X (Sum.inl ⟨i.1, by omega⟩)) =
                MvPolynomial.X (Sum.inl ⟨i.1, h1⟩) + MvPolynomial.X (Sum.inr ⟨i.1, h1⟩) := by
              rw [sBaseToUV_X_inl]; unfold uvU uvV; rw [dif_pos h1, dif_pos h1]
            rw [hLHS, map_add, uvSplitEquiv_X_inl_lt m ⟨i.1, h1'⟩ h1,
              uvSplitEquiv_X_inr_lt m ⟨i.1, h1'⟩ h1, heS_X_inl_lt i h1, MvPolynomial.map_C,
              hφ_C, ← map_add, hRHS]
          · by_cases h2 : i.1 = m
            · have h1' : i.1 < m + 1 := by omega
              have hlast : (⟨i.1, h1'⟩ : Fin (m + 1)) = Fin.last m := Fin.ext h2
              have hLHS : sBaseToUV (m + 1) (MvPolynomial.X (Sum.inl i)) =
                  MvPolynomial.X (Sum.inl (Fin.last m)) +
                    MvPolynomial.X (Sum.inr (Fin.last m)) := by
                rw [sBaseToUV_X_inl]; unfold uvU uvV; rw [dif_pos h1', dif_pos h1', hlast]
              rw [hLHS, map_add, uvSplitEquiv_X_inl_last, uvSplitEquiv_X_inr_last,
                heS_X_inl_eq i h2, MvPolynomial.map_X, hφ_X0]
            · have hi2 := i.2
              have h3 : ¬ (i.1 < m + 1) := by omega
              have hLHS : sBaseToUV (m + 1) (MvPolynomial.X (Sum.inl i)) =
                  MvPolynomial.C dElem + MvPolynomial.C dInvElem := by
                rw [sBaseToUV_X_inl]; unfold uvU uvV; rw [dif_neg h3, dif_neg h3]
              have hRHS : sBaseToUV m (MvPolynomial.X (Sum.inl (Fin.last m))) =
                  MvPolynomial.C dElem + MvPolynomial.C dInvElem := by
                rw [sBaseToUV_X_inl]; unfold uvU uvV
                have hnl : ¬ ((Fin.last m).1 < m) := by simp [Fin.last]
                rw [dif_neg hnl, dif_neg hnl]
              rw [hLHS, map_add, uvSplitEquiv_C, uvSplitEquiv_C, heS_X_inl_gt i h1 h2,
                MvPolynomial.map_C, hφ_C, ← map_add, hRHS]
      | inr j =>
          have hj2 := j.2
          by_cases h1 : j.1 < m
          · rw [sBaseToUV_X_inr, map_mul, uvSplitEquiv_X_inl_lt m j h1,
              uvSplitEquiv_X_inr_lt m j h1, heS_X_inr_lt j h1, MvPolynomial.map_C, hφ_C,
              ← map_mul, ← sBaseToUV_X_inr]
          · have hlast : j = Fin.last m := Fin.ext (show j.1 = m by omega)
            rw [hlast, sBaseToUV_X_inr, map_mul, uvSplitEquiv_X_inl_last, uvSplitEquiv_X_inr_last,
              heS_X_inr_last, MvPolynomial.map_X, hφ_X1]

private def uvMIdx (m : ℕ) : Fin (m + 2) := ⟨m, by omega⟩

private def uvLiftIdx (m : ℕ) : Fin (m + 1) ↪ Fin (m + 2) :=
  ⟨fun i => if i.1 < m then ⟨i.1, by omega⟩ else Fin.last (m + 1), by
    intro a b hab
    have ha2 := a.2
    have hb2 := b.2
    by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
    · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; exact Fin.ext hab
    · simp only [ha, hb, ↓reduceIte, Fin.last, Fin.mk.injEq] at hab; omega
    · simp only [ha, hb, ↓reduceIte, Fin.last, Fin.mk.injEq] at hab; omega
    · exact Fin.ext (by omega)⟩

private def uvProjFinset (m : ℕ) (I : Finset (Fin (m + 2))) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun j => uvLiftIdx m j ∈ I

private lemma uvMIdx_not_mem (m : ℕ) (J : Finset (Fin (m + 1))) :
    uvMIdx m ∉ J.map (uvLiftIdx m) := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  by_cases h1 : i.1 < m
  · have hlt : uvLiftIdx m i = ⟨i.1, by omega⟩ := by
      change (if i.1 < m then ⟨i.1, by omega⟩ else Fin.last (m + 1)) = _; rw [if_pos h1]
    rw [hlt] at hi
    have hv := congrArg Fin.val hi
    change i.1 = m at hv; omega
  · have hge : uvLiftIdx m i = Fin.last (m + 1) := by
      change (if i.1 < m then ⟨i.1, by omega⟩ else Fin.last (m + 1)) = _; rw [if_neg h1]
    rw [hge] at hi
    have hv := congrArg Fin.val hi
    change m + 1 = m at hv; omega

private lemma uvSplitEquiv_uvUProd_map (m : ℕ) (J : Finset (Fin (m + 1))) :
    uvSplitEquiv m (uvUProd (m + 1) (J.map (uvLiftIdx m))) = MvPolynomial.C (uvUProd m J) := by
  have heUV'_uvU_lift : ∀ i : Fin (m + 1),
      uvSplitEquiv m (uvU (m + 1) (uvLiftIdx m i)) = MvPolynomial.C (uvU m i) := by
    intro i
    by_cases h1 : i.1 < m
    · have h1' : i.1 < m + 1 := by omega
      have hlt : uvLiftIdx m i = ⟨i.1, by omega⟩ := by
        change (if i.1 < m then ⟨i.1, by omega⟩ else Fin.last (m + 1)) = _; rw [if_pos h1]
      rw [hlt]; unfold uvU; rw [dif_pos h1', dif_pos h1]
      exact uvSplitEquiv_X_inl_lt m ⟨i.1, h1'⟩ h1
    · have hge : uvLiftIdx m i = Fin.last (m + 1) := by
        change (if i.1 < m then ⟨i.1, by omega⟩ else Fin.last (m + 1)) = _; rw [if_neg h1]
      rw [hge]; unfold uvU; rw [dif_neg (by simp [Fin.last]), dif_neg h1]
      exact uvSplitEquiv_C m dElem
  simp only [uvUProd, map_prod, Finset.prod_map, heUV'_uvU_lift]

private lemma uvSplitEquiv_uvUProd_insert (m : ℕ) (J : Finset (Fin (m + 1))) :
    uvSplitEquiv m (uvUProd (m + 1) (insert (uvMIdx m) (J.map (uvLiftIdx m)))) =
      MvPolynomial.X 0 * MvPolynomial.C (uvUProd m J) := by
  have heUV'_uvU_mIdx : uvSplitEquiv m (uvU (m + 1) (uvMIdx m)) = MvPolynomial.X 0 := by
    have hlt : (uvMIdx m).1 < m + 1 := by simp [uvMIdx]
    have hlast : (⟨(uvMIdx m).1, hlt⟩ : Fin (m + 1)) = Fin.last m := rfl
    simp only [uvU, hlt, ↓reduceDIte, hlast, uvSplitEquiv_X_inl_last]
  rw [uvUProd, Finset.prod_insert (uvMIdx_not_mem m J), map_mul, heUV'_uvU_mIdx]
  exact congrArg (MvPolynomial.X 0 * ·) (uvSplitEquiv_uvUProd_map m J)

private lemma uvDecomp (m : ℕ) (I : Finset (Fin (m + 2))) :
    I = if uvMIdx m ∈ I then insert (uvMIdx m) ((uvProjFinset m I).map (uvLiftIdx m))
        else (uvProjFinset m I).map (uvLiftIdx m) := by
  ext x
  have hx2 := x.2
  by_cases hx : x = uvMIdx m
  · subst hx
    have hnm := uvMIdx_not_mem m (uvProjFinset m I)
    by_cases hm : uvMIdx m ∈ I <;> simp [hm, hnm]
  · have hx_range : ∃ j : Fin (m + 1), uvLiftIdx m j = x := by
      by_cases h1 : x.1 < m
      · refine ⟨⟨x.1, by omega⟩, ?_⟩
        change (if x.1 < m then ⟨x.1, by omega⟩ else Fin.last (m + 1)) = x
        rw [if_pos h1]
      · have h2 : x.1 = m + 1 := by
          have hne : x.1 ≠ m := fun h => hx (Fin.ext h)
          omega
        refine ⟨Fin.last m, ?_⟩
        change (if (Fin.last m).1 < m then _ else Fin.last (m + 1)) = x
        rw [if_neg (by simp [Fin.last])]
        exact Fin.ext (show m + 1 = x.1 by omega)
    obtain ⟨j, rfl⟩ := hx_range
    by_cases hm : uvMIdx m ∈ I <;>
      simp [hm, uvProjFinset, Finset.mem_map, (uvLiftIdx m).injective.eq_iff, hx]

private lemma uvSum_split (m : ℕ) (F : Finset (Fin (m + 2)) → MvPolynomial (Fin 2) (UVRing m)) :
    (∑ I : Finset (Fin (m + 2)), F I) =
      (∑ J : Finset (Fin (m + 1)), F (J.map (uvLiftIdx m))) +
      (∑ J : Finset (Fin (m + 1)), F (insert (uvMIdx m) (J.map (uvLiftIdx m)))) := by
  let eF : Finset (Fin (m + 2)) ≃ Finset (Fin (m + 1)) ⊕ Finset (Fin (m + 1)) :=
    { toFun := fun I =>
        if uvMIdx m ∈ I then Sum.inr (uvProjFinset m I) else Sum.inl (uvProjFinset m I)
      invFun := fun
        | Sum.inl J => J.map (uvLiftIdx m)
        | Sum.inr J => insert (uvMIdx m) (J.map (uvLiftIdx m))
      left_inv := fun I => by
        have hd := uvDecomp m I
        by_cases hm : uvMIdx m ∈ I
        · simp only [hm, ↓reduceIte] at hd ⊢; exact hd.symm
        · simp only [hm, ↓reduceIte] at hd ⊢; exact hd.symm
      right_inv := fun x => by
        cases x with
        | inl J =>
            have hm : uvMIdx m ∉ J.map (uvLiftIdx m) := uvMIdx_not_mem m J
            simp only [hm, ↓reduceIte, Sum.inl.injEq]
            ext j; simp [uvProjFinset, (uvLiftIdx m).injective.eq_iff]
        | inr J =>
            have hm : uvMIdx m ∈ insert (uvMIdx m) (J.map (uvLiftIdx m)) :=
              Finset.mem_insert_self _ _
            simp only [hm, ↓reduceIte, Sum.inr.injEq]
            ext j
            have hne : uvLiftIdx m j ≠ uvMIdx m := fun h =>
              uvMIdx_not_mem m {j} (Finset.mem_map.mpr ⟨j, Finset.mem_singleton_self j, h⟩)
            simp [uvProjFinset, hne, (uvLiftIdx m).injective.eq_iff] }
  rw [← Equiv.sum_comp eF.symm F, Fintype.sum_sum_type]
  rfl

private lemma uvRing_free_over_sBase_succ_span (m : ℕ)
    (ih1 : ∀ f : UVRing m,
      ∃ c : Finset (Fin (m + 1)) → SBase m,
        f = ∑ I : Finset (Fin (m + 1)), sBaseToUV m (c I) * uvUProd m I)
    (f : UVRing (m + 1)) :
    ∃ c : Finset (Fin (m + 2)) → SBase (m + 1),
      f = ∑ I : Finset (Fin (m + 2)), sBaseToUV (m + 1) (c I) * uvUProd (m + 1) I := by
  have hφ_C : ∀ r : UVRing m, uvPhi m (MvPolynomial.C r) = MvPolynomial.C r := fun r =>
    MvPolynomial.aeval_C _ r
  obtain ⟨P, Q, hPQ⟩ := (poly2_free_over_sp (R := UVRing m)).1 (uvSplitEquiv m f)
  have hexp_poly : ∀ R : MvPolynomial (Fin 2) (UVRing m),
      ∃ c : Finset (Fin (m + 1)) → MvPolynomial (Fin 2) (SBase m),
        R = ∑ J : Finset (Fin (m + 1)),
          MvPolynomial.map (sBaseToUV m) (c J) * MvPolynomial.C (uvUProd m J) := by
    intro R
    have hcoeff : ∀ d : Fin 2 →₀ ℕ,
        ∃ a : Finset (Fin (m + 1)) → SBase m,
          MvPolynomial.coeff d R =
            ∑ J : Finset (Fin (m + 1)), sBaseToUV m (a J) * uvUProd m J :=
      fun d => ih1 (MvPolynomial.coeff d R)
    choose a ha using hcoeff
    refine ⟨fun J => ∑ d ∈ R.support, MvPolynomial.monomial d (a d J), ?_⟩
    apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ J : Finset (Fin (m + 1)),
        MvPolynomial.coeff d
          (MvPolynomial.map (sBaseToUV m)
            (∑ e ∈ R.support, MvPolynomial.monomial e (a e J)) *
            MvPolynomial.C (uvUProd m J)) =
          sBaseToUV m (if d ∈ R.support then a d J else 0) * uvUProd m J := by
      intro J
      rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm, MvPolynomial.coeff_map,
        MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases hd : d ∈ R.support
      · rw [Finset.sum_eq_single d]
        · simp [hd]
        · intro e _ hed; simp [hed]
        · intro h; exact absurd hd h
      · simp only [hd, ↓reduceIte, map_zero, zero_mul]
        have hz : (∑ e ∈ R.support, if e = d then a e J else 0) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have hed : e ≠ d := fun h => hd (h ▸ he)
          simp [hed]
        rw [hz, map_zero, zero_mul]
    simp_rw [hterm]
    by_cases hd : d ∈ R.support
    · simp only [hd, ↓reduceIte]; exact ha d
    · simp only [hd, ↓reduceIte, map_zero, zero_mul, Finset.sum_const_zero]
      exact MvPolynomial.notMem_support_iff.mp hd
  obtain ⟨cP, hcP⟩ := hexp_poly P
  obtain ⟨cQ, hcQ⟩ := hexp_poly Q
  let cOut : Finset (Fin (m + 2)) → SBase (m + 1) := fun I =>
    if uvMIdx m ∈ I then (sBaseSplitEquiv m).symm (cQ (uvProjFinset m I))
    else (sBaseSplitEquiv m).symm (cP (uvProjFinset m I))
  refine ⟨cOut, ?_⟩
  apply (uvSplitEquiv m).injective
  rw [hPQ, map_sum (uvSplitEquiv m), uvSum_split]
  have hpart1 : (∑ J : Finset (Fin (m + 1)),
      uvSplitEquiv m (sBaseToUV (m + 1) (cOut (J.map (uvLiftIdx m))) *
        uvUProd (m + 1) (J.map (uvLiftIdx m)))) = uvPhi m P := by
    rw [hcP, map_sum (uvPhi m)]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hm : uvMIdx m ∉ J.map (uvLiftIdx m) := uvMIdx_not_mem m J
    have hpJ : uvProjFinset m (J.map (uvLiftIdx m)) = J := by
      ext j; simp [uvProjFinset]
    have hcJ : cOut (J.map (uvLiftIdx m)) = (sBaseSplitEquiv m).symm (cP J) := by
      simp only [cOut, hm, ↓reduceIte, hpJ]
    rw [hcJ, (uvSplitEquiv m).map_mul, uvSplitEquiv_sBaseToUV,
      (sBaseSplitEquiv m).apply_symm_apply, uvSplitEquiv_uvUProd_map, map_mul (uvPhi m), hφ_C]
  have hpart2 : (∑ J : Finset (Fin (m + 1)),
      uvSplitEquiv m (sBaseToUV (m + 1) (cOut (insert (uvMIdx m) (J.map (uvLiftIdx m)))) *
        uvUProd (m + 1) (insert (uvMIdx m) (J.map (uvLiftIdx m))))) =
      MvPolynomial.X 0 * uvPhi m Q := by
    rw [hcQ, map_sum (uvPhi m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hm : uvMIdx m ∈ insert (uvMIdx m) (J.map (uvLiftIdx m)) := Finset.mem_insert_self _ _
    have hpJ : uvProjFinset m (insert (uvMIdx m) (J.map (uvLiftIdx m))) = J := by
      ext j
      have hne : uvLiftIdx m j ≠ uvMIdx m := fun h =>
        uvMIdx_not_mem m {j} (Finset.mem_map.mpr ⟨j, Finset.mem_singleton_self j, h⟩)
      simp [uvProjFinset, hne]
    have hcJ : cOut (insert (uvMIdx m) (J.map (uvLiftIdx m))) =
        (sBaseSplitEquiv m).symm (cQ J) := by
      simp only [cOut, hm, ↓reduceIte, hpJ]
    rw [hcJ, (uvSplitEquiv m).map_mul, uvSplitEquiv_sBaseToUV,
      (sBaseSplitEquiv m).apply_symm_apply, uvSplitEquiv_uvUProd_insert, map_mul (uvPhi m), hφ_C]
    ring
  exact (congrArg₂ (· + ·) hpart1 hpart2).symm

private lemma uvRing_free_over_sBase_succ_indep (m : ℕ)
    (ih2 : ∀ c : Finset (Fin (m + 1)) → SBase m,
      (∑ I : Finset (Fin (m + 1)), sBaseToUV m (c I) * uvUProd m I) = 0 → ∀ I, c I = 0)
    (c : Finset (Fin (m + 2)) → SBase (m + 1))
    (hc : (∑ I : Finset (Fin (m + 2)), sBaseToUV (m + 1) (c I) * uvUProd (m + 1) I) = 0) :
    ∀ I, c I = 0 := by
  have hφ_C : ∀ r : UVRing m, uvPhi m (MvPolynomial.C r) = MvPolynomial.C r := fun r =>
    MvPolynomial.aeval_C _ r
  have hc' := congrArg (uvSplitEquiv m) hc
  rw [map_sum (uvSplitEquiv m), (uvSplitEquiv m).map_zero, uvSum_split] at hc'
  let P : MvPolynomial (Fin 2) (UVRing m) :=
    ∑ J : Finset (Fin (m + 1)),
      MvPolynomial.map (sBaseToUV m) (sBaseSplitEquiv m (c (J.map (uvLiftIdx m)))) *
        MvPolynomial.C (uvUProd m J)
  let Q : MvPolynomial (Fin 2) (UVRing m) :=
    ∑ J : Finset (Fin (m + 1)),
      MvPolynomial.map (sBaseToUV m)
        (sBaseSplitEquiv m (c (insert (uvMIdx m) (J.map (uvLiftIdx m))))) *
        MvPolynomial.C (uvUProd m J)
  have hPQ : uvPhi m P + MvPolynomial.X 0 * uvPhi m Q = 0 := by
    have hp1 : uvPhi m P = ∑ J : Finset (Fin (m + 1)),
        uvSplitEquiv m (sBaseToUV (m + 1) (c (J.map (uvLiftIdx m))) *
          uvUProd (m + 1) (J.map (uvLiftIdx m))) := by
      rw [map_sum (uvPhi m)]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [(uvSplitEquiv m).map_mul, uvSplitEquiv_sBaseToUV, uvSplitEquiv_uvUProd_map,
        map_mul (uvPhi m), hφ_C]
    have hp2 : MvPolynomial.X 0 * uvPhi m Q = ∑ J : Finset (Fin (m + 1)),
        uvSplitEquiv m (sBaseToUV (m + 1) (c (insert (uvMIdx m) (J.map (uvLiftIdx m)))) *
          uvUProd (m + 1) (insert (uvMIdx m) (J.map (uvLiftIdx m)))) := by
      rw [map_sum (uvPhi m), Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [(uvSplitEquiv m).map_mul, uvSplitEquiv_sBaseToUV, uvSplitEquiv_uvUProd_insert,
        map_mul (uvPhi m), hφ_C]
      ring
    exact (congrArg₂ (· + ·) hp1 hp2).trans hc'
  obtain ⟨hP0, hQ0⟩ := (poly2_free_over_sp (R := UVRing m)).2 P Q hPQ
  have hvanish : ∀ (f : Finset (Fin (m + 1)) → SBase (m + 1)),
      (∑ J : Finset (Fin (m + 1)),
        MvPolynomial.map (sBaseToUV m) (sBaseSplitEquiv m (f J)) *
          MvPolynomial.C (uvUProd m J)) = 0 →
      ∀ J, f J = 0 := by
    intro f hf J
    apply (sBaseSplitEquiv m).injective
    rw [map_zero]
    apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_zero]
    have hfd := congrArg (MvPolynomial.coeff d) hf
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hfd
    have hfd' : (∑ K : Finset (Fin (m + 1)),
        sBaseToUV m (MvPolynomial.coeff d (sBaseSplitEquiv m (f K))) * uvUProd m K) = 0 := by
      rw [← hfd]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [mul_comm (MvPolynomial.map _ _), MvPolynomial.coeff_C_mul, mul_comm,
        MvPolynomial.coeff_map]
    exact ih2 (fun K => MvPolynomial.coeff d (sBaseSplitEquiv m (f K))) hfd' J
  have h1 := hvanish (fun J => c (J.map (uvLiftIdx m))) hP0
  have h2 := hvanish (fun J => c (insert (uvMIdx m) (J.map (uvLiftIdx m)))) hQ0
  intro I
  rw [uvDecomp m I]
  by_cases hm : uvMIdx m ∈ I
  · simp only [hm, ↓reduceIte]; exact h2 (uvProjFinset m I)
  · simp only [hm, ↓reduceIte]; exact h1 (uvProjFinset m I)

private lemma uvRing_free_over_sBase (m : ℕ) :
    (∀ f : UVRing m,
      ∃ c : Finset (Fin (m + 1)) → SBase m,
        f = ∑ I : Finset (Fin (m + 1)), sBaseToUV m (c I) * uvUProd m I) ∧
    (∀ c : Finset (Fin (m + 1)) → SBase m,
      (∑ I : Finset (Fin (m + 1)), sBaseToUV m (c I) * uvUProd m I) = 0 →
      ∀ I, c I = 0) := by
  induction m with
  | zero => exact uvRing_free_over_sBase_zero
  | succ m ih =>
      exact ⟨uvRing_free_over_sBase_succ_span m ih.1, uvRing_free_over_sBase_succ_indep m ih.2⟩

/-! #### Exact `ℤ`-Module Syzygy Theorem `L_T = R_T` (Steps 1, 2, 3) -/

/-- Generator subset `G_T = {∅} ∪ {g ⊆ T | |g| ≥ 2}` for a finite set `T ⊆ Fin k`. -/
private def syzGens {k : ℕ} (T : Finset (Fin k)) : Finset (Finset (Fin k)) :=
  T.powerset.filter fun g => g = ∅ ∨ 2 ≤ g.card

/-- Coefficient of `u_J` in `b_g` (where `b_∅ = 1` and `b_g = u_g + v_g` for `|g| ≥ 2`). -/
private def syzCoeff {k : ℕ} (J g : Finset (Fin k)) : ℤ :=
  if g = ∅ then (if J = ∅ then 1 else 0)
  else if J ⊆ g then (-1 : ℤ) ^ J.card + (if J = g then 1 else 0)
  else 0

/-- The syzygy vector `r_I ∈ ℤ^{Finset (Fin k)}` for `|I| ≥ 3`, matching `roLinearRel`:
`∑_{J ⊆ I} (-1)^{|J|} s_{I \ J} W_J - W_I = 0`. -/
private def syzRelVec {k : ℕ} (I : Finset (Fin k)) (g : Finset (Fin k)) : ℤ :=
  if g = ∅ then (2 : ℤ) - (I.card : ℤ)
  else if 2 ≤ g.card ∧ g ⊆ I then (-1 : ℤ) ^ g.card - (if g = I then 1 else 0)
  else 0

private lemma ne_empty_of_card_pos' {α : Type*} {s : Finset α} (h : 0 < s.card) : s ≠ ∅ :=
  Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp h)

private lemma sum_powerset_neg_one_zero {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) : (∑ m ∈ s.powerset, (-1 : ℤ) ^ m.card) = 0 := by
  rw [Finset.sum_powerset_neg_one_pow_card, if_neg (Finset.nonempty_iff_ne_empty.mp hs)]

private lemma syzRelVec_is_syzygy {k : ℕ} (I : Finset (Fin k)) (hI : 3 ≤ I.card)
    (J : Finset (Fin k)) :
    (∑ g ∈ I.powerset, syzRelVec I g * syzCoeff J g) = 0 := by
  by_cases hJI : J ⊆ I
  · by_cases hJ0 : J = ∅
    · subst hJ0
      have hsplit : (∑ g ∈ I.powerset, syzRelVec I g * syzCoeff ∅ g) =
          (2 - (I.card : ℤ)) +
          ∑ g ∈ I.powerset.filter (fun g => 2 ≤ g.card),
            ((-1 : ℤ) ^ g.card - (if g = I then 1 else 0)) := by
        rw [Finset.sum_filter]
        have h1 : ∀ g ∈ I.powerset, syzRelVec I g * syzCoeff ∅ g =
            (if g = ∅ then 2 - (I.card : ℤ) else 0) +
            (if 2 ≤ g.card then (-1 : ℤ) ^ g.card - (if g = I then 1 else 0) else 0) := by
          intro g hg
          have hgI : g ⊆ I := Finset.mem_powerset.mp hg
          by_cases hg0 : g = ∅
          · subst hg0; simp [syzRelVec, syzCoeff]
          · by_cases hg2 : 2 ≤ g.card
            · simp [syzRelVec, syzCoeff, hg0, hg2, hgI, Ne.symm hg0]
            · simp [syzRelVec, syzCoeff, hg0, hg2]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        simp
      rw [hsplit]
      have hpow_alt : (∑ g ∈ I.powerset, (-1 : ℤ) ^ g.card) = 0 :=
        sum_powerset_neg_one_zero (Finset.card_pos.mp (by omega))
      have hcard1 : (∑ g ∈ I.powerset.filter (fun g => g.card = 1), (-1 : ℤ) ^ g.card) =
          -(I.card : ℤ) := by
        have hf : I.powerset.filter (fun g => g.card = 1) = Finset.powersetCard 1 I := by
          ext g; simp [Finset.mem_powersetCard]
        rw [hf, Finset.powersetCard_one, Finset.sum_map]
        simp
      have hge2 : (∑ g ∈ I.powerset.filter (fun g => 2 ≤ g.card), (-1 : ℤ) ^ g.card) =
          (I.card : ℤ) - 1 := by
        have hpart : (∑ g ∈ I.powerset, (-1 : ℤ) ^ g.card) =
            (∑ g ∈ I.powerset.filter (fun g => g = ∅), (-1 : ℤ) ^ g.card) +
            (∑ g ∈ I.powerset.filter (fun g => g.card = 1), (-1 : ℤ) ^ g.card) +
            (∑ g ∈ I.powerset.filter (fun g => 2 ≤ g.card), (-1 : ℤ) ^ g.card) := by
          simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g _ => ?_
          by_cases h0 : g = ∅
          · subst h0; simp
          · have hpos : 0 < g.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
            by_cases h1 : g.card = 1
            · simp [h0, h1]
            · have h2 : 2 ≤ g.card := by omega
              simp [h0, h1, h2]
        have h0sum : (∑ g ∈ I.powerset.filter (fun g => g = ∅), (-1 : ℤ) ^ g.card) = 1 := by
          rw [Finset.sum_filter]
          simp
        rw [hpow_alt, h0sum, hcard1] at hpart
        linarith
      rw [Finset.sum_sub_distrib, hge2]
      have hI_mem : I ∈ I.powerset.filter (fun g => 2 ≤ g.card) := by
        simp [show 2 ≤ I.card by omega]
      rw [Finset.sum_ite_eq' _ I (fun _ => (1 : ℤ)), if_pos hI_mem]
      ring
    · have hJpos : 1 ≤ J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ0)
      by_cases hJ1 : J.card = 1
      · have hrew : (∑ g ∈ I.powerset, syzRelVec I g * syzCoeff J g) =
            ∑ g ∈ I.powerset.filter (fun g => J ⊂ g),
              -((-1 : ℤ) ^ g.card - (if g = I then 1 else 0)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun g hg => ?_
          have hgI : g ⊆ I := Finset.mem_powerset.mp hg
          by_cases hg0 : g = ∅
          · subst hg0
            simp [syzRelVec, syzCoeff, hJ0, Finset.not_ssubset_empty]
          · by_cases hJg : J ⊂ g
            · have hg2 : 2 ≤ g.card := by have := Finset.card_lt_card hJg; omega
              simp [syzRelVec, syzCoeff, hg0, hg2, hgI, hJg, hJg.subset, hJg.ne, hJ1]
            · by_cases hsub : J ⊆ g
              · have heq : J = g := Finset.eq_of_subset_of_card_le hsub (by
                  by_contra hlt
                  exact hJg (Finset.ssubset_iff_subset_ne.mpr
                    ⟨hsub, fun h => by rw [h] at hlt; omega⟩))
                subst heq
                simp [syzRelVec, syzCoeff, hJ0, hJ1, hJg]
              · simp [syzRelVec, syzCoeff, hg0, hsub, hJg]
        rw [hrew]
        have hIJ_ne : (I \ J).Nonempty := by
          have hc : (I \ J).card = I.card - J.card := Finset.card_sdiff_of_subset hJI
          exact Finset.card_pos.mp (by omega)
        have hsum_alt : (∑ g ∈ I.powerset.filter (fun g => J ⊂ g), (-1 : ℤ) ^ g.card) = 1 := by
          have hbij : (∑ g ∈ I.powerset.filter (fun g => J ⊂ g), (-1 : ℤ) ^ g.card) =
              ∑ D ∈ (I \ J).powerset.filter (fun D => D ≠ ∅), (-1 : ℤ) ^ (D.card + 1) := by
            refine Finset.sum_nbij (fun g => g \ J) ?_ ?_ ?_ ?_
            · intro g hg
              rw [Finset.mem_filter, Finset.mem_powerset] at hg ⊢
              exact ⟨Finset.sdiff_subset_sdiff hg.1 Finset.Subset.rfl,
                Finset.nonempty_iff_ne_empty.mp (Finset.sdiff_nonempty.mpr
                  (fun h => hg.2.ne (Finset.Subset.antisymm hg.2.subset h)))⟩
            · intro g1 hg1 g2 hg2 heq
              rw [Finset.mem_coe, Finset.mem_filter] at hg1 hg2
              change g1 \ J = g2 \ J at heq
              rw [← Finset.sdiff_union_of_subset hg1.2.subset,
                ← Finset.sdiff_union_of_subset hg2.2.subset, heq]
            · intro D hD
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hD
              refine ⟨D ∪ J, ?_, ?_⟩
              · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
                refine ⟨Finset.union_subset (hD.1.trans Finset.sdiff_subset) hJI, ?_⟩
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.subset_union_right, fun heq => hD.2 ?_⟩
                ext x; simp only [Finset.notMem_empty, iff_false]
                intro hx
                exact (Finset.mem_sdiff.mp (hD.1 hx)).2 (heq ▸ Finset.mem_union_left J hx)
              · exact Finset.union_sdiff_cancel_right
                  (Disjoint.mono_left hD.1 Finset.sdiff_disjoint)
            · intro g hg
              rw [Finset.mem_filter] at hg
              have hc : (g \ J).card + 1 = g.card := by
                rw [Finset.card_sdiff_of_subset hg.2.subset, hJ1]
                have := Finset.card_le_card hg.2.subset
                omega
              rw [hc]
          rw [hbij]
          have hall : (∑ D ∈ (I \ J).powerset, (-1 : ℤ) ^ (D.card + 1)) = 0 := by
            simp_rw [pow_succ, ← Finset.sum_mul]
            rw [sum_powerset_neg_one_zero hIJ_ne, zero_mul]
          have hsplit2 : (∑ D ∈ (I \ J).powerset, (-1 : ℤ) ^ (D.card + 1)) =
              (-1 : ℤ) +
              ∑ D ∈ (I \ J).powerset.filter (fun D => D ≠ ∅), (-1 : ℤ) ^ (D.card + 1) := by
            rw [Finset.sum_filter]
            have h1 : ∀ D ∈ (I \ J).powerset, (-1 : ℤ) ^ (D.card + 1) =
                (if D = ∅ then (-1 : ℤ) else 0) +
                (if D ≠ ∅ then (-1 : ℤ) ^ (D.card + 1) else 0) := by
              intro D _; by_cases h : D = ∅ <;> simp [h]
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
            simp
          linarith
        have hI_mem : I ∈ I.powerset.filter (fun g => J ⊂ g) := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.Subset.rfl, Finset.ssubset_iff_subset_ne.mpr
            ⟨hJI, fun h => by rw [h] at hJ1; omega⟩⟩
        simp_rw [neg_sub, Finset.sum_sub_distrib]
        rw [Finset.sum_ite_eq' _ I (fun _ => (1 : ℤ)), if_pos hI_mem, hsum_alt, sub_self]
      · have hJ2 : 2 ≤ J.card := by omega
        by_cases hJeq : J = I
        · rw [hJeq] at hJ0 hJ2 ⊢
          rw [Finset.sum_eq_single I]
          · simp only [syzRelVec, syzCoeff, hJ0, ↓reduceIte, hJ2, Finset.Subset.rfl, and_self]
            have : ((-1 : ℤ) ^ I.card - 1) * ((-1 : ℤ) ^ I.card + 1) =
                ((-1 : ℤ) ^ I.card) ^ 2 - 1 := by ring
            rw [this, ← pow_mul, mul_comm, pow_mul]
            norm_num
          · intro g hg hne
            have hgI : g ⊆ I := Finset.mem_powerset.mp hg
            have hnsub : ¬ (I ⊆ g) := fun h => hne (Finset.Subset.antisymm hgI h)
            by_cases hg0 : g = ∅ <;> simp [syzCoeff, hg0, hJ0, hnsub]
          · intro h; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) h
        · have hIJ_ne : (I \ J).Nonempty := by
            have hc : (I \ J).card = I.card - J.card := Finset.card_sdiff_of_subset hJI
            have hlt : J.card < I.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hJI, hJeq⟩)
            exact Finset.card_pos.mp (by omega)
          have hsum_eq : (∑ g ∈ I.powerset, syzRelVec I g * syzCoeff J g) =
              (((-1 : ℤ) ^ J.card) * ((-1 : ℤ) ^ J.card + 1)) +
              ∑ g ∈ I.powerset.filter (fun g => J ⊂ g),
                ((-1 : ℤ) ^ g.card - (if g = I then 1 else 0)) * (-1 : ℤ) ^ J.card := by
            rw [Finset.sum_filter]
            have h1 : ∀ g ∈ I.powerset, syzRelVec I g * syzCoeff J g =
                (if g = J then ((-1 : ℤ) ^ J.card) * ((-1 : ℤ) ^ J.card + 1) else 0) +
                (if J ⊂ g then ((-1 : ℤ) ^ g.card - (if g = I then 1 else 0)) * (-1 : ℤ) ^ J.card
                 else 0) := by
              intro g hg
              have hgI : g ⊆ I := Finset.mem_powerset.mp hg
              by_cases hgJ : g = J
              · rw [hgJ]
                have hns : ¬ (J ⊂ J) := irrefl J
                simp [syzRelVec, syzCoeff, hJ0, hJ2, hJI, hJeq, hns]
              · by_cases hsub : J ⊆ g
                · have hss : J ⊂ g := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hgJ⟩
                  have hg2 : 2 ≤ g.card := le_trans hJ2 (Finset.card_le_card hsub)
                  have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
                  simp [syzRelVec, syzCoeff, hg0, hg2, hgI, hsub, Ne.symm hgJ, hss, hgJ]
                · have hnss : ¬ (J ⊂ g) := fun h => hsub h.subset
                  by_cases hg0 : g = ∅
                  · rw [hg0]; simp [syzRelVec, syzCoeff, hJ0, hnss, Ne.symm hJ0]
                  · simp [syzRelVec, syzCoeff, hg0, hJ0, hsub, hnss, hgJ]
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
            simp [Finset.mem_powerset.mpr hJI]
          rw [hsum_eq]
          have hsum_alt : (∑ g ∈ I.powerset.filter (fun g => J ⊂ g),
              (-1 : ℤ) ^ g.card * (-1 : ℤ) ^ J.card) = -1 := by
            have hbij : (∑ g ∈ I.powerset.filter (fun g => J ⊂ g),
                (-1 : ℤ) ^ g.card * (-1 : ℤ) ^ J.card) =
                ∑ D ∈ (I \ J).powerset.filter (fun D => D ≠ ∅), (-1 : ℤ) ^ D.card := by
              refine Finset.sum_nbij (fun g => g \ J) ?_ ?_ ?_ ?_
              · intro g hg
                rw [Finset.mem_filter, Finset.mem_powerset] at hg ⊢
                exact ⟨Finset.sdiff_subset_sdiff hg.1 Finset.Subset.rfl,
                  Finset.nonempty_iff_ne_empty.mp (Finset.sdiff_nonempty.mpr
                    (fun h => hg.2.ne (Finset.Subset.antisymm hg.2.subset h)))⟩
              · intro g1 hg1 g2 hg2 heq
                rw [Finset.mem_coe, Finset.mem_filter] at hg1 hg2
                change g1 \ J = g2 \ J at heq
                rw [← Finset.sdiff_union_of_subset hg1.2.subset,
                  ← Finset.sdiff_union_of_subset hg2.2.subset, heq]
              · intro D hD
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hD
                refine ⟨D ∪ J, ?_, ?_⟩
                · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
                  refine ⟨Finset.union_subset (hD.1.trans Finset.sdiff_subset) hJI, ?_⟩
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨Finset.subset_union_right, fun heq => hD.2 ?_⟩
                  ext x; simp only [Finset.notMem_empty, iff_false]
                  intro hx
                  exact (Finset.mem_sdiff.mp (hD.1 hx)).2 (heq ▸ Finset.mem_union_left J hx)
                · exact Finset.union_sdiff_cancel_right
                    (Disjoint.mono_left hD.1 Finset.sdiff_disjoint)
              · intro g hg
                rw [Finset.mem_filter] at hg
                have hc : g.card = (g \ J).card + J.card := by
                  rw [Finset.card_sdiff_of_subset hg.2.subset]
                  exact (Nat.sub_add_cancel (Finset.card_le_card hg.2.subset)).symm
                rw [hc, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
                norm_num
            rw [hbij]
            have hall := sum_powerset_neg_one_zero hIJ_ne
            have hsplit2 : (∑ D ∈ (I \ J).powerset, (-1 : ℤ) ^ D.card) =
                1 + ∑ D ∈ (I \ J).powerset.filter (fun D => D ≠ ∅), (-1 : ℤ) ^ D.card := by
              rw [Finset.sum_filter]
              have h1 : ∀ D ∈ (I \ J).powerset, (-1 : ℤ) ^ D.card =
                  (if D = ∅ then (1 : ℤ) else 0) + (if D ≠ ∅ then (-1 : ℤ) ^ D.card else 0) := by
                intro D _; by_cases h : D = ∅ <;> simp [h]
              rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
              simp
            linarith
          have hI_mem : I ∈ I.powerset.filter (fun g => J ⊂ g) := by
            rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.Subset.rfl, Finset.ssubset_iff_subset_ne.mpr ⟨hJI, hJeq⟩⟩
          simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
          rw [hsum_alt, Finset.sum_ite_eq' _ I (fun _ => (-1 : ℤ) ^ J.card), if_pos hI_mem]
          have hsq : ((-1 : ℤ) ^ J.card) * ((-1 : ℤ) ^ J.card) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          linear_combination hsq
  · refine Finset.sum_eq_zero fun g hg => ?_
    have hgI : g ⊆ I := Finset.mem_powerset.mp hg
    have hJ0 : J ≠ ∅ := fun h => hJI (h ▸ Finset.empty_subset I)
    have hnsub : ¬ (J ⊆ g) := fun h => hJI (h.trans hgI)
    by_cases hg0 : g = ∅ <;> simp [syzCoeff, hg0, hJ0, hnsub]

/-- Exact `ℤ`-module syzygy theorem: for every `T ⊆ Fin k`, every `ℤ`-linear syzygy on `syzGens T`
is a `ℤ`-linear combination of `{syzRelVec I | I ⊆ T, 3 ≤ |I|}`. -/
private lemma syz_exact_Z {k : ℕ} (T : Finset (Fin k)) :
    let relSet := T.powerset.filter fun I => 3 ≤ I.card
    let inRel (a : Finset (Fin k) → ℤ) : Prop :=
      ∃ lam : Finset (Fin k) → ℤ,
        ∀ g ∈ syzGens T, a g = ∑ I ∈ relSet, lam I * syzRelVec I g
    let isSyz (a : Finset (Fin k) → ℤ) : Prop :=
      ∀ J ∈ T.powerset, (∑ g ∈ syzGens T, a g * syzCoeff J g) = 0
    ∀ a : Finset (Fin k) → ℤ, isSyz a → inRel a := by
  intro relSet inRel isSyz
  have hinRel_zero : inRel 0 := ⟨0, fun g _ => by simp⟩
  have hinRel_add : ∀ {a b}, inRel a → inRel b → inRel (a + b) := by
    rintro a b ⟨l1, h1⟩ ⟨l2, h2⟩
    refine ⟨l1 + l2, fun g hg => ?_⟩
    simp only [Pi.add_apply, h1 g hg, h2 g hg, add_mul, Finset.sum_add_distrib]
  have hinRel_sub : ∀ {a b}, inRel a → inRel b → inRel (a - b) := by
    rintro a b ⟨l1, h1⟩ ⟨l2, h2⟩
    refine ⟨l1 - l2, fun g hg => ?_⟩
    simp only [Pi.sub_apply, h1 g hg, h2 g hg, sub_mul, Finset.sum_sub_distrib]
  have hinRel_smul : ∀ (c : ℤ) {a}, inRel a → inRel (fun g => c * a g) := by
    rintro c a ⟨l, h⟩
    refine ⟨fun I => c * l I, fun g hg => ?_⟩
    simp only [h g hg, Finset.mul_sum, mul_assoc]
  have hinRel_mem : ∀ I ∈ relSet, inRel (syzRelVec I) := by
    intro I hI
    refine ⟨fun K => if K = I then 1 else 0, fun g _ => ?_⟩
    simp [hI]
  have hisSyz_rel : ∀ I ∈ relSet, isSyz (syzRelVec I) := by
    intro I hI J _
    rw [Finset.mem_filter, Finset.mem_powerset] at hI
    have h1 : (∑ g ∈ syzGens T, syzRelVec I g * syzCoeff J g) =
        ∑ g ∈ T.powerset, syzRelVec I g * syzCoeff J g := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro g hg hnot
      rw [syzGens, Finset.mem_filter] at hnot
      have hne : g ≠ ∅ ∧ ¬ (2 ≤ g.card) := by tauto
      simp [syzRelVec, hne.1, hne.2]
    have h2 : (∑ g ∈ I.powerset, syzRelVec I g * syzCoeff J g) =
        ∑ g ∈ T.powerset, syzRelVec I g * syzCoeff J g := by
      refine Finset.sum_subset (Finset.powerset_mono.mpr hI.1) ?_
      intro g hg hnot
      rw [Finset.mem_powerset] at hnot
      by_cases hg0 : g = ∅
      · exact absurd (hg0 ▸ Finset.empty_subset I) hnot
      · simp [syzRelVec, hg0, hnot]
    rw [h1, ← h2]
    exact syzRelVec_is_syzygy I hI.2 J
  have hisSyz_sub : ∀ {a b}, isSyz a → isSyz b → isSyz (a - b) := by
    intro a b ha hb J hJ
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, ha J hJ, hb J hJ, sub_self]
  have hstep1 : ∀ a, isSyz a → inRel (fun g => (2 : ℤ) ^ T.card * a g) := by
    intro a ha
    have hind : ∀ m : ℕ, ∃ b : Finset (Fin k) → ℤ,
        isSyz b ∧ inRel (fun g => (2 : ℤ) ^ m * a g - b g) ∧
        ∀ g ∈ syzGens T, T.card < m + g.card → g.card % 2 = 1 → b g = 0 := by
      intro m
      induction m with
      | zero =>
          refine ⟨a, ha, ?_, ?_⟩
          · have : (fun g => (2 : ℤ) ^ 0 * a g - a g) = 0 := by ext g; simp
            rw [this]; exact hinRel_zero
          · intro g hg hlt _
            rw [syzGens, Finset.mem_filter, Finset.mem_powerset] at hg
            have := Finset.card_le_card hg.1
            omega
      | succ m ih =>
          obtain ⟨b, hb_syz, hb_rel, hb_zero⟩ := ih
          let level :=
            T.powerset.filter fun I => I.card = T.card - m ∧ I.card % 2 = 1 ∧ 3 ≤ I.card
          let corr : Finset (Fin k) → ℤ := fun g => ∑ I ∈ level, b I * syzRelVec I g
          have hcorr_inRel : inRel corr := by
            have : ∀ s : Finset (Finset (Fin k)), s ⊆ relSet →
                inRel (fun g => ∑ I ∈ s, b I * syzRelVec I g) := by
              intro s hs
              induction s using Finset.cons_induction with
              | empty =>
                  have : (fun g : Finset (Fin k) => ∑ I ∈ (∅ : Finset (Finset (Fin k))),
                      b I * syzRelVec I g) = 0 := by ext g; simp
                  rw [this]; exact hinRel_zero
              | cons I s hIs ihs =>
                  have hI_mem : I ∈ relSet := hs (Finset.mem_cons_self I s)
                  have hs_sub : s ⊆ relSet := fun x hx => hs (Finset.mem_cons_of_mem hx)
                  have hsum : (fun g => ∑ K ∈ Finset.cons I s hIs, b K * syzRelVec K g) =
                      (fun g => b I * syzRelVec I g) +
                        (fun g => ∑ K ∈ s, b K * syzRelVec K g) := by
                    ext g
                    change ∑ K ∈ Finset.cons I s hIs, b K * syzRelVec K g = _
                    rw [Finset.sum_cons]
                    rfl
                  rw [hsum]
                  exact hinRel_add (hinRel_smul (b I) (hinRel_mem I hI_mem)) (ihs hs_sub)
            refine this level ?_
            intro I hI
            rw [Finset.mem_filter] at hI ⊢
            exact ⟨hI.1, hI.2.2.2⟩
          have hcorr_syz : isSyz corr := by
            intro J hJ
            simp only [corr, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun I hI => ?_
            rw [Finset.mem_filter] at hI
            have hI_rel : I ∈ relSet := Finset.mem_filter.mpr ⟨hI.1, hI.2.2.2⟩
            simp only [mul_assoc, ← Finset.mul_sum, hisSyz_rel I hI_rel J hJ, mul_zero]
          let b' : Finset (Fin k) → ℤ := fun g => 2 * b g + corr g
          refine ⟨b', ?_, ?_, ?_⟩
          · intro J hJ
            simp only [b', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
              hb_syz J hJ, hcorr_syz J hJ, mul_zero, add_zero]
          · have hdiff : (fun g => (2 : ℤ) ^ (m + 1) * a g - b' g) =
                (fun g => 2 * ((2 : ℤ) ^ m * a g - b g)) - corr := by
              ext g; simp only [b', Pi.sub_apply, pow_succ']; ring
            rw [hdiff]
            exact hinRel_sub (hinRel_smul 2 hb_rel) hcorr_inRel
          · intro g hg hlt hodd
            rw [syzGens, Finset.mem_filter, Finset.mem_powerset] at hg
            have hg_card_ge2 : 2 ≤ g.card := by
              rcases hg.2 with rfl | h2
              · simp at hodd
              · exact h2
            have hg_card_ge3 : 3 ≤ g.card := by omega
            by_cases hprev : T.card < m + g.card
            · have hbg : b g = 0 := hb_zero g (Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr hg.1, Or.inr hg_card_ge2⟩) hprev hodd
              have hcg : corr g = 0 := by
                refine Finset.sum_eq_zero fun I hI => ?_
                rw [Finset.mem_filter] at hI
                have hg_not_sub : ¬ (g ⊆ I) := fun hsub => by
                  have := Finset.card_le_card hsub; omega
                have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
                simp [syzRelVec, hg0, hg_not_sub]
              simp [b', hbg, hcg]
            · have hcard_eq : g.card = T.card - m := by omega
              have hg_level : g ∈ level := by
                rw [Finset.mem_filter, Finset.mem_powerset]
                exact ⟨hg.1, hcard_eq, hodd, hg_card_ge3⟩
              have hcg : corr g = -2 * b g := by
                rw [show corr g = ∑ I ∈ level, b I * syzRelVec I g from rfl,
                  Finset.sum_eq_single g]
                · have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
                  have hneg1 : (-1 : ℤ) ^ g.card = -1 := by
                    rw [show g.card = 2 * (g.card / 2) + 1 by omega, pow_add, pow_mul]
                    norm_num
                  simp only [syzRelVec, hg0, ↓reduceIte, hg_card_ge2, Finset.Subset.rfl,
                    and_self, hneg1]
                  ring
                · intro I hI hIg
                  rw [Finset.mem_filter] at hI
                  have hg_not_sub : ¬ (g ⊆ I) := fun hsub => hIg.symm
                    (Finset.eq_of_subset_of_card_le hsub (by omega))
                  have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
                  simp [syzRelVec, hg0, hg_not_sub]
                · intro h; exact absurd hg_level h
              simp [b', hcg]
    obtain ⟨b, hb_syz, hb_rel, hb_zero⟩ := hind T.card
    have hb_all_zero : ∀ g ∈ syzGens T, b g = 0 := by
      have hdown : ∀ s : ℕ, ∀ g ∈ syzGens T, T.card ≤ s + g.card → b g = 0 := by
        intro s
        induction s with
        | zero =>
            intro g hg hle
            rw [syzGens, Finset.mem_filter, Finset.mem_powerset] at hg
            have hg_eq : g = T := Finset.eq_of_subset_of_card_le hg.1 (by omega)
            rw [hg_eq]
            by_cases hodd : T.card % 2 = 1
            · refine hb_zero T (Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hg_eq ▸ hg.2⟩) ?_ hodd
              rcases hg_eq ▸ hg.2 with h0 | h2
              · rw [h0] at hodd; simp at hodd
              · omega
            · have hJ := hb_syz T (Finset.mem_powerset.mpr Finset.Subset.rfl)
              rw [Finset.sum_eq_single T] at hJ
              · rcases hg_eq ▸ hg.2 with h0 | h2
                · rw [h0] at hJ ⊢; simp [syzCoeff] at hJ; exact hJ
                · have hT0 : T ≠ ∅ := ne_empty_of_card_pos' (by omega)
                  have hpos1 : (-1 : ℤ) ^ T.card = 1 := by
                    rw [show T.card = 2 * (T.card / 2) by omega, pow_mul]; norm_num
                  simp only [syzCoeff, hT0, ↓reduceIte, Finset.Subset.rfl, hpos1] at hJ
                  linarith
              · intro h hh hne
                rw [syzGens, Finset.mem_filter, Finset.mem_powerset] at hh
                have hnsub : ¬ (T ⊆ h) := fun hsub => hne (Finset.Subset.antisymm hh.1 hsub)
                by_cases hh0 : h = ∅
                · subst hh0; simp [syzCoeff, Ne.symm hne]
                · simp [syzCoeff, hh0, hnsub]
              · intro h
                exact absurd (Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hg_eq ▸ hg.2⟩) h
        | succ s ihs =>
            intro g hg hle
            by_cases hgt : T.card ≤ s + g.card
            · exact ihs g hg hgt
            · have hg_mem := hg
              rw [syzGens, Finset.mem_filter, Finset.mem_powerset] at hg_mem
              by_cases hodd : g.card % 2 = 1
              · have hg2 : 2 ≤ g.card := by
                  rcases hg_mem.2 with rfl | h2
                  · simp at hodd
                  · exact h2
                exact hb_zero g hg (by omega) hodd
              · have hJ := hb_syz g (Finset.mem_powerset.mpr hg_mem.1)
                rw [Finset.sum_eq_single g] at hJ
                · rcases hg_mem.2 with rfl | h2
                  · simp [syzCoeff] at hJ; exact hJ
                  · have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
                    have hpos1 : (-1 : ℤ) ^ g.card = 1 := by
                      rw [show g.card = 2 * (g.card / 2) by omega, pow_mul]; norm_num
                    simp only [syzCoeff, hg0, ↓reduceIte, Finset.Subset.rfl, hpos1] at hJ
                    linarith
                · intro h hh hne
                  by_cases hsub : g ⊆ h
                  · have hlt : g.card < h.card := Finset.card_lt_card
                      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
                    rw [ihs h hh (by omega), zero_mul]
                  · by_cases hh0 : h = ∅
                    · subst hh0
                      have hg0 : g ≠ ∅ := fun h0 => hsub (h0 ▸ Finset.Subset.rfl)
                      simp [syzCoeff, hg0]
                    · simp [syzCoeff, hh0, hsub]
                · intro h; exact absurd hg h
      intro g hg
      exact hdown T.card g hg (by omega)
    obtain ⟨lam, hlam⟩ := hb_rel
    refine ⟨lam, fun g hg => ?_⟩
    have := hlam g hg
    dsimp only at this
    rw [hb_all_zero g hg, sub_zero] at this
    exact this
  have hstep2 : ∀ a, isSyz a → ∃ c : Finset (Fin k) → ℤ,
      isSyz c ∧ inRel (fun g => a g - 2 * c g) := by
    intro a ha
    by_cases hT2 : T.card < 2
    · refine ⟨0, fun J _ => by simp, ?_⟩
      refine ⟨0, fun g hg => ?_⟩
      rw [syzGens, Finset.mem_filter, Finset.mem_powerset] at hg
      have hg0 : g = ∅ := by
        rcases hg.2 with rfl | h2
        · rfl
        · have := Finset.card_le_card hg.1; omega
      subst hg0
      have hJ := ha ∅ (Finset.empty_mem_powerset T)
      have hsing : syzGens T = {∅} := by
        ext x
        simp only [syzGens, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, rfl | h2⟩
          · rfl
          · have := Finset.card_le_card hx; omega
        · rintro rfl; exact ⟨Finset.empty_subset T, Or.inl rfl⟩
      rw [hsing, Finset.sum_singleton] at hJ
      simp [syzCoeff] at hJ
      simp [hJ]
    · have hT_pos : 0 < T.card := by omega
      obtain ⟨t0, ht0⟩ := Finset.card_pos.mp hT_pos
      have hmod2_syz : ∀ b, isSyz b →
          (∀ J ∈ T.powerset, 1 ≤ J.card →
            (2 : ℤ) ∣ ∑ g ∈ syzGens T, if J ⊂ g then b g else 0) ∧
          (2 : ℤ) ∣ (b ∅ + ∑ g ∈ syzGens T, if 2 ≤ g.card then b g else 0) := by
        intro b hb
        constructor
        · intro J hJ hJ1
          have h0 := hb J hJ
          have hJ0 : J ≠ ∅ := ne_empty_of_card_pos' (by omega)
          have hdiff : (∑ g ∈ syzGens T, if J ⊂ g then b g else 0) -
              (∑ g ∈ syzGens T, b g * syzCoeff J g) =
              ∑ g ∈ syzGens T, ((if J ⊂ g then (1 : ℤ) else 0) - syzCoeff J g) * b g := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun g _ => ?_
            by_cases h : J ⊂ g <;> simp [h] <;> ring
          rw [h0, sub_zero] at hdiff
          rw [hdiff]
          refine Finset.dvd_sum fun g _ => ?_
          refine dvd_mul_of_dvd_left ?_ _
          by_cases hg0 : g = ∅
          · subst hg0; simp [syzCoeff, hJ0, Finset.not_ssubset_empty]
          · by_cases hss : J ⊂ g
            · simp only [syzCoeff, hg0, ↓reduceIte, hss, hss.subset, hss.ne]
              have hparity : (2 : ℤ) ∣ (1 - (-1 : ℤ) ^ J.card) := by
                rcases Nat.even_or_odd J.card with ⟨r, hr⟩ | ⟨r, hr⟩
                · rw [hr, ← two_mul, pow_mul]; norm_num
                · rw [hr, pow_add, pow_mul]; norm_num
              simpa using hparity
            · by_cases hsub : J ⊆ g
              · have heq : J = g := Finset.Subset.antisymm hsub (by
                  by_contra hns
                  exact hss (Finset.ssubset_iff_subset_ne.mpr
                    ⟨hsub, fun he => hns (he ▸ Finset.Subset.rfl)⟩))
                simp only [syzCoeff, hg0, ↓reduceIte, hss, hsub, heq]
                have hparity : (2 : ℤ) ∣ -((-1 : ℤ) ^ g.card + 1) := by
                  rcases Nat.even_or_odd g.card with ⟨r, hr⟩ | ⟨r, hr⟩
                  · rw [hr, ← two_mul, pow_mul]; norm_num
                  · rw [hr, pow_add, pow_mul]; norm_num
                simpa using hparity
              · simp [syzCoeff, hg0, hss, hsub]
        · have h0 := hb ∅ (Finset.empty_mem_powerset T)
          have hsum_eq : b ∅ + (∑ g ∈ syzGens T, if 2 ≤ g.card then b g else 0) =
              ∑ g ∈ syzGens T, b g * syzCoeff ∅ g := by
            have h1 : ∀ g ∈ syzGens T, b g * syzCoeff ∅ g =
                (if g = ∅ then b g else 0) + (if 2 ≤ g.card then b g else 0) := by
              intro g hg
              rw [syzGens, Finset.mem_filter] at hg
              rcases hg.2 with rfl | h2
              · simp [syzCoeff]
              · have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
                simp [syzCoeff, hg0, h2, Ne.symm hg0]
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
            have hmem0 : (∅ : Finset (Fin k)) ∈ syzGens T := by simp [syzGens]
            rw [Finset.sum_ite_eq' _ ∅ b, if_pos hmem0]
          rw [hsum_eq, h0]
          exact dvd_zero 2
      have hind2 : ∀ s : ℕ, s ≤ T.card - 2 →
          ∃ b : Finset (Fin k) → ℤ,
            isSyz b ∧ inRel (a - b) ∧
            ∀ g ∈ syzGens T, T.card ≤ s + g.card → (2 : ℤ) ∣ b g := by
        intro s hs
        induction s with
        | zero =>
            refine ⟨a, ha, ?_, ?_⟩
            · rw [sub_self]; exact hinRel_zero
            · intro g hg hle
              rw [syzGens, Finset.mem_filter, Finset.mem_powerset] at hg
              have hgT : g = T := Finset.eq_of_subset_of_card_le hg.1 (by omega)
              rw [hgT]
              let J := T.erase t0
              have hJ_mem : J ∈ T.powerset := Finset.mem_powerset.mpr (Finset.erase_subset t0 T)
              have hJ_card : 1 ≤ J.card := by
                rw [Finset.card_erase_of_mem ht0]; omega
              have hdvd := (hmod2_syz a ha).1 J hJ_mem hJ_card
              have honly : (∑ h ∈ syzGens T, if J ⊂ h then a h else 0) = a T := by
                rw [Finset.sum_eq_single T]
                · exact if_pos (Finset.erase_ssubset ht0)
                · intro h hh hne
                  rw [syzGens, Finset.mem_filter, Finset.mem_powerset] at hh
                  have hnot : ¬ (J ⊂ h) := by
                    intro hss
                    have hlt : J.card < h.card := Finset.card_lt_card hss
                    rw [Finset.card_erase_of_mem ht0] at hlt
                    exact hne (Finset.eq_of_subset_of_card_le hh.1 (by omega))
                  simp [hnot]
                · intro h
                  exact absurd (Finset.mem_filter.mpr
                    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, Or.inr (by omega)⟩) h
              rwa [honly] at hdvd
        | succ s ihs =>
            obtain ⟨b, hb_syz, hb_rel, hb_dvd⟩ := ihs (by omega)
            let m := T.card - (s + 1)
            have hm2 : 2 ≤ m := by omega
            let missLevel := T.powerset.filter fun J0 => J0.card = m ∧ t0 ∉ J0
            let corr : Finset (Fin k) → ℤ :=
              fun g => ∑ J0 ∈ missLevel, b J0 * syzRelVec (insert t0 J0) g
            have hcorr_inRel : inRel corr := by
              have : ∀ S : Finset (Finset (Fin k)),
                  (∀ J0 ∈ S, insert t0 J0 ∈ relSet) →
                  inRel (fun g => ∑ J0 ∈ S, b J0 * syzRelVec (insert t0 J0) g) := by
                intro S hS
                induction S using Finset.cons_induction with
                | empty =>
                    have : (fun g : Finset (Fin k) => ∑ J0 ∈ (∅ : Finset (Finset (Fin k))),
                        b J0 * syzRelVec (insert t0 J0) g) = 0 := by ext g; simp
                    rw [this]; exact hinRel_zero
                | cons J0 S hJ0 ihS =>
                    have hmem : insert t0 J0 ∈ relSet := hS J0 (Finset.mem_cons_self _ _)
                    have hS' : ∀ K ∈ S, insert t0 K ∈ relSet := fun K hK =>
                      hS K (Finset.mem_cons_of_mem hK)
                    have hsum : (fun g => ∑ K ∈ Finset.cons J0 S hJ0,
                        b K * syzRelVec (insert t0 K) g) =
                        (fun g => b J0 * syzRelVec (insert t0 J0) g) +
                        (fun g => ∑ K ∈ S, b K * syzRelVec (insert t0 K) g) := by
                      ext g
                      change ∑ K ∈ Finset.cons J0 S hJ0, b K * syzRelVec (insert t0 K) g = _
                      rw [Finset.sum_cons]
                      rfl
                    rw [hsum]
                    exact hinRel_add (hinRel_smul (b J0) (hinRel_mem _ hmem)) (ihS hS')
              refine this missLevel ?_
              intro J0 hJ0
              rw [Finset.mem_filter, Finset.mem_powerset] at hJ0
              rw [Finset.mem_filter, Finset.mem_powerset]
              refine ⟨Finset.insert_subset ht0 hJ0.1, ?_⟩
              rw [Finset.card_insert_of_notMem hJ0.2.2]
              omega
            have hcorr_syz : isSyz corr := by
              intro J hJ
              simp only [corr, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun J0 hJ0 => ?_
              rw [Finset.mem_filter, Finset.mem_powerset] at hJ0
              have hmem : insert t0 J0 ∈ relSet := by
                rw [Finset.mem_filter, Finset.mem_powerset]
                exact ⟨Finset.insert_subset ht0 hJ0.1, by
                  rw [Finset.card_insert_of_notMem hJ0.2.2]; omega⟩
              simp only [mul_assoc, ← Finset.mul_sum, hisSyz_rel _ hmem J hJ, mul_zero]
            let b' : Finset (Fin k) → ℤ :=
              fun g => b g - (if m % 2 = 0 then corr g else -corr g)
            have hb'_syz : isSyz b' := by
              by_cases hme : m % 2 = 0
              · simp only [b', hme, ↓reduceIte]; exact hisSyz_sub hb_syz hcorr_syz
              · simp only [b', hme, ↓reduceIte, sub_neg_eq_add]
                intro J hJ
                simp only [add_mul, Finset.sum_add_distrib, hb_syz J hJ, hcorr_syz J hJ, add_zero]
            have hb'_rel : inRel (a - b') := by
              have hrew : a - b' =
                  (a - b) + (if m % 2 = 0 then corr else fun g => (-1) * corr g) := by
                ext g
                by_cases hme : m % 2 = 0
                · simp only [b', hme, ↓reduceIte, Pi.sub_apply, Pi.add_apply]; ring
                · simp only [b', hme, ↓reduceIte, Pi.sub_apply, Pi.add_apply]; ring
              rw [hrew]
              by_cases hme : m % 2 = 0
              · simp only [hme, ↓reduceIte]; exact hinRel_add hb_rel hcorr_inRel
              · simp only [hme, ↓reduceIte]
                exact hinRel_add hb_rel (hinRel_smul (-1) hcorr_inRel)
            have hcorr_gt_even : ∀ g ∈ syzGens T, m < g.card → (2 : ℤ) ∣ corr g := by
              intro g _ hgt
              refine Finset.dvd_sum fun J0 hJ0 => ?_
              rw [Finset.mem_filter] at hJ0
              refine dvd_mul_of_dvd_right ?_ _
              have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
              by_cases hsub : g ⊆ insert t0 J0
              · have hcardI : (insert t0 J0).card = m + 1 := by
                  rw [Finset.card_insert_of_notMem hJ0.2.2, hJ0.2.1]
                have hge : g = insert t0 J0 :=
                  Finset.eq_of_subset_of_card_le hsub (by omega)
                rw [hge]
                have hI0 : insert t0 J0 ≠ ∅ := Finset.insert_ne_empty t0 J0
                have hI2 : 2 ≤ (insert t0 J0).card := by omega
                simp only [syzRelVec, hI0, ↓reduceIte, hI2, Finset.Subset.rfl, and_self]
                rcases Nat.even_or_odd (insert t0 J0).card with ⟨r, hr⟩ | ⟨r, hr⟩
                · rw [hr, ← two_mul, pow_mul]; norm_num
                · rw [hr, pow_add, pow_mul]; norm_num
              · simp [syzRelVec, hg0, hsub]
            have hb'_gt_even : ∀ g ∈ syzGens T, m < g.card → (2 : ℤ) ∣ b' g := by
              intro g hg hgt
              have h1 := hb_dvd g hg (by omega)
              have h2 := hcorr_gt_even g hg hgt
              by_cases hme : m % 2 = 0
              · simp only [b', hme, ↓reduceIte]; exact dvd_sub h1 h2
              · simp only [b', hme, ↓reduceIte, sub_neg_eq_add]; exact dvd_add h1 h2
            have hb'_miss_even : ∀ g ∈ syzGens T, g.card = m → t0 ∉ g → (2 : ℤ) ∣ b' g := by
              intro g hg hgm hnt0
              rw [syzGens, Finset.mem_filter, Finset.mem_powerset] at hg
              have hg_miss : g ∈ missLevel := by
                rw [Finset.mem_filter, Finset.mem_powerset]
                exact ⟨hg.1, hgm, hnt0⟩
              have hcg : corr g = (-1 : ℤ) ^ m * b g := by
                rw [show corr g = ∑ J0 ∈ missLevel, b J0 * syzRelVec (insert t0 J0) g from rfl,
                  Finset.sum_eq_single g]
                · have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
                  have hsub : g ⊆ insert t0 g := Finset.subset_insert t0 g
                  have hne : g ≠ insert t0 g := fun h => hnt0 (h ▸ Finset.mem_insert_self t0 g)
                  simp only [syzRelVec, hg0, ↓reduceIte, hgm, hm2, hsub, and_self, hne, sub_zero,
                    mul_comm]
                · intro J0 hJ0 hne
                  rw [Finset.mem_filter] at hJ0
                  have hnsub : ¬ (g ⊆ insert t0 J0) := by
                    intro hsub
                    have hsubJ0 : g ⊆ J0 := fun x hx => by
                      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxJ0
                      · exact absurd hx hnt0
                      · exact hxJ0
                    exact hne.symm (Finset.eq_of_subset_of_card_le hsubJ0 (by omega))
                  have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
                  simp [syzRelVec, hg0, hnsub]
                · intro h; exact absurd hg_miss h
              by_cases hme : m % 2 = 0
              · have hp : (-1 : ℤ) ^ m = 1 := by
                  rw [show m = 2 * (m / 2) by omega, pow_mul]; norm_num
                simp [b', hme, hcg, hp]
              · have hp : (-1 : ℤ) ^ m = -1 := by
                  rw [show m = 2 * (m / 2) + 1 by omega, pow_add, pow_mul]; norm_num
                simp [b', hme, hcg, hp]
            refine ⟨b', hb'_syz, hb'_rel, ?_⟩
            intro g hg hle
            by_cases hgt : m < g.card
            · exact hb'_gt_even g hg hgt
            · have hgm : g.card = m := by omega
              by_cases hnt0 : t0 ∉ g
              · exact hb'_miss_even g hg hgm hnt0
              · push_neg at hnt0
                let J := g.erase t0
                have hg_sub : g ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hg).1
                have hJ_mem : J ∈ T.powerset :=
                  Finset.mem_powerset.mpr ((Finset.erase_subset t0 g).trans hg_sub)
                have hJ_card : 1 ≤ J.card := by
                  rw [Finset.card_erase_of_mem hnt0]; omega
                have hdvd := (hmod2_syz b' hb'_syz).1 J hJ_mem hJ_card
                have hrest : (2 : ℤ) ∣ ∑ h ∈ (syzGens T).erase g,
                    if J ⊂ h then b' h else 0 := by
                  refine Finset.dvd_sum fun h hh => ?_
                  have hne : h ≠ g := (Finset.mem_erase.mp hh).1
                  have hh_mem : h ∈ syzGens T := (Finset.mem_erase.mp hh).2
                  by_cases hss : J ⊂ h
                  · simp only [hss, ↓reduceIte]
                    have hcard_ge : m ≤ h.card := by
                      have hlt := Finset.card_lt_card hss
                      rw [Finset.card_erase_of_mem hnt0] at hlt
                      omega
                    by_cases hgt' : m < h.card
                    · exact hb'_gt_even h hh_mem hgt'
                    · have hhm : h.card = m := by omega
                      have hnt0' : t0 ∉ h := by
                        intro ht0h
                        have hsub : g ⊆ h := by
                          intro x hx
                          by_cases hxt : x = t0
                          · exact hxt ▸ ht0h
                          · exact hss.subset (Finset.mem_erase.mpr ⟨hxt, hx⟩)
                        exact hne.symm (Finset.eq_of_subset_of_card_le hsub (by omega))
                      exact hb'_miss_even h hh_mem hhm hnt0'
                  · simp [hss]
                have hsum_split : (∑ h ∈ syzGens T, if J ⊂ h then b' h else 0) =
                    b' g + ∑ h ∈ (syzGens T).erase g, if J ⊂ h then b' h else 0 := by
                  rw [← Finset.add_sum_erase _ _ hg, if_pos (Finset.erase_ssubset hnt0)]
                rw [hsum_split] at hdvd
                have := dvd_sub hdvd hrest
                simpa using this
      obtain ⟨b, hb_syz, hb_rel, hb_dvd⟩ := hind2 (T.card - 2) (le_refl _)
      have hb_all_even : ∀ g ∈ syzGens T, (2 : ℤ) ∣ b g := by
        intro g hg
        have hg_mem := hg
        rw [syzGens, Finset.mem_filter] at hg_mem
        rcases hg_mem.2 with rfl | h2
        · have hdvd := (hmod2_syz b hb_syz).2
          have hsum_even : (2 : ℤ) ∣ ∑ h ∈ syzGens T, if 2 ≤ h.card then b h else 0 := by
            refine Finset.dvd_sum fun h hh => ?_
            by_cases hh2 : 2 ≤ h.card
            · simp only [hh2, ↓reduceIte]
              exact hb_dvd h hh (by omega)
            · simp [hh2]
          have := dvd_sub hdvd hsum_even
          simpa using this
        · exact hb_dvd g hg (by omega)
      let c : Finset (Fin k) → ℤ := fun g => b g / 2
      have hbc : ∀ g ∈ syzGens T, 2 * c g = b g := fun g hg =>
        Int.mul_ediv_cancel' (hb_all_even g hg)
      refine ⟨c, ?_, ?_⟩
      · intro J hJ
        have h0 := hb_syz J hJ
        have h2 : (2 : ℤ) * (∑ g ∈ syzGens T, c g * syzCoeff J g) = 0 := by
          rw [Finset.mul_sum, ← h0]
          refine Finset.sum_congr rfl fun g hg => ?_
          rw [← mul_assoc, hbc g hg]
        linarith
      · obtain ⟨lam, hlam⟩ := hb_rel
        refine ⟨lam, fun g hg => ?_⟩
        dsimp only
        rw [hbc g hg]
        exact hlam g hg
  have hiter : ∀ (m : ℕ) (a : Finset (Fin k) → ℤ), isSyz a →
      ∃ c : Finset (Fin k) → ℤ, isSyz c ∧ inRel (fun g => a g - (2 : ℤ) ^ m * c g) := by
    intro m
    induction m with
    | zero =>
        intro a ha
        refine ⟨a, ha, ?_⟩
        have : (fun g => a g - (2 : ℤ) ^ 0 * a g) = 0 := by ext g; simp
        rw [this]; exact hinRel_zero
    | succ m ihm =>
        intro a ha
        obtain ⟨c1, hc1_syz, hc1_rel⟩ := hstep2 a ha
        obtain ⟨c2, hc2_syz, hc2_rel⟩ := ihm c1 hc1_syz
        refine ⟨c2, hc2_syz, ?_⟩
        have hrew : (fun g => a g - (2 : ℤ) ^ (m + 1) * c2 g) =
            (fun g => a g - 2 * c1 g) + (fun g => 2 * (c1 g - (2 : ℤ) ^ m * c2 g)) := by
          ext g; simp only [Pi.add_apply, pow_succ']; ring
        rw [hrew]
        exact hinRel_add hc1_rel (hinRel_smul 2 hc2_rel)
  intro a ha
  obtain ⟨c, hc_syz, hc_rel⟩ := hiter T.card a ha
  have hc_step1 := hstep1 c hc_syz
  have hrew : a = (fun g => a g - (2 : ℤ) ^ T.card * c g) +
      (fun g => (2 : ℤ) ^ T.card * c g) := by
    ext g; simp only [Pi.add_apply]; ring
  rw [hrew]
  exact hinRel_add hc_rel hc_step1


/-! ### Section C: Relations, Change of Variables, Normal Form, and Exact `RO(U(n))` Presentation -/

private lemma prod_sub_eq_sum {R α : Type*} [CommRing R] [DecidableEq α]
    (s u : α → R) (S : Finset α) :
    (∏ i ∈ S, (s i - u i)) =
      ∑ D ∈ S.powerset, (-1 : R) ^ D.card * (∏ i ∈ S \ D, s i) * (∏ i ∈ D, u i) := by
  have h : (∏ i ∈ S, (s i - u i)) = ∏ i ∈ S, (-u i + s i) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [h, Finset.prod_add]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.prod_neg]
  ring

private lemma prod_quad_eq_sum {R α : Type*} [CommRing R] [DecidableEq α]
    (s p u : α → R) (C : Finset α) :
    (∏ i ∈ C, (s i * u i - p i)) =
      ∑ E ∈ C.powerset,
        (-1 : R) ^ (C.card - E.card) * (∏ i ∈ C \ E, p i) * (∏ i ∈ E, s i) * (∏ i ∈ E, u i) := by
  have h : (∏ i ∈ C, (s i * u i - p i)) = ∏ i ∈ C, (s i * u i + -p i) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [h, Finset.prod_add]
  refine Finset.sum_congr rfl fun E hE => ?_
  have hEC : E ⊆ C := Finset.mem_powerset.mp hE
  rw [Finset.prod_mul_distrib, Finset.prod_neg, Finset.card_sdiff_of_subset hEC]
  ring

private lemma prod_u_mul_u {R α : Type*} [CommRing R] [DecidableEq α]
    (u v s p : α → R) (hs : ∀ i, u i + v i = s i) (hp : ∀ i, u i * v i = p i)
    (A B : Finset α) :
    (∏ i ∈ A, u i) * (∏ i ∈ B, u i) =
      ∑ E ∈ (A ∩ B).powerset,
        (-1 : R) ^ ((A ∩ B).card - E.card) * (∏ i ∈ (A ∩ B) \ E, p i) *
          (∏ i ∈ E, s i) * (∏ i ∈ symmDiff A B ∪ E, u i) := by
  have hA : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have hB : B = (B \ A) ∪ (A ∩ B) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
  have hdisjA : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hdisjB : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A
  have hdisjSD : Disjoint (A \ B) (B \ A) :=
    Disjoint.mono_right Finset.sdiff_subset Finset.sdiff_disjoint
  have hsymm : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hsplit : (∏ i ∈ A, u i) * (∏ i ∈ B, u i) =
      (∏ i ∈ symmDiff A B, u i) * (∏ i ∈ A ∩ B, (u i * u i)) := by
    conv_lhs => arg 1; rw [hA]
    conv_lhs => arg 2; rw [hB]
    rw [Finset.prod_union hdisjA, Finset.prod_union hdisjB, Finset.prod_mul_distrib,
      hsymm, Finset.prod_union hdisjSD]
    ring
  have hsq : ∀ i, u i * u i = s i * u i - p i := fun i => by
    rw [← hs i, ← hp i]; ring
  rw [hsplit]
  simp_rw [hsq]
  rw [prod_quad_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E hE => ?_
  have hdisjE : Disjoint (symmDiff A B) E := by
    refine Disjoint.mono_right (Finset.mem_powerset.mp hE) ?_
    rw [hsymm]
    exact Finset.disjoint_union_left.mpr ⟨hdisjA, hdisjB⟩
  rw [Finset.prod_union hdisjE]
  ring

private lemma prod_u_mul_v {R α : Type*} [CommRing R] [DecidableEq α]
    (u v s p : α → R) (hs : ∀ i, u i + v i = s i) (hp : ∀ i, u i * v i = p i)
    (A B : Finset α) :
    (∏ i ∈ A, u i) * (∏ i ∈ B, v i) =
      (∏ i ∈ A ∩ B, p i) *
        ∑ D ∈ (B \ A).powerset,
          (-1 : R) ^ D.card * (∏ i ∈ (B \ A) \ D, s i) * (∏ i ∈ (A \ B) ∪ D, u i) := by
  have hA : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have hB : B = (B \ A) ∪ (A ∩ B) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
  have hdisjA : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hdisjB : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A
  have hsplit : (∏ i ∈ A, u i) * (∏ i ∈ B, v i) =
      (∏ i ∈ A ∩ B, p i) * ((∏ i ∈ A \ B, u i) * (∏ i ∈ B \ A, (s i - u i))) := by
    conv_lhs => arg 1; rw [hA]
    conv_lhs => arg 2; rw [hB]
    rw [Finset.prod_union hdisjA, Finset.prod_union hdisjB]
    have hp_eq : (∏ i ∈ A ∩ B, u i) * (∏ i ∈ A ∩ B, v i) = ∏ i ∈ A ∩ B, p i := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hp i
    have hv_eq : (∏ i ∈ B \ A, v i) = ∏ i ∈ B \ A, (s i - u i) :=
      Finset.prod_congr rfl fun i _ => by rw [← hs i]; ring
    rw [hv_eq, ← hp_eq]
    ring
  rw [hsplit, prod_sub_eq_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun D hD => ?_
  have hdisjD : Disjoint (A \ B) D :=
    Disjoint.mono_right ((Finset.mem_powerset.mp hD).trans Finset.sdiff_subset)
      Finset.sdiff_disjoint
  rw [Finset.prod_union hdisjD]
  ring

/-! #### Evaluating `roEvalMap n` on helpers and proving `Ideal.span (RORelations n) ≤ ker` -/

private lemma conjInv_pairU (n : ℕ) (hn : 1 ≤ n) (i : Fin ((n + 1) / 2)) :
    conjInv n (pairU n i) = pairV n i := by
  unfold pairU pairV
  split_ifs with h
  · exact conjInv_lambdaChar n (i.1 + 1) (by omega)
  · exact conjInv_lambdaChar n n (le_refl n) |>.trans (by
      rw [Nat.sub_self]
      have h0 : lambdaChar n 0 = 1 := by
        unfold lambdaChar
        rw [Finset.powersetCard_zero, Finset.sum_singleton]
        simp only [Finset.notMem_empty, ↓reduceIte]
        rfl
      rw [h0, mul_one])

private lemma conjInv_pairV (n : ℕ) (hn : 1 ≤ n) (i : Fin ((n + 1) / 2)) :
    conjInv n (pairV n i) = pairU n i := by
  rw [← conjInv_pairU n hn i, conjInv_invol]

private lemma pairU_mem_complex (n : ℕ) (i : Fin ((n + 1) / 2)) :
    pairU n i ∈ ComplexRepRing n := by
  unfold pairU
  split_ifs <;> exact lambdaChar_mem_complex _ _

private lemma pairV_mem_complex (n : ℕ) (i : Fin ((n + 1) / 2)) :
    pairV n i ∈ ComplexRepRing n := by
  unfold pairV
  split_ifs
  · exact (ComplexRepRing n).mul_mem (lambdaDetInv_mem_complex n) (lambdaChar_mem_complex _ _)
  · exact lambdaDetInv_mem_complex n

private lemma roGenChar_mem_real (n : ℕ) (hn : 1 ≤ n) (g : ROGen n) :
    roGenChar n g ∈ RealRepRing n := by
  cases g with
  | s i =>
      refine ⟨(ComplexRepRing n).add_mem (pairU_mem_complex n i) (pairV_mem_complex n i), ?_⟩
      change conjInv n (pairU n i + pairV n i) = pairU n i + pairV n i
      rw [map_add, conjInv_pairU n hn i, conjInv_pairV n hn i, add_comm]
  | p j =>
      refine ⟨(ComplexRepRing n).mul_mem (pairU_mem_complex n _) (pairV_mem_complex n _), ?_⟩
      change conjInv n (pairU n _ * pairV n _) = pairU n _ * pairV n _
      rw [map_mul, conjInv_pairU n hn _, conjInv_pairV n hn _, mul_comm]
  | w I =>
      refine ⟨(ComplexRepRing n).add_mem
        ((ComplexRepRing n).prod_mem fun i _ => pairU_mem_complex n i)
        ((ComplexRepRing n).prod_mem fun i _ => pairV_mem_complex n i), ?_⟩
      change conjInv n ((∏ i ∈ I.1, pairU n i) + (∏ i ∈ I.1, pairV n i)) = _
      rw [map_add, map_prod, map_prod]
      simp_rw [conjInv_pairU n hn, conjInv_pairV n hn]
      rw [add_comm]
      rfl
  | pz he =>
      refine ⟨(ComplexRepRing n).mul_mem
        ((ComplexRepRing n).mul_mem (lambdaDetInv_mem_complex n) (lambdaChar_mem_complex n _))
        (lambdaChar_mem_complex n _), ?_⟩
      change conjInv n (lambdaDetInv n * lambdaChar n (n / 2) * lambdaChar n (n / 2)) = _
      have hsub : n - n / 2 = n / 2 := by omega
      rw [map_mul, map_mul, conjInv_lambdaDetInv, conjInv_lambdaChar n (n / 2) (by omega), hsub]
      calc
        lambdaChar n n * (lambdaDetInv n * lambdaChar n (n / 2)) *
            (lambdaDetInv n * lambdaChar n (n / 2))
          = (lambdaChar n n * lambdaDetInv n) *
              (lambdaDetInv n * lambdaChar n (n / 2) * lambdaChar n (n / 2)) := by ring
        _ = lambdaDetInv n * lambdaChar n (n / 2) * lambdaChar n (n / 2) := by
              rw [lambdaChar_mul_detInv, one_mul]
  | q he J =>
      refine ⟨(ComplexRepRing n).mul_mem (lambdaChar_mem_complex n _)
        ((ComplexRepRing n).add_mem
          ((ComplexRepRing n).prod_mem fun j _ => pairU_mem_complex n _)
          ((ComplexRepRing n).mul_mem (lambdaDetInv_mem_complex n)
            ((ComplexRepRing n).prod_mem fun j _ => pairV_mem_complex n _))), ?_⟩
      change conjInv n (lambdaChar n (n / 2) *
        ((∏ j ∈ J, pairU n (embedFin n j)) +
          lambdaDetInv n * (∏ j ∈ J, pairV n (embedFin n j)))) = _
      have hsub : n - n / 2 = n / 2 := by omega
      rw [map_mul, map_add, map_mul, map_prod, map_prod, conjInv_lambdaDetInv,
        conjInv_lambdaChar n (n / 2) (by omega), hsub]
      simp_rw [conjInv_pairU n hn, conjInv_pairV n hn]
      calc
        lambdaDetInv n * lambdaChar n (n / 2) *
            ((∏ j ∈ J, pairV n (embedFin n j)) +
              lambdaChar n n * (∏ j ∈ J, pairU n (embedFin n j)))
          = lambdaChar n (n / 2) *
              ((lambdaChar n n * lambdaDetInv n) * (∏ j ∈ J, pairU n (embedFin n j)) +
                lambdaDetInv n * (∏ j ∈ J, pairV n (embedFin n j))) := by ring
        _ = lambdaChar n (n / 2) *
              ((∏ j ∈ J, pairU n (embedFin n j)) +
                lambdaDetInv n * (∏ j ∈ J, pairV n (embedFin n j))) := by
              rw [lambdaChar_mul_detInv, one_mul]

private lemma roEvalMap_X (n : ℕ) (g : ROGen n) :
    roEvalMap n (MvPolynomial.X g) = roGenChar n g :=
  MvPolynomial.eval₂Hom_X' (Int.castRingHom (TorusRing n)) (roGenChar n) g

private lemma roEvalMap_sProd (n : ℕ) (S : Finset (Fin ((n + 1) / 2))) :
    roEvalMap n (sProd n S) = ∏ i ∈ S, (pairU n i + pairV n i) := by
  rw [sProd, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [roEvalMap_X, roGenChar]

private lemma roEvalMap_pTerm (n : ℕ) (hn : 1 ≤ n) (i : Fin ((n + 1) / 2)) :
    roEvalMap n (pTerm n i) = pairU n i * pairV n i := by
  unfold pTerm
  split_ifs with h
  · have he : embedFin n ⟨i.1, h⟩ = i := Fin.ext rfl
    rw [roEvalMap_X, roGenChar, he]
  · rw [map_one]
    have hnot : ¬ (i.1 + 1 < (n + 1) / 2) := by omega
    simp only [pairU, pairV, hnot, ↓reduceIte]
    exact (lambdaChar_mul_detInv n).symm

private lemma roEvalMap_pProd (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin ((n + 1) / 2))) :
    roEvalMap n (pProd n S) = ∏ i ∈ S, (pairU n i * pairV n i) := by
  rw [pProd, map_prod]
  exact Finset.prod_congr rfl fun i _ => roEvalMap_pTerm n hn i

private lemma roEvalMap_wPoly (n : ℕ) (I : Finset (Fin ((n + 1) / 2))) :
    roEvalMap n (wPoly n I) = (∏ i ∈ I, pairU n i) + (∏ i ∈ I, pairV n i) := by
  unfold wPoly
  split_ifs with h2 h1
  · rw [roEvalMap_X, roGenChar]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    rw [roEvalMap_sProd, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton]
  · have h0 : I = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h0
    simp only [map_ofNat, Finset.prod_empty]
    norm_num

private lemma roEvalMap_sProdSub (n : ℕ) (J : Finset (Fin ((n + 1) / 2 - 1))) :
    roEvalMap n (sProdSub n J) = ∏ j ∈ J, (pairU n (embedFin n j) + pairV n (embedFin n j)) := by
  rw [sProdSub, roEvalMap_sProd, embedSub]
  refine Finset.prod_image fun a _ b _ hab =>
    Fin.ext (congrArg (Fin.val : Fin ((n + 1) / 2) → ℕ) hab)

private lemma roEvalMap_pProdSub (n : ℕ) (hn : 1 ≤ n) (J : Finset (Fin ((n + 1) / 2 - 1))) :
    roEvalMap n (pProdSub n J) = ∏ j ∈ J, (pairU n (embedFin n j) * pairV n (embedFin n j)) := by
  rw [pProdSub, roEvalMap_pProd n hn, embedSub]
  refine Finset.prod_image fun a _ b _ hab =>
    Fin.ext (congrArg (Fin.val : Fin ((n + 1) / 2) → ℕ) hab)

private lemma pairU_lastFin (n : ℕ) (hpos : 0 < (n + 1) / 2) :
    pairU n (lastFin n hpos) = lambdaChar n n := by
  unfold pairU lastFin
  have : ¬ ((n + 1) / 2 - 1 + 1 < (n + 1) / 2) := by omega
  simp [this]

private lemma pairV_lastFin (n : ℕ) (hpos : 0 < (n + 1) / 2) :
    pairV n (lastFin n hpos) = lambdaDetInv n := by
  unfold pairV lastFin
  have : ¬ ((n + 1) / 2 - 1 + 1 < (n + 1) / 2) := by omega
  simp [this]

private lemma lastFin_not_mem_embedSub (n : ℕ) (hpos : 0 < (n + 1) / 2)
    (S : Finset (Fin ((n + 1) / 2 - 1))) :
    lastFin n hpos ∉ embedSub n S := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  have hv := congrArg Fin.val hj
  change j.1 = (n + 1) / 2 - 1 at hv
  have := j.2
  omega

private lemma prod_embedSub (n : ℕ) (F : Fin ((n + 1) / 2) → TorusRing n)
    (S : Finset (Fin ((n + 1) / 2 - 1))) :
    (∏ i ∈ embedSub n S, F i) = ∏ j ∈ S, F (embedFin n j) := by
  rw [embedSub]
  exact Finset.prod_image fun a _ b _ hab =>
    Fin.ext (congrArg (Fin.val : Fin ((n + 1) / 2) → ℕ) hab)

private lemma roEvalMap_roLinearRel (n : ℕ) (I : Finset (Fin ((n + 1) / 2))) :
    roEvalMap n (roLinearRel n I) = 0 := by
  rw [roLinearRel, map_sub, map_sum, roEvalMap_wPoly]
  have hsum : (∑ J ∈ I.powerset,
      roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ J.card * sProd n (I \ J) * wPoly n J)) =
      (∏ i ∈ I, pairU n i) + (∏ i ∈ I, pairV n i) := by
    have hterm : ∀ J ∈ I.powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ J.card * sProd n (I \ J) * wPoly n J) =
        (-1 : TorusRing n) ^ J.card * (∏ i ∈ I \ J, (pairU n i + pairV n i)) *
          (∏ i ∈ J, pairU n i) +
        (-1 : TorusRing n) ^ J.card * (∏ i ∈ I \ J, (pairU n i + pairV n i)) *
          (∏ i ∈ J, pairV n i) := by
      intro J _
      rw [map_mul, map_mul, map_pow, map_neg, map_one, roEvalMap_sProd, roEvalMap_wPoly]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 := prod_sub_eq_sum (fun i => pairU n i + pairV n i) (pairU n) I
    have h2 := prod_sub_eq_sum (fun i => pairU n i + pairV n i) (pairV n) I
    rw [← h1, ← h2]
    have hv : (∏ i ∈ I, (pairU n i + pairV n i - pairU n i)) = ∏ i ∈ I, pairV n i :=
      Finset.prod_congr rfl fun i _ => by ring
    have hu : (∏ i ∈ I, (pairU n i + pairV n i - pairV n i)) = ∏ i ∈ I, pairU n i :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [hv, hu, add_comm]
  rw [hsum, sub_self]

private lemma roEvalMap_roWWRel (n : ℕ) (hn : 1 ≤ n)
    (I J : { S : Finset (Fin ((n + 1) / 2)) // 2 ≤ S.card }) :
    roEvalMap n (roWWRel n I J) = 0 := by
  rw [roWWRel, map_sub, map_mul, map_add, map_sum, map_mul, map_sum]
  have hX1 : roEvalMap n (MvPolynomial.X (.w I)) =
      (∏ i ∈ I.1, pairU n i) + (∏ i ∈ I.1, pairV n i) := roEvalMap_X n (.w I)
  have hX2 : roEvalMap n (MvPolynomial.X (.w J)) =
      (∏ i ∈ J.1, pairU n i) + (∏ i ∈ J.1, pairV n i) := roEvalMap_X n (.w J)
  rw [hX1, hX2, roEvalMap_pProd n hn]
  have hsum1 : (∑ E ∈ (I.1 ∩ J.1).powerset,
      roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ ((I.1 ∩ J.1).card - E.card) *
        pProd n ((I.1 ∩ J.1) \ E) * sProd n E * wPoly n (symmDiff I.1 J.1 ∪ E))) =
      (∏ i ∈ I.1, pairU n i) * (∏ i ∈ J.1, pairU n i) +
      (∏ i ∈ I.1, pairV n i) * (∏ i ∈ J.1, pairV n i) := by
    have ht : ∀ E ∈ (I.1 ∩ J.1).powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ ((I.1 ∩ J.1).card - E.card) *
          pProd n ((I.1 ∩ J.1) \ E) * sProd n E * wPoly n (symmDiff I.1 J.1 ∪ E)) =
        (-1 : TorusRing n) ^ ((I.1 ∩ J.1).card - E.card) *
          (∏ i ∈ (I.1 ∩ J.1) \ E, (pairU n i * pairV n i)) *
          (∏ i ∈ E, (pairU n i + pairV n i)) * (∏ i ∈ symmDiff I.1 J.1 ∪ E, pairU n i) +
        (-1 : TorusRing n) ^ ((I.1 ∩ J.1).card - E.card) *
          (∏ i ∈ (I.1 ∩ J.1) \ E, (pairU n i * pairV n i)) *
          (∏ i ∈ E, (pairU n i + pairV n i)) * (∏ i ∈ symmDiff I.1 J.1 ∪ E, pairV n i) := by
      intro E _
      simp only [map_mul, map_pow, map_neg, map_one, roEvalMap_pProd n hn, roEvalMap_sProd,
        roEvalMap_wPoly]
      ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib]
    have hu := prod_u_mul_u (pairU n) (pairV n) (fun i => pairU n i + pairV n i)
      (fun i => pairU n i * pairV n i) (fun _ => rfl) (fun _ => rfl) I.1 J.1
    have hv := prod_u_mul_u (pairV n) (pairU n) (fun i => pairU n i + pairV n i)
      (fun i => pairU n i * pairV n i) (fun i => add_comm _ _) (fun i => mul_comm _ _) I.1 J.1
    rw [hu, hv]
  have hsum2 : (∏ i ∈ I.1 ∩ J.1, (pairU n i * pairV n i)) *
      (∑ D ∈ (J.1 \ I.1).powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
          sProd n ((J.1 \ I.1) \ D) * wPoly n ((I.1 \ J.1) ∪ D))) =
      (∏ i ∈ I.1, pairU n i) * (∏ i ∈ J.1, pairV n i) +
      (∏ i ∈ I.1, pairV n i) * (∏ i ∈ J.1, pairU n i) := by
    have ht : ∀ D ∈ (J.1 \ I.1).powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
          sProd n ((J.1 \ I.1) \ D) * wPoly n ((I.1 \ J.1) ∪ D)) =
        (-1 : TorusRing n) ^ D.card * (∏ i ∈ (J.1 \ I.1) \ D, (pairU n i + pairV n i)) *
          (∏ i ∈ (I.1 \ J.1) ∪ D, pairU n i) +
        (-1 : TorusRing n) ^ D.card * (∏ i ∈ (J.1 \ I.1) \ D, (pairU n i + pairV n i)) *
          (∏ i ∈ (I.1 \ J.1) ∪ D, pairV n i) := by
      intro D _
      simp only [map_mul, map_pow, map_neg, map_one, roEvalMap_sProd, roEvalMap_wPoly]
      ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, mul_add]
    have h1 := prod_u_mul_v (pairU n) (pairV n) (fun i => pairU n i + pairV n i)
      (fun i => pairU n i * pairV n i) (fun _ => rfl) (fun _ => rfl) I.1 J.1
    have h2 := prod_u_mul_v (pairV n) (pairU n) (fun i => pairU n i + pairV n i)
      (fun i => pairU n i * pairV n i) (fun i => add_comm _ _) (fun i => mul_comm _ _) I.1 J.1
    rw [h1, h2]
  rw [hsum1, hsum2]
  ring

private lemma roEvalMap_roQQRel (n : ℕ) (hn : 1 ≤ n) (he : n % 2 = 0) (hpos : 0 < (n + 1) / 2)
    (J K : Finset (Fin ((n + 1) / 2 - 1))) :
    roEvalMap n (roQQRel n he hpos J K) = 0 := by
  rw [roQQRel, map_sub, map_mul, map_mul, map_add, map_sum, map_mul, map_sum]
  have hqJ : roEvalMap n (MvPolynomial.X (.q he J)) =
      lambdaChar n (n / 2) *
        ((∏ j ∈ J, pairU n (embedFin n j)) +
          lambdaDetInv n * (∏ j ∈ J, pairV n (embedFin n j))) := roEvalMap_X n (.q he J)
  have hqK : roEvalMap n (MvPolynomial.X (.q he K)) =
      lambdaChar n (n / 2) *
        ((∏ j ∈ K, pairU n (embedFin n j)) +
          lambdaDetInv n * (∏ j ∈ K, pairV n (embedFin n j))) := roEvalMap_X n (.q he K)
  have hpz : roEvalMap n (MvPolynomial.X (.pz he)) =
      lambdaDetInv n * lambdaChar n (n / 2) * lambdaChar n (n / 2) := roEvalMap_X n (.pz he)
  rw [hqJ, hqK, hpz, roEvalMap_pProdSub n hn]
  have hsum1 : (∑ E ∈ (J ∩ K).powerset,
      roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ ((J ∩ K).card - E.card) *
        pProdSub n ((J ∩ K) \ E) * sProdSub n E *
        wPoly n (insert (lastFin n hpos) (embedSub n (symmDiff J K ∪ E))))) =
      lambdaChar n n * ((∏ j ∈ J, pairU n (embedFin n j)) * (∏ j ∈ K, pairU n (embedFin n j))) +
      lambdaDetInv n *
        ((∏ j ∈ J, pairV n (embedFin n j)) * (∏ j ∈ K, pairV n (embedFin n j))) := by
    have ht : ∀ E ∈ (J ∩ K).powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ ((J ∩ K).card - E.card) *
          pProdSub n ((J ∩ K) \ E) * sProdSub n E *
          wPoly n (insert (lastFin n hpos) (embedSub n (symmDiff J K ∪ E)))) =
        lambdaChar n n * ((-1 : TorusRing n) ^ ((J ∩ K).card - E.card) *
          (∏ j ∈ (J ∩ K) \ E, (pairU n (embedFin n j) * pairV n (embedFin n j))) *
          (∏ j ∈ E, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
          (∏ j ∈ symmDiff J K ∪ E, pairU n (embedFin n j))) +
        lambdaDetInv n * ((-1 : TorusRing n) ^ ((J ∩ K).card - E.card) *
          (∏ j ∈ (J ∩ K) \ E, (pairU n (embedFin n j) * pairV n (embedFin n j))) *
          (∏ j ∈ E, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
          (∏ j ∈ symmDiff J K ∪ E, pairV n (embedFin n j))) := by
      intro E _
      simp only [map_mul, map_pow, map_neg, map_one, roEvalMap_pProdSub n hn, roEvalMap_sProdSub,
        roEvalMap_wPoly, Finset.prod_insert (lastFin_not_mem_embedSub n hpos _),
        pairU_lastFin, pairV_lastFin, prod_embedSub]
      ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hu := prod_u_mul_u (fun j => pairU n (embedFin n j)) (fun j => pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) * pairV n (embedFin n j))
      (fun _ => rfl) (fun _ => rfl) J K
    have hv := prod_u_mul_u (fun j => pairV n (embedFin n j)) (fun j => pairU n (embedFin n j))
      (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) * pairV n (embedFin n j))
      (fun j => add_comm _ _) (fun j => mul_comm _ _) J K
    rw [hu, hv]
  have hsum2 : (∏ j ∈ J ∩ K, (pairU n (embedFin n j) * pairV n (embedFin n j))) *
      (∑ D ∈ (J \ K).powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
          sProdSub n ((J \ K) \ D) * wPoly n (embedSub n ((K \ J) ∪ D)))) =
      (∏ j ∈ K, pairU n (embedFin n j)) * (∏ j ∈ J, pairV n (embedFin n j)) +
      (∏ j ∈ K, pairV n (embedFin n j)) * (∏ j ∈ J, pairU n (embedFin n j)) := by
    have ht : ∀ D ∈ (J \ K).powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
          sProdSub n ((J \ K) \ D) * wPoly n (embedSub n ((K \ J) ∪ D))) =
        (-1 : TorusRing n) ^ D.card *
          (∏ j ∈ (J \ K) \ D, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
          (∏ j ∈ (K \ J) ∪ D, pairU n (embedFin n j)) +
        (-1 : TorusRing n) ^ D.card *
          (∏ j ∈ (J \ K) \ D, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
          (∏ j ∈ (K \ J) ∪ D, pairV n (embedFin n j)) := by
      intro D _
      simp only [map_mul, map_pow, map_neg, map_one, roEvalMap_sProdSub, roEvalMap_wPoly,
        prod_embedSub]
      ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, mul_add]
    have h1 := prod_u_mul_v (fun j => pairU n (embedFin n j)) (fun j => pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) * pairV n (embedFin n j))
      (fun _ => rfl) (fun _ => rfl) K J
    have h2 := prod_u_mul_v (fun j => pairV n (embedFin n j)) (fun j => pairU n (embedFin n j))
      (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) * pairV n (embedFin n j))
      (fun j => add_comm _ _) (fun j => mul_comm _ _) K J
    rw [Finset.inter_comm K J] at h1 h2
    rw [h1, h2]
  rw [hsum1, hsum2]
  have hmul_id : lambdaDetInv n * lambdaChar n n = 1 := detInv_mul_lambdaChar n
  linear_combination
    -(lambdaChar n (n / 2) * lambdaChar n (n / 2) *
      (∏ j ∈ J, pairU n (embedFin n j)) * (∏ j ∈ K, pairU n (embedFin n j))) * hmul_id

private lemma roSet_decomp_lastFin (n : ℕ) (hpos : 0 < (n + 1) / 2)
    (S : Finset (Fin ((n + 1) / 2))) :
    S = if lastFin n hpos ∈ S then insert (lastFin n hpos) (embedSub n (projSub n S))
        else embedSub n (projSub n S) := by
  ext x
  have hx2 := x.2
  by_cases hxl : x = lastFin n hpos
  · subst hxl
    by_cases hmem : lastFin n hpos ∈ S <;> simp [hmem, lastFin_not_mem_embedSub]
  · have hlt : x.1 < (n + 1) / 2 - 1 := by
      have hne : x.1 ≠ (n + 1) / 2 - 1 := fun h => hxl (Fin.ext h)
      omega
    let j : Fin ((n + 1) / 2 - 1) := ⟨x.1, hlt⟩
    have hj : embedFin n j = x := Fin.ext rfl
    have hmem_emb : x ∈ embedSub n (projSub n S) ↔ x ∈ S := by
      simp only [embedSub, projSub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx; exact ⟨j, hj.symm ▸ hx, hj⟩
    by_cases hmem : lastFin n hpos ∈ S <;> simp [hmem, hxl, hmem_emb]

private lemma roEvalMap_roWQRel_not_mem (n : ℕ) (hn : 1 ≤ n) (he : n % 2 = 0)
    (hpos : 0 < (n + 1) / 2) (I : { S : Finset (Fin ((n + 1) / 2)) // 2 ≤ S.card })
    (J : Finset (Fin ((n + 1) / 2 - 1))) (hlast : lastFin n hpos ∉ I.1) :
    roEvalMap n (roWQRel n he hpos I J) = 0 := by
  rw [roWQRel, if_pos hlast, map_sub, map_mul, map_add, map_sum, map_mul, map_sum]
  let Ip := projSub n I.1
  have hq_eval : ∀ S : Finset (Fin ((n + 1) / 2 - 1)),
      roEvalMap n (MvPolynomial.X (.q he S)) =
        lambdaChar n (n / 2) *
          ((∏ j ∈ S, pairU n (embedFin n j)) +
            lambdaDetInv n * (∏ j ∈ S, pairV n (embedFin n j))) := fun S =>
    roEvalMap_X n (.q he S)
  have hw_eval : roEvalMap n (MvPolynomial.X (.w I)) =
      (∏ i ∈ I.1, pairU n i) + (∏ i ∈ I.1, pairV n i) := roEvalMap_X n (.w I)
  rw [hw_eval, hq_eval, roEvalMap_pProdSub n hn]
  have hI_sub : I.1 = embedSub n Ip := by
    have := roSet_decomp_lastFin n hpos I.1; rw [if_neg hlast] at this; exact this
  rw [hI_sub, prod_embedSub, prod_embedSub]
  have hsum1 : (∑ E ∈ (Ip ∩ J).powerset,
      roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ ((Ip ∩ J).card - E.card) *
        pProdSub n ((Ip ∩ J) \ E) * sProdSub n E *
        MvPolynomial.X (.q he (symmDiff Ip J ∪ E)))) =
      lambdaChar n (n / 2) *
        ((∏ j ∈ Ip, pairU n (embedFin n j)) * (∏ j ∈ J, pairU n (embedFin n j)) +
          lambdaDetInv n *
            ((∏ j ∈ Ip, pairV n (embedFin n j)) * (∏ j ∈ J, pairV n (embedFin n j)))) := by
    have ht : ∀ E ∈ (Ip ∩ J).powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ ((Ip ∩ J).card - E.card) *
          pProdSub n ((Ip ∩ J) \ E) * sProdSub n E *
          MvPolynomial.X (.q he (symmDiff Ip J ∪ E))) =
        lambdaChar n (n / 2) * ((-1 : TorusRing n) ^ ((Ip ∩ J).card - E.card) *
          (∏ j ∈ (Ip ∩ J) \ E, (pairU n (embedFin n j) * pairV n (embedFin n j))) *
          (∏ j ∈ E, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
          (∏ j ∈ symmDiff Ip J ∪ E, pairU n (embedFin n j))) +
        lambdaChar n (n / 2) * lambdaDetInv n * ((-1 : TorusRing n) ^ ((Ip ∩ J).card - E.card) *
          (∏ j ∈ (Ip ∩ J) \ E, (pairU n (embedFin n j) * pairV n (embedFin n j))) *
          (∏ j ∈ E, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
          (∏ j ∈ symmDiff Ip J ∪ E, pairV n (embedFin n j))) := by
      intro E _
      simp only [map_mul, map_pow, map_neg, map_one, roEvalMap_pProdSub n hn,
        roEvalMap_sProdSub, hq_eval]
      ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hu := prod_u_mul_u (fun j => pairU n (embedFin n j)) (fun j => pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) * pairV n (embedFin n j))
      (fun _ => rfl) (fun _ => rfl) Ip J
    have hv := prod_u_mul_u (fun j => pairV n (embedFin n j)) (fun j => pairU n (embedFin n j))
      (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) * pairV n (embedFin n j))
      (fun j => add_comm _ _) (fun j => mul_comm _ _) Ip J
    rw [hu, hv]; ring
  have hsum2 : (∏ j ∈ Ip ∩ J, (pairU n (embedFin n j) * pairV n (embedFin n j))) *
      (∑ D ∈ (Ip \ J).powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
          sProdSub n ((Ip \ J) \ D) * MvPolynomial.X (.q he ((J \ Ip) ∪ D)))) =
      lambdaChar n (n / 2) *
        ((∏ j ∈ J, pairU n (embedFin n j)) * (∏ j ∈ Ip, pairV n (embedFin n j)) +
          lambdaDetInv n *
            ((∏ j ∈ J, pairV n (embedFin n j)) * (∏ j ∈ Ip, pairU n (embedFin n j)))) := by
    have ht : ∀ D ∈ (Ip \ J).powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
          sProdSub n ((Ip \ J) \ D) * MvPolynomial.X (.q he ((J \ Ip) ∪ D))) =
        lambdaChar n (n / 2) * ((-1 : TorusRing n) ^ D.card *
          (∏ j ∈ (Ip \ J) \ D, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
          (∏ j ∈ (J \ Ip) ∪ D, pairU n (embedFin n j))) +
        lambdaChar n (n / 2) * lambdaDetInv n * ((-1 : TorusRing n) ^ D.card *
          (∏ j ∈ (Ip \ J) \ D, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
          (∏ j ∈ (J \ Ip) ∪ D, pairV n (embedFin n j))) := by
      intro D _
      simp only [map_mul, map_pow, map_neg, map_one, roEvalMap_sProdSub, hq_eval]
      ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := prod_u_mul_v (fun j => pairU n (embedFin n j)) (fun j => pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) * pairV n (embedFin n j))
      (fun _ => rfl) (fun _ => rfl) J Ip
    have h2 := prod_u_mul_v (fun j => pairV n (embedFin n j)) (fun j => pairU n (embedFin n j))
      (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) * pairV n (embedFin n j))
      (fun j => add_comm _ _) (fun j => mul_comm _ _) J Ip
    rw [Finset.inter_comm J Ip] at h1 h2
    rw [mul_add, ← mul_assoc, ← mul_assoc,
      mul_comm _ (lambdaChar n (n / 2)), mul_assoc (lambdaChar n (n / 2)), ← h1,
      mul_comm _ (lambdaChar n (n / 2) * lambdaDetInv n),
      mul_assoc (lambdaChar n (n / 2) * lambdaDetInv n), ← h2]
    ring
  rw [show projSub n (embedSub n Ip) = Ip from hI_sub ▸ rfl, hsum1, hsum2]
  ring

private lemma roEvalMap_roWQRel_mem (n : ℕ) (hn : 1 ≤ n) (he : n % 2 = 0)
    (hpos : 0 < (n + 1) / 2) (I : { S : Finset (Fin ((n + 1) / 2)) // 2 ≤ S.card })
    (J : Finset (Fin ((n + 1) / 2 - 1))) (hlast : lastFin n hpos ∈ I.1) :
    roEvalMap n (roWQRel n he hpos I J) = 0 := by
  rw [roWQRel, if_neg (not_not.mpr hlast), map_sub, map_mul, map_add, map_sum, map_mul, map_sum]
  let Ip := projSub n I.1
  have hq_eval : ∀ S : Finset (Fin ((n + 1) / 2 - 1)),
      roEvalMap n (MvPolynomial.X (.q he S)) =
        lambdaChar n (n / 2) *
          ((∏ j ∈ S, pairU n (embedFin n j)) +
            lambdaDetInv n * (∏ j ∈ S, pairV n (embedFin n j))) := fun S =>
    roEvalMap_X n (.q he S)
  have hw_eval : roEvalMap n (MvPolynomial.X (.w I)) =
      (∏ i ∈ I.1, pairU n i) + (∏ i ∈ I.1, pairV n i) := roEvalMap_X n (.w I)
  rw [hw_eval, hq_eval, roEvalMap_pProdSub n hn]
  have hI_ins : I.1 = insert (lastFin n hpos) (embedSub n Ip) := by
    have := roSet_decomp_lastFin n hpos I.1; rw [if_pos hlast] at this; exact this
  rw [hI_ins, Finset.prod_insert (lastFin_not_mem_embedSub n hpos _),
    Finset.prod_insert (lastFin_not_mem_embedSub n hpos _), pairU_lastFin, pairV_lastFin,
    prod_embedSub, prod_embedSub]
  have hs_last : roEvalMap n (MvPolynomial.X (.s (lastFin n hpos))) =
      lambdaChar n n + lambdaDetInv n := by
    rw [roEvalMap_X, roGenChar, pairU_lastFin, pairV_lastFin]
  have hbracket : ∀ L : Finset (Fin ((n + 1) / 2 - 1)),
      roEvalMap n (MvPolynomial.X (.s (lastFin n hpos)) * MvPolynomial.X (.q he L) -
        ∑ D ∈ L.powerset, (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
          sProdSub n (L \ D) * MvPolynomial.X (.q he D)) =
      lambdaChar n (n / 2) *
        (lambdaChar n n * (∏ j ∈ L, pairU n (embedFin n j)) +
          lambdaDetInv n * lambdaDetInv n * (∏ j ∈ L, pairV n (embedFin n j))) := by
    intro L
    rw [map_sub, map_mul, map_sum, hs_last, hq_eval]
    have hsub_sum : (∑ D ∈ L.powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
          sProdSub n (L \ D) * MvPolynomial.X (.q he D))) =
        lambdaChar n (n / 2) *
          ((∏ j ∈ L, pairV n (embedFin n j)) +
            lambdaDetInv n * (∏ j ∈ L, pairU n (embedFin n j))) := by
      have ht : ∀ D ∈ L.powerset,
          roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
            sProdSub n (L \ D) * MvPolynomial.X (.q he D)) =
          lambdaChar n (n / 2) * ((-1 : TorusRing n) ^ D.card *
            (∏ j ∈ L \ D, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
            (∏ j ∈ D, pairU n (embedFin n j))) +
          lambdaChar n (n / 2) * lambdaDetInv n * ((-1 : TorusRing n) ^ D.card *
            (∏ j ∈ L \ D, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
            (∏ j ∈ D, pairV n (embedFin n j))) := by
        intro D _
        simp only [map_mul, map_pow, map_neg, map_one, roEvalMap_sProdSub, hq_eval]
        ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 := prod_sub_eq_sum (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
        (fun j => pairU n (embedFin n j)) L
      have h2 := prod_sub_eq_sum (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
        (fun j => pairV n (embedFin n j)) L
      rw [← h1, ← h2]
      have hv : (∏ j ∈ L, (pairU n (embedFin n j) + pairV n (embedFin n j) -
          pairU n (embedFin n j))) = ∏ j ∈ L, pairV n (embedFin n j) :=
        Finset.prod_congr rfl fun j _ => by ring
      have hu : (∏ j ∈ L, (pairU n (embedFin n j) + pairV n (embedFin n j) -
          pairV n (embedFin n j))) = ∏ j ∈ L, pairU n (embedFin n j) :=
        Finset.prod_congr rfl fun j _ => by ring
      rw [hv, hu]; ring
    rw [hsub_sum]
    have hmul_id : lambdaChar n n * lambdaDetInv n = 1 := lambdaChar_mul_detInv n
    linear_combination (lambdaChar n (n / 2) * (∏ j ∈ L, pairV n (embedFin n j))) * hmul_id
  have hsum1 : (∑ E ∈ (Ip ∩ J).powerset,
      roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ ((Ip ∩ J).card - E.card) *
        pProdSub n ((Ip ∩ J) \ E) * sProdSub n E *
        (MvPolynomial.X (.s (lastFin n hpos)) *
            MvPolynomial.X (.q he (symmDiff Ip J ∪ E)) -
          ∑ D ∈ (symmDiff Ip J ∪ E).powerset,
            (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
              sProdSub n ((symmDiff Ip J ∪ E) \ D) * MvPolynomial.X (.q he D)))) =
      lambdaChar n (n / 2) *
        (lambdaChar n n *
            ((∏ j ∈ Ip, pairU n (embedFin n j)) * (∏ j ∈ J, pairU n (embedFin n j))) +
          lambdaDetInv n * lambdaDetInv n *
            ((∏ j ∈ Ip, pairV n (embedFin n j)) * (∏ j ∈ J, pairV n (embedFin n j)))) := by
    have ht : ∀ E ∈ (Ip ∩ J).powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ ((Ip ∩ J).card - E.card) *
          pProdSub n ((Ip ∩ J) \ E) * sProdSub n E *
          (MvPolynomial.X (.s (lastFin n hpos)) *
              MvPolynomial.X (.q he (symmDiff Ip J ∪ E)) -
            ∑ D ∈ (symmDiff Ip J ∪ E).powerset,
              (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
                sProdSub n ((symmDiff Ip J ∪ E) \ D) * MvPolynomial.X (.q he D))) =
        lambdaChar n (n / 2) * lambdaChar n n *
          ((-1 : TorusRing n) ^ ((Ip ∩ J).card - E.card) *
            (∏ j ∈ (Ip ∩ J) \ E, (pairU n (embedFin n j) * pairV n (embedFin n j))) *
            (∏ j ∈ E, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
            (∏ j ∈ symmDiff Ip J ∪ E, pairU n (embedFin n j))) +
        lambdaChar n (n / 2) * lambdaDetInv n * lambdaDetInv n *
          ((-1 : TorusRing n) ^ ((Ip ∩ J).card - E.card) *
            (∏ j ∈ (Ip ∩ J) \ E, (pairU n (embedFin n j) * pairV n (embedFin n j))) *
            (∏ j ∈ E, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
            (∏ j ∈ symmDiff Ip J ∪ E, pairV n (embedFin n j))) := by
      intro E _
      rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, roEvalMap_pProdSub n hn,
        roEvalMap_sProdSub, hbracket]
      ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hu := prod_u_mul_u (fun j => pairU n (embedFin n j)) (fun j => pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) * pairV n (embedFin n j))
      (fun _ => rfl) (fun _ => rfl) Ip J
    have hv := prod_u_mul_u (fun j => pairV n (embedFin n j)) (fun j => pairU n (embedFin n j))
      (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) * pairV n (embedFin n j))
      (fun j => add_comm _ _) (fun j => mul_comm _ _) Ip J
    rw [hu, hv]; ring
  have hsum2 : (∏ j ∈ Ip ∩ J, (pairU n (embedFin n j) * pairV n (embedFin n j))) *
      (∑ D ∈ (J \ Ip).powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
          sProdSub n ((J \ Ip) \ D) * MvPolynomial.X (.q he ((Ip \ J) ∪ D)))) =
      lambdaChar n (n / 2) *
        ((∏ j ∈ Ip, pairU n (embedFin n j)) * (∏ j ∈ J, pairV n (embedFin n j)) +
          lambdaDetInv n *
            ((∏ j ∈ Ip, pairV n (embedFin n j)) * (∏ j ∈ J, pairU n (embedFin n j)))) := by
    have ht : ∀ D ∈ (J \ Ip).powerset,
        roEvalMap n ((-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
          sProdSub n ((J \ Ip) \ D) * MvPolynomial.X (.q he ((Ip \ J) ∪ D))) =
        lambdaChar n (n / 2) * ((-1 : TorusRing n) ^ D.card *
          (∏ j ∈ (J \ Ip) \ D, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
          (∏ j ∈ (Ip \ J) ∪ D, pairU n (embedFin n j))) +
        lambdaChar n (n / 2) * lambdaDetInv n * ((-1 : TorusRing n) ^ D.card *
          (∏ j ∈ (J \ Ip) \ D, (pairU n (embedFin n j) + pairV n (embedFin n j))) *
          (∏ j ∈ (Ip \ J) ∪ D, pairV n (embedFin n j))) := by
      intro D _
      simp only [map_mul, map_pow, map_neg, map_one, roEvalMap_sProdSub, hq_eval]
      ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := prod_u_mul_v (fun j => pairU n (embedFin n j)) (fun j => pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) * pairV n (embedFin n j))
      (fun _ => rfl) (fun _ => rfl) Ip J
    have h2 := prod_u_mul_v (fun j => pairV n (embedFin n j)) (fun j => pairU n (embedFin n j))
      (fun j => pairU n (embedFin n j) + pairV n (embedFin n j))
      (fun j => pairU n (embedFin n j) * pairV n (embedFin n j))
      (fun j => add_comm _ _) (fun j => mul_comm _ _) Ip J
    rw [mul_add, ← mul_assoc, ← mul_assoc,
      mul_comm _ (lambdaChar n (n / 2)), mul_assoc (lambdaChar n (n / 2)), ← h1,
      mul_comm _ (lambdaChar n (n / 2) * lambdaDetInv n),
      mul_assoc (lambdaChar n (n / 2) * lambdaDetInv n), ← h2]
    ring
  rw [show projSub n (insert (lastFin n hpos) (embedSub n Ip)) = Ip from hI_ins ▸ rfl,
    hsum1, hsum2]
  have hmul_id : lambdaChar n n * lambdaDetInv n = 1 := lambdaChar_mul_detInv n
  linear_combination
    (lambdaChar n (n / 2) *
      (∏ j ∈ Ip, pairU n (embedFin n j)) * (∏ j ∈ J, pairV n (embedFin n j))) * hmul_id

private lemma roRelations_subset_ker (n : ℕ) (hn : 1 ≤ n) :
    Ideal.span (RORelations n) ≤ RingHom.ker (roEvalMap n) := by
  rw [Ideal.span_le]
  intro r hr
  rw [SetLike.mem_coe, RingHom.mem_ker]
  rcases hr with ⟨I, _, rfl⟩ | ⟨I, J, rfl⟩ | ⟨he, hpos, J, K, rfl⟩ | ⟨he, hpos, I, J, rfl⟩
  · exact roEvalMap_roLinearRel n I
  · exact roEvalMap_roWWRel n hn I J
  · exact roEvalMap_roQQRel n hn he hpos J K
  · by_cases hlast : lastFin n hpos ∈ I.1
    · exact roEvalMap_roWQRel_mem n hn he hpos I J hlast
    · exact roEvalMap_roWQRel_not_mem n hn he hpos I J hlast

/-! #### Embedding `SBase m` into `MvPolynomial (ROGen n) ℤ` and `SBase m`-module syzygy theorem -/

private def sBaseSProd (m : ℕ) (S : Finset (Fin (m + 1))) : SBase m :=
  ∏ i ∈ S, MvPolynomial.X (Sum.inl i)

private def uvB (m : ℕ) (g : Finset (Fin (m + 1))) : UVRing m :=
  if g = ∅ then 1 else uvUProd m g + uvVProd m g

private lemma uvB_expand (m : ℕ) (g : Finset (Fin (m + 1))) (hg : g = ∅ ∨ 2 ≤ g.card) :
    uvB m g = ∑ J : Finset (Fin (m + 1)),
      sBaseToUV m ((syzCoeff J g : SBase m) * sBaseSProd m (g \ J)) * uvUProd m J := by
  rcases hg with rfl | h2
  · rw [Finset.sum_eq_single ∅]
    · simp [uvB, syzCoeff, sBaseSProd, uvUProd]
    · intro J _ hJ; simp [syzCoeff, hJ]
    · intro h; exact absurd (Finset.mem_univ ∅) h
  · have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
    rw [uvB, if_neg hg0]
    have hv : uvVProd m g = ∑ J ∈ g.powerset,
        sBaseToUV m (((-1 : ℤ) ^ J.card : SBase m) * sBaseSProd m (g \ J)) * uvUProd m J := by
      unfold uvVProd
      have hsub : (∏ i ∈ g, uvV m i) = ∏ i ∈ g, ((uvU m i + uvV m i) - uvU m i) :=
        Finset.prod_congr rfl fun i _ => by ring
      rw [hsub, prod_sub_eq_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      have hs : sBaseToUV m (sBaseSProd m (g \ J)) = ∏ i ∈ g \ J, (uvU m i + uvV m i) := by
        rw [sBaseSProd, map_prod]
        exact Finset.prod_congr rfl fun i _ => sBaseToUV_X_inl m i
      rw [map_mul, hs]
      have hcast : sBaseToUV m (((-1 : ℤ) ^ J.card : SBase m)) = (-1 : UVRing m) ^ J.card := by
        simp only [map_pow, map_neg, map_one, Int.cast_neg, Int.cast_one]
      rw [hcast, uvUProd]
    rw [hv]
    have hsplit : (∑ J : Finset (Fin (m + 1)),
        sBaseToUV m ((syzCoeff J g : SBase m) * sBaseSProd m (g \ J)) * uvUProd m J) =
        ∑ J ∈ g.powerset,
          sBaseToUV m ((syzCoeff J g : SBase m) * sBaseSProd m (g \ J)) * uvUProd m J := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro J _ hnot
      rw [Finset.mem_powerset] at hnot
      simp [syzCoeff, hg0, hnot]
    rw [hsplit]
    have hterm : ∀ J ∈ g.powerset,
        sBaseToUV m ((syzCoeff J g : SBase m) * sBaseSProd m (g \ J)) * uvUProd m J =
        sBaseToUV m (((-1 : ℤ) ^ J.card : SBase m) * sBaseSProd m (g \ J)) * uvUProd m J +
        if J = g then uvUProd m g else 0 := by
      intro J hJ
      have hJg : J ⊆ g := Finset.mem_powerset.mp hJ
      by_cases heq : J = g
      · subst heq
        simp only [syzCoeff, hg0, ↓reduceIte, hJg, Finset.sdiff_self, sBaseSProd,
          Finset.prod_empty, mul_one, Int.cast_add, Int.cast_pow, Int.cast_neg, Int.cast_one,
          map_add, map_one, add_mul, one_mul]
      · simp only [syzCoeff, hg0, ↓reduceIte, hJg, heq, Int.cast_pow, Int.cast_neg, Int.cast_one,
          add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_ite_eq' _ g (fun _ => uvUProd m g),
      if_pos (Finset.mem_powerset.mpr Finset.Subset.rfl), add_comm]

/-- Indicator Finsupp in `Fin (m + 1) →₀ ℕ` of a subset `S ⊆ Fin (m + 1)`. -/
private def indFinsupp {k : ℕ} (S : Finset (Fin k)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ S then 1 else 0

private lemma indFinsupp_apply {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    indFinsupp S i = if i ∈ S then 1 else 0 := rfl

/-- Combined exponent `(D_s, D_p)` in `Fin (m + 1) ⊕ Fin m →₀ ℕ`. -/
private def mkExp {m : ℕ} (Ds : Fin (m + 1) →₀ ℕ) (Dp : Fin m →₀ ℕ) :
    (Fin (m + 1) ⊕ Fin m) →₀ ℕ :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm (Ds, Dp)

private lemma mkExp_apply_inl {m : ℕ} (Ds : Fin (m + 1) →₀ ℕ) (Dp : Fin m →₀ ℕ) (i : Fin (m + 1)) :
    mkExp Ds Dp (Sum.inl i) = Ds i := by
  simp [mkExp, Finsupp.sumFinsuppEquivProdFinsupp]

private lemma mkExp_apply_inr {m : ℕ} (Ds : Fin (m + 1) →₀ ℕ) (Dp : Fin m →₀ ℕ) (j : Fin m) :
    mkExp Ds Dp (Sum.inr j) = Dp j := by
  simp [mkExp, Finsupp.sumFinsuppEquivProdFinsupp]

private lemma sBaseSProd_eq_monomial (m : ℕ) (S : Finset (Fin (m + 1))) :
    sBaseSProd m S = MvPolynomial.monomial (mkExp (indFinsupp S) 0) (1 : ℤ) := by
  unfold sBaseSProd
  induction S using Finset.cons_induction with
  | empty =>
      rw [Finset.prod_empty]
      have h0 : mkExp (indFinsupp (∅ : Finset (Fin (m + 1)))) (0 : Fin m →₀ ℕ) = 0 := by
        ext x
        cases x with
        | inl i => simp [mkExp_apply_inl, indFinsupp]
        | inr j => simp [mkExp_apply_inr]
      rw [h0, MvPolynomial.monomial_zero']
      rfl
  | cons a S ha ih =>
      rw [Finset.prod_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      apply congrArg (fun d => MvPolynomial.monomial d (1 : ℤ))
      ext x
      cases x with
      | inl i =>
          simp only [Finsupp.add_apply, Finsupp.single_apply, mkExp_apply_inl, indFinsupp_apply,
            Finset.mem_cons]
          by_cases hia : i = a
          · subst hia; simp [ha]
          · have hne : (Sum.inl a : Fin (m + 1) ⊕ Fin m) ≠ Sum.inl i := fun h =>
              hia (Sum.inl.inj h).symm
            by_cases hiS : i ∈ S <;> simp [hia, hne, hiS]
      | inr j =>
          simp [Finsupp.add_apply, mkExp_apply_inr]

private lemma coeff_mul_sBaseSProd (m : ℕ) (P : SBase m) (S : Finset (Fin (m + 1)))
    (Ds : Fin (m + 1) →₀ ℕ) (Dp : Fin m →₀ ℕ) (hS : S ⊆ Ds.support) :
    MvPolynomial.coeff (mkExp Ds Dp) (P * sBaseSProd m S) =
      MvPolynomial.coeff (mkExp (Ds - indFinsupp S) Dp) P := by
  rw [sBaseSProd_eq_monomial]
  have hadd : mkExp (Ds - indFinsupp S) Dp + mkExp (indFinsupp S) 0 = mkExp Ds Dp := by
    ext x
    cases x with
    | inl i =>
        simp only [Finsupp.add_apply, mkExp_apply_inl, Finsupp.tsub_apply, indFinsupp_apply]
        by_cases hi : i ∈ S
        · have hpos : 1 ≤ Ds i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hS hi))
          simp [hi]; omega
        · simp [hi]
    | inr j => simp [Finsupp.add_apply, mkExp_apply_inr]
  rw [← hadd, MvPolynomial.coeff_mul_monomial, mul_one]

private lemma coeff_mul_sBaseSProd_eq_zero (m : ℕ) (P : SBase m) (S : Finset (Fin (m + 1)))
    (Ds : Fin (m + 1) →₀ ℕ) (Dp : Fin m →₀ ℕ) (hS : ¬ (S ⊆ Ds.support)) :
    MvPolynomial.coeff (mkExp Ds Dp) (P * sBaseSProd m S) = 0 := by
  rw [sBaseSProd_eq_monomial, MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [MvPolynomial.coeff_monomial]
  by_cases h2 : mkExp (indFinsupp S) 0 = x.2
  · exfalso
    apply hS
    intro i hi
    rw [Finsupp.mem_support_iff]
    have hsum : x.1 + x.2 = mkExp Ds Dp := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
    have hval := congrArg (fun f : (Fin (m + 1) ⊕ Fin m) →₀ ℕ => f (Sum.inl i)) hsum
    rw [Finsupp.add_apply, ← h2, mkExp_apply_inl, mkExp_apply_inl] at hval
    have hind : indFinsupp S i = 1 := by simp [indFinsupp_apply, hi]
    rw [hind] at hval
    omega
  · simp [h2]

/-- Exact `SBase m`-module syzygy theorem for `{1} ∪ {uvW m I | |I| ≥ 2}` in `UVRing m`. -/
private lemma uvRing_sBase_syzygy (m : ℕ) (c : Finset (Fin (m + 1)) → SBase m)
    (hc : (∑ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
        sBaseToUV m (c g) * uvB m g) = 0) :
    ∃ L : Finset (Fin (m + 1)) → SBase m,
      ∀ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
        c g = ∑ I ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter (fun I => 3 ≤ I.card),
          L I * (syzRelVec I g : SBase m) * sBaseSProd m (I \ g) := by
  let U : Finset (Fin (m + 1)) := Finset.univ
  let G := syzGens U
  let relAll := U.powerset.filter fun I => 3 ≤ I.card
  -- Step 1: Expand hc in the free SBase m basis {uvUProd m J} to get a SBase m equation for each J!
  have hJ_eq : ∀ J : Finset (Fin (m + 1)),
      (∑ g ∈ G, c g * (syzCoeff J g : SBase m) * sBaseSProd m (g \ J)) = 0 := by
    have hrew : (∑ J : Finset (Fin (m + 1)),
        sBaseToUV m (∑ g ∈ G, c g * (syzCoeff J g : SBase m) * sBaseSProd m (g \ J)) *
          uvUProd m J) = 0 := by
      rw [← hc]
      have h1 : ∀ g ∈ G, sBaseToUV m (c g) * uvB m g =
          ∑ J : Finset (Fin (m + 1)),
            sBaseToUV m (c g * (syzCoeff J g : SBase m) * sBaseSProd m (g \ J)) * uvUProd m J := by
        intro g hg
        rw [uvB_expand m g (Finset.mem_filter.mp hg).2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [← mul_assoc, ← map_mul, mul_assoc]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [map_sum, Finset.sum_mul]
    exact (uvRing_free_over_sBase m).2 _ hrew
  -- Step 2: For every total multidegree (Ds, Dp), extract a ℤ-syzygy on T := Ds.support!
  have hdeg_syz : ∀ (Ds : Fin (m + 1) →₀ ℕ) (Dp : Fin m →₀ ℕ),
      ∃ lam : Finset (Fin (m + 1)) → ℤ,
        ∀ g ∈ syzGens Ds.support,
          MvPolynomial.coeff (mkExp (Ds - indFinsupp g) Dp) (c g) =
            ∑ I ∈ Ds.support.powerset.filter (fun I => 3 ≤ I.card), lam I * syzRelVec I g := by
    intro Ds Dp
    let T := Ds.support
    refine syz_exact_Z T (fun g => MvPolynomial.coeff (mkExp (Ds - indFinsupp g) Dp) (c g)) ?_
    intro J hJT
    have hJT' : J ⊆ T := Finset.mem_powerset.mp hJT
    have h0 := congrArg (MvPolynomial.coeff (mkExp (Ds - indFinsupp J) Dp)) (hJ_eq J)
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at h0
    rw [← h0]
    -- Every g ∈ G with g ∉ syzGens T has J ⊄ g or (g \ J) ⊄ (Ds - indFinsupp J).support!
    have hterm : ∀ g ∈ G,
        MvPolynomial.coeff (mkExp (Ds - indFinsupp J) Dp)
          (c g * (syzCoeff J g : SBase m) * sBaseSProd m (g \ J)) =
        if g ∈ syzGens T then
          MvPolynomial.coeff (mkExp (Ds - indFinsupp g) Dp) (c g) * syzCoeff J g
        else 0 := by
      intro g hg
      have hcast : c g * (syzCoeff J g : SBase m) = MvPolynomial.C (syzCoeff J g) * c g := by
        rw [mul_comm]; rfl
      by_cases hJg : J ⊆ g
      · by_cases hgT : g ⊆ T
        · have hg_mem : g ∈ syzGens T := by
            rw [syzGens, Finset.mem_filter, Finset.mem_powerset]
            exact ⟨hgT, (Finset.mem_filter.mp hg).2⟩
          rw [if_pos hg_mem]
          have hsdiff_sub : g \ J ⊆ (Ds - indFinsupp J).support := by
            intro i hi
            rw [Finset.mem_sdiff] at hi
            rw [Finsupp.mem_support_iff, Finsupp.tsub_apply]
            have h1 : 1 ≤ Ds i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hgT hi.1))
            have h2 : indFinsupp J i = 0 := by simp [indFinsupp, hi.2]
            omega
          rw [coeff_mul_sBaseSProd m _ (g \ J) (Ds - indFinsupp J) Dp hsdiff_sub, hcast,
            MvPolynomial.coeff_C_mul, mul_comm]
          have hsub_eq : (Ds - indFinsupp J) - indFinsupp (g \ J) = Ds - indFinsupp g := by
            ext i
            simp only [Finsupp.tsub_apply, indFinsupp_apply, Finset.mem_sdiff]
            by_cases hiJ : i ∈ J
            · have hig : i ∈ g := hJg hiJ
              simp [hiJ, hig]
            · by_cases hig : i ∈ g <;> simp [hiJ, hig]
          rw [hsub_eq]
        · have hg_not : g ∉ syzGens T :=
            fun h => hgT (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)
          rw [if_neg hg_not]
          have hsdiff_not : ¬ (g \ J ⊆ (Ds - indFinsupp J).support) := by
            intro hsub
            apply hgT
            intro i hi
            by_cases hiJ : i ∈ J
            · exact hJT' hiJ
            · have := hsub (Finset.mem_sdiff.mpr ⟨hi, hiJ⟩)
              rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at this
              rw [Finsupp.mem_support_iff]
              omega
          exact coeff_mul_sBaseSProd_eq_zero m _ (g \ J) (Ds - indFinsupp J) Dp hsdiff_not
      · have hcz : syzCoeff J g = 0 := by
          by_cases hg0 : g = ∅
          · subst hg0
            have hJ0 : J ≠ ∅ := fun h => hJg (h ▸ Finset.Subset.rfl)
            simp [syzCoeff, hJ0]
          · simp [syzCoeff, hg0, hJg]
        simp [hcz]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : G.filter (fun g => g ∈ syzGens T) = syzGens T := by
      ext g
      simp only [Finset.mem_filter, G, syzGens, Finset.mem_powerset, Finset.subset_univ, true_and,
        U]
      tauto
    rw [hfilt]
  choose lam hlam using hdeg_syz
  -- Step 3: Collect the finite set of all total multidegrees (Ds, Dp) appearing in c!
  let allExp : Finset ((Fin (m + 1) →₀ ℕ) × (Fin m →₀ ℕ)) :=
    G.biUnion fun g => (c g).support.image fun d =>
      ((Finsupp.sumFinsuppEquivProdFinsupp d).1 + indFinsupp g,
       (Finsupp.sumFinsuppEquivProdFinsupp d).2)
  let L : Finset (Fin (m + 1)) → SBase m := fun I =>
    ∑ e ∈ allExp.filter (fun e => I ⊆ e.1.support),
      MvPolynomial.monomial (mkExp (e.1 - indFinsupp I) e.2) (lam e.1 e.2 I)
  refine ⟨L, fun g hg => ?_⟩
  apply MvPolynomial.ext
  intro d
  let ds := (Finsupp.sumFinsuppEquivProdFinsupp d).1
  let dp := (Finsupp.sumFinsuppEquivProdFinsupp d).2
  have hd_eq : d = mkExp ds dp := by
    simp [mkExp, ds, dp]
  let Ds := ds + indFinsupp g
  have hDs_sub : Ds - indFinsupp g = ds := add_tsub_cancel_right ds (indFinsupp g)
  have hg_sub_Ds : g ⊆ Ds.support := by
    intro i hi
    rw [Finsupp.mem_support_iff, Finsupp.add_apply]
    have : indFinsupp g i = 1 := by simp [indFinsupp, hi]
    omega
  have hg_mem_T : g ∈ syzGens Ds.support := by
    rw [syzGens, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hg_sub_Ds, (Finset.mem_filter.mp hg).2⟩
  -- Compute RHS coeff at d = mkExp ds dp!
  rw [hd_eq, MvPolynomial.coeff_sum]
  have hRHS_term : ∀ I ∈ relAll,
      MvPolynomial.coeff (mkExp ds dp) (L I * (syzRelVec I g : SBase m) * sBaseSProd m (I \ g)) =
      if (Ds, dp) ∈ allExp ∧ I ⊆ Ds.support then lam Ds dp I * syzRelVec I g else 0 := by
    intro I hI
    by_cases hI_sub : I ⊆ Ds.support
    · by_cases hIg : g ⊆ I
      · have hIg_sdiff : I \ g ⊆ ds.support ↔ I ⊆ Ds.support := by
          constructor
          · intro hsub i hi
            by_cases hig : i ∈ g
            · exact hg_sub_Ds hig
            · have := hsub (Finset.mem_sdiff.mpr ⟨hi, hig⟩)
              rw [Finsupp.mem_support_iff] at this ⊢
              simp only [Ds, Finsupp.add_apply]; omega
          · intro hsub i hi
            rw [Finset.mem_sdiff] at hi
            have := hsub hi.1
            rw [Finsupp.mem_support_iff] at this ⊢
            have h0 : indFinsupp g i = 0 := by simp [indFinsupp, hi.2]
            simp only [Ds, Finsupp.add_apply, h0, add_zero] at this
            exact this
        have hsdiff_sub : I \ g ⊆ ds.support := hIg_sdiff.mpr hI_sub
        have hcast : L I * (syzRelVec I g : SBase m) = MvPolynomial.C (syzRelVec I g) * L I := by
          rw [mul_comm]; rfl
        rw [coeff_mul_sBaseSProd m _ (I \ g) ds dp hsdiff_sub, hcast, MvPolynomial.coeff_C_mul,
          mul_comm]
        have hsub_eq : ds - indFinsupp (I \ g) = Ds - indFinsupp I := by
          ext i
          simp only [Ds, Finsupp.tsub_apply, Finsupp.add_apply, indFinsupp_apply, Finset.mem_sdiff]
          by_cases hig : i ∈ g
          · have hiI : i ∈ I := hIg hig
            simp [hig, hiI]
          · by_cases hiI : i ∈ I <;> simp [hig, hiI]
        rw [hsub_eq]
        simp only [L, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        have hinj : ∀ e ∈ allExp.filter (fun e => I ⊆ e.1.support),
            mkExp (e.1 - indFinsupp I) e.2 = mkExp (Ds - indFinsupp I) dp ↔ e = (Ds, dp) := by
          intro e he
          have heI : I ⊆ e.1.support := (Finset.mem_filter.mp he).2
          constructor
          · intro heq
            apply Prod.ext
            · ext i
              have hval := congrArg (fun f : _ →₀ ℕ => f (Sum.inl i)) heq
              rw [mkExp_apply_inl, mkExp_apply_inl, Finsupp.tsub_apply, Finsupp.tsub_apply,
                indFinsupp_apply] at hval
              dsimp only
              by_cases hiI : i ∈ I
              · have h1 : 1 ≤ e.1 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (heI hiI))
                have h2 : 1 ≤ Ds i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hI_sub hiI))
                simp only [hiI, ↓reduceIte] at hval; omega
              · simp only [hiI, ↓reduceIte] at hval; omega
            · ext j
              have hval := congrArg (fun f : _ →₀ ℕ => f (Sum.inr j)) heq
              rwa [mkExp_apply_inr, mkExp_apply_inr] at hval
          · rintro rfl; rfl
        have hsum_single : (∑ e ∈ allExp.filter (fun e => I ⊆ e.1.support),
            if mkExp (e.1 - indFinsupp I) e.2 = mkExp (Ds - indFinsupp I) dp
            then lam e.1 e.2 I else 0) =
            if (Ds, dp) ∈ allExp then lam Ds dp I else 0 := by
          by_cases hmem : (Ds, dp) ∈ allExp
          · rw [if_pos hmem, Finset.sum_eq_single (Ds, dp)]
            · simp
            · intro e he hne
              rw [if_neg (mt (hinj e he).mp hne)]
            · intro h
              exact absurd (Finset.mem_filter.mpr ⟨hmem, hI_sub⟩) h
          · rw [if_neg hmem]
            refine Finset.sum_eq_zero fun e he => ?_
            have hne : e ≠ (Ds, dp) := fun h => hmem (h ▸ (Finset.mem_filter.mp he).1)
            rw [if_neg (mt (hinj e he).mp hne)]
        rw [hsum_single]
        by_cases hmem : (Ds, dp) ∈ allExp <;> simp [hmem, hI_sub]
      · -- g ⊄ I: then g ≠ ∅ (since ∅ ⊆ I) so syzRelVec I g = 0!
        have hg0 : g ≠ ∅ := fun h => hIg (h ▸ Finset.empty_subset I)
        have hrz : syzRelVec I g = 0 := by simp [syzRelVec, hg0, hIg]
        simp [hrz]
    · -- I ⊄ Ds.support: if g ⊆ I then I \ g ⊄ ds.support, else syzRelVec I g = 0.
      rw [if_neg (fun h => hI_sub h.2)]
      by_cases hIg : g ⊆ I
      · have hnot : ¬ (I \ g ⊆ ds.support) := by
          intro hsub
          apply hI_sub
          intro i hi
          by_cases hig : i ∈ g
          · exact hg_sub_Ds hig
          · have := hsub (Finset.mem_sdiff.mpr ⟨hi, hig⟩)
            rw [Finsupp.mem_support_iff] at this ⊢
            simp only [Ds, Finsupp.add_apply]; omega
        exact coeff_mul_sBaseSProd_eq_zero m _ (I \ g) ds dp hnot
      · have hg0 : g ≠ ∅ := fun h => hIg (h ▸ Finset.empty_subset I)
        have hrz : syzRelVec I g = 0 := by simp [syzRelVec, hg0, hIg]
        simp [hrz]
  rw [Finset.sum_congr rfl hRHS_term]
  by_cases hmem : (Ds, dp) ∈ allExp
  · simp only [hmem, true_and, ← Finset.sum_filter]
    have hfilt : relAll.filter (fun I => I ⊆ Ds.support) =
        Ds.support.powerset.filter (fun I => 3 ≤ I.card) := by
      ext I
      simp only [relAll, U, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      tauto
    rw [hfilt, ← hlam Ds dp g hg_mem_T, hDs_sub]
  · simp only [hmem, false_and, ↓reduceIte, Finset.sum_const_zero]
    -- Show coeff d (c g) = 0 since (Ds, dp) ∉ allExp!
    by_contra hne
    apply hmem
    have hd_supp : d ∈ (c g).support := MvPolynomial.mem_support_iff.mpr (by rwa [hd_eq])
    refine Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨d, hd_supp, ?_⟩⟩
    rfl

/-! #### Surjectivity onto `(UVRing m)^τ` and freeness of `(UVRing m)^{(τ = d)}` -/

/-- Every `τ`-fixed element of `UVRing m` lies in the `SBase m`-span of `{uvB m g | g ∈ G}`. -/
private lemma uvRing_fixed_span (m : ℕ) (f : UVRing m) (hf : uvConj m f = f) :
    ∃ c : Finset (Fin (m + 1)) → SBase m,
      f = ∑ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))), sBaseToUV m (c g) * uvB m g := by
  let G := syzGens (Finset.univ : Finset (Fin (m + 1)))
  let inSpan (x : UVRing m) : Prop :=
    ∃ c : Finset (Fin (m + 1)) → SBase m, x = ∑ g ∈ G, sBaseToUV m (c g) * uvB m g
  have hspan_zero : inSpan 0 := ⟨0, by simp⟩
  have hspan_add : ∀ {x y}, inSpan x → inSpan y → inSpan (x + y) := by
    rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    refine ⟨cx + cy, ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hspan_zsmul : ∀ (r : ℤ) {x}, inSpan x → inSpan ((r : UVRing m) * x) := by
    rintro r x ⟨c, rfl⟩
    refine ⟨fun g => MvPolynomial.C r * c g, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hC : sBaseToUV m (MvPolynomial.C r) = (r : UVRing m) := by
      rw [sBaseToUV, MvPolynomial.eval₂Hom_C, eq_intCast]
    rw [map_mul, hC, mul_assoc]
  have hspan_sBase : ∀ P : SBase m, inSpan (sBaseToUV m P) := by
    intro P
    refine ⟨fun g => if g = ∅ then P else 0, ?_⟩
    have hmem : (∅ : Finset (Fin (m + 1))) ∈ G := by simp [G, syzGens]
    rw [Finset.sum_eq_single ∅]
    · simp [uvB]
    · intro g _ hg; simp [hg]
    · intro h; exact absurd hmem h
  have hspan_symm : ∀ x : UVRing m, inSpan (x + uvConj m x) := by
    intro x
    obtain ⟨c, rfl⟩ := (uvRing_free_over_sBase m).1 x
    have hrew : (∑ I : Finset (Fin (m + 1)), sBaseToUV m (c I) * uvUProd m I) +
        uvConj m (∑ I : Finset (Fin (m + 1)), sBaseToUV m (c I) * uvUProd m I) =
        ∑ I : Finset (Fin (m + 1)), sBaseToUV m (c I) * (uvUProd m I + uvVProd m I) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, uvConj_sBaseToUV, uvUProd, map_prod]
      simp_rw [uvConj_uvU]
      rw [← uvVProd, mul_add]
    rw [hrew]
    have hsum_inSpan : ∀ s : Finset (Finset (Fin (m + 1))),
        inSpan (∑ I ∈ s, sBaseToUV m (c I) * (uvUProd m I + uvVProd m I)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using hspan_zero
      | cons I s hIs ihs =>
          rw [Finset.sum_cons]
          refine hspan_add ?_ ihs
          by_cases h2 : 2 ≤ I.card
          · refine ⟨fun g => if g = I then c I else 0, ?_⟩
            have hI_mem : I ∈ G := by
              simp [G, syzGens, h2]
            have hI0 : I ≠ ∅ := ne_empty_of_card_pos' (by omega)
            rw [Finset.sum_eq_single I]
            · simp [uvB, hI0]
            · intro g _ hg; simp [hg]
            · intro h; exact absurd hI_mem h
          · by_cases h1 : I.card = 1
            · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
              have hterm : sBaseToUV m (c {i}) * (uvUProd m {i} + uvVProd m {i}) =
                  sBaseToUV m (c {i} * MvPolynomial.X (Sum.inl i)) := by
                rw [map_mul, sBaseToUV_X_inl, uvUProd, uvVProd, Finset.prod_singleton,
                  Finset.prod_singleton]
              rw [hterm]
              exact hspan_sBase _
            · have h0 : I = ∅ := Finset.card_eq_zero.mp (by omega)
              subst h0
              have hterm : sBaseToUV m (c ∅) * (uvUProd m ∅ + uvVProd m ∅) =
                  sBaseToUV m (2 * c ∅) := by
                simp only [uvUProd, uvVProd, Finset.prod_empty, map_mul, map_ofNat]
                ring
              rw [hterm]
              exact hspan_sBase _
    exact hsum_inSpan Finset.univ
  -- Strong induction on total number of nonzero monomials (d, a) in f!
  let swapExp (d : (Fin m ⊕ Fin m) →₀ ℕ) : (Fin m ⊕ Fin m) →₀ ℕ :=
    d.mapDomain (Equiv.sumComm (Fin m) (Fin m))
  have hswap_apply_inl : ∀ d j, swapExp d (Sum.inl j) = d (Sum.inr j) := by
    intro d j
    have := Finsupp.mapDomain_apply (Equiv.sumComm (Fin m) (Fin m)).injective d (Sum.inr j)
    simpa [swapExp] using this
  have hswap_apply_inr : ∀ d j, swapExp d (Sum.inr j) = d (Sum.inl j) := by
    intro d j
    have := Finsupp.mapDomain_apply (Equiv.sumComm (Fin m) (Fin m)).injective d (Sum.inl j)
    simpa [swapExp] using this
  have hswap_invol : ∀ d, swapExp (swapExp d) = d := by
    intro d
    ext x
    cases x with
    | inl j => rw [hswap_apply_inl, hswap_apply_inr]
    | inr j => rw [hswap_apply_inr, hswap_apply_inl]
  have huvConj_monomial : ∀ (d : (Fin m ⊕ Fin m) →₀ ℕ) (a : ℤ) (r : ℤ),
      uvConj m (MvPolynomial.monomial d (AddMonoidAlgebra.single a r)) =
        MvPolynomial.monomial (swapExp d) (AddMonoidAlgebra.single (-a) r) := by
    intro d a r
    rw [uvConj, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, laurentConj_single]
    have hprod : (d.prod fun idx k =>
        (match idx with
         | Sum.inl i => MvPolynomial.X (Sum.inr i)
         | Sum.inr i => MvPolynomial.X (Sum.inl i) : UVRing m) ^ k) =
        MvPolynomial.monomial (swapExp d) (1 : LaurentZ) := by
      rw [Finsupp.prod]
      have hX : ∀ (idx : Fin m ⊕ Fin m) (k : ℕ),
          (match idx with
           | Sum.inl i => MvPolynomial.X (Sum.inr i)
           | Sum.inr i => MvPolynomial.X (Sum.inl i) : UVRing m) ^ k =
          MvPolynomial.monomial
            (Finsupp.single (Equiv.sumComm (Fin m) (Fin m) idx) k) (1 : LaurentZ) := by
        intro idx k
        cases idx <;> simp [MvPolynomial.X_pow_eq_monomial]
      simp_rw [hX]
      have hsum : ∀ s : Finset (Fin m ⊕ Fin m),
          (∏ idx ∈ s, MvPolynomial.monomial
            (Finsupp.single (Equiv.sumComm (Fin m) (Fin m) idx) (d idx)) (1 : LaurentZ)) =
          MvPolynomial.monomial
            (∑ idx ∈ s, Finsupp.single (Equiv.sumComm (Fin m) (Fin m) idx) (d idx))
            (1 : LaurentZ) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih =>
            rw [Finset.prod_cons, ih, MvPolynomial.monomial_mul, one_mul, Finset.sum_cons]
      rw [hsum]
      congr 1
    rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
  have huvConj_coeff : ∀ (x : UVRing m) (d : (Fin m ⊕ Fin m) →₀ ℕ) (a : ℤ),
      ((uvConj m x).coeff d).coeff a = (x.coeff (swapExp d)).coeff (-a) := by
    intro x
    induction x using MvPolynomial.induction_on' with
    | monomial e c =>
        intro d a
        induction c using AddMonoidAlgebra.induction_on with
        | of b =>
            have hof : AddMonoidAlgebra.of ℤ ℤ (Multiplicative.ofAdd b) =
                AddMonoidAlgebra.single b (1 : ℤ) := rfl
            rw [hof, huvConj_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
            by_cases h : swapExp e = d
            · have h' : e = swapExp d := by rw [← h, hswap_invol]
              rw [if_pos h, if_pos h', AddMonoidAlgebra.coeff_single,
                AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
              by_cases hb : -b = a
              · have hb' : b = -a := by linarith
                simp [hb, hb']
              · have hb' : b ≠ -a := fun heq => hb (by linarith)
                simp [hb, hb']
            · have h' : e ≠ swapExp d := fun heq => h (by rw [heq, hswap_invol])
              simp [h, h']
        | add c1 c2 h1 h2 =>
            rw [map_add (MvPolynomial.monomial e), map_add, MvPolynomial.coeff_add,
              MvPolynomial.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
              Finsupp.add_apply, Finsupp.add_apply, h1, h2]
        | smul r c hc =>
            change ((uvConj m (MvPolynomial.monomial e ((r : ℤ) • c))).coeff d).coeff a = _
            have hsmul : MvPolynomial.monomial e ((r : ℤ) • c) =
                (r : ℤ) • MvPolynomial.monomial e c := by
              rw [MvPolynomial.smul_monomial]
            rw [hsmul, map_zsmul, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
              AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
              Finsupp.smul_apply, hc]
    | add x1 x2 h1 h2 =>
        intro d a
        rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, AddMonoidAlgebra.coeff_add,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, h1, h2]
  let suppCount (x : UVRing m) : ℕ :=
    ∑ d ∈ x.support, (x.coeff d).coeff.support.card
  have hmain : ∀ N : ℕ, ∀ x : UVRing m, suppCount x ≤ N → uvConj m x = x → inSpan x := by
    intro N
    induction N with
    | zero =>
        intro x hx _
        have hx0 : x = 0 := by
          apply MvPolynomial.ext
          intro d
          by_contra hne
          have hd : d ∈ x.support := MvPolynomial.mem_support_iff.mpr hne
          have hpos : 0 < (x.coeff d).coeff.support.card := by
            refine Finset.card_pos.mpr ?_
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            apply hne
            ext a
            exact Finsupp.notMem_support_iff.mp (hemp ▸ Finset.notMem_empty a)
          have hle := Finset.single_le_sum (f := fun e => (x.coeff e).coeff.support.card)
            (fun _ _ => Nat.zero_le _) hd
          dsimp only [suppCount] at hx
          omega
        rw [hx0]; exact hspan_zero
    | succ N ih =>
        intro x hx hxf
        by_cases hx0 : x = 0
        · rw [hx0]; exact hspan_zero
        · have hsupp_ne : x.support.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            apply hx0
            apply MvPolynomial.ext; intro d
            exact MvPolynomial.notMem_support_iff.mp (hemp ▸ Finset.notMem_empty d)
          obtain ⟨d0, hd0⟩ := hsupp_ne
          have hcd_ne : x.coeff d0 ≠ 0 := MvPolynomial.mem_support_iff.mp hd0
          have ha_ne : (x.coeff d0).coeff.support.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            apply hcd_ne; ext a
            exact Finsupp.notMem_support_iff.mp (hemp ▸ Finset.notMem_empty a)
          obtain ⟨a0, ha0⟩ := ha_ne
          let r0 : ℤ := (x.coeff d0).coeff a0
          have hr0 : r0 ≠ 0 := Finsupp.mem_support_iff.mp ha0
          let mon0 : UVRing m := MvPolynomial.monomial d0 (AddMonoidAlgebra.single a0 (1 : ℤ))
          by_cases hfix : d0 = swapExp d0 ∧ a0 = 0
          · -- Fixed monomial: mon0 = sBaseToUV m (∏ j, X (inr j) ^ d0 (inl j)) ∈ M!
            rcases hfix with ⟨hd_fix, ha0_zero⟩
            have hmon_in : inSpan ((r0 : UVRing m) * mon0) := by
              refine hspan_zsmul r0 ?_
              have hmon_eq : mon0 =
                  sBaseToUV m (∏ j : Fin m, (MvPolynomial.X (Sum.inr j)) ^ (d0 (Sum.inl j))) := by
                rw [map_prod]
                have hprod_eq : (∏ j : Fin m,
                    sBaseToUV m ((MvPolynomial.X (Sum.inr j)) ^ (d0 (Sum.inl j)))) =
                    ∏ j : Fin m,
                      MvPolynomial.monomial
                        (Finsupp.single (Sum.inl j) (d0 (Sum.inl j)) +
                          Finsupp.single (Sum.inr j) (d0 (Sum.inl j))) (1 : LaurentZ) := by
                  refine Finset.prod_congr rfl fun j _ => ?_
                  rw [map_pow, sBaseToUV_X_inr, mul_pow, MvPolynomial.X_pow_eq_monomial,
                    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
                rw [hprod_eq]
                have hsum_mon : ∀ s : Finset (Fin m),
                    (∏ j ∈ s, MvPolynomial.monomial
                      (Finsupp.single (Sum.inl j) (d0 (Sum.inl j)) +
                        Finsupp.single (Sum.inr j) (d0 (Sum.inl j))) (1 : LaurentZ)) =
                    MvPolynomial.monomial (∑ j ∈ s,
                      (Finsupp.single (Sum.inl j) (d0 (Sum.inl j)) +
                        Finsupp.single (Sum.inr j) (d0 (Sum.inl j)))) (1 : LaurentZ) := by
                  intro s
                  induction s using Finset.cons_induction with
                  | empty => simp
                  | cons j s hjs ihs =>
                      rw [Finset.prod_cons, ihs, MvPolynomial.monomial_mul, one_mul,
                        Finset.sum_cons]
                rw [hsum_mon]
                have hd0_eq : (∑ j : Fin m,
                    (Finsupp.single (Sum.inl j) (d0 (Sum.inl j)) +
                      Finsupp.single (Sum.inr j) (d0 (Sum.inl j)))) = d0 := by
                  ext idx
                  rw [Finsupp.finsetSum_apply]
                  cases idx with
                  | inl j =>
                      rw [Finset.sum_eq_single j]
                      · simp
                      · intro k _ hkj; simp [hkj]
                      · intro h; exact absurd (Finset.mem_univ j) h
                  | inr j =>
                      rw [Finset.sum_eq_single j]
                      · have hsymm : d0 (Sum.inr j) = d0 (Sum.inl j) := by
                          conv_lhs => rw [hd_fix]
                          exact hswap_apply_inr d0 j
                        simp [hsymm]
                      · intro k _ hkj; simp [hkj]
                      · intro h; exact absurd (Finset.mem_univ j) h
                rw [hd0_eq]
                simp [mon0, ha0_zero]
              rw [hmon_eq]
              exact hspan_sBase _
            let x' := x - (r0 : UVRing m) * mon0
            have hx'_fix : uvConj m x' = x' := by
              rw [map_sub, hxf, map_mul, map_intCast]
              have hmfix : uvConj m mon0 = mon0 := by
                dsimp only [mon0]
                rw [huvConj_monomial, ← hd_fix, ha0_zero, neg_zero]
              rw [hmfix]
            have hrmon : (r0 : UVRing m) * mon0 =
                MvPolynomial.monomial d0 (AddMonoidAlgebra.single a0 r0) := by
              have hc : (r0 : UVRing m) = MvPolynomial.C (AddMonoidAlgebra.single 0 r0) := by
                change (r0 : UVRing m) = MvPolynomial.C (r0 : LaurentZ)
                exact (map_intCast (MvPolynomial.C : LaurentZ →+* UVRing m) r0).symm
              rw [hc, MvPolynomial.C_mul_monomial, AddMonoidAlgebra.single_mul_single, zero_add,
                mul_one]
            have hx'_cnt : suppCount x' < suppCount x := by
              -- x' differs from x ONLY at (d0, a0), where it drops from r0 ≠ 0 to 0!
              have hcoeff_eq : ∀ d a, (x'.coeff d).coeff a =
                  if d = d0 ∧ a = a0 then 0 else (x.coeff d).coeff a := by
                intro d a
                rw [show x' = x - MvPolynomial.monomial d0 (AddMonoidAlgebra.single a0 r0) from
                    by rw [← hrmon],
                  MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
                  MvPolynomial.coeff_monomial]
                by_cases hd : d = d0
                · subst hd
                  rw [if_pos rfl, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
                  by_cases ha : a = a0
                  · subst ha; simp [r0]
                  · simp [ha, Ne.symm ha]
                · rw [if_neg (Ne.symm hd), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
                    sub_zero, if_neg (fun h => hd h.1)]
              have hsub_supp : x'.support ⊆ x.support := by
                intro d hd
                rw [MvPolynomial.mem_support_iff] at hd ⊢
                intro h0; apply hd; ext a
                rw [hcoeff_eq, h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
                split_ifs <;> rfl
              have hcard_le : ∀ d,
                  (x'.coeff d).coeff.support.card ≤ (x.coeff d).coeff.support.card := by
                intro d
                refine Finset.card_le_card fun a ha => ?_
                rw [Finsupp.mem_support_iff, hcoeff_eq] at ha
                rw [Finsupp.mem_support_iff]
                by_cases h : d = d0 ∧ a = a0
                · simp [h] at ha
                · simpa [h] using ha
              have hcard_lt :
                  (x'.coeff d0).coeff.support.card < (x.coeff d0).coeff.support.card := by
                refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
                · intro a ha
                  rw [Finsupp.mem_support_iff, hcoeff_eq] at ha
                  rw [Finsupp.mem_support_iff]
                  by_cases h : d0 = d0 ∧ a = a0
                  · rw [if_pos h] at ha; exact absurd rfl ha
                  · rw [if_neg h] at ha; exact ha
                · intro heq
                  have hmem : a0 ∈ (x'.coeff d0).coeff.support := heq ▸ ha0
                  rw [Finsupp.mem_support_iff, hcoeff_eq] at hmem
                  simp at hmem
              calc
                suppCount x' = ∑ d ∈ x'.support, (x'.coeff d).coeff.support.card := rfl
                _ ≤ ∑ d ∈ x.support, (x'.coeff d).coeff.support.card :=
                    Finset.sum_le_sum_of_subset hsub_supp
                _ < ∑ d ∈ x.support, (x.coeff d).coeff.support.card :=
                    Finset.sum_lt_sum (fun d _ => hcard_le d) ⟨d0, hd0, hcard_lt⟩
            have hx'_in : inSpan x' := ih x' (by omega) hx'_fix
            have hdecomp : x = x' + (r0 : UVRing m) * mon0 := by simp [x']
            rw [hdecomp]
            exact hspan_add hx'_in hmon_in
          · -- Non-fixed monomial: subtract r0 * (mon0 + uvConj m mon0) ∈ M!
            have hpair_in : inSpan ((r0 : UVRing m) * (mon0 + uvConj m mon0)) :=
              hspan_zsmul r0 (hspan_symm mon0)
            let x' := x - (r0 : UVRing m) * (mon0 + uvConj m mon0)
            have hx'_fix : uvConj m x' = x' := by
              rw [map_sub, hxf, map_mul, map_intCast, map_add, uvConj_invol, add_comm]
            have hrmon : (r0 : UVRing m) * (mon0 + uvConj m mon0) =
                MvPolynomial.monomial d0 (AddMonoidAlgebra.single a0 r0) +
                MvPolynomial.monomial (swapExp d0) (AddMonoidAlgebra.single (-a0) r0) := by
              rw [huvConj_monomial, mul_add]
              have hc : (r0 : UVRing m) = MvPolynomial.C (AddMonoidAlgebra.single 0 r0) := by
                change (r0 : UVRing m) = MvPolynomial.C (r0 : LaurentZ)
                exact (map_intCast (MvPolynomial.C : LaurentZ →+* UVRing m) r0).symm
              rw [hc, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
                AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
                zero_add, zero_add, mul_one]
            have hcoeff_swap : (x.coeff (swapExp d0)).coeff (-a0) = r0 := by
              have := huvConj_coeff x d0 a0
              rw [hxf] at this
              exact this.symm
            have hx'_cnt : suppCount x' < suppCount x := by
              have hcoeff_eq : ∀ d a, (x'.coeff d).coeff a =
                  if (d = d0 ∧ a = a0) ∨ (d = swapExp d0 ∧ a = -a0) then 0
                  else (x.coeff d).coeff a := by
                intro d a
                rw [show x' = x - (MvPolynomial.monomial d0 (AddMonoidAlgebra.single a0 r0) +
                    MvPolynomial.monomial (swapExp d0) (AddMonoidAlgebra.single (-a0) r0)) from
                    by rw [← hrmon],
                  MvPolynomial.coeff_sub, MvPolynomial.coeff_add, AddMonoidAlgebra.coeff_sub,
                  AddMonoidAlgebra.coeff_add, Finsupp.sub_apply, Finsupp.add_apply,
                  MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
                by_cases h1 : d = d0 ∧ a = a0
                · have h2 : ¬ (d = swapExp d0 ∧ a = -a0) := by
                    intro h2
                    apply hfix
                    exact ⟨h1.1.symm.trans h2.1, by linarith [h1.2, h2.2]⟩
                  rcases h1 with ⟨rfl, rfl⟩
                  have hne_pair : (if swapExp d = d then
                      (AddMonoidAlgebra.single (-a) r0).coeff a else 0) = 0 := by
                    by_cases hd : swapExp d = d
                    · rw [if_pos hd, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
                      have ha_ne : -a ≠ a := fun h => h2 ⟨hd.symm, h.symm⟩
                      rw [if_neg ha_ne]
                    · rw [if_neg hd]
                  simp only [↓reduceIte, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
                    true_and, true_or]
                  by_cases hd : swapExp d = d
                  · rw [if_pos hd, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
                    have ha_ne : -a ≠ a := fun h => h2 ⟨hd.symm, h.symm⟩
                    rw [if_neg ha_ne, add_zero, sub_self]
                  · rw [if_neg hd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, add_zero,
                      sub_self]
                · by_cases h2 : d = swapExp d0 ∧ a = -a0
                  · rcases h2 with ⟨rfl, rfl⟩
                    simp only [h1, false_or, true_and, ↓reduceIte]
                    have ht1 : (if d0 = swapExp d0 then AddMonoidAlgebra.single a0 r0
                        else 0).coeff (-a0) = 0 := by
                      by_cases hd : d0 = swapExp d0
                      · rw [if_pos hd, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
                        have ha_ne : a0 ≠ -a0 := fun h => h1 ⟨hd.symm, h.symm⟩
                        rw [if_neg ha_ne]
                      · rw [if_neg hd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
                    rw [ht1, zero_add, AddMonoidAlgebra.coeff_single,
                      Finsupp.single_apply, if_pos rfl, hcoeff_swap, sub_self]
                  · simp only [h1, h2, or_self, ↓reduceIte]
                    have ht1 :
                        (if d0 = d then AddMonoidAlgebra.single a0 r0 else 0).coeff a = 0 := by
                      by_cases hd : d0 = d
                      · rw [if_pos hd, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
                        have ha : a0 ≠ a := fun h => h1 ⟨hd.symm, h.symm⟩
                        rw [if_neg ha]
                      · rw [if_neg hd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
                    have ht2 : (if swapExp d0 = d then AddMonoidAlgebra.single (-a0) r0
                        else 0).coeff a = 0 := by
                      by_cases hd : swapExp d0 = d
                      · rw [if_pos hd, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
                        have ha : -a0 ≠ a := fun h => h2 ⟨hd.symm, h.symm⟩
                        rw [if_neg ha]
                      · rw [if_neg hd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
                    rw [ht1, ht2, add_zero, sub_zero]
              have hsub_supp : x'.support ⊆ x.support := by
                intro d hd
                rw [MvPolynomial.mem_support_iff] at hd ⊢
                intro h0; apply hd; ext a
                rw [hcoeff_eq, h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
                split_ifs <;> rfl
              have hcard_le : ∀ d,
                  (x'.coeff d).coeff.support.card ≤ (x.coeff d).coeff.support.card := by
                intro d
                refine Finset.card_le_card fun a ha => ?_
                rw [Finsupp.mem_support_iff, hcoeff_eq] at ha
                rw [Finsupp.mem_support_iff]
                by_cases h : (d = d0 ∧ a = a0) ∨ (d = swapExp d0 ∧ a = -a0)
                · simp [h] at ha
                · simpa [h] using ha
              have hcard_lt :
                  (x'.coeff d0).coeff.support.card < (x.coeff d0).coeff.support.card := by
                refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
                · intro a ha
                  rw [Finsupp.mem_support_iff, hcoeff_eq] at ha
                  rw [Finsupp.mem_support_iff]
                  by_cases h : (d0 = d0 ∧ a = a0) ∨ (d0 = swapExp d0 ∧ a = -a0)
                  · rw [if_pos h] at ha; exact absurd rfl ha
                  · rw [if_neg h] at ha; exact ha
                · intro heq
                  have hmem : a0 ∈ (x'.coeff d0).coeff.support := heq ▸ ha0
                  rw [Finsupp.mem_support_iff, hcoeff_eq] at hmem
                  simp at hmem
              calc
                suppCount x' = ∑ d ∈ x'.support, (x'.coeff d).coeff.support.card := rfl
                _ ≤ ∑ d ∈ x.support, (x'.coeff d).coeff.support.card :=
                    Finset.sum_le_sum_of_subset hsub_supp
                _ < ∑ d ∈ x.support, (x.coeff d).coeff.support.card :=
                    Finset.sum_lt_sum (fun d _ => hcard_le d) ⟨d0, hd0, hcard_lt⟩
            have hx'_in : inSpan x' := ih x' (by omega) hx'_fix
            have hdecomp : x = x' + (r0 : UVRing m) * (mon0 + uvConj m mon0) := by simp [x']
            rw [hdecomp]
            exact hspan_add hx'_in hpair_in
  exact hmain (suppCount f) f (le_refl _) hf

/-- Exact characterization of the `τ_UV = d` eigenspace in `UVRing m` (for the even case):
free over `SBase m` with basis `{u_J + d⁻¹ v_J | J ⊆ Fin m}`. -/
private def uvUProdSub (m : ℕ) (J : Finset (Fin m)) : UVRing m :=
  ∏ j ∈ J, MvPolynomial.X (Sum.inl j)

private def uvVProdSub (m : ℕ) (J : Finset (Fin m)) : UVRing m :=
  ∏ j ∈ J, MvPolynomial.X (Sum.inr j)

private lemma uvRing_tau_eq_d (m : ℕ) :
    (∀ g : UVRing m, uvConj m g = MvPolynomial.C dElem * g →
      ∃ h : Finset (Fin m) → SBase m,
        g = ∑ J : Finset (Fin m),
          sBaseToUV m (h J) * (uvUProdSub m J + MvPolynomial.C dInvElem * uvVProdSub m J)) ∧
    (∀ h : Finset (Fin m) → SBase m,
      (∑ J : Finset (Fin m),
        sBaseToUV m (h J) * (uvUProdSub m J + MvPolynomial.C dInvElem * uvVProdSub m J)) = 0 →
      ∀ J, h J = 0) := by
  let lastM : Fin (m + 1) := Fin.last m
  let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  have hlast_not_mem : ∀ J : Finset (Fin m), lastM ∉ J.map castEmb := by
    intro J h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    have hv := congrArg Fin.val hj
    have := j.2
    simp only [castEmb, lastM, Function.Embedding.coeFn_mk, Fin.val_castSucc, Fin.val_last] at hv
    omega
  have hU_map : ∀ J : Finset (Fin m), uvUProd m (J.map castEmb) = uvUProdSub m J := by
    intro J
    rw [uvUProd, Finset.prod_map, uvUProdSub]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold uvU
    have hj : (castEmb j).1 < m := j.2
    rw [dif_pos hj]
    rfl
  have hU_ins : ∀ J : Finset (Fin m),
      uvUProd m (insert lastM (J.map castEmb)) = MvPolynomial.C dElem * uvUProdSub m J := by
    intro J
    rw [uvUProd, Finset.prod_insert (hlast_not_mem J), ← uvUProd, hU_map]
    congr 1
    unfold uvU
    rw [dif_neg (by simp [lastM])]
  have hconj_sub : ∀ J : Finset (Fin m), uvConj m (uvUProdSub m J) = uvVProdSub m J := by
    intro J
    rw [uvUProdSub, map_prod, uvVProdSub]
    exact Finset.prod_congr rfl fun j _ => uvConj_X_inl m j
  -- Every f ∈ UVRing m splits uniquely as f = f0 + C dElem * f1 over span {uvUProdSub m J}.
  let inSub (x : UVRing m) : Prop :=
    ∃ a : Finset (Fin m) → SBase m, x = ∑ J : Finset (Fin m), sBaseToUV m (a J) * uvUProdSub m J
  have hinSub_add : ∀ {x y}, inSub x → inSub y → inSub (x + y) := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
  have hinSub_neg : ∀ {x}, inSub x → inSub (-x) := by
    rintro x ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Pi.neg_apply, map_neg]; ring
  have hinSub_smul : ∀ (P : SBase m) {x}, inSub x → inSub (sBaseToUV m P * x) := by
    rintro P x ⟨a, rfl⟩
    exact ⟨fun J => P * a J, by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => by rw [map_mul, mul_assoc]⟩
  have hinSub_conj : ∀ {x}, inSub x → inSub (uvConj m x) := by
    rintro x ⟨a, rfl⟩
    rw [map_sum]
    have hsum : ∀ s : Finset (Finset (Fin m)),
        inSub (∑ J ∈ s, uvConj m (sBaseToUV m (a J) * uvUProdSub m J)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => exact ⟨0, by simp⟩
      | cons J s hJs ihs =>
          rw [Finset.sum_cons]
          refine hinSub_add ?_ ihs
          rw [map_mul, uvConj_sBaseToUV, hconj_sub]
          refine hinSub_smul (a J) ?_
          -- uvVProdSub m J = ∏_{j ∈ J} (s_j - u_j) = ∑_{D ⊆ J} (-1)^|D| s_{J\D} uvUProdSub m D!
          have hv : uvVProdSub m J = ∑ D ∈ J.powerset,
              sBaseToUV m (((-1 : ℤ) ^ D.card : SBase m) *
                ∏ j ∈ J \ D, MvPolynomial.X (Sum.inl j.castSucc)) * uvUProdSub m D := by
            unfold uvVProdSub
            have h1 : (∏ j ∈ J, (MvPolynomial.X (Sum.inr j) : UVRing m)) =
                ∏ j ∈ J, ((uvU m j.castSucc + uvV m j.castSucc) - MvPolynomial.X (Sum.inl j)) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              unfold uvU uvV
              have hj : (j.castSucc : Fin (m + 1)).1 < m := j.2
              rw [dif_pos hj, dif_pos hj]
              change MvPolynomial.X (Sum.inr j) =
                (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j)) -
                  MvPolynomial.X (Sum.inl j)
              ring
            rw [h1, prod_sub_eq_sum]
            refine Finset.sum_congr rfl fun D _ => ?_
            simp only [map_mul, map_prod, map_pow, map_neg, map_one, Int.cast_neg, Int.cast_one]
            have hs : (∏ j ∈ J \ D, sBaseToUV m (MvPolynomial.X (Sum.inl j.castSucc))) =
                ∏ j ∈ J \ D, (uvU m j.castSucc + uvV m j.castSucc) :=
              Finset.prod_congr rfl fun j _ => sBaseToUV_X_inl m j.castSucc
            rw [hs, uvUProdSub]
          rw [hv]
          refine ⟨fun D => if D ⊆ J then ((-1 : ℤ) ^ D.card : SBase m) *
              ∏ j ∈ J \ D, MvPolynomial.X (Sum.inl j.castSucc) else 0, ?_⟩
          simp only [apply_ite (sBaseToUV m), map_zero, ite_mul, zero_mul, ← Finset.sum_filter]
          have hfilt : (Finset.univ : Finset (Finset (Fin m))).filter (fun D => D ⊆ J) =
              J.powerset := by ext D; simp
          rw [hfilt]
    exact hsum Finset.univ
  have hsplit_uniq : ∀ {x0 x1 y0 y1 : UVRing m},
      inSub x0 → inSub x1 → inSub y0 → inSub y1 →
      x0 + MvPolynomial.C dElem * x1 = y0 + MvPolynomial.C dElem * y1 →
      x0 = y0 ∧ x1 = y1 := by
    rintro x0 x1 y0 y1 ⟨a0, rfl⟩ ⟨a1, rfl⟩ ⟨b0, rfl⟩ ⟨b1, rfl⟩ heq
    let projM (I : Finset (Fin (m + 1))) : Finset (Fin m) :=
      Finset.univ.filter fun j => castEmb j ∈ I
    let c : Finset (Fin (m + 1)) → SBase m := fun I =>
      if lastM ∈ I then a1 (projM I) - b1 (projM I) else a0 (projM I) - b0 (projM I)
    have hsum0 : (∑ I : Finset (Fin (m + 1)), sBaseToUV m (c I) * uvUProd m I) = 0 := by
      let eF : Finset (Fin (m + 1)) ≃ Finset (Fin m) ⊕ Finset (Fin m) :=
        { toFun := fun I => if lastM ∈ I then Sum.inr (projM I) else Sum.inl (projM I)
          invFun := fun
            | Sum.inl J => J.map castEmb
            | Sum.inr J => insert lastM (J.map castEmb)
          left_inv := fun I => by
            by_cases hm : lastM ∈ I
            · simp only [hm, ↓reduceIte]
              ext x
              by_cases hxl : x = lastM
              · subst hxl; simp [hm]
              · have hxlt : x.1 < m := by
                  have h1 := x.2
                  have hne : x.1 ≠ m := fun h => hxl (Fin.ext (by simpa [lastM] using h))
                  omega
                let j : Fin m := ⟨x.1, hxlt⟩
                have hj : castEmb j = x := Fin.ext rfl
                have hne : castEmb j ≠ lastM := by rw [hj]; exact hxl
                rw [← hj]
                simp [projM, hne]
            · simp only [hm, ↓reduceIte]
              ext x
              by_cases hxl : x = lastM
              · subst hxl; simp [hm, hlast_not_mem]
              · have hxlt : x.1 < m := by
                  have h1 := x.2
                  have hne : x.1 ≠ m := fun h => hxl (Fin.ext (by simpa [lastM] using h))
                  omega
                let j : Fin m := ⟨x.1, hxlt⟩
                have hj : castEmb j = x := Fin.ext rfl
                rw [← hj]
                simp [projM]
          right_inv := fun s => by
            cases s with
            | inl J =>
                simp only [hlast_not_mem J, ↓reduceIte, Sum.inl.injEq]
                ext j; simp [projM]
            | inr J =>
                simp only [Finset.mem_insert_self, ↓reduceIte, Sum.inr.injEq]
                ext j
                have hne : castEmb j ≠ lastM := fun h =>
                  hlast_not_mem {j} (Finset.mem_map.mpr ⟨j, Finset.mem_singleton_self j, h⟩)
                simp [projM, hne] }
      rw [← Equiv.sum_comp eF.symm, Fintype.sum_sum_type]
      have h1 : (∑ J : Finset (Fin m), sBaseToUV m (c (eF.symm (Sum.inl J))) *
          uvUProd m (eF.symm (Sum.inl J))) =
          (∑ J, sBaseToUV m (a0 J) * uvUProdSub m J) -
          (∑ J, sBaseToUV m (b0 J) * uvUProdSub m J) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hp : projM (J.map castEmb) = J := by ext j; simp [projM]
        change sBaseToUV m (c (J.map castEmb)) * uvUProd m (J.map castEmb) = _
        simp only [c, hlast_not_mem J, ↓reduceIte, hp, map_sub, sub_mul, hU_map]
      have h2 : (∑ J : Finset (Fin m), sBaseToUV m (c (eF.symm (Sum.inr J))) *
          uvUProd m (eF.symm (Sum.inr J))) =
          MvPolynomial.C dElem * (∑ J, sBaseToUV m (a1 J) * uvUProdSub m J) -
          MvPolynomial.C dElem * (∑ J, sBaseToUV m (b1 J) * uvUProdSub m J) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hp : projM (insert lastM (J.map castEmb)) = J := by
          ext j
          have hne : castEmb j ≠ lastM := fun h =>
            hlast_not_mem {j} (Finset.mem_map.mpr ⟨j, Finset.mem_singleton_self j, h⟩)
          simp [projM, hne]
        change sBaseToUV m (c (insert lastM (J.map castEmb))) *
          uvUProd m (insert lastM (J.map castEmb)) = _
        simp only [c, Finset.mem_insert_self, ↓reduceIte, hp, map_sub, hU_ins]
        ring
      rw [h1, h2]
      linear_combination heq
    have hc0 := (uvRing_free_over_sBase m).2 c hsum0
    constructor
    · refine Finset.sum_congr rfl fun J _ => ?_
      have h0 := hc0 (J.map castEmb)
      have hp : projM (J.map castEmb) = J := by ext j; simp [projM]
      simp only [c, hlast_not_mem J, ↓reduceIte, hp, sub_eq_zero] at h0
      rw [h0]
    · refine Finset.sum_congr rfl fun J _ => ?_
      have h1 := hc0 (insert lastM (J.map castEmb))
      have hp : projM (insert lastM (J.map castEmb)) = J := by
        ext j
        have hne : castEmb j ≠ lastM := fun h =>
          hlast_not_mem {j} (Finset.mem_map.mpr ⟨j, Finset.mem_singleton_self j, h⟩)
        simp [projM, hne]
      simp only [c, Finset.mem_insert_self, ↓reduceIte, hp, sub_eq_zero] at h1
      rw [h1]
  have hs_last : sBaseToUV m (MvPolynomial.X (Sum.inl lastM)) =
      MvPolynomial.C dElem + MvPolynomial.C dInvElem := by
    rw [sBaseToUV_X_inl]; unfold uvU uvV
    rw [dif_neg (by simp [lastM]), dif_neg (by simp [lastM])]
  have hd_sq : MvPolynomial.C dElem * MvPolynomial.C dElem =
      sBaseToUV m (MvPolynomial.X (Sum.inl lastM)) * MvPolynomial.C dElem - 1 := by
    rw [hs_last]
    have hmul : (MvPolynomial.C dInvElem : UVRing m) * MvPolynomial.C dElem = 1 := by
      rw [← map_mul, dInvElem_mul_dElem, map_one]
    linear_combination -hmul
  have hdinv_eq : (MvPolynomial.C dInvElem : UVRing m) =
      sBaseToUV m (MvPolynomial.X (Sum.inl lastM)) - MvPolynomial.C dElem := by
    rw [hs_last]; ring
  constructor
  · intro g hg
    -- Decompose g = g0 + C dElem * g1 with g0, g1 ∈ inSub!
    obtain ⟨c, hc⟩ := (uvRing_free_over_sBase m).1 g
    let g0 : UVRing m := ∑ J : Finset (Fin m), sBaseToUV m (c (J.map castEmb)) * uvUProdSub m J
    let g1 : UVRing m :=
      ∑ J : Finset (Fin m), sBaseToUV m (c (insert lastM (J.map castEmb))) * uvUProdSub m J
    have hg0_in : inSub g0 := ⟨fun J => c (J.map castEmb), rfl⟩
    have hg1_in : inSub g1 := ⟨fun J => c (insert lastM (J.map castEmb)), rfl⟩
    have hg_eq : g = g0 + MvPolynomial.C dElem * g1 := by
      rw [hc]
      let projM (I : Finset (Fin (m + 1))) : Finset (Fin m) :=
        Finset.univ.filter fun j => castEmb j ∈ I
      let eF : Finset (Fin (m + 1)) ≃ Finset (Fin m) ⊕ Finset (Fin m) :=
        { toFun := fun I => if lastM ∈ I then Sum.inr (projM I) else Sum.inl (projM I)
          invFun := fun
            | Sum.inl J => J.map castEmb
            | Sum.inr J => insert lastM (J.map castEmb)
          left_inv := fun I => by
            by_cases hm : lastM ∈ I
            · simp only [hm, ↓reduceIte]; ext x
              by_cases hxl : x = lastM
              · subst hxl; simp [hm]
              · have hxlt : x.1 < m := by
                  have := x.2
                  have : x.1 ≠ m := fun h => hxl (Fin.ext (by simpa [lastM] using h))
                  omega
                let j : Fin m := ⟨x.1, hxlt⟩; have hj : castEmb j = x := Fin.ext rfl
                have hne : castEmb j ≠ lastM := by rw [hj]; exact hxl
                rw [← hj]; simp [projM, hne]
            · simp only [hm, ↓reduceIte]; ext x
              by_cases hxl : x = lastM
              · subst hxl; simp [hm, hlast_not_mem]
              · have hxlt : x.1 < m := by
                  have := x.2
                  have : x.1 ≠ m := fun h => hxl (Fin.ext (by simpa [lastM] using h))
                  omega
                let j : Fin m := ⟨x.1, hxlt⟩; have hj : castEmb j = x := Fin.ext rfl
                rw [← hj]; simp [projM]
          right_inv := fun s => by
            cases s with
            | inl J => simp only [hlast_not_mem J, ↓reduceIte, Sum.inl.injEq]; ext j; simp [projM]
            | inr J =>
                simp only [Finset.mem_insert_self, ↓reduceIte, Sum.inr.injEq]; ext j
                have hne : castEmb j ≠ lastM := fun h =>
                  hlast_not_mem {j} (Finset.mem_map.mpr ⟨j, Finset.mem_singleton_self j, h⟩)
                simp [projM, hne] }
      rw [← Equiv.sum_comp eF.symm, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun J _ => ?_
        change sBaseToUV m (c (J.map castEmb)) * uvUProd m (J.map castEmb) = _
        rw [hU_map]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        change sBaseToUV m (c (insert lastM (J.map castEmb))) *
          uvUProd m (insert lastM (J.map castEmb)) = _
        rw [hU_ins]; ring
    -- Apply uvConj m g = C dElem * g and match 1- and d-components!
    have hconj_d : uvConj m (MvPolynomial.C dElem) = MvPolynomial.C dInvElem := by
      rw [uvConj, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, dElem, dInvElem, laurentConj_single]
    have hlhs : uvConj m g =
        (uvConj m g0 + sBaseToUV m (MvPolynomial.X (Sum.inl lastM)) * uvConj m g1) +
        MvPolynomial.C dElem * (-uvConj m g1) := by
      rw [hg_eq, map_add, map_mul, hconj_d, hdinv_eq]; ring
    have hrhs : MvPolynomial.C dElem * g =
        (-g1) + MvPolynomial.C dElem *
          (g0 + sBaseToUV m (MvPolynomial.X (Sum.inl lastM)) * g1) := by
      rw [hg_eq, mul_add, ← mul_assoc, hd_sq]; ring
    rw [hlhs, hrhs] at hg
    have hmatch := hsplit_uniq
      (hinSub_add (hinSub_conj hg0_in) (hinSub_smul _ (hinSub_conj hg1_in)))
      (hinSub_neg (hinSub_conj hg1_in))
      (hinSub_neg hg1_in)
      (hinSub_add hg0_in (hinSub_smul _ hg1_in))
      hg
    -- So h_el := -uvConj m g1 ∈ inSub satisfies g = h_el + C dInvElem * uvConj m h_el!
    obtain ⟨h, hh⟩ := hinSub_neg (hinSub_conj hg1_in)
    refine ⟨h, ?_⟩
    have hg0_eq : g0 = -uvConj m g1 - sBaseToUV m (MvPolynomial.X (Sum.inl lastM)) * g1 := by
      linear_combination -hmatch.2
    have hconj_h : uvConj m (∑ J, sBaseToUV m (h J) * uvUProdSub m J) = -g1 := by
      rw [← hh, map_neg, uvConj_invol]
    have hsum_eq : (∑ J : Finset (Fin m),
        sBaseToUV m (h J) * (uvUProdSub m J + MvPolynomial.C dInvElem * uvVProdSub m J)) =
        (∑ J, sBaseToUV m (h J) * uvUProdSub m J) +
        MvPolynomial.C dInvElem * uvConj m (∑ J, sBaseToUV m (h J) * uvUProdSub m J) := by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [map_mul, uvConj_sBaseToUV, hconj_sub]; ring
    rw [hsum_eq, hconj_h, ← hh, hg_eq, hg0_eq, hdinv_eq]
    ring
  · intro h hh
    let H : UVRing m := ∑ J : Finset (Fin m), sBaseToUV m (h J) * uvUProdSub m J
    have hH_in : inSub H := ⟨h, rfl⟩
    have hrew : (∑ J : Finset (Fin m),
        sBaseToUV m (h J) * (uvUProdSub m J + MvPolynomial.C dInvElem * uvVProdSub m J)) =
        (H + sBaseToUV m (MvPolynomial.X (Sum.inl lastM)) * uvConj m H) +
        MvPolynomial.C dElem * (-uvConj m H) := by
      have h1 : (∑ J : Finset (Fin m),
          sBaseToUV m (h J) * (uvUProdSub m J + MvPolynomial.C dInvElem * uvVProdSub m J)) =
          H + MvPolynomial.C dInvElem * uvConj m H := by
        simp only [H, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [map_mul, uvConj_sBaseToUV, hconj_sub]; ring
      rw [h1, hdinv_eq]; ring
    rw [hrew] at hh
    have h00 : (0 : UVRing m) + MvPolynomial.C dElem * 0 = 0 := by simp
    have hmatch := hsplit_uniq
      (hinSub_add hH_in (hinSub_smul _ (hinSub_conj hH_in)))
      (hinSub_neg (hinSub_conj hH_in))
      ⟨0, by simp⟩ ⟨0, by simp⟩ (hh.trans h00.symm)
    have hH0 : H = 0 := by
      have hconj0 : uvConj m H = 0 := by linear_combination -hmatch.2
      have := congrArg (uvConj m) hconj0
      rwa [uvConj_invol, map_zero] at this
    -- Now H = ∑ J, sBaseToUV m (h J) * uvUProdSub m J = 0 → ∀ J, h J = 0 by hsplit_uniq!
    have h0_eq : H + MvPolynomial.C dElem * 0 = 0 + MvPolynomial.C dElem * 0 := by
      rw [hH0]
    -- Use uvRing_free_over_sBase directly!
    let c : Finset (Fin (m + 1)) → SBase m := fun I =>
      if lastM ∈ I then 0 else h (Finset.univ.filter fun j => castEmb j ∈ I)
    have hc_sum : (∑ I : Finset (Fin (m + 1)), sBaseToUV m (c I) * uvUProd m I) = H := by
      let projM (I : Finset (Fin (m + 1))) : Finset (Fin m) :=
        Finset.univ.filter fun j => castEmb j ∈ I
      let eF : Finset (Fin (m + 1)) ≃ Finset (Fin m) ⊕ Finset (Fin m) :=
        { toFun := fun I => if lastM ∈ I then Sum.inr (projM I) else Sum.inl (projM I)
          invFun := fun
            | Sum.inl J => J.map castEmb
            | Sum.inr J => insert lastM (J.map castEmb)
          left_inv := fun I => by
            by_cases hm : lastM ∈ I
            · simp only [hm, ↓reduceIte]; ext x
              by_cases hxl : x = lastM
              · subst hxl; simp [hm]
              · have hxlt : x.1 < m := by
                  have := x.2
                  have : x.1 ≠ m := fun h => hxl (Fin.ext (by simpa [lastM] using h))
                  omega
                let j : Fin m := ⟨x.1, hxlt⟩; have hj : castEmb j = x := Fin.ext rfl
                have hne : castEmb j ≠ lastM := by rw [hj]; exact hxl
                rw [← hj]; simp [projM, hne]
            · simp only [hm, ↓reduceIte]; ext x
              by_cases hxl : x = lastM
              · subst hxl; simp [hm, hlast_not_mem]
              · have hxlt : x.1 < m := by
                  have := x.2
                  have : x.1 ≠ m := fun h => hxl (Fin.ext (by simpa [lastM] using h))
                  omega
                let j : Fin m := ⟨x.1, hxlt⟩; have hj : castEmb j = x := Fin.ext rfl
                rw [← hj]; simp [projM]
          right_inv := fun s => by
            cases s with
            | inl J => simp only [hlast_not_mem J, ↓reduceIte, Sum.inl.injEq]; ext j; simp [projM]
            | inr J =>
                simp only [Finset.mem_insert_self, ↓reduceIte, Sum.inr.injEq]; ext j
                have hne : castEmb j ≠ lastM := fun h =>
                  hlast_not_mem {j} (Finset.mem_map.mpr ⟨j, Finset.mem_singleton_self j, h⟩)
                simp [projM, hne] }
      rw [← Equiv.sum_comp eF.symm, Fintype.sum_sum_type]
      have h2 : (∑ J : Finset (Fin m), sBaseToUV m (c (eF.symm (Sum.inr J))) *
          uvUProd m (eF.symm (Sum.inr J))) = 0 := by
        refine Finset.sum_eq_zero fun J _ => ?_
        change sBaseToUV m (c (insert lastM (J.map castEmb))) * _ = 0
        simp [c]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun J _ => ?_
      change sBaseToUV m (c (J.map castEmb)) * uvUProd m (J.map castEmb) = _
      have hp : projM (J.map castEmb) = J := by ext j; simp [projM]
      simp only [c, hlast_not_mem J, ↓reduceIte, show (Finset.univ.filter fun j =>
        castEmb j ∈ J.map castEmb) = J from hp, hU_map]
    have hc0 := (uvRing_free_over_sBase m).2 c (hc_sum.trans hH0)
    intro J
    have hJ := hc0 (J.map castEmb)
    have hp : (Finset.univ.filter fun j => castEmb j ∈ J.map castEmb) = J := by
      ext j; simp
    simpa [c, hlast_not_mem J, hp] using hJ

/-! #### Change-of-variables equivalences for `ComplexRepRing n` (odd and even) -/

private lemma conjInv_mem_complex (n : ℕ) (f : ComplexRepRing n) :
    conjInv n f.1 ∈ ComplexRepRing n := by
  intro σ
  have hcomm : ∀ x : TorusRing n, permAct n σ (conjInv n x) = conjInv n (permAct n σ x) := by
    intro x
    induction x using AddMonoidAlgebra.induction_on with
    | of w =>
        change permAct n σ (conjInv n (AddMonoidAlgebra.single w 1)) =
          conjInv n (permAct n σ (AddMonoidAlgebra.single w 1))
        simp [permAct_single, conjInv_single]; rfl
    | add a b ha hb => simp [map_add, ha, hb]
    | smul r a ha =>
        change permAct n σ (conjInv n ((r : ℤ) • a)) =
          conjInv n (permAct n σ ((r : ℤ) • a))
        rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, ha]
  rw [hcomm, f.2 σ]

private noncomputable def complexConjRingHom (n : ℕ) : ComplexRepRing n →+* ComplexRepRing n where
  toFun f := ⟨conjInv n f.1, conjInv_mem_complex n f⟩
  map_one' := Subtype.ext (map_one (conjInv n))
  map_mul' a b := Subtype.ext (map_mul (conjInv n) a.1 b.1)
  map_zero' := Subtype.ext (map_zero (conjInv n))
  map_add' a b := Subtype.ext (map_add (conjInv n) a.1 b.1)

private noncomputable def laurentToUnits {R : Type} [CommRing R] (u : Rˣ) : LaurentZ →+* R :=
  (AddMonoidAlgebra.lift ℤ R ℤ
    { toFun := fun a => ((u ^ (Multiplicative.toAdd a) : Rˣ) : R)
      map_one' := by simp
      map_mul' := fun a b => by
        change ((u ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) : Rˣ) : R) = _
        rw [zpow_add, Units.val_mul] }).toRingHom

private lemma laurentToUnits_single {R : Type} [CommRing R] (u : Rˣ) (a c : ℤ) :
    laurentToUnits u (AddMonoidAlgebra.single a c) = (c : R) * (u ^ a : Rˣ).1 := by
  change AddMonoidAlgebra.lift ℤ R ℤ _ (AddMonoidAlgebra.single a c) = _
  rw [AddMonoidAlgebra.lift_apply', AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  simp [eq_intCast]

private lemma map_laurentToUnits {R S : Type} [CommRing R] [CommRing S] (u : Rˣ)
    (f : R →+* S) (g : LaurentZ →+* S) (hu : f u.1 = g dElem) (c : LaurentZ) :
    f (laurentToUnits u c) = g c := by
  have hnat : ∀ r : ℕ, f (u ^ (r : ℤ) : Rˣ).1 = g (AddMonoidAlgebra.single (r : ℤ) 1) := by
    intro r
    induction r with
    | zero =>
        simp only [Nat.cast_zero, zpow_zero, Units.val_one, map_one]
        exact (map_one g).symm
    | succ r ihr =>
        have h1 : (u ^ ((r + 1 : ℕ) : ℤ) : Rˣ).1 = (u ^ (r : ℤ) : Rˣ).1 * u.1 := by
          push_cast; rw [zpow_add_one, Units.val_mul]
        rw [h1, map_mul, ihr, hu, ← map_mul, dElem, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 2
  induction c using AddMonoidAlgebra.induction_on with
  | of a =>
      have hof : AddMonoidAlgebra.of ℤ ℤ (Multiplicative.ofAdd a) =
          AddMonoidAlgebra.single a (1 : ℤ) := rfl
      rw [hof, laurentToUnits_single, Int.cast_one, one_mul]
      cases a with
      | ofNat r => exact hnat r
      | negSucc r =>
          have h1 : (u ^ (Int.negSucc r) : Rˣ).1 * (u ^ ((r + 1 : ℕ) : ℤ) : Rˣ).1 = 1 := by
            rw [← Units.val_mul, ← zpow_add]
            have : Int.negSucc r + ((r + 1 : ℕ) : ℤ) = 0 := by omega
            rw [this, zpow_zero, Units.val_one]
          have h2 := congrArg f h1
          rw [map_mul, map_one, hnat (r + 1)] at h2
          have h3 := congrArg (· * g (AddMonoidAlgebra.single (Int.negSucc r) 1)) h2
          rw [mul_assoc, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul] at h3
          have h0 : ((r + 1 : ℕ) : ℤ) + Int.negSucc r = 0 := by omega
          rw [h0, show (AddMonoidAlgebra.single (0 : ℤ) (1 : ℤ) : LaurentZ) = 1 from rfl,
            map_one, mul_one, one_mul] at h3
          exact h3
  | add c1 c2 h1 h2 => rw [map_add, map_add, map_add, h1, h2]
  | smul r c hc =>
      change f (laurentToUnits u ((r : ℤ) • c)) = g ((r : ℤ) • c)
      rw [map_zsmul, map_zsmul, map_zsmul, hc]

private noncomputable def oddFwdPoly (n m : ℕ) : MvPolynomial (Fin n) ℤ →+* UVRing m :=
  MvPolynomial.eval₂Hom (Int.castRingHom (UVRing m)) fun i =>
    if h1 : i.1 < m then MvPolynomial.X (Sum.inl ⟨i.1, h1⟩)
    else if h2 : i.1 < 2 * m then
      MvPolynomial.C dElem * MvPolynomial.X (Sum.inr ⟨2 * m - 1 - i.1, by omega⟩)
    else MvPolynomial.C dElem

private lemma locEquivUV_odd (n m : ℕ) (hn : 1 ≤ n) (hn_eq : n = 2 * m + 1) :
    ∃ e : Localization.Away (MvPolynomial.X ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :
        MvPolynomial (Fin n) ℤ) ≃+* UVRing m,
      ∀ i : Fin n,
        e (algebraMap (MvPolynomial (Fin n) ℤ) _ (MvPolynomial.X i)) =
          oddFwdPoly n m (MvPolynomial.X i) := by
  let idxLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let dX : MvPolynomial (Fin n) ℤ := MvPolynomial.X idxLast
  have hfwd_dX : oddFwdPoly n m dX = MvPolynomial.C dElem := by
    simp only [oddFwdPoly, dX, idxLast, MvPolynomial.eval₂Hom_X']
    have h1 : ¬ (n - 1 < m) := by omega
    have h2 : ¬ (n - 1 < 2 * m) := by omega
    rw [dif_neg h1, dif_neg h2]
  have hfwd_unit : IsUnit (oddFwdPoly n m dX) := by
    rw [hfwd_dX, isUnit_iff_exists_inv]
    exact ⟨MvPolynomial.C dInvElem, by rw [← map_mul, dElem_mul_dInvElem, map_one]⟩
  let fwdLoc : Localization.Away dX →+* UVRing m := IsLocalization.Away.lift dX hfwd_unit
  have hd_unit_loc : IsUnit (algebraMap (MvPolynomial (Fin n) ℤ) (Localization.Away dX) dX) :=
    IsLocalization.map_units (Localization.Away dX) ⟨dX, Submonoid.mem_powers dX⟩
  let uD : (Localization.Away dX)ˣ := hd_unit_loc.unit
  have huD_val : (uD : Localization.Away dX) = algebraMap _ _ dX := hd_unit_loc.unit_spec
  have hfuD : fwdLoc uD.1 = MvPolynomial.C dElem := by
    rw [huD_val, IsLocalization.Away.lift_eq, hfwd_dX]
  have hfuD_inv : fwdLoc (uD⁻¹ : _ˣ).1 = MvPolynomial.C dInvElem := by
    have h1 : fwdLoc uD.1 * fwdLoc (uD⁻¹ : _ˣ).1 = 1 := by
      rw [← map_mul, uD.mul_inv, map_one]
    rw [hfuD] at h1
    have h2 := congrArg (MvPolynomial.C dInvElem * ·) h1
    rw [← mul_assoc, ← map_mul, dInvElem_mul_dElem, map_one, one_mul, mul_one] at h2
    exact h2
  let bwdLoc : UVRing m →+* Localization.Away dX :=
    MvPolynomial.eval₂Hom (laurentToUnits uD) fun
      | Sum.inl j => algebraMap (MvPolynomial (Fin n) ℤ) (Localization.Away dX)
          (MvPolynomial.X (⟨j.1, by omega⟩ : Fin n))
      | Sum.inr j => (uD⁻¹ : _ˣ).1 *
          algebraMap (MvPolynomial (Fin n) ℤ) (Localization.Away dX)
            (MvPolynomial.X (⟨2 * m - 1 - j.1, by omega⟩ : Fin n))
  have hfwd_bwd : ∀ x : UVRing m, fwdLoc (bwdLoc x) = x := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C c =>
        dsimp only [bwdLoc]; rw [MvPolynomial.eval₂Hom_C]
        exact map_laurentToUnits uD fwdLoc MvPolynomial.C hfuD c
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | mul_X x idx hx =>
        rw [map_mul, map_mul, hx]
        apply congrArg (x * ·)
        cases idx with
        | inl j =>
            dsimp only [bwdLoc]
            rw [MvPolynomial.eval₂Hom_X', IsLocalization.Away.lift_eq]
            simp only [oddFwdPoly, MvPolynomial.eval₂Hom_X', j.2, ↓reduceDIte]
        | inr j =>
            have hj := j.2
            dsimp only [bwdLoc]
            rw [MvPolynomial.eval₂Hom_X', map_mul, hfuD_inv, IsLocalization.Away.lift_eq]
            simp only [oddFwdPoly, MvPolynomial.eval₂Hom_X']
            have h1 : ¬ (2 * m - 1 - j.1 < m) := by omega
            have h2 : 2 * m - 1 - j.1 < 2 * m := by omega
            rw [dif_neg h1, dif_pos h2, ← mul_assoc, ← map_mul, dInvElem_mul_dElem, map_one,
              one_mul]
            congr 2; ext; dsimp only; omega
  have hbwd_fwd : ∀ z : Localization.Away dX, bwdLoc (fwdLoc z) = z := by
    have hcomp : bwdLoc.comp fwdLoc = RingHom.id (Localization.Away dX) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers dX)
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i
        simp only [RingHom.comp_apply, RingHom.id_apply]
        dsimp only [fwdLoc]
        rw [IsLocalization.Away.lift_eq]
        simp only [oddFwdPoly, MvPolynomial.eval₂Hom_X']
        have hi := i.2
        by_cases h1 : i.1 < m
        · rw [dif_pos h1]; dsimp only [bwdLoc]; rw [MvPolynomial.eval₂Hom_X']
        · rw [dif_neg h1]
          by_cases h2 : i.1 < 2 * m
          · rw [dif_pos h2, map_mul]; dsimp only [bwdLoc]
            rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
              dElem, laurentToUnits_single, Int.cast_one, one_mul, zpow_one, ← mul_assoc,
              uD.mul_inv, one_mul]
            congr 2; ext; dsimp only; omega
          · rw [dif_neg h2]; dsimp only [bwdLoc]
            rw [MvPolynomial.eval₂Hom_C, dElem, laurentToUnits_single, Int.cast_one,
              one_mul, zpow_one, huD_val]
            dsimp only [dX]; congr 2; ext; dsimp only [idxLast]; omega
    exact RingHom.congr_fun hcomp
  refine ⟨{ fwdLoc with invFun := bwdLoc, left_inv := hbwd_fwd, right_inv := hfwd_bwd }, ?_⟩
  intro i
  exact IsLocalization.Away.lift_eq dX hfwd_unit (MvPolynomial.X i)

private lemma complexToUV_odd_conj (n m : ℕ) (hn : 1 ≤ n) (hn_eq : n = 2 * m + 1)
    (eLoc : Localization.Away (MvPolynomial.X ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :
      MvPolynomial (Fin n) ℤ) ≃+* ComplexRepRing n)
    (heLoc : ∀ i : Fin n,
      (eLoc (algebraMap (MvPolynomial (Fin n) ℤ) _ (MvPolynomial.X i))).1 =
        lambdaChar n (i.1 + 1))
    (e : ComplexRepRing n ≃+* UVRing m)
    (he_lambda : ∀ i : Fin n,
      e ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n _⟩ = oddFwdPoly n m (MvPolynomial.X i))
    (he_detInv : e ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ = MvPolynomial.C dInvElem) :
    ∀ f : ComplexRepRing n, e (complexConjRingHom n f) = uvConj m (e f) := by
  let idxLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let dX : MvPolynomial (Fin n) ℤ := MvPolynomial.X idxLast
  have hconj_eq : (e.toRingHom.comp (complexConjRingHom n)).comp eLoc.toRingHom =
      ((uvConj m).comp e.toRingHom).comp eLoc.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers dX)
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      change e (complexConjRingHom n (eLoc (algebraMap _ _ (MvPolynomial.X i)))) =
        uvConj m (e (eLoc (algebraMap _ _ (MvPolynomial.X i))))
      have h1 : eLoc (algebraMap _ _ (MvPolynomial.X i)) =
          ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n _⟩ := Subtype.ext (heLoc i)
      rw [h1]
      have hci : complexConjRingHom n ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n _⟩ =
          ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ *
            ⟨lambdaChar n (n - (i.1 + 1)), lambdaChar_mem_complex n _⟩ :=
        Subtype.ext (conjInv_lambdaChar n (i.1 + 1) (by omega))
      rw [hci, map_mul, he_detInv, he_lambda]
      have hi := i.2
      by_cases hlt1 : i.1 < m
      · have hidx : n - (i.1 + 1) = (2 * m - 1 - i.1) + 1 := by omega
        have hlam := he_lambda ⟨2 * m - 1 - i.1, by omega⟩
        simp only [← hidx] at hlam
        rw [hlam]
        simp only [oddFwdPoly, MvPolynomial.eval₂Hom_X', hlt1, ↓reduceDIte, uvConj_X_inl]
        have ha : ¬ (2 * m - 1 - i.1 < m) := by omega
        have hb : 2 * m - 1 - i.1 < 2 * m := by omega
        rw [dif_neg ha, dif_pos hb, ← mul_assoc, ← map_mul, dInvElem_mul_dElem, map_one, one_mul]
        congr 2; ext; dsimp only; omega
      · by_cases hlt2 : i.1 < 2 * m
        · have hidx : n - (i.1 + 1) = (2 * m - 1 - i.1) + 1 := by omega
          have hlam := he_lambda ⟨2 * m - 1 - i.1, by omega⟩
          simp only [← hidx] at hlam
          rw [hlam]
          simp only [oddFwdPoly, MvPolynomial.eval₂Hom_X', hlt1, hlt2, ↓reduceDIte, map_mul,
            uvConj_X_inr]
          have ha : 2 * m - 1 - i.1 < m := by omega
          rw [dif_pos ha]
          have hcd : uvConj m (MvPolynomial.C dElem) = MvPolynomial.C dInvElem := by
            rw [uvConj, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, dElem, dInvElem,
              laurentConj_single]
          rw [hcd]
        · have h0 : n - (i.1 + 1) = 0 := by omega
          have hlam0 : (⟨lambdaChar n (n - (i.1 + 1)), lambdaChar_mem_complex n _⟩ :
              ComplexRepRing n) = 1 := by
            apply Subtype.ext; change lambdaChar n (n - (i.1 + 1)) = 1
            rw [h0]; unfold lambdaChar
            rw [Finset.powersetCard_zero, Finset.sum_singleton]; simp; rfl
          rw [hlam0, map_one, mul_one]
          simp only [oddFwdPoly, MvPolynomial.eval₂Hom_X', hlt1, hlt2, ↓reduceDIte]
          rw [uvConj, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, dElem, dInvElem,
            laurentConj_single]
  intro f
  have := RingHom.congr_fun hconj_eq (eLoc.symm f)
  simpa using this

private lemma complexToUV_odd (n m : ℕ) (hn_eq : n = 2 * m + 1) :
    ∃ e : ComplexRepRing n ≃+* UVRing m,
      (∀ f : ComplexRepRing n,
        e ⟨conjInv n f.1, conjInv_mem_complex n f⟩ = uvConj m (e f)) ∧
      (∀ i : Fin (m + 1),
        e ⟨pairU n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairU_mem_complex n _⟩ = uvU m i) ∧
      (∀ i : Fin (m + 1),
        e ⟨pairV n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairV_mem_complex n _⟩ =
          uvV m i) := by
  have hn : 1 ≤ n := by omega
  obtain ⟨eLoc, heLoc⟩ := complexRepRing_equiv_loc n hn
  obtain ⟨eFwd, heFwd⟩ := locEquivUV_odd n m hn hn_eq
  let e : ComplexRepRing n ≃+* UVRing m := eLoc.symm.trans eFwd
  have he_lambda : ∀ i : Fin n,
      e ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n _⟩ = oddFwdPoly n m (MvPolynomial.X i) :=
    fun i => by
      have h1 : eLoc (algebraMap _ _ (MvPolynomial.X i)) =
          ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n _⟩ := Subtype.ext (heLoc i)
      change eFwd (eLoc.symm ⟨lambdaChar n (i.1 + 1), _⟩) = _
      rw [← h1, eLoc.symm_apply_apply, heFwd]
  have he_det : e ⟨lambdaChar n n, lambdaChar_mem_complex n n⟩ = MvPolynomial.C dElem := by
    let idxLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
    have h := he_lambda idxLast
    have hn1 : idxLast.1 + 1 = n := Nat.sub_add_cancel hn
    rw [hn1] at h
    rw [h]
    simp only [oddFwdPoly, MvPolynomial.eval₂Hom_X', idxLast]
    rw [dif_neg (by omega), dif_neg (by omega)]
  have he_detInv : e ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ = MvPolynomial.C dInvElem := by
    have hmul : e ⟨lambdaChar n n, lambdaChar_mem_complex n n⟩ *
        e ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ = 1 := by
      rw [← map_mul]
      have : (⟨lambdaChar n n, lambdaChar_mem_complex n n⟩ : ComplexRepRing n) *
          ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ = 1 := Subtype.ext (lambdaChar_mul_detInv n)
      rw [this, map_one]
    rw [he_det] at hmul
    have h2 := congrArg (MvPolynomial.C dInvElem * ·) hmul
    rw [← mul_assoc, ← map_mul, dInvElem_mul_dElem, map_one, one_mul, mul_one] at h2
    exact h2
  have he_U : ∀ i : Fin (m + 1),
      e ⟨pairU n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairU_mem_complex n _⟩ = uvU m i := by
    intro i
    have hi := i.2
    unfold uvU
    by_cases h : i.1 < m
    · rw [dif_pos h]
      have hlt : i.1 + 1 < (n + 1) / 2 := by omega
      have hpair : (⟨pairU n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairU_mem_complex n _⟩ :
          ComplexRepRing n) = ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n _⟩ := by
        apply Subtype.ext; change pairU n _ = _
        unfold pairU; simp only [Fin.val_cast, hlt, ↓reduceIte]
      rw [hpair, he_lambda ⟨i.1, by omega⟩]
      simp [oddFwdPoly, h]
    · rw [dif_neg h]
      have hlt : ¬ (i.1 + 1 < (n + 1) / 2) := by omega
      have hpair : (⟨pairU n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairU_mem_complex n _⟩ :
          ComplexRepRing n) = ⟨lambdaChar n n, lambdaChar_mem_complex n n⟩ := by
        apply Subtype.ext; change pairU n _ = _
        unfold pairU; simp only [Fin.val_cast, hlt, ↓reduceIte]
      rw [hpair, he_det]
  have he_V : ∀ i : Fin (m + 1),
      e ⟨pairV n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairV_mem_complex n _⟩ = uvV m i := by
    intro i
    have hi := i.2
    unfold uvV
    by_cases h : i.1 < m
    · rw [dif_pos h]
      have hlt : i.1 + 1 < (n + 1) / 2 := by omega
      have hpair : (⟨pairV n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairV_mem_complex n _⟩ :
          ComplexRepRing n) =
          ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ *
            ⟨lambdaChar n (n - (i.1 + 1)), lambdaChar_mem_complex n _⟩ := by
        apply Subtype.ext; change pairV n _ = lambdaDetInv n * lambdaChar n _
        unfold pairV; simp only [Fin.val_cast, hlt, ↓reduceIte]
      rw [hpair, map_mul, he_detInv]
      have hidx : n - (i.1 + 1) = (2 * m - 1 - i.1) + 1 := by omega
      have hlam := he_lambda ⟨2 * m - 1 - i.1, by omega⟩
      simp only [← hidx] at hlam
      rw [hlam]
      simp only [oddFwdPoly, MvPolynomial.eval₂Hom_X']
      have h1 : ¬ (2 * m - 1 - i.1 < m) := by omega
      have h2 : 2 * m - 1 - i.1 < 2 * m := by omega
      rw [dif_neg h1, dif_pos h2, ← mul_assoc, ← map_mul, dInvElem_mul_dElem, map_one, one_mul]
      congr 2; ext; dsimp only; omega
    · rw [dif_neg h]
      have hlt : ¬ (i.1 + 1 < (n + 1) / 2) := by omega
      have hpair : (⟨pairV n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairV_mem_complex n _⟩ :
          ComplexRepRing n) = ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ := by
        apply Subtype.ext; change pairV n _ = _
        unfold pairV; simp only [Fin.val_cast, hlt, ↓reduceIte]
      rw [hpair, he_detInv]
  exact ⟨e, complexToUV_odd_conj n m hn hn_eq eLoc heLoc e he_lambda he_detInv, he_U, he_V⟩

/-- Conjugation involution on `Polynomial (UVRing m)` sending `z ↦ d⁻¹ z` and `c ↦ uvConj m c`. -/
private def polyConj (m : ℕ) : Polynomial (UVRing m) →+* Polynomial (UVRing m) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (uvConj m))
    (Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X)

private lemma polyConj_coeff (m : ℕ) (F : Polynomial (UVRing m)) (r : ℕ) :
    (polyConj m F).coeff r = uvConj m (F.coeff r) * (MvPolynomial.C dInvElem) ^ r := by
  induction F using Polynomial.induction_on' with
  | add F1 F2 h1 h2 =>
      rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, map_add, add_mul, h1, h2]
  | monomial k c =>
      rw [polyConj, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.comp_apply,
        mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
      by_cases h : k = r
      · subst h; simp
      · simp [h, Ne.symm h]

private noncomputable def evenFwdPoly (n m : ℕ) :
    MvPolynomial (Fin n) ℤ →+* Polynomial (UVRing m) :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial (UVRing m))) fun i =>
    if h1 : i.1 < m then Polynomial.C (MvPolynomial.X (Sum.inl ⟨i.1, h1⟩))
    else if h2 : i.1 = m then Polynomial.X
    else if h3 : i.1 < 2 * m + 1 then
      Polynomial.C (MvPolynomial.C dElem * MvPolynomial.X (Sum.inr ⟨2 * m - i.1, by omega⟩))
    else Polynomial.C (MvPolynomial.C dElem)

private lemma locEquivPolyUV_even (n m : ℕ) (hn : 1 ≤ n) (hn_eq : n = 2 * m + 2) :
    ∃ e : Localization.Away (MvPolynomial.X ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :
        MvPolynomial (Fin n) ℤ) ≃+* Polynomial (UVRing m),
      ∀ i : Fin n,
        e (algebraMap (MvPolynomial (Fin n) ℤ) _ (MvPolynomial.X i)) =
          evenFwdPoly n m (MvPolynomial.X i) := by
  let idxLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let dX : MvPolynomial (Fin n) ℤ := MvPolynomial.X idxLast
  have hfwd_dX : evenFwdPoly n m dX = Polynomial.C (MvPolynomial.C dElem) := by
    simp only [evenFwdPoly, dX, idxLast, MvPolynomial.eval₂Hom_X']
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have hfwd_unit : IsUnit (evenFwdPoly n m dX) := by
    rw [hfwd_dX, isUnit_iff_exists_inv]
    exact ⟨Polynomial.C (MvPolynomial.C dInvElem), by
      rw [← map_mul, ← map_mul, dElem_mul_dInvElem, map_one, map_one]⟩
  let fwdLoc : Localization.Away dX →+* Polynomial (UVRing m) :=
    IsLocalization.Away.lift dX hfwd_unit
  have hd_unit_loc : IsUnit (algebraMap (MvPolynomial (Fin n) ℤ) (Localization.Away dX) dX) :=
    IsLocalization.map_units (Localization.Away dX) ⟨dX, Submonoid.mem_powers dX⟩
  let uD : (Localization.Away dX)ˣ := hd_unit_loc.unit
  have huD_val : (uD : Localization.Away dX) = algebraMap _ _ dX := hd_unit_loc.unit_spec
  have hfuD : fwdLoc uD.1 = Polynomial.C (MvPolynomial.C dElem) := by
    rw [huD_val, IsLocalization.Away.lift_eq, hfwd_dX]
  have hfuD_inv : fwdLoc (uD⁻¹ : _ˣ).1 = Polynomial.C (MvPolynomial.C dInvElem) := by
    have h1 : fwdLoc uD.1 * fwdLoc (uD⁻¹ : _ˣ).1 = 1 := by
      rw [← map_mul, uD.mul_inv, map_one]
    rw [hfuD] at h1
    have h2 := congrArg (Polynomial.C (MvPolynomial.C dInvElem) * ·) h1
    rw [← mul_assoc, ← map_mul, ← map_mul, dInvElem_mul_dElem, map_one, map_one, one_mul,
      mul_one] at h2
    exact h2
  let uvToLoc : UVRing m →+* Localization.Away dX :=
    MvPolynomial.eval₂Hom (laurentToUnits uD) fun
      | Sum.inl j => algebraMap (MvPolynomial (Fin n) ℤ) (Localization.Away dX)
          (MvPolynomial.X (⟨j.1, by omega⟩ : Fin n))
      | Sum.inr j => (uD⁻¹ : _ˣ).1 *
          algebraMap (MvPolynomial (Fin n) ℤ) (Localization.Away dX)
            (MvPolynomial.X (⟨2 * m - j.1, by omega⟩ : Fin n))
  let bwdLoc : Polynomial (UVRing m) →+* Localization.Away dX :=
    Polynomial.eval₂RingHom uvToLoc
      (algebraMap (MvPolynomial (Fin n) ℤ) (Localization.Away dX)
        (MvPolynomial.X (⟨m, by omega⟩ : Fin n)))
  have hfwd_uv : ∀ x : UVRing m, fwdLoc (uvToLoc x) = Polynomial.C x := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C c =>
        dsimp only [uvToLoc]; rw [MvPolynomial.eval₂Hom_C]
        let gC : LaurentZ →+* Polynomial (UVRing m) :=
          Polynomial.C.comp (MvPolynomial.C : LaurentZ →+* UVRing m)
        have hfuD' : fwdLoc uD.1 = gC dElem := hfuD
        exact map_laurentToUnits (S := Polynomial (UVRing m)) uD fwdLoc gC hfuD' c
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | mul_X x idx hx =>
        rw [map_mul, map_mul, map_mul, hx]
        apply congrArg (Polynomial.C x * ·)
        cases idx with
        | inl j =>
            dsimp only [uvToLoc]
            rw [MvPolynomial.eval₂Hom_X', IsLocalization.Away.lift_eq]
            simp only [evenFwdPoly, MvPolynomial.eval₂Hom_X', j.2, ↓reduceDIte]
        | inr j =>
            have hj := j.2
            dsimp only [uvToLoc]
            rw [MvPolynomial.eval₂Hom_X', map_mul, hfuD_inv, IsLocalization.Away.lift_eq]
            simp only [evenFwdPoly, MvPolynomial.eval₂Hom_X']
            have h1 : ¬ (2 * m - j.1 < m) := by omega
            have h2 : ¬ (2 * m - j.1 = m) := by omega
            have h3 : 2 * m - j.1 < 2 * m + 1 := by omega
            rw [dif_neg h1, dif_neg h2, dif_pos h3, ← map_mul, ← mul_assoc, ← map_mul,
              dInvElem_mul_dElem, map_one, one_mul]
            congr 3; ext; dsimp only; omega
  have hfwd_bwd : ∀ F : Polynomial (UVRing m), fwdLoc (bwdLoc F) = F := by
    intro F
    induction F using Polynomial.induction_on' with
    | add F1 F2 h1 h2 => rw [map_add, map_add, h1, h2]
    | monomial k c =>
        dsimp only [bwdLoc]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
          hfwd_uv, IsLocalization.Away.lift_eq]
        simp only [evenFwdPoly, MvPolynomial.eval₂Hom_X']
        rw [dif_neg (lt_irrefl m), dif_pos trivial, Polynomial.C_mul_X_pow_eq_monomial]
  have hbwd_fwd : ∀ z : Localization.Away dX, bwdLoc (fwdLoc z) = z := by
    have hcomp : bwdLoc.comp fwdLoc = RingHom.id (Localization.Away dX) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers dX)
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i
        simp only [RingHom.comp_apply, RingHom.id_apply]
        dsimp only [fwdLoc]
        rw [IsLocalization.Away.lift_eq]
        simp only [evenFwdPoly, MvPolynomial.eval₂Hom_X']
        have hi := i.2
        by_cases h1 : i.1 < m
        · rw [dif_pos h1]; dsimp only [bwdLoc, uvToLoc]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.eval₂Hom_X']
        · rw [dif_neg h1]
          by_cases h2 : i.1 = m
          · rw [dif_pos h2]; dsimp only [bwdLoc]
            rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
            congr 2; ext; exact h2.symm
          · rw [dif_neg h2]
            by_cases h3 : i.1 < 2 * m + 1
            · rw [dif_pos h3]; dsimp only [bwdLoc, uvToLoc]
              rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
                map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', dElem,
                laurentToUnits_single, Int.cast_one, one_mul, zpow_one, ← mul_assoc,
                uD.mul_inv, one_mul]
              congr 2; ext; dsimp only; omega
            · rw [dif_neg h3]; dsimp only [bwdLoc, uvToLoc]
              rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
                MvPolynomial.eval₂Hom_C, dElem, laurentToUnits_single, Int.cast_one, one_mul,
                zpow_one, huD_val]
              dsimp only [dX]; congr 2; ext; dsimp only [idxLast]; omega
    exact RingHom.congr_fun hcomp
  refine ⟨{ fwdLoc with invFun := bwdLoc, left_inv := hbwd_fwd, right_inv := hfwd_bwd }, ?_⟩
  intro i
  exact IsLocalization.Away.lift_eq dX hfwd_unit (MvPolynomial.X i)

private lemma complexToPolyUV_even_conj (n m : ℕ) (hn : 1 ≤ n) (hn_eq : n = 2 * m + 2)
    (eLoc : Localization.Away (MvPolynomial.X ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :
      MvPolynomial (Fin n) ℤ) ≃+* ComplexRepRing n)
    (heLoc : ∀ i : Fin n,
      (eLoc (algebraMap (MvPolynomial (Fin n) ℤ) _ (MvPolynomial.X i))).1 =
        lambdaChar n (i.1 + 1))
    (e : ComplexRepRing n ≃+* Polynomial (UVRing m))
    (he_lambda : ∀ i : Fin n,
      e ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n _⟩ = evenFwdPoly n m (MvPolynomial.X i))
    (he_detInv : e ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ =
      Polynomial.C (MvPolynomial.C dInvElem))
    (he_z : e ⟨lambdaChar n (n / 2), lambdaChar_mem_complex n _⟩ = Polynomial.X) :
    ∀ f : ComplexRepRing n, e (complexConjRingHom n f) = polyConj m (e f) := by
  let idxLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let dX : MvPolynomial (Fin n) ℤ := MvPolynomial.X idxLast
  have hconj_eq : (e.toRingHom.comp (complexConjRingHom n)).comp eLoc.toRingHom =
      ((polyConj m).comp e.toRingHom).comp eLoc.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers dX)
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      change e (complexConjRingHom n (eLoc (algebraMap _ _ (MvPolynomial.X i)))) =
        polyConj m (e (eLoc (algebraMap _ _ (MvPolynomial.X i))))
      have h1 : eLoc (algebraMap _ _ (MvPolynomial.X i)) =
          ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n _⟩ := Subtype.ext (heLoc i)
      rw [h1]
      have hci : complexConjRingHom n ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n _⟩ =
          ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ *
            ⟨lambdaChar n (n - (i.1 + 1)), lambdaChar_mem_complex n _⟩ :=
        Subtype.ext (conjInv_lambdaChar n (i.1 + 1) (by omega))
      rw [hci, map_mul, he_detInv, he_lambda]
      have hi := i.2
      by_cases hlt1 : i.1 < m
      · have hidx : n - (i.1 + 1) = (2 * m - i.1) + 1 := by omega
        have hlam := he_lambda ⟨2 * m - i.1, by omega⟩
        simp only [← hidx] at hlam
        rw [hlam]
        simp only [evenFwdPoly, MvPolynomial.eval₂Hom_X', hlt1, ↓reduceDIte, polyConj,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply, uvConj_X_inl]
        have ha : ¬ (2 * m - i.1 < m) := by omega
        have hb : ¬ (2 * m - i.1 = m) := by omega
        have hc : 2 * m - i.1 < 2 * m + 1 := by omega
        rw [dif_neg ha, dif_neg hb, dif_pos hc, ← map_mul, ← mul_assoc, ← map_mul,
          dInvElem_mul_dElem, map_one, one_mul]
        congr 3; ext; dsimp only; omega
      · by_cases hlt2 : i.1 = m
        · have hidx : (⟨lambdaChar n (n - (i.1 + 1)), lambdaChar_mem_complex n _⟩ :
              ComplexRepRing n) = ⟨lambdaChar n (n / 2), lambdaChar_mem_complex n _⟩ := by
            apply Subtype.ext; change lambdaChar n (n - (i.1 + 1)) = lambdaChar n (n / 2)
            congr 1; omega
          rw [hidx, he_z]
          simp only [evenFwdPoly, MvPolynomial.eval₂Hom_X', hlt2, lt_irrefl, ↓reduceDIte, polyConj,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        · by_cases hlt3 : i.1 < 2 * m + 1
          · have hidx : n - (i.1 + 1) = (2 * m - i.1) + 1 := by omega
            have hlam := he_lambda ⟨2 * m - i.1, by omega⟩
            simp only [← hidx] at hlam
            rw [hlam]
            simp only [evenFwdPoly, MvPolynomial.eval₂Hom_X', hlt1, hlt2, hlt3, ↓reduceDIte,
              polyConj, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
              map_mul, uvConj_X_inr]
            have ha : 2 * m - i.1 < m := by omega
            rw [dif_pos ha]
            have hcd : uvConj m (MvPolynomial.C dElem) = MvPolynomial.C dInvElem := by
              rw [uvConj, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, dElem, dInvElem,
                laurentConj_single]
            rw [hcd]
          · have h0 : n - (i.1 + 1) = 0 := by omega
            have hlam0 : (⟨lambdaChar n (n - (i.1 + 1)), lambdaChar_mem_complex n _⟩ :
                ComplexRepRing n) = 1 := by
              apply Subtype.ext; change lambdaChar n (n - (i.1 + 1)) = 1
              rw [h0]; unfold lambdaChar
              rw [Finset.powersetCard_zero, Finset.sum_singleton]; simp; rfl
            rw [hlam0, map_one, mul_one]
            simp only [evenFwdPoly, MvPolynomial.eval₂Hom_X', hlt1, hlt2, hlt3, ↓reduceDIte,
              polyConj, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
            have hcd : uvConj m (MvPolynomial.C dElem) = MvPolynomial.C dInvElem := by
              rw [uvConj, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, dElem, dInvElem,
                laurentConj_single]
            rw [hcd]
  intro f
  have := RingHom.congr_fun hconj_eq (eLoc.symm f)
  simpa using this

private lemma complexToPolyUV_even (n m : ℕ) (hn_eq : n = 2 * m + 2) :
    ∃ e : ComplexRepRing n ≃+* Polynomial (UVRing m),
      (∀ f : ComplexRepRing n,
        e ⟨conjInv n f.1, conjInv_mem_complex n f⟩ = polyConj m (e f)) ∧
      (∀ i : Fin (m + 1),
        e ⟨pairU n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairU_mem_complex n _⟩ =
          Polynomial.C (uvU m i)) ∧
      (∀ i : Fin (m + 1),
        e ⟨pairV n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairV_mem_complex n _⟩ =
          Polynomial.C (uvV m i)) ∧
      e ⟨lambdaChar n (n / 2), lambdaChar_mem_complex n _⟩ = Polynomial.X := by
  have hn : 1 ≤ n := by omega
  obtain ⟨eLoc, heLoc⟩ := complexRepRing_equiv_loc n hn
  obtain ⟨eFwd, heFwd⟩ := locEquivPolyUV_even n m hn hn_eq
  let e : ComplexRepRing n ≃+* Polynomial (UVRing m) := eLoc.symm.trans eFwd
  have he_lambda : ∀ i : Fin n,
      e ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n _⟩ =
        evenFwdPoly n m (MvPolynomial.X i) := fun i => by
    have h1 : eLoc (algebraMap _ _ (MvPolynomial.X i)) =
        ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n _⟩ := Subtype.ext (heLoc i)
    change eFwd (eLoc.symm ⟨lambdaChar n (i.1 + 1), _⟩) = _
    rw [← h1, eLoc.symm_apply_apply, heFwd]
  have he_det : e ⟨lambdaChar n n, lambdaChar_mem_complex n n⟩ =
      Polynomial.C (MvPolynomial.C dElem) := by
    let idxLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
    have h := he_lambda idxLast
    have hn1 : idxLast.1 + 1 = n := Nat.sub_add_cancel hn
    rw [hn1] at h
    rw [h]
    simp only [evenFwdPoly, MvPolynomial.eval₂Hom_X', idxLast]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have he_detInv : e ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ =
      Polynomial.C (MvPolynomial.C dInvElem) := by
    have hmul : e ⟨lambdaChar n n, lambdaChar_mem_complex n n⟩ *
        e ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ = 1 := by
      rw [← map_mul]
      have : (⟨lambdaChar n n, lambdaChar_mem_complex n n⟩ : ComplexRepRing n) *
          ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ = 1 := Subtype.ext (lambdaChar_mul_detInv n)
      rw [this, map_one]
    rw [he_det] at hmul
    have h2 := congrArg (Polynomial.C (MvPolynomial.C dInvElem) * ·) hmul
    rw [← mul_assoc, ← map_mul, ← map_mul, dInvElem_mul_dElem, map_one, map_one, one_mul,
      mul_one] at h2
    exact h2
  have he_z : e ⟨lambdaChar n (n / 2), lambdaChar_mem_complex n _⟩ = Polynomial.X := by
    have h := he_lambda ⟨m, by omega⟩
    have hm1 : m + 1 = n / 2 := by omega
    rw [hm1] at h
    rw [h]
    simp only [evenFwdPoly, MvPolynomial.eval₂Hom_X', lt_irrefl, ↓reduceDIte]
  have he_U : ∀ i : Fin (m + 1),
      e ⟨pairU n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairU_mem_complex n _⟩ =
        Polynomial.C (uvU m i) := by
    intro i
    have hi := i.2
    unfold uvU
    by_cases h : i.1 < m
    · rw [dif_pos h]
      have hlt : i.1 + 1 < (n + 1) / 2 := by omega
      have hpair : (⟨pairU n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairU_mem_complex n _⟩ :
          ComplexRepRing n) = ⟨lambdaChar n (i.1 + 1), lambdaChar_mem_complex n _⟩ := by
        apply Subtype.ext; change pairU n _ = _
        unfold pairU; simp only [Fin.val_cast, hlt, ↓reduceIte]
      rw [hpair, he_lambda ⟨i.1, by omega⟩]
      simp [evenFwdPoly, h]
    · rw [dif_neg h]
      have hlt : ¬ (i.1 + 1 < (n + 1) / 2) := by omega
      have hpair : (⟨pairU n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairU_mem_complex n _⟩ :
          ComplexRepRing n) = ⟨lambdaChar n n, lambdaChar_mem_complex n n⟩ := by
        apply Subtype.ext; change pairU n _ = _
        unfold pairU; simp only [Fin.val_cast, hlt, ↓reduceIte]
      rw [hpair, he_det]
  have he_V : ∀ i : Fin (m + 1),
      e ⟨pairV n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairV_mem_complex n _⟩ =
        Polynomial.C (uvV m i) := by
    intro i
    have hi := i.2
    unfold uvV
    by_cases h : i.1 < m
    · rw [dif_pos h]
      have hlt : i.1 + 1 < (n + 1) / 2 := by omega
      have hpair : (⟨pairV n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairV_mem_complex n _⟩ :
          ComplexRepRing n) =
          ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ *
            ⟨lambdaChar n (n - (i.1 + 1)), lambdaChar_mem_complex n _⟩ := by
        apply Subtype.ext; change pairV n _ = lambdaDetInv n * lambdaChar n _
        unfold pairV; simp only [Fin.val_cast, hlt, ↓reduceIte]
      rw [hpair, map_mul, he_detInv]
      have hidx : n - (i.1 + 1) = (2 * m - i.1) + 1 := by omega
      have hlam := he_lambda ⟨2 * m - i.1, by omega⟩
      simp only [← hidx] at hlam
      rw [hlam]
      simp only [evenFwdPoly, MvPolynomial.eval₂Hom_X']
      have h1 : ¬ (2 * m - i.1 < m) := by omega
      have h2 : ¬ (2 * m - i.1 = m) := by omega
      have h3 : 2 * m - i.1 < 2 * m + 1 := by omega
      rw [dif_neg h1, dif_neg h2, dif_pos h3, ← map_mul, ← mul_assoc, ← map_mul,
        dInvElem_mul_dElem, map_one, one_mul]
      congr 3; ext; dsimp only; omega
    · rw [dif_neg h]
      have hlt : ¬ (i.1 + 1 < (n + 1) / 2) := by omega
      have hpair : (⟨pairV n (i.cast (by omega : m + 1 = (n + 1) / 2)), pairV_mem_complex n _⟩ :
          ComplexRepRing n) = ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ := by
        apply Subtype.ext; change pairV n _ = _
        unfold pairV; simp only [Fin.val_cast, hlt, ↓reduceIte]
      rw [hpair, he_detInv]
  exact ⟨e, complexToPolyUV_even_conj n m hn hn_eq eLoc heLoc e he_lambda he_detInv he_z,
    he_U, he_V, he_z⟩

/-! #### Exact Range and Kernel of `roEvalMap n` for ALL `n ≥ 1` -/

private def sBaseToRO (n m : ℕ) (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1) :
    SBase m →+* MvPolynomial (ROGen n) ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun
    | Sum.inl i => MvPolynomial.X (.s (i.cast hk))
    | Sum.inr j => MvPolynomial.X (.p (j.cast hm))

private def castFinset {a b : ℕ} (h : a = b) (S : Finset (Fin a)) : Finset (Fin b) :=
  S.map ⟨Fin.cast h, Fin.cast_injective h⟩

private def roB (n m : ℕ) (hk : m + 1 = (n + 1) / 2) (g : Finset (Fin (m + 1))) :
    MvPolynomial (ROGen n) ℤ :=
  if h2 : 2 ≤ g.card then
    MvPolynomial.X (.w ⟨castFinset hk g, by rw [castFinset, Finset.card_map]; exact h2⟩)
  else 1

private lemma roB_eq_wPoly_or_one (n m : ℕ) (hk : m + 1 = (n + 1) / 2)
    (g : Finset (Fin (m + 1))) (hg : g = ∅ ∨ 2 ≤ g.card) :
    roB n m hk g = if g = ∅ then 1 else wPoly n (castFinset hk g) := by
  rcases hg with rfl | h2
  · simp [roB]
  · have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
    have hc : 2 ≤ (castFinset hk g).card := by rw [castFinset, Finset.card_map]; exact h2
    simp [roB, wPoly, h2, hg0, hc]

private lemma roLinearRel_eq_sum_roB (n m : ℕ) (hk : m + 1 = (n + 1) / 2)
    (hm : m = (n + 1) / 2 - 1) (I : Finset (Fin (m + 1))) (hI : 3 ≤ I.card) :
    roLinearRel n (castFinset hk I) =
      ∑ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
        sBaseToRO n m hk hm ((syzRelVec I g : SBase m) * sBaseSProd m (I \ g)) * roB n m hk g := by
  have hs_cast : ∀ S : Finset (Fin (m + 1)),
      sBaseToRO n m hk hm (sBaseSProd m S) = sProd n (castFinset hk S) := by
    intro S
    rw [sBaseSProd, map_prod, sProd, castFinset, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)
  -- Expand roLinearRel n (castFinset hk I) over J ⊆ I
  have hpow_bij : (∑ K ∈ (castFinset hk I).powerset,
      (-1 : MvPolynomial (ROGen n) ℤ) ^ K.card *
        sProd n (castFinset hk I \ K) * wPoly n K) =
      ∑ g ∈ I.powerset,
        (-1 : MvPolynomial (ROGen n) ℤ) ^ g.card *
          sProd n (castFinset hk (I \ g)) * wPoly n (castFinset hk g) := by
    symm
    refine Finset.sum_nbij (castFinset hk) ?_ ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_powerset] at hg ⊢
      exact Finset.map_subset_map.mpr hg
    · intro g1 _ g2 _ heq
      ext i
      have hmem : i.cast hk ∈ castFinset hk g1 ↔ i.cast hk ∈ castFinset hk g2 := by rw [heq]
      simpa [castFinset] using hmem
    · intro K hK
      rw [Finset.mem_coe, Finset.mem_powerset] at hK
      refine ⟨castFinset hk.symm K, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_powerset]
        intro i hi
        rw [castFinset, Finset.mem_map] at hi
        obtain ⟨x, hxK, rfl⟩ := hi
        have hxI := hK hxK
        rw [castFinset, Finset.mem_map] at hxI
        obtain ⟨j, hjI, hjx⟩ := hxI
        have : j = x.cast hk.symm := by
          ext; simpa using congrArg Fin.val hjx
        convert hjI using 1
        exact this.symm
      · ext x; simp [castFinset]
    · intro g _
      have hcard : (castFinset hk g).card = g.card := by rw [castFinset, Finset.card_map]
      have hsdiff : castFinset hk I \ castFinset hk g = castFinset hk (I \ g) := by
        ext x; simp only [Finset.mem_sdiff, castFinset, Finset.mem_map]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
          exact ⟨a, ⟨ha, fun hg => hnot ⟨a, hg, rfl⟩⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hng⟩, rfl⟩
          refine ⟨⟨a, ha, rfl⟩, ?_⟩
          rintro ⟨b, hb, hba⟩
          have : b = a := Fin.cast_injective hk hba
          exact hng (this ▸ hb)
      rw [hcard, hsdiff]
  rw [roLinearRel, hpow_bij]
  -- Split RHS over g = ∅, |g| = 1, and 2 ≤ |g| (with g ⊆ I)
  have h1 : ∀ g ∈ I.powerset,
      (-1 : MvPolynomial (ROGen n) ℤ) ^ g.card * sProd n (castFinset hk (I \ g)) *
        wPoly n (castFinset hk g) =
      (if g = ∅ then 2 * sProd n (castFinset hk I)
       else if g.card = 1 then -sProd n (castFinset hk I)
       else (-1 : MvPolynomial (ROGen n) ℤ) ^ g.card * sProd n (castFinset hk (I \ g)) *
         roB n m hk g) := by
    intro g hg
    have hgI : g ⊆ I := Finset.mem_powerset.mp hg
    by_cases hg0 : g = ∅
    · subst hg0
      have hc : castFinset hk (∅ : Finset (Fin (m + 1))) = ∅ := by simp [castFinset]
      simp [wPoly, hc]; ring
    · by_cases hg1 : g.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hg1
        have hc : (castFinset hk {a}).card = 1 := by simp [castFinset]
        have haI : a ∈ I := hgI (Finset.mem_singleton_self a)
        have hs : sProd n (castFinset hk (I \ {a})) * sProd n (castFinset hk {a}) =
            sProd n (castFinset hk I) := by
          rw [sProd, sProd, sProd, ← Finset.prod_union]
          · congr 1; ext x; simp only [Finset.mem_union, castFinset, Finset.mem_map,
              Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro (⟨b, ⟨hb, _⟩, rfl⟩ | ⟨b, hba, rfl⟩)
              · exact ⟨b, hb, rfl⟩
              · rw [hba]; exact ⟨a, haI, rfl⟩
            · rintro ⟨b, hb, rfl⟩
              by_cases hba : b = a
              · right; exact ⟨a, rfl, hba ▸ rfl⟩
              · left; exact ⟨b, ⟨hb, hba⟩, rfl⟩
          · rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [castFinset, Finset.mem_map, Finset.mem_sdiff,
              Finset.mem_singleton] at hx1 hx2
            obtain ⟨b, ⟨_, hba⟩, rfl⟩ := hx1
            obtain ⟨c, rfl, hcb⟩ := hx2
            exact hba (Fin.cast_injective hk hcb.symm)
        simp only [hg0, ↓reduceIte, ↓reduceDIte, Finset.card_singleton, pow_one, wPoly, hc,
          show ¬ (2 ≤ 1) by omega]
        linear_combination -hs
      · have hg2 : 2 ≤ g.card := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hg0); omega
        simp only [hg0, hg1, ↓reduceIte]
        rw [roB_eq_wPoly_or_one n m hk g (Or.inr hg2), if_neg hg0]
  rw [Finset.sum_congr rfl h1]
  -- Simplify RHS ∑ g ∈ syzGens univ:
  have hRHS : (∑ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
      sBaseToRO n m hk hm ((syzRelVec I g : SBase m) * sBaseSProd m (I \ g)) * roB n m hk g) =
      ((2 - (I.card : ℤ) : MvPolynomial (ROGen n) ℤ) * sProd n (castFinset hk I)) +
      (∑ g ∈ I.powerset.filter (fun g => 2 ≤ g.card),
        ((-1 : MvPolynomial (ROGen n) ℤ) ^ g.card *
          sProd n (castFinset hk (I \ g)) * roB n m hk g)) -
      wPoly n (castFinset hk I) := by
    have hsplit : (∑ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
        sBaseToRO n m hk hm ((syzRelVec I g : SBase m) * sBaseSProd m (I \ g)) * roB n m hk g) =
        ∑ g ∈ I.powerset.filter (fun g => g = ∅ ∨ 2 ≤ g.card),
          sBaseToRO n m hk hm ((syzRelVec I g : SBase m) * sBaseSProd m (I \ g)) *
            roB n m hk g := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro g hg
        rw [Finset.mem_filter] at hg
        rw [syzGens, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.subset_univ _, hg.2⟩
      · intro g hg hnot
        rw [syzGens, Finset.mem_filter] at hg
        rw [Finset.mem_filter, Finset.mem_powerset] at hnot
        have hnsub : ¬ (g ⊆ I) := fun h => hnot ⟨h, hg.2⟩
        have hg0 : g ≠ ∅ := fun h => hnsub (h ▸ Finset.empty_subset I)
        simp [syzRelVec, hg0, hnsub]
    rw [hsplit]
    have h0_mem : (∅ : Finset (Fin (m + 1))) ∈ I.powerset.filter (fun g => g = ∅ ∨ 2 ≤ g.card) := by
      simp
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hterm0 : sBaseToRO n m hk hm ((syzRelVec I ∅ : SBase m) * sBaseSProd m (I \ ∅)) *
        roB n m hk ∅ =
          (2 - (I.card : ℤ) : MvPolynomial (ROGen n) ℤ) * sProd n (castFinset hk I) := by
      simp only [syzRelVec, ↓reduceIte, ↓reduceDIte, Finset.sdiff_empty, roB, Finset.card_empty,
        show ¬ (2 ≤ 0) by omega, mul_one, map_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast,
        map_sub, map_ofNat, map_natCast, hs_cast]
    have herase : (I.powerset.filter (fun g => g = ∅ ∨ 2 ≤ g.card)).erase ∅ =
        I.powerset.filter (fun g => 2 ≤ g.card) := by
      ext g
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hg0, hgI, rfl | h2⟩
        · exact absurd rfl hg0
        · exact ⟨hgI, h2⟩
      · rintro ⟨hgI, h2⟩
        exact ⟨ne_empty_of_card_pos' (by omega), hgI, Or.inr h2⟩
    rw [hterm0, herase]
    have hterm_ge2 : ∀ g ∈ I.powerset.filter (fun g => 2 ≤ g.card),
        sBaseToRO n m hk hm ((syzRelVec I g : SBase m) * sBaseSProd m (I \ g)) * roB n m hk g =
        (-1 : MvPolynomial (ROGen n) ℤ) ^ g.card * sProd n (castFinset hk (I \ g)) * roB n m hk g -
        if g = I then wPoly n (castFinset hk I) else 0 := by
      intro g hg
      rw [Finset.mem_filter, Finset.mem_powerset] at hg
      have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
      simp only [syzRelVec, hg0, ↓reduceIte, hg.1, hg.2, and_self, map_mul, hs_cast]
      by_cases hgI : g = I
      · subst hgI
        simp only [↓reduceIte, Finset.sdiff_self, Int.cast_sub, Int.cast_pow, Int.cast_neg,
          Int.cast_one, map_sub, map_pow, map_neg, map_one]
        have hc : castFinset hk (∅ : Finset (Fin (m + 1))) = ∅ := by simp [castFinset]
        rw [hc, sProd, Finset.prod_empty, mul_one, roB_eq_wPoly_or_one n m hk g (Or.inr hg.2),
          if_neg hg0]
        ring
      · simp only [hgI, ↓reduceIte, sub_zero, Int.cast_pow, Int.cast_neg, Int.cast_one,
          map_pow, map_neg, map_one]
    rw [Finset.sum_congr rfl hterm_ge2, Finset.sum_sub_distrib]
    have hI_mem : I ∈ I.powerset.filter (fun g => 2 ≤ g.card) := by
      simp [show 2 ≤ I.card by omega]
    rw [Finset.sum_ite_eq' _ I (fun _ => wPoly n (castFinset hk I)), if_pos hI_mem]
    ring
  rw [hRHS]
  -- Now match the LHS sum over I.powerset split into g = ∅, |g| = 1, 2 ≤ |g|!
  have hLHS_split : (∑ g ∈ I.powerset,
      if g = ∅ then 2 * sProd n (castFinset hk I)
      else if g.card = 1 then -sProd n (castFinset hk I)
      else (-1 : MvPolynomial (ROGen n) ℤ) ^ g.card *
        sProd n (castFinset hk (I \ g)) * roB n m hk g) =
      ((2 - (I.card : ℤ) : MvPolynomial (ROGen n) ℤ) * sProd n (castFinset hk I)) +
      ∑ g ∈ I.powerset.filter (fun g => 2 ≤ g.card),
        (-1 : MvPolynomial (ROGen n) ℤ) ^ g.card *
          sProd n (castFinset hk (I \ g)) * roB n m hk g := by
    have h3part : (∑ g ∈ I.powerset,
        if g = ∅ then 2 * sProd n (castFinset hk I)
        else if g.card = 1 then -sProd n (castFinset hk I)
        else (-1 : MvPolynomial (ROGen n) ℤ) ^ g.card *
          sProd n (castFinset hk (I \ g)) * roB n m hk g) =
        (∑ g ∈ I.powerset.filter (fun g => g = ∅), 2 * sProd n (castFinset hk I)) +
        (∑ g ∈ I.powerset.filter (fun g => g.card = 1), -sProd n (castFinset hk I)) +
        (∑ g ∈ I.powerset.filter (fun g => 2 ≤ g.card),
          (-1 : MvPolynomial (ROGen n) ℤ) ^ g.card *
            sProd n (castFinset hk (I \ g)) * roB n m hk g) := by
      simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h0 : g = ∅
      · subst h0; simp
      · have hp : 0 < g.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        by_cases h1 : g.card = 1
        · simp [h0, h1]
        · have h2 : 2 ≤ g.card := by omega
          simp [h0, h1, h2]
    rw [h3part]
    have hsum0 : (∑ g ∈ I.powerset.filter (fun g => g = ∅), 2 * sProd n (castFinset hk I)) =
        2 * sProd n (castFinset hk I) := by
      rw [Finset.sum_filter]; simp
    have hsum1 : (∑ g ∈ I.powerset.filter (fun g => g.card = 1), -sProd n (castFinset hk I)) =
        -(I.card : MvPolynomial (ROGen n) ℤ) * sProd n (castFinset hk I) := by
      have hf : I.powerset.filter (fun g => g.card = 1) = Finset.powersetCard 1 I := by
        ext g; simp [Finset.mem_powersetCard]
      rw [hf, Finset.sum_const, Finset.card_powersetCard, Nat.choose_one_right, nsmul_eq_mul]
      ring
    rw [hsum0, hsum1]
    push_cast
    ring
  rw [hLHS_split]



private lemma roEvalMap_mem_real (n : ℕ) (hn : 1 ≤ n) (P : MvPolynomial (ROGen n) ℤ) :
    roEvalMap n P ∈ RealRepRing n := by
  induction P using MvPolynomial.induction_on with
  | C r =>
      have hC : roEvalMap n (MvPolynomial.C r) = (r : TorusRing n) := by
        rw [roEvalMap, MvPolynomial.eval₂Hom_C, eq_intCast]
      rw [hC]
      exact intCast_mem (RealRepRing n) r
  | add P1 P2 h1 h2 =>
      rw [map_add]
      exact (RealRepRing n).add_mem h1 h2
  | mul_X P g hP =>
      rw [map_mul, roEvalMap_X]
      exact (RealRepRing n).mul_mem hP (roGenChar_mem_real n hn g)

private lemma roEvalMap_mem_complex (n : ℕ) (hn : 1 ≤ n) (P : MvPolynomial (ROGen n) ℤ) :
    roEvalMap n P ∈ ComplexRepRing n :=
  (roEvalMap_mem_real n hn P).1

private noncomputable def roEvalC (n : ℕ) (hn : 1 ≤ n) :
    MvPolynomial (ROGen n) ℤ →+* ComplexRepRing n :=
  (roEvalMap n).codRestrict (ComplexRepRing n) (roEvalMap_mem_complex n hn)

private lemma roEvalC_val (n : ℕ) (hn : 1 ≤ n) (P : MvPolynomial (ROGen n) ℤ) :
    (roEvalC n hn P : TorusRing n) = roEvalMap n P := rfl

private lemma inSBaseRO_sProd (n m : ℕ) (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1)
    (S : Finset (Fin ((n + 1) / 2))) :
    ∃ P : SBase m, sProd n S = sBaseToRO n m hk hm P := by
  refine ⟨∏ i ∈ castFinset hk.symm S, MvPolynomial.X (Sum.inl i), ?_⟩
  rw [sProd, map_prod, castFinset, Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sBaseToRO, MvPolynomial.eval₂Hom_X']
  congr 2

private lemma inSBaseRO_pTerm (n m : ℕ) (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1)
    (i : Fin ((n + 1) / 2)) :
    ∃ P : SBase m, pTerm n i = sBaseToRO n m hk hm P := by
  unfold pTerm
  by_cases h : i.1 < (n + 1) / 2 - 1
  · rw [dif_pos h]
    refine ⟨MvPolynomial.X (Sum.inr ⟨i.1, by omega⟩), ?_⟩
    rw [sBaseToRO, MvPolynomial.eval₂Hom_X']
    rfl
  · rw [dif_neg h]
    exact ⟨1, (map_one _).symm⟩

private lemma inSBaseRO_pProd (n m : ℕ) (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1)
    (S : Finset (Fin ((n + 1) / 2))) :
    ∃ P : SBase m, pProd n S = sBaseToRO n m hk hm P := by
  unfold pProd
  induction S using Finset.cons_induction with
  | empty => exact ⟨1, by simp⟩
  | cons a S ha ih =>
      obtain ⟨Pa, hPa⟩ := inSBaseRO_pTerm n m hk hm a
      obtain ⟨PS, hPS⟩ := ih
      exact ⟨Pa * PS, by rw [Finset.prod_cons, map_mul, hPa, hPS]⟩

private lemma inSBaseRO_sProdSub (n m : ℕ) (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1)
    (J : Finset (Fin ((n + 1) / 2 - 1))) :
    ∃ P : SBase m, sProdSub n J = sBaseToRO n m hk hm P :=
  inSBaseRO_sProd n m hk hm (embedSub n J)

private lemma inSBaseRO_pProdSub (n m : ℕ) (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1)
    (J : Finset (Fin ((n + 1) / 2 - 1))) :
    ∃ P : SBase m, pProdSub n J = sBaseToRO n m hk hm P :=
  inSBaseRO_pProd n m hk hm (embedSub n J)

private lemma wPoly_eq_sum_roB (n m : ℕ) (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1)
    (K : Finset (Fin ((n + 1) / 2))) :
    ∃ c : Finset (Fin (m + 1)) → SBase m,
      wPoly n K = ∑ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
        sBaseToRO n m hk hm (c g) * roB n m hk g := by
  let G := syzGens (Finset.univ : Finset (Fin (m + 1)))
  have h0_mem : (∅ : Finset (Fin (m + 1))) ∈ G := by simp [G, syzGens]
  unfold wPoly
  by_cases h2 : 2 ≤ K.card
  · rw [dif_pos h2]
    let gK := castFinset hk.symm K
    have hgK_card : gK.card = K.card := by simp [gK, castFinset]
    have hgK_mem : gK ∈ G := by simp [G, syzGens, hgK_card, h2]
    have hgK_cast : castFinset hk gK = K := by ext x; simp [gK, castFinset]
    refine ⟨fun g => if g = gK then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single gK]
    · simp only [↓reduceIte, map_one, one_mul, roB, hgK_card, h2, ↓reduceDIte]
      congr 2; exact Subtype.ext hgK_cast.symm
    · intro g _ hg; simp [hg]
    · intro h; exact absurd hgK_mem h
  · rw [dif_neg h2]
    by_cases h1 : K.card = 1
    · rw [if_pos h1]
      obtain ⟨P, hP⟩ := inSBaseRO_sProd n m hk hm K
      refine ⟨fun g => if g = ∅ then P else 0, ?_⟩
      rw [Finset.sum_eq_single ∅]
      · simp [roB, hP]
      · intro g _ hg; simp [hg]
      · intro h; exact absurd h0_mem h
    · rw [if_neg h1]
      refine ⟨fun g => if g = ∅ then 2 else 0, ?_⟩
      rw [Finset.sum_eq_single ∅]
      · simp [roB, map_ofNat]
      · intro g _ hg; simp [hg]
      · intro h; exact absurd h0_mem h

private lemma roWWRel_in_span_roB (n m : ℕ) (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1)
    (I J : {S : Finset (Fin ((n + 1) / 2)) // 2 ≤ S.card}) :
    ∃ c : Finset (Fin (m + 1)) → SBase m,
      MvPolynomial.X (.w I) * MvPolynomial.X (.w J) -
        ∑ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
          sBaseToRO n m hk hm (c g) * roB n m hk g ∈ Ideal.span (RORelations n) := by
  let G := syzGens (Finset.univ : Finset (Fin (m + 1)))
  let inSpan (x : MvPolynomial (ROGen n) ℤ) : Prop :=
    ∃ c : Finset (Fin (m + 1)) → SBase m, x = ∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g
  have hadd : ∀ {x y}, inSpan x → inSpan y → inSpan (x + y) := by
    rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    exact ⟨cx + cy, by simp [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
  have hmul : ∀ {P : SBase m} {x}, inSpan x → inSpan (sBaseToRO n m hk hm P * x) := by
    rintro P x ⟨c, rfl⟩
    refine ⟨fun g => P * c g, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_mul, mul_assoc]
  have hsum : ∀ {α : Type} (s : Finset α) (f : α → MvPolynomial (ROGen n) ℤ),
      (∀ a ∈ s, inSpan (f a)) → inSpan (∑ a ∈ s, f a) := by
    intro α s f hf
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, by simp⟩
    | cons a s ha ih =>
        rw [Finset.sum_cons]
        exact hadd (hf a (Finset.mem_cons_self _ _))
          (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))
  have hrhs : inSpan
      ((∑ E ∈ (I.1 ∩ J.1).powerset,
          (-1 : MvPolynomial (ROGen n) ℤ) ^ ((I.1 ∩ J.1).card - E.card) *
            pProd n ((I.1 ∩ J.1) \ E) * sProd n E * wPoly n (symmDiff I.1 J.1 ∪ E)) +
        pProd n (I.1 ∩ J.1) *
          ∑ D ∈ (J.1 \ I.1).powerset,
            (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
              sProd n ((J.1 \ I.1) \ D) * wPoly n ((I.1 \ J.1) ∪ D)) := by
    refine hadd ?_ ?_
    · refine hsum _ _ fun E _ => ?_
      obtain ⟨Pp, hPp⟩ := inSBaseRO_pProd n m hk hm ((I.1 ∩ J.1) \ E)
      obtain ⟨Ps, hPs⟩ := inSBaseRO_sProd n m hk hm E
      have hcoef : (-1 : MvPolynomial (ROGen n) ℤ) ^ ((I.1 ∩ J.1).card - E.card) *
          pProd n ((I.1 ∩ J.1) \ E) * sProd n E =
          sBaseToRO n m hk hm ((-1 : SBase m) ^ ((I.1 ∩ J.1).card - E.card) * Pp * Ps) := by
        simp [hPp, hPs, map_mul, map_pow, map_neg, map_one]
      rw [hcoef]
      exact hmul (wPoly_eq_sum_roB n m hk hm _)
    · obtain ⟨Pp, hPp⟩ := inSBaseRO_pProd n m hk hm (I.1 ∩ J.1)
      rw [hPp]
      refine hmul (hsum _ _ fun D _ => ?_)
      obtain ⟨Ps, hPs⟩ := inSBaseRO_sProd n m hk hm ((J.1 \ I.1) \ D)
      have hcoef : (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card * sProd n ((J.1 \ I.1) \ D) =
          sBaseToRO n m hk hm ((-1 : SBase m) ^ D.card * Ps) := by
        simp [hPs, map_mul, map_pow, map_neg, map_one]
      rw [hcoef]
      exact hmul (wPoly_eq_sum_roB n m hk hm _)
  obtain ⟨c, hc⟩ := hrhs
  refine ⟨c, ?_⟩
  rw [← hc]
  exact Ideal.subset_span (Or.inr (Or.inl ⟨I, J, rfl⟩))

private lemma ro_normal_form_odd (n m : ℕ) (hn_eq : n = 2 * m + 1)
    (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1) (P : MvPolynomial (ROGen n) ℤ) :
    ∃ c : Finset (Fin (m + 1)) → SBase m,
      P - ∑ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
        sBaseToRO n m hk hm (c g) * roB n m hk g ∈ Ideal.span (RORelations n) := by
  let G := syzGens (Finset.univ : Finset (Fin (m + 1)))
  let Irel := Ideal.span (RORelations n)
  let inNF (Q : MvPolynomial (ROGen n) ℤ) : Prop :=
    ∃ c : Finset (Fin (m + 1)) → SBase m,
      Q - ∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g ∈ Irel
  have hadd : ∀ {Q1 Q2}, inNF Q1 → inNF Q2 → inNF (Q1 + Q2) := by
    rintro Q1 Q2 ⟨c1, h1⟩ ⟨c2, h2⟩
    refine ⟨c1 + c2, ?_⟩
    have heq : Q1 + Q2 - ∑ g ∈ G, sBaseToRO n m hk hm ((c1 + c2) g) * roB n m hk g =
        (Q1 - ∑ g ∈ G, sBaseToRO n m hk hm (c1 g) * roB n m hk g) +
        (Q2 - ∑ g ∈ G, sBaseToRO n m hk hm (c2 g) * roB n m hk g) := by
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [heq]; exact Irel.add_mem h1 h2
  have hsmul_sBase : ∀ (A : SBase m) {Q}, inNF Q → inNF (sBaseToRO n m hk hm A * Q) := by
    rintro A Q ⟨c, hQ⟩
    refine ⟨fun g => A * c g, ?_⟩
    have heq : sBaseToRO n m hk hm A * Q -
        ∑ g ∈ G, sBaseToRO n m hk hm (A * c g) * roB n m hk g =
        sBaseToRO n m hk hm A * (Q - ∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun g _ => ?_; rw [map_mul, mul_assoc]
    rw [heq]; exact Irel.mul_mem_left _ hQ
  have h0_mem : (∅ : Finset (Fin (m + 1))) ∈ G := by simp [G, syzGens]
  induction P using MvPolynomial.induction_on with
  | C r =>
      refine ⟨fun g => if g = ∅ then MvPolynomial.C r else 0, ?_⟩
      rw [Finset.sum_eq_single ∅]
      · have hC : sBaseToRO n m hk hm (MvPolynomial.C r) = MvPolynomial.C r := by
          rw [sBaseToRO, MvPolynomial.eval₂Hom_C, eq_intCast]; rfl
        dsimp only
        rw [if_pos rfl, hC]; simp [roB]
      · intro g _ hg; simp [hg]
      · intro h; exact absurd h0_mem h
  | add P1 P2 h1 h2 => exact hadd h1 h2
  | mul_X P gen hP =>
      cases gen with
      | s i =>
          have hs : MvPolynomial.X (.s i) =
              sBaseToRO n m hk hm (MvPolynomial.X (Sum.inl (i.cast hk.symm))) := by
            rw [sBaseToRO, MvPolynomial.eval₂Hom_X']; congr 2
          rw [mul_comm, hs]
          exact hsmul_sBase _ hP
      | p j =>
          have hp : MvPolynomial.X (.p j) =
              sBaseToRO n m hk hm (MvPolynomial.X (Sum.inr (j.cast hm.symm))) := by
            rw [sBaseToRO, MvPolynomial.eval₂Hom_X']; congr 2
          rw [mul_comm, hp]
          exact hsmul_sBase _ hP
      | pz he => omega
      | q he _ => omega
      | w I =>
          obtain ⟨c, hc⟩ := hP
          have hstep : inNF ((∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g) *
              MvPolynomial.X (.w I)) := by
            rw [Finset.sum_mul]
            have hsum_nf : ∀ s : Finset (Finset (Fin (m + 1))), s ⊆ G →
                inNF (∑ g ∈ s, sBaseToRO n m hk hm (c g) * roB n m hk g *
                  MvPolynomial.X (.w I)) := by
              intro s hs
              induction s using Finset.cons_induction with
              | empty => exact ⟨0, by simp⟩
              | cons g s hgs ih =>
                  rw [Finset.sum_cons]
                  refine hadd ?_ (ih (Finset.Subset.trans (Finset.subset_cons _) hs))
                  rw [mul_assoc]
                  refine hsmul_sBase (c g) ?_
                  have hgG : g ∈ G := hs (Finset.mem_cons_self _ _)
                  rcases (Finset.mem_filter.mp hgG).2 with rfl | hg2
                  · simp only [roB, Finset.card_empty, show ¬ (2 ≤ 0) by omega, ↓reduceDIte,
                      one_mul]
                    let gI := castFinset hk.symm I.1
                    have hgI_card : gI.card = I.1.card := by simp [gI, castFinset]
                    have hgI_mem : gI ∈ G := by simp [G, syzGens, hgI_card, I.2]
                    have hgI_cast : castFinset hk gI = I.1 := by ext x; simp [gI, castFinset]
                    refine ⟨fun h => if h = gI then 1 else 0, ?_⟩
                    rw [Finset.sum_eq_single gI]
                    · simp only [↓reduceIte, map_one, one_mul, roB, hgI_card, I.2, ↓reduceDIte]
                      have hEq : (⟨castFinset hk gI,
                          by rw [castFinset, Finset.card_map, hgI_card]; exact I.2⟩ :
                          {S : Finset (Fin ((n + 1) / 2)) // 2 ≤ S.card}) = I :=
                        Subtype.ext hgI_cast
                      rw [hEq, sub_self]; exact Irel.zero_mem
                    · intro h _ hh; simp [hh]
                    · intro h; exact absurd hgI_mem h
                  · simp only [roB, hg2, ↓reduceDIte]
                    exact roWWRel_in_span_roB n m hk hm _ I
            exact hsum_nf G Finset.Subset.rfl
          obtain ⟨c', hc'⟩ := hstep
          refine ⟨c', ?_⟩
          have heq : P * MvPolynomial.X (.w I) -
              ∑ g ∈ G, sBaseToRO n m hk hm (c' g) * roB n m hk g =
              (P - ∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g) * MvPolynomial.X (.w I) +
              ((∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g) * MvPolynomial.X (.w I) -
                ∑ g ∈ G, sBaseToRO n m hk hm (c' g) * roB n m hk g) := by ring
          rw [heq]
          exact Irel.add_mem (Irel.mul_mem_right _ hc) hc'

private noncomputable def polySBaseToRO (n m : ℕ) (he : n % 2 = 0)
    (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1) :
    Polynomial (SBase m) →+* MvPolynomial (ROGen n) ℤ :=
  Polynomial.eval₂RingHom (sBaseToRO n m hk hm) (MvPolynomial.X (.pz he))

private lemma roWQRel_in_span_q (n m : ℕ) (he : n % 2 = 0) (hpos : 0 < (n + 1) / 2)
    (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1)
    (I : {S : Finset (Fin ((n + 1) / 2)) // 2 ≤ S.card}) (J : Finset (Fin ((n + 1) / 2 - 1))) :
    ∃ h : Finset (Fin m) → SBase m,
      MvPolynomial.X (.w I) * MvPolynomial.X (.q he J) -
        ∑ L : Finset (Fin m), sBaseToRO n m hk hm (h L) *
          MvPolynomial.X (.q he (castFinset hm L)) ∈ Ideal.span (RORelations n) := by
  let inQ (x : MvPolynomial (ROGen n) ℤ) : Prop :=
    ∃ h : Finset (Fin m) → SBase m,
      x = ∑ L : Finset (Fin m), sBaseToRO n m hk hm (h L) *
        MvPolynomial.X (.q he (castFinset hm L))
  have hadd : ∀ {x y}, inQ x → inQ y → inQ (x + y) := by
    rintro x y ⟨hx, rfl⟩ ⟨hy, rfl⟩
    exact ⟨hx + hy, by simp [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
  have hsub : ∀ {x y}, inQ x → inQ y → inQ (x - y) := by
    rintro x y ⟨hx, rfl⟩ ⟨hy, rfl⟩
    exact ⟨hx - hy, by simp [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]⟩
  have hmul : ∀ {P : SBase m} {x}, inQ x → inQ (sBaseToRO n m hk hm P * x) := by
    rintro P x ⟨hx, rfl⟩
    refine ⟨fun L => P * hx L, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_mul, mul_assoc]
  have hsum : ∀ {α : Type} (s : Finset α) (f : α → MvPolynomial (ROGen n) ℤ),
      (∀ a ∈ s, inQ (f a)) → inQ (∑ a ∈ s, f a) := by
    intro α s f hf
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, by simp⟩
    | cons a s ha ih =>
        rw [Finset.sum_cons]
        exact hadd (hf a (Finset.mem_cons_self _ _))
          (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))
  have hsingle : ∀ K : Finset (Fin ((n + 1) / 2 - 1)), inQ (MvPolynomial.X (.q he K)) := by
    intro K
    let L0 := castFinset hm.symm K
    have hL0 : castFinset hm L0 = K := by ext x; simp [L0, castFinset]
    refine ⟨fun L => if L = L0 then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single L0]
    · simp [hL0]
    · intro L _ hL; simp [hL]
    · intro h; exact absurd (Finset.mem_univ L0) h
  let Ip := projSub n I.1
  have hrhs : inQ (if lastFin n hpos ∉ I.1 then
      (∑ E ∈ (Ip ∩ J).powerset,
          (-1 : MvPolynomial (ROGen n) ℤ) ^ ((Ip ∩ J).card - E.card) *
            pProdSub n ((Ip ∩ J) \ E) * sProdSub n E *
            MvPolynomial.X (.q he (symmDiff Ip J ∪ E))) +
        pProdSub n (Ip ∩ J) *
          ∑ D ∈ (Ip \ J).powerset,
            (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
              sProdSub n ((Ip \ J) \ D) * MvPolynomial.X (.q he ((J \ Ip) ∪ D))
    else
      (∑ E ∈ (Ip ∩ J).powerset,
          (-1 : MvPolynomial (ROGen n) ℤ) ^ ((Ip ∩ J).card - E.card) *
            pProdSub n ((Ip ∩ J) \ E) * sProdSub n E *
            (MvPolynomial.X (.s (lastFin n hpos)) *
                MvPolynomial.X (.q he (symmDiff Ip J ∪ E)) -
              ∑ D ∈ (symmDiff Ip J ∪ E).powerset,
                (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
                  sProdSub n ((symmDiff Ip J ∪ E) \ D) * MvPolynomial.X (.q he D))) +
        pProdSub n (Ip ∩ J) *
          ∑ D ∈ (J \ Ip).powerset,
            (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
              sProdSub n ((J \ Ip) \ D) * MvPolynomial.X (.q he ((Ip \ J) ∪ D))) := by
    by_cases hlast : lastFin n hpos ∉ I.1
    · rw [if_pos hlast]
      refine hadd (hsum _ _ fun E _ => ?_) ?_
      · obtain ⟨Pp, hPp⟩ := inSBaseRO_pProdSub n m hk hm ((Ip ∩ J) \ E)
        obtain ⟨Ps, hPs⟩ := inSBaseRO_sProdSub n m hk hm E
        have hcoef : (-1 : MvPolynomial (ROGen n) ℤ) ^ ((Ip ∩ J).card - E.card) *
            pProdSub n ((Ip ∩ J) \ E) * sProdSub n E =
            sBaseToRO n m hk hm ((-1 : SBase m) ^ ((Ip ∩ J).card - E.card) * Pp * Ps) := by
          simp [hPp, hPs, map_mul, map_pow, map_neg, map_one]
        rw [hcoef]; exact hmul (hsingle _)
      · obtain ⟨Pp, hPp⟩ := inSBaseRO_pProdSub n m hk hm (Ip ∩ J)
        rw [hPp]
        refine hmul (hsum _ _ fun D _ => ?_)
        obtain ⟨Ps, hPs⟩ := inSBaseRO_sProdSub n m hk hm ((Ip \ J) \ D)
        have hcoef : (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card * sProdSub n ((Ip \ J) \ D) =
            sBaseToRO n m hk hm ((-1 : SBase m) ^ D.card * Ps) := by
          simp [hPs, map_mul, map_pow, map_neg, map_one]
        rw [hcoef]; exact hmul (hsingle _)
    · rw [if_neg hlast]
      refine hadd (hsum _ _ fun E _ => ?_) ?_
      · obtain ⟨Pp, hPp⟩ := inSBaseRO_pProdSub n m hk hm ((Ip ∩ J) \ E)
        obtain ⟨Ps, hPs⟩ := inSBaseRO_sProdSub n m hk hm E
        have hcoef : (-1 : MvPolynomial (ROGen n) ℤ) ^ ((Ip ∩ J).card - E.card) *
            pProdSub n ((Ip ∩ J) \ E) * sProdSub n E =
            sBaseToRO n m hk hm ((-1 : SBase m) ^ ((Ip ∩ J).card - E.card) * Pp * Ps) := by
          simp [hPp, hPs, map_mul, map_pow, map_neg, map_one]
        rw [hcoef]
        refine hmul (hsub ?_ (hsum _ _ fun D _ => ?_))
        · have hsl : MvPolynomial.X (.s (lastFin n hpos)) =
              sBaseToRO n m hk hm (MvPolynomial.X (Sum.inl ((lastFin n hpos).cast hk.symm))) := by
            rw [sBaseToRO, MvPolynomial.eval₂Hom_X']; congr 2
          rw [hsl]; exact hmul (hsingle _)
        · obtain ⟨Ps', hPs'⟩ := inSBaseRO_sProdSub n m hk hm ((symmDiff Ip J ∪ E) \ D)
          have hc' : (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
              sProdSub n ((symmDiff Ip J ∪ E) \ D) =
              sBaseToRO n m hk hm ((-1 : SBase m) ^ D.card * Ps') := by
            simp [hPs', map_mul, map_pow, map_neg, map_one]
          rw [hc']; exact hmul (hsingle _)
      · obtain ⟨Pp, hPp⟩ := inSBaseRO_pProdSub n m hk hm (Ip ∩ J)
        rw [hPp]
        refine hmul (hsum _ _ fun D _ => ?_)
        obtain ⟨Ps, hPs⟩ := inSBaseRO_sProdSub n m hk hm ((J \ Ip) \ D)
        have hcoef : (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card * sProdSub n ((J \ Ip) \ D) =
            sBaseToRO n m hk hm ((-1 : SBase m) ^ D.card * Ps) := by
          simp [hPs, map_mul, map_pow, map_neg, map_one]
        rw [hcoef]; exact hmul (hsingle _)
  obtain ⟨h, hh⟩ := hrhs
  refine ⟨h, ?_⟩
  rw [← hh]
  exact Ideal.subset_span (Or.inr (Or.inr (Or.inr ⟨he, hpos, I, J, rfl⟩)))

private lemma roQQRel_in_span_roB (n m : ℕ) (he : n % 2 = 0) (hpos : 0 < (n + 1) / 2)
    (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1)
    (J K : Finset (Fin ((n + 1) / 2 - 1))) :
    ∃ c : Finset (Fin (m + 1)) → SBase m,
      MvPolynomial.X (.q he J) * MvPolynomial.X (.q he K) -
        MvPolynomial.X (.pz he) *
          ∑ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
            sBaseToRO n m hk hm (c g) * roB n m hk g ∈ Ideal.span (RORelations n) := by
  let G := syzGens (Finset.univ : Finset (Fin (m + 1)))
  let inSpan (x : MvPolynomial (ROGen n) ℤ) : Prop :=
    ∃ c : Finset (Fin (m + 1)) → SBase m, x = ∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g
  have hadd : ∀ {x y}, inSpan x → inSpan y → inSpan (x + y) := by
    rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    exact ⟨cx + cy, by simp [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
  have hmul : ∀ {P : SBase m} {x}, inSpan x → inSpan (sBaseToRO n m hk hm P * x) := by
    rintro P x ⟨c, rfl⟩
    refine ⟨fun g => P * c g, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_mul, mul_assoc]
  have hsum : ∀ {α : Type} (s : Finset α) (f : α → MvPolynomial (ROGen n) ℤ),
      (∀ a ∈ s, inSpan (f a)) → inSpan (∑ a ∈ s, f a) := by
    intro α s f hf
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, by simp⟩
    | cons a s ha ih =>
        rw [Finset.sum_cons]
        exact hadd (hf a (Finset.mem_cons_self _ _))
          (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))
  have hrhs : inSpan
      ((∑ E ∈ (J ∩ K).powerset,
          (-1 : MvPolynomial (ROGen n) ℤ) ^ ((J ∩ K).card - E.card) *
            pProdSub n ((J ∩ K) \ E) * sProdSub n E *
            wPoly n (insert (lastFin n hpos) (embedSub n (symmDiff J K ∪ E)))) +
        pProdSub n (J ∩ K) *
          ∑ D ∈ (J \ K).powerset,
            (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
              sProdSub n ((J \ K) \ D) * wPoly n (embedSub n ((K \ J) ∪ D))) := by
    refine hadd (hsum _ _ fun E _ => ?_) ?_
    · obtain ⟨Pp, hPp⟩ := inSBaseRO_pProdSub n m hk hm ((J ∩ K) \ E)
      obtain ⟨Ps, hPs⟩ := inSBaseRO_sProdSub n m hk hm E
      have hcoef : (-1 : MvPolynomial (ROGen n) ℤ) ^ ((J ∩ K).card - E.card) *
          pProdSub n ((J ∩ K) \ E) * sProdSub n E =
          sBaseToRO n m hk hm ((-1 : SBase m) ^ ((J ∩ K).card - E.card) * Pp * Ps) := by
        simp [hPp, hPs, map_mul, map_pow, map_neg, map_one]
      rw [hcoef]; exact hmul (wPoly_eq_sum_roB n m hk hm _)
    · obtain ⟨Pp, hPp⟩ := inSBaseRO_pProdSub n m hk hm (J ∩ K)
      rw [hPp]
      refine hmul (hsum _ _ fun D _ => ?_)
      obtain ⟨Ps, hPs⟩ := inSBaseRO_sProdSub n m hk hm ((J \ K) \ D)
      have hcoef : (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card * sProdSub n ((J \ K) \ D) =
          sBaseToRO n m hk hm ((-1 : SBase m) ^ D.card * Ps) := by
        simp [hPs, map_mul, map_pow, map_neg, map_one]
      rw [hcoef]; exact hmul (wPoly_eq_sum_roB n m hk hm _)
  obtain ⟨c, hc⟩ := hrhs
  refine ⟨c, ?_⟩
  rw [← hc]
  exact Ideal.subset_span (Or.inr (Or.inr (Or.inl ⟨he, hpos, J, K, rfl⟩)))

private lemma ro_normal_form_even (n m : ℕ) (hn_eq : n = 2 * m + 2) (he : n % 2 = 0)
    (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1) (P : MvPolynomial (ROGen n) ℤ) :
    ∃ (c : Finset (Fin (m + 1)) → Polynomial (SBase m))
      (h : Finset (Fin m) → Polynomial (SBase m)),
      P - ((∑ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
              polySBaseToRO n m he hk hm (c g) * roB n m hk g) +
           (∑ J : Finset (Fin m),
              polySBaseToRO n m he hk hm (h J) *
                MvPolynomial.X (.q he (castFinset hm J)))) ∈ Ideal.span (RORelations n) := by
  have hpos : 0 < (n + 1) / 2 := by omega
  let G := syzGens (Finset.univ : Finset (Fin (m + 1)))
  let Irel := Ideal.span (RORelations n)
  let inNF (Q : MvPolynomial (ROGen n) ℤ) : Prop :=
    ∃ (c : Finset (Fin (m + 1)) → Polynomial (SBase m))
      (h : Finset (Fin m) → Polynomial (SBase m)),
      Q - ((∑ g ∈ G, polySBaseToRO n m he hk hm (c g) * roB n m hk g) +
           (∑ J : Finset (Fin m),
              polySBaseToRO n m he hk hm (h J) * MvPolynomial.X (.q he (castFinset hm J)))) ∈ Irel
  have hadd : ∀ {Q1 Q2}, inNF Q1 → inNF Q2 → inNF (Q1 + Q2) := by
    rintro Q1 Q2 ⟨c1, h1, hQ1⟩ ⟨c2, h2, hQ2⟩
    refine ⟨c1 + c2, h1 + h2, ?_⟩
    have heq : Q1 + Q2 -
        ((∑ g ∈ G, polySBaseToRO n m he hk hm ((c1 + c2) g) * roB n m hk g) +
         (∑ J : Finset (Fin m),
            polySBaseToRO n m he hk hm ((h1 + h2) J) * MvPolynomial.X (.q he (castFinset hm J)))) =
        (Q1 - ((∑ g ∈ G, polySBaseToRO n m he hk hm (c1 g) * roB n m hk g) +
               (∑ J : Finset (Fin m),
                  polySBaseToRO n m he hk hm (h1 J) * MvPolynomial.X (.q he (castFinset hm J))))) +
        (Q2 - ((∑ g ∈ G, polySBaseToRO n m he hk hm (c2 g) * roB n m hk g) +
               (∑ J : Finset (Fin m),
                  polySBaseToRO n m he hk hm (h2 J) *
                    MvPolynomial.X (.q he (castFinset hm J))))) := by
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [heq]; exact Irel.add_mem hQ1 hQ2
  have hsmul_poly : ∀ (F : Polynomial (SBase m)) {Q}, inNF Q →
      inNF (polySBaseToRO n m he hk hm F * Q) := by
    rintro F Q ⟨c, h, hQ⟩
    refine ⟨fun g => F * c g, fun J => F * h J, ?_⟩
    have heq : polySBaseToRO n m he hk hm F * Q -
        ((∑ g ∈ G, polySBaseToRO n m he hk hm (F * c g) * roB n m hk g) +
         (∑ J : Finset (Fin m),
            polySBaseToRO n m he hk hm (F * h J) * MvPolynomial.X (.q he (castFinset hm J)))) =
        polySBaseToRO n m he hk hm F *
          (Q - ((∑ g ∈ G, polySBaseToRO n m he hk hm (c g) * roB n m hk g) +
                (∑ J : Finset (Fin m),
                   polySBaseToRO n m he hk hm (h J) *
                     MvPolynomial.X (.q he (castFinset hm J))))) := by
      rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun g _ => ?_; rw [map_mul, mul_assoc]
      · refine Finset.sum_congr rfl fun J _ => ?_; rw [map_mul, mul_assoc]
    rw [heq]; exact Irel.mul_mem_left _ hQ
  have hsum_nf : ∀ {α : Type} (s : Finset α) (f : α → MvPolynomial (ROGen n) ℤ),
      (∀ a ∈ s, inNF (f a)) → inNF (∑ a ∈ s, f a) := by
    intro α s f hf
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, 0, by simp⟩
    | cons a s ha ih =>
        rw [Finset.sum_cons]
        exact hadd (hf a (Finset.mem_cons_self _ _))
          (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))
  have h0_mem : (∅ : Finset (Fin (m + 1))) ∈ G := by simp [G, syzGens]
  have hC_sBase : ∀ A : SBase m,
      polySBaseToRO n m he hk hm (Polynomial.C A) = sBaseToRO n m hk hm A := fun A => by
    rw [polySBaseToRO, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hX_pz : polySBaseToRO n m he hk hm Polynomial.X = MvPolynomial.X (.pz he) := by
    rw [polySBaseToRO, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hinNF_roB_sum : ∀ c : Finset (Fin (m + 1)) → SBase m,
      inNF (∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g) := by
    intro c
    refine ⟨fun g => Polynomial.C (c g), 0, ?_⟩
    simp [hC_sBase]
  have hinNF_q_sum : ∀ h : Finset (Fin m) → SBase m,
      inNF (∑ L : Finset (Fin m), sBaseToRO n m hk hm (h L) *
        MvPolynomial.X (.q he (castFinset hm L))) := by
    intro h
    refine ⟨0, fun L => Polynomial.C (h L), ?_⟩
    simp [hC_sBase]
  have hinNF_of_mod : ∀ {Q1 Q2}, Q1 - Q2 ∈ Irel → inNF Q2 → inNF Q1 := by
    rintro Q1 Q2 h12 ⟨c, h, hQ2⟩
    refine ⟨c, h, ?_⟩
    have heq : Q1 - ((∑ g ∈ G, polySBaseToRO n m he hk hm (c g) * roB n m hk g) +
        (∑ J : Finset (Fin m),
          polySBaseToRO n m he hk hm (h J) * MvPolynomial.X (.q he (castFinset hm J)))) =
        (Q1 - Q2) + (Q2 - ((∑ g ∈ G, polySBaseToRO n m he hk hm (c g) * roB n m hk g) +
          (∑ J : Finset (Fin m),
            polySBaseToRO n m he hk hm (h J) *
              MvPolynomial.X (.q he (castFinset hm J))))) := by ring
    rw [heq]; exact Irel.add_mem h12 hQ2
  induction P using MvPolynomial.induction_on with
  | C r =>
      refine ⟨fun g => if g = ∅ then Polynomial.C (MvPolynomial.C r) else 0, 0, ?_⟩
      simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single ∅]
      · have hC : sBaseToRO n m hk hm (MvPolynomial.C r) = MvPolynomial.C r := by
          rw [sBaseToRO, MvPolynomial.eval₂Hom_C, eq_intCast]; rfl
        rw [if_pos rfl, hC_sBase, hC]; simp [roB]
      · intro g _ hg; simp [hg]
      · intro h; exact absurd h0_mem h
  | add P1 P2 h1 h2 => exact hadd h1 h2
  | mul_X P gen hP =>
      cases gen with
      | s i =>
          have hs : MvPolynomial.X (.s i) =
              polySBaseToRO n m he hk hm
                (Polynomial.C (MvPolynomial.X (Sum.inl (i.cast hk.symm)))) := by
            rw [hC_sBase, sBaseToRO, MvPolynomial.eval₂Hom_X']; congr 2
          rw [mul_comm, hs]; exact hsmul_poly _ hP
      | p j =>
          have hp : MvPolynomial.X (.p j) =
              polySBaseToRO n m he hk hm
                (Polynomial.C (MvPolynomial.X (Sum.inr (j.cast hm.symm)))) := by
            rw [hC_sBase, sBaseToRO, MvPolynomial.eval₂Hom_X']; congr 2
          rw [mul_comm, hp]; exact hsmul_poly _ hP
      | pz he' =>
          have hsub : MvPolynomial.X (.pz he') = polySBaseToRO n m he hk hm Polynomial.X := by
            rw [hX_pz]
          rw [mul_comm, hsub]; exact hsmul_poly _ hP
      | w I =>
          obtain ⟨c, h, hPQ⟩ := hP
          have hPQ' : P * MvPolynomial.X (.w I) -
              ((∑ g ∈ G, polySBaseToRO n m he hk hm (c g) * roB n m hk g) +
               (∑ J : Finset (Fin m), polySBaseToRO n m he hk hm (h J) *
                 MvPolynomial.X (.q he (castFinset hm J)))) * MvPolynomial.X (.w I) ∈ Irel := by
            rw [← sub_mul]; exact Irel.mul_mem_right _ hPQ
          refine hinNF_of_mod hPQ' ?_
          rw [add_mul, Finset.sum_mul, Finset.sum_mul]
          refine hadd (hsum_nf G _ fun g hg => ?_) (hsum_nf Finset.univ _ fun J _ => ?_)
          · rw [mul_assoc]
            refine hsmul_poly (c g) ?_
            rcases (Finset.mem_filter.mp hg).2 with rfl | hg2
            · simp only [roB, Finset.card_empty, show ¬ (2 ≤ 0) by omega, ↓reduceDIte, one_mul]
              let gI := castFinset hk.symm I.1
              have hgI_card : gI.card = I.1.card := by simp [gI, castFinset]
              have hgI_mem : gI ∈ G := by simp [G, syzGens, hgI_card, I.2]
              have hgI_cast : castFinset hk gI = I.1 := by ext x; simp [gI, castFinset]
              refine ⟨fun x => if x = gI then 1 else 0, 0, ?_⟩
              simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
              rw [Finset.sum_eq_single gI]
              · simp only [↓reduceIte, map_one, one_mul, roB, hgI_card, I.2, ↓reduceDIte]
                have hEq : (⟨castFinset hk gI,
                    by rw [castFinset, Finset.card_map, hgI_card]; exact I.2⟩ :
                    {S : Finset (Fin ((n + 1) / 2)) // 2 ≤ S.card}) = I := Subtype.ext hgI_cast
                rw [hEq, sub_self]; exact Irel.zero_mem
              · intro x _ hx; simp [hx]
              · intro hx; exact absurd hgI_mem hx
            · simp only [roB, hg2, ↓reduceDIte]
              obtain ⟨c1, hc1⟩ := roWWRel_in_span_roB n m hk hm _ I
              exact hinNF_of_mod hc1 (hinNF_roB_sum c1)
          · rw [mul_assoc, mul_comm (MvPolynomial.X (ROGen.q he (castFinset hm J)))]
            refine hsmul_poly (h J) ?_
            obtain ⟨h1, hh1⟩ := roWQRel_in_span_q n m he hpos hk hm I (castFinset hm J)
            exact hinNF_of_mod hh1 (hinNF_q_sum h1)
      | q he' J0 =>
          obtain ⟨c, h, hPQ⟩ := hP
          have hPQ' : P * MvPolynomial.X (.q he' J0) -
              ((∑ g ∈ G, polySBaseToRO n m he hk hm (c g) * roB n m hk g) +
               (∑ J : Finset (Fin m), polySBaseToRO n m he hk hm (h J) *
                 MvPolynomial.X (.q he (castFinset hm J)))) *
               MvPolynomial.X (.q he' J0) ∈ Irel := by
            rw [← sub_mul]; exact Irel.mul_mem_right _ hPQ
          refine hinNF_of_mod hPQ' ?_
          rw [add_mul, Finset.sum_mul, Finset.sum_mul]
          refine hadd (hsum_nf G _ fun g hg => ?_) (hsum_nf Finset.univ _ fun J _ => ?_)
          · rw [mul_assoc]
            refine hsmul_poly (c g) ?_
            rcases (Finset.mem_filter.mp hg).2 with rfl | hg2
            · simp only [roB, Finset.card_empty, show ¬ (2 ≤ 0) by omega, ↓reduceDIte, one_mul]
              let L0 := castFinset hm.symm J0
              have hL0 : castFinset hm L0 = J0 := by ext x; simp [L0, castFinset]
              refine ⟨0, fun L => if L = L0 then 1 else 0, ?_⟩
              simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
              rw [Finset.sum_eq_single L0]
              · simp [hL0]
              · intro L _ hL; simp [hL]
              · intro hL; exact absurd (Finset.mem_univ L0) hL
            · simp only [roB, hg2, ↓reduceDIte]
              obtain ⟨h1, hh1⟩ := roWQRel_in_span_q n m he hpos hk hm _ J0
              exact hinNF_of_mod hh1 (hinNF_q_sum h1)
          · rw [mul_assoc]
            refine hsmul_poly (h J) ?_
            obtain ⟨c1, hc1⟩ := roQQRel_in_span_roB n m he hpos hk hm (castFinset hm J) J0
            refine hinNF_of_mod hc1 ?_
            rw [← hX_pz]
            exact hsmul_poly Polynomial.X (hinNF_roB_sum c1)

private lemma eval2_polySBase_coeff (m : ℕ) (F : Polynomial (SBase m)) (k : ℕ) :
    (Polynomial.eval₂ (Polynomial.C.comp (sBaseToUV m))
      (Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2) F).coeff k =
      if k % 2 = 0 then sBaseToUV m (F.coeff (k / 2)) * (MvPolynomial.C dInvElem) ^ (k / 2)
      else 0 := by
  induction F using Polynomial.induction_on' with
  | add F1 F2 h1 h2 =>
      rw [Polynomial.eval₂_add, Polynomial.coeff_add, Polynomial.coeff_add, h1, h2]
      by_cases hk2 : k % 2 = 0 <;> simp [hk2, map_add, add_mul]
  | monomial r A =>
      rw [Polynomial.eval₂_monomial, RingHom.comp_apply, mul_pow, ← Polynomial.C_pow,
        ← mul_assoc, ← Polynomial.C_mul, ← pow_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
      by_cases hkr : 2 * r = k
      · have hk2 : k % 2 = 0 := by omega
        have hdiv : k / 2 = r := by omega
        rw [if_pos (by omega), if_pos hk2, hdiv, if_pos rfl, mul_one]
      · rw [if_neg (by omega), mul_zero]
        by_cases hk2 : k % 2 = 0
        · have hne : r ≠ k / 2 := by omega
          rw [if_pos hk2, if_neg hne, map_zero, zero_mul]
        · rw [if_neg hk2]

private lemma roEvalMap_even_ev_props (n m : ℕ) (hn : 1 ≤ n) (hn_eq : n = 2 * m + 2)
    (he : n % 2 = 0) (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1)
    (e : ComplexRepRing n ≃+* Polynomial (UVRing m))
    (he_U : ∀ i : Fin (m + 1),
      e ⟨pairU n (i.cast hk), pairU_mem_complex n _⟩ = Polynomial.C (uvU m i))
    (he_V : ∀ i : Fin (m + 1),
      e ⟨pairV n (i.cast hk), pairV_mem_complex n _⟩ = Polynomial.C (uvV m i))
    (he_z : e ⟨lambdaChar n (n / 2), lambdaChar_mem_complex n _⟩ = Polynomial.X) :
    let ev : MvPolynomial (ROGen n) ℤ →+* Polynomial (UVRing m) := e.toRingHom.comp (roEvalC n hn)
    (∀ A : SBase m, ev (sBaseToRO n m hk hm A) = Polynomial.C (sBaseToUV m A)) ∧
    (ev (MvPolynomial.X (.pz he)) = Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2) ∧
    (∀ F : Polynomial (SBase m),
      ev (polySBaseToRO n m he hk hm F) =
        Polynomial.eval₂ (Polynomial.C.comp (sBaseToUV m))
          (Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2) F) ∧
    (∀ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
      ev (roB n m hk g) = Polynomial.C (uvB m g)) ∧
    (∀ J : Finset (Fin m),
      ev (MvPolynomial.X (.q he (castFinset hm J))) =
        Polynomial.X *
          Polynomial.C (uvUProdSub m J + MvPolynomial.C dInvElem * uvVProdSub m J)) := by
  intro ev
  have he_detInv : e ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ =
      Polynomial.C (MvPolynomial.C dInvElem) := by
    have hV := he_V ⟨m, Nat.lt_succ_self m⟩
    have hpair : (⟨pairV n ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).cast hk),
        pairV_mem_complex n _⟩ : ComplexRepRing n) =
        ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ := by
      apply Subtype.ext
      change pairV n ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).cast hk) = lambdaDetInv n
      unfold pairV
      have : ¬ (((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).cast hk).1 + 1 < (n + 1) / 2) := by
        simp; omega
      rw [if_neg this]
    rw [hpair] at hV
    rw [hV]; unfold uvV; rw [dif_neg (lt_irrefl m)]
  have hev_sBase : ∀ A : SBase m, ev (sBaseToRO n m hk hm A) = Polynomial.C (sBaseToUV m A) := by
    intro A
    induction A using MvPolynomial.induction_on with
    | C r =>
        have h1 : sBaseToRO n m hk hm (MvPolynomial.C r) = (r : MvPolynomial (ROGen n) ℤ) := by
          rw [sBaseToRO, MvPolynomial.eval₂Hom_C, eq_intCast]
        have h2 : sBaseToUV m (MvPolynomial.C r) = (r : UVRing m) := by
          rw [sBaseToUV, MvPolynomial.eval₂Hom_C, eq_intCast]
        rw [h1, h2, map_intCast, map_intCast]
    | add A1 A2 h1 h2 => rw [map_add, map_add, h1, h2, map_add, map_add]
    | mul_X A idx hA =>
        rw [map_mul, map_mul, hA, map_mul, map_mul]
        congr 1
        cases idx with
        | inl i =>
            have hval : roEvalC n hn (sBaseToRO n m hk hm (MvPolynomial.X (Sum.inl i))) =
                ⟨pairU n (i.cast hk), pairU_mem_complex n _⟩ +
                ⟨pairV n (i.cast hk), pairV_mem_complex n _⟩ := by
              apply Subtype.ext
              rw [roEvalC_val, sBaseToRO, MvPolynomial.eval₂Hom_X', roEvalMap_X, roGenChar]; rfl
            change e (roEvalC n hn _) = _
            rw [hval, map_add, he_U i, he_V i, sBaseToUV_X_inl, map_add]
        | inr j =>
            have hj_eq : embedFin n (j.cast hm) = j.castSucc.cast hk := by ext; rfl
            have hval : roEvalC n hn (sBaseToRO n m hk hm (MvPolynomial.X (Sum.inr j))) =
                ⟨pairU n (j.castSucc.cast hk), pairU_mem_complex n _⟩ *
                ⟨pairV n (j.castSucc.cast hk), pairV_mem_complex n _⟩ := by
              apply Subtype.ext
              rw [roEvalC_val, sBaseToRO, MvPolynomial.eval₂Hom_X', roEvalMap_X, roGenChar,
                hj_eq]; rfl
            change e (roEvalC n hn _) = _
            rw [hval, map_mul, he_U j.castSucc, he_V j.castSucc, sBaseToUV_X_inr, map_mul]
            unfold uvU uvV
            have hjlt : (j.castSucc : Fin (m + 1)).1 < m := j.2
            rw [dif_pos hjlt, dif_pos hjlt]; rfl
  have hev_pz : ev (MvPolynomial.X (.pz he)) =
      Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2 := by
    have hval : roEvalC n hn (MvPolynomial.X (.pz he)) =
        ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ *
        ⟨lambdaChar n (n / 2), lambdaChar_mem_complex n _⟩ *
        ⟨lambdaChar n (n / 2), lambdaChar_mem_complex n _⟩ := by
      apply Subtype.ext; rw [roEvalC_val, roEvalMap_X, roGenChar]; rfl
    change e (roEvalC n hn _) = _
    rw [hval, map_mul, map_mul, he_detInv, he_z]; ring
  have hev_polySBase : ∀ F : Polynomial (SBase m),
      ev (polySBaseToRO n m he hk hm F) =
        Polynomial.eval₂ (Polynomial.C.comp (sBaseToUV m))
          (Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2) F := by
    intro F
    induction F using Polynomial.induction_on' with
    | add F1 F2 h1 h2 => rw [map_add, map_add, h1, h2, Polynomial.eval₂_add]
    | monomial r A =>
        rw [polySBaseToRO, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul,
          map_pow, hev_sBase, hev_pz, Polynomial.eval₂_monomial, RingHom.comp_apply]
  have hev_roB : ∀ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
      ev (roB n m hk g) = Polynomial.C (uvB m g) := by
    intro g hg
    rcases (Finset.mem_filter.mp hg).2 with rfl | hg2
    · have h1 : roB n m hk ∅ = 1 := by simp [roB]
      rw [h1, map_one]; simp [uvB]
    · have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
      have hval : roEvalC n hn (roB n m hk g) =
          (∏ i ∈ g, ⟨pairU n (i.cast hk), pairU_mem_complex n _⟩) +
          (∏ i ∈ g, ⟨pairV n (i.cast hk), pairV_mem_complex n _⟩) := by
        apply Subtype.ext
        simp only [roEvalC_val, roB, hg2, ↓reduceDIte, roEvalMap_X, roGenChar, castFinset,
          Finset.prod_map, Function.Embedding.coeFn_mk, Subring.coe_add,
          SubmonoidClass.coe_finsetProd]
      change e (roEvalC n hn _) = _
      rw [hval, map_add, map_prod, map_prod]
      simp_rw [he_U, he_V]
      rw [← map_prod, ← map_prod, ← map_add, uvB, if_neg hg0, uvUProd, uvVProd]
  have hev_q : ∀ J : Finset (Fin m),
      ev (MvPolynomial.X (.q he (castFinset hm J))) =
        Polynomial.X *
          Polynomial.C (uvUProdSub m J + MvPolynomial.C dInvElem * uvVProdSub m J) := by
    intro J
    have hval : roEvalC n hn (MvPolynomial.X (.q he (castFinset hm J))) =
        ⟨lambdaChar n (n / 2), lambdaChar_mem_complex n _⟩ *
          ((∏ j ∈ J, ⟨pairU n (j.castSucc.cast hk), pairU_mem_complex n _⟩) +
           ⟨lambdaDetInv n, lambdaDetInv_mem_complex n⟩ *
             (∏ j ∈ J, ⟨pairV n (j.castSucc.cast hk), pairV_mem_complex n _⟩)) := by
      apply Subtype.ext
      simp only [roEvalC_val, roEvalMap_X, roGenChar, castFinset, Finset.prod_map,
        Function.Embedding.coeFn_mk, Subring.coe_mul, Subring.coe_add,
        SubmonoidClass.coe_finsetProd]
      have hidx : ∀ j : Fin m, embedFin n (j.cast hm) = j.castSucc.cast hk := fun j => Fin.ext rfl
      simp_rw [hidx]
    change e (roEvalC n hn _) = _
    rw [hval, map_mul, map_add, map_mul, map_prod, map_prod, he_z, he_detInv]
    simp_rw [he_U, he_V]
    have hU : (∏ j ∈ J, Polynomial.C (uvU m j.castSucc)) = Polynomial.C (uvUProdSub m J) := by
      rw [← map_prod]; congr 1; unfold uvUProdSub
      refine Finset.prod_congr rfl fun j _ => ?_
      unfold uvU; have hjlt : (j.castSucc : Fin (m + 1)).1 < m := j.2
      rw [dif_pos hjlt]; rfl
    have hV : (∏ j ∈ J, Polynomial.C (uvV m j.castSucc)) = Polynomial.C (uvVProdSub m J) := by
      rw [← map_prod]; congr 1; unfold uvVProdSub
      refine Finset.prod_congr rfl fun j _ => ?_
      unfold uvV; have hjlt : (j.castSucc : Fin (m + 1)).1 < m := j.2
      rw [dif_pos hjlt]; rfl
    rw [hU, hV, ← map_mul, ← map_add]
  exact ⟨hev_sBase, hev_pz, hev_polySBase, hev_roB, hev_q⟩

private lemma roEvalMap_range_even (n m : ℕ) (hn : 1 ≤ n) (he : n % 2 = 0)
    (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1)
    (e : ComplexRepRing n ≃+* Polynomial (UVRing m))
    (he_conj : ∀ f : ComplexRepRing n,
      e ⟨conjInv n f.1, conjInv_mem_complex n f⟩ = polyConj m (e f))
    (hev_sBase : ∀ A : SBase m,
      e (roEvalC n hn (sBaseToRO n m hk hm A)) = Polynomial.C (sBaseToUV m A))
    (hev_pz : e (roEvalC n hn (MvPolynomial.X (.pz he))) =
      Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2)
    (hev_roB : ∀ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
      e (roEvalC n hn (roB n m hk g)) = Polynomial.C (uvB m g))
    (hev_q : ∀ J : Finset (Fin m),
      e (roEvalC n hn (MvPolynomial.X (.q he (castFinset hm J)))) =
        Polynomial.X *
          Polynomial.C (uvUProdSub m J + MvPolynomial.C dInvElem * uvVProdSub m J)) :
    Set.range (roEvalMap n) = (RealRepRing n : Set (TorusRing n)) := by
  let ev : MvPolynomial (ROGen n) ℤ →+* Polynomial (UVRing m) := e.toRingHom.comp (roEvalC n hn)
  have hconj_dElem : uvConj m (MvPolynomial.C dElem) = MvPolynomial.C dInvElem := by
    rw [uvConj, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, dElem, dInvElem, laurentConj_single]
  have hd_mul_inv : (MvPolynomial.C dElem : UVRing m) * MvPolynomial.C dInvElem = 1 := by
    rw [← map_mul, dElem_mul_dInvElem, map_one]
  let G := syzGens (Finset.univ : Finset (Fin (m + 1)))
  ext x
  constructor
  · rintro ⟨P, rfl⟩; exact roEvalMap_mem_real n hn P
  · intro hx
    let F : Polynomial (UVRing m) := e ⟨x, hx.1⟩
    have hF_conj : polyConj m F = F := by
      have h1 := he_conj ⟨x, hx.1⟩
      have h2 : (⟨conjInv n x, hx.2.symm ▸ hx.1⟩ : ComplexRepRing n) = ⟨x, hx.1⟩ :=
        Subtype.ext hx.2
      rw [h2] at h1; exact h1.symm
    have hdeg_term : ∀ k : ℕ, ∃ Pk : MvPolynomial (ROGen n) ℤ,
        ev Pk = Polynomial.monomial k (F.coeff k) := by
      intro k
      have hck := congrArg (fun G => G.coeff k) hF_conj
      rw [polyConj_coeff] at hck
      have hck' : uvConj m (F.coeff k) = (MvPolynomial.C dElem) ^ k * F.coeff k := by
        have := congrArg (· * (MvPolynomial.C dElem) ^ k) hck
        rw [mul_assoc, ← mul_pow, mul_comm (MvPolynomial.C dInvElem), hd_mul_inv, one_pow,
          mul_one, mul_comm (F.coeff k)] at this
        exact this
      by_cases hk2 : k % 2 = 0
      · let r := k / 2
        have hkr : k = 2 * r := by omega
        let a := (MvPolynomial.C dElem) ^ r * F.coeff k
        have ha_fixed : uvConj m a = a := by
          dsimp only [a]
          rw [map_mul, map_pow, hconj_dElem, hck', hkr]
          calc (MvPolynomial.C dInvElem) ^ r *
                  ((MvPolynomial.C dElem) ^ (2 * r) * F.coeff (2 * r))
              = ((MvPolynomial.C dInvElem * MvPolynomial.C dElem) ^ r *
                  (MvPolynomial.C dElem) ^ r) * F.coeff (2 * r) := by
                rw [mul_pow, two_mul, pow_add]; ring
            _ = (MvPolynomial.C dElem) ^ r * F.coeff (2 * r) := by
                rw [mul_comm (MvPolynomial.C dInvElem), hd_mul_inv, one_pow, one_mul]
        obtain ⟨c, hc⟩ := uvRing_fixed_span m a ha_fixed
        refine ⟨(∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g) *
            MvPolynomial.X (.pz he) ^ r, ?_⟩
        rw [map_mul, map_pow, map_sum]
        have hpz : ev (MvPolynomial.X (.pz he)) =
            Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2 := hev_pz
        rw [hpz]
        have hsum_eval : (∑ g ∈ G, ev (sBaseToRO n m hk hm (c g) * roB n m hk g)) =
            Polynomial.C a := by
          rw [hc, map_sum]
          refine Finset.sum_congr rfl fun g hg => ?_
          rw [map_mul]
          exact congrArg₂ (· * ·) (hev_sBase (c g)) (hev_roB g hg) |>.trans (map_mul _ _ _).symm
        rw [hsum_eval, mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc, ← map_mul, hkr]
        have ha_back : a * (MvPolynomial.C dInvElem) ^ r = F.coeff (2 * r) := by
          dsimp only [a]; rw [hkr]
          calc (MvPolynomial.C dElem) ^ r * F.coeff (2 * r) * (MvPolynomial.C dInvElem) ^ r
              = (MvPolynomial.C dElem * MvPolynomial.C dInvElem) ^ r * F.coeff (2 * r) := by
                rw [mul_pow]; ring
            _ = F.coeff (2 * r) := by rw [hd_mul_inv, one_pow, one_mul]
        rw [ha_back, Polynomial.C_mul_X_pow_eq_monomial]
      · let r := k / 2
        have hkr : k = 2 * r + 1 := by omega
        let b := (MvPolynomial.C dElem) ^ r * F.coeff k
        have hb_tau : uvConj m b = MvPolynomial.C dElem * b := by
          dsimp only [b]
          rw [map_mul, map_pow, hconj_dElem, hck', hkr]
          calc (MvPolynomial.C dInvElem) ^ r *
                  ((MvPolynomial.C dElem) ^ (2 * r + 1) * F.coeff (2 * r + 1))
              = (MvPolynomial.C dInvElem * MvPolynomial.C dElem) ^ r *
                  (MvPolynomial.C dElem *
                    ((MvPolynomial.C dElem) ^ r * F.coeff (2 * r + 1))) := by
                rw [mul_pow, pow_succ, two_mul, pow_add]; ring
            _ = MvPolynomial.C dElem * ((MvPolynomial.C dElem) ^ r * F.coeff (2 * r + 1)) := by
                rw [mul_comm (MvPolynomial.C dInvElem), hd_mul_inv, one_pow, one_mul]
        obtain ⟨h, hh⟩ := (uvRing_tau_eq_d m).1 b hb_tau
        refine ⟨(∑ J : Finset (Fin m), sBaseToRO n m hk hm (h J) *
            MvPolynomial.X (.q he (castFinset hm J))) * MvPolynomial.X (.pz he) ^ r, ?_⟩
        rw [map_mul, map_pow, map_sum]
        have hpz : ev (MvPolynomial.X (.pz he)) =
            Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2 := hev_pz
        rw [hpz]
        have hsum_eval : (∑ J : Finset (Fin m),
            ev (sBaseToRO n m hk hm (h J) * MvPolynomial.X (.q he (castFinset hm J)))) =
            Polynomial.X * Polynomial.C b := by
          rw [hh, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [map_mul]
          have h1 : ev (sBaseToRO n m hk hm (h J)) = Polynomial.C (sBaseToUV m (h J)) :=
            hev_sBase (h J)
          have h2 : ev (MvPolynomial.X (.q he (castFinset hm J))) =
              Polynomial.X *
                Polynomial.C (uvUProdSub m J + MvPolynomial.C dInvElem * uvVProdSub m J) :=
            hev_q J
          rw [h1, h2, map_mul]; ring
        rw [hsum_eval, mul_pow, ← Polynomial.C_pow, ← pow_mul, hkr]
        have hb_back : b * (MvPolynomial.C dInvElem) ^ r = F.coeff (2 * r + 1) := by
          dsimp only [b]; rw [hkr]
          calc (MvPolynomial.C dElem) ^ r * F.coeff (2 * r + 1) * (MvPolynomial.C dInvElem) ^ r
              = (MvPolynomial.C dElem * MvPolynomial.C dInvElem) ^ r * F.coeff (2 * r + 1) := by
                rw [mul_pow]; ring
            _ = F.coeff (2 * r + 1) := by rw [hd_mul_inv, one_pow, one_mul]
        calc Polynomial.X * Polynomial.C b *
              (Polynomial.C ((MvPolynomial.C dInvElem) ^ r) * Polynomial.X ^ (2 * r))
            = Polynomial.C (b * (MvPolynomial.C dInvElem) ^ r) * Polynomial.X ^ (2 * r + 1) := by
              rw [map_mul Polynomial.C b, pow_succ]; ring
          _ = Polynomial.monomial (2 * r + 1) (F.coeff (2 * r + 1)) := by
              rw [hb_back, Polynomial.C_mul_X_pow_eq_monomial]
    choose Pk hPk using hdeg_term
    refine ⟨∑ k ∈ Finset.range (F.natDegree + 1), Pk k, ?_⟩
    have heq : roEvalC n hn (∑ k ∈ Finset.range (F.natDegree + 1), Pk k) = ⟨x, hx.1⟩ := by
      apply e.injective
      change ev (∑ k ∈ Finset.range (F.natDegree + 1), Pk k) = F
      rw [map_sum]
      simp_rw [hPk]
      exact (Polynomial.as_sum_range F).symm
    exact congrArg Subtype.val heq

private lemma roEvalMap_ker_even (n m : ℕ) (hn : 1 ≤ n) (hn_eq : n = 2 * m + 2) (he : n % 2 = 0)
    (hk : m + 1 = (n + 1) / 2) (hm : m = (n + 1) / 2 - 1)
    (e : ComplexRepRing n ≃+* Polynomial (UVRing m))
    (hev_polySBase : ∀ F : Polynomial (SBase m),
      e (roEvalC n hn (polySBaseToRO n m he hk hm F)) =
        Polynomial.eval₂ (Polynomial.C.comp (sBaseToUV m))
          (Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2) F)
    (hev_roB : ∀ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
      e (roEvalC n hn (roB n m hk g)) = Polynomial.C (uvB m g))
    (hev_q : ∀ J : Finset (Fin m),
      e (roEvalC n hn (MvPolynomial.X (.q he (castFinset hm J)))) =
        Polynomial.X *
          Polynomial.C (uvUProdSub m J + MvPolynomial.C dInvElem * uvVProdSub m J)) :
    RingHom.ker (roEvalMap n) = Ideal.span (RORelations n) := by
  let Irel := Ideal.span (RORelations n)
  have hsub_ker : Irel ≤ RingHom.ker (roEvalMap n) := roRelations_subset_ker n hn
  let ev : MvPolynomial (ROGen n) ℤ →+* Polynomial (UVRing m) := e.toRingHom.comp (roEvalC n hn)
  have hd_mul_inv : (MvPolynomial.C dElem : UVRing m) * MvPolynomial.C dInvElem = 1 := by
    rw [← map_mul, dElem_mul_dInvElem, map_one]
  let G := syzGens (Finset.univ : Finset (Fin (m + 1)))
  refine le_antisymm ?_ hsub_ker
  intro P hP
  rw [RingHom.mem_ker] at hP
  obtain ⟨c, h, hNF⟩ := ro_normal_form_even n m hn_eq he hk hm P
  let Q := (∑ g ∈ G, polySBaseToRO n m he hk hm (c g) * roB n m hk g) +
           (∑ J : Finset (Fin m),
              polySBaseToRO n m he hk hm (h J) * MvPolynomial.X (.q he (castFinset hm J)))
  have hQ0 : roEvalMap n Q = 0 := by
    have h1 : roEvalMap n (P - Q) = 0 := hsub_ker hNF
    rw [map_sub, hP, zero_sub, neg_eq_zero] at h1; exact h1
  have heQ0 : ev Q = 0 := by
    have : roEvalC n hn Q = 0 := Subtype.ext hQ0
    change e (roEvalC n hn Q) = 0
    rw [this, map_zero]
  have heQ_eq : ev Q =
      (∑ g ∈ G, Polynomial.eval₂ (Polynomial.C.comp (sBaseToUV m))
          (Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2) (c g) *
          Polynomial.C (uvB m g)) +
      (∑ J : Finset (Fin m), Polynomial.eval₂ (Polynomial.C.comp (sBaseToUV m))
          (Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2) (h J) *
          (Polynomial.X * Polynomial.C (uvUProdSub m J +
            MvPolynomial.C dInvElem * uvVProdSub m J))) := by
    dsimp only [Q]
    rw [map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun g hg => ?_
      rw [map_mul]
      exact congrArg₂ (· * ·) (hev_polySBase (c g)) (hev_roB g hg)
    · refine Finset.sum_congr rfl fun J _ => ?_
      rw [map_mul]
      exact congrArg₂ (· * ·) (hev_polySBase (h J)) (hev_q J)
  have hh0 : ∀ J : Finset (Fin m), h J = 0 := by
    have hcoeff_r : ∀ r : ℕ, ∀ J : Finset (Fin m), (h J).coeff r = 0 := by
      intro r
      have hc_odd := congrArg (fun F : Polynomial (UVRing m) => F.coeff (2 * r + 1))
        (heQ_eq.symm.trans heQ0)
      rw [Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff,
        Polynomial.coeff_zero] at hc_odd
      have hfirst0 : (∑ g ∈ G,
          (Polynomial.eval₂ (Polynomial.C.comp (sBaseToUV m))
            (Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2) (c g) *
            Polynomial.C (uvB m g)).coeff (2 * r + 1)) = 0 := by
        refine Finset.sum_eq_zero fun g _ => ?_
        rw [Polynomial.coeff_mul_C, eval2_polySBase_coeff, if_neg (by omega), zero_mul]
      rw [hfirst0, zero_add] at hc_odd
      have hsecond : (∑ J : Finset (Fin m),
          (Polynomial.eval₂ (Polynomial.C.comp (sBaseToUV m))
            (Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2) (h J) *
            (Polynomial.X * Polynomial.C (uvUProdSub m J +
              MvPolynomial.C dInvElem * uvVProdSub m J))).coeff (2 * r + 1)) =
          (MvPolynomial.C dInvElem) ^ r *
            ∑ J : Finset (Fin m), sBaseToUV m ((h J).coeff r) *
              (uvUProdSub m J + MvPolynomial.C dInvElem * uvVProdSub m J) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X, eval2_polySBase_coeff,
          if_pos (by omega), show 2 * r / 2 = r by omega]
        ring
      rw [hsecond] at hc_odd
      have hcancel := congrArg ((MvPolynomial.C dElem) ^ r * ·) hc_odd
      rw [mul_zero, ← mul_assoc, ← mul_pow, hd_mul_inv, one_pow, one_mul] at hcancel
      exact (uvRing_tau_eq_d m).2 (fun J => (h J).coeff r) hcancel
    intro J; apply Polynomial.ext; intro r; exact hcoeff_r r J
  have hQ_mem : Q ∈ Irel := by
    have hQ_simp : Q = ∑ g ∈ G, polySBaseToRO n m he hk hm (c g) * roB n m hk g := by
      simp [Q, hh0]
    rw [hQ_simp]
    let N := (G.sup fun g => (c g).natDegree) + 1
    have hdeg_split : (∑ g ∈ G, polySBaseToRO n m he hk hm (c g) * roB n m hk g) =
        ∑ r ∈ Finset.range N,
          (∑ g ∈ G, sBaseToRO n m hk hm ((c g).coeff r) * roB n m hk g) *
            MvPolynomial.X (.pz he) ^ r := by
      have hc_as : ∀ g ∈ G, polySBaseToRO n m he hk hm (c g) =
          ∑ r ∈ Finset.range N, sBaseToRO n m hk hm ((c g).coeff r) *
            MvPolynomial.X (.pz he) ^ r := by
        intro g hg
        have hlt : (c g).natDegree < N :=
          Nat.lt_succ_of_le (Finset.le_sup (f := fun g => (c g).natDegree) hg)
        conv_lhs => rw [Polynomial.as_sum_range' (c g) N hlt]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [polySBaseToRO, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      have h1 : (∑ g ∈ G, polySBaseToRO n m he hk hm (c g) * roB n m hk g) =
          ∑ g ∈ G, ∑ r ∈ Finset.range N,
            sBaseToRO n m hk hm ((c g).coeff r) * roB n m hk g *
              MvPolynomial.X (.pz he) ^ r := by
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [hc_as g hg, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
    rw [hdeg_split]
    refine Irel.sum_mem fun r _ => Irel.mul_mem_right _ ?_
    have hc_even := congrArg (fun F : Polynomial (UVRing m) => F.coeff (2 * r))
      (heQ_eq.symm.trans heQ0)
    rw [Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff,
      Polynomial.coeff_zero] at hc_even
    have hsec0 : (∑ J : Finset (Fin m),
        (Polynomial.eval₂ (Polynomial.C.comp (sBaseToUV m))
          (Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2) (h J) *
          (Polynomial.X * Polynomial.C (uvUProdSub m J +
            MvPolynomial.C dInvElem * uvVProdSub m J))).coeff (2 * r)) = 0 := by
      simp [hh0]
    rw [hsec0, add_zero] at hc_even
    have hfirst : (∑ g ∈ G,
        (Polynomial.eval₂ (Polynomial.C.comp (sBaseToUV m))
          (Polynomial.C (MvPolynomial.C dInvElem) * Polynomial.X ^ 2) (c g) *
          Polynomial.C (uvB m g)).coeff (2 * r)) =
        (MvPolynomial.C dInvElem) ^ r *
          ∑ g ∈ G, sBaseToUV m ((c g).coeff r) * uvB m g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Polynomial.coeff_mul_C, eval2_polySBase_coeff, if_pos (by omega),
        show 2 * r / 2 = r by omega]
      ring
    rw [hfirst] at hc_even
    have hcancel := congrArg ((MvPolynomial.C dElem) ^ r * ·) hc_even
    rw [mul_zero, ← mul_assoc, ← mul_pow, hd_mul_inv, one_pow, one_mul] at hcancel
    obtain ⟨L, hL⟩ := uvRing_sBase_syzygy m (fun g => (c g).coeff r) hcancel
    have hsum_rel : (∑ g ∈ G, sBaseToRO n m hk hm ((c g).coeff r) * roB n m hk g) =
        ∑ I ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter (fun I => 3 ≤ I.card),
          sBaseToRO n m hk hm (L I) * roLinearRel n (castFinset hk I) := by
      have h1 : ∀ g ∈ G, sBaseToRO n m hk hm ((c g).coeff r) * roB n m hk g =
          ∑ I ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter (fun I => 3 ≤ I.card),
            sBaseToRO n m hk hm (L I) *
              (sBaseToRO n m hk hm ((syzRelVec I g : SBase m) * sBaseSProd m (I \ g)) *
                roB n m hk g) := by
        intro g hg
        rw [hL g hg, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [mul_assoc, map_mul, mul_assoc]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [← Finset.mul_sum, ← roLinearRel_eq_sum_roB n m hk hm I (Finset.mem_filter.mp hI).2]
    rw [hsum_rel]
    refine Irel.sum_mem fun I hI => Irel.mul_mem_left _ ?_
    have hcard : 3 ≤ (castFinset hk I).card := by
      rw [castFinset, Finset.card_map]; exact (Finset.mem_filter.mp hI).2
    exact Ideal.subset_span (Or.inl ⟨castFinset hk I, hcard, rfl⟩)
  have hP_eq : P = (P - Q) + Q := by ring
  rw [hP_eq]; exact Irel.add_mem hNF hQ_mem

private lemma roEvalMap_range_and_ker_even (n m : ℕ) (hn : 1 ≤ n) (hn_eq : n = 2 * m + 2)
    (he : n % 2 = 0) :
    Set.range (roEvalMap n) = (RealRepRing n : Set (TorusRing n)) ∧
    RingHom.ker (roEvalMap n) = Ideal.span (RORelations n) := by
  have hk : m + 1 = (n + 1) / 2 := by omega
  have hm : m = (n + 1) / 2 - 1 := by omega
  obtain ⟨e, he_conj, he_U, he_V, he_z⟩ := complexToPolyUV_even n m hn_eq
  obtain ⟨hev_sBase, hev_pz, hev_polySBase, hev_roB, hev_q⟩ :=
    roEvalMap_even_ev_props n m hn hn_eq he hk hm e he_U he_V he_z
  exact ⟨roEvalMap_range_even n m hn he hk hm e he_conj hev_sBase hev_pz hev_roB hev_q,
    roEvalMap_ker_even n m hn hn_eq he hk hm e hev_polySBase hev_roB hev_q⟩

private lemma roEvalMap_range_and_ker_odd (n m : ℕ) (hn : 1 ≤ n) (hn_eq : n = 2 * m + 1) :
    Set.range (roEvalMap n) = (RealRepRing n : Set (TorusRing n)) ∧
    RingHom.ker (roEvalMap n) = Ideal.span (RORelations n) := by
  let Irel := Ideal.span (RORelations n)
  have hsub_ker : Irel ≤ RingHom.ker (roEvalMap n) := roRelations_subset_ker n hn
  have hk : m + 1 = (n + 1) / 2 := by omega
  have hm : m = (n + 1) / 2 - 1 := by omega
  obtain ⟨e, he_conj, he_U, he_V⟩ := complexToUV_odd n m hn_eq
  let ev : MvPolynomial (ROGen n) ℤ →+* UVRing m := e.toRingHom.comp (roEvalC n hn)
  have hev_sBase : ∀ A : SBase m, ev (sBaseToRO n m hk hm A) = sBaseToUV m A := by
    intro A
    induction A using MvPolynomial.induction_on with
    | C r =>
        have h1 : sBaseToRO n m hk hm (MvPolynomial.C r) = (r : MvPolynomial (ROGen n) ℤ) := by
          rw [sBaseToRO, MvPolynomial.eval₂Hom_C, eq_intCast]
        have h2 : sBaseToUV m (MvPolynomial.C r) = (r : UVRing m) := by
          rw [sBaseToUV, MvPolynomial.eval₂Hom_C, eq_intCast]
        rw [h1, h2, map_intCast]
    | add A1 A2 h1 h2 => rw [map_add, map_add, h1, h2, map_add]
    | mul_X A idx hA =>
        rw [map_mul, map_mul, hA, map_mul]
        congr 1
        cases idx with
        | inl i =>
            have hval : roEvalC n hn (sBaseToRO n m hk hm (MvPolynomial.X (Sum.inl i))) =
                ⟨pairU n (i.cast hk), pairU_mem_complex n _⟩ +
                ⟨pairV n (i.cast hk), pairV_mem_complex n _⟩ := by
              apply Subtype.ext
              rw [roEvalC_val, sBaseToRO, MvPolynomial.eval₂Hom_X', roEvalMap_X, roGenChar]; rfl
            change e (roEvalC n hn _) = _
            rw [hval, map_add, he_U i, he_V i, sBaseToUV_X_inl]
        | inr j =>
            have hj_eq : embedFin n (j.cast hm) = j.castSucc.cast hk := by ext; rfl
            have hval : roEvalC n hn (sBaseToRO n m hk hm (MvPolynomial.X (Sum.inr j))) =
                ⟨pairU n (j.castSucc.cast hk), pairU_mem_complex n _⟩ *
                ⟨pairV n (j.castSucc.cast hk), pairV_mem_complex n _⟩ := by
              apply Subtype.ext
              rw [roEvalC_val, sBaseToRO, MvPolynomial.eval₂Hom_X', roEvalMap_X, roGenChar,
                hj_eq]; rfl
            change e (roEvalC n hn _) = _
            rw [hval, map_mul, he_U j.castSucc, he_V j.castSucc, sBaseToUV_X_inr]
            unfold uvU uvV
            have hjlt : (j.castSucc : Fin (m + 1)).1 < m := j.2
            rw [dif_pos hjlt, dif_pos hjlt]; rfl
  have hev_roB : ∀ g ∈ syzGens (Finset.univ : Finset (Fin (m + 1))),
      ev (roB n m hk g) = uvB m g := by
    intro g hg
    rcases (Finset.mem_filter.mp hg).2 with rfl | hg2
    · have h1 : roB n m hk ∅ = 1 := by simp [roB]
      rw [h1, map_one]; simp [uvB]
    · have hg0 : g ≠ ∅ := ne_empty_of_card_pos' (by omega)
      have hval : roEvalC n hn (roB n m hk g) =
          (∏ i ∈ g, ⟨pairU n (i.cast hk), pairU_mem_complex n _⟩) +
          (∏ i ∈ g, ⟨pairV n (i.cast hk), pairV_mem_complex n _⟩) := by
        apply Subtype.ext
        simp only [roEvalC_val, roB, hg2, ↓reduceDIte, roEvalMap_X, roGenChar, castFinset,
          Finset.prod_map, Function.Embedding.coeFn_mk, Subring.coe_add,
          SubmonoidClass.coe_finsetProd]
      change e (roEvalC n hn _) = _
      rw [hval, map_add, map_prod, map_prod]
      simp_rw [he_U, he_V]
      rw [uvB, if_neg hg0, uvUProd, uvVProd]
  let G := syzGens (Finset.univ : Finset (Fin (m + 1)))
  constructor
  · ext x
    constructor
    · rintro ⟨P, rfl⟩; exact roEvalMap_mem_real n hn P
    · intro hx
      have hf : uvConj m (e ⟨x, hx.1⟩) = e ⟨x, hx.1⟩ := by
        have h1 := he_conj ⟨x, hx.1⟩
        have h2 : (⟨conjInv n x, hx.2.symm ▸ hx.1⟩ : ComplexRepRing n) = ⟨x, hx.1⟩ :=
          Subtype.ext hx.2
        rw [h2] at h1; exact h1.symm
      obtain ⟨c, hc⟩ := uvRing_fixed_span m (e ⟨x, hx.1⟩) hf
      refine ⟨∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g, ?_⟩
      have heq : roEvalC n hn (∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g) = ⟨x, hx.1⟩ := by
        apply e.injective
        change ev (∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g) = _
        rw [map_sum, hc]
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [map_mul, hev_sBase, hev_roB g hg]
      exact congrArg Subtype.val heq
  · refine le_antisymm ?_ hsub_ker
    intro P hP
    rw [RingHom.mem_ker] at hP
    obtain ⟨c, hNF⟩ := ro_normal_form_odd n m hn_eq hk hm P
    let Q := ∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g
    have hQ0 : roEvalMap n Q = 0 := by
      have h1 : roEvalMap n (P - Q) = 0 := hsub_ker hNF
      rw [map_sub, hP, zero_sub, neg_eq_zero] at h1; exact h1
    have huv0 : (∑ g ∈ G, sBaseToUV m (c g) * uvB m g) = 0 := by
      have heQ0 : ev Q = 0 := by
        have : roEvalC n hn Q = 0 := Subtype.ext hQ0
        change e (roEvalC n hn Q) = 0
        rw [this, map_zero]
      rw [← heQ0]
      dsimp only [Q]; rw [map_sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [map_mul, hev_sBase, hev_roB g hg]
    obtain ⟨L, hL⟩ := uvRing_sBase_syzygy m c huv0
    have hQ_mem : Q ∈ Irel := by
      have hsum_rel : Q =
          ∑ I ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter (fun I => 3 ≤ I.card),
            sBaseToRO n m hk hm (L I) * roLinearRel n (castFinset hk I) := by
        have h1 : ∀ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g =
            ∑ I ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.filter (fun I => 3 ≤ I.card),
              sBaseToRO n m hk hm (L I) *
                (sBaseToRO n m hk hm ((syzRelVec I g : SBase m) * sBaseSProd m (I \ g)) *
                  roB n m hk g) := by
          intro g hg
          rw [hL g hg, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [mul_assoc, map_mul, mul_assoc]
        rw [show Q = ∑ g ∈ G, sBaseToRO n m hk hm (c g) * roB n m hk g from rfl,
          Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [← Finset.mul_sum, ← roLinearRel_eq_sum_roB n m hk hm I (Finset.mem_filter.mp hI).2]
      rw [hsum_rel]
      refine Irel.sum_mem fun I hI => Irel.mul_mem_left _ ?_
      have hcard : 3 ≤ (castFinset hk I).card := by
        rw [castFinset, Finset.card_map]; exact (Finset.mem_filter.mp hI).2
      exact Ideal.subset_span (Or.inl ⟨castFinset hk I, hcard, rfl⟩)
    have hP_eq : P = (P - Q) + Q := by ring
    rw [hP_eq]; exact Irel.add_mem hNF hQ_mem

private lemma roEvalMap_range_and_ker (n : ℕ) (hn : 1 ≤ n) :
    Set.range (roEvalMap n) = (RealRepRing n : Set (TorusRing n)) ∧
    RingHom.ker (roEvalMap n) = Ideal.span (RORelations n) := by
  by_cases he : n % 2 = 0
  · exact roEvalMap_range_and_ker_even n (n / 2 - 1) hn (by omega) he
  · exact roEvalMap_range_and_ker_odd n (n / 2) hn (by omega)

private lemma roPresentation_equiv (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : (MvPolynomial (ROGen n) ℤ ⧸ Ideal.span (RORelations n)) ≃+* RealRepRing n,
      ∀ P : MvPolynomial (ROGen n) ℤ,
        (e (Ideal.Quotient.mk _ P) : TorusRing n) = roEvalMap n P := by
  obtain ⟨hrange, hker⟩ := roEvalMap_range_and_ker n hn
  let f : MvPolynomial (ROGen n) ℤ →+* RealRepRing n :=
    (roEvalMap n).codRestrict (RealRepRing n) (roEvalMap_mem_real n hn)
  have hf_surj : Function.Surjective f := by
    intro ⟨x, hx⟩
    have hx' : x ∈ Set.range (roEvalMap n) := by rw [hrange]; exact hx
    obtain ⟨P, hP⟩ := hx'
    exact ⟨P, Subtype.ext hP⟩
  have hf_ker : RingHom.ker f = Ideal.span (RORelations n) := by
    rw [← hker]
    ext P
    simp [f, RingHom.mem_ker, Subtype.ext_iff]
  let e := (Ideal.quotEquivOfEq hf_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hf_surj)
  refine ⟨e, fun P => ?_⟩
  rfl

/-! ### Part 4: Algebraic Identities for `adChar n` -/

private lemma adChar_eq_one (n : ℕ) (h : n = 1) : adChar n = 1 := by
  subst h
  unfold adChar
  rw [conjInv_lambdaChar 1 1 (le_refl 1)]
  have h0 : lambdaChar 1 0 = 1 := by
    unfold lambdaChar; rw [Finset.powersetCard_zero, Finset.sum_singleton]; simp; rfl
  rw [Nat.sub_self, h0, mul_one, lambdaChar_mul_detInv 1]

private lemma adChar_eq_pz (n : ℕ) (he : n % 2 = 0) (h : n = 2) :
    adChar n = roGenChar n (.pz he) := by
  subst h
  unfold adChar roGenChar
  rw [conjInv_lambdaChar 2 1 (by omega)]
  norm_num
  ring

private lemma adChar_eq_p0 (n : ℕ) (h : 0 < (n + 1) / 2 - 1) :
    adChar n = roGenChar n (.p ⟨0, h⟩) := by
  have hn : 1 ≤ n := by omega
  unfold adChar roGenChar pairU pairV embedFin
  have hlt : (0 : ℕ) + 1 < (n + 1) / 2 := by omega
  simp only [hlt, ↓reduceIte, conjInv_lambdaChar n 1 hn]

private lemma real_lambda1_sq_identity (n : ℕ) :
    (lambdaChar n 1 + conjInv n (lambdaChar n 1)) ^ 2 =
      (lambdaChar n 1 ^ 2 + conjInv n (lambdaChar n 1 ^ 2)) + 2 * adChar n := by
  unfold adChar
  rw [map_pow]
  ring

end

end OMA.P_mo_426714

namespace OMA.P_mo_426714_D

open OMA.S_mo_426714
open scoped BigOperators Matrix

noncomputable section

private lemma star_diagonal {ι : Type*} [DecidableEq ι] (f : ι → ℂ) :
    star (Matrix.diagonal f) = Matrix.diagonal (fun i => star (f i)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.star_apply]
  · simp [h, Ne.symm h, Matrix.star_apply]

private lemma altMap_sum_apply {ι : Type*} {n r : ℕ} (s : Finset ι)
    (F : ι → AlternatingMap ℂ (Fin n → ℂ) ℂ (Fin r)) (v : Fin r → Fin n → ℂ) :
    (∑ i ∈ s, F i) v = ∑ i ∈ s, F i v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, AlternatingMap.add_apply, ih]

/-! ### Section D: Concrete Real Representations, Adjoint Trace, Decomposition & Irreducibility -/

private lemma evalTorus_single (n : ℕ) (z : Fin n → Circle) (w : Fin n → ℤ) (c : ℤ) :
    evalTorus n z (AddMonoidAlgebra.single w c) =
      (c : ℂ) * ∏ j : Fin n, ((z j ^ w j : Circle) : ℂ) := by
  change AddMonoidAlgebra.lift ℤ ℂ (Fin n → ℤ) (evalWeightHom n z)
    (AddMonoidAlgebra.single w c) = _
  rw [AddMonoidAlgebra.lift_apply', AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  simp only [eq_intCast, evalWeightHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]

private lemma evalTorus_conjInv (n : ℕ) (z : Fin n → Circle) (f : TorusRing n) :
    evalTorus n z (conjInv n f) = star (evalTorus n z f) := by
  induction f using AddMonoidAlgebra.induction_on with
  | of w =>
      change evalTorus n z (conjInv n (AddMonoidAlgebra.single w 1)) =
        star (evalTorus n z (AddMonoidAlgebra.single w 1))
      have hc : conjInv n (AddMonoidAlgebra.single w (1 : ℤ)) =
          AddMonoidAlgebra.single (-w) (1 : ℤ) := by
        simp [conjInv, negWeightHom]
      rw [hc, evalTorus_single, evalTorus_single, Int.cast_one, one_mul, one_mul, star_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Pi.neg_apply, zpow_neg, Circle.coe_inv_eq_conj, Complex.star_def]
  | add f g hf hg => simp [map_add, hf, hg]
  | smul r f hf =>
      change evalTorus n z (conjInv n ((r : ℤ) • f)) = star (evalTorus n z ((r : ℤ) • f))
      rw [map_zsmul, map_zsmul, map_zsmul, hf, star_zsmul]

private lemma evalTorus_lambdaChar (n r : ℕ) (z : Fin n → Circle) :
    evalTorus n z (lambdaChar n r) =
      ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)), ∏ j ∈ S, (z j : ℂ) := by
  unfold lambdaChar
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [evalTorus_single, Int.cast_one, one_mul]
  have h : (∏ j : Fin n, ((z j ^ (if j ∈ S then (1 : ℤ) else 0) : Circle) : ℂ)) =
      ∏ j : Fin n, if j ∈ S then (z j : ℂ) else 1 := by
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S <;> simp [hj]
  rw [h, Finset.prod_ite_mem, Finset.univ_inter]

private lemma evalTorus_lambdaDetInv (n : ℕ) (z : Fin n → Circle) :
    evalTorus n z (lambdaDetInv n) = ∏ j : Fin n, star (z j : ℂ) := by
  rw [lambdaDetInv, evalTorus_single, Int.cast_one, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_neg_one, Circle.coe_inv_eq_conj, Complex.star_def]

/-! #### Realification of a unitary matrix representation -/

private def realPiEquiv (ι : Type*) : (ι → ℂ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun v := Sum.elim (fun i => (v i).re) (fun i => (v i).im)
  invFun f i := ⟨f (Sum.inl i), f (Sum.inr i)⟩
  map_add' u v := by ext x; cases x <;> simp
  map_smul' r v := by ext x; cases x <;> simp
  left_inv v := by ext i <;> simp
  right_inv f := by ext x; cases x <;> simp

private def realifyRep {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup ι ℂ) :
    Representation ℝ (Matrix.unitaryGroup (Fin n) ℂ) (ι → ℂ) where
  toFun u := (Matrix.toLin' (φ u).1).restrictScalars ℝ
  map_one' := by
    apply LinearMap.ext; intro v; funext i
    change (Matrix.toLin' (φ 1).1 v) i = v i
    rw [map_one]
    simp
  map_mul' u v := by
    apply LinearMap.ext; intro x; funext i
    change (Matrix.toLin' (φ (u * v)).1 x) i = (Matrix.toLin' (φ u).1 (Matrix.toLin' (φ v).1 x)) i
    rw [map_mul]
    change (((φ u).1 * (φ v).1) *ᵥ x) i = ((φ u).1 *ᵥ ((φ v).1 *ᵥ x)) i
    rw [Matrix.mulVec_mulVec]

private lemma realifyRep_trace {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup ι ℂ)
    (u : Matrix.unitaryGroup (Fin n) ℂ) :
    ((LinearMap.trace ℝ (ι → ℂ) (realifyRep φ u) : ℝ) : ℂ) =
      Matrix.trace (φ u).1 + star (Matrix.trace (φ u).1) := by
  let b : Module.Basis (ι ⊕ ι) ℝ (ι → ℂ) := Module.Basis.ofEquivFun (realPiEquiv ι)
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  have hrepr_l : ∀ i : ι, b.repr (realifyRep φ u (b (Sum.inl i))) (Sum.inl i) =
      ((φ u).1 i i).re := by
    intro i
    simp only [b, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun, realifyRep,
      MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_restrictScalars]
    have hvec : (realPiEquiv ι).symm (Pi.single (Sum.inl i) (1 : ℝ)) = Pi.single i (1 : ℂ) := by
      funext j
      apply Complex.ext
      · by_cases h : j = i
        · subst h; simp [realPiEquiv]
        · simp [realPiEquiv, h]
      · by_cases h : j = i
        · subst h; simp [realPiEquiv]
        · simp [realPiEquiv, h]
    rw [hvec]
    simp [realPiEquiv, Matrix.toLin'_apply, Matrix.mulVec_single]
  have hrepr_r : ∀ i : ι, b.repr (realifyRep φ u (b (Sum.inr i))) (Sum.inr i) =
      ((φ u).1 i i).re := by
    intro i
    simp only [b, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun, realifyRep,
      MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_restrictScalars]
    have hvec : (realPiEquiv ι).symm (Pi.single (Sum.inr i) (1 : ℝ)) =
        Pi.single i (Complex.I : ℂ) := by
      funext j
      apply Complex.ext
      · by_cases h : j = i
        · subst h; simp [realPiEquiv]
        · simp [realPiEquiv, h]
      · by_cases h : j = i
        · subst h; simp [realPiEquiv]
        · simp [realPiEquiv, h]
    rw [hvec]
    simp [realPiEquiv, Matrix.toLin'_apply, Matrix.mulVec_single]
  simp_rw [hrepr_l, hrepr_r]
  push_cast
  rw [Matrix.trace, star_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply]
  rw [Complex.star_def, Complex.add_conj]
  push_cast
  ring

/-! #### Skew-Hermitian conjugation representation on `skewAdjoint (Matrix ι ι ℂ)` -/

private def skewConjEnd {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    skewAdjoint (Matrix ι ι ℂ) →ₗ[ℝ] skewAdjoint (Matrix ι ι ℂ) where
  toFun A := ⟨U.1 * A.1 * star U.1, skewAdjoint.conjugate A.2 U.1⟩
  map_add' A B := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' r A := Subtype.ext (by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])

private def skewConjRep {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup ι ℂ) :
    Representation ℝ (Matrix.unitaryGroup (Fin n) ℂ) (skewAdjoint (Matrix ι ι ℂ)) where
  toFun u := skewConjEnd (φ u)
  map_one' := by
    ext A i j
    change ((φ 1).1 * A.1 * star (φ 1).1) i j = A.1 i j
    rw [map_one]; simp
  map_mul' u v := by
    ext A i j
    change ((φ (u * v)).1 * A.1 * star (φ (u * v)).1) i j =
      ((φ u).1 * ((φ v).1 * A.1 * star (φ v).1) * star (φ u).1) i j
    rw [map_mul]
    simp only [Submonoid.coe_mul, star_mul, mul_assoc]

/-- Index type for an `ℝ`-basis of `skewAdjoint (Matrix (Fin d) (Fin d) ℂ)`. -/
private abbrev SkewIdx (d : ℕ) : Type :=
  Fin d ⊕ {p : Fin d × Fin d // p.1 < p.2} ⊕ {p : Fin d × Fin d // p.1 < p.2}

private def skewFinEquiv (d : ℕ) :
    skewAdjoint (Matrix (Fin d) (Fin d) ℂ) ≃ₗ[ℝ] (SkewIdx d → ℝ) where
  toFun A :=
    Sum.elim (fun i => (A.1 i i).im)
      (Sum.elim (fun p => (A.1 p.1.1 p.1.2).re) (fun p => (A.1 p.1.1 p.1.2).im))
  invFun f :=
    ⟨Matrix.of fun i j =>
      if hlt : i < j then
        ⟨f (Sum.inr (Sum.inl ⟨(i, j), hlt⟩)), f (Sum.inr (Sum.inr ⟨(i, j), hlt⟩))⟩
      else if hgt : j < i then
        ⟨-f (Sum.inr (Sum.inl ⟨(j, i), hgt⟩)), f (Sum.inr (Sum.inr ⟨(j, i), hgt⟩))⟩
      else
        ⟨0, f (Sum.inl i)⟩,
      by
        rw [skewAdjoint.mem_iff]
        ext i j
        apply Complex.ext
        · simp only [Matrix.star_apply, Matrix.neg_apply, Matrix.of_apply, Complex.star_def,
            Complex.conj_re, Complex.neg_re]
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · have hng : ¬ (j < i) := not_lt.mpr hlt.le
            simp [hlt, hng]
          · simp
          · have hnl : ¬ (i < j) := not_lt.mpr hgt.le
            simp [hgt, hnl]
        · simp only [Matrix.star_apply, Matrix.neg_apply, Matrix.of_apply, Complex.star_def,
            Complex.conj_im, Complex.neg_im]
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · have hng : ¬ (j < i) := not_lt.mpr hlt.le
            simp [hlt, hng]
          · simp
          · have hnl : ¬ (i < j) := not_lt.mpr hgt.le
            simp [hgt, hnl]⟩
  map_add' A B := by
    ext x
    rcases x with i | (p | p) <;> simp
  map_smul' r A := by
    ext x
    rcases x with i | (p | p) <;> simp
  left_inv A := by
    apply Subtype.ext
    ext i j
    apply Complex.ext
    · simp only [Matrix.of_apply]
      have hskew := skewAdjoint.mem_iff.mp A.2
      have hre : (A.1 j i).re = -(A.1 i j).re := by
        have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M i j).re) hskew
        simpa [Matrix.star_apply, Complex.star_def] using this
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt]
      · have h0 : (A.1 i i).re = 0 := by linarith
        simp [h0]
      · have hnl : ¬ (i < j) := not_lt.mpr hgt.le
        have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M j i).re) hskew
        simp only [Matrix.star_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_re,
          Complex.neg_re] at this
        simp [hnl, hgt, this]
    · simp only [Matrix.of_apply]
      have hskew := skewAdjoint.mem_iff.mp A.2
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt]
      · simp
      · have hnl : ¬ (i < j) := not_lt.mpr hgt.le
        have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (M j i).im) hskew
        simp only [Matrix.star_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_im,
          Complex.neg_im, neg_inj] at this
        simp [hnl, hgt, this]
  right_inv f := by
    ext x
    rcases x with i | (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)
    · simp
    · simp [hij]
    · simp [hij]

private def skewEquivOfEquiv {ι : Type} [Fintype ι] [DecidableEq ι] :
    skewAdjoint (Matrix ι ι ℂ) ≃ₗ[ℝ] (SkewIdx (Fintype.card ι) → ℝ) :=
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let reidx : skewAdjoint (Matrix ι ι ℂ) ≃ₗ[ℝ]
      skewAdjoint (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) :=
    { toFun := fun A => ⟨A.1.submatrix e.symm e.symm, by
        rw [skewAdjoint.mem_iff]
        ext i j
        have h := congrArg (fun M : Matrix ι ι ℂ => M (e.symm i) (e.symm j))
          (skewAdjoint.mem_iff.mp A.2)
        simpa [Matrix.star_apply] using h⟩
      invFun := fun B => ⟨B.1.submatrix e e, by
        rw [skewAdjoint.mem_iff]
        ext i j
        have h := congrArg (fun M : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ =>
            M (e i) (e j)) (skewAdjoint.mem_iff.mp B.2)
        simpa [Matrix.star_apply] using h⟩
      map_add' := fun _ _ => Subtype.ext (by ext i j; simp)
      map_smul' := fun _ _ => Subtype.ext (by ext i j; simp)
      left_inv := fun A => Subtype.ext (by ext i j; simp)
      right_inv := fun B => Subtype.ext (by ext i j; simp) }
  reidx.trans (skewFinEquiv (Fintype.card ι))

private lemma skewAdjoint_finiteDimensional {ι : Type} [Fintype ι] [DecidableEq ι] :
    FiniteDimensional ℝ (skewAdjoint (Matrix ι ι ℂ)) :=
  Module.Finite.equiv (skewEquivOfEquiv (ι := ι)).symm

private lemma skewAdjoint_finrank_fin (n : ℕ) :
    Module.finrank ℝ (skewAdjoint (Matrix (Fin n) (Fin n) ℂ)) = n ^ 2 := by
  rw [(skewFinEquiv n).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one,
    Finset.card_univ, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
  have hpair : 2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} + n = n * n := by
    have htotal : Fintype.card (Fin n × Fin n) = n * n := by simp
    let split : (Fin n × Fin n) ≃
        Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2} :=
      { toFun := fun p =>
          if hlt : p.1 < p.2 then Sum.inr (Sum.inl ⟨p, hlt⟩)
          else if hgt : p.2 < p.1 then Sum.inr (Sum.inr ⟨(p.2, p.1), hgt⟩)
          else Sum.inl p.1
        invFun := fun
          | Sum.inl i => (i, i)
          | Sum.inr (Sum.inl p) => p.1
          | Sum.inr (Sum.inr p) => (p.1.2, p.1.1)
        left_inv := fun ⟨i, j⟩ => by
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · simp [hlt]
          · simp
          · have hnl : ¬ (i < j) := not_lt.mpr hgt.le
            simp [hnl, hgt]
        right_inv := fun x => by
          rcases x with i | (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)
          · simp
          · simp [hij]
          · have hng : ¬ (j < i) := not_lt.mpr hij.le
            simp [hng, hij] }
    have hcard := Fintype.card_congr split
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at hcard
    omega
  have : n ^ 2 = n * n := sq n
  omega

private lemma skewConjEnd_diag_trace_fin {d : ℕ} (w : Fin d → Circle)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (hU : U.1 = Matrix.diagonal (fun i => (w i : ℂ))) :
    ((LinearMap.trace ℝ _ (skewConjEnd U) : ℝ) : ℂ) =
      (∑ i : Fin d, (w i : ℂ)) * star (∑ i : Fin d, (w i : ℂ)) := by
  let b : Module.Basis (SkewIdx d) ℝ (skewAdjoint (Matrix (Fin d) (Fin d) ℂ)) :=
    Module.Basis.ofEquivFun (skewFinEquiv d)
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  have hconj_entry : ∀ (A : skewAdjoint (Matrix (Fin d) (Fin d) ℂ)) (i j : Fin d),
      (skewConjEnd U A).1 i j = (w i : ℂ) * star (w j : ℂ) * A.1 i j := by
    intro A i j
    change (U.1 * A.1 * star U.1) i j = _
    rw [hU, star_diagonal]
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hdiag : ∀ i : Fin d, b.repr (skewConjEnd U (b (Sum.inl i))) (Sum.inl i) = 1 := by
    intro i
    simp only [b, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
    change ((skewConjEnd U ((skewFinEquiv d).symm (Pi.single (Sum.inl i) 1))).1 i i).im = 1
    rw [hconj_entry]
    have hww : (w i : ℂ) * star (w i : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
        Circle.coe_one]
    rw [hww, one_mul]
    simp [skewFinEquiv]
  have hre : ∀ p : {p : Fin d × Fin d // p.1 < p.2},
      b.repr (skewConjEnd U (b (Sum.inr (Sum.inl p)))) (Sum.inr (Sum.inl p)) =
        ((w p.1.1 : ℂ) * star (w p.1.2 : ℂ)).re := by
    rintro ⟨⟨i, j⟩, hij⟩
    simp only [b, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
    change ((skewConjEnd U ((skewFinEquiv d).symm
      (Pi.single (Sum.inr (Sum.inl ⟨(i, j), hij⟩)) 1))).1 i j).re = _
    rw [hconj_entry]
    have hA : (((skewFinEquiv d).symm (Pi.single (Sum.inr (Sum.inl ⟨(i, j), hij⟩)) 1)).1 i j) =
        1 := by
      apply Complex.ext <;> simp [skewFinEquiv, hij]
    rw [hA, mul_one]
  have him : ∀ p : {p : Fin d × Fin d // p.1 < p.2},
      b.repr (skewConjEnd U (b (Sum.inr (Sum.inr p)))) (Sum.inr (Sum.inr p)) =
        ((w p.1.1 : ℂ) * star (w p.1.2 : ℂ)).re := by
    rintro ⟨⟨i, j⟩, hij⟩
    simp only [b, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
    change ((skewConjEnd U ((skewFinEquiv d).symm
      (Pi.single (Sum.inr (Sum.inr ⟨(i, j), hij⟩)) 1))).1 i j).im = _
    rw [hconj_entry]
    have hA : (((skewFinEquiv d).symm (Pi.single (Sum.inr (Sum.inr ⟨(i, j), hij⟩)) 1)).1 i j) =
        Complex.I := by
      apply Complex.ext <;> simp [skewFinEquiv, hij]
    rw [hA]
    simp
  simp_rw [hdiag, hre, him]
  push_cast
  have hpair_sum :
      (∑ i : Fin d, (1 : ℂ)) +
      ((∑ p : {p : Fin d × Fin d // p.1 < p.2}, (((w p.1.1 : ℂ) * star (w p.1.2 : ℂ)).re : ℂ)) +
       (∑ p : {p : Fin d × Fin d // p.1 < p.2}, (((w p.1.1 : ℂ) * star (w p.1.2 : ℂ)).re : ℂ))) =
      ∑ p : Fin d × Fin d, (w p.1 : ℂ) * star (w p.2 : ℂ) := by
    rw [← Finset.sum_add_distrib]
    have h2re : ∀ p : {p : Fin d × Fin d // p.1 < p.2},
        ((((w p.1.1 : ℂ) * star (w p.1.2 : ℂ)).re : ℂ) +
          (((w p.1.1 : ℂ) * star (w p.1.2 : ℂ)).re : ℂ)) =
        (w p.1.1 : ℂ) * star (w p.1.2 : ℂ) + (w p.1.2 : ℂ) * star (w p.1.1 : ℂ) := by
      intro p
      have hconj := Complex.add_conj ((w p.1.1 : ℂ) * star (w p.1.2 : ℂ))
      have hstar : (starRingEnd ℂ) ((w p.1.1 : ℂ) * star (w p.1.2 : ℂ)) =
          (w p.1.2 : ℂ) * star (w p.1.1 : ℂ) := by
        change star ((w p.1.1 : ℂ) * star (w p.1.2 : ℂ)) = _
        rw [star_mul, star_star, mul_comm]
      rw [hstar, Complex.ofReal_mul, Complex.ofReal_ofNat] at hconj
      linear_combination hconj.symm
    simp_rw [h2re]
    have hdiag1 : ∀ i : Fin d, (1 : ℂ) = (w i : ℂ) * star (w i : ℂ) := by
      intro i
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
        Circle.coe_one]
    rw [show (∑ _ : Fin d, (1 : ℂ)) = ∑ i : Fin d, (w i : ℂ) * star (w i : ℂ) from
      Finset.sum_congr rfl fun i _ => hdiag1 i]
    let split : (Fin d × Fin d) ≃
        Fin d ⊕ {p : Fin d × Fin d // p.1 < p.2} ⊕ {p : Fin d × Fin d // p.1 < p.2} :=
      { toFun := fun p =>
          if hlt : p.1 < p.2 then Sum.inr (Sum.inl ⟨p, hlt⟩)
          else if hgt : p.2 < p.1 then Sum.inr (Sum.inr ⟨(p.2, p.1), hgt⟩)
          else Sum.inl p.1
        invFun := fun
          | Sum.inl i => (i, i)
          | Sum.inr (Sum.inl p) => p.1
          | Sum.inr (Sum.inr p) => (p.1.2, p.1.1)
        left_inv := fun ⟨i, j⟩ => by
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · simp [hlt]
          · simp
          · have hnl : ¬ (i < j) := not_lt.mpr hgt.le
            simp [hnl, hgt]
        right_inv := fun x => by
          rcases x with i | (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)
          · simp
          · simp [hij]
          · have hng : ¬ (j < i) := not_lt.mpr hij.le
            simp [hng, hij] }
    rw [← Equiv.sum_comp split.symm (fun p : Fin d × Fin d => (w p.1 : ℂ) * star (w p.2 : ℂ)),
      Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rfl
  rw [hpair_sum, Fintype.sum_prod_type, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

private lemma skewConjRep_diag_trace {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup ι ℂ)
    (u : Matrix.unitaryGroup (Fin n) ℂ) (w : ι → Circle)
    (hdiag : (φ u).1 = Matrix.diagonal (fun i => (w i : ℂ))) :
    ((LinearMap.trace ℝ _ (skewConjRep φ u) : ℝ) : ℂ) =
      (∑ i : ι, (w i : ℂ)) * star (∑ i : ι, (w i : ℂ)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let reidx : skewAdjoint (Matrix ι ι ℂ) ≃ₗ[ℝ]
      skewAdjoint (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) :=
    { toFun := fun A => ⟨A.1.submatrix e.symm e.symm, by
        rw [skewAdjoint.mem_iff]; ext i j
        have h := congrArg (fun M : Matrix ι ι ℂ => M (e.symm i) (e.symm j))
          (skewAdjoint.mem_iff.mp A.2)
        simpa [Matrix.star_apply] using h⟩
      invFun := fun B => ⟨B.1.submatrix e e, by
        rw [skewAdjoint.mem_iff]; ext i j
        have h := congrArg (fun M : Matrix _ _ ℂ => M (e i) (e j)) (skewAdjoint.mem_iff.mp B.2)
        simpa [Matrix.star_apply] using h⟩
      map_add' := fun _ _ => Subtype.ext (by ext i j; simp)
      map_smul' := fun _ _ => Subtype.ext (by ext i j; simp)
      left_inv := fun A => Subtype.ext (by ext i j; simp)
      right_inv := fun B => Subtype.ext (by ext i j; simp) }
  let Ufin : Matrix.unitaryGroup (Fin (Fintype.card ι)) ℂ :=
    ⟨Matrix.diagonal (fun i => (w (e.symm i) : ℂ)), by
      rw [Matrix.mem_unitaryGroup_iff, star_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
          Circle.coe_one]
      · simp [hij]⟩
  have hconj : reidx.conj (skewConjRep φ u) = skewConjEnd Ufin := by
    ext B i j
    change ((φ u).1 * B.1.submatrix e e * star (φ u).1) (e.symm i) (e.symm j) =
      (Ufin.1 * B.1 * star Ufin.1) i j
    rw [hdiag, star_diagonal]
    simp [Ufin, star_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have htr : LinearMap.trace ℝ _ (skewConjRep φ u) = LinearMap.trace ℝ _ (skewConjEnd Ufin) := by
    rw [← hconj, LinearMap.trace_conj']
  rw [htr, skewConjEnd_diag_trace_fin (w ∘ e.symm) Ufin rfl]
  simp only [Function.comp_apply, Equiv.sum_comp e.symm (fun i => (w i : ℂ))]

/-! #### Unitary exterior power representations `extPowUnitary n r` -/

private abbrev ExtIdx (n r : ℕ) : Type := {S : Finset (Fin n) // S.card = r}

private def extProj {n r : ℕ} (S : ExtIdx n r) : (Fin n → ℂ) →ₗ[ℂ] (Fin r → ℂ) where
  toFun v b := v (S.1.orderEmbOfFin S.2 b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def altDet {n r : ℕ} (S : ExtIdx n r) : AlternatingMap ℂ (Fin n → ℂ) ℂ (Fin r) :=
  Matrix.detRowAlternating.compLinearMap (extProj S)

private lemma altDet_eval_basis {n r : ℕ} (S T : ExtIdx n r) :
    altDet S (fun a => Pi.single (T.1.orderEmbOfFin T.2 a) (1 : ℂ)) =
      if S = T then 1 else 0 := by
  change (Matrix.of fun a b =>
    (Pi.single (T.1.orderEmbOfFin T.2 a) (1 : ℂ) : Fin n → ℂ)
      (S.1.orderEmbOfFin S.2 b)).det = _
  by_cases hST : S = T
  · subst hST
    rw [if_pos rfl]
    have hM : (Matrix.of fun a b =>
        (Pi.single (S.1.orderEmbOfFin S.2 a) (1 : ℂ) : Fin n → ℂ)
          (S.1.orderEmbOfFin S.2 b)) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · have hne : S.1.orderEmbOfFin S.2 b ≠ S.1.orderEmbOfFin S.2 a := fun h =>
          hab ((S.1.orderEmbOfFin S.2).injective h).symm
        simp [hab, hne]
    rw [hM, Matrix.det_one]
  · rw [if_neg hST]
    have hnot : ¬ (T.1 ⊆ S.1) := fun hsub =>
      hST (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2])).symm)
    obtain ⟨x, hxT, hxS⟩ := Finset.not_subset.mp hnot
    have hx_range : x ∈ Set.range (T.1.orderEmbOfFin T.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hxT
    obtain ⟨a, ha⟩ := hx_range
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    have hne : S.1.orderEmbOfFin S.2 b ≠ T.1.orderEmbOfFin T.2 a := by
      rw [ha]
      intro heq
      exact hxS (heq ▸ Finset.orderEmbOfFin_mem S.1 S.2 b)
    simp [hne]

private lemma altDet_eval_fun {n r : ℕ} (u : Fin r → Fin n)
    (f : AlternatingMap ℂ (Fin n → ℂ) ℂ (Fin r)) :
    f (fun a => Pi.single (u a) (1 : ℂ)) =
      ∑ T : ExtIdx n r, f (fun a => Pi.single (T.1.orderEmbOfFin T.2 a) (1 : ℂ)) *
        altDet T (fun a => Pi.single (u a) (1 : ℂ)) := by
  by_cases hinj : Function.Injective u
  · let Su : Finset (Fin n) := Finset.univ.image u
    have hcard : Su.card = r := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let Tu : ExtIdx n r := ⟨Su, hcard⟩
    have hmem : ∀ a : Fin r, u a ∈ Set.range (Tu.1.orderEmbOfFin Tu.2) := by
      intro a
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem u (Finset.mem_univ a)
    choose σFun hσFun using hmem
    have hσ_inj : Function.Injective σFun := by
      intro a b hab
      apply hinj
      rw [← hσFun a, ← hσFun b, hab]
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    have hu_eq : (fun a => (Pi.single (u a) (1 : ℂ) : Fin n → ℂ)) =
        (fun a => (Pi.single (Tu.1.orderEmbOfFin Tu.2 a) (1 : ℂ) : Fin n → ℂ)) ∘ σ := by
      ext a j
      change (Pi.single (u a) (1 : ℂ) : Fin n → ℂ) j =
        (Pi.single (Tu.1.orderEmbOfFin Tu.2 (σFun a)) (1 : ℂ) : Fin n → ℂ) j
      rw [hσFun a]
    rw [hu_eq, f.map_perm]
    simp_rw [AlternatingMap.map_perm, altDet_eval_basis]
    rw [Finset.sum_eq_single Tu]
    · simp [Units.smul_def, zsmul_eq_mul, mul_comm]
    · intro T _ hT; simp [hT]
    · intro h; exact absurd (Finset.mem_univ Tu) h
  · rw [Function.Injective] at hinj
    push_neg at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have hf0 : f (fun i => Pi.single (u i) (1 : ℂ)) = 0 :=
      f.map_eq_zero_of_eq _ (by simp [hab]) hne
    rw [hf0]
    symm
    refine Finset.sum_eq_zero fun T _ => ?_
    have ht0 : altDet T (fun i => Pi.single (u i) (1 : ℂ)) = 0 :=
      (altDet T).map_eq_zero_of_eq _ (by simp [hab]) hne
    rw [ht0, mul_zero]

private def extPowEquiv (n r : ℕ) :
    AlternatingMap ℂ (Fin n → ℂ) ℂ (Fin r) ≃ₗ[ℂ] (ExtIdx n r → ℂ) where
  toFun f S := f (fun a => Pi.single (S.1.orderEmbOfFin S.2 a) (1 : ℂ))
  invFun c := ∑ S : ExtIdx n r, c S • altDet S
  map_add' f g := by ext S; simp
  map_smul' a f := by ext S; simp
  left_inv f := by
    apply (Pi.basisFun ℂ (Fin n)).ext_alternating
    intro u _
    simp only [Pi.basisFun_apply]
    change (∑ S : ExtIdx n r,
      f (fun a => Pi.single (S.1.orderEmbOfFin S.2 a) (1 : ℂ)) • altDet S)
      (fun a => Pi.single (u a) (1 : ℂ)) = f (fun a => Pi.single (u a) (1 : ℂ))
    rw [altMap_sum_apply]
    simp only [AlternatingMap.smul_apply, smul_eq_mul]
    exact (altDet_eval_fun u f).symm
  right_inv c := by
    ext T
    change (∑ S : ExtIdx n r, c S • altDet S)
      (fun a => Pi.single (T.1.orderEmbOfFin T.2 a) (1 : ℂ)) = c T
    rw [altMap_sum_apply]
    simp only [AlternatingMap.smul_apply, smul_eq_mul, altDet_eval_basis]
    rw [Finset.sum_eq_single T]
    · simp
    · intro S _ hST; simp [hST]
    · intro h; exact absurd (Finset.mem_univ T) h

private def extPowBasis (n r : ℕ) :
    Module.Basis (ExtIdx n r) ℂ (AlternatingMap ℂ (Fin n → ℂ) ℂ (Fin r)) :=
  Module.Basis.ofEquivFun (extPowEquiv n r)

private def extPowRep (n r : ℕ) :
    Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ)
      (AlternatingMap ℂ (Fin n → ℂ) ℂ (Fin r)) where
  toFun u :=
    { toFun := fun f => f.compLinearMap (Matrix.toLin' u.1.transpose)
      map_add' := fun f g => by ext v; rfl
      map_smul' := fun c f => by ext v; rfl }
  map_one' := by
    ext f v
    change f (fun a => (1 : Matrix (Fin n) (Fin n) ℂ).transpose *ᵥ v a) = f v
    simp
  map_mul' u v := by
    ext f x
    change f (fun a => (u.1 * v.1).transpose *ᵥ x a) =
      f (fun a => v.1.transpose *ᵥ (u.1.transpose *ᵥ x a))
    simp [Matrix.transpose_mul, Matrix.mulVec_mulVec]

private lemma extPow_inner_invariant (n r : ℕ) (g : Matrix.unitaryGroup (Fin n) ℂ)
    (f h : AlternatingMap ℂ (Fin n → ℂ) ℂ (Fin r)) :
    (∑ u : Fin r → Fin n,
        star ((extPowRep n r g f) (fun a => Pi.single (u a) (1 : ℂ))) *
          (extPowRep n r g h) (fun a => Pi.single (u a) (1 : ℂ))) =
      ∑ u : Fin r → Fin n,
        star (f (fun a => Pi.single (u a) (1 : ℂ))) * h (fun a => Pi.single (u a) (1 : ℂ)) := by
  have hexpand : ∀ (F : AlternatingMap ℂ (Fin n → ℂ) ℂ (Fin r)) (u : Fin r → Fin n),
      (extPowRep n r g F) (fun a => Pi.single (u a) (1 : ℂ)) =
        ∑ w : Fin r → Fin n,
          (∏ a : Fin r, g.1 (u a) (w a)) * F (fun a => Pi.single (w a) (1 : ℂ)) := by
    intro F u
    change F (fun a => g.1.transpose *ᵥ Pi.single (u a) (1 : ℂ)) = _
    have hvec : ∀ a : Fin r,
        g.1.transpose *ᵥ Pi.single (u a) (1 : ℂ) =
          ∑ j : Fin n, g.1 (u a) j • (Pi.single j (1 : ℂ) : Fin n → ℂ) := by
      intro a
      ext k
      rw [Matrix.mulVec_single, Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hfun : (fun a => g.1.transpose *ᵥ Pi.single (u a) (1 : ℂ)) =
        (fun a => ∑ j : Fin n, g.1 (u a) j • (Pi.single j (1 : ℂ) : Fin n → ℂ)) :=
      funext hvec
    rw [hfun]
    change F.toMultilinearMap (fun a => ∑ j ∈ (Finset.univ : Finset (Fin n)),
      g.1 (u a) j • (Pi.single j (1 : ℂ) : Fin n → ℂ)) = _
    rw [F.toMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [F.toMultilinearMap.map_smul_univ]
    rfl
  simp_rw [hexpand, star_sum, star_mul, star_prod, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ w : Fin r → Fin n, ∑ u : Fin r → Fin n, ∑ w' : Fin r → Fin n,
        (star (f (fun a => Pi.single (w a) 1)) * ∏ a : Fin r, star (g.1 (u a) (w a))) *
          ((∏ a : Fin r, g.1 (u a) (w' a)) * h (fun a => Pi.single (w' a) 1)))
      = ∑ w : Fin r → Fin n, ∑ w' : Fin r → Fin n,
          star (f (fun a => Pi.single (w a) 1)) * h (fun a => Pi.single (w' a) 1) *
            ∑ u : Fin r → Fin n, ∏ a : Fin r, (star (g.1 (u a) (w a)) * g.1 (u a) (w' a)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.prod_mul_distrib]
        ring
    _ = ∑ w : Fin r → Fin n, ∑ w' : Fin r → Fin n,
          star (f (fun a => Pi.single (w a) 1)) * h (fun a => Pi.single (w' a) 1) *
            if w = w' then 1 else 0 := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
        congr 1
        rw [← Fintype.prod_sum (fun a j => star (g.1 j (w a)) * g.1 j (w' a))]
        have hunit : ∀ a : Fin r,
            (∑ j : Fin n, star (g.1 j (w a)) * g.1 j (w' a)) = if w a = w' a then 1 else 0 := by
          intro a
          have hgg := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M (w a) (w' a))
            (Matrix.mem_unitaryGroup_iff'.mp g.2)
          simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hgg
        simp_rw [hunit]
        by_cases hww : w = w'
        · subst hww; simp
        · rw [if_neg hww]
          have hex : ∃ a : Fin r, w a ≠ w' a := by
            by_contra hall; push_neg at hall; exact hww (funext hall)
          obtain ⟨a, ha⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)
    _ = ∑ w : Fin r → Fin n,
          star (f (fun a => Pi.single (w a) 1)) * h (fun a => Pi.single (w a) 1) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_eq_single w]
        · simp
        · intro w' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ w) h

private lemma extPow_basis_inner (n r : ℕ) (S T : ExtIdx n r) :
    (∑ u : Fin r → Fin n,
        star (altDet S (fun a => Pi.single (u a) (1 : ℂ))) *
          altDet T (fun a => Pi.single (u a) (1 : ℂ))) =
      if S = T then (Nat.factorial r : ℂ) else 0 := by
  have hterm : ∀ u : Fin r → Fin n,
      star (altDet S (fun a => Pi.single (u a) (1 : ℂ))) *
        altDet T (fun a => Pi.single (u a) (1 : ℂ)) =
        if Function.Injective u ∧ Finset.univ.image u = S.1 ∧ S = T then 1 else 0 := by
    intro u
    by_cases hinj : Function.Injective u
    · let Su : Finset (Fin n) := Finset.univ.image u
      have hcard : Su.card = r := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      let Tu : ExtIdx n r := ⟨Su, hcard⟩
      have hmem : ∀ a : Fin r, u a ∈ Set.range (Tu.1.orderEmbOfFin Tu.2) := by
        intro a; rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_image_of_mem u (Finset.mem_univ a)
      choose σFun hσFun using hmem
      have hσ_inj : Function.Injective σFun := fun a b hab =>
        hinj (by rw [← hσFun a, ← hσFun b, hab])
      let σ : Equiv.Perm (Fin r) :=
        Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
      have hu_eq : (fun a => (Pi.single (u a) (1 : ℂ) : Fin n → ℂ)) =
          (fun a => (Pi.single (Tu.1.orderEmbOfFin Tu.2 a) (1 : ℂ) : Fin n → ℂ)) ∘ σ := by
        ext a j
        change (Pi.single (u a) (1 : ℂ) : Fin n → ℂ) j =
          (Pi.single (Tu.1.orderEmbOfFin Tu.2 (σFun a)) (1 : ℂ) : Fin n → ℂ) j
        rw [hσFun a]
      rw [hu_eq, (altDet S).map_perm, (altDet T).map_perm, altDet_eval_basis, altDet_eval_basis]
      by_cases hS : S = Tu
      · by_cases hT : T = Tu
        · have hST : S = T := hS.trans hT.symm
          have himg : Finset.univ.image u = S.1 := (congrArg Subtype.val hS).symm
          simp only [hS, hT, ↓reduceIte, hinj, himg, hST, and_self]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
        · have hTuT : Tu ≠ T := Ne.symm hT
          simp only [hS, hT, ↓reduceIte, hTuT, and_false, mul_zero, smul_zero]
      · have himg : Finset.univ.image u ≠ S.1 := fun h => hS (Subtype.ext h.symm)
        simp [hS, himg]
    · rw [Function.Injective] at hinj
      push_neg at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj
      have h0 : altDet S (fun i => Pi.single (u i) (1 : ℂ)) = 0 :=
        (altDet S).map_eq_zero_of_eq _ (by simp [hab]) hne
      have hni : ¬ Function.Injective u := fun h => hne (h hab)
      simp only [h0, star_zero, zero_mul, hni, false_and, ↓reduceIte]
  simp_rw [hterm]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte, and_true]
    rw [Finset.sum_boole]
    have hcount : (Finset.univ.filter fun u : Fin r → Fin n =>
        Function.Injective u ∧ Finset.univ.image u = S.1).card = Nat.factorial r := by
      have hbij : (Finset.univ : Finset (Equiv.Perm (Fin r))).card =
          (Finset.univ.filter fun u : Fin r → Fin n =>
            Function.Injective u ∧ Finset.univ.image u = S.1).card := by
        refine Finset.card_nbij (fun σ : Equiv.Perm (Fin r) =>
            fun a : Fin r => S.1.orderEmbOfFin S.2 (σ a)) ?_ ?_ ?_
        · intro σ _
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (S.1.orderEmbOfFin S.2).injective.comp σ.injective, ?_⟩
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem S.1 S.2 (σ a)
          · intro hx
            have hmem : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by
              rw [Finset.range_orderEmbOfFin]; exact hx
            obtain ⟨b, rfl⟩ := hmem
            exact ⟨σ.symm b, by simp⟩
        · intro σ₁ _ σ₂ _ heq
          exact Equiv.ext fun a => (S.1.orderEmbOfFin S.2).injective (congrFun heq a)
        · intro u hu
          rw [Finset.mem_coe, Finset.mem_filter] at hu
          have hmem : ∀ a : Fin r, u a ∈ Set.range (S.1.orderEmbOfFin S.2) := by
            intro a
            rw [Finset.range_orderEmbOfFin, ← hu.2.2]
            exact Finset.mem_image_of_mem u (Finset.mem_univ a)
          choose σFun hσFun using hmem
          have hσ_inj : Function.Injective σFun := fun a b hab =>
            hu.2.1 (by rw [← hσFun a, ← hσFun b, hab])
          let σ : Equiv.Perm (Fin r) :=
            Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
          refine ⟨σ, Finset.mem_coe.mpr (Finset.mem_univ σ), ?_⟩
          funext a
          exact hσFun a
      rw [← hbij]
      simp [Fintype.card_perm]
    exact_mod_cast hcount
  · simp [hST]

private lemma extPowBasis_apply (n r : ℕ) (S : ExtIdx n r) :
    extPowBasis n r S = altDet S := by
  rw [extPowBasis, Module.Basis.coe_ofEquivFun]
  simp only [extPowEquiv, LinearEquiv.coe_symm_mk]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS; simp [hTS]
  · intro h; exact absurd (Finset.mem_univ S) h

private def extPowMatrix (n r : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix (ExtIdx n r) (ExtIdx n r) ℂ :=
  LinearMap.toMatrix (extPowBasis n r) (extPowBasis n r) (extPowRep n r u)

private lemma altDet_sum_inner (n r : ℕ) (M : Matrix (ExtIdx n r) (ExtIdx n r) ℂ)
    (S T : ExtIdx n r) :
    (∑ u : Fin r → Fin n,
      star ((∑ L : ExtIdx n r, M L S • altDet L) (fun a => Pi.single (u a) (1 : ℂ))) *
      (∑ K : ExtIdx n r, M K T • altDet K) (fun a => Pi.single (u a) (1 : ℂ))) =
    (Nat.factorial r : ℂ) * (star M * M) S T := by
  have h1 : ∀ u : Fin r → Fin n,
      star ((∑ L : ExtIdx n r, M L S • altDet L) (fun a => Pi.single (u a) (1 : ℂ))) *
      (∑ K : ExtIdx n r, M K T • altDet K) (fun a => Pi.single (u a) (1 : ℂ)) =
      ∑ L : ExtIdx n r, ∑ K : ExtIdx n r,
        star (M L S) * M K T *
          (star (altDet L (fun a => Pi.single (u a) (1 : ℂ))) *
            altDet K (fun a => Pi.single (u a) (1 : ℂ))) := by
    intro u
    rw [altMap_sum_apply, altMap_sum_apply, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    simp only [AlternatingMap.smul_apply, smul_eq_mul, star_mul]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : (∑ L : ExtIdx n r, ∑ u : Fin r → Fin n, ∑ K : ExtIdx n r,
      star (M L S) * M K T *
        (star (altDet L (fun a => Pi.single (u a) (1 : ℂ))) *
          altDet K (fun a => Pi.single (u a) (1 : ℂ)))) =
      ∑ L : ExtIdx n r, ∑ K : ExtIdx n r,
        star (M L S) * M K T *
          ∑ u : Fin r → Fin n,
            star (altDet L (fun a => Pi.single (u a) (1 : ℂ))) *
              altDet K (fun a => Pi.single (u a) (1 : ℂ)) := by
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← Finset.mul_sum]
  rw [h2]
  simp_rw [extPow_basis_inner]
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.sum_eq_single L]
  · simp [Matrix.star_apply]; ring
  · intro K _ hKL; simp [Ne.symm hKL]
  · intro h; exact absurd (Finset.mem_univ L) h

private lemma extPowMatrix_mem_unitary (n r : ℕ) (g : Matrix.unitaryGroup (Fin n) ℂ) :
    extPowMatrix n r g ∈ Matrix.unitaryGroup (ExtIdx n r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext S T
  let Mg := extPowMatrix n r g
  have hfact : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  apply mul_left_cancel₀ hfact
  have hexp : ∀ K : ExtIdx n r,
      extPowRep n r g (altDet K) = ∑ L : ExtIdx n r, Mg L K • altDet L := by
    intro K
    have := (extPowBasis n r).sum_repr (extPowRep n r g (extPowBasis n r K))
    rw [extPowBasis_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun L _ => ?_
    change ((extPowBasis n r).repr (extPowRep n r g (altDet K))) L • extPowBasis n r L =
      Mg L K • altDet L
    rw [extPowBasis_apply]
    simp only [Mg, extPowMatrix, LinearMap.toMatrix_apply, extPowBasis_apply]
  have hinv := extPow_inner_invariant n r g (altDet S) (altDet T)
  rw [extPow_basis_inner, hexp S, hexp T, altDet_sum_inner] at hinv
  change (Nat.factorial r : ℂ) * (star Mg * Mg) S T = (Nat.factorial r : ℂ) * (1 : Matrix _ _ ℂ) S T
  rw [hinv, Matrix.one_apply]
  by_cases hST : S = T <;> simp [hST]

private def extPowUnitary (n r : ℕ) :
    Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (ExtIdx n r) ℂ where
  toFun g := ⟨extPowMatrix n r g, extPowMatrix_mem_unitary n r g⟩
  map_one' := Subtype.ext (by simp [extPowMatrix, map_one])
  map_mul' g h := Subtype.ext (by simp [extPowMatrix, map_mul, LinearMap.toMatrix_mul])

private lemma extPowUnitary_diag (n r : ℕ) (z : Fin n → Circle)
    (u : Matrix.unitaryGroup (Fin n) ℂ) (hu : u.1 = Matrix.diagonal (fun j => (z j : ℂ))) :
    (extPowUnitary n r u).1 =
      Matrix.diagonal (fun S : ExtIdx n r => ((∏ j ∈ S.1, z j : Circle) : ℂ)) := by
  ext T S
  change extPowMatrix n r u T S = _
  rw [extPowMatrix, LinearMap.toMatrix_apply, extPowBasis_apply]
  have hact : extPowRep n r u (altDet S) =
      ((∏ j ∈ S.1, z j : Circle) : ℂ) • altDet S := by
    ext v
    change (Matrix.of fun a b =>
      (u.1.transpose *ᵥ v a) (S.1.orderEmbOfFin S.2 b)).det = _
    rw [hu, Matrix.diagonal_transpose]
    have hM : (Matrix.of fun a b =>
        (Matrix.diagonal (fun j => (z j : ℂ)) *ᵥ v a) (S.1.orderEmbOfFin S.2 b)) =
        (Matrix.of fun a b => v a (S.1.orderEmbOfFin S.2 b)) *
          Matrix.diagonal (fun b => (z (S.1.orderEmbOfFin S.2 b) : ℂ)) := by
      ext a b
      simp [Matrix.mulVec_diagonal, Matrix.mul_diagonal, mul_comm]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
    have hprod : (∏ b : Fin r, (z (S.1.orderEmbOfFin S.2 b) : ℂ)) =
        ((∏ j ∈ S.1, z j : Circle) : ℂ) := by
      rw [show ((∏ j ∈ S.1, z j : Circle) : ℂ) = Circle.coeHom (∏ j ∈ S.1, z j) from rfl,
        map_prod]
      refine Finset.prod_nbij (fun b : Fin r => S.1.orderEmbOfFin S.2 b) ?_ ?_ ?_ ?_
      · intro b _; exact Finset.orderEmbOfFin_mem S.1 S.2 b
      · intro b₁ _ b₂ _ h; exact (S.1.orderEmbOfFin S.2).injective h
      · intro j hj
        have hmem : j ∈ Set.range (S.1.orderEmbOfFin S.2) := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mp hj
        obtain ⟨b, hb⟩ := hmem
        exact ⟨b, Finset.mem_coe.mpr (Finset.mem_univ b), hb⟩
      · intro _ _; rfl
    rw [hprod, mul_comm]
    rfl
  rw [hact, map_smul, ← extPowBasis_apply, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply]
  by_cases hST : S = T
  · subst hST; simp
  · simp [hST, Ne.symm hST]

/-! #### Kronecker products of exterior power representations & Part 3 realization -/

private def kronUnitary {n : ℕ} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (φ₁ : Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup ι₁ ℂ)
    (φ₂ : Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup ι₂ ℂ) :
    Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (ι₁ × ι₂) ℂ where
  toFun g := ⟨Matrix.kroneckerMap (· * ·) (φ₁ g).1 (φ₂ g).1,
    Matrix.kronecker_mem_unitary (φ₁ g).2 (φ₂ g).2⟩
  map_one' := Subtype.ext (by
    simp only [map_one, Submonoid.coe_one]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, and_comm]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2])
  map_mul' g h := Subtype.ext (by
    simp only [map_mul, Submonoid.coe_mul, ← Matrix.mul_kronecker_mul])

private def prodExtIdx (n : ℕ) : List ℕ → Type
  | [] => PUnit
  | r :: L => ExtIdx n r × prodExtIdx n L

private instance prodExtIdx_fintype (n : ℕ) : ∀ L : List ℕ, Fintype (prodExtIdx n L)
  | [] => inferInstanceAs (Fintype PUnit)
  | r :: L => @instFintypeProd _ _ _ (prodExtIdx_fintype n L)

private instance prodExtIdx_decEq (n : ℕ) : ∀ L : List ℕ, DecidableEq (prodExtIdx n L)
  | [] => inferInstanceAs (DecidableEq PUnit)
  | r :: L => @instDecidableEqProd _ _ _ (prodExtIdx_decEq n L)

private def prodExtUnitary (n : ℕ) :
    ∀ L : List ℕ, Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (prodExtIdx n L) ℂ
  | [] => 1
  | r :: L =>
      letI := prodExtIdx_fintype n L
      letI := prodExtIdx_decEq n L
      kronUnitary (extPowUnitary n r) (prodExtUnitary n L)

private lemma prodExtUnitary_diag_trace (n : ℕ) (L : List ℕ) (z : Fin n → Circle)
    (u : Matrix.unitaryGroup (Fin n) ℂ) (hu : u.1 = Matrix.diagonal (fun j => (z j : ℂ))) :
    letI := prodExtIdx_fintype n L
    letI := prodExtIdx_decEq n L
    Matrix.trace (prodExtUnitary n L u).1 =
      (L.map fun r => evalTorus n z (lambdaChar n r)).prod := by
  induction L with
  | nil =>
      change Matrix.trace (1 : Matrix PUnit PUnit ℂ) = 1
      simp [Matrix.trace]
  | cons r L ih =>
      letI := prodExtIdx_fintype n L
      letI := prodExtIdx_decEq n L
      change Matrix.trace (Matrix.kroneckerMap (· * ·) (extPowUnitary n r u).1
        (prodExtUnitary n L u).1) = evalTorus n z (lambdaChar n r) * _
      rw [Matrix.trace_kronecker, ih]
      congr 1
      rw [extPowUnitary_diag n r z u hu, Matrix.trace_diagonal, evalTorus_lambdaChar]
      refine Finset.sum_nbij (fun S : ExtIdx n r => S.1) ?_ ?_ ?_ ?_
      · intro S _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩
      · intro S _ T _ h; exact Subtype.ext h
      · intro S hS
        rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
        exact ⟨⟨S, hS.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro S _
        exact map_prod Circle.coeHom z S.1

private lemma realize_realify_prod (n : ℕ) (L : List ℕ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V)
      (ρ : Representation ℝ (Matrix.unitaryGroup (Fin n) ℂ) V),
      ∀ (z : Fin n → Circle) (u : Matrix.unitaryGroup (Fin n) ℂ),
        u.1 = Matrix.diagonal (fun j => (z j : ℂ)) →
        ((LinearMap.trace ℝ V (ρ u) : ℝ) : ℂ) =
          evalTorus n z
            ((L.map fun r => lambdaChar n r).prod +
              conjInv n (L.map fun r => lambdaChar n r).prod) := by
  letI := prodExtIdx_fintype n L
  letI := prodExtIdx_decEq n L
  refine ⟨prodExtIdx n L → ℂ, inferInstance, inferInstance, inferInstance,
    realifyRep (prodExtUnitary n L), ?_⟩
  intro z u hu
  rw [realifyRep_trace, prodExtUnitary_diag_trace n L z u hu, map_add, evalTorus_conjInv,
    map_list_prod, List.map_map]
  rfl

private lemma realize_skew_ext (n r : ℕ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V)
      (ρ : Representation ℝ (Matrix.unitaryGroup (Fin n) ℂ) V),
      ∀ (z : Fin n → Circle) (u : Matrix.unitaryGroup (Fin n) ℂ),
        u.1 = Matrix.diagonal (fun j => (z j : ℂ)) →
        ((LinearMap.trace ℝ V (ρ u) : ℝ) : ℂ) =
          evalTorus n z (lambdaChar n r * conjInv n (lambdaChar n r)) := by
  haveI : FiniteDimensional ℝ (skewAdjoint (Matrix (ExtIdx n r) (ExtIdx n r) ℂ)) :=
    skewAdjoint_finiteDimensional
  refine ⟨skewAdjoint (Matrix (ExtIdx n r) (ExtIdx n r) ℂ), inferInstance, inferInstance,
    inferInstance, skewConjRep (extPowUnitary n r), ?_⟩
  intro z u hu
  rw [skewConjRep_diag_trace (extPowUnitary n r) u (fun S => ∏ j ∈ S.1, z j)
    (extPowUnitary_diag n r z u hu), map_mul, evalTorus_conjInv]
  have hsum : (∑ S : ExtIdx n r, ((∏ j ∈ S.1, z j : Circle) : ℂ)) =
      evalTorus n z (lambdaChar n r) := by
    rw [evalTorus_lambdaChar]
    refine Finset.sum_nbij (fun S : ExtIdx n r => S.1) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩
    · intro S _ T _ h; exact Subtype.ext h
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      exact ⟨⟨S, hS.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro S _; exact map_prod Circle.coeHom z S.1
  rw [hsum]

/-! #### Part 4 & Part 5: Adjoint representation character, decomposition, and irreducibility -/

private lemma adjointRep_diag_trace (n : ℕ) (z : Fin n → Circle)
    (u : Matrix.unitaryGroup (Fin n) ℂ) (hu : u.1 = Matrix.diagonal (fun j => (z j : ℂ))) :
    ((LinearMap.trace ℝ _ (adjointRep n u) : ℝ) : ℂ) = evalTorus n z (adChar n) := by
  have heq : adjointRep n u = skewConjEnd u := by
    ext A i j; rfl
  rw [heq, skewConjEnd_diag_trace_fin z u hu, adChar, map_mul, evalTorus_conjInv,
    evalTorus_lambdaChar]
  have h1 : (∑ S ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)), ∏ j ∈ S, (z j : ℂ)) =
      ∑ j : Fin n, (z j : ℂ) := by
    rw [Finset.powersetCard_one, Finset.sum_map]
    simp
  rw [h1]

private lemma centerSubrep_trivial (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ)
    (A : skewAdjoint (Matrix (Fin n) (Fin n) ℂ)) (hA : A ∈ centerSubrep n) :
    adjointRep n u A = A := by
  rw [centerSubrep, Submodule.mem_span_singleton] at hA
  obtain ⟨r, rfl⟩ := hA
  rw [map_smul]
  congr 1
  apply Subtype.ext
  change u.1 * (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * star u.1 =
    Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.mem_unitaryGroup_iff.mp u.2]

private lemma suSubrep_invariant (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ)
    (A : skewAdjoint (Matrix (Fin n) (Fin n) ℂ)) (hA : A ∈ suSubrep n) :
    adjointRep n u A ∈ suSubrep n := by
  change Matrix.trace (u.1 * A.1 * star u.1) = 0
  rw [Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp u.2, one_mul]
  exact hA

private lemma center_su_isCompl (n : ℕ) (hn : 1 ≤ n) :
    IsCompl (centerSubrep n) (suSubrep n) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hI0 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  rw [isCompl_iff]
  constructor
  · rw [Submodule.disjoint_def]
    intro A hAc hAs
    rw [centerSubrep, Submodule.mem_span_singleton] at hAc
    obtain ⟨r, rfl⟩ := hAc
    have htr : Matrix.trace ((r • centralElement n).1) = 0 := hAs
    change Matrix.trace ((r : ℂ) • (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) = 0 at htr
    rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul] at htr
    have hr0 : (r : ℂ) = 0 := by
      have h1 := mul_eq_zero.mp htr
      rcases h1 with hr | hIn
      · exact hr
      · exfalso; exact mul_ne_zero hI0 hn0 hIn
    have hr : r = 0 := Complex.ofReal_eq_zero.mp hr0
    rw [hr, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro A _
    rw [Submodule.mem_sup]
    have htr_re : (Matrix.trace A.1).re = 0 := by
      have hskew := skewAdjoint.mem_iff.mp A.2
      have hstar : star (Matrix.trace A.1) = -Matrix.trace A.1 := by
        rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, hskew, Matrix.trace_neg]
      have hre := congrArg Complex.re hstar
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
      linarith
    let r : ℝ := (Matrix.trace A.1).im / (n : ℝ)
    refine ⟨r • centralElement n, Submodule.smul_mem _ r
        (Submodule.subset_span (Set.mem_singleton _)),
      A - r • centralElement n, ?_, by abel⟩
    change Matrix.trace (A.1 - (r : ℂ) • (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul]
    apply Complex.ext
    · simp [htr_re]
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im, Complex.zero_im,
        r]
      have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hnr]
      ring

private lemma center_finrank (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (centerSubrep n) = 1 := by
  rw [centerSubrep]
  refine finrank_span_singleton ?_
  intro h0
  have h1 := congrArg (fun M : skewAdjoint (Matrix (Fin n) (Fin n) ℂ) =>
    M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) h0
  change (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 at h1
  simp at h1

private lemma su_finrank (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (suSubrep n) = n ^ 2 - 1 := by
  haveI : FiniteDimensional ℝ (skewAdjoint (Matrix (Fin n) (Fin n) ℂ)) :=
    skewAdjoint_finiteDimensional
  have hadd := Submodule.finrank_add_eq_of_isCompl (center_su_isCompl n hn)
  rw [center_finrank n hn, skewAdjoint_finrank_fin n] at hadd
  omega

/-! #### Irreducibility of `su(n)` over `ℝ` for `n ≥ 2` -/

/-- Unitary diagonal matrix with `c : Circle` at position `p` and `1` elsewhere. -/
private def diagSingleUnitary (n : ℕ) (p : Fin n) (c : Circle) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal (fun j => if j = p then (c : ℂ) else 1), by
    rw [Matrix.mem_unitaryGroup_iff, star_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hip : i = p
      · subst hip
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ↓reduceIte]
        rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
          Circle.coe_one]
      · simp [hip]
    · simp [hij]⟩

/-- Permutation matrix `P_σ ∈ U(n)` for `σ : Equiv.Perm (Fin n)`. -/
private def permUnitary (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j => if i = σ j then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : j ≠ σ (σ.symm i) := by simpa using Ne.symm hij
        simp [hij, hne, Ne.symm hij]
    · intro k _ hk
      have hne : i ≠ σ k := fun h => hk (by rw [h, σ.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Real `2 × 2` rotation by `π/4` in the `(p, q)` plane (`p ≠ q`), lying in `U(n)`. -/
private def rot45Unitary (n : ℕ) (p q : Fin n) (hpq : p ≠ q) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  ⟨Matrix.of fun i j =>
      if i = p ∧ j = p then s
      else if i = p ∧ j = q then -s
      else if i = q ∧ j = p then s
      else if i = q ∧ j = q then s
      else if i = j then 1 else 0, by
    have hs_star : star s = s := by simp [s]
    have hs2 : s * s = (1 / 2 : ℂ) := by
      simp only [s, ← Complex.ofReal_mul]
      have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
      rw [h2]; norm_num
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    by_cases hip : i = p
    · rw [hip]
      have hsum : (∑ k : Fin n,
          (if p = p ∧ k = p then s else if p = p ∧ k = q then -s
           else if p = q ∧ k = p then s else if p = q ∧ k = q then s
           else if p = k then 1 else 0) *
          star (if j = p ∧ k = p then s else if j = p ∧ k = q then -s
           else if j = q ∧ k = p then s else if j = q ∧ k = q then s
           else if j = k then 1 else 0)) =
          s * star (if j = p then s else if j = q then s else 0) +
          (-s) * star (if j = p then -s else if j = q then s else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
        have hrest : (∑ k ∈ (Finset.univ.erase p).erase q,
            (if p = p ∧ k = p then s else if p = p ∧ k = q then -s
             else if p = q ∧ k = p then s else if p = q ∧ k = q then s
             else if p = k then 1 else 0) *
            star (if j = p ∧ k = p then s else if j = p ∧ k = q then -s
             else if j = q ∧ k = p then s else if j = q ∧ k = q then s
             else if j = k then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkq : k ≠ q := (Finset.mem_erase.mp hk).1
          have hkp : k ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hkp, hkq, hkp.symm]
        rw [hrest, add_zero]
        by_cases hjp : j = p
        · rw [hjp]; simp [hpq, hpq.symm]
        · by_cases hjq : j = q
          · rw [hjq]; simp [hpq, hpq.symm]
          · simp [hpq, hpq.symm, hjp, hjq]
      rw [hsum]
      by_cases hjp : j = p
      · rw [hjp]; simp [hs_star, star_neg]; linear_combination 2 * hs2
      · by_cases hjq : j = q
        · rw [hjq]; simp [hpq, hpq.symm, hs_star, star_neg]
        · simp [hjp, hjq, Ne.symm hjp]
    · by_cases hiq : i = q
      · rw [hiq]
        have hsum : (∑ k : Fin n,
            (if q = p ∧ k = p then s else if q = p ∧ k = q then -s
             else if q = q ∧ k = p then s else if q = q ∧ k = q then s
             else if q = k then 1 else 0) *
            star (if j = p ∧ k = p then s else if j = p ∧ k = q then -s
             else if j = q ∧ k = p then s else if j = q ∧ k = q then s
             else if j = k then 1 else 0)) =
            s * star (if j = p then s else if j = q then s else 0) +
            s * star (if j = p then -s else if j = q then s else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
          have hrest : (∑ k ∈ (Finset.univ.erase p).erase q,
              (if q = p ∧ k = p then s else if q = p ∧ k = q then -s
               else if q = q ∧ k = p then s else if q = q ∧ k = q then s
               else if q = k then 1 else 0) *
              star (if j = p ∧ k = p then s else if j = p ∧ k = q then -s
               else if j = q ∧ k = p then s else if j = q ∧ k = q then s
               else if j = k then 1 else 0)) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkq : k ≠ q := (Finset.mem_erase.mp hk).1
            have hkp : k ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hkp, hkq, hkq.symm]
          rw [hrest, add_zero]
          by_cases hjp : j = p
          · rw [hjp]; simp [hpq, hpq.symm]
          · by_cases hjq : j = q
            · rw [hjq]; simp [hpq, hpq.symm]
            · simp [hpq, hpq.symm, hjp, hjq]
        rw [hsum]
        by_cases hjp : j = p
        · rw [hjp]; simp [hpq.symm, hs_star, star_neg]
        · by_cases hjq : j = q
          · rw [hjq]; simp [hpq.symm, hs_star]; linear_combination 2 * hs2
          · simp [hjp, hjq, Ne.symm hjq]
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp [hip, hiq]
          · simp [hip, hiq, hij, Ne.symm hij]
        · intro k _ hki
          simp [hip, hiq, Ne.symm hki]
        · intro h; exact absurd (Finset.mem_univ i) h⟩

/-- Basis root matrix `E_{pq} - E_{qp} ∈ u(n)` for `p ≠ q`. -/
private def rootRe (n : ℕ) (p q : Fin n) (hpq : p ≠ q) :
    skewAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
  ⟨Matrix.of fun i j => if i = p ∧ j = q then 1 else if i = q ∧ j = p then -1 else 0, by
    rw [skewAdjoint.mem_iff]
    ext i j
    simp only [Matrix.star_apply, Matrix.neg_apply, Matrix.of_apply]
    by_cases h1 : i = p ∧ j = q
    · have h2 : ¬ (i = q ∧ j = p) := fun h => hpq (h1.1.symm.trans h.1)
      have h3 : ¬ (j = p ∧ i = q) := fun h => hpq (h1.1.symm.trans h.2)
      simp [h1.1, h1.2, h2, h3, hpq, hpq.symm]
    · by_cases h2 : i = q ∧ j = p
      · have h3 : ¬ (j = q ∧ i = p) := fun h => hpq (h.2.symm.trans h2.1)
        simp [h2.1, h2.2, h1, h3, hpq, hpq.symm]
      · have h3 : ¬ (j = p ∧ i = q) := fun h => h2 ⟨h.2, h.1⟩
        have h4 : ¬ (j = q ∧ i = p) := fun h => h1 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4]⟩

/-- Basis root matrix `i (E_{pq} + E_{qp}) ∈ u(n)` for `p ≠ q`. -/
private def rootIm (n : ℕ) (p q : Fin n) (hpq : p ≠ q) :
    skewAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
  ⟨Matrix.of fun i j =>
      if i = p ∧ j = q then Complex.I else if i = q ∧ j = p then Complex.I else 0, by
    rw [skewAdjoint.mem_iff]
    ext i j
    simp only [Matrix.star_apply, Matrix.neg_apply, Matrix.of_apply]
    by_cases h1 : i = p ∧ j = q
    · have h2 : ¬ (i = q ∧ j = p) := fun h => hpq (h1.1.symm.trans h.1)
      simp [h1.1, h1.2, h2, hpq, hpq.symm, Complex.star_def]
    · by_cases h2 : i = q ∧ j = p
      · simp [h2.1, h2.2, h1, hpq, hpq.symm, Complex.star_def]
      · have h3 : ¬ (j = p ∧ i = q) := fun h => h2 ⟨h.2, h.1⟩
        have h4 : ¬ (j = q ∧ i = p) := fun h => h1 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4]⟩

/-- Diagonal traceless matrix `i (E_{pp} - E_{qq}) ∈ u(n)` for `p ≠ q`. -/
private def rootDiag (n : ℕ) (p q : Fin n) (hpq : p ≠ q) :
    skewAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
  ⟨Matrix.of fun i j =>
      if i = p ∧ j = p then Complex.I else if i = q ∧ j = q then -Complex.I else 0, by
    rw [skewAdjoint.mem_iff]
    ext i j
    simp only [Matrix.star_apply, Matrix.neg_apply, Matrix.of_apply]
    by_cases h1 : i = p ∧ j = p
    · have h2 : ¬ (i = q ∧ j = q) := fun h => hpq (h1.1.symm.trans h.1)
      simp [h1.1, h1.2, h2, hpq, Complex.star_def]
    · by_cases h2 : i = q ∧ j = q
      · simp [h2.1, h2.2, h1, hpq.symm, Complex.star_def]
      · have h3 : ¬ (j = p ∧ i = p) := fun h => h1 ⟨h.2, h.1⟩
        have h4 : ¬ (j = q ∧ i = q) := fun h => h2 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4]⟩

private lemma suSubrep_irreducible (n : ℕ) (hn : 2 ≤ n)
    (W : Submodule ℝ (skewAdjoint (Matrix (Fin n) (Fin n) ℂ)))
    (hWsub : W ≤ suSubrep n)
    (hWinv : ∀ (u : Matrix.unitaryGroup (Fin n) ℂ) (A : skewAdjoint (Matrix (Fin n) (Fin n) ℂ)),
      A ∈ W → adjointRep n u A ∈ W) :
    W = ⊥ ∨ W = suSubrep n := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    apply le_antisymm hWsub
    -- Step 1: Obtain nonzero A ∈ W, then B ∈ W with some off-diagonal B p q ≠ 0 (p ≠ q)!
    have hex_nz : ∃ A ∈ W, A ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hbot
      rw [Submodule.eq_bot_iff]
      exact hall
    obtain ⟨A0, hA0W, hA0ne⟩ := hex_nz
    have hdiag_conj_entry : ∀ (p : Fin n) (c : Circle)
        (M : skewAdjoint (Matrix (Fin n) (Fin n) ℂ)) (i j : Fin n),
        (adjointRep n (diagSingleUnitary n p c) M).1 i j =
          (if i = p then (c : ℂ) else 1) * star (if j = p then (c : ℂ) else 1) * M.1 i j := by
      intro p c M i j
      change ((diagSingleUnitary n p c).1 * M.1 * star (diagSingleUnitary n p c).1) i j = _
      simp only [diagSingleUnitary, star_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    have hex_offdiag : ∃ (B : skewAdjoint (Matrix (Fin n) (Fin n) ℂ)) (p q : Fin n),
        B ∈ W ∧ p ≠ q ∧ B.1 p q ≠ 0 := by
      by_cases hoff : ∃ p q : Fin n, p ≠ q ∧ A0.1 p q ≠ 0
      · obtain ⟨p, q, hpq, hne⟩ := hoff
        exact ⟨A0, p, q, hA0W, hpq, hne⟩
      · push_neg at hoff
        -- A0 is diagonal, nonzero, and traceless → ∃ p ≠ q with A0 p p ≠ A0 q q!
        have hex_diff : ∃ p q : Fin n, p ≠ q ∧ A0.1 p p ≠ A0.1 q q := by
          by_contra hall
          push_neg at hall
          have hconst : ∀ p q : Fin n, A0.1 p p = A0.1 q q := fun p q =>
            if h : p = q then h ▸ rfl else hall p q h
          have htr : Matrix.trace A0.1 = 0 := hWsub hA0W
          let p0 : Fin n := ⟨0, by omega⟩
          have htr_eq : Matrix.trace A0.1 = (n : ℂ) * A0.1 p0 p0 := by
            rw [Matrix.trace]
            have : ∀ j : Fin n, A0.1 j j = A0.1 p0 p0 := fun j => hconst j p0
            simp [this]
          rw [htr_eq] at htr
          have h0 : A0.1 p0 p0 = 0 :=
            (mul_eq_zero.mp htr).resolve_left (Nat.cast_ne_zero.mpr (by omega))
          apply hA0ne
          apply Subtype.ext
          ext i j
          by_cases hij : i = j
          · subst hij; rw [hconst i p0, h0]; rfl
          · exact hoff i j hij
        obtain ⟨p, q, hpq, hdiff⟩ := hex_diff
        let R := rot45Unitary n p q hpq
        refine ⟨adjointRep n R A0, p, q, hWinv R A0 hA0W, hpq, ?_⟩
        -- Compute (R * A0 * star R) p q = (A0 p p - A0 q q) / 2 ≠ 0!
        change (R.1 * A0.1 * star R.1) p q ≠ 0
        rw [Matrix.mul_apply]
        have hA0_diag : ∀ i j : Fin n, A0.1 i j = if i = j then A0.1 i i else 0 := by
          intro i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, hoff i j hij]
        let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
        have hs_star : star s = s := by simp [s]
        have hs2 : s * s = (1 / 2 : ℂ) := by
          simp only [s, ← Complex.ofReal_mul]
          have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
            rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
          rw [h2]; norm_num
        have hRA : ∀ k : Fin n, (R.1 * A0.1) p k =
            if k = p then s * A0.1 p p else if k = q then -s * A0.1 q q else 0 := by
          intro k
          rw [Matrix.mul_apply, Finset.sum_eq_single k]
          · simp only [R, rot45Unitary, Matrix.of_apply]
            by_cases hkp : k = p
            · subst hkp; simp [s]
            · by_cases hkq : k = q
              · subst hkq; simp [s, hkp]
              · simp [hkp, hkq, Ne.symm hkp]
          · intro l _ hlk; rw [hA0_diag l k, if_neg hlk, mul_zero]
          · intro h; exact absurd (Finset.mem_univ k) h
        simp_rw [hRA]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
        have hrest : (∑ x ∈ (Finset.univ.erase p).erase q,
            (if x = p then s * A0.1 p p else if x = q then -s * A0.1 q q else 0) *
              (star R.1) x q) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
          have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hxp, hxq]
        rw [hrest, add_zero]
        have hRp : (star R.1) p q = s := by
          simp [R, rot45Unitary, Matrix.star_apply, hpq, hpq.symm, s, hs_star]
        have hRq : (star R.1) q q = s := by
          simp [R, rot45Unitary, Matrix.star_apply, hpq, hpq.symm, s, hs_star]
        rw [if_pos rfl, if_neg hpq.symm, if_pos rfl, hRp, hRq]
        have hval : s * A0.1 p p * s + -s * A0.1 q q * s = (1 / 2 : ℂ) * (A0.1 p p - A0.1 q q) := by
          linear_combination (A0.1 p p - A0.1 q q) * hs2
        rw [hval]
        exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hdiff)
    -- Step 2: Isolate the (p, q) entry via sign-flip diagonal unitaries, then get rootRe & rootIm!
    obtain ⟨B, p0, q0, hBW, hpq0, hBpq⟩ := hex_offdiag
    let negOne : Circle := -1
    have hnegOne_coe : (negOne : ℂ) = -1 := rfl
    let B1 : skewAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
      B - adjointRep n (diagSingleUnitary n p0 negOne) B
    have hB1W : B1 ∈ W := W.sub_mem hBW (hWinv _ B hBW)
    let B2 : skewAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
      B1 - adjointRep n (diagSingleUnitary n q0 negOne) B1
    have hB2W : B2 ∈ W := W.sub_mem hB1W (hWinv _ B1 hB1W)
    have hB2_entry : ∀ i j : Fin n,
        B2.1 i j =
          if (i = p0 ∧ j = q0) ∨ (i = q0 ∧ j = p0) then 4 * B.1 i j else 0 := by
      intro i j
      change (B1.1 i j - (adjointRep n (diagSingleUnitary n q0 negOne) B1).1 i j) = _
      rw [hdiag_conj_entry q0 negOne B1 i j]
      change (B.1 i j - (adjointRep n (diagSingleUnitary n p0 negOne) B).1 i j) -
        (if i = q0 then (negOne : ℂ) else 1) * star (if j = q0 then (negOne : ℂ) else 1) *
          (B.1 i j - (adjointRep n (diagSingleUnitary n p0 negOne) B).1 i j) = _
      rw [hdiag_conj_entry p0 negOne B i j, hnegOne_coe]
      by_cases hip : i = p0 <;> by_cases hiq : i = q0 <;>
        by_cases hjp : j = p0 <;> by_cases hjq : j = q0
      all_goals
        try exact absurd (hip.symm.trans hiq) hpq0
        try exact absurd (hjp.symm.trans hjq) hpq0
      all_goals simp only [hip, hiq, hjp, hjq, hpq0, hpq0.symm, ↓reduceIte, and_true, true_and,
        and_false, false_and, or_true, true_or, or_false, star_neg, star_one]
      all_goals ring
    -- Conjugate B2 by diagSingleUnitary n p0 c to get BOTH rootRe n p0 q0 and rootIm n p0 q0 in W!
    let c0 : ℂ := B.1 p0 q0
    have hc0_ne : c0 ≠ 0 := hBpq
    have hnorm_pos : (0 : ℝ) < ‖c0‖ := norm_pos_iff.mpr hc0_ne
    have hroot_of_circle : ∀ c : Circle,
        (⟨Matrix.of fun i j =>
            if i = p0 ∧ j = q0 then (c : ℂ) * (4 * c0)
            else if i = q0 ∧ j = p0 then star (c : ℂ) * (4 * B.1 q0 p0) else 0, by
          have h := (adjointRep n (diagSingleUnitary n p0 c) B2).2
          have heq : (adjointRep n (diagSingleUnitary n p0 c) B2).1 =
              Matrix.of fun i j =>
                if i = p0 ∧ j = q0 then (c : ℂ) * (4 * c0)
                else if i = q0 ∧ j = p0 then star (c : ℂ) * (4 * B.1 q0 p0) else 0 := by
            ext i j
            rw [hdiag_conj_entry p0 c B2 i j, hB2_entry i j]
            simp only [Matrix.of_apply]
            by_cases h1 : i = p0 ∧ j = q0
            · have h2 : ¬ (i = q0 ∧ j = p0) := fun h => hpq0 (h1.1.symm.trans h.1)
              have hjp : j ≠ p0 := h1.2 ▸ hpq0.symm
              simp [h1.1, h1.2, hpq0, hpq0.symm, c0]; try ring
            · by_cases h2 : i = q0 ∧ j = p0
              · have hip : i ≠ p0 := h2.1 ▸ hpq0.symm
                simp [h2.1, h2.2, hpq0, hpq0.symm]; try ring
              · simp [h1, h2]
          exact heq ▸ h⟩ : skewAdjoint (Matrix (Fin n) (Fin n) ℂ)) ∈ W := by
      intro c
      have hmem := hWinv (diagSingleUnitary n p0 c) B2 hB2W
      convert hmem using 1
      symm
      apply Subtype.ext
      ext i j
      rw [hdiag_conj_entry p0 c B2 i j, hB2_entry i j]
      simp only [Matrix.of_apply]
      by_cases h1 : i = p0 ∧ j = q0
      · have h2 : ¬ (i = q0 ∧ j = p0) := fun h => hpq0 (h1.1.symm.trans h.1)
        have hjp : j ≠ p0 := h1.2 ▸ hpq0.symm
        simp [h1.1, h1.2, hpq0, hpq0.symm, c0]
      · by_cases h2 : i = q0 ∧ j = p0
        · have hip : i ≠ p0 := h2.1 ▸ hpq0.symm
          simp [h2.1, h2.2, hpq0, hpq0.symm]
        · simp [h1, h2]
    have hBqp : B.1 q0 p0 = -star c0 := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M q0 p0) (skewAdjoint.mem_iff.mp B.2)
      simp only [Matrix.star_apply, Matrix.neg_apply] at h
      have := congrArg Neg.neg h
      simpa [c0] using this.symm
    let phase1 : Circle :=
      ⟨star c0 / (‖c0‖ : ℂ), by
        change star c0 / (‖c0‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg c0), norm_star, div_self hnorm_pos.ne']⟩
    let phaseI : Circle :=
      ⟨Complex.I * (star c0 / (‖c0‖ : ℂ)), by
        change Complex.I * (star c0 / (‖c0‖ : ℂ)) ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_I, one_mul,
          norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c0), norm_star,
          div_self hnorm_pos.ne']⟩
    have hstar_mul_self : star c0 * c0 = ((‖c0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hrootRe0 : rootRe n p0 q0 hpq0 ∈ W := by
      have hmem := W.smul_mem ((4 * ‖c0‖)⁻¹ : ℝ) (hroot_of_circle phase1)
      convert hmem using 1
      symm
      apply Subtype.ext
      ext i j
      simp only [skewAdjoint.val_smul, Matrix.smul_apply, Matrix.of_apply, rootRe,
        Complex.real_smul]
      by_cases h1 : i = p0 ∧ j = q0
      · have h2 : ¬ (i = q0 ∧ j = p0) := fun h => hpq0 (h1.1.symm.trans h.1)
        simp only [h1, h2, ↓reduceIte, phase1, Subtype.coe_mk]
        have hnC : (‖c0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
        calc
          (((4 * ‖c0‖)⁻¹ : ℝ) : ℂ) * (star c0 / (‖c0‖ : ℂ) * (4 * c0))
            = (4 * (‖c0‖ : ℂ))⁻¹ * ((4 * (star c0 * c0)) / (‖c0‖ : ℂ)) := by
                push_cast; ring
          _ = (4 * (‖c0‖ : ℂ))⁻¹ * ((4 * ((‖c0‖ ^ 2 : ℝ) : ℂ)) / (‖c0‖ : ℂ)) := by
                rw [hstar_mul_self]
          _ = 1 := by push_cast; field_simp [hnC]
      · by_cases h2 : i = q0 ∧ j = p0
        · simp only [h2.1, h2.2, hpq0.symm, ↓reduceIte, and_true, false_and, phase1,
            Subtype.coe_mk, hBqp]
          have hnC : (‖c0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
          have hsp : star (star c0 / (‖c0‖ : ℂ)) = c0 / (‖c0‖ : ℂ) := by
            rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
          rw [hsp]
          calc
            (((4 * ‖c0‖)⁻¹ : ℝ) : ℂ) * (c0 / (‖c0‖ : ℂ) * (4 * -star c0))
              = -((4 * (‖c0‖ : ℂ))⁻¹ * ((4 * (star c0 * c0)) / (‖c0‖ : ℂ))) := by
                  push_cast; ring
            _ = -((4 * (‖c0‖ : ℂ))⁻¹ * ((4 * ((‖c0‖ ^ 2 : ℝ) : ℂ)) / (‖c0‖ : ℂ))) := by
                  rw [hstar_mul_self]
            _ = -1 := by push_cast; field_simp [hnC]
        · simp [h1, h2]
    have hrootIm0 : rootIm n p0 q0 hpq0 ∈ W := by
      have hmem := W.smul_mem ((4 * ‖c0‖)⁻¹ : ℝ) (hroot_of_circle phaseI)
      convert hmem using 1
      symm
      apply Subtype.ext
      ext i j
      simp only [skewAdjoint.val_smul, Matrix.smul_apply, Matrix.of_apply, rootIm,
        Complex.real_smul]
      by_cases h1 : i = p0 ∧ j = q0
      · have h2 : ¬ (i = q0 ∧ j = p0) := fun h => hpq0 (h1.1.symm.trans h.1)
        simp only [h1, h2, ↓reduceIte, phaseI, Subtype.coe_mk]
        have hnC : (‖c0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
        calc
          (((4 * ‖c0‖)⁻¹ : ℝ) : ℂ) * (Complex.I * (star c0 / (‖c0‖ : ℂ)) * (4 * c0))
            = Complex.I * ((4 * (‖c0‖ : ℂ))⁻¹ * ((4 * (star c0 * c0)) / (‖c0‖ : ℂ))) := by
                push_cast; ring
          _ = Complex.I * ((4 * (‖c0‖ : ℂ))⁻¹ * ((4 * ((‖c0‖ ^ 2 : ℝ) : ℂ)) / (‖c0‖ : ℂ))) := by
                rw [hstar_mul_self]
          _ = Complex.I := by push_cast; field_simp [hnC]
      · by_cases h2 : i = q0 ∧ j = p0
        · simp only [h2.1, h2.2, hpq0.symm, ↓reduceIte, and_true, false_and, phaseI,
            Subtype.coe_mk, hBqp]
          have hnC : (‖c0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
          have hsp : star (Complex.I * (star c0 / (‖c0‖ : ℂ))) =
              -Complex.I * (c0 / (‖c0‖ : ℂ)) := by
            rw [star_mul, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal,
              Complex.conj_I]
            ring
          rw [hsp]
          calc
            (((4 * ‖c0‖)⁻¹ : ℝ) : ℂ) * (-Complex.I * (c0 / (‖c0‖ : ℂ)) * (4 * -star c0))
              = Complex.I * ((4 * (‖c0‖ : ℂ))⁻¹ * ((4 * (star c0 * c0)) / (‖c0‖ : ℂ))) := by
                  push_cast; ring
            _ = Complex.I * ((4 * (‖c0‖ : ℂ))⁻¹ * ((4 * ((‖c0‖ ^ 2 : ℝ) : ℂ)) / (‖c0‖ : ℂ))) := by
                  rw [hstar_mul_self]
            _ = Complex.I := by push_cast; field_simp [hnC]
        · simp [h1, h2]
    -- Step 3: Conjugate by permutation matrices to get rootRe & rootIm for EVERY p ≠ q!
    have hperm_conj : ∀ (σ : Equiv.Perm (Fin n))
        (M : skewAdjoint (Matrix (Fin n) (Fin n) ℂ)) (i j : Fin n),
        (adjointRep n (permUnitary n σ) M).1 i j = M.1 (σ.symm i) (σ.symm j) := by
      intro σ M i j
      change ((permUnitary n σ).1 * M.1 * star (permUnitary n σ).1) i j = _
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
        · simp [permUnitary, Matrix.star_apply]
        · intro k _ hk
          have hne : i ≠ σ k := fun h => hk (by rw [h, σ.symm_apply_apply])
          simp [permUnitary, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l _ hl
        have hne : j ≠ σ l := fun h => hl (by rw [h, σ.symm_apply_apply])
        simp [permUnitary, Matrix.star_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpair_perm : ∀ (p q : Fin n), p ≠ q → ∃ σ : Equiv.Perm (Fin n), σ p0 = p ∧ σ q0 = q := by
      intro p q hpq
      by_cases h1 : p0 = p
      · subst h1
        refine ⟨Equiv.swap q0 q, ?_, Equiv.swap_apply_left q0 q⟩
        exact Equiv.swap_apply_of_ne_of_ne hpq0 hpq
      · by_cases h2 : q0 = p
        · subst h2
          let σ1 := Equiv.swap p0 q0
          let σ2 := Equiv.swap p0 q
          have hq_ne : q ≠ q0 := hpq.symm
          refine ⟨σ2 * σ1, ?_, ?_⟩
          · simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ1, σ2, Equiv.swap_apply_left]
            exact Equiv.swap_apply_of_ne_of_ne hpq0.symm hq_ne.symm
          · simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ1, σ2, Equiv.swap_apply_right,
              Equiv.swap_apply_left]
        · let σ1 := Equiv.swap p0 p
          let σ2 := Equiv.swap q0 q
          refine ⟨σ2 * σ1, ?_, ?_⟩
          · simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ1, σ2, Equiv.swap_apply_left]
            exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h2) hpq
          · simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ1, σ2]
            rw [Equiv.swap_apply_of_ne_of_ne hpq0.symm h2, Equiv.swap_apply_left]
    have hrootRe_all : ∀ (p q : Fin n) (hpq : p ≠ q), rootRe n p q hpq ∈ W := by
      intro p q hpq
      obtain ⟨σ, hσp, hσq⟩ := hpair_perm p q hpq
      have hmem := hWinv (permUnitary n σ) (rootRe n p0 q0 hpq0) hrootRe0
      have heq : adjointRep n (permUnitary n σ) (rootRe n p0 q0 hpq0) = rootRe n p q hpq := by
        apply Subtype.ext
        ext i j
        rw [hperm_conj]
        simp only [rootRe, Matrix.of_apply]
        have hi1 : σ.symm i = p0 ↔ i = p := by rw [Equiv.symm_apply_eq, hσp]
        have hi2 : σ.symm i = q0 ↔ i = q := by rw [Equiv.symm_apply_eq, hσq]
        have hj1 : σ.symm j = p0 ↔ j = p := by rw [Equiv.symm_apply_eq, hσp]
        have hj2 : σ.symm j = q0 ↔ j = q := by rw [Equiv.symm_apply_eq, hσq]
        simp [hi1, hi2, hj1, hj2]
      exact heq ▸ hmem
    have hrootIm_all : ∀ (p q : Fin n) (hpq : p ≠ q), rootIm n p q hpq ∈ W := by
      intro p q hpq
      obtain ⟨σ, hσp, hσq⟩ := hpair_perm p q hpq
      have hmem := hWinv (permUnitary n σ) (rootIm n p0 q0 hpq0) hrootIm0
      have heq : adjointRep n (permUnitary n σ) (rootIm n p0 q0 hpq0) = rootIm n p q hpq := by
        apply Subtype.ext
        ext i j
        rw [hperm_conj]
        simp only [rootIm, Matrix.of_apply]
        have hi1 : σ.symm i = p0 ↔ i = p := by rw [Equiv.symm_apply_eq, hσp]
        have hi2 : σ.symm i = q0 ↔ i = q := by rw [Equiv.symm_apply_eq, hσq]
        have hj1 : σ.symm j = p0 ↔ j = p := by rw [Equiv.symm_apply_eq, hσp]
        have hj2 : σ.symm j = q0 ↔ j = q := by rw [Equiv.symm_apply_eq, hσq]
        simp [hi1, hi2, hj1, hj2]
      exact heq ▸ hmem
    -- Step 4: Rotate rootIm n p q by rot45Unitary n p q to get -rootDiag n p q, hence rootDiag ∈ W!
    have hrootDiag_all : ∀ (p q : Fin n) (hpq : p ≠ q), rootDiag n p q hpq ∈ W := by
      intro p q hpq
      let R := rot45Unitary n p q hpq
      have hmem := W.neg_mem (hWinv R (rootIm n p q hpq) (hrootIm_all p q hpq))
      have heq : -(adjointRep n R (rootIm n p q hpq)) = rootDiag n p q hpq := by
        have hs_star : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          simp
        have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul]
          have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
            rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
          rw [h2]; norm_num
        apply Subtype.ext
        ext i j
        change -((R.1 * (rootIm n p q hpq).1 * star R.1) i j) = (rootDiag n p q hpq).1 i j
        have hRM : ∀ a b : Fin n, (R.1 * (rootIm n p q hpq).1) a b =
            if b = p then R.1 a q * Complex.I
            else if b = q then R.1 a p * Complex.I else 0 := by
          intro a b
          rw [Matrix.mul_apply]
          by_cases hbp : b = p
          · rw [hbp, if_pos rfl]
            rw [Finset.sum_eq_single q]
            · simp [rootIm, hpq, hpq.symm]
            · intro k _ hkq; simp [rootIm, hkq, hpq, hpq.symm]
            · intro h; exact absurd (Finset.mem_univ q) h
          · by_cases hbq : b = q
            · rw [hbq, if_neg hpq.symm, if_pos rfl]
              rw [Finset.sum_eq_single p]
              · simp [rootIm, hpq, hpq.symm]
              · intro k _ hkp; simp [rootIm, hkp, hpq, hpq.symm]
              · intro h; exact absurd (Finset.mem_univ p) h
            · rw [if_neg hbp, if_neg hbq]
              refine Finset.sum_eq_zero fun k _ => ?_
              simp [rootIm, hbp, hbq]
        rw [Matrix.mul_apply]
        simp_rw [hRM]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
        have hrest : (∑ x ∈ (Finset.univ.erase p).erase q,
            (if x = p then R.1 i q * Complex.I else if x = q then R.1 i p * Complex.I else 0) *
              (star R.1) x j) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
          have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hxp, hxq]
        rw [hrest, add_zero, if_pos rfl, if_neg hpq.symm, if_pos rfl]
        simp only [rootDiag, Matrix.of_apply]
        by_cases hip : i = p <;> by_cases hiq : i = q <;>
          by_cases hjp : j = p <;> by_cases hjq : j = q
        all_goals
          try exact absurd (hip.symm.trans hiq) hpq
          try exact absurd (hjp.symm.trans hjq) hpq
        all_goals
          simp only [R, rot45Unitary, Matrix.star_apply, Matrix.of_apply, hip, hiq, hjp, hjq,
            hpq, hpq.symm, hs_star, ↓reduceIte, and_true, and_false, star_neg, star_zero, star_one]
        all_goals
          try ring
          try (linear_combination -2 * Complex.I * hs2)
          try (linear_combination 2 * Complex.I * hs2)
      exact heq ▸ hmem
    -- Step 5: Every A ∈ suSubrep n is a real linear combination of rootRe, rootIm, and rootDiag!
    intro A hA
    let idx0 : Fin n := ⟨0, by omega⟩
    let S : skewAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
      (∑ j : Fin n, if h : j ≠ idx0 then (A.1 j j).im • rootDiag n j idx0 h else 0) +
      (∑ p : {x : Fin n × Fin n // x.1 < x.2},
        ((A.1 p.1.1 p.1.2).re • rootRe n p.1.1 p.1.2 (ne_of_lt p.2) +
         (A.1 p.1.1 p.1.2).im • rootIm n p.1.1 p.1.2 (ne_of_lt p.2)))
    have hSW : S ∈ W := by
      refine W.add_mem ?_ ?_
      · refine W.sum_mem fun j _ => ?_
        by_cases hj : j ≠ idx0
        · rw [dif_pos hj]; exact W.smul_mem _ (hrootDiag_all j idx0 hj)
        · rw [dif_neg hj]; exact W.zero_mem
      · refine W.sum_mem fun p _ => W.add_mem
          (W.smul_mem _ (hrootRe_all p.1.1 p.1.2 (ne_of_lt p.2)))
          (W.smul_mem _ (hrootIm_all p.1.1 p.1.2 (ne_of_lt p.2)))
    have hSA : S = A := by
      apply (skewFinEquiv n).injective
      ext x
      have hskew := skewAdjoint.mem_iff.mp A.2
      rcases x with i | (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)
      · -- Diagonal imaginary part at i
        change (S.1 i i).im = (A.1 i i).im
        have hdiag_S : S.1 i i =
            ∑ k : Fin n, if h : k ≠ idx0 then
              ((A.1 k k).im : ℂ) * (rootDiag n k idx0 h).1 i i else 0 := by
          simp only [S, AddSubgroup.coe_add, AddSubmonoidClass.coe_finset_sum, Matrix.add_apply,
            Matrix.sum_apply]
          have hoff0 : (∑ c : {x : Fin n × Fin n // x.1 < x.2},
              (((A.1 c.1.1 c.1.2).re • rootRe n c.1.1 c.1.2 (ne_of_lt c.2)).1 i i +
               ((A.1 c.1.1 c.1.2).im • rootIm n c.1.1 c.1.2 (ne_of_lt c.2)).1 i i)) = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            have hne : c.1.1 ≠ c.1.2 := ne_of_lt c.2
            simp only [skewAdjoint.val_smul, Matrix.smul_apply, rootRe, rootIm, Matrix.of_apply]
            by_cases h1 : i = c.1.1
            · subst h1; simp [hne]
            · simp [h1]
          rw [hoff0, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k ≠ idx0
          · simp [hk, skewAdjoint.val_smul, Complex.real_smul]
          · simp [hk]
        rw [hdiag_S, Complex.im_sum]
        by_cases hi0 : i = idx0
        · subst hi0
          have htr_im : (∑ k : Fin n, (A.1 k k).im) = 0 := by
            have htr : Matrix.trace A.1 = 0 := hA
            have := congrArg Complex.im htr
            simpa [Matrix.trace, Complex.im_sum] using this
          have hsum_neg : (∑ k : Fin n,
              (if h : k ≠ idx0 then ((A.1 k k).im : ℂ) * (rootDiag n k idx0 h).1 idx0 idx0
               else 0).im) =
              -(∑ k ∈ Finset.univ.erase idx0, (A.1 k k).im) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
            simp only [ne_eq, not_true_eq_false, ↓reduceDIte, Complex.zero_im, zero_add,
              ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkne : k ≠ idx0 := (Finset.mem_erase.mp hk).1
            simp [hkne, rootDiag, hkne.symm]
          rw [hsum_neg]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)] at htr_im
          linarith
        · rw [Finset.sum_eq_single i]
          · simp [hi0, rootDiag]
          · intro k _ hki
            by_cases hk : k ≠ idx0
            · simp [hk, rootDiag, hki.symm, hi0]
            · simp [hk]
          · intro h; exact absurd (Finset.mem_univ i) h
      · -- Off-diagonal real part at (i, j) with i < j
        change (S.1 i j).re = (A.1 i j).re
        have hne_ij : i ≠ j := ne_of_lt hij
        simp only [S, AddSubgroup.coe_add, AddSubmonoidClass.coe_finset_sum, Matrix.add_apply,
          Matrix.sum_apply, Complex.add_re, Complex.re_sum]
        have hd0 : (∑ k : Fin n, ((if h : k ≠ idx0 then
            (A.1 k k).im • rootDiag n k idx0 h else 0).1 i j).re) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k ≠ idx0
          · rw [dif_pos hk]
            have h1 : ¬ (i = k ∧ j = k) := fun h => hne_ij (h.1.trans h.2.symm)
            have h2 : ¬ (i = idx0 ∧ j = idx0) := fun h => hne_ij (h.1.trans h.2.symm)
            simp [skewAdjoint.val_smul, rootDiag, h1, h2]
          · rw [dif_neg hk]; simp
        rw [hd0, zero_add, Finset.sum_eq_single ⟨(i, j), hij⟩]
        · simp [skewAdjoint.val_smul, rootRe, rootIm, Complex.real_smul, hne_ij]
        · rintro ⟨⟨a, b⟩, hab⟩ _ hne
          have h1 : ¬ (i = a ∧ j = b) := fun h => hne (Subtype.ext (Prod.ext h.1.symm h.2.symm))
          have h2 : ¬ (i = b ∧ j = a) := fun h =>
            not_lt.mpr (le_refl i) (lt_trans hij (h.1 ▸ h.2 ▸ hab))
          simp [skewAdjoint.val_smul, rootRe, rootIm, h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- Off-diagonal imaginary part at (i, j) with i < j
        change (S.1 i j).im = (A.1 i j).im
        have hne_ij : i ≠ j := ne_of_lt hij
        simp only [S, AddSubgroup.coe_add, AddSubmonoidClass.coe_finset_sum, Matrix.add_apply,
          Matrix.sum_apply, Complex.add_im, Complex.im_sum]
        have hd0 : (∑ k : Fin n, ((if h : k ≠ idx0 then
            (A.1 k k).im • rootDiag n k idx0 h else 0).1 i j).im) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k ≠ idx0
          · rw [dif_pos hk]
            have h1 : ¬ (i = k ∧ j = k) := fun h => hne_ij (h.1.trans h.2.symm)
            have h2 : ¬ (i = idx0 ∧ j = idx0) := fun h => hne_ij (h.1.trans h.2.symm)
            simp [skewAdjoint.val_smul, rootDiag, h1, h2]
          · rw [dif_neg hk]; simp
        rw [hd0, zero_add, Finset.sum_eq_single ⟨(i, j), hij⟩]
        · simp [skewAdjoint.val_smul, rootRe, rootIm, Complex.real_smul]
        · rintro ⟨⟨a, b⟩, hab⟩ _ hne
          have h1 : ¬ (i = a ∧ j = b) := fun h => hne (Subtype.ext (Prod.ext h.1.symm h.2.symm))
          have h2 : ¬ (i = b ∧ j = a) := fun h =>
            not_lt.mpr (le_refl i) (lt_trans hij (h.1 ▸ h.2 ▸ hab))
          simp [skewAdjoint.val_smul, rootRe, rootIm, h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
    exact hSA ▸ hSW

end

end OMA.P_mo_426714_D

/-! ### Final Glue: Generator Realization and `OMA.solution` -/

namespace OMA.P_mo_426714_Glue

open OMA.S_mo_426714
open OMA.P_mo_426714
open OMA.P_mo_426714_D
open scoped BigOperators

noncomputable section

private def pairDeg (n : ℕ) (i : Fin ((n + 1) / 2)) : ℕ :=
  if i.1 + 1 < (n + 1) / 2 then i.1 + 1 else n

private lemma pairU_eq_lambdaChar (n : ℕ) (i : Fin ((n + 1) / 2)) :
    pairU n i = lambdaChar n (pairDeg n i) := by
  unfold pairU pairDeg
  split_ifs <;> rfl

private lemma realize_roGen (n : ℕ) (hn : 1 ≤ n) (g : ROGen n) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V)
      (ρ : Representation ℝ (Matrix.unitaryGroup (Fin n) ℂ) V),
      ∀ (z : Fin n → Circle) (u : Matrix.unitaryGroup (Fin n) ℂ),
        u.1 = Matrix.diagonal (fun j => (z j : ℂ)) →
        ((LinearMap.trace ℝ V (ρ u) : ℝ) : ℂ) = evalTorus n z (roGenChar n g) := by
  cases g with
  | s i =>
      obtain ⟨V, h1, h2, h3, ρ, htr⟩ := realize_realify_prod n [pairDeg n i]
      refine ⟨V, h1, h2, h3, ρ, fun z u hu => ?_⟩
      rw [htr z u hu]
      apply congrArg (evalTorus n z)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        ← pairU_eq_lambdaChar n i, conjInv_pairU n hn i, roGenChar]
  | p j =>
      obtain ⟨V, h1, h2, h3, ρ, htr⟩ := realize_skew_ext n (pairDeg n (embedFin n j))
      refine ⟨V, h1, h2, h3, ρ, fun z u hu => ?_⟩
      rw [htr z u hu]
      apply congrArg (evalTorus n z)
      rw [← pairU_eq_lambdaChar n (embedFin n j), conjInv_pairU n hn (embedFin n j)]
      rfl
  | w I =>
      let L : List ℕ := I.1.toList.map (pairDeg n)
      obtain ⟨V, h1, h2, h3, ρ, htr⟩ := realize_realify_prod n L
      refine ⟨V, h1, h2, h3, ρ, fun z u hu => ?_⟩
      rw [htr z u hu]
      apply congrArg (evalTorus n z)
      have hprod : (L.map fun r => lambdaChar n r).prod = ∏ i ∈ I.1, pairU n i := by
        dsimp only [L]
        rw [List.map_map]
        have hfun : ((fun r => lambdaChar n r) ∘ pairDeg n) = pairU n :=
          funext fun i => (pairU_eq_lambdaChar n i).symm
        rw [hfun]
        exact Finset.prod_map_toList I.1 (pairU n)
      have hconj : conjInv n (∏ i ∈ I.1, pairU n i) = ∏ i ∈ I.1, pairV n i := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun i _ => conjInv_pairU n hn i
      rw [hprod, hconj]
      rfl
  | pz he =>
      obtain ⟨V, h1, h2, h3, ρ, htr⟩ := realize_skew_ext n (n / 2)
      refine ⟨V, h1, h2, h3, ρ, fun z u hu => ?_⟩
      rw [htr z u hu]
      apply congrArg (evalTorus n z)
      have hsub : n - n / 2 = n / 2 := by omega
      rw [conjInv_lambdaChar n (n / 2) (by omega), hsub, roGenChar]
      ring
  | q he J =>
      let L : List ℕ := n / 2 :: J.toList.map fun j => pairDeg n (embedFin n j)
      obtain ⟨V, h1, h2, h3, ρ, htr⟩ := realize_realify_prod n L
      refine ⟨V, h1, h2, h3, ρ, fun z u hu => ?_⟩
      rw [htr z u hu]
      apply congrArg (evalTorus n z)
      have hprod : (L.map fun r => lambdaChar n r).prod =
          lambdaChar n (n / 2) * ∏ j ∈ J, pairU n (embedFin n j) := by
        dsimp only [L]
        rw [List.map_cons, List.prod_cons, List.map_map]
        apply congrArg (lambdaChar n (n / 2) * ·)
        have hfun : ((fun r => lambdaChar n r) ∘ fun j => pairDeg n (embedFin n j)) =
            fun j => pairU n (embedFin n j) :=
          funext fun j => (pairU_eq_lambdaChar n (embedFin n j)).symm
        rw [hfun]
        exact Finset.prod_map_toList J fun j => pairU n (embedFin n j)
      have hconj : conjInv n (lambdaChar n (n / 2) * ∏ j ∈ J, pairU n (embedFin n j)) =
          lambdaChar n (n / 2) * (lambdaDetInv n * ∏ j ∈ J, pairV n (embedFin n j)) := by
        have hsub : n - n / 2 = n / 2 := by omega
        rw [map_mul, conjInv_lambdaChar n (n / 2) (by omega), hsub, map_prod]
        have hV : (∏ j ∈ J, conjInv n (pairU n (embedFin n j))) =
            ∏ j ∈ J, pairV n (embedFin n j) :=
          Finset.prod_congr rfl fun j _ => conjInv_pairU n hn (embedFin n j)
        rw [hV]
        ring
      rw [hprod, hconj, roGenChar]
      ring

end

end OMA.P_mo_426714_Glue

theorem OMA.solution : type_of% @OMA.S_mo_426714.main := by
  intro n hn
  obtain ⟨hrange, hker⟩ := OMA.P_mo_426714.roEvalMap_range_and_ker n hn
  refine ⟨OMA.P_mo_426714.lambdaChar_mul_detInv n,
    OMA.P_mo_426714.conjInv_lambdaChar n,
    OMA.P_mo_426714.complexRepRing_equiv_loc n hn,
    hrange, hker,
    OMA.P_mo_426714.roPresentation_equiv n hn,
    OMA.P_mo_426714_Glue.realize_roGen n hn,
    OMA.P_mo_426714_D.adjointRep_diag_trace n,
    OMA.P_mo_426714.adChar_eq_one n,
    OMA.P_mo_426714.adChar_eq_pz n,
    OMA.P_mo_426714.adChar_eq_p0 n,
    OMA.P_mo_426714.real_lambda1_sq_identity n,
    OMA.P_mo_426714_D.centerSubrep_trivial n,
    OMA.P_mo_426714_D.suSubrep_invariant n,
    OMA.P_mo_426714_D.center_finrank n hn,
    OMA.P_mo_426714_D.su_finrank n hn,
    OMA.P_mo_426714_D.center_su_isCompl n hn,
    OMA.P_mo_426714_D.suSubrep_irreducible n⟩
