import OMAStatements.S_mo_7975

open OMA.S_mo_7975
open scoped TensorProduct BigOperators

universe u

private lemma exists_fin_sum {R M A : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing A] [Algebra R A] (e : M ⊗[R] A) :
    ∃ (n : ℕ) (m : Fin n → M) (a : Fin n → A), e = ∑ i, m i ⊗ₜ[R] a i := by
  induction e using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul x y => exact ⟨1, fun _ => x, fun _ => y, by simp⟩
  | add e₁ e₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨n₁, m₁, a₁, rfl⟩
    rcases ih₂ with ⟨n₂, m₂, a₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append m₁ m₂, Fin.append a₁ a₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_right]

private lemma finite_projective_of_squareZeroTest {R M A : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing A] [Algebra R A] (e : M ⊗[R] A) (hsq : SquareZeroTest e) :
    Module.Finite R M ∧ Module.Projective R M := by
  obtain ⟨n, m, a, rfl⟩ := exists_fin_sum e
  have hinj := (hsq R).1
  have hsurj := (hsq R).2
  obtain ⟨f₀, hf₀⟩ := hsurj 0
  have hf₀_zero : tensorPoint (∑ i, m i ⊗ₜ[R] a i) f₀ = 0 := by
    rw [hf₀]; simp [tangentPoint]
  let π : A →ₐ[R] R := (TrivSqZeroExt.fstHom R R R).comp f₀
  have h0_eq : (TrivSqZeroExt.inlAlgHom R R R).comp π = f₀ := by
    apply hinj
    have hcomp : tensorPoint (∑ i, m i ⊗ₜ[R] a i) ((TrivSqZeroExt.inlAlgHom R R R).comp π) =
        TensorProduct.map LinearMap.id
          ((TrivSqZeroExt.inlAlgHom R R R).comp (TrivSqZeroExt.fstHom R R R)).toLinearMap
          (tensorPoint (∑ i, m i ⊗ₜ[R] a i) f₀) := by
      simp [tensorPoint, π]
    rw [hcomp, hf₀_zero, map_zero]
  have hf0_snd : ∀ u : A, (f₀ u).snd = 0 := by
    intro u
    have := congrArg (fun ψ : A →ₐ[R] TrivSqZeroExt R R => (ψ u).snd) h0_eq
    simpa using this.symm
  have hfst : ∀ (f : A →ₐ[R] TrivSqZeroExt R R) (t : M ⊗[R] R),
      tensorPoint (∑ i, m i ⊗ₜ[R] a i) f = tangentPoint t →
      (TrivSqZeroExt.fstHom R R R).comp f = π := by
    intro f t hft
    let g : A →ₐ[R] TrivSqZeroExt R R :=
      (TrivSqZeroExt.inlAlgHom R R R).comp ((TrivSqZeroExt.fstHom R R R).comp f)
    have htg : tensorPoint (∑ i, m i ⊗ₜ[R] a i) g = 0 := by
      have hcomp : tensorPoint (∑ i, m i ⊗ₜ[R] a i) g =
          TensorProduct.map LinearMap.id
            ((TrivSqZeroExt.inlAlgHom R R R).comp (TrivSqZeroExt.fstHom R R R)).toLinearMap
            (tensorPoint (∑ i, m i ⊗ₜ[R] a i) f) := by
        simp [tensorPoint, g]
      rw [hcomp, hft]
      clear hft hcomp
      induction t using TensorProduct.induction_on with
      | zero => simp [tangentPoint]
      | tmul x r => simp [tangentPoint]
      | add t₁ t₂ ih₁ ih₂ => simp only [tangentPoint, map_add] at *; rw [ih₁, ih₂, add_zero]
    have hg0 : g = f₀ := hinj (htg.trans hf₀_zero.symm)
    ext x
    have := congrArg (fun φ : A →ₐ[R] TrivSqZeroExt R R => (φ x).fst) hg0
    simpa [g, π] using this
  let F : M → (A →ₐ[R] TrivSqZeroExt R R) := fun x => (hsurj (x ⊗ₜ[R] (1 : R))).choose
  have hF_spec : ∀ x : M, tensorPoint (∑ i, m i ⊗ₜ[R] a i) (F x) = tangentPoint (x ⊗ₜ[R] (1 : R)) :=
    fun x => (hsurj (x ⊗ₜ[R] (1 : R))).choose_spec
  have hF_fst : ∀ x : M, ∀ y : A, (F x y).fst = π y := by
    intro x y
    exact congrArg (fun φ : A →ₐ[R] R => φ y) (hfst (F x) (x ⊗ₜ[R] 1) (hF_spec x))
  have hF_add : ∀ x₁ x₂ : M, ∀ y : A, (F (x₁ + x₂) y).snd = (F x₁ y).snd + (F x₂ y).snd := by
    intro x₁ x₂ y
    let φ : A →ₐ[R] TrivSqZeroExt R R :=
      { toFun := fun u => TrivSqZeroExt.inl (π u) + TrivSqZeroExt.inr ((F x₁ u).snd + (F x₂ u).snd)
        map_one' := by
          apply TrivSqZeroExt.ext <;> simp
        map_mul' := fun u v => by
          have hm1 := congrArg TrivSqZeroExt.snd (map_mul (F x₁) u v)
          have hm2 := congrArg TrivSqZeroExt.snd (map_mul (F x₂) u v)
          have hop : ∀ a b : R, MulOpposite.op a • b = a * b := fun _ _ => rfl
          simp only [TrivSqZeroExt.snd_mul, hF_fst, smul_eq_mul, hop] at hm1 hm2
          apply TrivSqZeroExt.ext
          · simp
          · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
              TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, zero_add, hm1, hm2, smul_eq_mul, hop]
            ring
        map_zero' := by
          apply TrivSqZeroExt.ext <;> simp
        map_add' := fun u v => by
          apply TrivSqZeroExt.ext
          · simp
          · simp; ring
        commutes' := fun r => by
          apply TrivSqZeroExt.ext
          · simp [TrivSqZeroExt.algebraMap_eq_inl]
          · simp [TrivSqZeroExt.algebraMap_eq_inl] }
    have hφ : tensorPoint (∑ i, m i ⊗ₜ[R] a i) φ = tangentPoint ((x₁ + x₂) ⊗ₜ[R] (1 : R)) := by
      have hdecomp : ∀ u, φ u = F x₁ u + F x₂ u - f₀ u := by
        intro u
        apply TrivSqZeroExt.ext
        · simp [φ, hF_fst, π]
        · simp [φ, hf0_snd]
      simp only [tensorPoint, map_sum, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
        AlgHom.toLinearMap_apply, hdecomp, TensorProduct.tmul_sub, TensorProduct.tmul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ i, m i ⊗ₜ[R] F x₁ (a i) = tangentPoint (x₁ ⊗ₜ[R] (1 : R)) := by
        simpa [tensorPoint, map_sum] using hF_spec x₁
      have h2 : ∑ i, m i ⊗ₜ[R] F x₂ (a i) = tangentPoint (x₂ ⊗ₜ[R] (1 : R)) := by
        simpa [tensorPoint, map_sum] using hF_spec x₂
      have h0 : ∑ i, m i ⊗ₜ[R] f₀ (a i) = 0 := by
        simpa [tensorPoint, map_sum] using hf₀_zero
      rw [h1, h2, h0, sub_zero]
      simp [tangentPoint, TensorProduct.add_tmul]
    have hφ_eq : φ = F (x₁ + x₂) := hinj (hφ.trans (hF_spec (x₁ + x₂)).symm)
    have := congrArg (fun ψ : A →ₐ[R] TrivSqZeroExt R R => (ψ y).snd) hφ_eq
    simpa [φ] using this.symm
  have hF_smul : ∀ (r : R) (x : M) (y : A), (F (r • x) y).snd = r * (F x y).snd := by
    intro r x y
    let φ : A →ₐ[R] TrivSqZeroExt R R :=
      { toFun := fun u => TrivSqZeroExt.inl (π u) + TrivSqZeroExt.inr (r * (F x u).snd)
        map_one' := by
          apply TrivSqZeroExt.ext <;> simp
        map_mul' := fun u v => by
          have hm1 := congrArg TrivSqZeroExt.snd (map_mul (F x) u v)
          have hop : ∀ a b : R, MulOpposite.op a • b = a * b := fun _ _ => rfl
          simp only [TrivSqZeroExt.snd_mul, hF_fst, smul_eq_mul, hop] at hm1
          apply TrivSqZeroExt.ext
          · simp
          · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
              TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, zero_add, hm1, smul_eq_mul, hop]
            ring
        map_zero' := by
          apply TrivSqZeroExt.ext <;> simp
        map_add' := fun u v => by
          apply TrivSqZeroExt.ext
          · simp
          · simp; ring
        commutes' := fun c => by
          apply TrivSqZeroExt.ext
          · simp [TrivSqZeroExt.algebraMap_eq_inl]
          · simp [TrivSqZeroExt.algebraMap_eq_inl] }
    have hφ : tensorPoint (∑ i, m i ⊗ₜ[R] a i) φ = tangentPoint ((r • x) ⊗ₜ[R] (1 : R)) := by
      have hdecomp : ∀ u, φ u = r • F x u + (1 - r) • f₀ u := by
        intro u
        apply TrivSqZeroExt.ext
        · simp [φ, hF_fst, π]; ring
        · simp [φ, hf0_snd]
      simp only [tensorPoint, map_sum, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
        AlgHom.toLinearMap_apply, hdecomp, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
      have h1 : ∑ i, m i ⊗ₜ[R] F x (a i) = tangentPoint (x ⊗ₜ[R] (1 : R)) := by
        simpa [tensorPoint, map_sum] using hF_spec x
      have h0 : ∑ i, m i ⊗ₜ[R] f₀ (a i) = 0 := by
        simpa [tensorPoint, map_sum] using hf₀_zero
      rw [h1, h0, smul_zero, add_zero]
      simp [tangentPoint, TensorProduct.smul_tmul']
    have hφ_eq : φ = F (r • x) := hinj (hφ.trans (hF_spec (r • x)).symm)
    have := congrArg (fun ψ : A →ₐ[R] TrivSqZeroExt R R => (ψ y).snd) hφ_eq
    simpa [φ] using this.symm
  let g : M →ₗ[R] (Fin n → R) :=
    { toFun := fun x i => (F x (a i)).snd
      map_add' := fun x₁ x₂ => funext fun i => hF_add x₁ x₂ (a i)
      map_smul' := fun r x => funext fun i => hF_smul r x (a i) }
  let s : (Fin n → R) →ₗ[R] M :=
    { toFun := fun v => ∑ i, v i • m i
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [mul_smul, Finset.smul_sum] }
  have hsg : s.comp g = LinearMap.id := by
    ext x
    have h1 := congrArg ((TensorProduct.rid R M).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (TrivSqZeroExt.sndHom R R)) (hF_spec x)
    simp only [tensorPoint, tangentPoint, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_coe, id_eq, AlgHom.toLinearMap_apply, TrivSqZeroExt.sndHom_apply,
      TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.snd_inr, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, one_smul] at h1
    simpa [s, g] using h1
  refine ⟨Module.Finite.of_surjective s (fun x => ⟨g x, LinearMap.congr_fun hsg x⟩),
    Module.Projective.of_split g s hsg⟩

theorem OMA.solution : type_of% @OMA.S_mo_7975.main := by
  intro R M _ _ _
  refine ⟨⟨?_, ?_⟩, fun A _ _ e hsq => finite_projective_of_squareZeroTest e hsq⟩
  · rintro ⟨hfin, hproj⟩
    obtain ⟨s_fin, hs_fin⟩ := hfin
    let n : ℕ := s_fin.card
    let e_fin : Fin n ≃ s_fin := (Fintype.equivFinOfCardEq (Fintype.card_coe s_fin)).symm
    let s : (Fin n → R) →ₗ[R] M :=
      { toFun := fun v => ∑ i, v i • (e_fin i).1
        map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r v => by simp [mul_smul, Finset.smul_sum] }
    have hs_surj : Function.Surjective s := by
      intro x
      have hx : x ∈ Submodule.span R (s_fin : Set M) := by rw [hs_fin]; trivial
      rw [Finsupp.mem_span_iff_linearCombination] at hx
      rcases hx with ⟨c, rfl⟩
      refine ⟨fun i => c (e_fin i), ?_⟩
      simp only [s, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.linearCombination_apply]
      rw [Finsupp.sum_fintype]
      · exact Fintype.sum_equiv e_fin _ _ (fun i => rfl)
      · intro _; simp
    obtain ⟨g, hsg⟩ := Module.projective_lifting_property s LinearMap.id hs_surj
    let P : (Fin n → R) →ₗ[R] (Fin n → R) := g.comp s
    let mat : Fin n → Fin n → R := fun i j => P (Pi.single j 1) i
    let I : Ideal (MvPolynomial (Fin n) R) :=
      Ideal.span (Set.range fun i : Fin n =>
        MvPolynomial.X i - ∑ j, MvPolynomial.C (mat i j) * MvPolynomial.X j)
    let A := MvPolynomial (Fin n) R ⧸ I
    let mk : MvPolynomial (Fin n) R →ₐ[R] A := Ideal.Quotient.mkₐ R I
    let e : M ⊗[R] A := ∑ j, s (Pi.single j 1) ⊗ₜ[R] mk (MvPolynomial.X j)
    refine ⟨A, inferInstance, inferInstance, e, ?_⟩
    intro B _ _
    have hP_eval : ∀ v : Fin n → R, ∀ i : Fin n, P v i = ∑ j, mat i j * v j := by
      intro v i
      have hv : v = ∑ j, v j • Pi.single j (1 : R) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, mat, mul_comm]
    have hg_eq : ∀ x : M, ∀ i : Fin n, g x i = ∑ j, mat i j * g x j := by
      intro x i
      have hs_gx : s (g x) = x := LinearMap.congr_fun hsg x
      have hPg : P (g x) = g x := by
        change g (s (g x)) = g x
        rw [hs_gx]
      conv_lhs => rw [← hPg]
      exact hP_eval (g x) i
    let coordMap : Fin n → (M ⊗[R] B →ₗ[R] B) := fun i =>
      TensorProduct.lift
        { toFun := fun x =>
            { toFun := fun b => g x i • b
              map_add' := fun b₁ b₂ => smul_add _ _ _
              map_smul' := fun r b => smul_comm _ _ _ }
          map_add' := fun x₁ x₂ => LinearMap.ext fun b => by simp [add_smul]
          map_smul' := fun r x => LinearMap.ext fun b => by simp [mul_smul] }
    let inv : M ⊗[R] B → (A →ₐ[R] B) := fun t =>
      Ideal.Quotient.liftₐ I (MvPolynomial.aeval (fun i => coordMap i t)) (by
        intro p hp
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by simp [hx, hy])
          (fun r _ _ hx => by simp [hx]) hp
        rintro _ ⟨i, rfl⟩
        simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        rw [sub_eq_zero]
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x b =>
          simp only [coordMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]
          rw [← Finset.sum_smul]
          congr 1
          exact hg_eq x i
        | add t₁ t₂ ih₁ ih₂ =>
          simp only [map_add, smul_add, Finset.sum_add_distrib]
          rw [ih₁, ih₂])
    have hinv_X : ∀ (t : M ⊗[R] B) (j : Fin n), inv t (mk (MvPolynomial.X j)) = coordMap j t := by
      intro t j
      change Ideal.Quotient.lift I (MvPolynomial.aeval (fun i => coordMap i t)).toRingHom _
        (Ideal.Quotient.mk I (MvPolynomial.X j)) = coordMap j t
      rw [Ideal.Quotient.lift_mk]
      exact MvPolynomial.aeval_X _ _
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · intro f
      apply Ideal.Quotient.algHom_ext R
      apply MvPolynomial.algHom_ext
      intro i
      change inv (tensorPoint e f) (mk (MvPolynomial.X i)) = f (mk (MvPolynomial.X i))
      rw [hinv_X]
      simp only [tensorPoint, e, map_sum, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
        AlgHom.toLinearMap_apply, coordMap, TensorProduct.lift.tmul, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hrel : MvPolynomial.X i - ∑ j, MvPolynomial.C (mat i j) * MvPolynomial.X j ∈ I :=
        Ideal.subset_span ⟨i, rfl⟩
      have hzero : f (mk (MvPolynomial.X i - ∑ j, MvPolynomial.C (mat i j) * MvPolynomial.X j)) = 0 := by
        have : mk (MvPolynomial.X i - ∑ j, MvPolynomial.C (mat i j) * MvPolynomial.X j) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr hrel
        rw [this, map_zero]
      have hC : ∀ r : R, f (mk (MvPolynomial.C r)) = algebraMap R B r := fun r => by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      simp only [map_sub, map_sum, map_mul, hC, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul] at hzero
      have hfi : f (mk (MvPolynomial.X i)) = ∑ j, mat i j • f (mk (MvPolynomial.X j)) :=
        sub_eq_zero.mp hzero
      rw [hfi]
      rfl
    · intro t
      induction t using TensorProduct.induction_on with
      | zero =>
        simp only [tensorPoint, e, map_sum, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
          AlgHom.toLinearMap_apply, hinv_X, map_zero, TensorProduct.tmul_zero,
          Finset.sum_const_zero]
      | tmul x b =>
        simp only [tensorPoint, e, map_sum, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
          AlgHom.toLinearMap_apply, hinv_X, coordMap, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
        congr 1
        have hgx : g x = ∑ j, g x j • Pi.single j (1 : R) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        have hx : x = s (g x) := (LinearMap.congr_fun hsg x).symm
        conv_rhs => rw [hx, hgx, map_sum]
        simp only [map_smul]
      | add t₁ t₂ ih₁ ih₂ =>
        have hadd : ∀ j, inv (t₁ + t₂) (mk (MvPolynomial.X j)) =
            inv t₁ (mk (MvPolynomial.X j)) + inv t₂ (mk (MvPolynomial.X j)) := by
          intro j
          rw [hinv_X, hinv_X, hinv_X, map_add]
        simp only [tensorPoint, e, map_sum, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
          AlgHom.toLinearMap_apply, hadd, TensorProduct.tmul_add, Finset.sum_add_distrib]
        have htp : ∀ u, ∑ j, s (Pi.single j 1) ⊗ₜ[R] inv u (mk (MvPolynomial.X j)) = tensorPoint e (inv u) := fun u => by
          simp [tensorPoint, e, map_sum]
        rw [htp t₁, htp t₂, ih₁, ih₂]
  · rintro ⟨A, _, _, e, haff⟩
    apply finite_projective_of_squareZeroTest e
    intro X _ _
    have hbij := haff (TrivSqZeroExt R X)
    exact ⟨hbij.1, fun t => hbij.2 (tangentPoint t)⟩
