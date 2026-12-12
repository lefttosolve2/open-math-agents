import OMAStatements.S_mo_485558

namespace OMA.P_mo_485558

open scoped TensorProduct
open OMA.S_mo_485558

/-! ### Section 1: Part 1 — Affine / Scheme Redundancy and Diagonal Factorization -/

private theorem part1a_epi_monomorphism {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
    (ι : R →+* R') (hι : Function.Injective ι) (a b : A →+* R) :
    ι.comp a = ι.comp b ↔ a = b := by
  constructor
  · intro h
    ext x
    exact hι (RingHom.congr_fun h x)
  · rintro rfl
    rfl

private theorem part1b_valuative_unique_iff {R K S A : Type}
    [CommRing R] [Field K] [CommRing S] [CommRing A]
    (j : R →+* K) (f : S →+* A) :
    ringValuativeUnique j f ↔ ringValuativeUniqueUpToExt j f := by
  constructor
  · intro h a b hS hK
    refine ⟨R, inferInstance, RingHom.id R, Function.injective_id, ?_⟩
    rw [h a b hS hK]
  · intro h a b hS hK
    rcases h a b hS hK with ⟨R', _, ι, hι, heq⟩
    exact (part1a_epi_monomorphism ι hι a b).mp heq

private theorem part1c_diagonal_factor {S A R : Type}
    [CommRing S] [CommRing A] [CommRing R] [Algebra S A] [Algebra S R]
    (a b : A →ₐ[S] R) :
    ((∃ h : A →ₐ[S] R,
        h.comp (Algebra.TensorProduct.lmul' S) =
          Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _)) ↔ a = b) ∧
    (∀ h : A →ₐ[S] R,
      h.comp (Algebra.TensorProduct.lmul' S) =
        Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _) → h = a) := by
  have huniq : ∀ h : A →ₐ[S] R,
      h.comp (Algebra.TensorProduct.lmul' S) =
        Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _) → h = a := by
    intro h heq
    ext x
    have hx := AlgHom.congr_fun heq (x ⊗ₜ[S] (1 : A))
    simpa only [AlgHom.comp_apply, Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.lift_tmul, mul_one, map_one] using hx
  refine ⟨⟨?_, ?_⟩, huniq⟩
  · rintro ⟨h, heq⟩
    have hha : h = a := huniq h heq
    have hhb : h = b := by
      ext x
      have hx := AlgHom.congr_fun heq ((1 : A) ⊗ₜ[S] x)
      simpa only [AlgHom.comp_apply, Algebra.TensorProduct.lmul'_apply_tmul,
        Algebra.TensorProduct.lift_tmul, one_mul, map_one] using hx
    exact hha.symm.trans hhb
  · rintro rfl
    refine ⟨a, ?_⟩
    apply Algebra.TensorProduct.ext'
    intro x y
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.lift_tmul, map_mul]

/-! ### Section 2: Part 2 — Faithfully Flat Descent for Separated Isom-Sheaves -/

private theorem part2_descent {R R' K K' : Type}
    [CommRing R] [CommRing R'] [Algebra R R']
    [Field K] [Algebra R K]
    [Field K'] [Algebra R K'] [Algebra R' K'] [Algebra K K']
    [IsScalarTower R R' K'] [IsScalarTower R K K']
    (I : AlgebraFunctor.{0, 0} R)
    (hdesc : HasDescent I R')
    (hsep : IsGenericallySeparated I R' K K')
    (hKK' : Function.Injective (I.map (IsScalarTower.toAlgHom R K K')))
    (γ : I.obj K) :
    (∀ γ' : I.obj R',
      I.map (IsScalarTower.toAlgHom R R' K') γ' =
        I.map (IsScalarTower.toAlgHom R K K') γ →
      I.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')) γ' =
        I.map (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')) γ') ∧
    ((∃ γ' : I.obj R',
        I.map (IsScalarTower.toAlgHom R R' K') γ' =
          I.map (IsScalarTower.toAlgHom R K K') γ) ↔
      (∃ γ₀ : I.obj R, I.map (Algebra.ofId R K) γ₀ = γ)) ∧
    (∀ γ₀ γ₁ : I.obj R,
      I.map (Algebra.ofId R R') γ₀ = I.map (Algebra.ofId R R') γ₁ → γ₀ = γ₁) := by
  let sq := tensorSquareMap R R' K K'
  let iL := Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')
  let iR := Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')
  let jL := (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := K') (B := K')).restrictScalars R
  let jR := (Algebra.TensorProduct.includeRight (R := K) (A := K') (B := K')).restrictScalars R
  let fR'K' := IsScalarTower.toAlgHom R R' K'
  let fKK' := IsScalarTower.toAlgHom R K K'
  have hsqL : sq.comp iL = jL.comp fR'K' := by
    ext x
    simp only [sq, iL, jL, fR'K', tensorSquareMap, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul,
      AlgHom.coe_restrictScalars', map_one, mul_one]
  have hsqR : sq.comp iR = jR.comp fR'K' := by
    ext x
    simp only [sq, iR, jR, fR'K', tensorSquareMap, AlgHom.comp_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul,
      AlgHom.coe_restrictScalars', map_one, one_mul]
  have hKeq : jL.comp fKK' = jR.comp fKK' := by
    ext k
    simp only [jL, jR, fKK', AlgHom.comp_apply, AlgHom.coe_restrictScalars',
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
    calc (algebraMap K K' k) ⊗ₜ[K] (1 : K')
        = (k • (1 : K')) ⊗ₜ[K] (1 : K') := by rw [Algebra.smul_def, mul_one]
      _ = (1 : K') ⊗ₜ[K] (k • (1 : K')) := by rw [TensorProduct.smul_tmul]
      _ = (1 : K') ⊗ₜ[K] (algebraMap K K' k) := by rw [Algebra.smul_def, mul_one]
  have hsq_comm : fR'K'.comp (Algebra.ofId R R') = fKK'.comp (Algebra.ofId R K) :=
    Subsingleton.elim _ _
  have hcocycle : ∀ γ' : I.obj R',
      I.map fR'K' γ' = I.map fKK' γ → I.map iL γ' = I.map iR γ' := by
    intro γ' hγ'
    apply hsep
    calc I.map sq (I.map iL γ')
        = I.map (sq.comp iL) γ' := (I.map_comp sq iL γ').symm
      _ = I.map (jL.comp fR'K') γ' := by rw [hsqL]
      _ = I.map jL (I.map fR'K' γ') := I.map_comp jL fR'K' γ'
      _ = I.map jL (I.map fKK' γ) := by rw [hγ']
      _ = I.map (jL.comp fKK') γ := (I.map_comp jL fKK' γ).symm
      _ = I.map (jR.comp fKK') γ := by rw [hKeq]
      _ = I.map jR (I.map fKK' γ) := I.map_comp jR fKK' γ
      _ = I.map jR (I.map fR'K' γ') := by rw [← hγ']
      _ = I.map (jR.comp fR'K') γ' := (I.map_comp jR fR'K' γ').symm
      _ = I.map (sq.comp iR) γ' := by rw [← hsqR]
      _ = I.map sq (I.map iR γ') := I.map_comp sq iR γ'
  refine ⟨hcocycle, ⟨?_, ?_⟩, fun γ₀ γ₁ h => hdesc.1 h⟩
  · rintro ⟨γ', hγ'⟩
    rcases hdesc.2 γ' (hcocycle γ' hγ') with ⟨γ₀, hγ₀⟩
    refine ⟨γ₀, hKK' ?_⟩
    calc I.map fKK' (I.map (Algebra.ofId R K) γ₀)
        = I.map (fKK'.comp (Algebra.ofId R K)) γ₀ := (I.map_comp fKK' (Algebra.ofId R K) γ₀).symm
      _ = I.map (fR'K'.comp (Algebra.ofId R R')) γ₀ := by rw [← hsq_comm]
      _ = I.map fR'K' (I.map (Algebra.ofId R R') γ₀) := I.map_comp fR'K' (Algebra.ofId R R') γ₀
      _ = I.map fR'K' γ' := by rw [hγ₀]
      _ = I.map fKK' γ := hγ'
  · rintro ⟨γ₀, hγ₀⟩
    refine ⟨I.map (Algebra.ofId R R') γ₀, ?_⟩
    calc I.map fR'K' (I.map (Algebra.ofId R R') γ₀)
        = I.map (fR'K'.comp (Algebra.ofId R R')) γ₀ := (I.map_comp fR'K' (Algebra.ofId R R') γ₀).symm
      _ = I.map (fKK'.comp (Algebra.ofId R K)) γ₀ := by rw [hsq_comm]
      _ = I.map fKK' (I.map (Algebra.ofId R K) γ₀) := I.map_comp fKK' (Algebra.ofId R K) γ₀
      _ = I.map fKK' γ := by rw [hγ₀]

/-! ### Section 3: Part 3 — Sharp B(G_m) Counterexample to Naive Stack Reasoning -/

private theorem part3_bg_m_counterexample {R K : Type}
    [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    (hRK : Function.Injective (algebraMap R K))
    (t : R) (ht0 : t ≠ 0) (htnu : ¬ IsUnit t) :
    let γ : (GmFunctor R).obj K :=
      Units.mk0 (algebraMap R K t) (fun h => ht0 (hRK (by simpa only [map_zero] using h)))
    Nonempty ((GmFunctor R).obj R) ∧
    ∀ {R' K' : Type} [CommRing R'] [IsLocalRing R'] [Algebra R R']
      [IsLocalHom (algebraMap R R')]
      [Field K'] [Algebra R K'] [Algebra R' K'] [Algebra K K']
      [IsScalarTower R R' K'] [IsScalarTower R K K'],
      Function.Injective (algebraMap R' K') →
      Nonempty ((GmFunctor R).obj R') ∧
      ¬ ∃ u' : (GmFunctor R).obj R',
          (GmFunctor R).map (IsScalarTower.toAlgHom R R' K') u' =
            (GmFunctor R).map (IsScalarTower.toAlgHom R K K') γ := by
  intro γ
  refine ⟨⟨(1 : Rˣ)⟩, ?_⟩
  intro R' K' _ _ _ _ _ _ _ _ _ _ hR'K'
  refine ⟨⟨(1 : R'ˣ)⟩, ?_⟩
  rintro ⟨u', hu'⟩
  let u : R'ˣ := u'
  have hval : algebraMap R' K' (u : R') = algebraMap R' K' (algebraMap R R' t) := by
    have h1 := congrArg (fun x : K'ˣ => (x : K')) hu'
    change algebraMap R' K' (u : R') = algebraMap K K' (algebraMap R K t) at h1
    rw [h1, ← IsScalarTower.algebraMap_apply R K K' t, IsScalarTower.algebraMap_apply R R' K' t]
  have heq : (u : R') = algebraMap R R' t := hR'K' hval
  have hunitR' : IsUnit (algebraMap R R' t) := by
    rw [← heq]
    exact u.isUnit
  exact htnu (isUnit_of_map_unit (algebraMap R R') t hunitR')

end OMA.P_mo_485558

open OMA.S_mo_485558 in
theorem OMA.solution : type_of% @OMA.S_mo_485558.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R R' A _ _ _ ι hι a b
    exact OMA.P_mo_485558.part1a_epi_monomorphism ι hι a b
  · intro R K S A _ _ _ _ j f
    exact OMA.P_mo_485558.part1b_valuative_unique_iff j f
  · intro S A R _ _ _ _ _ a b
    exact OMA.P_mo_485558.part1c_diagonal_factor a b
  · intro R R' K K' _ _ _ _ _ _ _ _ _ _ _ I hdesc hsep hKK' γ
    exact OMA.P_mo_485558.part2_descent I hdesc hsep hKK' γ
  · intro R K _ _ _ _ hRK t ht0 htnu
    exact OMA.P_mo_485558.part3_bg_m_counterexample hRK t ht0 htnu
