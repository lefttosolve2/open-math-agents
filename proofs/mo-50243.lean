import OMAStatements.S_mo_50243

open scoped TensorProduct

namespace OMA.P_mo_50243

open OMA.S_mo_50243

/-- right multiplication by elements of a subalgebra, as an algebra hom from the opposite -/
noncomputable def rmul (F A : Type) [Field F] [Ring A] [Algebra F A] (B : Subalgebra F A) :
    Bᵐᵒᵖ →ₐ[F] Module.End F A where
  toFun b := LinearMap.mulRight F ((MulOpposite.unop b : B) : A)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_assoc]
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]
  commutes' r := by
    ext x
    simp [Algebra.smul_def, Algebra.commutes]

/-- the action of `A ⊗ Bᵐᵒᵖ` on `A` by `x ↦ a * x * b` -/
noncomputable def lr (F A : Type) [Field F] [Ring A] [Algebra F A] (B : Subalgebra F A) :
    A ⊗[F] Bᵐᵒᵖ →ₐ[F] Module.End F A :=
  Algebra.TensorProduct.lift (Algebra.lmul F A) (rmul F A B) (fun a b => by
    ext x
    simp [rmul, mul_assoc])

/-- coefficients w.r.t. the basis `1 ⊗ b j` are left `A`-linear -/
theorem A1_left_mul {F A B ι : Type} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (b : Module.Basis ι F B) (a : A) (z : A ⊗[F] B) :
    (Algebra.TensorProduct.basis A b).repr ((a ⊗ₜ[F] (1 : B)) * z) =
      a • (Algebra.TensorProduct.basis A b).repr z := by
  rw [← map_smul]
  congr 1
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [mul_add, smul_add, hx, hy]

/-- coefficients w.r.t. the basis `1 ⊗ b j` commute with right multiplication by `a ⊗ 1` -/
theorem A1_right_mul {F A B ι : Type} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (b : Module.Basis ι F B) (a : A) (z : A ⊗[F] B) (j : ι) :
    (Algebra.TensorProduct.basis A b).repr (z * (a ⊗ₜ[F] (1 : B))) j =
      (Algebra.TensorProduct.basis A b).repr z j * a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
      smul_eq_mul]
    rw [mul_assoc, mul_assoc, Algebra.commutes]
  | add x y hx hy => simp [add_mul, hx, hy]

theorem tensor_isSimpleRing (F A B : Type) [Field F] [Ring A] [Algebra F A] [Ring B]
    [Algebra F B] [IsSimpleRing A] [Algebra.IsCentral F A] [IsSimpleRing B] :
    IsSimpleRing (A ⊗[F] B) := by
  classical
  have : Nontrivial (A ⊗[F] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left F A B
      (FaithfulSMul.algebraMap_injective F B)
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  rw [← TwoSidedIdeal.one_mem_iff]
  set b := Module.Basis.ofVectorSpace F B
  set bb := Algebra.TensorProduct.basis A b
  -- a nonzero element of `I` of minimal support size
  have hex : ∃ n, ∃ z ∈ I, z ≠ 0 ∧ (bb.repr z).support.card = n := by
    obtain ⟨z, hz1, hz2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
    exact ⟨_, z, hz1, by simpa [TwoSidedIdeal.mem_bot] using hz2, rfl⟩
  obtain ⟨z, hzI, hz0, hzn⟩ := Nat.find_spec hex
  have hmin : ∀ w ∈ I, w ≠ 0 → Nat.find hex ≤ (bb.repr w).support.card := fun w hw hw0 =>
    Nat.find_min' hex ⟨w, hw, hw0, rfl⟩
  set S := (bb.repr z).support with hS
  obtain ⟨j0, hj0⟩ : S.Nonempty := by
    rw [hS, Finsupp.support_nonempty_iff]
    simpa using hz0
  -- the ideal of `j0`-coefficients of elements of `I` supported in `S`
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk'
    {y | ∃ w ∈ I, (bb.repr w).support ⊆ S ∧ bb.repr w j0 = y}
    ⟨0, I.zero_mem, by simp, by simp⟩
    (by
      rintro _ _ ⟨w1, h1, s1, rfl⟩ ⟨w2, h2, s2, rfl⟩
      exact ⟨w1 + w2, I.add_mem h1 h2, by
        rw [map_add]; exact Finsupp.support_add.trans (Finset.union_subset s1 s2), by simp⟩)
    (by
      rintro _ ⟨w, h, s, rfl⟩
      exact ⟨-w, I.neg_mem h, by simpa using s, by simp⟩)
    (by
      rintro x _ ⟨w, h, s, rfl⟩
      refine ⟨(x ⊗ₜ[F] (1 : B)) * w, I.mul_mem_left _ _ h, ?_, ?_⟩
      · rw [A1_left_mul]; exact Finsupp.support_smul.trans s
      · rw [A1_left_mul, Finsupp.smul_apply, smul_eq_mul])
    (by
      rintro _ x ⟨w, h, s, rfl⟩
      refine ⟨w * (x ⊗ₜ[F] (1 : B)), I.mul_mem_right _ _ h, ?_, ?_⟩
      · intro j hj
        apply s
        rw [Finsupp.mem_support_iff] at hj ⊢
        rw [A1_right_mul] at hj
        intro h0; apply hj; rw [h0, zero_mul]
      · rw [A1_right_mul])
  have hJ1 : (1 : A) ∈ J := by
    apply IsSimpleRing.one_mem_of_ne_zero_mem J (x := bb.repr z j0)
    · exact Finsupp.mem_support_iff.mp hj0
    · exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr ⟨z, hzI, subset_rfl, rfl⟩
  obtain ⟨w, hwI, hwS, hw1⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hJ1
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  have hwS' : (bb.repr w).support = S :=
    Finset.eq_of_subset_of_card_le hwS (hzn ▸ hmin w hwI hw0)
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨j0, hj0⟩
  -- all coefficients of `w` are central
  have hcomm : ∀ a : A, ∀ j, a * bb.repr w j = bb.repr w j * a := by
    intro a
    set d := (a ⊗ₜ[F] (1 : B)) * w - w * (a ⊗ₜ[F] (1 : B)) with hd
    have hdI : d ∈ I := I.sub_mem (I.mul_mem_left _ _ hwI) (I.mul_mem_right _ _ hwI)
    have hdj : ∀ j, bb.repr d j = a * bb.repr w j - bb.repr w j * a := by
      intro j
      rw [hd, map_sub, Finsupp.sub_apply, A1_left_mul, Finsupp.smul_apply, smul_eq_mul,
        A1_right_mul]
    have hd0 : d = 0 := by
      by_contra hne
      have h1 := hmin d hdI hne
      have hsub : (bb.repr d).support ⊆ S.erase j0 := by
        intro j hj
        rw [Finsupp.mem_support_iff, hdj] at hj
        rw [Finset.mem_erase]
        constructor
        · rintro rfl
          apply hj
          rw [hw1]
          simp
        · rw [← hwS', Finsupp.mem_support_iff]
          intro h0
          apply hj
          rw [h0]
          simp
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hj0] at h2
      omega
    intro j
    have h3 := hdj j
    rw [hd0, map_zero, Finsupp.zero_apply] at h3
    exact (sub_eq_zero.mp h3.symm)
  have hcen : ∀ j, ∃ t : F, bb.repr w j = algebraMap F A t := by
    intro j
    have hc : bb.repr w j ∈ Subalgebra.center F A := by
      rw [Subalgebra.mem_center_iff]
      intro a
      exact hcomm a j
    exact (Algebra.IsCentral.mem_center_iff F).mp hc
  choose t ht using hcen
  -- hence `w = 1 ⊗ β`
  have hwβ : w = (1 : A) ⊗ₜ[F] (∑ i ∈ (bb.repr w).support, t i • b i) := by
    conv_lhs => rw [← bb.linearCombination_repr w]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht i, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  set β := ∑ i ∈ (bb.repr w).support, t i • b i
  have hβ0 : β ≠ 0 := by
    rintro h
    rw [h, TensorProduct.tmul_zero] at hwβ
    exact hw0 hwβ
  have hβI : β ∈ TwoSidedIdeal.comap
      (Algebra.TensorProduct.includeRight (R := F) (A := A) (B := B)) I := by
    rw [TwoSidedIdeal.mem_comap]
    rw [Algebra.TensorProduct.includeRight_apply, ← hwβ]
    exact hwI
  have h1 := IsSimpleRing.one_mem_of_ne_zero_mem _ hβ0 hβI
  rw [TwoSidedIdeal.mem_comap, map_one] at h1
  exact h1

/-- dimension count for a module isomorphic to `Fin t → V` and for its endomorphisms -/
theorem A2_dims (F S W V : Type) [Field F] [Ring S] [Algebra F S]
    [AddCommGroup W] [Module F W] [Module S W] [IsScalarTower F S W]
    [AddCommGroup V] [Module F V] [Module S V] [IsScalarTower F S V]
    (t : ℕ) (e : W ≃ₗ[S] (Fin t → V)) :
    Module.finrank F W = t * Module.finrank F V ∧
      Module.finrank F (Module.End S W) = t * t * Module.finrank F (Module.End S V) := by
  constructor
  · rw [(e.restrictScalars F).finrank_eq,
      ((Finsupp.linearEquivFunOnFinite F V (Fin t)).symm).finrank_eq,
      Module.finrank_finsupp, Fintype.card_fin]
  · rw [(e.conjAlgEquiv F).toLinearEquiv.finrank_eq,
      (endVecAlgEquivMatrixEnd (Fin t) S V (R := F)).toLinearEquiv.finrank_eq,
      Module.finrank_matrix, Fintype.card_fin]

/-- the centralizer of the image of `ρ` is the space of `S`-linear endomorphisms -/
theorem A2_centralizer (F S M : Type) [Field F] [Ring S] [Algebra F S]
    [AddCommGroup M] [Module F M] [Module S M] [IsScalarTower F S M]
    (ρ : S →ₐ[F] Module.End F M) (hρ : ∀ s m, ρ s m = s • m) :
    Module.finrank F (Subalgebra.centralizer F (Set.range ρ)) =
      Module.finrank F (Module.End S M) := by
  refine LinearEquiv.finrank_eq
    { toFun := fun f =>
        { toFun := (f : Module.End F M)
          map_add' := fun x y => map_add _ x y
          map_smul' := fun s m => by
            have h := (Subalgebra.mem_centralizer_iff F).1 f.2 (ρ s) ⟨s, rfl⟩
            have h2 := congrArg (fun g : Module.End F M => g m) h
            simp only [Module.End.mul_apply] at h2
            rw [← hρ, ← hρ]
            exact h2.symm }
      invFun := fun g => ⟨g.restrictScalars F, by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ ⟨s, rfl⟩
        ext m
        simp only [Module.End.mul_apply, LinearMap.restrictScalars_apply, hρ, map_smul]⟩
      map_add' := fun f g => by ext; rfl
      map_smul' := fun c f => by ext; rfl
      left_inv := fun f => by ext; rfl
      right_inv := fun g => by ext; rfl }

theorem centralizer_finrank_mul (F S M : Type) [Field F] [Ring S] [Algebra F S]
    [FiniteDimensional F S] [IsSimpleRing S] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] (ρ : S →ₐ[F] Module.End F M) :
    Module.finrank F (Subalgebra.centralizer F (Set.range ρ)) * Module.finrank F S =
      Module.finrank F M ^ 2 := by
  let _ : Module S M := Module.compHom M ρ.toRingHom
  have hρ : ∀ s m, ρ s m = s • m := fun _ _ => rfl
  have _ : IsScalarTower F S M := ⟨fun c s m => by
    show ρ (c • s) m = c • ρ s m
    rw [map_smul]
    rfl⟩
  have _ : Module.Finite S M := Module.Finite.of_restrictScalars_finite F S M
  have _ : IsArtinianRing S := IsArtinianRing.of_finite F S
  obtain ⟨r, hr, V, hV, ⟨eS⟩⟩ := (IsSimpleRing.isIsotypic S S).linearEquiv_fun
  have hM : IsIsotypicOfType S M V := by
    let eN := (LinearEquiv.ofInjective (LinearMap.inr S M V) LinearMap.inr_injective).symm
    have _ : IsSimpleModule S (LinearMap.range (LinearMap.inr S M V)) :=
      IsSimpleModule.congr eN
    exact ((IsSimpleRing.isIsotypic S (M × V)) _).of_linearEquiv_type eN
      |>.of_injective (LinearMap.inl S M V) LinearMap.inl_injective
  obtain ⟨t, ⟨eM⟩⟩ := hM.linearEquiv_fun
  obtain ⟨hS1, hS2⟩ := A2_dims F S S V r eS
  obtain ⟨hM1, hM2⟩ := A2_dims F S M V t eM
  have hS3 : Module.finrank F (Module.End S S) = Module.finrank F S := by
    rw [← (AlgEquiv.moduleEndSelf F (A := S)).toLinearEquiv.finrank_eq]
    exact (MulOpposite.opLinearEquiv F).finrank_eq.symm
  have hd : Module.finrank F V = r * Module.finrank F (Module.End S V) := by
    have hr0 : r ≠ 0 := NeZero.ne r
    rw [hS3, hS1, mul_assoc] at hS2
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0) hS2
  rw [A2_centralizer F S M ρ hρ, hM2, hM1, hS1, hd]
  ring

theorem A3_lr_tmul (F A : Type) [Field F] [Ring A] [Algebra F A] (B : Subalgebra F A)
    (a : A) (b : Bᵐᵒᵖ) (x : A) :
    lr F A B (a ⊗ₜ b) x = a * x * ((MulOpposite.unop b : B) : A) := by
  simp [lr, rmul, Algebra.TensorProduct.lift_tmul, mul_assoc]

theorem A3_apply_eq (F A : Type) [Field F] [Ring A] [Algebra F A] (B : Subalgebra F A)
    (φ : Module.End F A) (hφ : φ ∈ Subalgebra.centralizer F (Set.range (lr F A B)))
    (x : A) : φ x = x * φ 1 := by
  rw [Subalgebra.mem_centralizer_iff] at hφ
  have h := hφ (lr F A B (x ⊗ₜ (1 : Bᵐᵒᵖ))) ⟨_, rfl⟩
  have h2 := LinearMap.congr_fun h 1
  simp only [Module.End.mul_apply, A3_lr_tmul] at h2
  simpa using h2.symm

theorem A3_apply_mem (F A : Type) [Field F] [Ring A] [Algebra F A] (B : Subalgebra F A)
    (φ : Module.End F A) (hφ : φ ∈ Subalgebra.centralizer F (Set.range (lr F A B)))
    (b : A) (hb : b ∈ B) : φ b = φ 1 * b := by
  rw [Subalgebra.mem_centralizer_iff] at hφ
  have h := hφ (lr F A B ((1 : A) ⊗ₜ (MulOpposite.op (⟨b, hb⟩ : B)))) ⟨_, rfl⟩
  have h2 := LinearMap.congr_fun h 1
  simp only [Module.End.mul_apply, A3_lr_tmul] at h2
  simpa using h2.symm

theorem A3_one_mem (F A : Type) [Field F] [Ring A] [Algebra F A] (B : Subalgebra F A)
    (φ : Module.End F A) (hφ : φ ∈ Subalgebra.centralizer F (Set.range (lr F A B))) :
    φ 1 ∈ Subalgebra.centralizer F (B : Set A) := by
  rw [Subalgebra.mem_centralizer_iff]
  intro b hb
  rw [← A3_apply_eq F A B φ hφ b, A3_apply_mem F A B φ hφ b hb]

theorem A3_mulRight_mem (F A : Type) [Field F] [Ring A] [Algebra F A] (B : Subalgebra F A)
    (c : A) (hc : c ∈ Subalgebra.centralizer F (B : Set A)) :
    LinearMap.mulRight F c ∈ Subalgebra.centralizer F (Set.range (lr F A B)) := by
  rw [Subalgebra.mem_centralizer_iff] at hc ⊢
  rintro g ⟨t, rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    ext x
    simp only [Module.End.mul_apply, A3_lr_tmul, LinearMap.mulRight_apply]
    have hb := hc _ (MulOpposite.unop b).2
    simp only [mul_assoc, hb]
  | add t s ht hs => simp [map_add, add_mul, mul_add, ht, hs]

noncomputable def A3_equiv (F A : Type) [Field F] [Ring A] [Algebra F A] (B : Subalgebra F A) :
    Subalgebra.centralizer F (Set.range (lr F A B)) ≃ₗ[F]
      Subalgebra.centralizer F (B : Set A) where
  toFun φ := ⟨(φ : Module.End F A) 1, A3_one_mem F A B φ φ.2⟩
  invFun c := ⟨LinearMap.mulRight F (c : A), A3_mulRight_mem F A B c c.2⟩
  map_add' φ ψ := by ext; simp
  map_smul' r φ := by ext; simp
  left_inv φ := by
    ext x
    simp [A3_apply_eq F A B φ φ.2 x]
  right_inv c := by
    ext
    simp

theorem finrank_centralizer_lr (F A : Type) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] (B : Subalgebra F A) :
    Module.finrank F (Subalgebra.centralizer F (Set.range (lr F A B))) =
      Module.finrank F (Subalgebra.centralizer F (B : Set A)) := by
  exact (A3_equiv F A B).finrank_eq

theorem dct (F A : Type) [Field F] [Ring A] [Algebra F A] [IsSimpleRing A]
    [Algebra.IsCentral F A] [FiniteDimensional F A] (B : Subalgebra F A) [IsSimpleRing B] :
    Module.finrank F B * Module.finrank F (Subalgebra.centralizer F (B : Set A)) =
      Module.finrank F A := by
  haveI : IsSimpleRing (A ⊗[F] Bᵐᵒᵖ) := tensor_isSimpleRing F A Bᵐᵒᵖ
  have h2 := centralizer_finrank_mul F (A ⊗[F] Bᵐᵒᵖ) A (lr F A B)
  rw [finrank_centralizer_lr, Module.finrank_tensorProduct, MulOpposite.finrank] at h2
  have hA : 0 < Module.finrank F A := Module.finrank_pos
  have h3 : Module.finrank F A * (Module.finrank F B *
      Module.finrank F (Subalgebra.centralizer F (B : Set A))) =
      Module.finrank F A * Module.finrank F A := by
    rw [← sq, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_left hA h3


/-- an element commuting with a maximal commutative subalgebra lies in it -/
theorem A4_mem_of_commute {F Δ : Type} [Field F] [DivisionRing Δ] [Algebra F Δ]
    (K : Subalgebra F Δ) (hK : IsMaximalSubfield K) (y : Δ)
    (hy : ∀ k ∈ K, k * y = y * k) : y ∈ K := by
  have hcomm : ∀ a ∈ insert y (K : Set Δ), ∀ b ∈ insert y (K : Set Δ), a * b = b * a := by
    intro a ha b hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact (hy b hb).symm
    · exact hy a ha
    · exact congrArg Subtype.val (hK.1 ⟨a, ha⟩ ⟨b, hb⟩)
  have hS : ∀ u v : Algebra.adjoin F (insert y (K : Set Δ)), u * v = v * u := by
    intro u v
    apply Subtype.ext
    have h1 : ∀ b ∈ insert y (K : Set Δ), Commute (u : Δ) b := by
      intro b hb
      exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u.2
        (fun c hc => (hcomm b hb c hc : Commute b c))).symm
    exact Algebra.commute_of_mem_adjoin_of_forall_mem_commute v.2 h1
  have hle : K ≤ Algebra.adjoin F (insert y (K : Set Δ)) :=
    fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have heq := hK.2 _ hS hle
  rw [← heq]
  exact Algebra.subset_adjoin (Set.mem_insert _ _)

theorem maxSubfield_finrank (F Δ : Type) [Field F] [DivisionRing Δ] [Algebra F Δ]
    [FiniteDimensional F Δ] (K : Subalgebra F Δ) (hK : IsMaximalSubfield K) :
    Module.finrank K Δ ^ 2 * Module.finrank F (Subalgebra.center F Δ) =
      Module.finrank F Δ := by
  classical
  have hKc : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (hK.1 ⟨a, ha⟩ ⟨b, hb⟩)
  have hmem := A4_mem_of_commute K hK
  have hZK : ∀ z : Subring.center Δ, (z : Δ) ∈ K := fun z =>
    hmem _ (fun k _ => Subring.mem_center_iff.1 z.2 k)
  have hinv : ∀ x ∈ K, x⁻¹ ∈ K := by
    intro x hx
    apply hmem
    intro k hk
    exact Commute.inv_right₀ (hKc k hk x hx : Commute k x)
  letI algFZ : Algebra F (Subring.center Δ) :=
    ((algebraMap F Δ).codRestrict (Subring.center Δ)
      (fun r => Subring.mem_center_iff.2 (fun g => (Algebra.commutes r g).symm))).toAlgebra
  haveI : IsScalarTower F (Subring.center Δ) Δ := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  haveI : FiniteDimensional (Subring.center Δ) Δ :=
    Module.Finite.of_restrictScalars_finite F (Subring.center Δ) Δ
  haveI : Algebra.IsCentral (Subring.center Δ) Δ :=
    ⟨fun x hx => Algebra.mem_bot.2
      ⟨⟨x, Subring.mem_center_iff.2 (Subalgebra.mem_center_iff.1 hx)⟩, rfl⟩⟩
  let K' : Subalgebra (Subring.center Δ) Δ :=
    { carrier := K
      mul_mem' := K.mul_mem
      add_mem' := K.add_mem
      one_mem' := K.one_mem
      zero_mem' := K.zero_mem
      algebraMap_mem' := fun z => hZK z }
  have hcent : Subalgebra.centralizer (Subring.center Δ) (K' : Set Δ) = K' := by
    ext x
    rw [Subalgebra.mem_centralizer_iff]
    constructor
    · intro h
      exact hmem x (fun k hk => h k hk)
    · intro hx g hg
      exact hKc g hg x hx
  haveI : IsSimpleRing K' := IsSimpleRing.of_eq_bot_or_eq_top fun I => by
    rw [or_iff_not_imp_left, ← I.one_mem_iff]
    intro H
    obtain ⟨x, hx1, hx2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr H)
    have hx0 : (x : Δ) ≠ 0 := by
      intro h0
      apply hx2
      have : x = 0 := Subtype.ext h0
      rw [this]
      exact zero_mem _
    have h1 : (⟨(x : Δ)⁻¹, hinv _ x.2⟩ : K') * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← h1]
    exact I.mul_mem_left _ _ hx1
  have hd := dct (Subring.center Δ) Δ K'
  rw [hcent] at hd
  letI dK : DivisionRing K' :=
    { (inferInstance : Ring K') with
      inv := fun x => ⟨(x : Δ)⁻¹, hinv _ x.2⟩
      mul_inv_cancel := fun a ha => Subtype.ext (mul_inv_cancel₀ (fun h => ha (Subtype.ext h)))
      inv_zero := Subtype.ext inv_zero
      exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }
  have ht := Module.finrank_mul_finrank (Subring.center Δ) K' Δ
  have he : Module.finrank K' Δ = Module.finrank K Δ := by
    unfold Module.finrank
    rw [rank_eq_of_equiv_equiv (fun x : K' => (⟨x.1, x.2⟩ : K)) (AddEquiv.refl Δ)
      ⟨fun a b h => Subtype.ext (congrArg Subtype.val h), fun b => ⟨⟨b.1, b.2⟩, rfl⟩⟩
      (fun r m => rfl)]
  have hFZ := Module.finrank_mul_finrank F (Subring.center Δ) Δ
  let eZ : Subring.center Δ ≃ₗ[F] Subalgebra.center F Δ :=
    { toFun := fun z => ⟨z.1, Subalgebra.mem_center_iff.2 (Subring.mem_center_iff.1 z.2)⟩
      invFun := fun z => ⟨z.1, Subring.mem_center_iff.2 (Subalgebra.mem_center_iff.1 z.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r z => Subtype.ext (Algebra.smul_def r (z : Δ)).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hZc := eZ.finrank_eq
  have hpos : 0 < Module.finrank (Subring.center Δ) Δ := Module.finrank_pos
  rw [he] at ht
  have hd0 : 0 < Module.finrank (Subring.center Δ) K' := by
    rcases Nat.eq_zero_or_pos (Module.finrank (Subring.center Δ) K') with h | h
    · rw [h, zero_mul] at hd
      omega
    · exact h
  have hde : Module.finrank (Subring.center Δ) K' = Module.finrank K Δ :=
    Nat.eq_of_mul_eq_mul_left hd0 (hd.trans ht.symm)
  rw [← hFZ, ← hZc, ← hd, hde]
  ring



/-- the scalar-matrix embedding as an `F`-linear map -/
def A5_scalarLin (F D : Type) [Field F] [Ring D] [Algebra F D] (m : ℕ) :
    D →ₗ[F] Matrix (Fin m) (Fin m) D where
  toFun d := Matrix.scalar (Fin m) d
  map_add' a b := by simp
  map_smul' c d := by
    ext i j
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem A5_scalarLin_apply (F D : Type) [Field F] [Ring D] [Algebra F D] (m : ℕ) (d : D) :
    A5_scalarLin F D m d = Matrix.scalar (Fin m) d := rfl

theorem A5_scalarLin_injective (F D : Type) [Field F] [Ring D] [Algebra F D] (m : ℕ)
    (hm : 0 < m) : Function.Injective (A5_scalarLin F D m) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  intro a b h
  rw [A5_scalarLin_apply, A5_scalarLin_apply] at h
  exact Matrix.scalar_inj.mp h

theorem A5_mem_center_matrix (F D : Type) [Field F] [Ring D] [Algebra F D] (m : ℕ)
    (M : Matrix (Fin m) (Fin m) D) :
    M ∈ Subalgebra.center F (Matrix (Fin m) (Fin m) D) ↔
      ∃ d ∈ Set.center D, Matrix.scalar (Fin m) d = M := by
  rw [Subalgebra.mem_center_iff, ← Semigroup.mem_center_iff, Matrix.center_eq_scalar_image,
    Set.mem_image]

theorem finrank_center_matrix (F D : Type) [Field F] [Ring D] [Algebra F D] (m : ℕ)
    (hm : 0 < m) :
    Module.finrank F (Subalgebra.center F (Matrix (Fin m) (Fin m) D)) =
      Module.finrank F (Subalgebra.center F D) := by
  let f : Subalgebra.center F D →ₗ[F] Subalgebra.center F (Matrix (Fin m) (Fin m) D) :=
    { toFun := fun d => ⟨A5_scalarLin F D m (d : D), (A5_mem_center_matrix F D m _).mpr
          ⟨(d : D), Semigroup.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp d.2), rfl⟩⟩
      map_add' := fun a b => by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, map_add]
      map_smul' := fun c a => by
        apply Subtype.ext
        simp only [Subalgebra.coe_smul, map_smul, RingHom.id_apply] }
  have hinj : Function.Injective f := by
    intro a b h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (A5_scalarLin_injective F D m hm h')
  have hsurj : Function.Surjective f := by
    rintro ⟨M, hM⟩
    obtain ⟨d, hd, rfl⟩ := (A5_mem_center_matrix F D m M).mp hM
    exact ⟨⟨d, Subalgebra.mem_center_iff.mpr (Semigroup.mem_center_iff.mp hd)⟩, rfl⟩
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq.symm

theorem finrank_inf_centralizer (F A : Type) [Field F] [Ring A] [Algebra F A]
    (B : Subalgebra F A) :
    Module.finrank F ↥(B ⊓ Subalgebra.centralizer F (B : Set A)) =
      Module.finrank F (Subalgebra.center F B) := by
  let e : ↥(B ⊓ Subalgebra.centralizer F (B : Set A)) ≃ₗ[F] Subalgebra.center F B :=
    { toFun := fun x => ⟨⟨(x : A), x.2.1⟩, by
          rw [Subalgebra.mem_center_iff]
          intro g
          apply Subtype.ext
          exact (Subalgebra.mem_centralizer_iff F).mp x.2.2 (g : A) g.2⟩
      invFun := fun y => ⟨((y : B) : A), ⟨(y : B).2, fun g hg =>
          congrArg Subtype.val ((Subalgebra.mem_center_iff.mp y.2) ⟨g, hg⟩)⟩⟩
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  exact e.finrank_eq

theorem A5_map_mem_center (F X Y : Type) [Field F] [Ring X] [Algebra F X] [Ring Y]
    [Algebra F Y] (e : X ≃ₐ[F] Y) (z : X) (hz : z ∈ Subalgebra.center F X) :
    e z ∈ Subalgebra.center F Y := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro g
  have h := hz (e.symm g)
  have h2 := congrArg e h
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply] at h2
  exact h2

theorem finrank_center_congr (F X Y : Type) [Field F] [Ring X] [Algebra F X] [Ring Y]
    [Algebra F Y] (e : X ≃ₐ[F] Y) :
    Module.finrank F (Subalgebra.center F X) = Module.finrank F (Subalgebra.center F Y) := by
  let f : Subalgebra.center F X ≃ₗ[F] Subalgebra.center F Y :=
    { toFun := fun z => ⟨e z, A5_map_mem_center F X Y e z z.2⟩
      invFun := fun w => ⟨e.symm w, A5_map_mem_center F Y X e.symm w w.2⟩
      map_add' := fun a b => by
        apply Subtype.ext
        simp
      map_smul' := fun c a => by
        apply Subtype.ext
        simp
      left_inv := fun z => by
        apply Subtype.ext
        simp
      right_inv := fun w => by
        apply Subtype.ext
        simp }
  exact f.finrank_eq

theorem finiteDimensional_of_matrix (F D : Type) [Field F] [Ring D] [Algebra F D] (m : ℕ)
    (hm : 0 < m) [FiniteDimensional F (Matrix (Fin m) (Fin m) D)] :
    FiniteDimensional F D :=
  FiniteDimensional.of_injective (A5_scalarLin F D m) (A5_scalarLin_injective F D m hm)






theorem M_pos_of_algEquiv_matrix (F X D : Type) [Field F] [Ring X] [Nontrivial X] [Algebra F X]
    [Ring D] [Algebra F D] (n : ℕ) (e : X ≃ₐ[F] Matrix (Fin n) (Fin n) D) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    exfalso
    have : (1 : X) = 0 := e.injective (Subsingleton.elim _ _)
    exact one_ne_zero this
  · exact h

theorem M_finrank_eq (F X D : Type) [Field F] [Ring X] [Algebra F X]
    [Ring D] [Algebra F D] [FiniteDimensional F D] (n : ℕ)
    (e : X ≃ₐ[F] Matrix (Fin n) (Fin n) D) :
    Module.finrank F X = n ^ 2 * Module.finrank F D := by
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix]
  simp [sq]

theorem M_finrank_center_eq_one (F A : Type) [Field F] [Ring A] [Algebra F A] [Nontrivial A]
    [Algebra.IsCentral F A] : Module.finrank F (Subalgebra.center F A) = 1 := by
  have h : Subalgebra.center F A = ⊥ := le_antisymm Algebra.IsCentral.out bot_le
  rw [h]
  exact Subalgebra.finrank_bot

theorem M_main :
    ∀ {F A ΔA ΔB ΔC : Type} [Field F] [Ring A] [Algebra F A]
      [IsSimpleRing A] [Algebra.IsCentral F A] [Module.Finite F A]
      (B : Subalgebra F A) [IsSimpleRing B]
      {n m k : ℕ}
      [DivisionRing ΔA] [Algebra F ΔA]
      [DivisionRing ΔB] [Algebra F ΔB]
      [DivisionRing ΔC] [Algebra F ΔC]
      (_eA : A ≃ₐ[F] Matrix (Fin n) (Fin n) ΔA)
      (_eB : B ≃ₐ[F] Matrix (Fin m) (Fin m) ΔB)
      (_eC : Subalgebra.centralizer F (B : Set A) ≃ₐ[F] Matrix (Fin k) (Fin k) ΔC)
      (KA : Subalgebra F ΔA) (KB : Subalgebra F ΔB) (KC : Subalgebra F ΔC),
      IsMaximalSubfield KA → IsMaximalSubfield KB → IsMaximalSubfield KC →
        m ^ 2 * Module.finrank F ΔB * (k ^ 2 * Module.finrank F ΔC) =
            n ^ 2 * Module.finrank F ΔA ∧
          m * k * Module.finrank KB ΔB * Module.finrank KC ΔC *
              Module.finrank F ↥(B ⊓ Subalgebra.centralizer F (B : Set A)) =
            n * Module.finrank KA ΔA := by
  intro F A ΔA ΔB ΔC _ _ _ _ _ _ B _ n m k _ _ _ _ _ _ eA eB eC KA KB KC hKA hKB hKC
  set C := Subalgebra.centralizer F (B : Set A) with hCdef
  have hn : 0 < n := M_pos_of_algEquiv_matrix F A ΔA n eA
  have hm : 0 < m := M_pos_of_algEquiv_matrix F B ΔB m eB
  have hk : 0 < k := M_pos_of_algEquiv_matrix F C ΔC k eC
  haveI : FiniteDimensional F (Matrix (Fin n) (Fin n) ΔA) :=
    Module.Finite.equiv eA.toLinearEquiv
  haveI : FiniteDimensional F (Matrix (Fin m) (Fin m) ΔB) :=
    Module.Finite.equiv eB.toLinearEquiv
  haveI : FiniteDimensional F (Matrix (Fin k) (Fin k) ΔC) :=
    Module.Finite.equiv eC.toLinearEquiv
  haveI : FiniteDimensional F ΔA := finiteDimensional_of_matrix F ΔA n hn
  haveI : FiniteDimensional F ΔB := finiteDimensional_of_matrix F ΔB m hm
  haveI : FiniteDimensional F ΔC := finiteDimensional_of_matrix F ΔC k hk
  have hdA := M_finrank_eq F A ΔA n eA
  have hdB := M_finrank_eq F B ΔB m eB
  have hdC := M_finrank_eq F C ΔC k eC
  have hdct := dct F A B
  have hfirst : m ^ 2 * Module.finrank F ΔB * (k ^ 2 * Module.finrank F ΔC) =
      n ^ 2 * Module.finrank F ΔA := by
    rw [← hdA, ← hdB, ← hdC, ← hdct]
  refine ⟨hfirst, ?_⟩
  -- C is simple, and the double centralizer of B is B
  haveI : NeZero k := ⟨hk.ne'⟩
  haveI : IsSimpleRing C := IsSimpleRing.of_ringEquiv eC.symm.toRingEquiv inferInstance
  have hdct2 := dct F A C
  have hBle : B ≤ Subalgebra.centralizer F (C : Set A) := by
    intro b hb
    rw [Subalgebra.mem_centralizer_iff]
    intro c hc
    have hc' : c ∈ Subalgebra.centralizer F (B : Set A) := hc
    rw [Subalgebra.mem_centralizer_iff] at hc'
    exact (hc' b hb).symm
  have hCC : Subalgebra.centralizer F (C : Set A) = B := by
    have hfin : Module.finrank F B =
        Module.finrank F (Subalgebra.centralizer F (C : Set A)) := by
      have hCpos : 0 < Module.finrank F C := Module.finrank_pos
      have : Module.finrank F C * Module.finrank F B =
          Module.finrank F C * Module.finrank F (Subalgebra.centralizer F (C : Set A)) := by
        rw [hdct2, mul_comm, hdct]
      exact Nat.eq_of_mul_eq_mul_left hCpos this
    symm
    apply Subalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_eq hBle hfin
  -- the common center
  have hzB : Module.finrank F ↥(B ⊓ C) = Module.finrank F (Subalgebra.center F ΔB) := by
    rw [finrank_inf_centralizer F A B, finrank_center_congr F B _ eB,
      finrank_center_matrix F ΔB m hm]
  have hzC : Module.finrank F ↥(B ⊓ C) = Module.finrank F (Subalgebra.center F ΔC) := by
    have h1 := finrank_inf_centralizer F A C
    rw [hCC, inf_comm] at h1
    rw [h1, finrank_center_congr F C _ eC, finrank_center_matrix F ΔC k hk]
  have hzA : Module.finrank F (Subalgebra.center F ΔA) = 1 := by
    rw [← finrank_center_matrix F ΔA n hn, ← finrank_center_congr F A _ eA]
    exact M_finrank_center_eq_one F A
  have h4A := maxSubfield_finrank F ΔA KA hKA
  have h4B := maxSubfield_finrank F ΔB KB hKB
  have h4C := maxSubfield_finrank F ΔC KC hKC
  rw [hzA, mul_one] at h4A
  rw [← hzB] at h4B
  rw [← hzC] at h4C
  apply Nat.pow_left_injective (n := 2) (by norm_num)
  simp only
  rw [← h4B, ← h4C, ← h4A] at hfirst
  calc (m * k * Module.finrank KB ΔB * Module.finrank KC ΔC *
          Module.finrank F ↥(B ⊓ C)) ^ 2
        = m ^ 2 * (Module.finrank KB ΔB ^ 2 * Module.finrank F ↥(B ⊓ C)) *
          (k ^ 2 * (Module.finrank KC ΔC ^ 2 * Module.finrank F ↥(B ⊓ C))) := by ring
    _ = n ^ 2 * Module.finrank KA ΔA ^ 2 := hfirst
    _ = (n * Module.finrank KA ΔA) ^ 2 := by ring

end OMA.P_mo_50243

theorem OMA.solution : type_of% @OMA.S_mo_50243.main := by
  intro F A ΔA ΔB ΔC _ _ _ _ _ _ B _ n m k _ _ _ _ _ _ eA eB eC KA KB KC hKA hKB hKC
  exact OMA.P_mo_50243.M_main B eA eB eC KA KB KC hKA hKB hKC
