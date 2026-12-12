import OMAStatements.S_mo_121246

open OMA.S_mo_121246 MvPolynomial DirectSum

namespace OMA.P_mo_121246

/-! ### Part 1: Euler's homogeneous function theorem -/

private lemma eulerDeriv_monomial {K : Type*} [CommRing K] {σ : Type*} [Fintype σ]
    (m : σ →₀ ℕ) (r : K) :
    eulerDeriv K σ (monomial m r) = (m.degree : K) • monomial m r := by
  unfold eulerDeriv
  have hsum : ∀ s : Finset σ,
      (∑ i ∈ s, (X i : MvPolynomial σ K) • pderiv (R := K) i) (monomial m r) =
        ∑ i ∈ s, (X i : MvPolynomial σ K) * pderiv (R := K) i (monomial m r) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]
      rfl
  rw [hsum]
  have hterm : ∀ i : σ,
      (X i : MvPolynomial σ K) * pderiv (R := K) i (monomial m r) =
        (m i : K) • monomial m r := by
    intro i
    rw [X_mul_pderiv_monomial]
    simp [smul_monomial]
  simp_rw [hterm]
  rw [← Finset.sum_smul]
  congr 1
  have hdeg : m.degree = ∑ i : σ, m i := by
    unfold Finsupp.degree
    exact Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)
  rw [hdeg, Nat.cast_sum]

private lemma part1_euler_homogeneous {K : Type*} [CommRing K] {σ : Type*} [Fintype σ]
    (d : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous d) :
    eulerDeriv K σ f = (d : K) • f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact hf (Finsupp.mem_support_iff.mp hm)
  rw [eulerDeriv_monomial, hdeg]

/-! ### Part 2: Descent of the Euler vector field to any homogeneous quotient -/

private lemma part2_cone_euler {K : Type*} [CommRing K] {σ : Type*} [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (hI : IsHomogeneousIdeal I) :
    (∀ f ∈ I, eulerDeriv K σ f ∈ I) ∧
    ∃ D : Derivation K (MvPolynomial σ K ⧸ I) (MvPolynomial σ K ⧸ I),
      ∀ f : MvPolynomial σ K,
        D (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (eulerDeriv K σ f) := by
  have hpres : ∀ f ∈ I, eulerDeriv K σ f ∈ I := by
    intro f hf
    rw [← sum_homogeneousComponent f, map_sum]
    refine I.sum_mem fun d _ => ?_
    rw [part1_euler_homogeneous d _ (homogeneousComponent_isHomogeneous d f)]
    exact (I.restrictScalars K).smul_mem (d : K) (hI f hf d)
  refine ⟨hpres, ?_⟩
  let φ : MvPolynomial σ K →ₗ[K] (MvPolynomial σ K ⧸ I) :=
    (Ideal.Quotient.mkₐ K I).toLinearMap.comp (eulerDeriv K σ).toLinearMap
  have hker : I.restrictScalars K ≤ LinearMap.ker φ := by
    intro f hf
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk I (eulerDeriv K σ f) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hpres f hf)
  let Dlin : (MvPolynomial σ K ⧸ I) →ₗ[K] (MvPolynomial σ K ⧸ I) :=
    Submodule.liftQ (I.restrictScalars K) φ hker
  have hDlin : ∀ f : MvPolynomial σ K,
      Dlin (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (eulerDeriv K σ f) :=
    fun _ => rfl
  let D : Derivation K (MvPolynomial σ K ⧸ I) (MvPolynomial σ K ⧸ I) :=
    { toLinearMap := Dlin
      map_one_eq_zero' := by
        change Dlin (Ideal.Quotient.mk I 1) = 0
        rw [hDlin, Derivation.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        refine Quotient.inductionOn₂' a b fun f g => ?_
        change Dlin (Ideal.Quotient.mk I (f * g)) =
          Ideal.Quotient.mk I f • Dlin (Ideal.Quotient.mk I g) +
          Ideal.Quotient.mk I g • Dlin (Ideal.Quotient.mk I f)
        rw [hDlin, hDlin, hDlin, Derivation.leibniz, map_add]
        simp [smul_eq_mul] }
  exact ⟨D, hDlin⟩

/-! ### Part 3: Grassmannian G(2, 4) Plücker quadric -/

private lemma part3_plucker24 {K : Type*} [CommRing K] :
    (pluckerQuadric24 K).IsHomogeneous 2 ∧
    eulerDeriv K (Fin 6) (pluckerQuadric24 K) = (2 : K) • pluckerQuadric24 K ∧
    IsHomogeneousIdeal (Ideal.span {pluckerQuadric24 K}) := by
  have hQ : (pluckerQuadric24 K).IsHomogeneous 2 := by
    unfold pluckerQuadric24
    have h1 : (X 0 * X 5 : MvPolynomial (Fin 6) K).IsHomogeneous 2 :=
      (isHomogeneous_X K 0).mul (isHomogeneous_X K 5)
    have h2 : (X 1 * X 4 : MvPolynomial (Fin 6) K).IsHomogeneous 2 :=
      (isHomogeneous_X K 1).mul (isHomogeneous_X K 4)
    have h3 : (X 2 * X 3 : MvPolynomial (Fin 6) K).IsHomogeneous 2 :=
      (isHomogeneous_X K 2).mul (isHomogeneous_X K 3)
    exact (h1.sub h2).add h3
  have hE : eulerDeriv K (Fin 6) (pluckerQuadric24 K) = (2 : K) • pluckerQuadric24 K := by
    simpa using part1_euler_homogeneous 2 (pluckerQuadric24 K) hQ
  have hI : IsHomogeneousIdeal (Ideal.span {pluckerQuadric24 K}) := by
    intro f hf d
    rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
    rw [← sum_homogeneousComponent g, Finset.mul_sum, map_sum]
    refine Ideal.sum_mem _ fun k _ => ?_
    have hhom : (pluckerQuadric24 K * homogeneousComponent k g).IsHomogeneous (2 + k) :=
      hQ.mul (homogeneousComponent_isHomogeneous k g)
    rw [homogeneousComponent_of_mem hhom]
    split_ifs
    · exact Ideal.mem_span_singleton.mpr ⟨homogeneousComponent k g, rfl⟩
    · exact Ideal.zero_mem _
  exact ⟨hQ, hE, hI⟩

/-! ### Part 4: Characteristic 0 weight decomposition = eigenspaces of E -/

private lemma weightEulerOp_apply_coord {K : Type*} [CommRing K]
    {M : ℤ → Type*} [∀ l, AddCommGroup (M l)] [∀ l, Module K (M l)]
    (m : ⨁ j : ℤ, M j) (j : ℤ) :
    (weightEulerOp K M m) j = (j : K) • m j := by
  induction m using DirectSum.induction_on with
  | zero => simp
  | of l x =>
    unfold weightEulerOp
    rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
    simp only [LinearMap.smul_apply, DirectSum.lof_eq_of, DirectSum.smul_apply]
    by_cases h : j = l
    · subst h; simp
    · simp [DirectSum.of_eq_of_ne _ _ _ h]
  | add m₁ m₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂, smul_add]

private lemma add_map_zsmul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (g : A → B) (hg : ∀ x y, g (x + y) = g x + g y) (l : ℤ) (x : A) :
    g (l • x) = l • g x :=
  map_zsmul (AddMonoidHom.mk' g hg) l x

private lemma part4_charZero_weights {K : Type*} [Field K] [CharZero K]
    (M : ℤ → Type*) [∀ l, AddCommGroup (M l)] [∀ l, Module K (M l)] :
    (∀ (l : ℤ) (m : ⨁ j : ℤ, M j),
      weightEulerOp K M m = (l : K) • m ↔ ∃ x : M l, m = DirectSum.of M l x) ∧
    (∀ (T : (⨁ j : ℤ, M j) →ₗ[K] (⨁ j : ℤ, M j)),
      (∀ (l : ℤ) (x : M l), T (DirectSum.of M l x) = (l : K) • DirectSum.of M l x) →
      T = weightEulerOp K M) ∧
    (∀ (σ : Type) [Fintype σ]
      (act : MvPolynomial σ K → (⨁ j : ℤ, M j) → (⨁ j : ℤ, M j)),
      IsGradedAction act →
      ∀ (f : MvPolynomial σ K) (m : ⨁ j : ℤ, M j),
        weightEulerOp K M (act f m) =
          act (eulerDeriv K σ f) m + act f (weightEulerOp K M m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l m
    constructor
    · intro heig
      refine ⟨m l, ?_⟩
      apply DFinsupp.ext
      intro j
      by_cases hjl : j = l
      · subst hjl
        simp
      · rw [DirectSum.of_eq_of_ne _ _ _ hjl]
        have hcoord := congrArg (fun z : ⨁ i : ℤ, M i => z j) heig
        rw [weightEulerOp_apply_coord, DirectSum.smul_apply] at hcoord
        have hsub : ((j - l : ℤ) : K) • m j = 0 := by
          rw [Int.cast_sub, sub_smul, hcoord, sub_self]
        have hne : ((j - l : ℤ) : K) ≠ 0 :=
          Int.cast_ne_zero.mpr (sub_ne_zero.mpr hjl)
        exact (smul_eq_zero.mp hsub).resolve_left hne
    · rintro ⟨x, rfl⟩
      unfold weightEulerOp
      rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
      simp
  · intro T hT
    apply DirectSum.linearMap_ext
    intro l
    ext x
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, hT l x]
    unfold weightEulerOp
    rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
    simp
  · intro σ _ act hact f m
    rcases hact with ⟨hadd_f, hadd_m, hsmul_f, hdeg⟩
    have hact_zero_m : ∀ g, act g 0 = 0 := fun g =>
      map_zero (AddMonoidHom.mk' (act g) (hadd_m g))
    have hact_sum_f : ∀ (s : Finset ℕ) (g : ℕ → MvPolynomial σ K) (z : ⨁ j : ℤ, M j),
        act (∑ d ∈ s, g d) z = ∑ d ∈ s, act (g d) z := fun s g z =>
      map_sum (AddMonoidHom.mk' (fun p => act p z) (fun p₁ p₂ => hadd_f p₁ p₂ z)) g s
    have hhom_case : ∀ (d : ℕ) (g : MvPolynomial σ K), g.IsHomogeneous d →
        ∀ (z : ⨁ j : ℤ, M j),
          weightEulerOp K M (act g z) =
            act (eulerDeriv K σ g) z + act g (weightEulerOp K M z) := by
      intro d g hg z
      induction z using DirectSum.induction_on with
      | zero =>
        simp [hact_zero_m]
      | of l x =>
        rcases hdeg d g hg l x with ⟨y, hy⟩
        rw [hy, part1_euler_homogeneous d g hg, hsmul_f, hy]
        have hL : weightEulerOp K M (DirectSum.of M (l + d) y) =
            ((l + d : ℤ) : K) • DirectSum.of M (l + d) y := by
          unfold weightEulerOp
          rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
          simp
        have hR : weightEulerOp K M (DirectSum.of M l x) =
            (l : K) • DirectSum.of M l x := by
          unfold weightEulerOp
          rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
          simp
        have hact_l : act g ((l : K) • DirectSum.of M l x) =
            (l : K) • DirectSum.of M (l + d) y := by
          rw [Int.cast_smul_eq_zsmul K l (DirectSum.of M l x),
              add_map_zsmul (act g) (hadd_m g), hy, ← Int.cast_smul_eq_zsmul K l]
        rw [hL, hR, hact_l]
        rw [Int.cast_add, Int.cast_natCast, add_smul, add_comm]
      | add z₁ z₂ ih₁ ih₂ =>
        rw [hadd_m, map_add, ih₁, ih₂, hadd_m, map_add, hadd_m]
        abel
    rw [← sum_homogeneousComponent f, hact_sum_f, map_sum, map_sum, hact_sum_f, hact_sum_f,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact hhom_case d _ (homogeneousComponent_isHomogeneous d f) m

/-! ### Part 5: Positive characteristic counterexample -/

private lemma part5_charP_counterexample {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : Nat.Prime p) :
    eulerDeriv K (Fin 1) ((X 0 : MvPolynomial (Fin 1) K) ^ p) = 0 ∧
    ¬ ((X 0 : MvPolynomial (Fin 1) K) ^ p).IsHomogeneous 0 := by
  have hhom_p : ((X 0 : MvPolynomial (Fin 1) K) ^ p).IsHomogeneous p := by
    simpa [one_mul] using (isHomogeneous_X K (0 : Fin 1)).pow p
  refine ⟨?_, ?_⟩
  · rw [part1_euler_homogeneous p _ hhom_p, CharP.cast_eq_zero K p, zero_smul]
  · intro hhom_0
    have hne : (X 0 : MvPolynomial (Fin 1) K) ^ p ≠ 0 := by
      intro h0
      have hc := congrArg (coeff (Finsupp.single (0 : Fin 1) p)) h0
      rw [X_pow_eq_monomial, coeff_monomial, if_pos rfl, coeff_zero] at hc
      exact one_ne_zero hc
    have hpeq : p = 0 := hhom_p.inj_right hhom_0 hne
    exact hp.ne_zero hpeq

end OMA.P_mo_121246

theorem OMA.solution : type_of% @OMA.S_mo_121246.main :=
  ⟨fun _ _ _ _ d f hf => OMA.P_mo_121246.part1_euler_homogeneous d f hf,
   fun _ _ _ _ I hI => OMA.P_mo_121246.part2_cone_euler I hI,
   fun _ _ => OMA.P_mo_121246.part3_plucker24,
   fun _ _ _ M _ _ => OMA.P_mo_121246.part4_charZero_weights M,
   fun _ _ p _ hp => OMA.P_mo_121246.part5_charP_counterexample p hp⟩
