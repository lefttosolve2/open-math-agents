import OMAStatements.S_mo_289073

-- Source: https://mathoverflow.net/questions/289073
-- Credit: @magician-blue

namespace OMA.KacQuasifree

open S_mo_289073 in
/-- A presentation of an algebraic subgroup uses finitely many matrix equations. -/
theorem exists_finite_equations {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hG : IsAlgebraicSubgroup K n G) :
    ∃ P : Finset (MvPolynomial (Fin n × Fin n) K), ∀ g : Matrix.GeneralLinearGroup (Fin n) K,
      g ∈ G ↔ ∀ f ∈ P, MvPolynomial.eval
        (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2) f = 0 := by
  obtain ⟨S, hS⟩ := hG
  obtain ⟨P, hP⟩ := (Ideal.span S).fg_of_isNoetherianRing
  refine ⟨P, fun g => ?_⟩
  let evaluation := MvPolynomial.eval (fun p : Fin n × Fin n =>
    (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
  rw [hS g]
  change S ⊆ (↑(RingHom.ker evaluation) : Set (MvPolynomial (Fin n × Fin n) K)) ↔
    (↑P : Set _) ⊆ (↑(RingHom.ker evaluation) : Set (MvPolynomial (Fin n × Fin n) K))
  change Ideal.span (P : Set _) = Ideal.span S at hP
  rw [← Ideal.span_le, ← Ideal.span_le, hP]

/-- A coordinate equation for a fixed vector, with entries taken from a row or column. -/
noncomputable def fixedVectorEquation {K : Type} [Field K] {n : ℕ} (x : Fin n → K) (i : Fin n)
    (entry : Fin n → Fin n × Fin n) : MvPolynomial (Fin n × Fin n) K :=
  (∑ j, MvPolynomial.X (entry j) * MvPolynomial.C (x j)) - MvPolynomial.C (x i)

theorem fixedVectorEquation_totalDegree_le_one {K : Type} [Field K] {n : ℕ}
    (x : Fin n → K) (i : Fin n) (entry : Fin n → Fin n × Fin n) :
    (fixedVectorEquation x i entry).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_sub_C_le _ _).trans
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  simpa [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C] using
    MvPolynomial.totalDegree_mul (MvPolynomial.X (entry j)) (MvPolynomial.C (x j))

open S_mo_289073 in
theorem stdAct_eq_self_iff_fixedVectorEquation {K : Type} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (x : Fin n → K) :
    stdAct g x = x ↔ ∀ i, MvPolynomial.eval
      (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
      (fixedVectorEquation x i fun j => (i, j)) = 0 := by
  rw [funext_iff]
  simp [stdAct, fixedVectorEquation, Matrix.mulVec, dotProduct, sub_eq_zero]

open S_mo_289073 in
theorem dualAct_eq_self_iff_fixedVectorEquation {K : Type} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) (x : Fin n → K) :
    dualAct g x = x ↔ ∀ i, MvPolynomial.eval
      (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
      (fixedVectorEquation x i fun j => (j, i)) = 0 := by
  let a := Matrix.transpose (g : Matrix (Fin n) (Fin n) K)
  let b := Matrix.transpose ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hab : a * b = 1 := by
    dsimp [a, b]
    rw [← Matrix.transpose_mul, g.inv_mul, Matrix.transpose_one]
  have hba : b * a = 1 := by
    dsimp [a, b]
    rw [← Matrix.transpose_mul, g.mul_inv, Matrix.transpose_one]
  have hfixed : dualAct g x = x ↔ a.mulVec x = x := by
    change b.mulVec x = x ↔ a.mulVec x = x
    constructor
    · intro h
      calc
        a.mulVec x = a.mulVec (b.mulVec x) := congrArg a.mulVec h.symm
        _ = x := by rw [Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
    · intro h
      calc
        b.mulVec x = b.mulVec (a.mulVec x) := congrArg b.mulVec h.symm
        _ = x := by rw [Matrix.mulVec_mulVec, hba, Matrix.one_mulVec]
  rw [hfixed, funext_iff]
  simp [a, fixedVectorEquation, Matrix.mulVec, dotProduct, sub_eq_zero]

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/LinearAlgebra/Basis/DiagonalTorus/Basic.lean#L382
private theorem exists_zpow_ne_one (K : Type*) [Field K] [Infinite K] {d : ℤ} (hd : d ≠ 0) :
    ∃ u : Kˣ, u ^ d ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hsub : (Set.univ : Set K) ⊆ insert 0 ↑(Polynomial.nthRootsFinset d.natAbs (1 : K)) := by
    intro x _
    rcases eq_or_ne x 0 with rfl | hx
    · exact Set.mem_insert _ _
    · have hu : Units.mk0 x hx ^ d.natAbs = 1 := pow_natAbs_eq_one.mpr (hcon _)
      exact Set.mem_insert_of_mem _ (by
        simpa [Polynomial.mem_nthRootsFinset hpos] using congrArg Units.val hu)
  exact Set.infinite_univ
    (((Polynomial.nthRootsFinset d.natAbs (1 : K)).finite_toSet.insert 0).subset hsub)

private def unitPowerCharacter (K : Type*) [Field K] (m : ℤ) : Kˣ →* K where
  toFun t := ((t ^ m : Kˣ) : K)
  map_one' := by simp
  map_mul' u v := by rw [mul_zpow, Units.val_mul]

private theorem unitPowerCharacter_injective (K : Type*) [Field K] [Infinite K] :
    Function.Injective (unitPowerCharacter K) := by
  intro m n h
  by_contra hne
  obtain ⟨t, ht⟩ := exists_zpow_ne_one K (sub_ne_zero.mpr hne)
  have heq : t ^ m = t ^ n := Units.ext (DFunLike.congr_fun h t)
  exact ht (by rw [zpow_sub, heq, mul_inv_cancel])

private def monomialWeight {ι : Type*} [Fintype ι] (a : ι → ℤ) (d : ι →₀ ℕ) : ℤ :=
  ∑ i, a i * (d i : ℤ)

private theorem eval_cocharacter_eq_zero_iff {ι K : Type*} [Fintype ι] [Field K] [Infinite K]
    (a : ι → ℤ) (p : MvPolynomial ι K) :
    (∀ t : Kˣ, MvPolynomial.eval (fun i => ((t ^ a i : Kˣ) : K)) p = 0) ↔
      ∀ d ∈ p.support, ∑ e ∈ p.support with monomialWeight a e = monomialWeight a d,
        p.coeff e = 0 := by
  classical
  let w := monomialWeight a
  let c : ℤ → K := fun j => ∑ d ∈ p.support with w d = j, p.coeff d
  let s := p.support.image w
  have heval (t : Kˣ) :
      MvPolynomial.eval (fun i => ((t ^ a i : Kˣ) : K)) p =
        ∑ j ∈ s, c j * unitPowerCharacter K j t := by
    rw [MvPolynomial.eval_eq']
    have hprod (d : ι →₀ ℕ) (b : Finset ι) :
        (∏ i ∈ b, (((t ^ a i : Kˣ) : K) ^ d i)) =
          ((t ^ (∑ i ∈ b, a i * (d i : ℤ)) : Kˣ) : K) := by
      induction b using Finset.induction_on with
      | empty => simp
      | @insert i b hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add, Units.val_mul,
          zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    calc
      _ = ∑ d ∈ p.support, p.coeff d * unitPowerCharacter K (w d) t :=
        Finset.sum_congr rfl fun d _ => congrArg (p.coeff d * ·) (hprod d Finset.univ)
      _ = ∑ j ∈ s, ∑ d ∈ p.support with w d = j, p.coeff d * unitPowerCharacter K (w d) t :=
        (Finset.sum_fiberwise_of_maps_to
          (fun d hd => Finset.mem_image_of_mem w hd) _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show c j = ∑ d ∈ p.support with w d = j, p.coeff d from rfl, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2]
  have hli : LinearIndependent K (fun j : ℤ => (unitPowerCharacter K j : Kˣ → K)) :=
    (linearIndependent_monoidHom Kˣ K).comp _ (unitPowerCharacter_injective K)
  constructor
  · intro h d hd
    have hs : ∑ j ∈ s, c j • (unitPowerCharacter K j : Kˣ → K) = 0 := by
      ext t
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← heval] using h t
    exact linearIndependent_iff'.mp hli s c hs (w d) (Finset.mem_image_of_mem w hd)
  · intro h t
    rw [heval]
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
    rw [show c (w d) = 0 from h d hd, zero_mul]

private theorem exists_finite_cocharacter_patterns (ι : Type*) [Fintype ι] (D : ℕ) :
    ∃ A : Finset (ι → ℤ), (∀ a ∈ A, a ≠ 0) ∧
      ∀ a : ι → ℤ, a ≠ 0 → ∃ b ∈ A,
        ∀ d e : ι →₀ ℕ, (∀ i, d i ≤ D) → (∀ i, e i ≤ D) →
          (monomialWeight a d = monomialWeight a e ↔
            monomialWeight b d = monomialWeight b e) := by
  classical
  let B := {d : ι →₀ ℕ // ∀ i, d i ≤ D}
  have : Finite B := Finite.of_injective
    (fun (d : B) (i : ι) => (⟨d.1 i, Nat.lt_succ_of_le (d.2 i)⟩ : Fin (D + 1)))
    (fun _ _ h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))
  let pattern : {a : ι → ℤ // a ≠ 0} → B → B → Bool :=
    fun a d e => decide (monomialWeight a.1 d.1 = monomialWeight a.1 e.1)
  have hex (p : Set.range pattern) : ∃ a, pattern a = p.1 := p.2
  choose representative hrepresentative using hex
  let := Fintype.ofFinite (Set.range pattern)
  refine ⟨Finset.univ.image (fun p => (representative p).1), ?_, ?_⟩
  · intro a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    exact (representative p).2
  · intro a ha
    let p : Set.range pattern := ⟨pattern ⟨a, ha⟩, Set.mem_range_self _⟩
    refine ⟨(representative p).1, Finset.mem_image_of_mem _ (Finset.mem_univ p), ?_⟩
    intro d e hd he
    have h := congrFun (congrFun (hrepresentative p) (⟨d, hd⟩ : B)) (⟨e, he⟩ : B)
    change decide (_ = _) = decide (_ = _) at h
    exact decide_eq_decide.mp h.symm

/-- Bounded-degree equations on a diagonal torus detect cocharacters in a finite list
depending only on the number of variables and the degree bound. -/
theorem exists_finite_cocharacters (ι : Type*) [Fintype ι] (D : ℕ) :
    ∃ A : Finset (ι → ℤ), (∀ a ∈ A, a ≠ 0) ∧
      ∀ a : ι → ℤ, a ≠ 0 → ∃ b ∈ A,
        ∀ (K : Type) [Field K] [Infinite K] (p : MvPolynomial ι K), p.totalDegree ≤ D →
          ((∀ t : Kˣ, MvPolynomial.eval (fun i => ((t ^ a i : Kˣ) : K)) p = 0) ↔
            ∀ t : Kˣ, MvPolynomial.eval (fun i => ((t ^ b i : Kˣ) : K)) p = 0) := by
  classical
  obtain ⟨A, hA, hpattern⟩ := exists_finite_cocharacter_patterns ι D
  refine ⟨A, hA, fun a ha => ?_⟩
  obtain ⟨b, hb, hweight⟩ := hpattern a ha
  refine ⟨b, hb, fun K _ _ p hp => ?_⟩
  have hbound (d : ι →₀ ℕ) (hd : d ∈ p.support) (i : ι) : d i ≤ D :=
    (MvPolynomial.monomial_le_degreeOf i hd).trans ((p.degreeOf_le_totalDegree i).trans hp)
  rw [eval_cocharacter_eq_zero_iff, eval_cocharacter_eq_zero_iff]
  have hf (d : ι →₀ ℕ) (hd : d ∈ p.support) :
      (p.support.filter fun e => monomialWeight a e = monomialWeight a d) =
        p.support.filter fun e => monomialWeight b e = monomialWeight b d := by
    ext e
    simp only [Finset.mem_filter]
    exact and_congr_right fun he => hweight e d (hbound e he) (hbound d hd)
  exact forall₂_congr fun d hd => by rw [hf d hd]

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Algebra/MvPolynomial/Degrees.lean#L91
private theorem totalDegree_substitute_le {ι κ K : Type*} [Field K]
    (p : MvPolynomial ι K) (f : ι → MvPolynomial κ K) {D : ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ D) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree * D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [← MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans
    ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  calc
    ∑ i ∈ s.support, (f i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i * D :=
      Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ (hf i))
    _ = (s.sum fun _ e => e) * D := by
      simpa only [Finsupp.sum] using (Finsupp.sum_mul D s (f := fun _ e => e)).symm
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hs)

private noncomputable def diagonalConjugationForms {K : Type} [Field K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) : Fin n × Fin n → MvPolynomial (Fin n) K :=
  fun p => ∑ i, MvPolynomial.C (P p.1 i * Q i p.2) * MvPolynomial.X i

private theorem diagonalConjugationForms_totalDegree_le_one {K : Type} [Field K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (p : Fin n × Fin n) :
    (diagonalConjugationForms P Q p).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] using
    MvPolynomial.totalDegree_mul (MvPolynomial.C (P p.1 i * Q i p.2)) (MvPolynomial.X i)

private theorem eval_diagonalConjugationForms {K : Type} [Field K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (t : Fin n → K)
    (f : MvPolynomial (Fin n × Fin n) K) :
    MvPolynomial.eval t (MvPolynomial.aeval (diagonalConjugationForms P Q) f) =
      MvPolynomial.eval (fun p => (P * Matrix.diagonal t * Q) p.1 p.2) f := by
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_comp_left]
  have hc : (MvPolynomial.eval t).comp MvPolynomial.C = RingHom.id K := by ext x; simp
  have hf : (⇑(MvPolynomial.eval t) ∘ diagonalConjugationForms P Q) =
      fun p => (P * Matrix.diagonal t * Q) p.1 p.2 := by
    ext p
    change MvPolynomial.eval t (diagonalConjugationForms P Q p) =
      ∑ i, (P * Matrix.diagonal t) p.1 i * Q i p.2
    simp [diagonalConjugationForms, Matrix.mul_diagonal, mul_comm, mul_left_comm]
  rw [hc, hf]
  rfl

/-- The same finite list applies after an arbitrary change of basis in the matrix equations. -/
theorem exists_finite_conjugate_cocharacters (n D : ℕ) :
    ∃ A : Finset (Fin n → ℤ), (∀ a ∈ A, a ≠ 0) ∧
      ∀ a : Fin n → ℤ, a ≠ 0 → ∃ b ∈ A,
        ∀ (K : Type) [Field K] [Infinite K] (P Q : Matrix (Fin n) (Fin n) K)
          (p : MvPolynomial (Fin n × Fin n) K), p.totalDegree ≤ D →
          ((∀ t : Kˣ, MvPolynomial.eval
              (fun i => (P * Matrix.diagonal (fun j => ((t ^ a j : Kˣ) : K)) * Q) i.1 i.2)
              p = 0) ↔
            ∀ t : Kˣ, MvPolynomial.eval
              (fun i => (P * Matrix.diagonal (fun j => ((t ^ b j : Kˣ) : K)) * Q) i.1 i.2)
              p = 0) := by
  obtain ⟨A, hA, hreplace⟩ := exists_finite_cocharacters (Fin n) D
  refine ⟨A, hA, fun a ha => ?_⟩
  obtain ⟨b, hb, hweight⟩ := hreplace a ha
  refine ⟨b, hb, fun K _ _ P Q p hp => ?_⟩
  have hd : (MvPolynomial.aeval (diagonalConjugationForms P Q) p).totalDegree ≤ D := by
    simpa using (totalDegree_substitute_le p _ (diagonalConjugationForms_totalDegree_le_one P Q)).trans
      (Nat.mul_le_mul_right 1 hp)
  simpa only [eval_diagonalConjugationForms] using hweight K _ hd

private noncomputable def conjugateCocharacter {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (a : Fin n → ℤ) (t : Kˣ) :
    Matrix.GeneralLinearGroup (Fin n) K :=
  P * Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal (fun i => ((t ^ a i : Kˣ) : K)))
    (by rw [Matrix.det_diagonal, IsUnit.prod_univ_iff]; exact fun i => (t ^ a i).isUnit) * P⁻¹

open S_mo_289073 in
/-- The quantified exponent vector in quasifreeness can be taken from a fixed finite list.
The equation hypothesis for the action is satisfied by both coordinate actions. -/
theorem exists_finite_quasifree_test (n D : ℕ) :
    ∃ A : Finset (Fin n → ℤ), (∀ a ∈ A, a ≠ 0) ∧
      ∀ (K : Type) [Field K] [Infinite K]
        (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
        (S : Set (MvPolynomial (Fin n × Fin n) K))
        (act : Matrix.GeneralLinearGroup (Fin n) K → (Fin n → K) → Fin n → K)
        (x : Fin n → K) (E : Fin n → (Fin n → Fin n × Fin n)),
        (∀ g : Matrix.GeneralLinearGroup (Fin n) K, g ∈ G ↔
          ∀ f ∈ S, MvPolynomial.eval (fun i => (g : Matrix (Fin n) (Fin n) K) i.1 i.2) f = 0) →
        (∀ g : Matrix.GeneralLinearGroup (Fin n) K, act g x = x ↔
          ∀ i, MvPolynomial.eval (fun j => (g : Matrix (Fin n) (Fin n) K) j.1 j.2)
            (fixedVectorEquation x i (E i)) = 0) →
        (∀ f ∈ S, f.totalDegree ≤ D) → 1 ≤ D →
        (IsQuasifree G act x ↔ ¬ ∃ (P : Matrix.GeneralLinearGroup (Fin n) K) (a : Fin n → ℤ), a ∈ A ∧
          ∀ t : Kˣ, ∃ g ∈ G,
            (g : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) *
              Matrix.diagonal (fun i => ((t ^ a i : Kˣ) : K)) *
              ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
            act g x = x) := by
  obtain ⟨A, hA, hreplace⟩ := exists_finite_conjugate_cocharacters n D
  refine ⟨A, hA, fun K _ _ G S act x E hG hact hD h1 => ?_⟩
  have htest (P : Matrix.GeneralLinearGroup (Fin n) K) (a : Fin n → ℤ) (t : Kˣ) :
      (∃ g ∈ G,
        (g : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) *
          Matrix.diagonal (fun i => ((t ^ a i : Kˣ) : K)) *
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
        act g x = x) ↔ conjugateCocharacter P a t ∈ G ∧ act (conjugateCocharacter P a t) x = x := by
    constructor
    · rintro ⟨g, hg, hmatrix, hfix⟩
      have heq : g = conjugateCocharacter P a t := Units.ext hmatrix
      exact heq ▸ ⟨hg, hfix⟩
    · rintro ⟨hg, hfix⟩
      exact ⟨_, hg, rfl, hfix⟩
  constructor
  · intro h ⟨P, a, ha, hP⟩
    exact h ⟨P, a, hA a ha, hP⟩
  · intro h ⟨P, a, ha, hP⟩
    obtain ⟨b, hb, heval⟩ := hreplace a ha
    let Pmat : Matrix (Fin n) (Fin n) K := P
    let Qmat : Matrix (Fin n) (Fin n) K := (P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K)
    have hpolynomial (f : MvPolynomial (Fin n × Fin n) K) (hf : f.totalDegree ≤ D) :
        (∀ t : Kˣ, MvPolynomial.eval
          (fun i => (conjugateCocharacter P a t : Matrix (Fin n) (Fin n) K) i.1 i.2) f = 0) ↔
        (∀ t : Kˣ, MvPolynomial.eval
          (fun i => (conjugateCocharacter P b t : Matrix (Fin n) (Fin n) K) i.1 i.2) f = 0) :=
      heval K Pmat Qmat f hf
    have hall (t : Kˣ) := (htest P a t).mp (hP t)
    refine h ⟨P, b, hb, fun t => (htest P b t).mpr ⟨(hG _).mpr ?_, (hact _).mpr ?_⟩⟩
    · intro f hf
      exact (hpolynomial f (hD f hf)).mp (fun u => (hG _).mp (hall u).1 f hf) t
    · intro i
      exact (hpolynomial _ ((fixedVectorEquation_totalDegree_le_one x i (E i)).trans h1)).mp
        (fun u => (hact _).mp (hall u).2 i) t

private theorem matrix_pow_dimension_eq_zero_of_nilpotent {K : Type} [Field K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : IsNilpotent N) : N ^ n = 0 := by
  let e := (Matrix.toLinAlgEquiv' :
    Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K))
  have hc := (hN.map e).charpoly_eq_X_pow_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hc
  have h := LinearMap.aeval_self_charpoly (e N)
  rw [hc, map_pow, Polynomial.aeval_X] at h
  exact e.injective (by simpa only [map_pow, map_zero] using h)

private noncomputable def binomialPolynomial (K : Type) [Field K] (j : ℕ) : Polynomial K :=
  Polynomial.C ((j.factorial : K)⁻¹) * descPochhammer K j

private theorem binomialPolynomial_eval_natCast {K : Type} [Field K] (m j : ℕ)
    (hj : (j.factorial : K) ≠ 0) : (binomialPolynomial K j).eval (m : K) = (m.choose j : K) := by
  simp only [binomialPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hj, one_mul]

private theorem binomialPolynomial_natDegree_le (K : Type) [Field K] (j : ℕ) :
    (binomialPolynomial K j).natDegree ≤ j := by
  simpa only [binomialPolynomial, Polynomial.natDegree_C, descPochhammer_natDegree, zero_add] using
    (Polynomial.natDegree_mul_le (p := Polynomial.C ((j.factorial : K)⁻¹))
      (q := descPochhammer K j))

private noncomputable def unipotentPathEntries {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) (Polynomial K) :=
  fun i l => ∑ j ∈ Finset.range (n + 1), binomialPolynomial K j * Polynomial.C ((N ^ j) i l)

private theorem unipotentPathEntries_natDegree_le {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (i l : Fin n) :
    (unipotentPathEntries N i l).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have h := Polynomial.natDegree_mul_le (p := binomialPolynomial K j)
    (q := Polynomial.C ((N ^ j) i l))
  exact (h.trans (by simpa using binomialPolynomial_natDegree_le K j)).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

private theorem eval_unipotentPathEntries {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (t : K) :
    (unipotentPathEntries N).map (Polynomial.eval t) =
      ∑ j ∈ Finset.range (n + 1), (binomialPolynomial K j).eval t • N ^ j := by
  ext i l
  simp [unipotentPathEntries, Polynomial.eval_finsetSum, Matrix.sum_apply]

private theorem eval_unipotentPathEntries_natCast {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (hN : N ^ n = 0)
    (hfac : ∀ j ≤ n, (j.factorial : K) ≠ 0) (m : ℕ) :
    (unipotentPathEntries N).map (Polynomial.eval (m : K)) = (N + 1) ^ m := by
  rw [eval_unipotentPathEntries, (Commute.one_right N).add_pow]
  let f (j : ℕ) : Matrix (Fin n) (Fin n) K := (m.choose j : K) • N ^ j
  have hleft : ∑ j ∈ Finset.range (n + 1), (binomialPolynomial K j).eval (m : K) • N ^ j =
      ∑ j ∈ Finset.range (n + 1), f j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [binomialPolynomial_eval_natCast m j (hfac j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))]
  have hright : ∑ j ∈ Finset.range (m + 1), N ^ j * (1 : Matrix (Fin n) (Fin n) K) ^ (m - j) *
        (m.choose j : Matrix (Fin n) (Fin n) K) = ∑ j ∈ Finset.range (m + 1), f j := by
    simp only [f, one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
  rw [hleft, hright]
  let L := Finset.range (max m n + 1)
  have hn : ∑ j ∈ Finset.range (n + 1), f j = ∑ j ∈ L, f j := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right m n))) fun j _ hj => ?_
    have hn' : n < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
    simp [f, pow_eq_zero_of_le hn'.le hN]
  have hm : ∑ j ∈ Finset.range (m + 1), f j = ∑ j ∈ L, f j := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left m n))) fun j _ hj => ?_
    have hm' : m < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
    simp [f, Nat.choose_eq_zero_of_lt hm']
  exact hn.trans hm.symm

private theorem eval_unipotentPathEntries_sub_one_nilpotent {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (hN : IsNilpotent N) (t : K) :
    IsNilpotent ((unipotentPathEntries N).map (Polynomial.eval t) - 1) := by
  rw [eval_unipotentPathEntries, Finset.sum_range_succ']
  have hzero : (binomialPolynomial K 0).eval t = 1 := by simp [binomialPolynomial]
  rw [hzero, pow_zero, one_smul, add_sub_cancel_right]
  let f (j : ℕ) : Matrix (Fin n) (Fin n) K := (binomialPolynomial K (j + 1)).eval t • N ^ j
  have hsum : ∑ j ∈ Finset.range n, (binomialPolynomial K (j + 1)).eval t • N ^ (j + 1) =
      (∑ j ∈ Finset.range n, f j) * N := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [f, smul_mul_assoc, pow_succ]
  rw [hsum]
  have hc : Commute N (∑ j ∈ Finset.range n, f j) := by
    apply Commute.sum_right
    intro j _
    simp only [f, Algebra.smul_def]
    have hc' : Commute (algebraMap K (Matrix (Fin n) (Fin n) K)
        ((binomialPolynomial K (j + 1)).eval t)) N :=
      Algebra.commutes _ _
    exact hc'.symm.mul_right ((Commute.refl N).pow_right j)
  obtain ⟨m, hm⟩ := hN
  exact ⟨m, by rw [hc.symm.mul_pow, hm, mul_zero]⟩

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Algebra/MvPolynomial/Degrees.lean#L91
private theorem natDegree_substitute_le {ι K : Type*} [Field K]
    (f : ι → Polynomial K) (p : MvPolynomial ι K) {D : ℕ}
    (hf : ∀ i, (f i).natDegree ≤ D) :
    (MvPolynomial.eval₂ Polynomial.C f p).natDegree ≤ p.totalDegree * D := by
  rw [MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ i ∈ s.support, (f i ^ s i).natDegree ≤ ∑ i ∈ s.support, s i * D :=
      Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
        (Nat.mul_le_mul_left _ (hf i))
    _ = (s.sum fun _ e => e) * D := by
      simpa only [Finsupp.sum] using (Finsupp.sum_mul D s (f := fun _ e => e)).symm
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hs)

private theorem eval_substitute_univariate {ι K : Type*} [Field K]
    (f : ι → Polynomial K) (p : MvPolynomial ι K) (t : K) :
    (MvPolynomial.eval₂ Polynomial.C f p).eval t =
      MvPolynomial.eval (fun i => (f i).eval t) p := by
  change Polynomial.evalRingHom t _ = _
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext x; simp
  rw [hc]
  rfl

private theorem univariate_eq_zero_of_eval_range {K : Type} [Field K] {D : ℕ}
    (hcast : Set.InjOn (fun m : ℕ => (m : K)) (Set.Iic D))
    (p : Polynomial K) (hp : p.natDegree ≤ D)
    (h : ∀ m ≤ D, p.eval (m : K) = 0) : p = 0 := by
  classical
  by_contra hne
  let T := (Finset.range (D + 1)).image fun m : ℕ => (m : K)
  have hcard : T.card = D + 1 := by
    dsimp [T]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact hcast.mono (fun m hm => Nat.le_of_lt_succ (Finset.mem_range.mp hm))
  have hroots : T.val ⊆ p.roots := by
    intro t ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr ht)
    exact (Polynomial.mem_roots hne).mpr (h m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
  have hd := Polynomial.card_le_degree_of_subset_roots hroots
  omega

/-- The powers of a unipotent element in a bounded-degree matrix group interpolate to a
polynomial path inside the group in characteristic zero or sufficiently large characteristic. -/
theorem exists_polynomial_path_of_unipotent {K : Type} [Field K] {p n D : ℕ} [CharP K p]
    (hp : p = 0 ∨ (D + 1) * n < p)
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (S : Set (MvPolynomial (Fin n × Fin n) K))
    (hG : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval (fun i => (g : Matrix (Fin n) (Fin n) K) i.1 i.2) f = 0)
    (hD : ∀ f ∈ S, f.totalDegree ≤ D)
    {g : Matrix.GeneralLinearGroup (Fin n) K} (hg : g ∈ G)
    (hu : IsNilpotent ((g : Matrix (Fin n) (Fin n) K) - 1)) :
    ∃ (A : Matrix (Fin n) (Fin n) (Polynomial K)) (γ : K → G),
      γ 0 = 1 ∧ (γ 1 : Matrix.GeneralLinearGroup (Fin n) K) = g ∧
      ∀ t, ((γ t : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        A.map (Polynomial.eval t) := by
  let N : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K) - 1
  let A := unipotentPathEntries N
  have hcast : Set.InjOn (fun m : ℕ => (m : K)) (Set.Iic ((D + 1) * n)) := by
    rcases hp with rfl | hp
    · let := CharP.charP_to_charZero K
      exact Nat.cast_injective.injOn
    · exact (CharP.natCast_injOn_Iio K p).mono fun _ hm => lt_of_le_of_lt hm hp
  have hn : n ≤ (D + 1) * n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hfac (j : ℕ) (hj : j ≤ n) : (j.factorial : K) ≠ 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      refine mul_ne_zero ?_ (ih (Nat.le_of_succ_le hj))
      intro hz
      have h := hcast (hj.trans hn) (Nat.zero_le _) (by simpa using hz)
      omega
  have hpow (m : ℕ) : A.map (Polynomial.eval (m : K)) =
      ((g ^ m : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    rw [eval_unipotentPathEntries_natCast N (matrix_pow_dimension_eq_zero_of_nilpotent hu) hfac,
      show N + 1 = (g : Matrix (Fin n) (Fin n) K) from sub_add_cancel _ _, Units.val_pow_eq_pow_val]
  let lift (t : K) : Matrix.GeneralLinearGroup (Fin n) K :=
    (show IsUnit (A.map (Polynomial.eval t)) from by
      have h := (eval_unipotentPathEntries_sub_one_nilpotent N hu t).isUnit_add_one
      simpa only [sub_add_cancel] using h).unit
  have hval (t : K) : (lift t : Matrix (Fin n) (Fin n) K) = A.map (Polynomial.eval t) :=
    IsUnit.unit_spec _
  have hin (t : K) : lift t ∈ G := by
    apply (hG _).mpr
    intro f hf
    rw [hval]
    let q := MvPolynomial.eval₂ Polynomial.C (fun i => A i.1 i.2) f
    have hq_eval (u : K) : q.eval u =
        MvPolynomial.eval (fun i => (A.map (Polynomial.eval u)) i.1 i.2) f := by
      exact eval_substitute_univariate (fun i : Fin n × Fin n => A i.1 i.2) f u
    have hq : q.natDegree ≤ (D + 1) * n :=
      (natDegree_substitute_le (fun i : Fin n × Fin n => A i.1 i.2) f
        (fun i => unipotentPathEntries_natDegree_le N i.1 i.2)).trans
        (Nat.mul_le_mul_right n ((hD f hf).trans (Nat.le_succ D)))
    have hzero : q = 0 := by
      apply univariate_eq_zero_of_eval_range hcast q hq
      intro m _
      rw [hq_eval, hpow m]
      exact (hG _).mp (G.pow_mem hg m) f hf
    rw [← hq_eval, hzero, Polynomial.eval_zero]
  refine ⟨A, fun t => ⟨lift t, hin t⟩, ?_, ?_, hval⟩
  · apply Subtype.ext
    apply Units.ext
    rw [hval, ← Nat.cast_zero, hpow 0, pow_zero]
    rfl
  · apply Units.ext
    rw [hval, ← Nat.cast_one, hpow 1, pow_one]

/-- A polynomial curve over an infinite field has prime vanishing ideal. This gives the
irreducibility of the closure of the path through a unipotent element. -/
theorem isPrime_vanishingIdeal_polynomial_curve {ι K : Type*} [Field K] [Infinite K]
    (f : ι → Polynomial K) :
    (MvPolynomial.vanishingIdeal K (Set.range fun t : K => fun i => (f i).eval t)).IsPrime := by
  let φ := MvPolynomial.eval₂Hom Polynomial.C f
  suffices MvPolynomial.vanishingIdeal K (Set.range fun t : K => fun i => (f i).eval t) =
      RingHom.ker φ by rw [this]; exact RingHom.ker_isPrime φ
  ext p
  rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro h
    apply Polynomial.funext
    intro t
    change (MvPolynomial.eval₂ Polynomial.C f p).eval t = _
    rw [eval_substitute_univariate, Polynomial.eval_zero, ← MvPolynomial.aeval_eq_eval]
    exact h _ (Set.mem_range_self t)
  · intro h x ⟨t, ht⟩
    rw [← ht]
    rw [MvPolynomial.aeval_eq_eval, ← eval_substitute_univariate]
    change (φ p).eval t = 0
    rw [h, Polynomial.eval_zero]

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

private theorem formula_realize_iInf {L : Language} {α ι K : Type*} [Finite ι]
    [L.Structure K] (f : ι → L.Formula α) (v : α → K) :
    Formula.Realize (iInf f) v ↔ ∀ i, (f i).Realize v :=
  BoundedFormula.realize_iInf

private theorem formula_realize_iSup {L : Language} {α ι K : Type*} [Finite ι]
    [L.Structure K] (f : ι → L.Formula α) (v : α → K) :
    Formula.Realize (iSup f) v ↔ ∃ i, (f i).Realize v :=
  BoundedFormula.realize_iSup

/-- A list of (b) representatives is complete and has no repetitions modulo the orbit relation. -/
noncomputable def exactOrbitNumberFormula {L : Language} {α ι : Type*} [Finite ι]
    (good : L.Formula (α ⊕ ι)) (related : L.Formula ((α ⊕ ι) ⊕ ι)) (b : ℕ) :
    L.Formula α :=
  let point (i : Fin b) : α ⊕ ι → α ⊕ (Fin b × ι) := Sum.map id fun j => (i, j)
  let distinct (ij : {ij : Fin b × Fin b // ij.1 ≠ ij.2}) :
      ((α ⊕ ι) ⊕ ι) → α ⊕ (Fin b × ι) :=
    Sum.elim (point ij.1.1) (fun j => Sum.inr (ij.1.2, j))
  let covers (i : Fin b) : ((α ⊕ ι) ⊕ ι) → (α ⊕ (Fin b × ι)) ⊕ ι :=
    Sum.elim (fun w => Sum.inl (point i w)) Sum.inr
  Formula.iExs (Fin b × ι) <|
    (iInf fun i => good.relabel (point i)) ⊓
    ((iInf fun ij => (related.relabel (distinct ij)).not) ⊓
      Formula.iAlls ι ((good.relabel (Sum.map Sum.inl id)).imp
        (iSup fun i => related.relabel (covers i))))

theorem realize_exactOrbitNumberFormula {L : Language} {α ι K : Type*} [Finite ι]
    [L.Structure K] (good : L.Formula (α ⊕ ι)) (related : L.Formula ((α ⊕ ι) ⊕ ι))
    (v : α → K) (b : ℕ) :
    (exactOrbitNumberFormula good related b).Realize v ↔
      ∃ x : Fin b → (ι → K),
        (∀ i, good.Realize (Sum.elim v (x i))) ∧
        (∀ i j, i ≠ j → ¬ related.Realize (Sum.elim (Sum.elim v (x i)) (x j))) ∧
        (∀ y : ι → K, good.Realize (Sum.elim v y) →
          ∃ i, related.Realize (Sum.elim (Sum.elim v (x i)) y)) := by
  classical
  rw [exactOrbitNumberFormula, Formula.realize_iExs]
  let e := Equiv.curry (Fin b) ι K
  rw [Equiv.exists_congr_left e]
  apply exists_congr
  intro x
  simp only [Formula.realize_inf, formula_realize_iInf, formula_realize_iSup, Formula.realize_not,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel,
    Equiv.curry_symm_apply, e, Function.comp_def]
  have evalPoint (i : Fin b) :
      (fun z : α ⊕ ι => Sum.elim v (Function.uncurry x) (Sum.map id (fun j => (i, j)) z)) =
        Sum.elim v (x i) := by
    funext z
    cases z <;> rfl
  have evalDistinct (i j : Fin b) :
      (fun z : (α ⊕ ι) ⊕ ι => Sum.elim v (Function.uncurry x)
        (Sum.elim (Sum.map id (fun k => (i, k))) (fun k => Sum.inr (j, k)) z)) =
        Sum.elim (Sum.elim v (x i)) (x j) := by
    funext z
    cases z with
    | inl z => cases z <;> rfl
    | inr z => rfl
  have evalCovers (i : Fin b) (y : ι → K) :
      (fun z : (α ⊕ ι) ⊕ ι => Sum.elim (Sum.elim v (Function.uncurry x)) y
        (Sum.elim (fun w : α ⊕ ι => Sum.inl (Sum.map id (fun k => (i, k)) w)) Sum.inr z)) =
        Sum.elim (Sum.elim v (x i)) y := by
    funext z
    cases z with
    | inl z => cases z <;> rfl
    | inr z => rfl
  have evalNew (y : ι → K) :
      (fun z : α ⊕ ι => Sum.elim (Sum.elim v (Function.uncurry x)) y (Sum.map Sum.inl id z)) =
        Sum.elim v y := by
    funext z
    cases z <;> rfl
  simp only [evalPoint, evalDistinct, evalNew, evalCovers, Subtype.forall, Prod.forall]

/-- The list of representatives has the advertised length exactly when the orbit type is
equivalent to the corresponding finite ordinal. -/
theorem exactOrbitNumber_iff_exists_equiv {X O : Type*} (q : X → Prop) (r : X → X → Prop)
    (orbit : {x // q x} → O) (hs : Function.Surjective orbit)
    (hr : ∀ x y, r x.1 y.1 ↔ orbit x = orbit y) (b : ℕ) :
    (∃ x : Fin b → X, (∀ i, q (x i)) ∧
      (∀ i j, i ≠ j → ¬ r (x i) (x j)) ∧
      (∀ y, q y → ∃ i, r (x i) y)) ↔ Nonempty (Fin b ≃ O) := by
  classical
  constructor
  · rintro ⟨x, hx, hd, hc⟩
    let f (i : Fin b) := orbit ⟨x i, hx i⟩
    refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
    · intro i j hij
      by_contra hne
      exact hd i j hne ((hr ⟨x i, hx i⟩ ⟨x j, hx j⟩).mpr hij)
    · intro o
      obtain ⟨⟨y, hy⟩, ho⟩ := hs o
      obtain ⟨i, hi⟩ := hc y hy
      exact ⟨i, ((hr ⟨x i, hx i⟩ ⟨y, hy⟩).mp hi).trans ho⟩
  · rintro ⟨e⟩
    choose lift hlift using hs
    refine ⟨fun i => (lift (e i)).1, fun i => (lift (e i)).2, ?_, ?_⟩
    · intro i j hne hrel
      have heq := (hr (lift (e i)) (lift (e j))).mp hrel
      rw [hlift, hlift] at heq
      exact hne (e.injective heq)
    · intro y hy
      obtain ⟨i, hi⟩ := e.surjective (orbit ⟨y, hy⟩)
      exact ⟨i, (hr (lift (e i)) ⟨y, hy⟩).mpr ((hlift _).trans hi)⟩

open FirstOrder.Field FirstOrder.Ring in
/-- It suffices for a ring sentence to hold in the closures of prime fields of
unbounded characteristic. -/
theorem acf_zero_realize_of_large_prime_realize (φ : Language.ring.Sentence) (B : ℕ)
    (h : ∀ p : Nat.Primes, B < p.1 →
      letI : Fact p.1.Prime := ⟨p.2⟩
      letI := compatibleRingOfRing (AlgebraicClosure (ZMod p.1))
      φ.Realize (AlgebraicClosure (ZMod p.1))) :
    Theory.ACF 0 ⊨ᵇ φ := by
  apply ACF_zero_realize_iff_infinite_ACF_prime_realize.mpr
  have hfinite : {p : Nat.Primes | p.1 ≤ B}.Finite :=
    (Set.finite_le_nat B).preimage Subtype.val_injective.injOn
  apply (Set.infinite_univ.sdiff hfinite).mono
  intro p hp
  have hpB : B < p.1 := Nat.lt_of_not_ge hp.2
  let : Fact p.1.Prime := ⟨p.2⟩
  let := compatibleRingOfRing (AlgebraicClosure (ZMod p.1))
  exact (ACF_isComplete (.inl p.2)).realize_sentence_iff φ
    (AlgebraicClosure (ZMod p.1)) |>.mp (h p hpB)

section RingFormulas

open FirstOrder.Ring

private noncomputable def ringEqual {α : Type} (f g : FreeCommRing α) :
    Language.ring.Formula α :=
  (termOfFreeCommRing f).equal (termOfFreeCommRing g)

private theorem realize_ringEqual {α K : Type} [Field K] [CompatibleRing K]
    (f g : FreeCommRing α) (v : α → K) :
    (ringEqual f g).Realize v ↔ FreeCommRing.lift v f = FreeCommRing.lift v g := by
  simp only [ringEqual, Formula.realize_equal, realize_termOfFreeCommRing]

private noncomputable def entriesEqual {α ι : Type} [Finite ι]
    (f g : ι → FreeCommRing α) : Language.ring.Formula α :=
  iInf fun i => ringEqual (f i) (g i)

private theorem realize_entriesEqual {α ι K : Type} [Finite ι] [Field K] [CompatibleRing K]
    (f g : ι → FreeCommRing α) (v : α → K) :
    (entriesEqual f g).Realize v ↔ ∀ i, FreeCommRing.lift v (f i) = FreeCommRing.lift v (g i) := by
  simp only [entriesEqual, formula_realize_iInf, realize_ringEqual]

private abbrev MatrixIndices (n : ℕ) := Fin n × Fin n

private def matrixVariables {α : Type} {n : ℕ} (name : MatrixIndices n → α) :
    Matrix (Fin n) (Fin n) (FreeCommRing α) :=
  fun i j => FreeCommRing.of (name (i, j))

private theorem eval_matrixVariables {α K : Type} [Field K] {n : ℕ}
    (name : MatrixIndices n → α) (v : α → K) :
    (matrixVariables name).map (FreeCommRing.lift v) = fun i j => v (name (i, j)) := by
  ext i j
  exact FreeCommRing.lift_of v (name (i, j))

private noncomputable def inversePair {α : Type} {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (FreeCommRing α)) : Language.ring.Formula α :=
  (entriesEqual (fun p : MatrixIndices n => (A * B) p.1 p.2) (fun p => (1 : Matrix _ _ _) p.1 p.2)) ⊓
    (entriesEqual (fun p : MatrixIndices n => (B * A) p.1 p.2) (fun p => (1 : Matrix _ _ _) p.1 p.2))

private theorem realize_inversePair {α K : Type} [Field K] [CompatibleRing K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (FreeCommRing α)) (v : α → K) :
    (inversePair A B).Realize v ↔
      A.map (FreeCommRing.lift v) * B.map (FreeCommRing.lift v) = 1 ∧
        B.map (FreeCommRing.lift v) * A.map (FreeCommRing.lift v) = 1 := by
  simp only [inversePair, Formula.realize_inf, realize_entriesEqual, Prod.forall, ← Matrix.map_mul]
  have h (M : Matrix (Fin n) (Fin n) (FreeCommRing α)) :
      (∀ i j, FreeCommRing.lift v (M i j) = FreeCommRing.lift v ((1 : Matrix _ _ _) i j)) ↔
        M.map (FreeCommRing.lift v) = 1 := by
    rw [← Matrix.map_one (FreeCommRing.lift v) (map_zero _) (map_one _)]
    constructor
    · exact Matrix.ext
    · intro he i j
      exact congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) he
  rw [h, h]

/-- The positions of the coefficients in a family of polynomial supports. -/
abbrev CoefficientIndices {ι δ : Type} (mons : δ → Finset (ι →₀ ℕ)) :=
  Σ d, mons d

/-- Reconstruct a polynomial from its specified monomials and their coefficients. -/
noncomputable def polynomialWithCoefficients {ι δ K : Type} [Field K]
    (mons : δ → Finset (ι →₀ ℕ)) (c : CoefficientIndices mons → K) (d : δ) :
    MvPolynomial ι K :=
  ∑ e : mons d, MvPolynomial.monomial e.1 (c ⟨d, e⟩)

private noncomputable def equationsFormula {α ι δ : Type} [Fintype ι] [Finite δ]
    (mons : δ → Finset (ι →₀ ℕ)) (c : CoefficientIndices mons → α)
    (terms : ι → FreeCommRing α) : Language.ring.Formula α :=
  iInf fun d => ringEqual
    (∑ e : mons d, FreeCommRing.of (c ⟨d, e⟩) * ∏ i, terms i ^ e.1 i) 0

private theorem realize_equationsFormula {α ι δ K : Type} [Fintype ι] [Finite δ]
    [Field K] [CompatibleRing K] (mons : δ → Finset (ι →₀ ℕ))
    (c : CoefficientIndices mons → α) (terms : ι → FreeCommRing α) (v : α → K) :
    (equationsFormula mons c terms).Realize v ↔ ∀ d,
      MvPolynomial.eval (fun i => FreeCommRing.lift v (terms i))
        (polynomialWithCoefficients mons (v ∘ c) d) = 0 := by
  simp only [equationsFormula, formula_realize_iInf, realize_ringEqual, map_zero, map_sum,
    map_mul, map_prod, map_pow, FreeCommRing.lift_of, polynomialWithCoefficients,
    MvPolynomial.eval_monomial, Function.comp_apply]
  apply forall_congr'
  intro d
  have heq : ∀ e : mons d,
      (∏ i, FreeCommRing.lift v (terms i) ^ e.1 i) =
        e.1.prod fun i a => FreeCommRing.lift v (terms i) ^ a := by
    intro e
    exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      have hz : e.1 i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [hz]).symm
  simp only [heq]

private theorem polynomialWithCoefficients_eq {ι δ K : Type} [Field K]
    (f : δ → MvPolynomial ι K) (d : δ) :
    polynomialWithCoefficients (fun d => (f d).support) (fun i => (f i.1).coeff i.2.1) d =
      f d := by
  change (∑ e : (f d).support, MvPolynomial.monomial e.1 ((f d).coeff e.1)) = f d
  exact (Finset.sum_coe_sort (f d).support (fun e => MvPolynomial.monomial e ((f d).coeff e))).trans
    (MvPolynomial.as_sum (f d)).symm

private noncomputable def signedPowerTerm {α : Type} (s t : FreeCommRing α) (a : ℤ) :
    FreeCommRing α :=
  if 0 ≤ a then s ^ a.natAbs else t ^ a.natAbs

private theorem eval_signedPowerTerm {α K : Type} [Field K] (s t : FreeCommRing α)
    (a : ℤ) (v : α → K) (u : Kˣ) (hs : FreeCommRing.lift v s = (u : K))
    (ht : FreeCommRing.lift v t = (↑(u⁻¹ : Kˣ) : K)) :
    FreeCommRing.lift v (signedPowerTerm s t a) = (↑(u ^ a : Kˣ) : K) := by
  cases a <;>
    simp [signedPowerTerm, hs, ht, zpow_negSucc, Units.val_pow_eq_pow_val, inv_pow]

/-- Use the dual coordinate action when `dual` is true and the standard action otherwise. -/
def coordinateAction {K : Type} [Field K] {n : ℕ} (dual : Bool) :
    Matrix.GeneralLinearGroup (Fin n) K → (Fin n → K) → Fin n → K :=
  if dual then S_mo_289073.dualAct else S_mo_289073.stdAct

private noncomputable def fixedByMatrixFormula {α : Type} {n : ℕ} (dual : Bool)
    (A : Matrix (Fin n) (Fin n) (FreeCommRing α)) (x : Fin n → FreeCommRing α) :
    Language.ring.Formula α :=
  entriesEqual ((if dual then A.transpose else A).mulVec x) x

private theorem realize_fixedByMatrixFormula {α K : Type} [Field K] [CompatibleRing K] {n : ℕ}
    (dual : Bool) (A : Matrix (Fin n) (Fin n) (FreeCommRing α)) (x : Fin n → FreeCommRing α)
    (v : α → K) :
    (fixedByMatrixFormula dual A x).Realize v ↔
      ((if dual then A.transpose else A).map (FreeCommRing.lift v)).mulVec
        (fun i => FreeCommRing.lift v (x i)) = fun i => FreeCommRing.lift v (x i) := by
  simp only [fixedByMatrixFormula, realize_entriesEqual, funext_iff, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_sum, map_mul]

private noncomputable def matrixEquationsFormula {α δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (c : CoefficientIndices mons → α)
    (A : Matrix (Fin n) (Fin n) (FreeCommRing α)) : Language.ring.Formula α :=
  equationsFormula mons c fun p => A p.1 p.2

private theorem realize_matrixEquationsFormula {α δ K : Type} [Finite δ] [Field K]
    [CompatibleRing K] {n : ℕ} (mons : δ → Finset (MatrixIndices n →₀ ℕ))
    (c : CoefficientIndices mons → α) (A : Matrix (Fin n) (Fin n) (FreeCommRing α))
    (v : α → K) :
    (matrixEquationsFormula mons c A).Realize v ↔ ∀ d,
      MvPolynomial.eval (fun p => (A.map (FreeCommRing.lift v)) p.1 p.2)
        (polynomialWithCoefficients mons (v ∘ c) d) = 0 :=
  realize_equationsFormula mons c (fun p => A p.1 p.2) v

private abbrev BasisVariables (n : ℕ) := Bool × MatrixIndices n

private def basisVariableMatrix {α : Type} {n : ℕ} (b : Bool) :
    Matrix (Fin n) (Fin n) (FreeCommRing (α ⊕ BasisVariables n)) :=
  matrixVariables fun p => Sum.inr (b, p)

private theorem eval_basisVariableMatrix {α K : Type} [Field K] {n : ℕ}
    (b : Bool) (v : α → K) (w : BasisVariables n → K) :
    (basisVariableMatrix b).map (FreeCommRing.lift (Sum.elim v w)) =
      (fun i j => w (b, i, j) : Matrix (Fin n) (Fin n) K) :=
  eval_matrixVariables _ _

private def basisVariableMatrixWithScalar {α : Type} {n : ℕ} (b : Bool) :
    Matrix (Fin n) (Fin n) (FreeCommRing ((α ⊕ BasisVariables n) ⊕ Bool)) :=
  matrixVariables fun p => Sum.inl (Sum.inr (b, p))

private noncomputable def diagonalPowerTerms {α : Type} {n : ℕ} (a : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) (FreeCommRing ((α ⊕ BasisVariables n) ⊕ Bool)) :=
  Matrix.diagonal fun i => signedPowerTerm
    (FreeCommRing.of (Sum.inr false)) (FreeCommRing.of (Sum.inr true)) (a i)

private noncomputable def cocharacterWitnessFormula {α δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (c : CoefficientIndices mons → α)
    (x : Fin n → α) (dual : Bool) (a : Fin n → ℤ) : Language.ring.Formula α :=
  Formula.iExs (BasisVariables n) <|
    inversePair (basisVariableMatrix false) (basisVariableMatrix true) ⊓
    (Formula.iAlls Bool <|
      let t := FreeCommRing.of (Sum.inr false)
      let tInv := FreeCommRing.of (Sum.inr true)
      let A := basisVariableMatrixWithScalar false * diagonalPowerTerms a *
        basisVariableMatrixWithScalar true
      (ringEqual (t * tInv) 1).imp
        (matrixEquationsFormula mons (fun i => Sum.inl (Sum.inl (c i))) A ⊓
          fixedByMatrixFormula dual A (fun i => FreeCommRing.of (Sum.inl (Sum.inl (x i))))))

private theorem eval_diagonalPowerTerms {α K : Type} [Field K] {n : ℕ} (a : Fin n → ℤ)
    (v : (α ⊕ BasisVariables n) ⊕ Bool → K) (t : Kˣ)
    (ht : v (Sum.inr false) = (t : K)) (htInv : v (Sum.inr true) = ((t⁻¹ : Kˣ) : K)) :
    (diagonalPowerTerms a).map (FreeCommRing.lift v) =
      Matrix.diagonal (fun i => ((t ^ a i : Kˣ) : K)) := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp only [diagonalPowerTerms, Matrix.map_apply, Matrix.diagonal_apply_eq]
    exact eval_signedPowerTerm _ _ _ v t (by simpa only [FreeCommRing.lift_of] using ht)
      (by simpa only [FreeCommRing.lift_of] using htInv)
  · simp [diagonalPowerTerms, Matrix.diagonal_apply_ne _ h]

open S_mo_289073 in
theorem fixedBy_coe_matrix_iff {K : Type} [Field K] {n : ℕ} (dual : Bool)
    (g : Matrix.GeneralLinearGroup (Fin n) K) (x : Fin n → K) :
    (if dual then (g : Matrix (Fin n) (Fin n) K).transpose else
      (g : Matrix (Fin n) (Fin n) K)).mulVec x = x ↔ coordinateAction dual g x = x := by
  cases dual
  · rfl
  · change (g : Matrix (Fin n) (Fin n) K).transpose.mulVec x = x ↔ dualAct g x = x
    rw [dualAct_eq_self_iff_fixedVectorEquation, funext_iff]
    simp [fixedVectorEquation, Matrix.mulVec, dotProduct, sub_eq_zero]

open S_mo_289073 in
private theorem realize_cocharacterWitnessFormula {α δ K : Type} [Finite δ] [Field K]
    [CompatibleRing K] {n : ℕ} (mons : δ → Finset (MatrixIndices n →₀ ℕ))
    (c : CoefficientIndices mons → α) (x : Fin n → α) (dual : Bool)
    (a : Fin n → ℤ) (v : α → K) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hG : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, g ∈ G ↔
      ∀ d, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
        (polynomialWithCoefficients mons (v ∘ c) d) = 0) :
    (cocharacterWitnessFormula mons c x dual a).Realize v ↔
      ∃ P : Matrix.GeneralLinearGroup (Fin n) K,
        ∀ t : Kˣ, ∃ g ∈ G,
          (g : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) *
            Matrix.diagonal (fun i => ((t ^ a i : Kˣ) : K)) *
            ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
          coordinateAction dual g (v ∘ x) = v ∘ x := by
  classical
  rw [cocharacterWitnessFormula, Formula.realize_iExs]
  simp only [Formula.realize_inf, realize_inversePair, basisVariableMatrix, eval_matrixVariables,
    Formula.realize_iAlls, Formula.realize_imp, realize_ringEqual, map_mul, map_one,
    FreeCommRing.lift_of, Sum.elim_inr]
  let left (w : BasisVariables n → K) : Matrix (Fin n) (Fin n) K := fun i j => w (false, i, j)
  let right (w : BasisVariables n → K) : Matrix (Fin n) (Fin n) K := fun i j => w (true, i, j)
  have evalBody (w : BasisVariables n → K) (s : Bool → K) (t : Kˣ)
      (hs : s false = (t : K)) (hsInv : s true = ((t⁻¹ : Kˣ) : K))
      (P : Matrix.GeneralLinearGroup (Fin n) K)
      (hP : (P : Matrix (Fin n) (Fin n) K) = left w)
      (hPInv : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = right w) :
      let A := basisVariableMatrixWithScalar false * diagonalPowerTerms a *
        basisVariableMatrixWithScalar true
      (matrixEquationsFormula mons (fun i => Sum.inl (Sum.inl (c i))) A).Realize
          (Sum.elim (Sum.elim v w) s) ∧
        (fixedByMatrixFormula dual A (fun i => FreeCommRing.of (Sum.inl (Sum.inl (x i))))).Realize
          (Sum.elim (Sum.elim v w) s) ↔
        conjugateCocharacter P a t ∈ G ∧
          coordinateAction dual (conjugateCocharacter P a t) (v ∘ x) = v ∘ x := by
    dsimp only
    rw [realize_matrixEquationsFormula, realize_fixedByMatrixFormula]
    let V := Sum.elim (Sum.elim v w) s
    let B := basisVariableMatrixWithScalar (α := α) false * diagonalPowerTerms a *
      basisVariableMatrixWithScalar true
    have hB : B.map (FreeCommRing.lift V) =
        (conjugateCocharacter P a t : Matrix (Fin n) (Fin n) K) := by
      dsimp only [B, basisVariableMatrixWithScalar]
      rw [Matrix.map_mul, Matrix.map_mul, eval_diagonalPowerTerms a V t hs hsInv,
        eval_matrixVariables, eval_matrixVariables]
      change left w * _ * right w = _
      rw [← hP, ← hPInv]
      rfl
    have hdual : ((if dual then B.transpose else B).map (FreeCommRing.lift V)) =
        if dual then (B.map (FreeCommRing.lift V)).transpose else
          B.map (FreeCommRing.lift V) := by
      cases dual <;> rfl
    rw [hdual, hB]
    simp only [FreeCommRing.lift_of, Sum.elim_inl, ← Function.comp_def]
    exact and_congr (hG _).symm (fixedBy_coe_matrix_iff dual _ _)
  have hex (P : Matrix.GeneralLinearGroup (Fin n) K) (t : Kˣ) :
      (∃ g ∈ G,
        (g : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) *
          Matrix.diagonal (fun i => ((t ^ a i : Kˣ) : K)) *
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
        coordinateAction dual g (v ∘ x) = v ∘ x) ↔
      conjugateCocharacter P a t ∈ G ∧
        coordinateAction dual (conjugateCocharacter P a t) (v ∘ x) = v ∘ x := by
    constructor
    · rintro ⟨g, hg, hm, hf⟩
      have heq : g = conjugateCocharacter P a t := Units.ext hm
      exact heq ▸ ⟨hg, hf⟩
    · rintro ⟨hg, hf⟩
      exact ⟨_, hg, rfl, hf⟩
  constructor
  · rintro ⟨w, ⟨hleft, hright⟩, hw⟩
    let P : Matrix.GeneralLinearGroup (Fin n) K := ⟨left w, right w, hleft, hright⟩
    refine ⟨P, fun t => (hex P t).mpr ?_⟩
    let s : Bool → K := fun tag => if tag then ((t⁻¹ : Kˣ) : K) else (t : K)
    exact (evalBody w s t rfl rfl P rfl rfl).mp (hw s t.val_inv)
  · rintro ⟨P, hP⟩
    let w : BasisVariables n → K := fun p => if p.1 then
      ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) p.2.1 p.2.2
      else (P : Matrix (Fin n) (Fin n) K) p.2.1 p.2.2
    refine ⟨w, ⟨P.mul_inv, P.inv_mul⟩, fun s hs => ?_⟩
    let t : Kˣ := ⟨s false, s true, hs, by rwa [mul_comm]⟩
    exact (evalBody w s t rfl rfl P rfl rfl).mpr ((hex P t).mp (hP t))

private theorem polynomialWithCoefficients_totalDegree_le {ι δ K : Type} [Field K]
    (mons : δ → Finset (ι →₀ ℕ)) (c : CoefficientIndices mons → K) (d : δ) (D : ℕ)
    (hD : ∀ e ∈ mons d, (e.sum fun _ k => k) ≤ D) :
    (polynomialWithCoefficients mons c d).totalDegree ≤ D := by
  apply MvPolynomial.totalDegree_finsetSum_le
  exact fun e _ => (MvPolynomial.totalDegree_monomial_le _ _).trans (hD e.1 e.2)

open S_mo_289073 in
/-- For fixed supports of the group equations the quasifree locus is given by one formula
with the coefficients of those equations as free parameters. -/
theorem exists_quasifree_formula {δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (D : ℕ) (h1 : 1 ≤ D)
    (hD : ∀ d, ∀ e ∈ mons d, (e.sum fun _ k => k) ≤ D) :
    ∃ φ : Bool → Language.ring.Formula (CoefficientIndices mons ⊕ Fin n),
      ∀ (K : Type) [Field K] [Infinite K] [CompatibleRing K]
        (c : CoefficientIndices mons → K) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)),
        (∀ g : Matrix.GeneralLinearGroup (Fin n) K, g ∈ G ↔
          ∀ d, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
            (polynomialWithCoefficients mons c d) = 0) →
        ∀ (dual : Bool) (x : Fin n → K),
          (φ dual).Realize (Sum.elim c x) ↔ IsQuasifree G (coordinateAction dual) x := by
  classical
  obtain ⟨A, _, hTest⟩ := exists_finite_quasifree_test n D
  refine ⟨fun dual => (show Language.ring.Formula _ from
    iSup fun a : A => cocharacterWitnessFormula mons Sum.inl Sum.inr dual a.1).not,
    fun K _ _ _ c G hG dual x => ?_⟩
  let S := Set.range (polynomialWithCoefficients mons c)
  let E (i j : Fin n) : MatrixIndices n := if dual then (j, i) else (i, j)
  have hs (g : Matrix.GeneralLinearGroup (Fin n) K) : g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2) f = 0 := by
    rw [hG]
    constructor
    · rintro h _ ⟨d, rfl⟩
      exact h d
    · intro h d
      exact h _ (Set.mem_range_self d)
  have hd (f : MvPolynomial (MatrixIndices n) K) (hf : f ∈ S) : f.totalDegree ≤ D := by
    obtain ⟨d, rfl⟩ := hf
    exact polynomialWithCoefficients_totalDegree_le mons c d D (hD d)
  have hFixed (g : Matrix.GeneralLinearGroup (Fin n) K) : coordinateAction dual g x = x ↔
      ∀ i, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
        (fixedVectorEquation x i (E i)) = 0 := by
    cases dual
    · exact stdAct_eq_self_iff_fixedVectorEquation g x
    · exact dualAct_eq_self_iff_fixedVectorEquation g x
  have hCoefficients : (Sum.elim c x : CoefficientIndices mons ⊕ Fin n → K) ∘ Sum.inl = c := rfl
  have hRealize (a : A) :=
    realize_cocharacterWitnessFormula mons Sum.inl Sum.inr dual a.1 (Sum.elim c x) G
      (by rwa [hCoefficients])
  rw [hTest K G S (coordinateAction dual) x E hs hFixed hd h1, Formula.realize_not, formula_realize_iSup]
  apply not_congr
  simp only [hRealize]
  constructor
  · rintro ⟨a, P, hP⟩
    exact ⟨P, a.1, a.2, hP⟩
  · rintro ⟨P, a, ha, hP⟩
    exact ⟨⟨a, ha⟩, P, hP⟩

private noncomputable def vectorImageFormula {α : Type} {n : ℕ} (dual : Bool)
    (A B : Matrix (Fin n) (Fin n) (FreeCommRing α)) (x y : Fin n → FreeCommRing α) :
    Language.ring.Formula α :=
  entriesEqual ((if dual then B.transpose else A).mulVec x) y

private theorem realize_vectorImageFormula {α K : Type} [Field K] [CompatibleRing K] {n : ℕ}
    (dual : Bool) (A B : Matrix (Fin n) (Fin n) (FreeCommRing α)) (x y : Fin n → FreeCommRing α)
    (v : α → K) :
    (vectorImageFormula dual A B x y).Realize v ↔
      ((if dual then B.transpose else A).map (FreeCommRing.lift v)).mulVec
        (fun i => FreeCommRing.lift v (x i)) = fun i => FreeCommRing.lift v (y i) := by
  simp only [vectorImageFormula, realize_entriesEqual, funext_iff, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_sum, map_mul]

private noncomputable def orbitRelationFormula {δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (dual : Bool) :
    Language.ring.Formula ((CoefficientIndices mons ⊕ Fin n) ⊕ Fin n) :=
  Formula.iExs (BasisVariables n) <|
    let A := basisVariableMatrix false
    let B := basisVariableMatrix true
    (inversePair A B) ⊓
      ((matrixEquationsFormula mons (fun i => Sum.inl (Sum.inl (Sum.inl i))) A) ⊓
        vectorImageFormula dual A B
          (fun i => FreeCommRing.of (Sum.inl (Sum.inl (Sum.inr i))))
          (fun i => FreeCommRing.of (Sum.inl (Sum.inr i))))

open S_mo_289073 in
private theorem realize_orbitRelationFormula {δ K : Type} [Finite δ] [Field K]
    [CompatibleRing K] {n : ℕ} (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (dual : Bool)
    (c : CoefficientIndices mons → K) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hG : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, g ∈ G ↔
      ∀ d, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
        (polynomialWithCoefficients mons c d) = 0)
    (x y : Fin n → K) :
    (orbitRelationFormula mons dual).Realize (Sum.elim (Sum.elim c x) y) ↔
      y ∈ orbitOf G (coordinateAction dual) x := by
  rw [orbitRelationFormula, Formula.realize_iExs]
  let A (w : BasisVariables n → K) : Matrix (Fin n) (Fin n) K := fun i j => w (false, i, j)
  let B (w : BasisVariables n → K) : Matrix (Fin n) (Fin n) K := fun i j => w (true, i, j)
  have hmap (w : BasisVariables n → K) :
      ((if dual then (basisVariableMatrix true).transpose else basisVariableMatrix false).map
          (FreeCommRing.lift (Sum.elim (Sum.elim (Sum.elim c x) y) w))) =
        if dual then (B w).transpose else A w := by
    ext i j
    cases dual
    · simp [A, basisVariableMatrix, matrixVariables, Matrix.map_apply]
    · simp [B, basisVariableMatrix, matrixVariables, Matrix.map_apply, Matrix.transpose_apply]
      rfl
  simp only [Formula.realize_inf, realize_inversePair, realize_matrixEquationsFormula,
    realize_vectorImageFormula, hmap, eval_basisVariableMatrix,
    FreeCommRing.lift_of, Sum.elim_inl, Function.comp_def]
  constructor
  · rintro ⟨w, ⟨hA, hB⟩, hw, hxy⟩
    let g : Matrix.GeneralLinearGroup (Fin n) K := ⟨A w, B w, hA, hB⟩
    have hg : g ∈ G := (hG g).mpr hw
    exact ⟨g, hg, by cases dual <;> exact hxy⟩
  · rintro ⟨g, hg, hxy⟩
    let w : BasisVariables n → K := fun p => if p.1 then
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) p.2.1 p.2.2
      else (g : Matrix (Fin n) (Fin n) K) p.2.1 p.2.2
    exact ⟨w, ⟨g.mul_inv, g.inv_mul⟩, (hG g).mp hg, by cases dual <;> exact hxy⟩

open S_mo_289073 in
private theorem coordinateAction_one_mul {K : Type} [Field K] {n : ℕ} (dual : Bool) :
    (∀ x : Fin n → K, coordinateAction dual (1 : Matrix.GeneralLinearGroup (Fin n) K) x = x) ∧
      ∀ (g h : Matrix.GeneralLinearGroup (Fin n) K) (x : Fin n → K),
        coordinateAction dual (g * h) x = coordinateAction dual g (coordinateAction dual h x) := by
  cases dual
  · refine ⟨fun _ => Matrix.one_mulVec _, fun g h x => ?_⟩
    simpa only [coordinateAction, if_false, Bool.false_eq_true, stdAct, Units.val_mul] using
      (Matrix.mulVec_mulVec x (g : Matrix (Fin n) (Fin n) K) (h : Matrix (Fin n) (Fin n) K)).symm
  · constructor
    · intro x
      simp [coordinateAction, dualAct]
    · intro g h x
      simp only [coordinateAction, if_true, dualAct, mul_inv_rev, Units.val_mul,
        Matrix.transpose_mul, Matrix.mulVec_mulVec]

open S_mo_289073 in
private theorem orbitOf_eq_iff_mem {K : Type} [Field K] {n : ℕ} (dual : Bool)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (x y : Fin n → K) :
    orbitOf G (coordinateAction dual) x = orbitOf G (coordinateAction dual) y ↔
      y ∈ orbitOf G (coordinateAction dual) x := by
  obtain ⟨h1, hmul⟩ := coordinateAction_one_mul (K := K) (n := n) dual
  constructor
  · intro h
    rw [h]
    exact ⟨1, G.one_mem, h1 y⟩
  · rintro ⟨g, hg, rfl⟩
    ext z
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨h * g⁻¹, G.mul_mem hh (G.inv_mem hg), ?_⟩
      rw [← hmul, mul_assoc, inv_mul_cancel, mul_one]
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * g, G.mul_mem hh hg, hmul h g x⟩

open S_mo_289073 in
private theorem representatives_iff_card_quasifreeOrbits {K : Type} [Field K] {n : ℕ}
    (dual : Bool) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (b : ℕ) :
    (∃ x : Fin b → (Fin n → K), (∀ i, IsQuasifree G (coordinateAction dual) (x i)) ∧
      (∀ i j, i ≠ j → x j ∉ orbitOf G (coordinateAction dual) (x i)) ∧
      (∀ y, IsQuasifree G (coordinateAction dual) y → ∃ i, y ∈ orbitOf G (coordinateAction dual) (x i))) ↔
      Cardinal.mk (quasifreeOrbits G (coordinateAction dual)) = (b : Cardinal) := by
  let f (x : {x // IsQuasifree G (coordinateAction dual) x}) :
      quasifreeOrbits G (coordinateAction dual) :=
    ⟨orbitOf G (coordinateAction dual) x.1, ⟨x.1, x.2, rfl⟩⟩
  rw [exactOrbitNumber_iff_exists_equiv (IsQuasifree G (coordinateAction dual))
    (fun x y => y ∈ orbitOf G (coordinateAction dual) x) f
    (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    (fun x y => (orbitOf_eq_iff_mem dual G x.1 y.1).symm.trans (by
      change (f x).1 = (f y).1 ↔ f x = f y
      exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩)) b]
  rw [← Cardinal.eq, Cardinal.mk_fin, eq_comm]

private def groupVariableMatrix {α : Type} {n : ℕ} (tag : Fin 4) :
    Matrix (Fin n) (Fin n) (FreeCommRing (α ⊕ (Fin 4 × MatrixIndices n))) :=
  matrixVariables fun p => Sum.inr (tag, p)

private noncomputable def subgroupFormula {δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) : Language.ring.Formula (CoefficientIndices mons) :=
  (matrixEquationsFormula mons id (1 : Matrix (Fin n) (Fin n) _)) ⊓
    (Formula.iAlls (Fin 4 × MatrixIndices n) <|
      let A := groupVariableMatrix 0
      let AInv := groupVariableMatrix 1
      let B := groupVariableMatrix 2
      let BInv := groupVariableMatrix 3
      ((inversePair A AInv) ⊓ ((inversePair B BInv) ⊓
        ((matrixEquationsFormula mons Sum.inl A) ⊓ (matrixEquationsFormula mons Sum.inl B)))).imp
        (matrixEquationsFormula mons Sum.inl (A * BInv)))

private theorem realize_subgroupFormula {δ K : Type} [Finite δ] [Field K] [CompatibleRing K]
    {n : ℕ} (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (c : CoefficientIndices mons → K) :
    (subgroupFormula mons).Realize c ↔
      ∃ G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K),
        ∀ g : Matrix.GeneralLinearGroup (Fin n) K, g ∈ G ↔
          ∀ d, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
            (polynomialWithCoefficients mons c d) = 0 := by
  let eqs (A : Matrix (Fin n) (Fin n) K) : Prop :=
    ∀ d, MvPolynomial.eval (fun p => A p.1 p.2) (polynomialWithCoefficients mons c d) = 0
  let lift := FreeCommRing.lift c
  have hone : (matrixEquationsFormula mons id (1 : Matrix (Fin n) (Fin n) _)).Realize c ↔
      eqs 1 := by
    rw [realize_matrixEquationsFormula, Matrix.map_one lift (map_zero _) (map_one _)]
    rfl
  rw [subgroupFormula, Formula.realize_inf, hone, Formula.realize_iAlls]
  let eval (w : Fin 4 × MatrixIndices n → K) (tag : Fin 4) : Matrix (Fin n) (Fin n) K :=
    fun i j => w (tag, i, j)
  have heval (w : Fin 4 × MatrixIndices n → K) (tag : Fin 4) :
      (groupVariableMatrix tag).map (FreeCommRing.lift (Sum.elim c w)) = eval w tag :=
    eval_matrixVariables _ _
  simp only [Formula.realize_imp, Formula.realize_inf, realize_inversePair,
    realize_matrixEquationsFormula, Matrix.map_mul, heval]
  constructor
  · rintro ⟨h1, hmul⟩
    have hdiv (g h : Matrix.GeneralLinearGroup (Fin n) K) (hg : eqs g) (hh : eqs h) :
        eqs (g / h : Matrix.GeneralLinearGroup (Fin n) K) := by
      let matrices : Fin 4 → Matrix (Fin n) (Fin n) K :=
        ![g, ↑(g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K), h,
          ↑(h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K)]
      let w : Fin 4 × MatrixIndices n → K := fun p => matrices p.1 p.2.1 p.2.2
      have h0 : eval w 0 = (g : Matrix (Fin n) (Fin n) K) := by
        ext i j
        rfl
      have h1' : eval w 1 = ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
        ext i j
        rfl
      have h2 : eval w 2 = (h : Matrix (Fin n) (Fin n) K) := by
        ext i j
        rfl
      have h3 : eval w 3 = ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
        ext i j
        rfl
      have hspec := hmul w
      have hcoe : (fun a => Sum.elim c w a) ∘ Sum.inl = c := rfl
      rw [h0, h1', h2, h3, hcoe] at hspec
      simpa only [div_eq_mul_inv, Units.val_mul] using
        hspec ⟨⟨g.mul_inv, g.inv_mul⟩, ⟨h.mul_inv, h.inv_mul⟩, hg, hh⟩
    have hinv (g : Matrix.GeneralLinearGroup (Fin n) K) (hg : eqs g) :
        eqs (↑(g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K)) := by
      simpa only [one_div] using hdiv 1 g h1 hg
    let G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
      { carrier := {g | eqs g}
        one_mem' := h1
        mul_mem' := fun {g h} hg hh => by
          change eqs (↑(g * h : Matrix.GeneralLinearGroup (Fin n) K))
          simpa only [div_inv_eq_mul] using hdiv g h⁻¹ hg (hinv h hh)
        inv_mem' := fun {g} hg => hinv g hg }
    exact ⟨G, fun g => by change eqs g ↔ _; rfl⟩
  · rintro ⟨G, hG⟩
    refine ⟨(hG 1).mp G.one_mem, ?_⟩
    rintro w ⟨⟨hA, hAInv⟩, ⟨hB, hBInv⟩, hEqA, hEqB⟩
    let g : Matrix.GeneralLinearGroup (Fin n) K := ⟨eval w 0, eval w 1, hA, hAInv⟩
    let h : Matrix.GeneralLinearGroup (Fin n) K := ⟨eval w 2, eval w 3, hB, hBInv⟩
    exact (hG (g * h⁻¹)).mp (G.mul_mem ((hG g).mpr hEqA) (G.inv_mem ((hG h).mpr hEqB)))

/-- A matrix subgroup defined by finitely many equations of total degree at most (D). -/
def HasEquationsOfDegree {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (D : ℕ) : Prop :=
  ∃ S : Finset (MvPolynomial (MatrixIndices n) K), (∀ f ∈ S, f.totalDegree ≤ D) ∧
    ∀ g : Matrix.GeneralLinearGroup (Fin n) K, g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2) f = 0

open S_mo_289073 FirstOrder.Field in
/-- The comparison for any given finite number of geometric quasifree orbits transfers
from algebraic closures of prime fields in sufficiently large characteristic. -/
theorem characteristicZero_exact_quasifree_orbit_comparison (n b : ℕ)
    (hPrime : ∀ D, ∃ B, ∀ p : Nat.Primes, B < p.1 →
      letI : Fact p.1.Prime := ⟨p.2⟩
      let K := AlgebraicClosure (ZMod p.1)
      ∀ G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K), HasEquationsOfDegree G D →
        (Cardinal.mk (quasifreeOrbits G stdAct) = (b : Cardinal) ↔
          Cardinal.mk (quasifreeOrbits G dualAct) = (b : Cardinal)))
    (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (hG : IsAlgebraicSubgroup K n G) :
    (Cardinal.mk (quasifreeOrbits G stdAct) = (b : Cardinal) ↔
      Cardinal.mk (quasifreeOrbits G dualAct) = (b : Cardinal)) := by
  classical
  let := compatibleRingOfRing K
  obtain ⟨P, hP⟩ := exists_finite_equations hG
  let δ := {f // f ∈ P}
  let mons (i : δ) := i.1.support
  let D := max 1 (P.sup MvPolynomial.totalDegree)
  have hD (i : δ) (e : MatrixIndices n →₀ ℕ) (he : e ∈ mons i) :
      (e.sum fun _ k => k) ≤ D :=
    (MvPolynomial.le_totalDegree he).trans
      ((Finset.le_sup (f := MvPolynomial.totalDegree) i.2).trans (le_max_right _ _))
  obtain ⟨φ, hφ⟩ := exists_quasifree_formula mons D (le_max_left _ _) hD
  let F (dual : Bool) := exactOrbitNumberFormula (φ dual) (orbitRelationFormula mons dual) b
  let body := (subgroupFormula mons).imp ((F false).iff (F true))
  let sentence : Language.ring.Sentence := Formula.iAlls (CoefficientIndices mons) (body.relabel Sum.inr)
  have hSentence (L : Type) [Field L] [CompatibleRing L] :
      sentence.Realize L ↔ ∀ c : CoefficientIndices mons → L, (subgroupFormula mons).Realize c →
        ((F false).Realize c ↔ (F true).Realize c) := by
    simp only [sentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
      Function.comp_def, Sum.elim_inr, body, Formula.realize_imp, Formula.realize_iff]
  have hF (L : Type) [Field L] [Infinite L] [CompatibleRing L] (c : CoefficientIndices mons → L)
      (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) L))
      (hH : ∀ g : Matrix.GeneralLinearGroup (Fin n) L, g ∈ H ↔
        ∀ d, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) L) p.1 p.2)
          (polynomialWithCoefficients mons c d) = 0) (dual : Bool) :
      (F dual).Realize c ↔ Cardinal.mk (quasifreeOrbits H (coordinateAction dual)) = (b : Cardinal) := by
    dsimp only [F]
    rw [realize_exactOrbitNumberFormula]
    simp only [hφ L c H hH, realize_orbitRelationFormula mons dual c H hH]
    exact representatives_iff_card_quasifreeOrbits dual H b
  obtain ⟨B, hB⟩ := hPrime D
  have htrue : Theory.ACF 0 ⊨ᵇ sentence := by
    apply acf_zero_realize_of_large_prime_realize sentence B
    intro p hp
    let : Fact p.1.Prime := ⟨p.2⟩
    let L := AlgebraicClosure (ZMod p.1)
    let := compatibleRingOfRing L
    apply (hSentence L).mpr
    intro c hc
    obtain ⟨H, hH⟩ := (realize_subgroupFormula mons c).mp hc
    have hbounded : HasEquationsOfDegree H D := by
      let := Fintype.ofFinite δ
      refine ⟨Finset.univ.image (polynomialWithCoefficients mons c), ?_, ?_⟩
      · intro f hf
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hf
        exact polynomialWithCoefficients_totalDegree_le mons c d D (hD d)
      · intro g
        rw [hH]
        constructor
        · intro h f hf
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hf
          exact h d
        · intro h d
          exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
    rw [hF L c H hH false, hF L c H hH true]
    exact hB p hp H hbounded
  have hK := (ACF_isComplete (.inr rfl)).realize_sentence_iff sentence K |>.mpr htrue
  let c : CoefficientIndices mons → K := fun i => i.1.1.coeff i.2.1
  have hgroup (g : Matrix.GeneralLinearGroup (Fin n) K) : g ∈ G ↔
      ∀ d, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
        (polynomialWithCoefficients mons c d) = 0 := by
    rw [hP g]
    simp only [show ∀ d : δ, polynomialWithCoefficients mons c d = d.1 from
      polynomialWithCoefficients_eq (fun d : δ => d.1)]
    exact ⟨fun h d => h d.1 d.2, fun h f hf => h ⟨f, hf⟩⟩
  have hc := (hSentence K).mp hK c ((realize_subgroupFormula mons c).mpr ⟨G, hgroup⟩)
  rw [hF K c G hgroup false, hF K c G hgroup true] at hc
  exact hc

end RingFormulas

open scoped Cardinal

private theorem exists_avoid_finite_subsets {K I : Type} [Infinite K]
    (hI : Cardinal.mk I < Cardinal.mk K) (S : I → Set K) (hS : ∀ i, (S i).Finite) :
    ∃ t : K, ∀ i, t ∉ S i := by
  classical
  have hcard : Cardinal.mk (⋃ i, S i) < Cardinal.mk K := by
    rcases lt_or_ge Cardinal.aleph0 (Cardinal.mk K) with hK | hK
    · refine Cardinal.mk_iUnion_le_sum_mk.trans_lt ((Cardinal.sum_le_mk_mul_iSup _).trans_lt ?_)
      have hsup : (⨆ i, Cardinal.mk (S i)) ≤ Cardinal.aleph0 :=
        ciSup_le' fun i => by
          let := (hS i).to_subtype
          exact (Cardinal.lt_aleph0_of_finite (S i)).le
      exact (mul_le_mul_right hsup _).trans_lt
        (Cardinal.mul_lt_of_lt hK.le hI hK)
    · have hfin : Finite I := Cardinal.lt_aleph0_iff_finite.mp (hI.trans_le hK)
      have hfin' : (⋃ i, S i).Finite := Set.finite_iUnion hS
      let := hfin'.to_subtype
      exact (Cardinal.lt_aleph0_of_finite (⋃ i, S i)).trans_le (Cardinal.aleph0_le_mk K)
  by_contra! h
  have hu : (⋃ i, S i) = Set.univ := Set.eq_univ_of_forall fun t => Set.mem_iUnion.mpr (h t)
  rw [hu, Cardinal.mk_univ] at hcard
  exact (lt_irrefl _ hcard)

/-- Fewer than (|K|) nonzero polynomials in finitely many variables have a common
point at which every polynomial is nonzero. -/
theorem exists_eval_all_ne_zero {K I : Type} [Field K] [Infinite K]
    (hI : Cardinal.mk I < Cardinal.mk K) {n : ℕ} (f : I → MvPolynomial (Fin n) K)
    (hf : ∀ i, f i ≠ 0) : ∃ x : Fin n → K, ∀ i, MvPolynomial.eval x (f i) ≠ 0 := by
  classical
  induction n with
  | zero =>
    let x : Fin 0 → K := Fin.elim0
    refine ⟨x, fun i h => hf i ?_⟩
    apply MvPolynomial.funext
    intro y
    have hy : y = x := Subsingleton.elim _ _
    simpa [hy] using h
  | succ n ih =>
    let F (i : I) := MvPolynomial.finSuccEquiv K n (f i)
    have hF (i : I) : F i ≠ 0 := fun h =>
      hf i ((MvPolynomial.finSuccEquiv K n).injective (h.trans (map_zero _).symm))
    obtain ⟨a, ha⟩ := ih (fun i => (F i).leadingCoeff)
      (fun i => Polynomial.leadingCoeff_ne_zero.mpr (hF i))
    let g (i : I) := (F i).map (MvPolynomial.eval a)
    have hg (i : I) : g i ≠ 0 := by
      intro hz
      have h := congrArg (fun p : Polynomial K => p.coeff (F i).natDegree) hz
      exact ha i (by simpa only [g, Polynomial.coeff_map, Polynomial.coeff_zero,
        Polynomial.leadingCoeff] using h)
    obtain ⟨t, ht⟩ := exists_avoid_finite_subsets hI
      (fun i => {t | (g i).IsRoot t}) (fun i => Polynomial.finite_setOfPred_isRoot (hg i))
    refine ⟨Fin.cases t a, fun i hi => ht i ?_⟩
    change (g i).eval t = 0
    have h := MvPolynomial.eval_polynomial_eval_finSuccEquiv (x := a)
      (q := MvPolynomial.C t) (f := f i)
    rw [MvPolynomial.eval_C, hi, ← Polynomial.eval_map_apply, MvPolynomial.eval_C] at h
    exact h

open S_mo_289073 in
/-- The dimension of a nonempty subset of affine (n)-space is a natural number at most (n). -/
theorem exists_zariskiDim_eq_nat {K : Type} [Field K] {n : ℕ}
    {X : Set (Fin n → K)} (hX : X.Nonempty) :
    ∃ d ≤ n, zariskiDim X = ((d : ℕ∞) : WithBot ℕ∞) := by
  let I := MvPolynomial.vanishingIdeal K X
  obtain ⟨x, hx⟩ := hX
  have : Nontrivial (MvPolynomial (Fin n) K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun h => by
    have hone : (1 : MvPolynomial (Fin n) K) ∈ I := h.symm ▸ Submodule.mem_top
    exact (one_ne_zero : (1 : K) ≠ 0)
      (by simpa using MvPolynomial.mem_vanishingIdeal_iff.mp hone x hx)
  have hge : 0 ≤ zariskiDim X := ringKrullDim_nonneg_of_nontrivial
  have hle : zariskiDim X ≤ ((n : ℕ∞) : WithBot ℕ∞) := by
    apply (ringKrullDim_quotient_le I).trans
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    simp
  cases h : zariskiDim X with
  | bot => simp [h] at hge
  | coe d =>
    cases d with
    | top =>
      rw [h, WithBot.coe_le_coe] at hle
      exact (not_le_of_gt (ENat.natCast_lt_top n) hle).elim
    | coe d => exact ⟨d, by simpa [h] using hle, rfl⟩

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/ProjectiveEmbeddings/AffineJoin.lean
private theorem ringKrullDim_quotient_inf {R : Type*} [CommRing R] (I J : Ideal R) :
    ringKrullDim (R ⧸ (I ⊓ J)) = max (ringKrullDim (R ⧸ I)) (ringKrullDim (R ⧸ J)) := by
  refine le_antisymm ?_ (max_le
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective inf_le_left))
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective inf_le_right)))
  rw [ringKrullDim_quotient]; refine iSup_le fun l => ?_
  rcases (l 0).1.isPrime.inf_le.mp (l 0).2 with hI | hJ
  · rw [ringKrullDim_quotient I]
    let l' : LTSeries {p : PrimeSpectrum R | I ≤ p.asIdeal} :=
      ⟨l.length, fun k => ⟨(l k).1, hI.trans (l.monotone (Fin.zero_le k))⟩, fun k => l.step k⟩
    exact le_trans (Order.LTSeries.length_le_krullDim l') (le_max_left _ _)
  · rw [ringKrullDim_quotient J]
    let l' : LTSeries {p : PrimeSpectrum R | J ≤ p.asIdeal} :=
      ⟨l.length, fun k => ⟨(l k).1, hJ.trans (l.monotone (Fin.zero_le k))⟩, fun k => l.step k⟩
    exact le_trans (Order.LTSeries.length_le_krullDim l') (le_max_right _ _)

open S_mo_289073 in
theorem zariskiDim_union {K : Type} [Field K] {n : ℕ} (S T : Set (Fin n → K)) :
    zariskiDim (S ∪ T) = max (zariskiDim S) (zariskiDim T) := by
  have hI : MvPolynomial.vanishingIdeal K (S ∪ T) =
      MvPolynomial.vanishingIdeal K S ⊓ MvPolynomial.vanishingIdeal K T := by
    ext f
    simp only [MvPolynomial.mem_vanishingIdeal_iff, Ideal.mem_inf, Set.mem_union]
    grind
  unfold zariskiDim
  rw [hI, ringKrullDim_quotient_inf]

open S_mo_289073 in
theorem zariskiDim_empty {K : Type} [Field K] {n : ℕ} :
    zariskiDim (∅ : Set (Fin n → K)) = ⊥ := by
  rw [zariskiDim, MvPolynomial.vanishingIdeal_empty]
  let : Subsingleton (MvPolynomial (Fin n) K ⧸ (⊤ : Ideal (MvPolynomial (Fin n) K))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact ringKrullDim_eq_bot_of_subsingleton

open S_mo_289073 in
private theorem isQuasifree_coordinateAction {K : Type} [Field K] {n : ℕ} (dual : Bool)
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    {g : Matrix.GeneralLinearGroup (Fin n) K} (hg : g ∈ G) {x : Fin n → K}
    (hx : IsQuasifree G (coordinateAction dual) x) :
    IsQuasifree G (coordinateAction dual) (coordinateAction dual g x) := by
  obtain ⟨h1, hmul⟩ := coordinateAction_one_mul (K := K) (n := n) dual
  rintro ⟨P, a, ha, hP⟩
  apply hx
  refine ⟨g⁻¹ * P, a, ha, fun t => ?_⟩
  obtain ⟨h, hh, hmat, hfix⟩ := hP t
  refine ⟨g⁻¹ * h * g, G.mul_mem (G.mul_mem (G.inv_mem hg) hh) hg, ?_, ?_⟩
  · simp only [Units.val_mul, mul_inv_rev, inv_inv]
    rw [hmat]
    simp only [mul_assoc]
  · rw [hmul, hmul, hfix, ← hmul, inv_mul_cancel, h1]

open S_mo_289073 in
/-- The orbit type is bounded by the cardinality of the ground field in every finite dimension. -/
theorem mk_quasifreeOrbits_le {K : Type} [Field K] [Infinite K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (act : Matrix.GeneralLinearGroup (Fin n) K → (Fin n → K) → Fin n → K) :
    Cardinal.mk (quasifreeOrbits G act) ≤ Cardinal.mk K := by
  let orbit (x : {x // IsQuasifree G act x}) : quasifreeOrbits G act :=
    ⟨orbitOf G act x.1, x.1, x.2, rfl⟩
  have hs : Function.Surjective orbit := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  calc
    _ ≤ Cardinal.mk {x // IsQuasifree G act x} := Cardinal.mk_le_of_surjective hs
    _ ≤ Cardinal.mk (Fin n → K) := Cardinal.mk_le_of_injective Subtype.val_injective
    _ ≤ _ := by
      rw [Cardinal.mk_arrow, Cardinal.mk_fin, Cardinal.lift_id, Cardinal.lift_id]
      exact (Cardinal.power_nat_le_max (c := Cardinal.mk K) (n := n)).trans_eq
        (max_eq_left (Cardinal.aleph0_le_mk K))

theorem isNilpotent_sub_one_iff_pow_prime_pow_eq_one {K : Type} [Field K] {p n : ℕ}
    [CharP K p] [hp : Fact p.Prime] (g : Matrix.GeneralLinearGroup (Fin n) K) :
    IsNilpotent ((g : Matrix (Fin n) (Fin n) K) - 1) ↔ ∃ j : ℕ, g ^ (p ^ j) = 1 := by
  cases n with
  | zero =>
    have hg : g = 1 := Units.ext (Subsingleton.elim _ _)
    subst g
    exact ⟨fun _ => ⟨0, one_pow _⟩, fun _ => ⟨1, by simp⟩⟩
  | succ n =>
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K := g
    have hpow (j : ℕ) : (A - 1) ^ (p ^ j) = A ^ (p ^ j) - 1 := by
      rw [sub_pow_char_pow_of_commute p j (Commute.one_right A), one_pow]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, Units.ext ?_⟩
      have hz : (A - 1) ^ (p ^ m) = 0 := pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hm
      rw [hpow, sub_eq_zero] at hz
      rw [Units.val_pow_eq_pow_val]
      exact hz
    · rintro ⟨j, hj⟩
      refine ⟨p ^ j, ?_⟩
      rw [hpow]
      exact sub_eq_zero.mpr (congrArg Units.val hj)

/-- An invertible matrix over an algebraic extension of a finite field has finite order. -/
theorem matrix_isOfFinOrder_of_finite_base {F K : Type} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) : IsOfFinOrder g := by
  classical
  let entry (h : Matrix.GeneralLinearGroup (Fin n) K) (p : Fin n × Fin n) : K :=
    (h : Matrix (Fin n) (Fin n) K) p.1 p.2
  let S := Finset.univ.image (entry g) ∪ Finset.univ.image (entry g⁻¹)
  let B := Algebra.adjoin F (S : Set K)
  have : IsNoetherian F B := isNoetherian_adjoin_finset S fun x _ =>
    isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x)
  have : Finite B := Module.finite_of_finite F
  let A : Matrix (Fin n) (Fin n) B := fun i j =>
    ⟨entry g (i, j), Algebra.subset_adjoin (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))⟩
  let C : Matrix (Fin n) (Fin n) B := fun i j =>
    ⟨entry g⁻¹ (i, j), Algebra.subset_adjoin (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))⟩
  let val := B.val.toRingHom
  have hmap : Function.Injective (fun M : Matrix (Fin n) (Fin n) B => M.map val) := by
    intro M N h
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun Z : Matrix (Fin n) (Fin n) K => Z i j) h)
  have hOne : (1 : Matrix (Fin n) (Fin n) B).map val = 1 :=
    Matrix.map_one val (map_zero _) (map_one _)
  have hAC : A * C = 1 := hmap (by
    change (A * C).map val = (1 : Matrix (Fin n) (Fin n) B).map val
    rw [Matrix.map_mul, hOne]
    exact g.mul_inv)
  have hCA : C * A = 1 := hmap (by
    change (C * A).map val = (1 : Matrix (Fin n) (Fin n) B).map val
    rw [Matrix.map_mul, hOne]
    exact g.inv_mul)
  let g' : Matrix.GeneralLinearGroup (Fin n) B := ⟨A, C, hAC, hCA⟩
  let φ := Matrix.GeneralLinearGroup.map (n := Fin n) val
  have hφ : φ g' = g := Units.ext rfl
  obtain ⟨m, hm, hpow⟩ := (isOfFinOrder_of_finite g').exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  simpa only [map_pow, hφ, map_one] using congrArg φ hpow

/-- The stabilizer of a vector or covector as a subgroup of the ambient matrix group. -/
def coordinateStabilizer {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (dual : Bool) (x : Fin n → K) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := {g | g ∈ G ∧ coordinateAction dual g x = x}
  one_mem' := ⟨G.one_mem, (coordinateAction_one_mul dual).1 x⟩
  mul_mem' {g h} hg hh := ⟨G.mul_mem hg.1 hh.1, by
    rw [(coordinateAction_one_mul dual).2, hh.2, hg.2]⟩
  inv_mem' {g} hg := ⟨G.inv_mem hg.1, by
    have h := (coordinateAction_one_mul dual).2 g⁻¹ g x
    rw [inv_mul_cancel, (coordinateAction_one_mul dual).1, hg.2] at h
    exact h.symm⟩

/-- Adding the stabilizer equations preserves a degree bound of at least one. -/
theorem hasEquationsOfDegree_coordinateStabilizer {K : Type} [Field K] {n D : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (dual : Bool) (x : Fin n → K) :
    HasEquationsOfDegree (coordinateStabilizer G dual x) D := by
  classical
  obtain ⟨S, hS, hG⟩ := hG
  let eqn (i : Fin n) := fixedVectorEquation x i fun j => if dual then (j, i) else (i, j)
  refine ⟨S ∪ Finset.univ.image eqn, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact hS f hf
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      exact (fixedVectorEquation_totalDegree_le_one _ _ _).trans hD
  · intro g
    have hfix : coordinateAction dual g x = x ↔ ∀ i, MvPolynomial.eval
        (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2) (eqn i) = 0 := by
      cases dual
      · exact stdAct_eq_self_iff_fixedVectorEquation g x
      · exact dualAct_eq_self_iff_fixedVectorEquation g x
    change (g ∈ G ∧ coordinateAction dual g x = x) ↔ _
    rw [hG, hfix]
    constructor
    · rintro ⟨hS', hfix'⟩ f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact hS' f hf
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
        exact hfix' i
    · intro h
      exact ⟨fun f hf => h f (Finset.mem_union_left _ hf),
        fun i => h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

open S_mo_289073 in
private theorem zariskiDim_le_of_finset_cover {K : Type} [Field K] {n : ℕ} {ι : Type*}
    (I : Finset ι) (S : ι → Set (Fin n → K)) (d : WithBot ℕ∞)
    (h : ∀ i ∈ I, zariskiDim (S i) ≤ d) :
    zariskiDim (⋃ i ∈ I, S i) ≤ d := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [zariskiDim_empty]
  | @insert i I hi ih =>
    rw [Finset.set_biUnion_insert, zariskiDim_union]
    exact max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial S_mo_289073
open scoped Cardinal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-391091.lean#L109
private theorem integral_dimension {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro a b h
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (I := a.asIdeal) (J := b.asIdeal) h
  · apply iSup_le
    intro l
    let Q := Classical.choice (Ideal.nonempty_primesOver (S := S) l.head.asIdeal)
    obtain ⟨L, hl, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q.val
    exact le_sSup ⟨L, congrArg (fun k : ℕ => (k : WithBot ℕ∞)) hl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-391091.lean#L121
private theorem exists_dimension_eq_trdeg {K A : Type} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) ∧ Algebra.trdeg K A = (d : Cardinal) := by
  obtain ⟨d, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin d) K
  algebraize [g.toRingHom]
  let : Algebra.IsIntegral P A := ⟨hint⟩
  let : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hinj
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin d) K).algebraMap_comp (A := A)
  refine ⟨d, ?_, ?_⟩
  · rw [integral_dimension (R := P), MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp [ringKrullDim_eq_zero_of_field]
  · simpa using hb.cardinalMk_eq_trdeg.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos978.erdos_978.variants.sub_two.R1.H2.R1.H2.R1.H2.lean#L2232
private theorem coordinate_transcendence_basis {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] :
    ∃ d : ℕ, ∃ j : Fin d → Fin n,
      AlgebraicIndependent K (fun a => Ideal.Quotient.mk I (MvPolynomial.X (j a))) ∧
      Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ I) = (d : Cardinal) := by
  classical
  let A := MvPolynomial (Fin n) K ⧸ I
  let x : Fin n → A := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
  have hx : MvPolynomial.aeval x = Ideal.Quotient.mkₐ K I := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X]
    rfl
  have hg : Algebra.adjoin K (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, hx]
    exact (AlgHom.range_eq_top _).mpr Ideal.Quotient.mk_surjective
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) A := by
    rw [hg]
    constructor
    intro a
    exact isAlgebraic_algebraMap (R := (⊤ : Subalgebra K A)) ⟨a, trivial⟩
  obtain ⟨t, ht, htb⟩ := exists_isTranscendenceBasis_subset (R := K) (A := A) (Set.range x)
  have htfin : t.Finite := (Set.finite_range x).subset ht
  let : Fintype t := htfin.fintype
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  choose j hj using fun a : Fin (Fintype.card t) => ht (e a).property
  refine ⟨Fintype.card t, j, ?_, ?_⟩
  · have hi := htb.1.comp e e.injective
    simpa only [Function.comp_def, ← hj] using hi
  · rw [← htb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]

private theorem ringKrullDim_quotient_ge_iff_minimalPrime {R : Type} [CommRing R]
    (I : Ideal R) (d : ℕ) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) ↔
      ∃ P ∈ I.minimalPrimes, (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  constructor
  · rw [ringKrullDim_quotient, Order.le_krullDim_iff]
    rintro ⟨l, hl⟩
    have := (l 0).1.isPrime
    obtain ⟨P, hP, hP0⟩ := Ideal.exists_minimalPrimes_le (l 0).2
    refine ⟨P, hP, ?_⟩
    rw [ringKrullDim_quotient, Order.le_krullDim_iff]
    exact ⟨⟨l.length,
      fun i => ⟨(l i).1, hP0.trans (l.monotone (Fin.zero_le i))⟩, l.step⟩, hl⟩
  · rintro ⟨P, hP, hd⟩
    exact hd.trans (ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective hP.1.2))

private theorem isRadical_vanishingIdeal {K : Type} [Field K] {n : ℕ}
    (S : Set (Fin n → K)) : (vanishingIdeal K S).IsRadical := by
  intro f hf
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hf
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  have h := mem_vanishingIdeal_iff.mp hm x hx
  rw [map_pow] at h
  exact eq_zero_of_pow_eq_zero h

private theorem quotient_rename_eq_aeval {K : Type} [Field K] {n d : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K)) (j : Fin d → Fin n) :
    (Ideal.Quotient.mkₐ K P).comp (rename j) =
      aeval (fun i => Ideal.Quotient.mk P (X (j i))) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- A subset of affine space has dimension at least `d` if and only if some
projection to `d` coordinates has zero vanishing ideal. -/
theorem zariskiDim_ge_iff_exists_dense_coordinate_projection {K : Type} [Field K] {n d : ℕ}
    (S : Set (Fin n → K)) :
    (d : WithBot ℕ∞) ≤ zariskiDim S ↔
      ∃ j : Fin d → Fin n,
        vanishingIdeal K ((fun x : Fin n → K => x ∘ j) '' S) = ⊥ := by
  classical
  let I := vanishingIdeal K S
  have hdense (j : Fin d → Fin n) :
      vanishingIdeal K ((fun x : Fin n → K => x ∘ j) '' S) =
        Ideal.comap (rename j).toRingHom I := by
    ext f
    change f ∈ vanishingIdeal K _ ↔ rename j f ∈ vanishingIdeal K S
    simp [mem_vanishingIdeal_iff, eval_rename]
  change (d : WithBot ℕ∞) ≤ ringKrullDim (_ ⧸ I) ↔ _
  simp only [hdense]
  rw [ringKrullDim_quotient_ge_iff_minimalPrime]
  constructor
  · rintro ⟨P, hP, hdim⟩
    let : P.IsPrime := hP.1.1
    obtain ⟨e, j, hj, ht⟩ := coordinate_transcendence_basis P
    obtain ⟨f, hf, hftr⟩ := exists_dimension_eq_trdeg (K := K)
      (A := MvPolynomial (Fin n) K ⧸ P)
    have hef : e = f := by exact_mod_cast ht.symm.trans hftr
    subst f
    have hde : d ≤ e := by rw [hf] at hdim; exact_mod_cast hdim
    let j' := j ∘ Fin.castLE hde
    have hj' := hj.comp (Fin.castLE hde) (Fin.castLE_injective hde)
    refine ⟨j', eq_bot_iff.mpr fun p hp => ?_⟩
    change rename j' p ∈ I at hp
    have hz : aeval (fun i => Ideal.Quotient.mk P (X (j' i))) p = 0 := by
      rw [← quotient_rename_eq_aeval]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hP.1.2 hp)
    exact Ideal.mem_bot.mpr (hj' (hz.trans (map_zero _).symm))
  · rintro ⟨j, hj⟩
    have hP : ∃ P ∈ I.minimalPrimes, Ideal.comap (rename j).toRingHom P = ⊥ := by
      by_contra! h
      let t := I.minimalPrimes
      let : Fintype t := I.finite_minimalPrimes_of_isNoetherianRing.fintype
      have hex (P : t) : ∃ p : MvPolynomial (Fin d) K,
          p ≠ 0 ∧ rename j p ∈ P.val := by
        have h' := h P.val P.property
        obtain ⟨p, hmem, hn⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr h')
        exact ⟨p, fun hz => hn (hz ▸ Ideal.zero_mem _), hmem⟩
      choose p hp using hex
      let f := ∏ P : t, p P
      have hmem : rename j f ∈ I := by
        have hr : sInf I.minimalPrimes = I :=
          I.sInf_minimalPrimes.trans (isRadical_vanishingIdeal S).radical
        rw [← hr, Submodule.mem_sInf]
        intro P hP
        let Q : Ideal (MvPolynomial (Fin n) K) := P
        have hQ : Q ∈ I.minimalPrimes := hP
        change rename j f ∈ Q
        rw [map_prod]
        let : Q.IsPrime := hQ.1.1
        exact Ideal.IsPrime.prod_mem_iff.mpr
          ⟨⟨Q, hQ⟩, Finset.mem_univ _, (hp ⟨Q, hQ⟩).2⟩
      have hzero : f ∈ Ideal.comap (rename j).toRingHom I := hmem
      rw [hj, Ideal.mem_bot] at hzero
      exact (Finset.prod_ne_zero_iff.mpr fun P _ => (hp P).1) hzero
    obtain ⟨P, hP, hPj⟩ := hP
    let : P.IsPrime := hP.1.1
    refine ⟨P, hP, ?_⟩
    have hAI : AlgebraicIndependent K (fun i => Ideal.Quotient.mk P (X (j i))) := by
      rw [algebraicIndependent_iff, ← quotient_rename_eq_aeval]
      intro p hp
      have hmem : rename j p ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hp
      change p ∈ Ideal.comap (rename j).toRingHom P at hmem
      rwa [hPj, Ideal.mem_bot] at hmem
    obtain ⟨e, he, ht⟩ := exists_dimension_eq_trdeg (K := K)
      (A := MvPolynomial (Fin n) K ⧸ P)
    have hde := hAI.cardinalMk_le_trdeg
    rw [Cardinal.mk_fin, ht] at hde
    rw [he]
    exact_mod_cast hde

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial
open AlgebraicGeometry CategoryTheory Limits

universe u

noncomputable section

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/AlgebraicGeometry/RationalPoint/Image.lean#L71
private theorem exists_scheme_lift_of_mem_range {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (p : Spec (.of K) ⟶ Y)
    {S : Set X} (hS : IsLocallyClosed S) (hp : p (IsLocalRing.closedPoint K) ∈ f '' S) :
    ∃ q : Spec (.of K) ⟶ X, q ≫ f = p ∧ q (IsLocalRing.closedPoint K) ∈ S := by
  obtain ⟨x, hx, hxp⟩ := hp
  obtain ⟨z, hzx, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := p) x
    (IsLocalRing.closedPoint K) hxp
  let a := pullback.fst f p
  let b := pullback.snd f p
  let : JacobsonSpace ↥(pullback f p : Scheme) := LocallyOfFiniteType.jacobsonSpace b
  obtain ⟨y, hyS, hy⟩ := nonempty_inter_closedPoints (Z := a ⁻¹' S)
    ⟨z, Set.mem_preimage.mpr (hzx.symm ▸ hx)⟩ (hS.preimage a.continuous)
  have hyc : IsClosed {y} := mem_closedPoints_iff.mp hy
  refine ⟨pointOfClosedPoint b y hyc ≫ a, ?_, ?_⟩
  · dsimp only [a]
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]
  · let t : ↥(Spec (.of K)) := IsLocalRing.closedPoint K
    exact ((pointOfClosedPoint b y hyc).comp_apply a t).symm ▸
      (pointOfClosedPoint_apply b y hyc t).symm ▸ hyS

private theorem exists_ring_lift_of_comap_eq {R S K : Type} [CommRing R] [CommRing S]
    [Field K] [IsAlgClosed K] (f : R →+* S) (hf : f.FiniteType) (e : R →+* K)
    {T : Set (PrimeSpectrum S)} (hT : Topology.IsConstructible T)
    (he : PrimeSpectrum.comap e (IsLocalRing.closedPoint K) ∈ PrimeSpectrum.comap f '' T) :
    ∃ g : S →+* K, g.comp f = e ∧ PrimeSpectrum.comap g (IsLocalRing.closedPoint K) ∈ T := by
  let F := Spec.map (CommRingCat.ofHom f)
  let E := Spec.map (CommRingCat.ofHom e)
  let : LocallyOfFiniteType F := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hf
  obtain ⟨D, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hT
  obtain ⟨P, hP, hPeq⟩ := he
  obtain ⟨C, hC, hPC⟩ := Set.mem_iUnion₂.mp hP
  have hCclosed : IsLocallyClosed C.toSet :=
    (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed.inter
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl.isLocallyClosed
  obtain ⟨q, hq, hqC⟩ := exists_scheme_lift_of_mem_range F E hCclosed ⟨P, hPC, hPeq⟩
  let g := Spec.preimage q
  have hq' : Spec.map g = q := Spec.map_preimage q
  refine ⟨g.hom, ?_, Set.mem_iUnion₂.mpr ⟨C, hC, ?_⟩⟩
  · change (CommRingCat.ofHom f ≫ g).hom = (CommRingCat.ofHom e).hom
    congr 1
    apply Spec.map_inj.mp
    rw [Spec.map_comp, hq']
    exact hq
  · change (Spec.map g) (IsLocalRing.closedPoint K) ∈ C.toSet
    rwa [hq']

private def integralEvaluation {α K : Type} [Field K] (v : α → K) :
    MvPolynomial α ℤ →+* K := eval₂Hom (Int.castRingHom K) v

private def evaluationPoint {α K : Type} [Field K] (v : α → K) :
    PrimeSpectrum (MvPolynomial α ℤ) :=
  PrimeSpectrum.comap (integralEvaluation v) (IsLocalRing.closedPoint K)

private theorem closedPoint_field_asIdeal (K : Type) [Field K] :
    (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal = ⊥ := by
  have h := (IsLocalRing.closedPoint K : PrimeSpectrum K).isPrime.ne_top
  rcases Ideal.eq_bot_or_top (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal with he | he
  · exact he
  · exact (h he).elim

private theorem mem_evaluationPoint {α K : Type} [Field K] (v : α → K) (p : MvPolynomial α ℤ) :
    p ∈ (evaluationPoint v).asIdeal ↔ integralEvaluation v p = 0 := by
  change integralEvaluation v p ∈ (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal ↔ _
  rw [closedPoint_field_asIdeal, Ideal.mem_bot]

private theorem comap_rename_evaluationPoint {α β K : Type} [Field K]
    (f : α → β) (v : β → K) : PrimeSpectrum.comap (rename f).toRingHom (evaluationPoint v) =
      evaluationPoint (v ∘ f) := by
  apply PrimeSpectrum.ext
  ext p
  change rename f p ∈ (evaluationPoint v).asIdeal ↔ p ∈ (evaluationPoint (v ∘ f)).asIdeal
  rw [mem_evaluationPoint, mem_evaluationPoint]
  change (rename f p).eval₂ (Int.castRingHom K) v = 0 ↔ _
  rw [eval₂_rename]
  rfl

private theorem finiteType_rename {α β : Type} [Finite β] (f : α → β) :
    (rename (R := ℤ) f).toRingHom.FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (MvPolynomial α ℤ))
  rw [show (rename (R := ℤ) f).toRingHom.comp (algebraMap ℤ (MvPolynomial α ℤ)) =
    algebraMap ℤ (MvPolynomial β ℤ) from (rename (R := ℤ) f).comp_algebraMap,
    RingHom.finiteType_algebraMap]
  infer_instance

private theorem evaluationPoint_mem_comap_rename_image {α β K : Type} [Finite β]
    [Field K] [IsAlgClosed K] (f : α → β) (v : α → K)
    {S : Set (PrimeSpectrum (MvPolynomial β ℤ))} (hS : Topology.IsConstructible S) :
    evaluationPoint v ∈ PrimeSpectrum.comap (rename f).toRingHom '' S ↔
      ∃ w : β → K, w ∘ f = v ∧ evaluationPoint w ∈ S := by
  constructor
  · intro hv
    obtain ⟨g, hg, hgS⟩ := exists_ring_lift_of_comap_eq (rename f).toRingHom
      (finiteType_rename f) (integralEvaluation v) hS hv
    let w : β → K := fun j => g (X j)
    have hw : integralEvaluation w = g := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [integralEvaluation, eval₂Hom_C]
        simp
      · intro j
        exact eval₂Hom_X' _ _ _
    refine ⟨w, ?_, ?_⟩
    · funext i
      have hi := RingHom.congr_fun hg (X i)
      simpa only [w, Function.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, rename_X, integralEvaluation, eval₂Hom_X'] using hi
    · rwa [evaluationPoint, hw]
  · rintro ⟨w, hw, hwS⟩
    refine ⟨_, hwS, ?_⟩
    rw [comap_rename_evaluationPoint, hw]

private def polynomialOfTerm {α : Type} (t : Language.ring.Term α) : MvPolynomial α ℤ :=
  let := compatibleRingOfRing (MvPolynomial α ℤ)
  t.realize X

private theorem realize_polynomialOfTerm {α K : Type} [Field K] [CompatibleRing K]
    (t : Language.ring.Term α) (v : α → K) :
    integralEvaluation v (polynomialOfTerm t) = t.realize v := by
  let := compatibleRingOfRing (MvPolynomial α ℤ)
  change integralEvaluation v (t.realize X) = t.realize v
  induction t with
  | var i => exact eval₂Hom_X' _ _ _
  | func f ts ih =>
    change ringFunc _ at f
    cases f
    · change integralEvaluation v ((Term.func addFunc ts).realize X) =
        (Term.func addFunc ts).realize v
      simp only [Term.realize_func, CompatibleRing.funMap_add, map_add, ih]
    · change integralEvaluation v ((Term.func mulFunc ts).realize X) =
        (Term.func mulFunc ts).realize v
      simp only [Term.realize_func, CompatibleRing.funMap_mul, map_mul, ih]
    · change integralEvaluation v ((Term.func negFunc ts).realize X) =
        (Term.func negFunc ts).realize v
      simp only [Term.realize_func, CompatibleRing.funMap_neg, map_neg, ih]
    · change integralEvaluation v ((Term.func zeroFunc ts).realize X) =
        (Term.func zeroFunc ts).realize v
      simp only [Term.realize_func, CompatibleRing.funMap_zero, map_zero]
    · change integralEvaluation v ((Term.func oneFunc ts).realize X) =
        (Term.func oneFunc ts).realize v
      simp only [Term.realize_func, CompatibleRing.funMap_one, map_one]

private def formulaEvaluationPoint {α K : Type} [Field K] {n : ℕ}
    (v : α → K) (x : Fin n → K) : PrimeSpectrum (MvPolynomial (α ⊕ Fin n) ℤ) :=
  evaluationPoint (Sum.elim v x)

private def addBoundVariable {α : Type} (n : ℕ) : α ⊕ Fin n → α ⊕ Fin (n + 1) :=
  Sum.map id Fin.castSucc

private theorem restrict_snoc {α K : Type} {n : ℕ} (v : α → K) (x : Fin n → K) (a : K) :
    Sum.elim v (Fin.snoc x a) ∘ addBoundVariable n = Sum.elim v x := by
  funext i
  cases i <;> simp [addBoundVariable]

-- A constructible set whose integer equations define the formula in every algebraically closed field.
theorem exists_constructible_realization {α : Type} [Finite α] {n : ℕ}
    (φ : Language.ring.BoundedFormula α n) :
    ∃ S : Set (PrimeSpectrum (MvPolynomial (α ⊕ Fin n) ℤ)), Topology.IsConstructible S ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K] (v : α → K) (x : Fin n → K),
        φ.Realize v x ↔ formulaEvaluationPoint v x ∈ S := by
  classical
  induction φ with
  | falsum => exact ⟨∅, Topology.IsConstructible.empty, fun _ _ _ _ _ _ => Iff.rfl⟩
  | @equal n a b =>
    let p := polynomialOfTerm a - polynomialOfTerm b
    refine ⟨(↑(PrimeSpectrum.basicOpen p) : Set _)ᶜ,
      PrimeSpectrum.isConstructible_basicOpen.compl, fun K _ _ _ v x => ?_⟩
    change (a.bdEqual b).Realize v x ↔ _
    rw [BoundedFormula.realize_bdEqual, PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl]
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change _ ↔ p ∈ (evaluationPoint (Sum.elim v x)).asIdeal
    rw [mem_evaluationPoint, map_sub, sub_eq_zero, realize_polynomialOfTerm,
      realize_polynomialOfTerm]
  | rel R _ => exact R.elim
  | @imp n a b ha hb =>
    obtain ⟨S, hS, hSreal⟩ := ha
    obtain ⟨T, hT, hTreal⟩ := hb
    refine ⟨Sᶜ ∪ T, hS.compl.union hT, fun K _ _ _ v x => ?_⟩
    rw [BoundedFormula.realize_imp, hSreal K, hTreal K]
    simp [imp_iff_not_or]
  | @all n a ha =>
    obtain ⟨S, hS, hSreal⟩ := ha
    let f := (rename (R := ℤ) (addBoundVariable (α := α) n)).toRingHom
    have hf := finiteType_rename (α := α ⊕ Fin n) (addBoundVariable (α := α) n)
    refine ⟨(PrimeSpectrum.comap f '' Sᶜ)ᶜ,
      (PrimeSpectrum.isConstructible_comap_image
        (RingHom.FinitePresentation.of_finiteType.mp hf) hS.compl).compl,
      fun K _ _ _ v x => ?_⟩
    rw [BoundedFormula.realize_all, Set.mem_compl_iff, formulaEvaluationPoint,
      evaluationPoint_mem_comap_rename_image _ _ hS.compl]
    simp only [hSreal K, Set.mem_compl_iff]
    constructor
    · intro h
      rintro ⟨w, hw, hws⟩
      let t := w (Sum.inr (Fin.last n))
      have he : w = Sum.elim v (Fin.snoc x t) := by
        funext i
        rcases i with i | i
        · exact congrFun hw (Sum.inl i)
        · induction i using Fin.lastCases with
          | last => simp [t]
          | cast j => simpa [addBoundVariable] using congrFun hw (Sum.inr j)
      exact hws (he.symm ▸ h t)
    · intro h a
      by_contra hn
      apply h
      exact ⟨_, restrict_snoc v x a, hn⟩

end

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial S_mo_289073

noncomputable section

private theorem exists_constructible_formula_data {α : Type} [Finite α]
    (φ : Language.ring.Formula α) :
    ∃ D : PrimeSpectrum.ConstructibleSetData (MvPolynomial α ℤ),
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K] (v : α → K),
        φ.Realize v ↔ evaluationPoint v ∈ D.toSet := by
  obtain ⟨S, hS, hφ⟩ := exists_constructible_realization φ
  obtain ⟨D, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hS
  let f : α ⊕ Fin 0 → α := Sum.elim id Fin.elim0
  refine ⟨D.map (rename f).toRingHom, fun K _ _ _ v => ?_⟩
  rw [PrimeSpectrum.ConstructibleSetData.toSet_map, Set.mem_preimage,
    comap_rename_evaluationPoint]
  have hv : v ∘ f = Sum.elim v (default : Fin 0 → K) := by
    funext a
    cases a with
    | inl a => rfl
    | inr a => exact a.elim0
  rw [hv]
  exact hφ K v default

private theorem evaluationPoint_mem_constructible_data {α K : Type} [Field K]
    (D : PrimeSpectrum.ConstructibleSetData (MvPolynomial α ℤ)) (v : α → K) :
    evaluationPoint v ∈ D.toSet ↔ ∃ b ∈ D,
      (∀ i, integralEvaluation v (b.g i) = 0) ∧ integralEvaluation v b.f ≠ 0 := by
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus,
    Set.range_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_evaluationPoint]
  exact exists_congr fun _ => exists_prop

private def specializePolynomial {α β K : Type} [Field K] (v : α → K)
    (p : MvPolynomial (α ⊕ β) ℤ) : MvPolynomial β K :=
  MvPolynomial.map (integralEvaluation v)
    (sumAlgEquiv ℤ β α (rename (Equiv.sumComm α β) p))

private theorem eval_specializePolynomial {α β K : Type} [Field K] (v : α → K) (x : β → K)
    (p : MvPolynomial (α ⊕ β) ℤ) :
    eval x (specializePolynomial v p) = integralEvaluation (Sum.elim v x) p := by
  let f := ((eval x).comp (MvPolynomial.map (integralEvaluation v))).comp
    ((sumAlgEquiv ℤ β α).toAlgHom.toRingHom.comp (rename (Equiv.sumComm α β)).toRingHom)
  change f p = integralEvaluation (Sum.elim v x) p
  suffices h : f = integralEvaluation (Sum.elim v x) from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [f, integralEvaluation]
  · intro i
    cases i <;>
      simp [f, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, integralEvaluation]

private def integerPolynomialZeroFormula {α : Type} (p : MvPolynomial α ℤ) :
    Language.ring.Formula α :=
  (termOfFreeCommRing (eval₂Hom (Int.castRingHom _) FreeCommRing.of p)).equal 0

private theorem realize_integerPolynomialZeroFormula {α K : Type} [Field K] [CompatibleRing K]
    (p : MvPolynomial α ℤ) (v : α → K) :
    (integerPolynomialZeroFormula p).Realize v ↔ integralEvaluation v p = 0 := by
  rw [integerPolynomialZeroFormula, Formula.realize_equal, realize_zero,
    realize_termOfFreeCommRing, map_eval₂Hom]
  have h : (FreeCommRing.lift v).comp (Int.castRingHom (FreeCommRing α)) = Int.castRingHom K := by
    ext r
    simp
  simp only [h, FreeCommRing.lift_of, integralEvaluation]

private theorem vanishingIdeal_eq_bot_iff_exists_avoiding {β K : Type} [Field K] [Infinite K]
    (S : Set (β → K)) (T : Finset (MvPolynomial β K))
    (hST : ∀ y z : β → K, (∀ p ∈ T, eval y p = 0 ↔ eval z p = 0) → (y ∈ S ↔ z ∈ S)) :
    vanishingIdeal K S = ⊥ ↔ ∃ y ∈ S, ∀ p ∈ T, p = 0 ∨ eval y p ≠ 0 := by
  classical
  let Q := ∏ p ∈ T.filter (· ≠ 0), p
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (Finset.mem_filter.mp hp).2
  have hQeval (y : β → K) : eval y Q ≠ 0 ↔ ∀ p ∈ T, p = 0 ∨ eval y p ≠ 0 := by
    simp only [Q, map_prod, Finset.prod_ne_zero_iff, Finset.mem_filter, and_imp]
    exact forall_congr' fun p => forall_congr' fun _ => by tauto
  constructor
  · intro h
    by_contra! h'
    have he : Q ∈ vanishingIdeal K S := mem_vanishingIdeal_iff.mpr fun y hy => by
      by_contra hn
      obtain ⟨p, hp, hp0, hpz⟩ := h' y hy
      exact ((hQeval y).mp hn p hp).resolve_left hp0 hpz
    rw [h, Ideal.mem_bot] at he
    exact hQ he
  · rintro ⟨y, hy, hye⟩
    refine eq_bot_iff.mpr fun f hf => Ideal.mem_bot.mpr ?_
    by_contra hfn
    have hnf : Q * f ≠ 0 := mul_ne_zero hQ hfn
    obtain ⟨z, hz⟩ : ∃ z : β → K, eval z (Q * f) ≠ 0 := by
      by_contra! h
      exact hnf (MvPolynomial.funext h)
    rw [map_mul, mul_ne_zero_iff] at hz
    have hzS : z ∈ S := (hST y z (fun p hp => by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · simp [(hye p hp).resolve_left hp0, ((hQeval z).mp hz.1 p hp).resolve_left hp0])).mp hy
    exact hz.2 (mem_vanishingIdeal_iff.mp hf z hzS)

/-- Density of the fibers of a fixed first-order formula is uniformly first-order over
algebraically closed fields, with the same formula in every characteristic. -/
theorem exists_density_formula {α β : Type} [Finite α] [Finite β]
    (φ : Language.ring.Formula (α ⊕ β)) :
    ∃ ψ : Language.ring.Formula α,
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K] (v : α → K),
        ψ.Realize v ↔ vanishingIdeal K {x : β → K | φ.Realize (Sum.elim v x)} = ⊥ := by
  classical
  obtain ⟨D, hD⟩ := exists_constructible_formula_data φ
  let T := (D.image fun b => b.f) ∪ (D.biUnion fun b => Finset.univ.image b.g)
  let atom (p : T) := integerPolynomialZeroFormula p.val
  refine ⟨Formula.iExs β (φ ⊓ Formula.iInf (fun p : T =>
    (Formula.relabel Sum.inl (Formula.iAlls β (atom p))) ⊔ (atom p).not)),
    fun K _ _ _ v => ?_⟩
  let S : Set (β → K) := {x | φ.Realize (Sum.elim v x)}
  have hST (y z : β → K) (h : ∀ p ∈ T,
      integralEvaluation (Sum.elim v y) p = 0 ↔ integralEvaluation (Sum.elim v z) p = 0) :
      y ∈ S ↔ z ∈ S := by
    change φ.Realize (Sum.elim v y) ↔ φ.Realize (Sum.elim v z)
    rw [hD K, hD K, evaluationPoint_mem_constructible_data, evaluationPoint_mem_constructible_data]
    refine exists_congr (fun b => and_congr_right (fun hb => and_congr ?_ ?_))
    · exact forall_congr' fun i => h _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
    · exact not_congr (h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)))
  let T' := T.image (specializePolynomial (β := β) v)
  have hST' (y z : β → K) (h : ∀ p ∈ T', eval y p = 0 ↔ eval z p = 0) :
      y ∈ S ↔ z ∈ S := by
    apply hST
    intro p hp
    simpa only [eval_specializePolynomial] using
      h (specializePolynomial v p) (Finset.mem_image_of_mem _ hp)
  rw [vanishingIdeal_eq_bot_iff_exists_avoiding S T' hST']
  simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf, Formula.realize_sup,
    Formula.realize_not, Formula.realize_relabel, Formula.realize_iAlls, atom,
    realize_integerPolynomialZeroFormula, Sum.elim_comp_inl]
  change (∃ y ∈ S, ∀ p : T,
    (∀ z : β → K, integralEvaluation (Sum.elim v z) p.val = 0) ∨
      integralEvaluation (Sum.elim v y) p.val ≠ 0) ↔ _
  simp only [T', Finset.forall_mem_image, ← eval_specializePolynomial, Subtype.forall]
  simp only [show ∀ p : MvPolynomial β K,
    (∀ z : β → K, eval z p = 0) ↔ p = 0 from
      fun p => ⟨fun hp => MvPolynomial.funext (fun z => (hp z).trans (map_zero _).symm),
        fun h z => h ▸ map_zero (eval z)⟩]

end

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial S_mo_289073

noncomputable section

private def coordinateProjectionFormula {α : Type} {n d : ℕ}
    (φ : Language.ring.Formula (α ⊕ Fin n)) (j : Fin d → Fin n) :
    Language.ring.Formula (α ⊕ Fin d) :=
  Formula.iExs (Fin n) <|
    (φ.relabel (Sum.map Sum.inl id)) ⊓
      Formula.iInf (fun i : Fin d => ringEqual
        (FreeCommRing.of (Sum.inr (j i))) (FreeCommRing.of (Sum.inl (Sum.inr i))))

private theorem realize_coordinateProjectionFormula {α K : Type} [Field K]
    [CompatibleRing K] {n d : ℕ}
    (φ : Language.ring.Formula (α ⊕ Fin n)) (j : Fin d → Fin n) (v : α → K) (y : Fin d → K) :
    (coordinateProjectionFormula φ j).Realize (Sum.elim v y) ↔
      y ∈ (fun x : Fin n → K => x ∘ j) '' {x | φ.Realize (Sum.elim v x)} := by
  rw [coordinateProjectionFormula, Formula.realize_iExs]
  apply exists_congr
  intro x
  have hcomp : Sum.elim (Sum.elim v y) x ∘ Sum.map Sum.inl id = Sum.elim v x := by
    funext a
    cases a <;> rfl
  simp only [Formula.realize_inf, Formula.realize_relabel, hcomp, Formula.realize_iInf,
    realize_ringEqual, FreeCommRing.lift_of, Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq,
    funext_iff, Function.comp_apply]

/-- Each fixed dimension threshold of a ring-definable set is uniformly ring-definable. -/
theorem exists_zariskiDim_ge_formula {α : Type} [Finite α] {n : ℕ}
    (φ : Language.ring.Formula (α ⊕ Fin n)) (d : ℕ) :
    ∃ ψ : Language.ring.Formula α,
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K] (v : α → K),
        ψ.Realize v ↔ (d : WithBot ℕ∞) ≤ zariskiDim {x | φ.Realize (Sum.elim v x)} := by
  classical
  choose ψ hψ using fun j : Fin d → Fin n => exists_density_formula (coordinateProjectionFormula φ j)
  refine ⟨Formula.iSup ψ, fun K _ _ _ v => ?_⟩
  rw [Formula.realize_iSup, zariskiDim_ge_iff_exists_dense_coordinate_projection]
  apply exists_congr
  intro j
  rw [hψ j K]
  rw [show {y | (coordinateProjectionFormula φ j).Realize (Sum.elim v y)} =
    (fun x : Fin n → K => x ∘ j) '' {x | φ.Realize (Sum.elim v x)} from
      Set.ext (realize_coordinateProjectionFormula φ j v)]

private def dimensionEqFormula {α : Type} (lower upper : Language.ring.Formula α) :
    Language.ring.Formula α := lower ⊓ upper.not

private theorem realize_dimensionEqFormula {α K : Type} [Field K] [CompatibleRing K]
    (lower upper : Language.ring.Formula α) (v : α → K) (s : ℕ) (dim : WithBot ℕ∞)
    (hl : lower.Realize v ↔ (s : WithBot ℕ∞) ≤ dim)
    (hu : upper.Realize v ↔ ((s + 1 : ℕ) : WithBot ℕ∞) ≤ dim) :
    (dimensionEqFormula lower upper).Realize v ↔ dim = (s : WithBot ℕ∞) := by
  rw [dimensionEqFormula, Formula.realize_inf, Formula.realize_not, hl, hu]
  constructor
  · rintro ⟨h1, h2⟩
    cases dim with
    | bot => exact (not_le_of_gt (WithBot.bot_lt_coe _) h1).elim
    | coe dim =>
      cases dim with
      | top => exact (h2 (by simp)).elim
      | coe dim =>
        have hlo : s ≤ dim := by exact_mod_cast h1
        have hhi : ¬s + 1 ≤ dim := fun h => h2 (by exact_mod_cast h)
        have h : dim = s := by omega
        simp [h]
  · rintro rfl
    refine ⟨le_rfl, ?_⟩
    intro h
    have h' : s + 1 ≤ s := by exact_mod_cast h
    omega

/-- Modality on quasifree points is uniformly first-order for a fixed support of group equations. -/
theorem exists_quasifree_modality_formula {δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (D m : ℕ) (h1 : 1 ≤ D)
    (hD : ∀ i, ∀ e ∈ mons i, (e.sum fun _ k => k) ≤ D) :
    ∃ ψ : Bool → Language.ring.Formula (CoefficientIndices mons),
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K]
        (c : CoefficientIndices mons → K) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)),
        (∀ g : Matrix.GeneralLinearGroup (Fin n) K, g ∈ G ↔
          ∀ i, eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
            (polynomialWithCoefficients mons c i) = 0) →
        ∀ dual, (ψ dual).Realize c ↔ ModalityAtLeast G (coordinateAction dual) m := by
  classical
  obtain ⟨φ, hφ⟩ := exists_quasifree_formula mons D h1 hD
  choose od hod using fun (dual : Bool) (s : ℕ) =>
    exists_zariskiDim_ge_formula (orbitRelationFormula mons dual) s
  let stratum (dual : Bool) (s : ℕ) :=
    φ dual ⊓ dimensionEqFormula (od dual s) (od dual (s + 1))
  choose sd hsd using fun (dual : Bool) (s : ℕ) => exists_zariskiDim_ge_formula (stratum dual s) (s + m)
  refine ⟨fun dual => Formula.iSup (fun s : Fin (n + 1) => sd dual s), ?_⟩
  intro K _ _ _ c G hG dual
  have horbit (s : ℕ) (x : Fin n → K) :
      (od dual s).Realize (Sum.elim c x) ↔
        (s : WithBot ℕ∞) ≤ zariskiDim (orbitOf G (coordinateAction dual) x) := by
    rw [hod]
    rw [show {y | (orbitRelationFormula mons dual).Realize (Sum.elim (Sum.elim c x) y)} =
      orbitOf G (coordinateAction dual) x from
        Set.ext (realize_orbitRelationFormula mons dual c G hG x)]
  have hStratum (s : ℕ) (x : Fin n → K) :
      (stratum dual s).Realize (Sum.elim c x) ↔ x ∈ quasifreeStratum G (coordinateAction dual) s := by
    dsimp only [stratum]
    rw [Formula.realize_inf, hφ K c G hG,
      realize_dimensionEqFormula _ _ _ s _ (horbit s x) (horbit (s + 1) x)]
    rfl
  have hsd' (s : ℕ) : (sd dual s).Realize c ↔
      ((s + m : ℕ) : WithBot ℕ∞) ≤ zariskiDim (quasifreeStratum G (coordinateAction dual) s) := by
    rw [hsd]
    rw [show {x | (stratum dual s).Realize (Sum.elim c x)} =
      quasifreeStratum G (coordinateAction dual) s from Set.ext (hStratum s)]
  rw [Formula.realize_iSup, ModalityAtLeast]
  simp only [hsd']
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    have hne : (quasifreeStratum G (coordinateAction dual) s).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, zariskiDim_empty] at hs
      exact (not_le_of_gt (WithBot.bot_lt_coe _) hs)
    obtain ⟨d, hd, he⟩ := exists_zariskiDim_eq_nat hne
    rw [he] at hs
    have hsm : s + m ≤ d := by exact_mod_cast hs
    exact ⟨⟨s, by omega⟩, hs.trans_eq he.symm⟩

end

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field S_mo_289073

/-- The comparison at a fixed modality threshold transfers from sufficiently large prime
characteristics for bounded-degree algebraic subgroups. -/
theorem characteristicZero_quasifree_modality_comparison (n m : ℕ)
    (hPrime : ∀ D, ∃ B, ∀ p : Nat.Primes, B < p.1 →
      letI : Fact p.1.Prime := ⟨p.2⟩
      let K := AlgebraicClosure (ZMod p.1)
      ∀ G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K), HasEquationsOfDegree G D →
        (ModalityAtLeast G stdAct m ↔ ModalityAtLeast G dualAct m))
    (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (hG : IsAlgebraicSubgroup K n G) :
    (ModalityAtLeast G stdAct m ↔ ModalityAtLeast G dualAct m) := by
  classical
  let := compatibleRingOfRing K
  obtain ⟨P, hP⟩ := exists_finite_equations hG
  let δ := {f // f ∈ P}
  let mons (i : δ) := i.1.support
  let D := max 1 (P.sup MvPolynomial.totalDegree)
  have hD (i : δ) (e : MatrixIndices n →₀ ℕ) (he : e ∈ mons i) :
      (e.sum fun _ k => k) ≤ D :=
    (MvPolynomial.le_totalDegree he).trans
      ((Finset.le_sup (f := MvPolynomial.totalDegree) i.2).trans (le_max_right _ _))
  obtain ⟨F, hF⟩ := exists_quasifree_modality_formula mons D m (le_max_left _ _) hD
  let body := (subgroupFormula mons).imp ((F false).iff (F true))
  let sentence : Language.ring.Sentence := Formula.iAlls (CoefficientIndices mons) (body.relabel Sum.inr)
  have hSentence (L : Type) [Field L] [CompatibleRing L] :
      sentence.Realize L ↔ ∀ c : CoefficientIndices mons → L, (subgroupFormula mons).Realize c →
        ((F false).Realize c ↔ (F true).Realize c) := by
    simp only [sentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
      Function.comp_def, Sum.elim_inr, body, Formula.realize_imp, Formula.realize_iff]
  obtain ⟨B, hB⟩ := hPrime D
  have htrue : Theory.ACF 0 ⊨ᵇ sentence := by
    apply acf_zero_realize_of_large_prime_realize sentence B
    intro p hp
    let : Fact p.1.Prime := ⟨p.2⟩
    let L := AlgebraicClosure (ZMod p.1)
    let := compatibleRingOfRing L
    apply (hSentence L).mpr
    intro c hc
    obtain ⟨H, hH⟩ := (realize_subgroupFormula mons c).mp hc
    have hbounded : HasEquationsOfDegree H D := by
      let := Fintype.ofFinite δ
      refine ⟨Finset.univ.image (polynomialWithCoefficients mons c), ?_, ?_⟩
      · intro f hf
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hf
        exact polynomialWithCoefficients_totalDegree_le mons c d D (hD d)
      · intro g
        rw [hH]
        constructor
        · intro h f hf
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hf
          exact h d
        · intro h d
          exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
    rw [hF L c H hH false, hF L c H hH true]
    exact hB p hp H hbounded
  have hK := (ACF_isComplete (.inr rfl)).realize_sentence_iff sentence K |>.mpr htrue
  let c : CoefficientIndices mons → K := fun i => i.1.1.coeff i.2.1
  have hgroup (g : Matrix.GeneralLinearGroup (Fin n) K) : g ∈ G ↔
      ∀ d, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
        (polynomialWithCoefficients mons c d) = 0 := by
    rw [hP g]
    simp only [show ∀ d : δ, polynomialWithCoefficients mons c d = d.1 from
      polynomialWithCoefficients_eq (fun d : δ => d.1)]
    exact ⟨fun h d => h d.1 d.2, fun h f hf => h ⟨f, hf⟩⟩
  have hc := (hSentence K).mp hK c ((realize_subgroupFormula mons c).mpr ⟨G, hgroup⟩)
  rw [hF K c G hgroup false, hF K c G hgroup true] at hc
  exact hc

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial S_mo_289073
open scoped Cardinal

private theorem exists_point_avoiding_on_prime_zeroLocus {K I : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (hI : Cardinal.mk I < Cardinal.mk K)
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime]
    (f : I → MvPolynomial (Fin n) K) (hf : ∀ i, f i ∉ P) :
    ∃ x ∈ zeroLocus K P, ∀ i, eval x (f i) ≠ 0 := by
  let A := MvPolynomial (Fin n) K ⧸ P
  obtain ⟨d, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let B := MvPolynomial (Fin d) K
  let : Algebra B A := g.toRingHom.toAlgebra
  let : Algebra.IsIntegral B A := ⟨hint⟩
  let : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hg
  let J (i : I) := Ideal.span {Ideal.Quotient.mk P (f i)}
  have hJ (i : I) : J i ≠ ⊥ := by
    intro h
    have := Ideal.subset_span (s := {Ideal.Quotient.mk P (f i)}) (Set.mem_singleton _)
    change Ideal.Quotient.mk P (f i) ∈ J i at this
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hf i this
  have hex (i : I) : ∃ q : B, q ≠ 0 ∧ g q ∈ J i := by
    have h := Ideal.IsIntegral.comap_ne_bot B (hJ i)
    obtain ⟨q, hq⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr h)
    exact ⟨q, fun h => hq (Subtype.ext h), q.property⟩
  choose q hq using hex
  obtain ⟨y, hy⟩ := exists_eval_all_ne_zero hI q fun i => (hq i).1
  let M := vanishingIdeal K {y}
  let Q := Classical.choice (Ideal.nonempty_primesOver (S := A) M)
  let : Q.val.IsPrime := Q.property.1
  have hQM : Q.val.comap (algebraMap B A) = M := Q.property.2.over.symm
  have hQmax : Q.val.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _
    (hQM.symm ▸ (inferInstance : M.IsMaximal))
  let L := Q.val.comap (Ideal.Quotient.mk P)
  let : L.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K (inferInstance : L.IsMaximal)
  have hPL : P ≤ L := fun p hp => by
    change Ideal.Quotient.mk P p ∈ Q.val
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    exact Ideal.zero_mem _
  refine ⟨x, fun p hp => (mem_vanishingIdeal_singleton_iff x p).mp (hx ▸ hPL hp), ?_⟩
  intro i hi
  have hfL : f i ∈ L := hx.symm ▸ ((mem_vanishingIdeal_singleton_iff x (f i)).mpr hi)
  have hspan : J i ≤ Q.val := (Ideal.span_singleton_le_iff_mem _).mpr hfL
  have hqM : q i ∈ M := hQM ▸ (show q i ∈ Q.val.comap (algebraMap B A) from hspan (hq i).2)
  exact hy i ((mem_vanishingIdeal_singleton_iff y (q i)).mp hqM)

private theorem exists_constructible_affine_pieces {α K : Type} [Finite α] [Field K]
    [IsAlgClosed K] [CompatibleRing K] {n : ℕ}
    (φ : Language.ring.Formula (α ⊕ Fin n)) (v : α → K) :
    ∃ D : PrimeSpectrum.ConstructibleSetData (MvPolynomial (Fin n) K),
      ∀ x : Fin n → K, φ.Realize (Sum.elim v x) ↔ MvPolynomial.pointToPoint (k := K) x ∈ D.toSet := by
  classical
  obtain ⟨D, hD⟩ := exists_constructible_formula_data φ
  let e : MvPolynomial (α ⊕ Fin n) ℤ →+* MvPolynomial (Fin n) K :=
    (MvPolynomial.map (integralEvaluation v)).comp
      ((sumAlgEquiv ℤ (Fin n) α).toAlgHom.toRingHom.comp (rename (Equiv.sumComm α (Fin n))).toRingHom)
  refine ⟨D.map e, fun x => ?_⟩
  rw [hD K, PrimeSpectrum.ConstructibleSetData.toSet_map, Set.mem_preimage]
  rw [show PrimeSpectrum.comap e (MvPolynomial.pointToPoint (k := K) x) =
    evaluationPoint (Sum.elim v x) by
    apply PrimeSpectrum.ext
    ext p
    change e p ∈ vanishingIdeal K {x} ↔ p ∈ (evaluationPoint (Sum.elim v x)).asIdeal
    rw [mem_vanishingIdeal_singleton_iff, mem_evaluationPoint, aeval_eq_eval]
    exact (eval_specializePolynomial v x p).congr_left]

private theorem pointToPoint_mem_affine_pieces {K : Type} [Field K] {n : ℕ}
    (D : PrimeSpectrum.ConstructibleSetData (MvPolynomial (Fin n) K)) (x : Fin n → K) :
    MvPolynomial.pointToPoint (k := K) x ∈ D.toSet ↔ ∃ b ∈ D,
      (∀ i, eval x (b.g i) = 0) ∧ eval x b.f ≠ 0 := by
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus,
    Set.range_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    MvPolynomial.pointToPoint, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
  exact exists_congr fun _ => exists_prop

private theorem exists_principal_open_in_piece {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (b : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n) K)) (d : ℕ)
    (h : (d : WithBot ℕ∞) ≤ zariskiDim {x | (∀ i, eval x (b.g i) = 0) ∧ eval x b.f ≠ 0}) :
    ∃ P : Ideal (MvPolynomial (Fin n) K), P.IsPrime ∧ b.f ∉ P ∧
      (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ P) ∧
      ∀ x ∈ zeroLocus K P, eval x b.f ≠ 0 → ∀ i, eval x (b.g i) = 0 := by
  let S : Set (Fin n → K) := {x | (∀ i, eval x (b.g i) = 0) ∧ eval x b.f ≠ 0}
  let I := vanishingIdeal K S
  obtain ⟨P, hP, hPd⟩ := (ringKrullDim_quotient_ge_iff_minimalPrime I d).mp h
  have hnot : b.f ∉ P := by
    intro hfp
    have hcolon : ∀ g : MvPolynomial (Fin n) K, b.f * g ∈ I → g ∈ I := by
      intro g hg x hx
      have h := mem_vanishingIdeal_iff.mp hg x hx
      rw [aeval_eq_eval, map_mul] at h
      rw [aeval_eq_eval]
      exact (mul_eq_zero.mp h).resolve_left hx.2
    rw [Ideal.minimalPrimes_eq_comap] at hP
    obtain ⟨Q, hQ, rfl⟩ := hP
    have hfQ : Ideal.Quotient.mk I b.f ∈ Q := hfp
    apply notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hfQ hQ
    apply mem_nonZeroDivisors_iff_left.mpr
    intro y hy
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk I b.f * Ideal.Quotient.mk I g = 0 at hy
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hcolon g hy)
  refine ⟨P, hP.1.1, hnot, hPd, fun x hx _ i => ?_⟩
  exact hx _ (hP.1.2 (fun y hy => hy.1 i))

private theorem exists_quasifreeStratum_formula {K : Type} [Field K] [IsAlgClosed K]
    [CompatibleRing K] {n : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hG : IsAlgebraicSubgroup K n G) (dual : Bool) (s : ℕ) :
    ∃ (α : Type) (_ : Finite α) (φ : Language.ring.Formula (α ⊕ Fin n)) (v : α → K),
      ∀ x : Fin n → K, φ.Realize (Sum.elim v x) ↔
        x ∈ quasifreeStratum G (coordinateAction dual) s := by
  classical
  obtain ⟨P, hP⟩ := exists_finite_equations hG
  let δ := {f // f ∈ P}
  let mons (i : δ) := i.1.support
  let D := max 1 (P.sup MvPolynomial.totalDegree)
  have hD (i : δ) (e : MatrixIndices n →₀ ℕ) (he : e ∈ mons i) :
      (e.sum fun _ k => k) ≤ D :=
    (MvPolynomial.le_totalDegree he).trans
      ((Finset.le_sup (f := MvPolynomial.totalDegree) i.2).trans (le_max_right _ _))
  let c : CoefficientIndices mons → K := fun i => i.1.1.coeff i.2.1
  have hg (g : Matrix.GeneralLinearGroup (Fin n) K) : g ∈ G ↔
      ∀ i, eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
        (polynomialWithCoefficients mons c i) = 0 := by
    rw [hP g]
    simp only [show ∀ d : δ, polynomialWithCoefficients mons c d = d.1 from
      polynomialWithCoefficients_eq (fun d : δ => d.1)]
    exact ⟨fun h d => h d.1 d.2, fun h f hf => h ⟨f, hf⟩⟩
  obtain ⟨φ, hφ⟩ := exists_quasifree_formula mons D (le_max_left _ _) hD
  obtain ⟨lo, hlo⟩ := exists_zariskiDim_ge_formula (orbitRelationFormula mons dual) s
  obtain ⟨hi, hhi⟩ := exists_zariskiDim_ge_formula (orbitRelationFormula mons dual) (s + 1)
  refine ⟨CoefficientIndices mons, inferInstance, φ dual ⊓ dimensionEqFormula lo hi, c, fun x => ?_⟩
  have hOrbit : {y | (orbitRelationFormula mons dual).Realize (Sum.elim (Sum.elim c x) y)} =
      orbitOf G (coordinateAction dual) x := Set.ext (realize_orbitRelationFormula mons dual c G hg x)
  have hlo' := hlo K (Sum.elim c x)
  have hhi' := hhi K (Sum.elim c x)
  rw [hOrbit] at hlo' hhi'
  rw [Formula.realize_inf, hφ K c G hg, realize_dimensionEqFormula _ _ _ s _ hlo' hhi']
  rfl

private theorem exists_prime_open_subset_definable {α K : Type} [Finite α] [Field K]
    [IsAlgClosed K] [CompatibleRing K] {n d : ℕ}
    (φ : Language.ring.Formula (α ⊕ Fin n)) (v : α → K)
    (hd : (d : WithBot ℕ∞) ≤ zariskiDim {x | φ.Realize (Sum.elim v x)}) :
    ∃ (P : Ideal (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K),
      P.IsPrime ∧ f ∉ P ∧ (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ P) ∧
      ∀ x ∈ zeroLocus K P, eval x f ≠ 0 → φ.Realize (Sum.elim v x) := by
  classical
  obtain ⟨D, hD⟩ := exists_constructible_affine_pieces φ v
  let U (b : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin n) K)) : Set (Fin n → K) :=
    {x | (∀ i, eval x (b.g i) = 0) ∧ eval x b.f ≠ 0}
  have hU : {x | φ.Realize (Sum.elim v x)} = ⋃ b ∈ D, U b := by
    ext x
    rw [Set.mem_ofPred_eq, hD, pointToPoint_mem_affine_pieces]
    simp only [Set.mem_iUnion, U, Set.mem_ofPred_eq, exists_prop]
  obtain ⟨b, hb, hbd⟩ : ∃ b ∈ D, (d : WithBot ℕ∞) ≤ zariskiDim (U b) := by
    by_contra! h
    cases d with
    | zero =>
      have hUempty : ⋃ b ∈ D, U b = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
        obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨e, _, he⟩ := exists_zariskiDim_eq_nat ⟨x, hxb⟩
        exact (not_lt_of_ge (by rw [he]; exact Nat.cast_nonneg e)) (h b hb)
      rw [hU, hUempty, zariskiDim_empty] at hd
      exact (not_le_of_gt (WithBot.bot_lt_coe _)) hd
    | succ d =>
      have hle (b) (hb : b ∈ D) : zariskiDim (U b) ≤ (d : WithBot ℕ∞) := by
        rcases (U b).eq_empty_or_nonempty with hE | hN
        · simp [hE, zariskiDim_empty]
        · obtain ⟨e, _, he⟩ := exists_zariskiDim_eq_nat hN
          have hh := h b hb
          rw [he] at hh ⊢
          exact_mod_cast (Nat.le_of_lt_succ (by exact_mod_cast hh : e < d + 1))
      rw [hU] at hd
      have hh := hd.trans (zariskiDim_le_of_finset_cover D U _ hle)
      have : d + 1 ≤ d := by exact_mod_cast hh
      omega
  obtain ⟨P, hP, hfP, hPd, hPu⟩ := exists_principal_open_in_piece b d hbd
  refine ⟨P, b.f, hP, hfP, hPd, fun x hx hxf => ?_⟩
  change x ∈ {x | φ.Realize (Sum.elim v x)}
  rw [hU]
  exact Set.mem_iUnion₂.mpr ⟨b, hb, hPu x hx hxf, hxf⟩

/-- A ring-definable subset of dimension at least `d` cannot be covered by fewer than `|K|`
sets of dimension less than `d`. -/
theorem not_cover_definable_by_lower_dimension {α K I : Type} [Finite α] [Field K]
    [IsAlgClosed K] [CompatibleRing K] {n d : ℕ}
    (φ : Language.ring.Formula (α ⊕ Fin n)) (v : α → K)
    (hd : (d : WithBot ℕ∞) ≤ zariskiDim {x | φ.Realize (Sum.elim v x)})
    (hI : Cardinal.mk I < Cardinal.mk K) (T : I → Set (Fin n → K))
    (hT : ∀ i, zariskiDim (T i) < (d : WithBot ℕ∞)) :
    ¬ {x | φ.Realize (Sum.elim v x)} ⊆ ⋃ i, T i := by
  classical
  obtain ⟨P, f, hP, hfP, hPd, hPu⟩ := exists_prime_open_subset_definable φ v hd
  let : P.IsPrime := hP
  have hsep (i : I) : ∃ f : MvPolynomial (Fin n) K, f ∈ vanishingIdeal K (T i) ∧ f ∉ P := by
    by_contra! hn
    have hle : vanishingIdeal K (T i) ≤ P := fun f hf => hn f hf
    exact (not_le_of_gt (hT i)) (hPd.trans (ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective hle)))
  choose g hg using hsep
  let a : Option I → MvPolynomial (Fin n) K := fun i => i.elim f g
  have ha (i : Option I) : a i ∉ P := by cases i; exacts [hfP, (hg _).2]
  have hIt : Cardinal.mk (Option I) < Cardinal.mk K := by
    rw [Cardinal.mk_option]
    exact Cardinal.add_one_lt_of_lt (Cardinal.aleph0_le_mk K) hI
  obtain ⟨x, hx, hxa⟩ := exists_point_avoiding_on_prime_zeroLocus hIt P a ha
  intro hcover
  have hxS := hPu x hx (hxa none)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hxS)
  exact hxa (some i) (mem_vanishingIdeal_iff.mp (hg i).1 x hi)

/-- Positive modality forces as many quasifree orbits as elements of the ground field. -/
theorem mk_quasifreeOrbits_eq_of_positive_modality {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hG : IsAlgebraicSubgroup K n G) (dual : Bool)
    (hpos : ModalityAtLeast G (coordinateAction dual) 1) :
    Cardinal.mk (quasifreeOrbits G (coordinateAction dual)) = Cardinal.mk K := by
  classical
  let := compatibleRingOfRing K
  apply (mk_quasifreeOrbits_le G (coordinateAction dual)).antisymm
  by_contra! hsmall
  obtain ⟨s, hs⟩ := hpos
  let O := quasifreeOrbits G (coordinateAction dual)
  let T (o : O) := if zariskiDim o.1 = (s : WithBot ℕ∞) then o.1 else ∅
  have hT (o : O) : zariskiDim (T o) < ((s + 1 : ℕ) : WithBot ℕ∞) := by
    by_cases ho : zariskiDim o.1 = (s : WithBot ℕ∞)
    · simp only [T, ho, if_true]
      exact_mod_cast (Nat.lt_succ_self s)
    · simp only [T, ho, if_false, zariskiDim_empty]
      exact WithBot.bot_lt_coe _
  obtain ⟨α, _, φ, v, hφ⟩ := exists_quasifreeStratum_formula G hG dual s
  have hS : {x | φ.Realize (Sum.elim v x)} = quasifreeStratum G (coordinateAction dual) s :=
    Set.ext hφ
  have hd : ((s + 1 : ℕ) : WithBot ℕ∞) ≤ zariskiDim {x | φ.Realize (Sum.elim v x)} := by
    rwa [hS]
  apply not_cover_definable_by_lower_dimension φ v hd hsmall T hT
  rw [hS]
  intro x hx
  let o : O := ⟨orbitOf G (coordinateAction dual) x, x, hx.1, rfl⟩
  refine Set.mem_iUnion.mpr ⟨o, ?_⟩
  have ho : zariskiDim o.1 = (s : WithBot ℕ∞) := hx.2
  simpa only [T, ho, if_true] using
    (show x ∈ o.1 from ⟨1, G.one_mem, (coordinateAction_one_mul dual).1 x⟩)

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial S_mo_289073
open scoped Cardinal

private theorem ltSeries_over_prime_of_not_minimal {R : Type} [CommRing R]
    {I P : Ideal R} [P.IsPrime] (hIP : I ≤ P) (hP : P ∉ I.minimalPrimes) {s : ℕ}
    (hs : (s : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P)) :
    ((s + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, Order.le_krullDim_iff] at hs ⊢
  obtain ⟨l, hl⟩ := hs
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hIP
  let lifted : LTSeries (PrimeSpectrum.zeroLocus (R := R) I) :=
    ⟨l.length, fun i => ⟨(l i).1, hIP.trans (l i).2⟩, l.step⟩
  let q : PrimeSpectrum.zeroLocus (R := R) I := ⟨⟨Q, hQ.1.1⟩, hQ.1.2⟩
  have hlt : Q < P := lt_of_le_of_ne hQP (fun h => hP (h ▸ hQ))
  have hq : q < lifted.head := by
    change Q < l.head.val.asIdeal
    exact hlt.trans_le l.head.2
  exact ⟨lifted.cons q hq, by simp [lifted, hl]⟩

private theorem exists_orbit_formula {K : Type} [Field K] [CompatibleRing K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (hG : IsAlgebraicSubgroup K n G)
    (dual : Bool) : ∃ (α : Type) (_ : Finite α) (φ : Language.ring.Formula (α ⊕ Fin n))
      (parameter : (Fin n → K) → (α → K)), ∀ x y : Fin n → K,
        φ.Realize (Sum.elim (parameter x) y) ↔ y ∈ orbitOf G (coordinateAction dual) x := by
  classical
  obtain ⟨P, hP⟩ := exists_finite_equations hG
  let δ := {f // f ∈ P}
  let mons (i : δ) := i.1.support
  let c : CoefficientIndices mons → K := fun i => i.1.1.coeff i.2.1
  have hg (g : Matrix.GeneralLinearGroup (Fin n) K) : g ∈ G ↔
      ∀ i, eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
        (polynomialWithCoefficients mons c i) = 0 := by
    rw [hP g]
    simp only [show ∀ d : δ, polynomialWithCoefficients mons c d = d.1 from
      polynomialWithCoefficients_eq (fun d : δ => d.1)]
    exact ⟨fun h d => h d.1 d.2, fun h f hf => h ⟨f, hf⟩⟩
  exact ⟨CoefficientIndices mons ⊕ Fin n, inferInstance, orbitRelationFormula mons dual,
    Sum.elim c, realize_orbitRelationFormula mons dual c G hg⟩

/-- If positive modality fails, each orbit of dimension `s` contains a nonempty open piece of
one of the finitely many components of the closure of the dimension-`s` stratum. -/
theorem finite_quasifreeOrbits_of_not_positive_modality {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hG : IsAlgebraicSubgroup K n G) (dual : Bool)
    (hpos : ¬ ModalityAtLeast G (coordinateAction dual) 1) :
    Finite (quasifreeOrbits G (coordinateAction dual)) := by
  classical
  let := compatibleRingOfRing K
  let O := quasifreeOrbits G (coordinateAction dual)
  let I (s : Fin (n + 1)) := vanishingIdeal K (quasifreeStratum G (coordinateAction dual) s)
  have hI (s : Fin (n + 1)) : Finite (I s).minimalPrimes :=
    (I s).finite_minimalPrimes_of_isNoetherianRing.to_subtype
  obtain ⟨α, _, φ, parameter, hφ⟩ := exists_orbit_formula G hG dual
  have hex (o : O) : ∃ (s : Fin (n + 1)) (P : (I s).minimalPrimes)
      (f : MvPolynomial (Fin n) K), f ∉ P.val ∧
      ∀ x ∈ zeroLocus K P.val, eval x f ≠ 0 → x ∈ o.val := by
    obtain ⟨o, x, hx, rfl⟩ := o
    have hrefl : x ∈ orbitOf G (coordinateAction dual) x :=
      ⟨1, G.one_mem, (coordinateAction_one_mul dual).1 x⟩
    obtain ⟨s, hs, hd⟩ := exists_zariskiDim_eq_nat ⟨x, hrefl⟩
    have ho : {y | φ.Realize (Sum.elim (parameter x) y)} = orbitOf G (coordinateAction dual) x :=
      Set.ext (hφ x)
    have hsd : (s : WithBot ℕ∞) ≤ zariskiDim {y | φ.Realize (Sum.elim (parameter x) y)} := by
      rw [ho, hd]
      exact le_rfl
    obtain ⟨P, f, hP, hfp, hPd, hsub⟩ := exists_prime_open_subset_definable φ (parameter x) hsd
    let : P.IsPrime := hP
    let j : Fin (n + 1) := ⟨s, Nat.lt_succ_of_le hs⟩
    have hstr : orbitOf G (coordinateAction dual) x ⊆
        quasifreeStratum G (coordinateAction dual) s := by
      intro y hy
      have he := (orbitOf_eq_iff_mem dual G x y).mpr hy
      obtain ⟨g, hg, rfl⟩ := hy
      exact ⟨isQuasifree_coordinateAction dual hg hx, he ▸ hd⟩
    have hIP : I j ≤ P := by
      intro p hp
      by_contra hnp
      have hprod : f * p ∉ P := fun h => (hP.mem_or_mem h).elim hfp hnp
      have hzero : f * p ∈ vanishingIdeal K (zeroLocus K P) := by
        refine mem_vanishingIdeal_iff.mpr fun y hy => ?_
        rw [aeval_eq_eval, map_mul]
        by_cases hfy : eval y f = 0
        · rw [hfy, zero_mul]
        · rw [show eval y p = 0 from mem_vanishingIdeal_iff.mp hp y
            (hstr ((hφ x y).mp (hsub y hy hfy))), mul_zero]
      rw [IsPrime.vanishingIdeal_zeroLocus] at hzero
      exact hprod hzero
    have hPm : P ∈ (I j).minimalPrimes := by
      by_contra h
      exact hpos ⟨s, ltSeries_over_prime_of_not_minimal hIP h hPd⟩
    exact ⟨j, ⟨P, hPm⟩, f, hfp, fun y hy hyf => (hφ x y).mp (hsub y hy hyf)⟩
  choose s P f hf using hex
  let index (o : O) : Σ s : Fin (n + 1), (I s).minimalPrimes := ⟨s o, P o⟩
  apply Finite.of_injective index
  intro a b h
  have hP : (P a).val = (P b).val := congrArg
    (fun q : Σ s : Fin (n + 1), (I s).minimalPrimes => q.2.val) h
  let : (P a).val.IsPrime := (P a).property.1.1
  have hprod : f a * f b ∉ (P a).val := fun hp =>
    (Ideal.IsPrime.mem_or_mem ‹(P a).val.IsPrime› hp).elim (hf a).1 (hP.symm ▸ (hf b).1)
  have hnonempty : ∃ x ∈ zeroLocus K (P a).val, eval x (f a * f b) ≠ 0 := by
    by_contra! hzero
    apply hprod
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) (P a).val]
    exact mem_vanishingIdeal_iff.mpr (fun y hy => hzero y hy)
  obtain ⟨x, hx, hxne⟩ := hnonempty
  rw [map_mul, mul_ne_zero_iff] at hxne
  have hxa := (hf a).2 x hx hxne.1
  have hxb := (hf b).2 x (hP ▸ hx) hxne.2
  obtain ⟨a, y, _, rfl⟩ := a
  obtain ⟨b, z, _, rfl⟩ := b
  exact Subtype.ext (((orbitOf_eq_iff_mem dual G y x).mpr hxa).trans
    ((orbitOf_eq_iff_mem dual G z x).mpr hxb).symm)

/-- Comparing finite orbit counts and positive modality suffices to compare orbit cardinalities. -/
theorem quasifree_orbit_card_eq_of_exact_counts_and_modality {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hG : IsAlgebraicSubgroup K n G)
    (hcount : ∀ b : ℕ, Cardinal.mk (quasifreeOrbits G stdAct) = (b : Cardinal) ↔
      Cardinal.mk (quasifreeOrbits G dualAct) = (b : Cardinal))
    (hmod : ModalityAtLeast G stdAct 1 ↔ ModalityAtLeast G dualAct 1) :
    Cardinal.mk (quasifreeOrbits G stdAct) = Cardinal.mk (quasifreeOrbits G dualAct) := by
  by_cases h : ModalityAtLeast G stdAct 1
  · exact (mk_quasifreeOrbits_eq_of_positive_modality G hG false h).trans
      (mk_quasifreeOrbits_eq_of_positive_modality G hG true (hmod.mp h)).symm
  · let : Finite (quasifreeOrbits G stdAct) := finite_quasifreeOrbits_of_not_positive_modality G hG false h
    obtain ⟨b, ⟨e⟩⟩ := Finite.exists_equiv_fin (quasifreeOrbits G stdAct)
    have hc := (Cardinal.mk_congr e).trans (Cardinal.mk_fin b)
    exact hc.trans ((hcount b).mp hc).symm

open FirstOrder.Field in
/-- Kac's characteristic-zero comparison follows from the finite-count and modality comparisons
over algebraic closures of prime fields in sufficiently large characteristics. -/
theorem kac_comparison_of_large_prime_comparisons
    (hCount : ∀ n b D : ℕ, ∃ B, ∀ p : Nat.Primes, B < p.1 →
      letI : Fact p.1.Prime := ⟨p.2⟩
      let K := AlgebraicClosure (ZMod p.1)
      ∀ G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K), HasEquationsOfDegree G D →
        (Cardinal.mk (quasifreeOrbits G stdAct) = (b : Cardinal) ↔
          Cardinal.mk (quasifreeOrbits G dualAct) = (b : Cardinal)))
    (hModality : ∀ n m D : ℕ, ∃ B, ∀ p : Nat.Primes, B < p.1 →
      letI : Fact p.1.Prime := ⟨p.2⟩
      let K := AlgebraicClosure (ZMod p.1)
      ∀ G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K), HasEquationsOfDegree G D →
        (ModalityAtLeast G stdAct m ↔ ModalityAtLeast G dualAct m))
    (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (hG : IsAlgebraicSubgroup K n G) :
    Cardinal.mk (quasifreeOrbits G stdAct) = Cardinal.mk (quasifreeOrbits G dualAct) ∧
      ∀ m, ModalityAtLeast G stdAct m ↔ ModalityAtLeast G dualAct m := by
  have hc (b : ℕ) := characteristicZero_exact_quasifree_orbit_comparison n b (hCount n b) K G hG
  have hm (m : ℕ) := characteristicZero_quasifree_modality_comparison n m (hModality n m) K G hG
  exact ⟨quasifree_orbit_card_eq_of_exact_counts_and_modality G hG hc (hm 1), hm⟩

end OMA.KacQuasifree

namespace OMA.KacQuasifree.Lang

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/FixedSubgroup/Orbit.lean#L358
/-- An orbit preserved by a compatible map contains a fixed point when the Lang map is surjective. -/
theorem exists_fixed_in_orbit {H X : Type*} [Group H] [MulAction H X]
    (F : H →* H) (σ : X → X) (hσ : ∀ h x, σ (h • x) = F h • σ x)
    (hLang : Function.Surjective fun h : H => h * (F h)⁻¹)
    (x : X) (hx : σ x ∈ MulAction.orbit H x) :
    ∃ y ∈ MulAction.orbit H x, σ y = y := by
  obtain ⟨g, hg⟩ := hx
  obtain ⟨a, ha⟩ := hLang g⁻¹
  have hg' := congrArg (fun x : H => x⁻¹) ha
  rw [mul_inv_rev, inv_inv, inv_inv] at hg'
  have ha' : F (a⁻¹) * g = a⁻¹ := by
    rw [← hg', map_inv, ← mul_assoc, inv_mul_cancel, one_mul]
  refine ⟨a⁻¹ • x, ⟨a⁻¹, rfl⟩, ?_⟩
  rw [hσ, ← hg, smul_smul, ha']

end OMA.KacQuasifree.Lang

namespace OMA.KacQuasifree.Lang

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/FixedSubgroup/Quotient.lean#L469

end OMA.KacQuasifree.Lang

namespace OMA.KacQuasifree.Lang

open scoped BigOperators

/-- The endomorphism induced by Frobenius on the coset space. -/
def frobCosets {H : Type*} [Group H] (S : Subgroup H)
    (F : H →* H) (hS : ∀ s ∈ S, F s ∈ S) : H ⧸ S → H ⧸ S :=
  Quotient.map' F (by
    intro g h hgh
    rw [QuotientGroup.leftRel_apply] at hgh ⊢
    rw [← map_inv, ← map_mul]
    exact hS _ hgh)

private theorem frobCosets_mk {H : Type*} [Group H] (S : Subgroup H)
    (F : H →* H) (hS : ∀ s ∈ S, F s ∈ S) (g : H) :
    frobCosets S F hS (QuotientGroup.mk g) = QuotientGroup.mk (F g) := rfl

private def frobDifference {H : Type*} [Group H] (F : H →* H) (g : H) : H :=
  g⁻¹ * F g

private theorem fixed_mul_inv_of_frobDifference_eq {H : Type*} [Group H]
    (F : H →* H) {g h : H} (he : frobDifference F g = frobDifference F h) :
    F (g * h⁻¹) = g * h⁻¹ := by
  have he' : F g = g * (h⁻¹ * F h) := by
    change F g = g * frobDifference F h
    rw [← he]
    simp [frobDifference]
  simp [map_mul, map_inv, he', mul_assoc]

private theorem frobDifference_fixed_mul {H : Type*} [Group H] (F : H →* H)
    {v : H} (hv : F v = v) (g : H) : frobDifference F (v * g) = frobDifference F g := by
  simp [frobDifference, mul_inv_rev, map_mul, hv, mul_assoc]

private def frobDifferenceFiberEquiv {H : Type*} [Group H] (F : H →* H) (g : H) :
    {h : H // frobDifference F h = frobDifference F g} ≃ {v : H // F v = v} where
  toFun h := ⟨h * g⁻¹, fixed_mul_inv_of_frobDifference_eq F h.property⟩
  invFun v := ⟨v * g, frobDifference_fixed_mul F v.property g⟩
  left_inv h := Subtype.ext (by simp)
  right_inv v := Subtype.ext (by simp)

private theorem frobDifference_mem_of_fixed_coset {H : Type*} [Group H]
    {S : Subgroup H} {F : H →* H} {hS : ∀ s ∈ S, F s ∈ S}
    {x : H ⧸ S} (hx : frobCosets S F hS x = x) {g : H}
    (hg : QuotientGroup.mk g = x) : frobDifference F g ∈ S := by
  have he : (QuotientGroup.mk (F g) : H ⧸ S) = QuotientGroup.mk g := by
    rw [← frobCosets_mk S F hS, hg, hx]
  exact QuotientGroup.eq.mp he.symm

private theorem eq_frobDifference_mul {H A : Type*} [Group H] [Group A]
    {S : Subgroup H} (π : S →* A) (F : H →* H)
    (hker : ∀ n : π.ker, ∃ t : π.ker, (t : H) = F (n : H))
    (g : H) (c : S) (hc : frobDifference F g = (c : H)) (n : π.ker) :
    ∃ c' : S, frobDifference F (g * (n : H)) = (c' : H) ∧ π c' = π c := by
  obtain ⟨fn, hfn⟩ := hker n
  have hn : π (n : S) = 1 := n.property
  have hfn' : π (fn : S) = 1 := fn.property
  refine ⟨(n : S)⁻¹ * c * (fn : S), ?_, by simp [hn, hfn']⟩
  simp only [frobDifference, mul_inv_rev, map_mul, Subgroup.coe_mul, Subgroup.coe_inv, hfn]
  rw [← hc]
  simp only [frobDifference, mul_assoc]

/-- Frobenius-fixed elements of the kernel conjugated by the representative `g`. -/
def fixedConjugateKernel {H A : Type*} [Group H] [Group A] {S : Subgroup H}
    (π : S →* A) (F : H →* H) (g : H) :=
  {u : π.ker // F (g * (u : H) * g⁻¹) = g * (u : H) * g⁻¹}

private noncomputable def frobDifferenceCosetFiberEquiv {H A : Type*} [Group H] [Group A]
    {S : Subgroup H} (π : S →* A) (F : H →* H)
    (hLangKer : ∀ (j : S) (a : π.ker), ∃ n : π.ker,
      (n : H) * (((j : H) * F (n : H) * (j : H)⁻¹))⁻¹ = (a : H))
    (g : H) (s c j : S) (hc : frobDifference F (g * (s : H)) = (c : H))
    (hj : π c = π j) :
    {n : π.ker // frobDifference F (g * (s : H) * (n : H)) = (j : H)} ≃
      fixedConjugateKernel π F g := by
  classical
  let a : π.ker := ⟨c * j⁻¹, by change π (c * j⁻¹) = 1; simp [hj]⟩
  let t := (hLangKer j a).choose
  have ht := (hLangKer j a).choose_spec
  change (t : H) * ((j : H) * F (t : H) * (j : H)⁻¹)⁻¹ = (c : H) * (j : H)⁻¹ at ht
  have htc : (t : H) * (j : H) * (F (t : H))⁻¹ = (c : H) := by
    calc
      _ = ((t : H) * ((j : H) * F (t : H) * (j : H)⁻¹)⁻¹) * (j : H) := by group
      _ = _ := by rw [ht]; group
  have htf : frobDifference F (g * (s : H) * (t : H)) = (j : H) := by
    calc
      _ = (t : H)⁻¹ * frobDifference F (g * (s : H)) * F (t : H) := by
        simp only [frobDifference, map_mul, mul_inv_rev]
        group
      _ = _ := by rw [hc, ← htc]; group
  have hπt : π (t : S) = 1 := t.property
  refine
    { toFun := fun n => ⟨⟨s * (n.1 : S) * (t : S)⁻¹ * s⁻¹, ?_⟩, ?_⟩
      invFun := fun u => ⟨⟨s⁻¹ * (u.1 : S) * s * (t : S), ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hn : π (n.1 : S) = 1 := n.1.property
    change π (s * (n.1 : S) * (t : S)⁻¹ * s⁻¹) = 1
    simp [hn, hπt]
  · have hef := fixed_mul_inv_of_frobDifference_eq F (n.property.trans htf.symm)
    change F (g * ↑(s * (n.1 : S) * (t : S)⁻¹ * s⁻¹) * g⁻¹) =
      g * ↑(s * (n.1 : S) * (t : S)⁻¹ * s⁻¹) * g⁻¹
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    have he : g * ((s : H) * (n.1 : H) * (t : H)⁻¹ * (s : H)⁻¹) * g⁻¹ =
        g * (s : H) * (n.1 : H) * (g * (s : H) * (t : H))⁻¹ := by group
    rw [he]
    exact hef
  · have hu : π (u.1 : S) = 1 := u.1.property
    change π (s⁻¹ * (u.1 : S) * s * (t : S)) = 1
    simp [hu, hπt]
  · have hef := (frobDifference_fixed_mul F u.property (g * (s : H) * (t : H))).trans htf
    change frobDifference F (g * (s : H) * ↑(s⁻¹ * (u.1 : S) * s * (t : S))) = (j : H)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    convert hef using 2
    group
  · intro n
    apply Subtype.ext
    apply Subtype.ext
    change s⁻¹ * (s * (n.1 : S) * (t : S)⁻¹ * s⁻¹) * s * (t : S) = (n.1 : S)
    group
  · intro u
    apply Subtype.ext
    apply Subtype.ext
    change s * (s⁻¹ * (u.1 : S) * s * (t : S)) * (t : S)⁻¹ * s⁻¹ = (u.1 : S)
    group

/-- For a homogeneous space with a Frobenius-fixed base point, the sum of the orders
of the conjugated fixed kernels is the order of the ambient fixed group. Lang
surjectivity is used on the ambient group and on the kernel of the component
quotient with each twisted Frobenius. -/
theorem finite_and_card_fixedConjugateKernel {H A : Type*} [Group H] [Group A] [Fintype A]
    (S : Subgroup H) (π : S →* A) (hπ : Function.Surjective π)
    (F : H →* H) (hS : ∀ s ∈ S, F s ∈ S)
    (hker : ∀ n : π.ker, ∃ t : π.ker, (t : H) = F (n : H))
    (hLang : Function.Surjective fun h : H => h * (F h)⁻¹)
    (hLangKer : ∀ (j : S) (a : π.ker), ∃ n : π.ker,
      (n : H) * ((j : H) * F (n : H) * (j : H)⁻¹)⁻¹ = (a : H))
    [Finite {h : H // F h = h}] :
    Finite {x : H ⧸ S // frobCosets S F hS x = x} ∧
      Nat.card (Σ x : {x : H ⧸ S // frobCosets S F hS x = x},
        fixedConjugateKernel π F x.1.out) = Nat.card {h : H // F h = h} := by
  classical
  let X := {x : H ⧸ S // frobCosets S F hS x = x}
  let U := {h : H // F h = h}
  let j : A → S := fun a => (hπ a).choose
  have hj (a : A) : π (j a) = a := (hπ a).choose_spec
  let R := {h : H // ∃ a : A, frobDifference F h = (j a : H)}
  let P (a : A) := {h : H // frobDifference F h = (j a : H)}
  have eA : (Σ a : A, P a) ≃ R := Equiv.ofBijective
    (fun p => ⟨p.2.1, p.1, p.2.2⟩) (by
      constructor
      · rintro ⟨a, h⟩ ⟨a', h'⟩ he
        have hh : (h : H) = (h' : H) := congrArg Subtype.val he
        have ha : j a = j a' := Subtype.ext (h.property.symm.trans (hh ▸ h'.property))
        have haa : a = a' := by simpa only [hj] using congrArg π ha
        subst a'
        exact congrArg (Sigma.mk a) (Subtype.ext hh)
      · rintro ⟨h, a, ha⟩
        exact ⟨⟨a, ⟨h, ha⟩⟩, rfl⟩)
  have eP (a : A) : P a ≃ U := by
    let h := (hLang (j a : H)).choose
    have hh := (hLang (j a : H)).choose_spec
    have hd : frobDifference F h⁻¹ = (j a : H) := by
      simpa only [frobDifference, inv_inv, map_inv] using hh
    change {g : H // frobDifference F g = (j a : H)} ≃ U
    rw [← hd]
    exact frobDifferenceFiberEquiv F h⁻¹
  let (a : A) : Finite (P a) := Finite.of_equiv U (eP a).symm
  have hA : Nat.card R = Nat.card A * Nat.card U := by
    rw [← Nat.card_congr eA, Nat.card_sigma]
    simp only [fun a => Nat.card_congr (eP a), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_id, Nat.card_eq_fintype_card (α := A)]
  let g (x : X) := x.1.out
  have hg (x : X) : (QuotientGroup.mk (g x) : H ⧸ S) = x.1 := QuotientGroup.out_eq' x.1
  have hgj (x : X) (b : A) : (QuotientGroup.mk (g x * (j b : H)) : H ⧸ S) = x.1 :=
    (QuotientGroup.mk_mul_of_mem (g x) (j b).property).trans (hg x)
  let c (x : X) (b : A) : S := ⟨frobDifference F (g x * (j b : H)),
    frobDifference_mem_of_fixed_coset x.property (hgj x b)⟩
  let N (x : X) (b : A) := {n : π.ker //
    frobDifference F (g x * (j b : H) * (n : H)) = (j (π (c x b)) : H)}
  have hgn (x : X) (b : A) (n : π.ker) :
      (QuotientGroup.mk (g x * (j b : H) * (n : H)) : H ⧸ S) = x.1 :=
    (QuotientGroup.mk_mul_of_mem _ (n : S).property).trans (hgj x b)
  have eX : (Σ x : X, Σ b : A, N x b) ≃ R := Equiv.ofBijective
    (fun p => ⟨g p.1 * (j p.2.1 : H) * (p.2.2.1 : H), π (c p.1 p.2.1), p.2.2.property⟩) (by
      constructor
      · rintro ⟨x, b, n⟩ ⟨x', b', n'⟩ hh
        have he : g x * (j b : H) * (n.1 : H) = g x' * (j b' : H) * (n'.1 : H) :=
          congrArg Subtype.val hh
        have hx : x = x' := Subtype.ext ((hgn x b n.1).symm.trans
          ((congrArg (QuotientGroup.mk : H → H ⧸ S) he).trans (hgn x' b' n'.1)))
        subst x'
        have he' : j b * (n.1 : S) = j b' * (n'.1 : S) := by
          apply Subtype.ext
          simpa only [Subgroup.coe_mul, mul_assoc] using
            mul_left_cancel (by simpa only [mul_assoc] using he)
        have hn : π (n.1 : S) = 1 := n.1.property
        have hn' : π (n'.1 : S) = 1 := n'.1.property
        have hb : b = b' := by simpa only [map_mul, hj, hn, hn', mul_one] using congrArg π he'
        subst b'
        have hh' : n = n' := Subtype.ext (Subtype.ext (mul_left_cancel he'))
        exact congrArg (fun n => (⟨x, b, n⟩ : Σ x : X, Σ b : A, N x b)) hh'
      · rintro ⟨h, a, ha⟩
        have hf : frobCosets S F hS (QuotientGroup.mk h) = QuotientGroup.mk h := by
          rw [frobCosets_mk, eq_comm, QuotientGroup.eq]
          change frobDifference F h ∈ S
          rw [ha]
          exact (j a).property
        let x : X := ⟨QuotientGroup.mk h, hf⟩
        let s : S := ⟨(g x)⁻¹ * h, QuotientGroup.eq.mp (hg x)⟩
        let b := π s
        let n : π.ker := ⟨(j b)⁻¹ * s, by change π ((j b)⁻¹ * s) = 1; simp [hj, b]⟩
        have hprod : g x * (j b : H) * (n : H) = h := by
          change g x * (j b : H) * ((j b : H)⁻¹ * ((g x)⁻¹ * h)) = h
          group
        obtain ⟨d, hd, hpd⟩ := eq_frobDifference_mul π F hker (g x * (j b : H)) (c x b) rfl n
        rw [hprod] at hd
        have hjd : j a = d := Subtype.ext (ha.symm.trans hd)
        have hab : a = π (c x b) := by simpa only [hj, hpd] using congrArg π hjd
        refine ⟨⟨x, b, ⟨n, ?_⟩⟩, Subtype.ext hprod⟩
        rw [hprod, ha, hab])
  have eN (x : X) : (Σ b : A, N x b) ≃ A × fixedConjugateKernel π F (g x) :=
    (Equiv.sigmaCongrRight fun b => frobDifferenceCosetFiberEquiv π F hLangKer
      (g x) (j b) (c x b) (j (π (c x b))) rfl (hj _).symm).trans (Equiv.sigmaEquivProd _ _)
  let (x : X) : Finite (fixedConjugateKernel π F (g x)) := Finite.of_injective
    (fun u => (⟨g x * (u.1 : H) * (g x)⁻¹, u.property⟩ : U)) (by
      intro u v he
      have hh := congrArg Subtype.val he
      apply Subtype.ext
      apply Subtype.ext
      exact Subtype.ext (mul_left_cancel (mul_right_cancel hh)))
  let (x : X) : Finite (Σ b : A, N x b) := Finite.of_equiv _ (eN x).symm
  let : Finite R := Finite.of_equiv _ eA
  let : Finite (Σ x : X, Σ b : A, N x b) := Finite.of_equiv R eX.symm
  have hfin : Finite X := Finite.of_surjective
    (fun s : Σ x : X, Σ b : A, N x b => s.1) (fun x =>
      ⟨⟨x, (eN x).symm (1, ⟨1, by simp⟩)⟩, rfl⟩)
  let : Fintype X := Fintype.ofFinite X
  have hX : Nat.card R = Nat.card A * ∑ x : X, Nat.card (fixedConjugateKernel π F (g x)) := by
    rw [← Nat.card_congr eX, Nat.card_sigma, Finset.mul_sum]
    simp only [fun x => Nat.card_congr (eN x), Nat.card_prod]
  refine ⟨hfin, ?_⟩
  rw [Nat.card_sigma]
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hX.symm.trans hA)

end OMA.KacQuasifree.Lang

namespace OMA.KacQuasifree

open scoped BigOperators

/-- An element annihilated by some power of `p`. -/
def IsPrimePowerOrder (p : ℕ) {G : Type*} [Group G] (g : G) : Prop :=
  ∃ k : ℕ, g ^ (p ^ k) = 1

private theorem eq_of_pow_eq_of_order_coprime {G : Type*} [Group G] {s t : G} {r : ℕ}
    (hs : (orderOf s).Coprime r) (ht : (orderOf t).Coprime r) (h : s ^ r = t ^ r) :
    s = t := by
  have he : orderOf s = orderOf t := by rw [← hs.orderOf_pow, h, ht.orderOf_pow]
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hs.symm
  have htm : (t ^ r) ^ m = t := by
    conv_rhs => rw [← pow_one t]
    rw [← pow_mul, pow_eq_pow_iff_modEq]
    rw [← he]
    exact pow_eq_pow_iff_modEq.mp (show s ^ (r * m) = s ^ 1 by simpa only [← pow_mul, pow_one] using hm)
  exact hm.symm.trans ((congrArg (fun x : G => x ^ m) h).trans htm)

private theorem eq_primeToOrder_parts_of_mul_eq {G : Type*} [Group G] {p : ℕ}
    {s t u v : G} (hs : p.Coprime (orderOf s)) (ht : p.Coprime (orderOf t))
    (hu : IsPrimePowerOrder p u) (hv : IsPrimePowerOrder p v)
    (hsu : Commute s u) (htv : Commute t v) (he : s * u = t * v) : s = t := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  have hau : u ^ (p ^ (i + j)) = 1 := by rw [pow_add, pow_mul, hi, one_pow]
  have hav : v ^ (p ^ (i + j)) = 1 := by
    rw [Nat.add_comm i j, pow_add, pow_mul, hj, one_pow]
  apply eq_of_pow_eq_of_order_coprime (hs.symm.pow_right _) (ht.symm.pow_right _)
  simpa only [hsu.mul_pow, htv.mul_pow, hau, hav, mul_one] using
    congrArg (fun x : G => x ^ (p ^ (i + j))) he

private theorem exists_primeToOrder_mul_primePowerOrder {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (g : G) (hg : IsOfFinOrder g) :
    ∃ s u : G, p.Coprime (orderOf s) ∧ IsPrimePowerOrder p u ∧ Commute s u ∧ s * u = g := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hg.orderOf_pos.ne' p hp.ne_one
  have hpow : (g ^ p ^ k) ^ m = 1 := by rw [← pow_mul, ← hkm, pow_orderOf_eq_one]
  have hco : p.Coprime (orderOf (g ^ p ^ k)) :=
    (hp.coprime_iff_not_dvd.mpr hm).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hpow)
  obtain ⟨r, hr⟩ := exists_pow_eq_self_of_coprime (hco.pow_left k)
  let s := (g ^ p ^ k) ^ r
  let u := s⁻¹ * g
  have hsg : Commute s g := ((Commute.refl g).pow_left (p ^ k)).pow_left r
  have hsr : s ^ (p ^ k) = g ^ (p ^ k) := by
    change ((g ^ (p ^ k)) ^ r) ^ (p ^ k) = _
    rw [pow_right_comm, hr]
  refine ⟨s, u, hco.coprime_dvd_right (orderOf_pow_dvd _), ⟨k, ?_⟩, ?_, ?_⟩
  · rw [show u = s⁻¹ * g from rfl, hsg.inv_left.mul_pow, inv_pow, hsr, inv_mul_cancel]
  · exact (Commute.refl s).inv_right.mul_right hsg
  · simp [u]

/-- Each element of finite order is a unique product of a commuting element
of order prime to `p` and an element of `p`-power order. -/
noncomputable def primePowerOrderDecomposition {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    (Σ s : {s : G // p.Coprime (orderOf s)},
      {u : G // IsPrimePowerOrder p u ∧ Commute (s : G) u}) ≃ G :=
  Equiv.ofBijective (fun z => (z.1 : G) * (z.2 : G)) (by
    constructor
    · rintro ⟨s, u⟩ ⟨t, v⟩ he
      have hst : s = t := Subtype.ext (eq_primeToOrder_parts_of_mul_eq s.property t.property
        u.property.1 v.property.1 u.property.2 v.property.2 he)
      subst t
      exact congrArg (Sigma.mk s) (Subtype.ext (mul_left_cancel he))
    · intro g
      obtain ⟨s, u, hs, hu, hc, h⟩ :=
        exists_primeToOrder_mul_primePowerOrder hp g (isOfFinOrder_of_finite g)
      exact ⟨⟨⟨s, hs⟩, ⟨u, hu, hc⟩⟩, h⟩)

/-- Counting a finite group by the prime-to-`p` part of each element. -/
theorem sum_card_primePowerOrder_centralizers {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) [Fintype {s : G // p.Coprime (orderOf s)}] :
    (∑ s : {s : G // p.Coprime (orderOf s)},
      Nat.card {u : G // IsPrimePowerOrder p u ∧ Commute (s : G) u}) = Nat.card G := by
  rw [← Nat.card_sigma, Nat.card_congr (primePowerOrderDecomposition hp)]

/-- If the elements of order prime to `p` form a central subgroup, an element
of the group is determined by its primary parts in that subgroup and in the
set of elements of `p`-power order. -/
theorem card_eq_card_mul_card_primePowerOrder {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (T : Subgroup G)
    (hT : ∀ s : G, s ∈ T ↔ p.Coprime (orderOf s))
    (hcentral : ∀ s ∈ T, ∀ u : G, Commute s u) :
    Nat.card G = Nat.card T * Nat.card {u : G // IsPrimePowerOrder p u} := by
  let eT : {s : G // p.Coprime (orderOf s)} ≃ T := Equiv.subtypeEquivRight fun s => (hT s).symm
  let eU (s : {s : G // p.Coprime (orderOf s)}) :
      {u : G // IsPrimePowerOrder p u ∧ Commute (s : G) u} ≃
        {u : G // IsPrimePowerOrder p u} :=
    Equiv.subtypeEquivRight fun u => and_iff_left (hcentral s ((hT s).2 s.property) u)
  rw [← Nat.card_prod]
  exact Nat.card_congr ((primePowerOrderDecomposition hp).symm.trans
    ((Equiv.sigmaCongrRight eU).trans ((Equiv.sigmaEquivProd _ _).trans
      (Equiv.prodCongr eT (Equiv.refl _)))))

/-- The arithmetic in the maximal-torus count. Count group elements once by
the prime-to-`p` part and once by a maximal torus and an element of its
centralizer. If the count is known for the proper connected centralizers,
only the terms belonging to central elements remain. -/
theorem sum_torusWeights_eq_unipotentCount {S T : Type*} [Fintype S] [Fintype T]
    (central : Finset S) (hcentral : central.Nonempty)
    (contains : S → T → Prop) [DecidableRel contains]
    (u : S → ℕ) (w : T → ℕ) (U : ℕ)
    (hsums : ∑ s, u s = ∑ t, ∑ s, if contains s t then w t else 0)
    (hu : ∀ s ∈ central, u s = U)
    (ht : ∀ s ∈ central, ∀ t, contains s t)
    (hproper : ∀ s ∉ central, u s = ∑ t, if contains s t then w t else 0) :
    U = ∑ t, w t := by
  classical
  let v (s : S) := ∑ t, if contains s t then w t else 0
  have huv : ∑ s, u s = ∑ s, v s := by rw [hsums, Finset.sum_comm]
  have hu' : ∑ s ∈ central, u s = central.card * U := by
    simp [Finset.sum_congr rfl hu]
  have hv : ∀ s ∈ central, v s = ∑ t, w t := by
    intro s hs
    simp [v, ht s hs]
  have hv' : ∑ s ∈ central, v s = central.card * ∑ t, w t := by
    rw [Finset.sum_congr rfl hv]
    simp
  have hcompl : ∑ s ∈ centralᶜ, u s = ∑ s ∈ centralᶜ, v s :=
    Finset.sum_congr rfl (fun s hs => hproper s (Finset.mem_compl.mp hs))
  rw [← Finset.sum_add_sum_compl central u, ← Finset.sum_add_sum_compl central v,
    hcompl, hu', hv'] at huv
  exact Nat.eq_of_mul_eq_mul_left hcentral.card_pos (Nat.add_right_cancel huv)

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial
open scoped BigOperators

/-- An algebra generated by finitely many elements whose `q)-th powers
are linear combinations of those generators is module finite. The spanning
monomials have each exponent less than `q`. -/
theorem finite_of_pow_eq_sum {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] {q : ℕ} (hq : 1 < q) (x : ι → A)
    (hx : Function.Surjective (aeval x : MvPolynomial ι R → A))
    (hpow : ∀ i, ∃ c : ι → R, x i ^ q = ∑ j, c j • x j) : Module.Finite R A := by
  classical
  let m (a : ι → ℕ) := ∏ i, x i ^ a i
  let E : Submodule R A := Submodule.span R (Set.range fun a : ι → Fin q => m fun i => a i)
  have hadd (a b : ι → ℕ) : m (a + b) = m a * m b := by
    simp only [m, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  let d (a : ι → ℕ) := ∑ i, a i
  have hdadd (a b : ι → ℕ) : d (a + b) = d a + d b := by
    simp only [d, Pi.add_apply, Finset.sum_add_distrib]
  let single (i : ι) (k : ℕ) := fun j : ι => if j = i then k else 0
  have hsingle (i : ι) (k : ℕ) : m (single i k) = x i ^ k := by
    calc
      m (single i k) = x i ^ single i k i := by
        apply Finset.prod_eq_single i
        · intro j _ hj
          simp [single, hj]
        · simp
      _ = _ := by simp [single]
  have hdsingle (i : ι) (k : ℕ) : d (single i k) = k := by
    simp [d, single]
  have hmem : ∀ a : ι → ℕ, m a ∈ E := by
    have aux (n : ℕ) : ∀ a : ι → ℕ, d a = n → m a ∈ E := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro a ha
        by_cases h : ∀ i, a i < q
        · exact Submodule.subset_span ⟨fun i => ⟨a i, h i⟩, rfl⟩
        · push Not at h
          obtain ⟨i, hi⟩ := h
          let b := a - single i q
          have hab : b + single i q = a := by
            ext j
            by_cases hj : j = i
            · subst j
              simp [b, single, Nat.sub_add_cancel hi]
            · simp [b, single, hj]
          have hb : n = d b + q := by rw [← ha, ← hab, hdadd, hdsingle]
          obtain ⟨c, hc⟩ := hpow i
          have hrewrite : m a = ∑ j, c j • m (b + single j 1) := by
            rw [← hab, hadd, hsingle, hc, Finset.mul_sum]
            simp only [hadd, hsingle, pow_one, Algebra.mul_smul_comm]
          rw [hrewrite]
          apply Submodule.sum_mem
          intro j _
          apply E.smul_mem
          apply ih (d (b + single j 1)) _ _ rfl
          rw [hdadd, hdsingle, hb]
          omega
    exact fun a => aux (d a) a rfl
  have htop : E = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    obtain ⟨f, rfl⟩ := hx z
    induction f using MvPolynomial.induction_on' with
    | monomial a r =>
      rw [aeval_monomial, ← Algebra.smul_def]
      apply E.smul_mem
      rw [Finsupp.prod_fintype]
      · exact hmem a
      · intro i
        exact pow_zero (x i)
    | add f g hf hg => rw [map_add]; exact E.add_mem hf hg
  exact ⟨htop ▸ Submodule.fg_span (Set.finite_range _)⟩

private theorem injective_of_integral_endomorphism {A : Type} [CommRing A] [IsDomain A]
    (φ : A →+* A) (hφ : φ.IsIntegral) {d : ℕ} (hd : ringKrullDim A = (d : WithBot ℕ∞)) :
    Function.Injective φ := by
  let I := RingHom.ker φ
  let ψ := φ.kerLift
  let : Algebra (A ⧸ I) A := ψ.toAlgebra
  have : FaithfulSMul (A ⧸ I) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    φ.kerLift_injective
  have : Algebra.IsIntegral (A ⧸ I) A := ⟨hφ.kerLift⟩
  have hdim := integral_dimension (R := A ⧸ I) (S := A)
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hnz : a ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hne
  have hq : Ideal.Quotient.mk I a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have ht := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective hnz hq
  have he : (d : WithBot ℕ∞) + 1 = ((d + 1 : ℕ) : WithBot ℕ∞) := by norm_cast
  rw [← hdim, hd, he] at ht
  have hd' : d + 1 ≤ d := by exact_mod_cast ht
  omega

/-- A polynomial self-map of an irreducible affine algebraic set is surjective
if the `q)-th powers of its input coordinates are linear combinations of
its input coordinates with polynomial coefficients in the output coordinates. -/
theorem surjective_of_polynomial_pow_linear {K ι : Type} [Field K] [IsAlgClosed K] [Fintype ι]
    (S : Set (ι → K)) (hS : ∃ J : Ideal (MvPolynomial ι K), S = zeroLocus K J)
    [(vanishingIdeal K S).IsPrime] {q : ℕ} (hq : 1 < q) (f : S → S)
    (P : ι → MvPolynomial ι K) (hP : ∀ (x : S) i, (f x).1 i = eval x.1 (P i))
    (B : ι → ι → MvPolynomial ι K)
    (hB : ∀ (x : S) i, x.1 i ^ q = ∑ j, eval (f x).1 (B i j) * x.1 j) :
    Function.Surjective f := by
  classical
  let I := vanishingIdeal K S
  let A := MvPolynomial ι K ⧸ I
  let mk := Ideal.Quotient.mkₐ K I
  let F : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := bind₁ P
  have hF (x : S) (p : MvPolynomial ι K) : eval x.1 (F p) = eval (f x).1 p := by
    have he : (aeval x.1).comp F = aeval (f x).1 := by
      ext i
      simp only [AlgHom.comp_apply, F, bind₁_X_right, aeval_X]
      exact (hP x i).symm
    exact DFunLike.congr_fun he p
  have hzero (p : MvPolynomial ι K) : mk p = 0 ↔ ∀ x : S, eval x.1 p = 0 := by
    change Ideal.Quotient.mk I p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h x => h x.1 x.property, fun h _ hx => h ⟨_, hx⟩⟩
  let φ : A →ₐ[K] A := Ideal.Quotient.liftₐ I (mk.comp F) (by
    intro p hp
    change mk (F p) = 0
    exact (hzero _).mpr fun x => (hF x _).trans (hp (f x).1 (f x).property))
  have hφ (p : MvPolynomial ι K) : φ (mk p) = mk (F p) := rfl
  let x (i : ι) := mk (X i)
  have hfinite : φ.toRingHom.Finite := by
    unfold RingHom.Finite
    let : Algebra A A := φ.toRingHom.toAlgebra
    change @Module.Finite A A _ _ (Algebra.toModule)
    apply finite_of_pow_eq_sum hq x
    · let ev := MvPolynomial.eval₂Hom (algebraMap A A) x
      change Function.Surjective ev
      have hcomp : ev.comp (MvPolynomial.map (algebraMap K A)) = mk.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro k
          change MvPolynomial.eval₂Hom (algebraMap A A) x (MvPolynomial.map _ (C k)) = mk (C k)
          rw [map_C, eval₂Hom_C]
          change φ (algebraMap K A k) = mk (C k)
          rw [AlgHom.commutes]
          exact (mk.commutes k).symm
        · intro i
          change MvPolynomial.eval₂Hom (algebraMap A A) x (MvPolynomial.map _ (X i)) = mk (X i)
          rw [map_X, eval₂Hom_X']
      intro z
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := I) z
      exact ⟨MvPolynomial.map (algebraMap K A) p,
        (congrArg (fun g : MvPolynomial ι K →+* A => g p) hcomp).trans hp⟩
    · intro i
      refine ⟨fun j => mk (B i j), ?_⟩
      change mk (X i) ^ q = ∑ j, φ (mk (B i j)) * mk (X j)
      simp only [hφ, ← map_mul, ← map_sum, ← map_pow]
      rw [← sub_eq_zero, ← map_sub, hzero]
      intro t
      simpa only [map_sub, map_pow, map_sum, map_mul, eval_X, hF, sub_eq_zero] using hB t i
  have : IsDomain A := Ideal.Quotient.isDomain _
  have : Algebra.FiniteType K A := .of_surjective mk Ideal.Quotient.mk_surjective
  obtain ⟨d, hd, _⟩ := exists_dimension_eq_trdeg (K := K) (A := A)
  have hinj := injective_of_integral_endomorphism φ.toRingHom hfinite.to_isIntegral hd
  intro y
  let e : A →ₐ[K] K := Ideal.Quotient.liftₐ I (aeval y.1) (fun _ hp => hp y.1 y.property)
  obtain ⟨z, hz⟩ := hfinite.to_isIntegral.comap_surjective hinj
    (PrimeSpectrum.comap e.toRingHom (IsLocalRing.closedPoint K))
  obtain ⟨g, hg, _⟩ := exists_ring_lift_of_comap_eq φ.toRingHom hfinite.finiteType
    e.toRingHom (T := Set.univ) Topology.IsConstructible.univ ⟨z, Set.mem_univ _, hz⟩
  let a := fun i => g (x i)
  have hga : g.comp mk.toRingHom = eval a := by
    apply MvPolynomial.ringHom_ext
    · intro k
      have hh := congrArg (fun r : A →+* K => r (algebraMap K A k)) hg
      change g (φ (algebraMap K A k)) = e (algebraMap K A k) at hh
      rw [φ.commutes, e.commutes] at hh
      change g (algebraMap K A k) = k at hh
      rw [eval_C]
      change g (mk (C k)) = k
      rw [show mk (C k) = algebraMap K A k from mk.commutes k, hh]
    · intro i
      change g (mk (X i)) = eval a (X i)
      rw [eval_X]
  have ha : a ∈ S := by
    obtain ⟨J, hJ⟩ := hS
    rw [hJ]
    intro p hp
    have hz : mk p = 0 := (hzero p).mpr fun t => (show t.1 ∈ zeroLocus K J from hJ ▸ t.property) p hp
    change eval a p = 0
    rw [← hga, RingHom.comp_apply, show mk.toRingHom p = mk p from rfl, hz, map_zero]
  refine ⟨⟨a, ha⟩, Subtype.ext (funext fun i => ?_)⟩
  rw [hP, ← hga]
  change g (mk (P i)) = y.1 i
  have hh := congrArg (fun r : A →+* K => r (x i)) hg
  change g (φ (mk (X i))) = e (mk (X i)) at hh
  have heX : e (mk (X i)) = y.1 i := aeval_X _ _
  simpa only [hφ, F, bind₁_X_right, heX] using hh

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial
open scoped BigOperators

/-- Coordinates for a matrix and its inverse. -/
abbrev MatrixPairIndices (n : ℕ) := Bool × (Fin n × Fin n)

def matrixPairEntries {K : Type} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) : MatrixPairIndices n → K
  | (false, i, j) => (g : Matrix (Fin n) (Fin n) K) i j
  | (true, i, j) => g.inv i j

def matrixPairLocus {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Set (MatrixPairIndices n → K) :=
  Set.range fun g : G => matrixPairEntries g.1

private def pairMatrix {R : Type} {n : ℕ}
    (a : MatrixPairIndices n → R) (b : Bool) : Matrix (Fin n) (Fin n) R :=
  fun i j => a (b, i, j)

private noncomputable def pairVariables (K : Type) [Field K] (n : ℕ) (b : Bool) :
    Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
  fun i j => X (b, i, j)

private theorem eval_pairVariables {K : Type} [Field K] {n : ℕ}
    (a : MatrixPairIndices n → K) (b : Bool) :
    (pairVariables K n b).map (eval a) = pairMatrix a b := by
  ext i j
  exact eval_X (b, i, j)

theorem matrixPairLocus_isAlgebraic {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hG : OMA.S_mo_289073.IsAlgebraicSubgroup K n G) :
    ∃ J : Ideal (MvPolynomial (MatrixPairIndices n) K), matrixPairLocus G = zeroLocus K J := by
  classical
  obtain ⟨P, hP⟩ := hG
  let L := Set.range fun bi : MatrixPairIndices n =>
    (pairVariables K n bi.1 * pairVariables K n (!bi.1) - 1) bi.2.1 bi.2.2
  let J := MvPolynomial.rename (fun i : Fin n × Fin n => (false, i)) '' P ∪ L
  refine ⟨Ideal.span J, ?_⟩
  rw [zeroLocus_span]
  ext a
  change a ∈ matrixPairLocus G ↔ ∀ p ∈ J, eval a p = 0
  have he (bi : MatrixPairIndices n) :
      eval a ((pairVariables K n bi.1 * pairVariables K n (!bi.1) - 1) bi.2.1 bi.2.2) =
        (pairMatrix a bi.1 * pairMatrix a (!bi.1) - 1) bi.2.1 bi.2.2 := by
    change ((pairVariables K n bi.1 * pairVariables K n (!bi.1) - 1).map (eval a))
      bi.2.1 bi.2.2 = _
    rw [Matrix.map_sub, Matrix.map_mul, eval_pairVariables, eval_pairVariables,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact fun _ _ => map_sub (eval a) _ _
  constructor
  · rintro ⟨g, rfl⟩ p (hp | hp)
    · obtain ⟨r, hr, rfl⟩ := hp
      exact (eval_rename _ _ _).trans ((hP g.1).mp g.2 r hr)
    · obtain ⟨⟨b, i, j⟩, rfl⟩ := hp
      rw [he]
      cases b
      · change (g.1.val * g.1.inv - 1) i j = 0
        rw [g.1.val_inv, sub_self]
        rfl
      · change (g.1.inv * g.1.val - 1) i j = 0
        rw [g.1.inv_val, sub_self]
        rfl
  · intro h
    have hm (b : Bool) : pairMatrix a b * pairMatrix a (!b) = 1 := by
      apply sub_eq_zero.mp
      apply Matrix.ext
      intro i j
      refine (he (b, i, j)).symm.trans ?_
      exact h _ (Or.inr ⟨(b, i, j), rfl⟩)
    let g : Matrix.GeneralLinearGroup (Fin n) K := ⟨pairMatrix a false, pairMatrix a true, hm false, hm true⟩
    have hg : g ∈ G := (hP g).mpr fun p hp => by
      have hh := h _ (Or.inl ⟨p, hp, rfl⟩)
      rwa [eval_rename] at hh
    refine ⟨⟨g, hg⟩, funext fun ⟨b, i, j⟩ => ?_⟩
    cases b <;> rfl

private theorem matrix_mul_mul_apply_sum {K : Type*} [CommRing K] {n : ℕ}
    (L M R : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (L * M * R) i j = ∑ a : Fin n × Fin n, L i a.1 * R a.2 j * M a.1 a.2 := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem linear_matrixPair_sum {K : Type} [Field K] {n : ℕ} (a : MatrixPairIndices n → K)
    (b : Bool) (L R : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (L * pairMatrix a b * R) i j =
      ∑ v : MatrixPairIndices n, (if v.1 = b then L i v.2.1 * R v.2.2 j else 0) * a v := by
  rw [Fintype.sum_prod_type]
  cases b <;> simp [Fintype.univ_bool, matrix_mul_mul_apply_sum, pairMatrix]

/-- Lang surjectivity for geometric matrix groups with a prime vanishing ideal.
The conjugating element can have arbitrary coordinates in the algebraic closure. -/
theorem lang_surjective_matrix_pair {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hG : ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
      matrixPairLocus G = zeroLocus K I) [(vanishingIdeal K (matrixPairLocus G)).IsPrime]
    {q : ℕ} (hq : 1 < q) (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (j : Matrix.GeneralLinearGroup (Fin n) K)
    (hJ : ∀ g ∈ G, j * Matrix.GeneralLinearGroup.map F g * j⁻¹ ∈ G) :
    Function.Surjective fun g : G => (⟨g.1 * (j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹)⁻¹,
      G.mul_mem g.2 (G.inv_mem (hJ g.1 g.2))⟩ : G) := by
  classical
  let E (g : G) := matrixPairEntries g.1
  have hE : Function.Injective E := by
    intro g h he
    apply Subtype.ext
    apply Units.ext
    exact Matrix.ext fun i j => congrFun he (false, i, j)
  let e : G ≃ matrixPairLocus G := Equiv.ofBijective
    (fun g => ⟨E g, ⟨g, rfl⟩⟩) ⟨fun _ _ h => hE (congrArg Subtype.val h),
      fun ⟨_, g, rfl⟩ => ⟨g, rfl⟩⟩
  let f (g : G) : G := ⟨g.1 * (j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹)⁻¹,
      G.mul_mem g.2 (G.inv_mem (hJ g.1 g.2))⟩
  let fk := e ∘ f ∘ e.symm
  let J := j.val.map (C : K →+* MvPolynomial (MatrixPairIndices n) K)
  let Jinv := j.inv.map (C : K →+* MvPolynomial (MatrixPairIndices n) K)
  let Q (b : Bool) := (pairVariables K n b).map fun z => z ^ q
  let P (bi : MatrixPairIndices n) :=
    (if bi.1 then J * Q false * Jinv * pairVariables K n true
      else pairVariables K n false * J * Q true * Jinv) bi.2.1 bi.2.2
  let B (bi t : MatrixPairIndices n) :=
    if t.1 = bi.1 then
      if bi.1 then Jinv bi.2.1 t.2.1 * (pairVariables K n false * J) t.2.2 bi.2.2
      else (Jinv * pairVariables K n true) bi.2.1 t.2.1 * J t.2.2 bi.2.2
    else 0
  suffices hh : Function.Surjective fk by
    intro g
    obtain ⟨a, ha⟩ := hh (e g)
    exact ⟨e.symm a, e.injective ha⟩
  refine surjective_of_polynomial_pow_linear _ hG hq fk P ?_ B ?_
  · intro a bi
    obtain ⟨g, rfl⟩ := e.surjective a
    rcases bi with ⟨b, i, l⟩
    have hQ (b : Bool) (h : Matrix.GeneralLinearGroup (Fin n) K)
        (hh : pairMatrix (E g) b = (h : Matrix (Fin n) (Fin n) K)) :
        (Q b).map (eval (E g)) = (Matrix.GeneralLinearGroup.map F h : Matrix (Fin n) (Fin n) K) := by
      ext i' j'
      change eval (E g) (X (b, i', j') ^ q) = _
      rw [map_pow, eval_X, Matrix.GeneralLinearGroup.map_apply, hF]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) K => (M i' j') ^ q) hh
    have hJ0 : J.map (eval (E g)) = (j : Matrix (Fin n) (Fin n) K) := by
      ext
      apply eval_C
    have hJ1 : Jinv.map (eval (E g)) = j.inv := by
      ext
      apply eval_C
    have hen : (fk (e g)).1 = E (f g) := by
      change (e (f (e.symm (e g)))).1 = _
      rw [e.symm_apply_apply]
      rfl
    rw [hen]
    cases b
    · change _ = ((pairVariables K n false * J * Q true * Jinv).map (eval (E g))) i l
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, eval_pairVariables, hJ0, hJ1,
        hQ true g.1⁻¹ rfl]
      have hf : (f g).1 = g.1 * j * Matrix.GeneralLinearGroup.map F g.1⁻¹ * j⁻¹ := by
        simp only [f, map_inv, mul_inv_rev, inv_inv]; group
      exact congrArg (fun h : Matrix.GeneralLinearGroup (Fin n) K => h.val i l) hf
    · change _ = ((J * Q false * Jinv * pairVariables K n true).map (eval (E g))) i l
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, eval_pairVariables, hJ0, hJ1,
        hQ false g.1 rfl]
      have hf : (f g).1⁻¹ = j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹ * g.1⁻¹ := by
        simp only [f, mul_inv_rev, inv_inv]
      exact congrArg (fun h : Matrix.GeneralLinearGroup (Fin n) K => h.val i l) hf
  · intro a bi
    obtain ⟨g, rfl⟩ := e.surjective a
    rcases bi with ⟨b, i, l⟩
    have hen : (fk (e g)).1 = E (f g) := by
      change (e (f (e.symm (e g)))).1 = _
      rw [e.symm_apply_apply]
      rfl
    rw [hen]
    change E g (b, i, l) ^ q = ∑ t, eval (E (f g)) (B (b, i, l) t) * E g t
    have hJ0 : J.map (eval (E (f g))) = (j : Matrix (Fin n) (Fin n) K) := by
      ext
      apply eval_C
    have hJ1 : Jinv.map (eval (E (f g))) = j.inv := by
      ext
      apply eval_C
    have hfb0 : (j⁻¹ * (f g).1⁻¹) * g.1 * j = Matrix.GeneralLinearGroup.map F g.1 := by
      simp only [f, mul_inv_rev, inv_inv]; group
    have hfb1 : j⁻¹ * g.1⁻¹ * ((f g).1 * j) = Matrix.GeneralLinearGroup.map F g.1⁻¹ := by
      simp only [f, mul_inv_rev, inv_inv, map_inv]; group
    cases b
    · have hL : (Jinv * pairVariables K n true).map (eval (E (f g))) =
          (↑(j⁻¹ * (f g).1⁻¹) : Matrix (Fin n) (Fin n) K) := by
        rw [Matrix.map_mul, hJ1, eval_pairVariables]
        rfl
      have heq : (E g (false, i, l)) ^ q =
          ((↑(j⁻¹ * (f g).1⁻¹) : Matrix (Fin n) (Fin n) K) * pairMatrix (E g) false * j.val) i l := by
        rw [← hF]
        exact (congrArg (fun h : Matrix.GeneralLinearGroup (Fin n) K => h.val i l) hfb0).symm
      rw [heq, linear_matrixPair_sum (E g) false (j⁻¹ * (f g).1⁻¹).val j.val i l]
      apply Finset.sum_congr rfl
      rintro ⟨b, i', l'⟩ _
      cases b
      · simp only [B, if_pos rfl, Bool.false_eq_true, if_false, map_mul]
        exact congrArg₂ (fun x y : K => x * y * (E g (false, i', l')))
          (congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i') hL.symm)
          (congrArg (fun M : Matrix (Fin n) (Fin n) K => M l' l) hJ0.symm)
      · simp [B]
    · have hR : (pairVariables K n false * J).map (eval (E (f g))) =
          (↑((f g).1 * j) : Matrix (Fin n) (Fin n) K) := by
        rw [Matrix.map_mul, hJ0, eval_pairVariables]
        rfl
      have heq : (E g (true, i, l)) ^ q =
          (j.inv * pairMatrix (E g) true * ((f g).1 * j).val) i l := by
        rw [← hF]
        exact (congrArg (fun h : Matrix.GeneralLinearGroup (Fin n) K => h.val i l) hfb1).symm
      rw [heq, linear_matrixPair_sum (E g) true j.inv ((f g).1 * j).val i l]
      apply Finset.sum_congr rfl
      rintro ⟨b, i', l'⟩ _
      cases b
      · simp [B]
      · simp only [B, if_pos rfl, if_true, map_mul]
        exact congrArg₂ (fun x y : K => x * y * (E g (true, i', l')))
          (congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i') hJ1.symm)
          (congrArg (fun M : Matrix (Fin n) (Fin n) K => M l' l) hR.symm)

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open TopologicalSpace

private theorem image_mem_irreducibleComponents_homeomorph {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ X) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    e '' C ∈ irreducibleComponents X := by
  apply image_mem_irreducibleComponents_of_isPreirreducible_fiber
    (f := e) e.continuous e.isOpenMap _ e.surjective hC
  intro x
  have he : e ⁻¹' {x} = {e.symm x} := by
    ext z
    exact e.toEquiv.eq_symm_apply.symm
  rw [he]
  exact isPreirreducible_singleton

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Topology/NoetherianSpace/IrreducibleComponents.lean#L94
private theorem eq_irreducibleComponents_of_mem {G : Type*} [Group G] [TopologicalSpace G]
    [NoetherianSpace G] [SeparatelyContinuousMul G]
    {C D : Set G} (hC : C ∈ irreducibleComponents G) (hD : D ∈ irreducibleComponents G)
    {x : G} (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  obtain ⟨U, hU, ⟨y, hy⟩, hUC⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  let e := Homeomorph.mulLeft (y * x⁻¹)
  have he : e x = y := by change (y * x⁻¹) * x = y; simp
  have haux {E : Set G} (hE : E ∈ irreducibleComponents G) (hxE : x ∈ E) : e '' E = C := by
    have him := image_mem_irreducibleComponents_homeomorph e hE
    have hn : (e '' E ∩ U).Nonempty := ⟨y, ⟨x, hxE, he⟩, hy⟩
    have hsub : e '' E ⊆ closure (e '' E ∩ U) :=
      (isPreirreducible_iff_subset_closure_inter_open _).mp him.1.2 U hU hn
    have hsub' : e '' E ⊆ C := hsub.trans
      (closure_minimal (fun _ hz => hUC hz.2) (isClosed_of_mem_irreducibleComponents _ hC))
    exact hsub'.antisymm (him.2 hC.1 hsub')
  exact Set.image_injective.mpr e.injective ((haux hC hxC).trans (haux hD hxD).symm)

/-- In a Noetherian group with separately continuous multiplication, the
identity component is a closed irreducible normal subgroup of finite index. -/
theorem exists_identityComponent_normal {G : Type*} [Group G] [TopologicalSpace G]
    [NoetherianSpace G] [SeparatelyContinuousMul G] :
    ∃ (N : Subgroup G), ∃ (_ : N.Normal), Finite (G ⧸ N) ∧ IsClosed (N : Set G) ∧
      IsIrreducible (N : Set G) ∧ (N : Set G) = connectedComponent (1 : G) := by
  classical
  let C := irreducibleComponent (1 : G)
  have hC : C ∈ irreducibleComponents G := irreducibleComponent_mem_irreducibleComponents 1
  have h1 : (1 : G) ∈ C := mem_irreducibleComponent
  have htranslate {g : G} (hg : g ∈ C) : (Homeomorph.mulLeft g) '' C = C :=
    eq_irreducibleComponents_of_mem (image_mem_irreducibleComponents_homeomorph _ hC) hC
      (show g ∈ (Homeomorph.mulLeft g) '' C from ⟨1, h1, mul_one g⟩) hg
  let N : Subgroup G :=
    { carrier := C
      one_mem' := h1
      mul_mem' := fun {g h} hg hh => htranslate hg ▸ ⟨h, hh, rfl⟩
      inv_mem' := by
        intro g hg
        have h : (1 : G) ∈ (Homeomorph.mulLeft g) '' C := (htranslate hg).symm ▸ h1
        obtain ⟨z, hz, he⟩ := h
        have hh : z = g⁻¹ := by
          change g * z = 1 at he
          calc
            z = g⁻¹ * (g * z) := by group
            _ = g⁻¹ := by rw [he, mul_one]
        exact hh ▸ hz }
  have hn : N.Normal := ⟨fun z hz g => by
    let e := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
    have hci : e '' C = C := eq_irreducibleComponents_of_mem
      (image_mem_irreducibleComponents_homeomorph _ hC) hC
      (show (1 : G) ∈ e '' C from ⟨1, h1, by change g * 1 * g⁻¹ = 1; simp⟩) h1
    change g * z * g⁻¹ ∈ C
    rw [← hci]
    exact ⟨z, hz, rfl⟩⟩
  let repr (D : irreducibleComponents G) := (D.property.1.nonempty).choose
  have hrepr (D : irreducibleComponents G) : repr D ∈ D.1 :=
    (D.property.1.nonempty).choose_spec
  let : Finite (irreducibleComponents G) := NoetherianSpace.finite_irreducibleComponents
  have hfin : Finite (G ⧸ N) := Finite.of_surjective
    (fun D : irreducibleComponents G => QuotientGroup.mk (repr D)) (by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      let D : irreducibleComponents G :=
        ⟨irreducibleComponent g, irreducibleComponent_mem_irreducibleComponents g⟩
      let e := Homeomorph.mulLeft (repr D)⁻¹
      have hci : e '' D.1 = C := eq_irreducibleComponents_of_mem
        (image_mem_irreducibleComponents_homeomorph _ D.property) hC
        (show (1 : G) ∈ e '' D.1 from ⟨repr D, hrepr D, inv_mul_cancel _⟩) h1
      refine ⟨D, QuotientGroup.eq.mpr ?_⟩
      change ((repr D)⁻¹ * g) ∈ C
      rw [← hci]
      exact ⟨g, mem_irreducibleComponent, rfl⟩)
  have hclosed := isClosed_of_mem_irreducibleComponents _ hC
  have hcompl : Cᶜ = ⋃₀ (irreducibleComponents G \ {C}) := by
    ext x
    constructor
    · intro hx
      refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x, ?_⟩,
        mem_irreducibleComponent⟩
      intro he
      exact hx (he ▸ mem_irreducibleComponent)
    · rintro ⟨D, ⟨hD, hne⟩, hxD⟩ hx
      exact hne (eq_irreducibleComponents_of_mem hD hC hxD hx)
  have hclopen : IsClopen C := ⟨hclosed, by
    apply isClosed_compl_iff.mp
    rw [hcompl, Set.sUnion_eq_biUnion]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun D hD => isClosed_of_mem_irreducibleComponents D hD.1⟩
  refine ⟨N, hn, hfin, hclosed, hC.1, ?_⟩
  exact (hC.1.isConnected.subset_connectedComponent h1).antisymm (hclopen.connectedComponent_subset h1)

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

private noncomputable def affineEvalPoint {K ι : Type} [Field K] (x : ι → K) :
    PrimeSpectrum (MvPolynomial ι K) :=
  ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩

/-- The Zariski topology on a matrix subgroup, using the entries of a matrix
and its inverse as coordinates. -/
noncomputable abbrev matrixZariski {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : TopologicalSpace G :=
  TopologicalSpace.induced (fun g : G => affineEvalPoint (matrixPairEntries g.1)) inferInstance

private theorem matrixZariski_noetherian {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    @TopologicalSpace.NoetherianSpace G (matrixZariski G) := by
  let : TopologicalSpace G := matrixZariski G
  exact (show Topology.IsInducing (fun g : G => affineEvalPoint (matrixPairEntries g.1)) from
    ⟨rfl⟩).noetherianSpace

private theorem eval_bind₁_matrix {K ι : Type} [Field K] (a b : ι → K)
    (P : ι → MvPolynomial ι K) (hP : ∀ i, b i = eval a (P i)) (p : MvPolynomial ι K) :
    eval a (bind₁ P p) = eval b p := by
  have he : (aeval a).comp (bind₁ P) = aeval b := by
    ext i
    simp only [AlgHom.comp_apply, bind₁_X_right, aeval_X]
    exact (hP i).symm
  exact DFunLike.congr_fun he p

theorem continuous_matrixZariski_of_polynomials {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (f : G → H)
    (P : MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K)
    (hP : ∀ (g : G) i, matrixPairEntries (f g).1 i = eval (matrixPairEntries g.1) (P i)) :
    @Continuous G H (matrixZariski G) (matrixZariski H) f := by
  let a := fun g : G => affineEvalPoint (matrixPairEntries g.1)
  let b := fun h : H => affineEvalPoint (matrixPairEntries h.1)
  have he : b ∘ f = PrimeSpectrum.comap (bind₁ P).toRingHom ∘ a := by
    funext g
    apply PrimeSpectrum.ext
    ext p
    change eval (matrixPairEntries (f g).1) p = 0 ↔
      eval (matrixPairEntries g.1) (bind₁ P p) = 0
    rw [eval_bind₁_matrix _ _ P (hP g)]
  change @Continuous G H (TopologicalSpace.induced a _) (TopologicalSpace.induced b _) f
  rw [continuous_induced_rng, he]
  let : TopologicalSpace G := TopologicalSpace.induced a inferInstance
  have ha : Continuous a := continuous_induced_dom
  exact (PrimeSpectrum.continuous_comap _).comp ha

theorem matrixZariski_separatelyContinuousMul {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    @SeparatelyContinuousMul G (matrixZariski G) _ := by
  let : TopologicalSpace G := matrixZariski G
  classical
  let constant (g : Matrix.GeneralLinearGroup (Fin n) K) :=
    g.val.map (C : K →+* MvPolynomial (MatrixPairIndices n) K)
  have hconstant (g h : Matrix.GeneralLinearGroup (Fin n) K) :
      (constant g).map (eval (matrixPairEntries h)) = g.val := by
    ext i j
    apply eval_C
  constructor
  · intro g
    refine continuous_matrixZariski_of_polynomials (fun h => g * h) (fun bi =>
      (if bi.1 then pairVariables K n true * constant g.1⁻¹
        else constant g.1 * pairVariables K n false) bi.2.1 bi.2.2) ?_
    rintro h ⟨b, i, j⟩
    cases b
    · change _ = ((constant g.1 * pairVariables K n false).map
        (eval (matrixPairEntries h.1))) i j
      rw [Matrix.map_mul, hconstant, eval_pairVariables]
      rfl
    · change _ = ((pairVariables K n true * constant g.1⁻¹).map
        (eval (matrixPairEntries h.1))) i j
      rw [Matrix.map_mul, hconstant, eval_pairVariables]
      rfl
  · intro g
    refine continuous_matrixZariski_of_polynomials (fun h => h * g) (fun bi =>
      (if bi.1 then constant g.1⁻¹ * pairVariables K n true
        else pairVariables K n false * constant g.1) bi.2.1 bi.2.2) ?_
    rintro h ⟨b, i, j⟩
    cases b
    · change _ = ((pairVariables K n false * constant g.1).map
        (eval (matrixPairEntries h.1))) i j
      rw [Matrix.map_mul, hconstant, eval_pairVariables]
      rfl
    · change _ = ((constant g.1⁻¹ * pairVariables K n true).map
        (eval (matrixPairEntries h.1))) i j
      rw [Matrix.map_mul, hconstant, eval_pairVariables]
      rfl

theorem matrixZariski_isClosed_iff {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} {S : Set G} :
    @IsClosed G (matrixZariski G) S ↔
      ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
        S = {g | matrixPairEntries g.1 ∈ zeroLocus K I} := by
  let : TopologicalSpace G := matrixZariski G
  change @IsClosed G (TopologicalSpace.induced _ _) S ↔ _
  rw [isClosed_induced_iff]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
    exact ⟨I, rfl⟩
  · rintro ⟨I, rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus (I : Set _), PrimeSpectrum.isClosed_zeroLocus _, rfl⟩

theorem matrixZariski_irreducible_iff {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} {S : Set G} :
    @IsIrreducible G (matrixZariski G) S ↔
      (vanishingIdeal K ((fun g : G => matrixPairEntries g.1) '' S)).IsPrime := by
  let : TopologicalSpace G := matrixZariski G
  let I := vanishingIdeal K ((fun g : G => matrixPairEntries g.1) '' S)
  change IsIrreducible S ↔ I.IsPrime
  constructor
  · rintro ⟨hne, hirr⟩
    have hne' : I ≠ ⊤ := by
      obtain ⟨g, hg⟩ := hne
      intro he
      have hh : (1 : MvPolynomial (MatrixPairIndices n) K) ∈ I := he ▸ Submodule.mem_top
      exact one_ne_zero ((aeval (matrixPairEntries g.1)).map_one.symm.trans
        (hh _ ⟨g, hg, rfl⟩))
    refine ⟨hne', fun {p q} hpq => ?_⟩
    let A (p : MvPolynomial (MatrixPairIndices n) K) :=
      {g : G | aeval (matrixPairEntries g.1) p = 0}
    have hA (p : MvPolynomial (MatrixPairIndices n) K) : IsClosed (A p) :=
      matrixZariski_isClosed_iff.mpr ⟨Ideal.span {p}, by
        ext g
        simp [A, zeroLocus_span]⟩
    have hcover : S ⊆ A p ∪ A q := by
      intro g hg
      exact mul_eq_zero.mp (by simpa only [map_mul] using hpq _ ⟨g, hg, rfl⟩)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hirr _ _ (hA p) (hA q) hcover with h | h
    · exact Or.inl (by rintro _ ⟨g, hg, rfl⟩; exact h hg)
    · exact Or.inr (by rintro _ ⟨g, hg, rfl⟩; exact h hg)
  · intro hI
    refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
    · by_contra hn
      dsimp only [I] at hI
      rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.image_empty, vanishingIdeal_empty] at hI
      exact hI.ne_top rfl
    · rintro A B hA hB hcover
      by_contra! h
      obtain ⟨g, hg, hgn⟩ := Set.not_subset.mp h.1
      obtain ⟨h', hh, hhn⟩ := Set.not_subset.mp h.2
      obtain ⟨JA, rfl⟩ := matrixZariski_isClosed_iff.mp hA
      obtain ⟨JB, rfl⟩ := matrixZariski_isClosed_iff.mp hB
      obtain ⟨p, hp, hn⟩ : ∃ p ∈ JA, aeval (matrixPairEntries g.1) p ≠ 0 := by
        simpa only [Set.mem_ofPred_eq, mem_zeroLocus_iff, not_forall, exists_prop] using hgn
      obtain ⟨q, hq, hn'⟩ : ∃ q ∈ JB, aeval (matrixPairEntries h'.1) q ≠ 0 := by
        simpa only [Set.mem_ofPred_eq, mem_zeroLocus_iff, not_forall, exists_prop] using hhn
      have hpq : p * q ∈ I := by
        rintro _ ⟨z, hz, rfl⟩
        rcases hcover hz with hzA | hzB
        · rw [map_mul, show aeval (matrixPairEntries z.1) p = 0 from hzA p hp, zero_mul]
        · rw [map_mul, show aeval (matrixPairEntries z.1) q = 0 from hzB q hq, mul_zero]
      exact (hI.mem_or_mem hpq).elim (fun h => hn (h _ ⟨g, hg, rfl⟩))
        (fun h => hn' (h _ ⟨h', hh, rfl⟩))

set_option maxHeartbeats 600000 in
/-- The geometric identity component in matrix-pair coordinates. Its
coordinate ideal is prime, and the geometric component quotient is finite. -/
theorem exists_identityComponent_matrixPair {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hG : ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
      matrixPairLocus G = zeroLocus K I) :
    ∃ (N : Subgroup G) (_ : N.Normal), Finite (G ⧸ N) ∧
      (N : Set G) = @connectedComponent G (matrixZariski G) 1 ∧
      (vanishingIdeal K (matrixPairLocus (N.map G.subtype))).IsPrime ∧
      ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
        matrixPairLocus (N.map G.subtype) = zeroLocus K I := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace.NoetherianSpace G := matrixZariski_noetherian G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  obtain ⟨N, hN, hf, hc, hi, he⟩ := exists_identityComponent_normal (G := G)
  have heq : matrixPairLocus (N.map G.subtype) =
      (fun g : G => matrixPairEntries g.1) '' (N : Set G) := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨g, hg, hgb⟩ := b.property
      exact ⟨g, hg, congrArg matrixPairEntries hgb⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g.1, ⟨g, hg, rfl⟩⟩, rfl⟩
  refine ⟨N, hN, hf, he, by rw [heq]; exact matrixZariski_irreducible_iff.mp hi, ?_⟩
  obtain ⟨I, hI⟩ := hG
  obtain ⟨J, hJ⟩ := matrixZariski_isClosed_iff.mp hc
  have hsup : zeroLocus K (I ⊔ J) = zeroLocus K I ∩ zeroLocus K J := by
    ext a
    simp only [mem_zeroLocus_iff, Set.mem_inter_iff]
    constructor
    · have hIle : I ≤ I ⊔ J := le_sup_left
      have hJle : J ≤ I ⊔ J := le_sup_right
      exact fun h => ⟨fun p hp => h p (hIle hp), fun p hp => h p (hJle hp)⟩
    · intro h p hp
      obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hp
      rw [map_add, h.1 i hi, h.2 j hj, add_zero]
  refine ⟨I ⊔ J, ?_⟩
  rw [heq, hsup, ← hI]
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g, rfl⟩, ?_⟩
    rw [hJ] at hg
    exact hg
  · rintro ⟨⟨g, rfl⟩, hg⟩
    refine ⟨g, ?_, rfl⟩
    rw [hJ]
    exact hg

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

/-- A polynomial curve in a matrix group has polynomial inverse entries
over an algebraically closed field. Its determinant is constant because
it has no roots. -/
private theorem polynomial_curve_inverse_entries {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) (g : K → Matrix.GeneralLinearGroup (Fin n) K)
    (hg : ∀ t, (g t).val = A.map (Polynomial.eval t)) :
    ∃ B : Matrix (Fin n) (Fin n) (Polynomial K), ∀ t, (g t).inv = B.map (Polynomial.eval t) := by
  classical
  have he (t : K) : A.det.eval t = (g t).val.det := by
    change Polynomial.evalRingHom t A.det = _
    rw [RingHom.map_det, hg]
    rfl
  have hne (t : K) : A.det.eval t ≠ 0 := by
    rw [he]
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (g t).isUnit).ne_zero
  have hdeg : A.det.degree = 0 := by
    by_contra hn
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root A.det hn
    exact hne t ht
  have hconst : A.det = Polynomial.C (A.det.eval 0) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.eq_C_of_degree_le_zero hdeg.le
  let U := (Matrix.isUnit_iff_isUnit_det A |>.mpr
    (hconst.symm ▸ (isUnit_iff_ne_zero.mpr (hne 0)).map Polynomial.C)).unit
  have hU : U.val = A := IsUnit.unit_spec _
  refine ⟨U.inv, fun t => ?_⟩
  have hm : Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom t) U = g t := by
    apply Units.ext
    change U.val.map (Polynomial.eval t) = _
    rw [hU, hg]
  exact congrArg (fun h : Matrix.GeneralLinearGroup (Fin n) K => h.inv) hm.symm

/-- In sufficiently large characteristic, a unipotent element belongs to the
geometric identity component of a bounded-degree matrix group. -/
theorem unipotent_mem_matrixIdentityComponent {K : Type} [Field K] [IsAlgClosed K]
    {p n D : ℕ} [CharP K p] (hp : p = 0 ∨ (D + 1) * n < p)
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hG : HasEquationsOfDegree G D)
    (g : G) (hg : IsNilpotent (g.1.val - 1)) :
    g ∈ @connectedComponent G (matrixZariski G) 1 := by
  let : TopologicalSpace G := matrixZariski G
  obtain ⟨P, hdeg, hP⟩ := hG
  obtain ⟨A, γ, h0, h1, hγ⟩ :=
    exists_polynomial_path_of_unipotent hp (P : Set _) hP hdeg g.2 hg
  obtain ⟨B, hB⟩ := polynomial_curve_inverse_entries A (fun t => (γ t).1) hγ
  let C : Set G := Set.range γ
  let path (v : MatrixPairIndices n) : Polynomial K :=
    if v.1 then B v.2.1 v.2.2 else A v.2.1 v.2.2
  have hpath (t : K) : matrixPairEntries (γ t).1 = fun i => (path i).eval t := by
    funext ⟨b, i, j⟩
    cases b
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (hγ t)
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (hB t)
  have heq : (fun g : G => matrixPairEntries g.1) '' C = Set.range (fun t : K =>
      fun i => (path i).eval t) := by
    rw [← Set.range_comp']
    exact congrArg Set.range (funext hpath)
  have hi : IsIrreducible C := matrixZariski_irreducible_iff.mpr (by
    rw [heq]
    exact isPrime_vanishingIdeal_polynomial_curve path)
  apply hi.isConnected.subset_connectedComponent (show (1 : G) ∈ C from ⟨0, h0⟩)
  exact ⟨1, Subtype.ext h1⟩

end OMA.KacQuasifree

namespace OMA.KacQuasifree

/-- Coordinate Frobenius is Zariski continuous on a Frobenius-stable matrix group. -/
theorem continuous_matrixZariski_frobenius {K : Type} [Field K] {n q : ℕ}
    (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hG : ∀ g ∈ G, Matrix.GeneralLinearGroup.map F g ∈ G) :
    @Continuous G G (matrixZariski G) (matrixZariski G)
      (fun g => ⟨Matrix.GeneralLinearGroup.map F g.1, hG g.1 g.2⟩) := by
  refine continuous_matrixZariski_of_polynomials _ (fun i => MvPolynomial.X i ^ q) ?_
  rintro g ⟨b, i, j⟩
  rw [map_pow, MvPolynomial.eval_X]
  cases b
  · exact hF _
  · change ((Matrix.GeneralLinearGroup.map F g.1)⁻¹).val i j = _
    rw [← map_inv]
    exact hF _

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial
open scoped BigOperators

/-- The diagonal characters separate the elements of a simultaneously diagonal
subgroup. Its normalizer permutes these characters, so the centralizer has
finite index in the normalizer. -/
theorem finite_normalizer_quotient_centralizer_of_diagonal {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (T : Subgroup G)
    (P : Matrix.GeneralLinearGroup (Fin n) K)
    (hT : ∀ t : T, ∀ i j : Fin n, i ≠ j → (P⁻¹ * t.1.1 * P).val i j = 0) :
    Finite (Subgroup.normalizer (T : Set G) ⧸
      (Subgroup.centralizer (T : Set G)).subgroupOf (Subgroup.normalizer (T : Set G))) := by
  classical
  let c := (MulAut.conj P⁻¹).toMonoidHom
  let χ (i : Fin n) (t : T) : K := (c t.1.1).val i i
  have hd (t : T) : (c t.1.1).val = Matrix.diagonal (fun i => χ i t) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [χ]
    · simpa [c, MulAut.conj_apply, Matrix.diagonal_apply_ne _ hij] using hT t i j hij
  let ρ := T.normalizerMonoidHom
  have hχ (a : Subgroup.normalizer (T : Set G)) (i : Fin n) : χ i ∘ ρ a ∈ Set.range χ := by
    let B := c a.1.1
    have hex : ∃ j : Fin n, B.val i j ≠ 0 := by
      by_contra! h
      have hh := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i) B.mul_inv
      simp [Matrix.mul_apply, h] at hh
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, funext fun t => ?_⟩
    have he : c ((ρ a t : T).1.1) * B = B * c t.1.1 := by
      rw [← map_mul, ← map_mul]
      change (MulAut.conj P⁻¹) (a.1.1 * t.1.1 * a.1.1⁻¹ * a.1.1) =
        (MulAut.conj P⁻¹) (a.1.1 * t.1.1)
      simp [mul_assoc]
    have hentry := congrArg (fun U : Matrix.GeneralLinearGroup (Fin n) K => U.val i j) he
    change ((c (ρ a t).1.1).val * B.val) i j = (B.val * (c t.1.1).val) i j at hentry
    rw [hd, hd, Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
    exact (mul_right_cancel₀ hj (hentry.trans (mul_comm _ _))).symm
  let f (φ : ρ.range) (i : Fin n) : Set.range χ :=
    ⟨χ i ∘ φ.1, by
      obtain ⟨a, ha⟩ := φ.2
      simpa only [ha] using hχ a i⟩
  have hf : Function.Injective f := by
    intro φ ψ he
    apply Subtype.ext
    apply MulEquiv.ext
    intro t
    apply Subtype.ext
    apply Subtype.ext
    apply (MulAut.conj P⁻¹).injective
    change c ((φ.1 t).1.1) = c ((ψ.1 t).1.1)
    apply Units.ext
    rw [hd, hd]
    congr 1
    funext i
    exact congrFun (congrArg Subtype.val (congrFun he i)) t
  let : Finite ρ.range := Finite.of_injective f hf
  have hker := T.normalizerMonoidHom_ker
  rw [← hker]
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv.symm

private noncomputable def matrixCommutatorEquation {K : Type} [Field K] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) K) (i j : Fin n) : MvPolynomial (Fin n × Fin n) K :=
  ∑ l, (X (i, l) * C (a l j) - C (a i l) * X (l, j))

private theorem totalDegree_matrixCommutatorEquation {K : Type} [Field K] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (matrixCommutatorEquation a i j).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro l _
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])

private theorem eval_matrixCommutatorEquation {K : Type} [Field K] {n : ℕ}
    (a b : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    eval (fun p => b p.1 p.2) (matrixCommutatorEquation a i j) =
      (b * a) i j - (a * b) i j := by
  simp [matrixCommutatorEquation, Matrix.mul_apply, Finset.sum_sub_distrib]

/-- Intersecting with the centralizer of any set of matrices adds only linear
equations. A finite subfamily of the equations still suffices. -/
theorem hasEquationsOfDegree_inf_centralizer {K : Type} [Field K] {n D : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (A : Set (Matrix.GeneralLinearGroup (Fin n) K)) :
    HasEquationsOfDegree (G ⊓ Subgroup.centralizer A) D := by
  classical
  obtain ⟨S, hS, hG⟩ := hG
  let E := (S : Set _) ∪ Set.range
    (fun p : A × Fin n × Fin n => matrixCommutatorEquation p.1.1.val p.2.1 p.2.2)
  have heq (g : Matrix.GeneralLinearGroup (Fin n) K) : g ∈ G ⊓ Subgroup.centralizer A ↔
      ∀ f ∈ E, eval (fun p => g.val p.1 p.2) f = 0 := by
    change (g ∈ G ∧ g ∈ Subgroup.centralizer A) ↔ _
    rw [hG, Subgroup.mem_centralizer_iff]
    constructor
    · rintro ⟨hg, hc⟩ f (hf | ⟨⟨a, i, j⟩, rfl⟩)
      · exact hg f hf
      · rw [eval_matrixCommutatorEquation, sub_eq_zero]
        exact congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) K => u.val i j) (hc a.1 a.2).symm
    · intro hg
      refine ⟨fun f hf => hg f (Or.inl hf), fun a ha => ?_⟩
      apply Units.ext
      ext i j
      symm
      simpa [eval_matrixCommutatorEquation, sub_eq_zero] using
        hg _ (Or.inr ⟨⟨⟨a, ha⟩, i, j⟩, rfl⟩)
  obtain ⟨F, hFE, hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp
    (Ideal.span E).fg_of_isNoetherianRing
  refine ⟨F, ?_, fun g => ?_⟩
  · intro f hf
    rcases hFE hf with hf | ⟨⟨a, i, j⟩, rfl⟩
    · exact hS f hf
    · exact (totalDegree_matrixCommutatorEquation a.1.val i j).trans hD
  · let ev := eval (fun p : Fin n × Fin n => g.val p.1 p.2)
    rw [heq]
    change E ⊆ (↑(RingHom.ker ev) : Set (MvPolynomial (Fin n × Fin n) K)) ↔
      (F : Set _) ⊆ (↑(RingHom.ker ev) : Set (MvPolynomial (Fin n × Fin n) K))
    rw [← Ideal.span_le, ← Ideal.span_le]
    exact iff_of_eq (congrArg (fun I : Ideal _ => I ≤ (RingHom.ker ev : Ideal _)) hF)

end OMA.KacQuasifree

namespace OMA.KacQuasifree

private noncomputable def matrixIdentityComponentSubgroup {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Subgroup G := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace.NoetherianSpace G := matrixZariski_noetherian G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  exact Classical.choose (exists_identityComponent_normal (G := G))

/-- The identity component as a subgroup of the ambient general linear group. -/
noncomputable def matrixIdentityComponent {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  (matrixIdentityComponentSubgroup G).map G.subtype

private theorem coe_matrixIdentityComponentSubgroup {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    (matrixIdentityComponentSubgroup G : Set G) = @connectedComponent G (matrixZariski G) 1 := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace.NoetherianSpace G := matrixZariski_noetherian G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  obtain ⟨_, _, _, _, hN⟩ := Classical.choose_spec (exists_identityComponent_normal (G := G))
  exact hN

theorem mem_matrixIdentityComponent_iff {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    {g : Matrix.GeneralLinearGroup (Fin n) K} :
    g ∈ matrixIdentityComponent G ↔
      ∃ x : G, x ∈ @connectedComponent G (matrixZariski G) 1 ∧ x.1 = g := by
  change (∃ x : G, x ∈ (matrixIdentityComponentSubgroup G : Set G) ∧ x.1 = g) ↔ _
  rw [coe_matrixIdentityComponentSubgroup]

theorem matrixIdentityComponent_le {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : matrixIdentityComponent G ≤ G := by
  intro g hg
  obtain ⟨x, _, rfl⟩ := mem_matrixIdentityComponent_iff.mp hg
  exact x.2

theorem matrixZariski_isInducing_inclusion {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (h : G ≤ H) :
    @Topology.IsInducing G H (matrixZariski G) (matrixZariski H) (Subgroup.inclusion h) := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace H := matrixZariski H
  refine ⟨?_⟩
  change TopologicalSpace.induced (fun g : G => affineEvalPoint (matrixPairEntries g.1)) _ =
    TopologicalSpace.induced (Subgroup.inclusion h) (matrixZariski H)
  unfold matrixZariski
  exact (induced_compose (f := Subgroup.inclusion h)
    (g := fun g : H => affineEvalPoint (matrixPairEntries g.1))).symm

theorem matrixIdentityComponent_mono {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (h : G ≤ H) :
    matrixIdentityComponent G ≤ matrixIdentityComponent H := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace H := matrixZariski H
  intro g hg
  obtain ⟨x, hx, rfl⟩ := mem_matrixIdentityComponent_iff.mp hg
  refine mem_matrixIdentityComponent_iff.mpr ⟨Subgroup.inclusion h x, ?_, rfl⟩
  simpa only [map_one] using (matrixZariski_isInducing_inclusion h).continuous.mapsTo_connectedComponent 1 hx

theorem matrixIdentityComponent_eq_of_le_of_component_le {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hGH : G ≤ H) (hHG : matrixIdentityComponent H ≤ G) :
    matrixIdentityComponent G = matrixIdentityComponent H := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace H := matrixZariski H
  refine le_antisymm (matrixIdentityComponent_mono hGH) ?_
  intro g hg
  obtain ⟨x, hx, rfl⟩ := mem_matrixIdentityComponent_iff.mp hg
  let f := Subgroup.inclusion hGH
  let C := connectedComponent (1 : H)
  have himage : f '' (f ⁻¹' C) = C := by
    apply Set.image_preimage_eq_of_subset
    intro y hy
    have hyG : y.1 ∈ G := hHG (mem_matrixIdentityComponent_iff.mpr ⟨y, hy, rfl⟩)
    exact ⟨⟨y.1, hyG⟩, Subtype.ext rfl⟩
  have hpre : IsPreconnected (f ⁻¹' C) :=
    (matrixZariski_isInducing_inclusion hGH).isPreconnected_image.mp
      (himage.symm ▸ isPreconnected_connectedComponent)
  have h1 : (1 : G) ∈ f ⁻¹' C := by
    change f 1 ∈ connectedComponent (1 : H)
    rw [map_one]
    exact mem_connectedComponent
  let y : G := ⟨x.1, hHG (mem_matrixIdentityComponent_iff.mpr ⟨x, hx, rfl⟩)⟩
  exact mem_matrixIdentityComponent_iff.mpr
    ⟨y, hpre.subset_connectedComponent h1 (show f y ∈ C from hx), rfl⟩

/-- In a connected centralizer calculation one can impose all subgroup
conditions before taking the identity component. -/
theorem matrixIdentityComponent_inf_eq {K : Type} [Field K] {n : ℕ}
    (G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    matrixIdentityComponent (matrixIdentityComponent G ⊓ H) =
      matrixIdentityComponent (G ⊓ H) := by
  apply matrixIdentityComponent_eq_of_le_of_component_le
  · exact inf_le_inf_right _ (matrixIdentityComponent_le G)
  · exact le_inf (matrixIdentityComponent_mono inf_le_left)
      ((matrixIdentityComponent_le _).trans inf_le_right)

/-- The unipotents of a bounded-degree matrix group all belong to its
identity component. -/
theorem mem_matrixIdentityComponent_of_unipotent {K : Type} [Field K] [IsAlgClosed K]
    {p n D : ℕ} [CharP K p] (hp : p = 0 ∨ (D + 1) * n < p)
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hG : HasEquationsOfDegree G D)
    {g : Matrix.GeneralLinearGroup (Fin n) K} (hg : g ∈ G)
    (hu : IsNilpotent (g.val - 1)) : g ∈ matrixIdentityComponent G :=
  mem_matrixIdentityComponent_iff.mpr
    ⟨⟨g, hg⟩, unipotent_mem_matrixIdentityComponent hp hG ⟨g, hg⟩ hu, rfl⟩

/-- If two algebraic subgroups differ only by taking the identity component
of the larger one before intersecting, their connected intersections have
the same unipotents in sufficiently large characteristic. -/
theorem unipotent_mem_matrixIdentityComponent_inf_centralizer {K : Type}
    [Field K] [IsAlgClosed K] {p n D : ℕ} [CharP K p]
    (hp : p = 0 ∨ (D + 1) * n < p)
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (A : Set (Matrix.GeneralLinearGroup (Fin n) K))
    {g : Matrix.GeneralLinearGroup (Fin n) K} (hg : g ∈ matrixIdentityComponent G ⊓ Subgroup.centralizer A)
    (hu : IsNilpotent (g.val - 1)) :
    g ∈ matrixIdentityComponent (matrixIdentityComponent G ⊓ Subgroup.centralizer A) := by
  rw [matrixIdentityComponent_inf_eq]
  exact mem_matrixIdentityComponent_of_unipotent hp (hasEquationsOfDegree_inf_centralizer hG hD A)
    ⟨matrixIdentityComponent_le G hg.1, hg.2⟩ hu

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open scoped BigOperators

/-- A projection onto the common fixed space that kills all images of
the operators (a-1). The two universal properties use test matrices
with fixed columns and rows, respectively. -/
def IsFixedSpaceProjection {R : Type*} [Ring R] (A : Set R) (e : R) : Prop :=
  (∀ a ∈ A, a * e = e ∧ e * a = e) ∧
  (∀ b : R, (∀ a ∈ A, a * b = b) → e * b = b) ∧
  (∀ b : R, (∀ a ∈ A, b * a = b) → b * e = b)

theorem IsFixedSpaceProjection.unique {R : Type*} [Ring R] {A : Set R} {e f : R}
    (he : IsFixedSpaceProjection A e) (hf : IsFixedSpaceProjection A f) : e = f :=
  (hf.2.2 _ (fun a ha => (he.1 a ha).2)).symm.trans (he.2.1 _ (fun a ha => (hf.1 a ha).1))

theorem IsFixedSpaceProjection.map {R S : Type*} [Ring R] [Ring S] {A : Set R} {e : R}
    (he : IsFixedSpaceProjection A e) (φ : R ≃+* S) : IsFixedSpaceProjection (φ '' A) (φ e) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨by rw [← map_mul, (he.1 a ha).1], by rw [← map_mul, (he.1 a ha).2]⟩
  · constructor
    · intro b hb
      obtain ⟨c, rfl⟩ := φ.surjective b
      rw [← map_mul, he.2.1 c]
      intro a ha
      apply φ.injective
      simpa only [map_mul] using hb (φ a) ⟨a, ha, rfl⟩
    · intro b hb
      obtain ⟨c, rfl⟩ := φ.surjective b
      rw [← map_mul, he.2.2 c]
      intro a ha
      apply φ.injective
      simpa only [map_mul] using hb (φ a) ⟨a, ha, rfl⟩

private theorem exists_fixedSpaceProjection_diagonal {K : Type*} [Field K] {n : ℕ}
    (A : Set (Matrix (Fin n) (Fin n) K))
    (hA : ∀ a ∈ A, ∀ i j : Fin n, i ≠ j → a i j = 0) : ∃ e, IsFixedSpaceProjection A e := by
  classical
  let d (i : Fin n) : K := if ∀ a ∈ A, a i i = 1 then 1 else 0
  have hd (a : Matrix (Fin n) (Fin n) K) (ha : a ∈ A) :
      a = Matrix.diagonal (fun i => a i i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ h, hA a ha i j h]
  refine ⟨Matrix.diagonal d, ?_, ?_, ?_⟩
  · intro a ha
    rw [hd a ha, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hi (i : Fin n) : a i i * d i = d i ∧ d i * a i i = d i := by
      by_cases h : ∀ a ∈ A, a i i = 1
      · simp only [show d i = 1 from if_pos h, h a ha, one_mul, and_self]
      · rw [show d i = 0 from if_neg h, mul_zero, zero_mul]
        exact ⟨rfl, rfl⟩
    exact ⟨congrArg Matrix.diagonal (funext fun i => (hi i).1),
      congrArg Matrix.diagonal (funext fun i => (hi i).2)⟩
  · intro b hb
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hi : ∀ a ∈ A, a i i = 1
    · rw [show d i = 1 from if_pos hi, one_mul]
    · obtain ⟨a, ha, hai⟩ := not_forall.mp hi
        |>.imp fun a h => Classical.not_imp.mp h
      have hh := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (hb a ha)
      rw [hd a ha, Matrix.diagonal_mul, ← sub_eq_zero, ← sub_one_mul] at hh
      rw [show d i = 0 from if_neg hi, (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hai), mul_zero]
  · intro b hb
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hj : ∀ a ∈ A, a j j = 1
    · rw [show d j = 1 from if_pos hj, mul_one]
    · obtain ⟨a, ha, haj⟩ := not_forall.mp hj
        |>.imp fun a h => Classical.not_imp.mp h
      have hh := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (hb a ha)
      rw [hd a ha, Matrix.mul_diagonal, ← sub_eq_zero, ← mul_sub_one] at hh
      rw [show d j = 0 from if_neg hj, (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr haj), zero_mul]

/-- Conjugation by a unit is a ring automorphism. -/
private def conjugationRingEquiv {R : Type*} [Ring R] (p : Rˣ) : R ≃+* R where
  toFun a := p.val * a * p.inv
  invFun a := p.inv * a * p.val
  left_inv a := by
    change p.inv * (p.val * a * p.inv) * p.val = a
    have h : p.inv * p.val = 1 := p.inv_mul
    calc
      _ = (p.inv * p.val) * a * (p.inv * p.val) := by noncomm_ring
      _ = a := by rw [h, one_mul, mul_one]
  right_inv a := by
    change p.val * (p.inv * a * p.val) * p.inv = a
    have h : p.val * p.inv = 1 := p.mul_inv
    calc
      _ = (p.val * p.inv) * a * (p.val * p.inv) := by noncomm_ring
      _ = a := by rw [h, one_mul, mul_one]
  map_mul' a b := by
    have h : p.inv * p.val = 1 := p.inv_mul
    calc
      _ = p.val * a * 1 * b * p.inv := by noncomm_ring
      _ = _ := by rw [← h]; noncomm_ring
  map_add' a b := by
    rw [mul_add, add_mul]

theorem exists_fixedSpaceProjection_of_simultaneousDiagonal {K : Type*} [Field K] {n : ℕ}
    (A : Set (Matrix (Fin n) (Fin n) K)) (P : Matrix.GeneralLinearGroup (Fin n) K)
    (hA : ∀ a ∈ A, ∀ i j : Fin n, i ≠ j → (P.inv * a * P.val) i j = 0) :
    ∃ e, IsFixedSpaceProjection A e := by
  let φ := conjugationRingEquiv P⁻¹
  obtain ⟨e, he⟩ := exists_fixedSpaceProjection_diagonal (φ '' A)
    (by rintro _ ⟨a, ha, rfl⟩; exact hA a ha)
  exact ⟨φ.symm e, by simpa [Set.image_image] using he.map φ.symm⟩

theorem IsFixedSpaceProjection.commute {R : Type*} [Ring R]
    {A : Set R} {e b : R} (he : IsFixedSpaceProjection A e)
    (hb : ∀ a ∈ A, Commute a b) : Commute e b := by
  have hleft : e * (b * e) = b * e := he.2.1 _ (fun a ha => by
    rw [← mul_assoc, (hb a ha).eq, mul_assoc, (he.1 a ha).1])
  have hright : (e * b) * e = e * b := he.2.2 _ (fun a ha => by
    rw [mul_assoc, ← (hb a ha).eq, ← mul_assoc, (he.1 a ha).2])
  exact hright.symm.trans ((mul_assoc e b e).trans hleft)

theorem IsFixedSpaceProjection.mulVec_eq_iff {K : Type*} [Field K] {n : ℕ}
    {A : Set (Matrix (Fin n) (Fin n) K)} {e : Matrix (Fin n) (Fin n) K}
    (he : IsFixedSpaceProjection A e) (v : Fin n → K) :
    e.mulVec v = v ↔ ∀ a ∈ A, a.mulVec v = v := by
  constructor
  · intro hv a ha
    rw [← hv, Matrix.mulVec_mulVec, (he.1 a ha).1]
  · intro hv
    let B : Matrix (Fin n) (Fin n) K := fun i _ => v i
    have hB (a : Matrix (Fin n) (Fin n) K) (ha : a ∈ A) : a * B = B :=
      Matrix.ext fun i _ => congrFun (hv a ha) i
    exact funext fun i => congrArg (fun c : Matrix (Fin n) (Fin n) K => c i i) (he.2.1 B hB)

theorem IsFixedSpaceProjection.transpose {K : Type*} [Field K] {n : ℕ}
    {A : Set (Matrix (Fin n) (Fin n) K)} {e : Matrix (Fin n) (Fin n) K}
    (he : IsFixedSpaceProjection A e) :
    IsFixedSpaceProjection (Matrix.transpose '' A) e.transpose := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨by rw [← Matrix.transpose_mul, (he.1 a ha).2],
      by rw [← Matrix.transpose_mul, (he.1 a ha).1]⟩
  · constructor
    · intro b hb
      rw [← Matrix.transpose_transpose b, ← Matrix.transpose_mul, he.2.2]
      intro a ha
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrArg Matrix.transpose (hb a.transpose ⟨a, ha, rfl⟩)
    · intro b hb
      rw [← Matrix.transpose_transpose b, ← Matrix.transpose_mul, he.2.1]
      intro a ha
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrArg Matrix.transpose (hb a.transpose ⟨a, ha, rfl⟩)

/-- Equality of sums over a finite set of larger tori determines the
summands, by descending induction on the dimension of a torus. -/
theorem eq_of_sum_eq_over_larger_tori {T : Type*} [DecidableEq T]
    (remaining : T → ℕ) (upper : T → Finset T) (a b : T → ℕ)
    (hmem : ∀ t, t ∈ upper t)
    (hlt : ∀ t u, u ∈ upper t → u ≠ t → remaining u < remaining t)
    (hs : ∀ t, ∑ u ∈ upper t, a u = ∑ u ∈ upper t, b u) : a = b := by
  funext t
  induction t using (measure remaining).wf.induction with
  | h t ih =>
    have h := hs t
    rw [← Finset.sum_erase_add _ _ (hmem t), ← Finset.sum_erase_add _ _ (hmem t)] at h
    have he : ∑ u ∈ (upper t).erase t, a u = ∑ u ∈ (upper t).erase t, b u :=
      Finset.sum_congr rfl fun u hu => ih u
        (hlt t u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu))
    rw [he] at h
    exact Nat.add_left_cancel h

end OMA.KacQuasifree

namespace OMA.KacQuasifree

private theorem fixed_mulVec_mul_of_projection_iff {k : Type*} [Field k] {n : ℕ}
    (e b : Matrix (Fin n) (Fin n) k) (hee : e * e = e) (heb : Commute e b)
    (v : Fin n → k) : (b * e).mulVec v = v ↔ e.mulVec v = v ∧ b.mulVec v = v := by
  constructor
  · intro h
    have h' : e.mulVec v = v := by
      conv_lhs => rw [← h]
      rw [Matrix.mulVec_mulVec, ← mul_assoc, heb.eq, mul_assoc, hee, h]
    exact ⟨h', by rwa [← Matrix.mulVec_mulVec, h'] at h⟩
  · rintro ⟨he, hb⟩
    rw [← Matrix.mulVec_mulVec, he, hb]

private theorem card_fixed_mulVec_eq_transpose {k : Type*} [Field k] [Finite k] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) k) :
    Nat.card {v : Fin n → k // a.mulVec v = v} =
      Nat.card {v : Fin n → k // a.transpose.mulVec v = v} := by
  let b := a - 1
  have hb (v : Fin n → k) : a.mulVec v = v ↔ v ∈ b.mulVecLin.ker := by
    change _ ↔ (a - 1).mulVec v = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hbt (v : Fin n → k) :
      a.transpose.mulVec v = v ↔ v ∈ b.transpose.mulVecLin.ker := by
    change _ ↔ (a - 1).transpose.mulVec v = 0
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hd : Module.finrank k b.mulVecLin.ker = Module.finrank k b.transpose.mulVecLin.ker := by
    have h₁ := b.mulVecLin.finrank_range_add_finrank_ker
    have h₂ := b.transpose.mulVecLin.finrank_range_add_finrank_ker
    change b.rank + _ = _ at h₁
    change b.transpose.rank + _ = _ at h₂
    rw [Matrix.rank_transpose] at h₂
    exact Nat.add_left_cancel (h₁.trans h₂.symm)
  rw [Nat.card_congr (Equiv.subtypeEquivRight hb), Nat.card_congr (Equiv.subtypeEquivRight hbt),
    Module.natCard_eq_pow_finrank (K := k) (V := b.mulVecLin.ker),
    Module.natCard_eq_pow_finrank (K := k) (V := b.transpose.mulVecLin.ker), hd]

/-- Over the fixed field, common fixed vectors of a simultaneously diagonal
Frobenius-stable family and one commuting matrix have the same count as
those of the transposed family and the transposed commuting matrix. -/
theorem card_fixedSpaces_eq_transpose_of_simultaneousDiagonal
    {k K : Type*} [Field k] [Finite k] [Field K] {n : ℕ}
    (ι : k →+* K) (F : K ≃+* K) (hι : ∀ a, F a = a ↔ a ∈ Set.range ι)
    (A : Set (Matrix (Fin n) (Fin n) K)) (P : Matrix.GeneralLinearGroup (Fin n) K)
    (hA : ∀ a ∈ A, ∀ i j : Fin n, i ≠ j → (P.inv * a * P.val) i j = 0)
    (hF : F.mapMatrix '' A = A)
    (b : Matrix (Fin n) (Fin n) k) (hb : ∀ a ∈ A, Commute a (ι.mapMatrix b)) :
    Nat.card {v : Fin n → k // (∀ a ∈ A, a.mulVec (ι ∘ v) = ι ∘ v) ∧ b.mulVec v = v} =
      Nat.card {v : Fin n → k // (∀ a ∈ A, a.transpose.mulVec (ι ∘ v) = ι ∘ v) ∧
        b.transpose.mulVec v = v} := by
  classical
  obtain ⟨E, hE⟩ := exists_fixedSpaceProjection_of_simultaneousDiagonal A P hA
  have hFE : F.mapMatrix E = E := ((hF ▸ hE.map F.mapMatrix) :
      IsFixedSpaceProjection A (F.mapMatrix E)).unique hE
  have hentry (i j : Fin n) : F (E i j) = E i j := congrArg (fun M => M i j) hFE
  let e : Matrix (Fin n) (Fin n) k := fun i j => ((hι _).mp (hentry i j)).choose
  have he : ι.mapMatrix e = E := Matrix.ext fun i j => ((hι _).mp (hentry i j)).choose_spec
  have hone : Function.Injective (ι.mapMatrix : Matrix (Fin n) (Fin n) k →+* _) :=
    fun a b heq => Matrix.ext fun i j => ι.injective (congrArg (fun M => M i j) heq)
  have hee : e * e = e := hone (by
    rw [map_mul, he]
    exact hE.2.1 E fun a ha => (hE.1 a ha).1)
  have heb : Commute e b := hone (by simp only [map_mul, he, (hE.commute hb).eq])
  have liftFixed (m : Matrix (Fin n) (Fin n) k) (v : Fin n → k) :
      m.mulVec v = v ↔ (ι.mapMatrix m).mulVec (ι ∘ v) = ι ∘ v := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    change _ ↔ (ι.mapMatrix m).mulVec (ι ∘ v) i = ι (v i)
    rw [show (ι.mapMatrix m).mulVec (ι ∘ v) i = ι (m.mulVec v i) from
      (ι.map_mulVec m v i).symm, ι.injective.eq_iff]
  have hf (v : Fin n → k) : ((∀ a ∈ A, a.mulVec (ι ∘ v) = ι ∘ v) ∧ b.mulVec v = v) ↔
      (b * e).mulVec v = v := by
    rw [← hE.mulVec_eq_iff, ← he, ← liftFixed, fixed_mulVec_mul_of_projection_iff e b hee heb]
  have hft (v : Fin n → k) :
      ((∀ a ∈ A, a.transpose.mulVec (ι ∘ v) = ι ∘ v) ∧ b.transpose.mulVec v = v) ↔
        (b * e).transpose.mulVec v = v := by
    have hT : (∀ a ∈ A, a.transpose.mulVec (ι ∘ v) = ι ∘ v) ↔
        (∀ a ∈ Matrix.transpose '' A, a.mulVec (ι ∘ v) = ι ∘ v) := by
      constructor
      · rintro h _ ⟨a, ha, rfl⟩
        exact h a ha
      · intro h a ha
        exact h _ ⟨a, ha, rfl⟩
    have hmap : ι.mapMatrix e.transpose = E.transpose :=
      congrArg Matrix.transpose he
    have hee' : e.transpose * e.transpose = e.transpose := by
      rw [← Matrix.transpose_mul, hee]
    have heb' : Commute e.transpose b.transpose := by
      change e.transpose * b.transpose = b.transpose * e.transpose
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, heb.eq]
    rw [hT, ← hE.transpose.mulVec_eq_iff, ← hmap, ← liftFixed, Matrix.transpose_mul, heb'.eq,
      fixed_mulVec_mul_of_projection_iff e.transpose b.transpose hee' heb']
  rw [Nat.card_congr (Equiv.subtypeEquivRight hf), Nat.card_congr (Equiv.subtypeEquivRight hft)]
  exact card_fixed_mulVec_eq_transpose (b * e)

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open Function MulAction
open scoped BigOperators

/-- A finite family of periodic points has a common positive period. -/
theorem exists_pos_common_period {X I : Type*} [Finite I] (f : X → X) (x : I → X)
    (hx : ∀ i, x i ∈ periodicPts f) : ∃ m > 0, ∀ i, IsPeriodicPt f m (x i) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let p i := minimalPeriod f (x i)
  refine ⟨∏ i, p i, Finset.prod_pos (fun i _ => minimalPeriod_pos_of_mem_periodicPts (hx i)), ?_⟩
  intro i
  exact (isPeriodicPt_minimalPeriod f (x i)).trans_dvd (Finset.dvd_prod_of_mem p (Finset.mem_univ i))

private theorem finite_of_periodic_fixedCounts {X Y : Type*} [Finite X] (f : X → X) (g : Y → Y)
    (hy : ∀ y, y ∈ periodicPts g)
    (hfin : ∀ m > 0, Finite {y : Y // IsPeriodicPt g m y})
    (hcount : ∀ m > 0, Nat.card {x : X // IsPeriodicPt f m x} =
      Nat.card {y : Y // IsPeriodicPt g m y}) : Finite Y := by
  by_contra h
  let : Infinite Y := not_finite_iff_infinite.mp h
  let y (i : Fin (Nat.card X + 1)) := Infinite.natEmbedding Y i.val
  obtain ⟨m, hm, hym⟩ := exists_pos_common_period g y (fun _ => hy _)
  let : Finite {y : Y // IsPeriodicPt g m y} := hfin m hm
  have hycard := Nat.card_le_card_of_injective
    (fun i => (⟨y i, hym i⟩ : {y : Y // IsPeriodicPt g m y})) (by
      intro i j hij
      exact Fin.ext ((Infinite.natEmbedding Y).injective (congrArg Subtype.val hij)))
  have hxcard := Nat.card_le_card_of_injective
    (Subtype.val : {x : X // IsPeriodicPt f m x} → X) Subtype.val_injective
  rw [Nat.card_fin, ← hcount m hm] at hycard
  exact (Nat.not_succ_le_self _ (hycard.trans hxcard))

private theorem finite_orbitCard_eq_of_twisted_periodic_counts {A X Y : Type*}
    [Group A] [Fintype A] [MulAction A X] [MulAction A Y]
    [Finite (orbitRel.Quotient A X)] (f : X → X) (g : Y → Y)
    (hx : ∀ x, x ∈ periodicPts f) (hy : ∀ y, y ∈ periodicPts g)
    (hfin : ∀ m > 0, Finite {y : Y // IsPeriodicPt g m y})
    (hcount : ∀ (a : A) (m : ℕ), 0 < m →
      Nat.card {x : X // a • f^[m] x = x} = Nat.card {y : Y // a • g^[m] y = y}) :
    Finite (orbitRel.Quotient A Y) ∧
      Nat.card (orbitRel.Quotient A X) = Nat.card (orbitRel.Quotient A Y) := by
  classical
  let : Finite X := Finite.of_equiv _ (selfEquivSigmaOrbitsQuotientStabilizer A X).symm
  let : Finite Y := finite_of_periodic_fixedCounts f g hy hfin (fun m hm => by
    simpa only [IsPeriodicPt, IsFixedPt, one_smul] using hcount 1 m hm)
  let : Fintype (orbitRel.Quotient A X) := Fintype.ofFinite _
  let : Fintype (orbitRel.Quotient A Y) := Fintype.ofFinite _
  let (a : A) : Fintype (fixedBy X a) := Fintype.ofFinite _
  let (a : A) : Fintype (fixedBy Y a) := Fintype.ofFinite _
  obtain ⟨i, hi, hix⟩ := exists_pos_common_period f id hx
  obtain ⟨j, hj, hjy⟩ := exists_pos_common_period g id hy
  have hfx (x : X) : f^[i * j] x = x := (hix x).mul_const j
  have hgy (y : Y) : g^[i * j] y = y := (hjy y).const_mul i
  have hfixed (a : A) : Fintype.card (fixedBy X a) = Fintype.card (fixedBy Y a) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change Nat.card {x : X // a • x = x} = Nat.card {y : Y // a • y = y}
    simpa only [hfx, hgy] using hcount a (i * j) (Nat.mul_pos hi hj)
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hA : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨1⟩
  apply Nat.eq_of_mul_eq_mul_right hA
  rw [← sum_card_fixedBy_eq_card_orbits_mul_card_group A X,
    ← sum_card_fixedBy_eq_card_orbits_mul_card_group A Y]
  exact Finset.sum_congr rfl fun a _ => hfixed a

/-- Comparing fixed orbit counts over all finite extensions and all component
twists gives equality of every finite orbit count by Burnside's lemma. -/
theorem exact_orbit_count_iff_of_twisted_periodic_counts {A X Y : Type*}
    [Group A] [Fintype A] [MulAction A X] [MulAction A Y] (f : X → X) (g : Y → Y)
    (hx : ∀ x, x ∈ periodicPts f) (hy : ∀ y, y ∈ periodicPts g)
    (hfinX : ∀ m > 0, Finite {x : X // IsPeriodicPt f m x})
    (hfinY : ∀ m > 0, Finite {y : Y // IsPeriodicPt g m y})
    (hcount : ∀ (a : A) (m : ℕ), 0 < m →
      Nat.card {x : X // a • f^[m] x = x} = Nat.card {y : Y // a • g^[m] y = y})
    (b : ℕ) :
    (Finite (orbitRel.Quotient A X) ∧ Nat.card (orbitRel.Quotient A X) = b) ↔
      (Finite (orbitRel.Quotient A Y) ∧ Nat.card (orbitRel.Quotient A Y) = b) := by
  constructor
  · rintro ⟨hfin, hb⟩
    obtain ⟨hfin', h⟩ := finite_orbitCard_eq_of_twisted_periodic_counts f g hx hy hfinY hcount
    exact ⟨hfin', h.symm.trans hb⟩
  · rintro ⟨hfin, hb⟩
    obtain ⟨hfin', h⟩ := finite_orbitCard_eq_of_twisted_periodic_counts g f hy hx hfinX
      (fun a m hm => (hcount a m hm).symm)
    exact ⟨hfin', h.symm.trans hb⟩

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open Function MvPolynomial
open scoped IntermediateField

/-- Each element of an algebraic extension of the prime field has a
positive Frobenius period, computed in its finite simple extension. -/
theorem mem_periodicPts_frobenius_of_algebraic {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    (x : K) : x ∈ periodicPts (frobenius K p) := by
  let L := (ZMod p)⟮x⟯
  let : FiniteDimensional (ZMod p) L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ZMod p) x)
  let : Finite L := Module.finite_of_finite (ZMod p)
  let : Fintype L := Fintype.ofFinite L
  let m := Module.finrank (ZMod p) L
  have hm : 0 < m := Module.finrank_pos
  have hcard : Fintype.card L = p ^ m := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  let a : L := ⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩
  refine mem_periodicPts.mpr ⟨m, hm, ?_⟩
  change (frobenius K p)^[m] x = x
  rw [← coe_iterateFrobenius, iterateFrobenius_def]
  have ha := FiniteField.pow_card a
  rw [hcard] at ha
  exact congrArg (fun y : L => (y : K)) ha

/-- A common power of Frobenius fixes all coefficients in any finite family
of polynomials over an algebraic extension of the prime field. -/
theorem exists_iterateFrobenius_fixes_polynomial_finset {K ι : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    (S : Finset (MvPolynomial ι K)) :
    ∃ m > 0, ∀ P ∈ S, map (iterateFrobenius K p m) P = P := by
  classical
  let I := Σ P : S, P.1.support
  let a (i : I) := i.1.1.coeff i.2.1
  obtain ⟨m, hm, ha⟩ := exists_pos_common_period (frobenius K p) a
    (fun i => mem_periodicPts_frobenius_of_algebraic p (a i))
  refine ⟨m, hm, fun P hP => ?_⟩
  ext d
  rw [coeff_map]
  by_cases hd : d ∈ P.support
  · rw [coe_iterateFrobenius]
    exact ha ⟨⟨P, hP⟩, ⟨d, hd⟩⟩
  · rw [notMem_support_iff.mp hd, map_zero]

/-- Every bounded-degree group over the algebraic closure of a prime field
is preserved by a positive power of Frobenius. -/
theorem exists_iterateFrobenius_preserves_matrix_group {K : Type} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    {n D : ℕ} {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hG : HasEquationsOfDegree G D) :
    ∃ m > 0, ∀ g : Matrix.GeneralLinearGroup (Fin n) K,
      Matrix.GeneralLinearGroup.map (iterateFrobenius K p m) g ∈ G ↔ g ∈ G := by
  obtain ⟨S, _, hS⟩ := hG
  obtain ⟨m, hm, hSm⟩ := exists_iterateFrobenius_fixes_polynomial_finset p S
  let F := iterateFrobenius K p m
  refine ⟨m, hm, fun g => ?_⟩
  rw [hS, hS]
  have heval (a : MvPolynomial (Fin n × Fin n) K) (ha : a ∈ S) :
      eval (fun i => (Matrix.GeneralLinearGroup.map F g).val i.1 i.2) a =
        F (eval (fun i => g.val i.1 i.2) a) := by
    conv_lhs => rw [← hSm a ha]
    rw [eval_map, eval₂_comp]
    rfl
  constructor
  · intro h a ha
    apply F.injective
    rw [← heval a ha, map_zero, h a ha]
  · intro h a ha
    rw [heval a ha, h a ha, map_zero]

/-- The fixed field of a power map with exponent greater than one is finite,
since its elements are roots of a nonzero polynomial. -/
theorem finite_frobeniusFixedField {K : Type*} [Field K] {q : ℕ}
    (F : K →+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q) :
    Finite (F.eqLocusField (RingHom.id K)) := by
  let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hp : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  let : Finite {a : K // P.IsRoot a} := (Polynomial.finite_setOfPred_isRoot hp).to_subtype
  exact Finite.of_injective
    (fun a : F.eqLocusField (RingHom.id K) =>
      (⟨a.1, by
        have ha : F (a : K) = a := a.2
        rw [Polynomial.IsRoot.def, show P = Polynomial.X ^ q - Polynomial.X from rfl,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero, ← hF]
        exact ha⟩ : {a : K // P.IsRoot a}))
    (fun _ _ h => Subtype.ext (congrArg (fun a : {a : K // P.IsRoot a} => a.1) h))

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial
open S_mo_289073

/-- The general linear group is irreducible in matrix-pair coordinates.
The ring of its polynomial functions embeds into the localization of the
polynomial ring in the matrix entries at the determinant. -/
theorem isPrime_vanishingIdeal_matrixPairLocus_top {K : Type} [Field K] [Infinite K]
    (n : ℕ) :
    (vanishingIdeal K (matrixPairLocus
      (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)))).IsPrime := by
  let R := MvPolynomial (Fin n × Fin n) K
  let Xmat := Matrix.mvPolynomialX (Fin n) (Fin n) K
  let D := Xmat.det
  have hd : D ≠ 0 := Matrix.det_mvPolynomialX_ne_zero _ _
  let S := Localization.Away D
  let : IsDomain S := Localization.Away.isDomain hd
  let U : Matrix.GeneralLinearGroup (Fin n) S :=
    Matrix.GeneralLinearGroup.mk'' ((algebraMap R S).mapMatrix Xmat)
      (by rw [← RingHom.map_det]; exact IsLocalization.Away.algebraMap_isUnit D)
  let ent : MatrixPairIndices n → S := fun i =>
    (if i.1 then U.inv else U.val) i.2.1 i.2.2
  let φ : MvPolynomial (MatrixPairIndices n) K →+* S := eval₂Hom ((algebraMap R S).comp C) ent
  let ev (g : Matrix.GeneralLinearGroup (Fin n) K) : R →+* K :=
    eval fun p => g.val p.1 p.2
  have evDet (g : Matrix.GeneralLinearGroup (Fin n) K) : ev g D = g.val.det := by
    exact Matrix.eval_det_mvPolynomialX (Fin n) K (fun p => g.val p.1 p.2)
  let extEv (g : Matrix.GeneralLinearGroup (Fin n) K) : S →+* K :=
    IsLocalization.Away.lift D (show IsUnit (ev g D) by
      rw [evDet]
      exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  have hext (g : Matrix.GeneralLinearGroup (Fin n) K) (r : R) :
      extEv g (algebraMap R S r) = ev g r := IsLocalization.Away.lift_eq _ _ _
  have evalU (g : Matrix.GeneralLinearGroup (Fin n) K) :
      Matrix.GeneralLinearGroup.map (extEv g) U = g := by
    apply Units.ext
    exact Matrix.ext fun i j => (hext g (X (i, j))).trans (eval_X _)
  have hcomp (g : Matrix.GeneralLinearGroup (Fin n) K) :
      (extEv g).comp φ = eval (matrixPairEntries g) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change extEv g (φ (C a)) = eval (matrixPairEntries g) (C a)
      rw [show φ (C a) = algebraMap R S (C a) from eval₂Hom_C _ _ _]
      rw [hext, eval_C]
      exact (eval_C (f := matrixPairEntries g) a).symm
    · rintro ⟨b, i, j⟩
      change extEv g (φ (X (b, i, j))) = eval (matrixPairEntries g) (X (b, i, j))
      rw [eval_X]
      simp only [φ, eval₂Hom_X']
      cases b
      · exact congrArg (fun h : Matrix.GeneralLinearGroup (Fin n) K => h.val i j) (evalU g)
      · exact congrArg (fun h : Matrix.GeneralLinearGroup (Fin n) K => h.inv i j) (evalU g)
  suffices hker : vanishingIdeal K (matrixPairLocus
      (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))) = RingHom.ker φ by
    rw [hker]
    exact RingHom.ker_isPrime _
  ext f
  constructor
  · intro hf
    obtain ⟨⟨r, d⟩, heq⟩ := IsLocalization.surj (Submonoid.powers D) (φ f)
    have ha (g : Matrix.GeneralLinearGroup (Fin n) K) : ev g r = 0 := by
      have hz : extEv g (φ f) = 0 :=
        (DFunLike.congr_fun (hcomp g) f).trans (hf _ ⟨⟨g, Subgroup.mem_top _⟩, rfl⟩)
      have he := congrArg (extEv g) heq
      rw [← hext]
      simpa only [map_mul, hz, zero_mul] using he.symm
    have hmul : D * r = 0 := by
      apply MvPolynomial.funext
      intro x
      simp only [map_mul, map_zero]
      by_cases h : eval x D = 0
      · rw [h, zero_mul]
      · let M : Matrix (Fin n) (Fin n) K := fun i j => x (i, j)
        have hdet : M.det ≠ 0 :=
          (Matrix.eval_det_mvPolynomialX (Fin n) K x) ▸ h
        let g := Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet
        have hx : (fun p : Fin n × Fin n => g.val p.1 p.2) = x := by
          funext ⟨i, j⟩
          rfl
        have hr : eval x r = 0 := by simpa only [ev, hx] using ha g
        rw [hr, mul_zero]
    have hr : r = 0 := (mul_eq_zero.mp hmul).resolve_left hd
    have hunit : IsUnit (algebraMap R S (d : R)) := IsLocalization.map_units S d
    change φ f = 0
    obtain ⟨u, hu⟩ := hunit
    rw [hr, map_zero, ← hu] at heq
    have htt := congrArg (fun z : S => z * u.inv) heq
    simpa [mul_assoc] using htt
  · intro hf
    change φ f = 0 at hf
    rintro _ ⟨g, rfl⟩
    change eval (matrixPairEntries g.1) f = 0
    rw [← hcomp g.1]
    change extEv g.1 (φ f) = 0
    rw [hf, map_zero]

/-- An inner Frobenius twist is conjugate to ordinary Frobenius on the
ambient general linear group and on both coordinate representations. -/
theorem exists_basis_change_of_inner_frobenius {K : Type} [Field K] [IsAlgClosed K]
    {n q : ℕ} (hq : 1 < q) (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (j : Matrix.GeneralLinearGroup (Fin n) K) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) K,
      (∀ g : Matrix.GeneralLinearGroup (Fin n) K,
        j * Matrix.GeneralLinearGroup.map F (P * g * P⁻¹) * j⁻¹ =
          P * Matrix.GeneralLinearGroup.map F g * P⁻¹) ∧
      ∀ (dual : Bool) (v : Fin n → K),
        coordinateAction dual j (F ∘ coordinateAction dual P v) =
          coordinateAction dual P (F ∘ v) := by
  let G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) := ⊤
  let : (vanishingIdeal K (matrixPairLocus G)).IsPrime :=
    isPrime_vanishingIdeal_matrixPairLocus_top n
  have hG : IsAlgebraicSubgroup K n G := ⟨∅, fun g => by simp [G]⟩
  let L := lang_surjective_matrix_pair G (matrixPairLocus_isAlgebraic hG)
    hq F hF 1 (fun _ _ => Subgroup.mem_top _)
  obtain ⟨P₀, hP₀⟩ := L (⟨j, Subgroup.mem_top _⟩ : G)
  let P := P₀.1
  have hj : P = j * Matrix.GeneralLinearGroup.map F P := by
    have h := congrArg Subtype.val hP₀
    change P * (1 * Matrix.GeneralLinearGroup.map F P * 1⁻¹)⁻¹ = j at h
    rw [one_mul, inv_one, mul_one] at h
    exact eq_mul_of_mul_inv_eq h
  have hmap (dual : Bool) (v : Fin n → K) :
      F ∘ coordinateAction dual P v =
        coordinateAction dual (Matrix.GeneralLinearGroup.map F P) (F ∘ v) := by
    funext i
    cases dual
    · exact F.map_mulVec P.val v i
    · change F (P.inv.transpose.mulVec v i) =
        ((Matrix.GeneralLinearGroup.map F P).inv.transpose.mulVec (F ∘ v)) i
      exact F.map_mulVec P.inv.transpose v i
  refine ⟨P, ?_, fun dual v => ?_⟩
  · intro g
    rw [map_mul, map_mul, map_inv]
    change j * (Matrix.GeneralLinearGroup.map F P * Matrix.GeneralLinearGroup.map F g *
      (Matrix.GeneralLinearGroup.map F P)⁻¹) * j⁻¹ = _
    calc
      _ = (j * Matrix.GeneralLinearGroup.map F P) * Matrix.GeneralLinearGroup.map F g *
          (j * Matrix.GeneralLinearGroup.map F P)⁻¹ := by group
      _ = _ := by rw [← hj]
  · rw [hmap, ← (coordinateAction_one_mul dual).2, ← hj]

end OMA.KacQuasifree

namespace OMA.KacQuasifree.Lang

open MulAction
open scoped BigOperators

/-- Count fixed incidence pairs over one geometric orbit with a fixed
representative. The stabilizer kernel consists exactly of the elements
selected by the conjugation-invariant predicate. -/
theorem card_fixed_incidence_orbit {H X A : Type*} [Group H] [MulAction H X]
    [Group A] [Fintype A] (F : H →* H) (σ : X → X) (hσ : ∀ h x, σ (h • x) = F h • σ x)
    (x : X) (hx : σ x = x) (U : H → Prop)
    (hU : ∀ g u, U (g * u * g⁻¹) ↔ U u)
    (π : stabilizer H x →* A) (hπ : Function.Surjective π)
    (hπU : ∀ s : stabilizer H x, s ∈ π.ker ↔ U s.1)
    (hker : ∀ n : π.ker, ∃ t : π.ker, (t : H) = F (n : H))
    (hLang : Function.Surjective fun h : H => h * (F h)⁻¹)
    (hLangKer : ∀ (j : stabilizer H x) (a : π.ker), ∃ n : π.ker,
      (n : H) * ((j : H) * F (n : H) * (j : H)⁻¹)⁻¹ = (a : H))
    [Finite {h : H // F h = h}] :
    Nat.card (Σ y : {y : orbit H x // σ y.1 = y.1},
      {u : H // F u = u ∧ U u ∧ u • y.1.1 = y.1.1}) = Nat.card {h : H // F h = h} := by
  let S := stabilizer H x
  have hS : ∀ s ∈ S, F s ∈ S := by
    intro s hs
    change s • x = x at hs
    change F s • x = x
    simpa only [hσ, hx] using congrArg σ hs
  let Q := {q : H ⧸ S // frobCosets S F hS q = q}
  let E := (orbitEquivQuotientStabilizer H x).symm
  have he (q : H ⧸ S) : (E q : X) = q.out • x := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    exact orbitEquivQuotientStabilizer_symm_apply H x q.out
  have heF (q : H ⧸ S) : (E (frobCosets S F hS q) : X) = σ (E q : X) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change (E (QuotientGroup.mk (F g)) : X) = σ (E (QuotientGroup.mk g) : X)
    change F g • x = σ (g • x)
    rw [hσ, hx]
  let equivFixed : Q ≃ {y : orbit H x // σ y.1 = y.1} :=
    E.subtypeEquiv fun q => by
      rw [← heF]
      exact ⟨fun h => congrArg (fun t => (E t : X)) h,
        fun h => E.injective (Subtype.ext h)⟩
  let g (q : Q) := q.1.out
  have hg (q : Q) : ((equivFixed q).1.1 : X) = g q • x := he q.1
  have shift (a b : H) : (a * b * a⁻¹) • (a • x) = a • (b • x) := by
    rw [mul_smul, inv_smul_smul, mul_smul]
  have efiber (q : Q) : fixedConjugateKernel π F (g q) ≃
      {u : H // F u = u ∧ U u ∧ u • (equivFixed q).1.1 = (equivFixed q).1.1} := by
    refine Equiv.ofBijective (fun u => ⟨g q * (u.1 : H) * (g q)⁻¹, u.2,
      (hU _ _).mpr ((hπU u.1).mp u.1.2), ?_⟩) ⟨?_, ?_⟩
    · rw [hg, shift, show (u.1 : H) • x = x from (u.1 : S).2]
    · intro u v huv
      have h := congrArg Subtype.val huv
      exact Subtype.ext (Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h))))
    · rintro ⟨u, huF, huU, hux⟩
      let v := (g q)⁻¹ * u * g q
      have hv : g q * v * (g q)⁻¹ = u := by dsimp [v]; group
      have hvx : v • x = x := by
        rw [hg, ← hv, shift] at hux
        exact smul_left_cancel (g q) hux
      have hvU : U v := (hU _ _).mp (hv.symm ▸ huU)
      let s : S := ⟨v, hvx⟩
      let w : π.ker := ⟨s, (hπU s).mpr hvU⟩
      refine ⟨⟨w, ?_⟩, Subtype.ext hv⟩
      change F (g q * v * (g q)⁻¹) = g q * v * (g q)⁻¹
      rwa [hv]
  rw [← Nat.card_congr (Equiv.sigmaCongr equivFixed efiber)]
  exact (finite_and_card_fixedConjugateKernel S π hπ F hS hker hLang hLangKer).2

end OMA.KacQuasifree.Lang

namespace OMA.KacQuasifree.Lang

open MulAction
open scoped BigOperators

/-- An equivariant Frobenius map descends to geometric orbits. -/
def frobOrbits {H X : Type*} [Group H] [MulAction H X]
    (F : H →* H) (σ : X → X) (hσ : ∀ h x, σ (h • x) = F h • σ x) :
    orbitRel.Quotient H X → orbitRel.Quotient H X :=
  Quotient.map' σ (fun x y h => by
    obtain ⟨g, hg⟩ := orbitRel_apply.mp h
    exact orbitRel_apply.mpr ⟨F g, (hσ g y).symm.trans (congrArg σ hg)⟩)

/-- Each Frobenius-fixed geometric orbit contributes one ambient fixed-group
order to the total incidence count. -/
theorem card_fixed_incidence_eq_card_fixed_orbits_mul {H X : Type*} [Group H] [MulAction H X]
    (F : H →* H) (σ : X → X) (hσ : ∀ h x, σ (h • x) = F h • σ x)
    (hLang : Function.Surjective fun h : H => h * (F h)⁻¹)
    (U : H → Prop) (h1 : U 1)
    [Finite {h : H // F h = h}] [Finite {x : X // σ x = x}]
    (hlocal : ∀ x : X, σ x = x →
      Nat.card (Σ y : {y : orbit H x // σ y.1 = y.1},
        {u : H // F u = u ∧ U u ∧ u • y.1.1 = y.1.1}) = Nat.card {h : H // F h = h}) :
    Finite {o : orbitRel.Quotient H X // frobOrbits F σ hσ o = o} ∧
      Nat.card {p : X × H // σ p.1 = p.1 ∧ F p.2 = p.2 ∧ U p.2 ∧ p.2 • p.1 = p.1} =
        Nat.card {o : orbitRel.Quotient H X // frobOrbits F σ hσ o = o} *
          Nat.card {h : H // F h = h} := by
  classical
  let Ω := {o : orbitRel.Quotient H X // frobOrbits F σ hσ o = o}
  let I := {p : X × H // σ p.1 = p.1 ∧ F p.2 = p.2 ∧ U p.2 ∧ p.2 • p.1 = p.1}
  let φ (p : I) : Ω :=
    ⟨Quotient.mk'' p.1.1, by
      change (Quotient.mk'' (σ p.1.1) : orbitRel.Quotient H X) = Quotient.mk'' p.1.1
      rw [p.2.1]⟩
  let : Finite I := Finite.of_injective
    (fun p : I => ((⟨p.1.1, p.2.1⟩ : {x : X // σ x = x}),
      (⟨p.1.2, p.2.2.1⟩ : {h : H // F h = h}))) (by
      intro p q he
      exact Subtype.ext (Prod.ext
        (congrArg (fun v => v.1.1) he) (congrArg (fun v => v.2.1) he)))
  have choosePoint (o : Ω) : ∃ x : X, x ∈ o.1.orbit ∧ σ x = x := by
    have hσo : σ o.1.out ∈ orbit H o.1.out := by
      have he := o.2
      rw [← Quotient.out_eq' o.1] at he
      change (Quotient.mk'' (σ o.1.out) : orbitRel.Quotient H X) = Quotient.mk'' o.1.out at he
      exact orbitRel_apply.mp (Quotient.eq''.mp he)
    obtain ⟨x, hx, hfix⟩ := exists_fixed_in_orbit F σ hσ hLang o.1.out hσo
    rw [orbitRel.Quotient.orbit_eq_orbit_out o.1 Quotient.out_eq']
    exact ⟨x, hx, hfix⟩
  let : Finite Ω := Finite.of_surjective φ (by
    intro o
    obtain ⟨x, hx, hfix⟩ := choosePoint o
    exact ⟨⟨(x, 1), hfix, map_one F, h1, one_smul _ _⟩,
      Subtype.ext (orbitRel.Quotient.mem_orbit.mp hx)⟩)
  let : Fintype Ω := Fintype.ofFinite Ω
  have fibers (o : Ω) : Nat.card {p : I // φ p = o} = Nat.card {h : H // F h = h} := by
    obtain ⟨x, hx, hfix⟩ := choosePoint o
    have hox : orbit H x = o.1.orbit := by
      rw [← orbitRel.Quotient.orbit_mk, orbitRel.Quotient.mem_orbit.mp hx]
    have e : {p : I // φ p = o} ≃
        (Σ y : {y : orbit H x // σ y.1 = y.1},
          {u : H // F u = u ∧ U u ∧ u • y.1.1 = y.1.1}) := by
      refine Equiv.ofBijective (fun p =>
        ⟨⟨⟨p.1.1.1, ?_⟩, p.1.2.1⟩, ⟨p.1.1.2, p.1.2.2⟩⟩) ?_
      · rw [hox, orbitRel.Quotient.mem_orbit]
        exact congrArg Subtype.val p.2
      · constructor
        · intro p q he
          exact Subtype.ext (Subtype.ext (Prod.ext
            (congrArg (fun v => v.1.1.1) he)
            (congrArg (fun v => v.2.1) he)))
        · rintro ⟨y, u⟩
          have hy : y.1.1 ∈ o.1.orbit := hox ▸ y.1.2
          exact ⟨⟨⟨(y.1.1, u.1), y.2, u.2⟩,
            Subtype.ext (orbitRel.Quotient.mem_orbit.mp hy)⟩, rfl⟩
    exact (Nat.card_congr e).trans (hlocal x hfix)
  refine ⟨inferInstance, ?_⟩
  calc
    Nat.card I = ∑ o : Ω, Nat.card {p : I // φ p = o} := by
      rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv φ)]
    _ = Nat.card Ω * Nat.card {h : H // F h = h} := by
      simp [fibers, Nat.card_eq_fintype_card]

end OMA.KacQuasifree.Lang

namespace OMA.KacQuasifree

open MvPolynomial

/-- The ambient identity component is algebraic and has a prime
vanishing ideal whenever the original matrix group is algebraic. -/
theorem matrixIdentityComponent_matrixPair {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hG : ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
      matrixPairLocus G = zeroLocus K I) :
    (vanishingIdeal K (matrixPairLocus (matrixIdentityComponent G))).IsPrime ∧
      ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
        matrixPairLocus (matrixIdentityComponent G) = zeroLocus K I := by
  obtain ⟨N, _, _, hN, hp, he⟩ := exists_identityComponent_matrixPair G hG
  have heq : matrixIdentityComponent G = N.map G.subtype := by
    ext g
    simp only [mem_matrixIdentityComponent_iff, Subgroup.mem_map, Subgroup.coe_subtype, ← hN]
    rfl
  rw [heq]
  exact ⟨hp, he⟩

theorem matrixIdentityComponent_normal_finite {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    ((matrixIdentityComponent G).subgroupOf G).Normal ∧
      Finite (G ⧸ (matrixIdentityComponent G).subgroupOf G) := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace.NoetherianSpace G := matrixZariski_noetherian G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  have he : (matrixIdentityComponent G).subgroupOf G = matrixIdentityComponentSubgroup G := by
    exact Subgroup.comap_map_eq_self_of_injective G.subtype_injective _
  rw [he]
  obtain ⟨hn, hf, _, _, _⟩ := Classical.choose_spec (exists_identityComponent_normal (G := G))
  exact ⟨hn, hf⟩

/-- Frobenius followed by conjugation is continuous in the Zariski topology. -/
theorem continuous_matrixZariski_twisted_frobenius {K : Type} [Field K] {n q : ℕ}
    (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (j : Matrix.GeneralLinearGroup (Fin n) K)
    (hG : ∀ g ∈ G, j * Matrix.GeneralLinearGroup.map F g * j⁻¹ ∈ G) :
    @Continuous G G (matrixZariski G) (matrixZariski G)
      (fun g => ⟨j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹, hG g.1 g.2⟩) := by
  let B : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) := ⊤
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace B := matrixZariski B
  let inh := matrixZariski_isInducing_inclusion (show G ≤ B from le_top)
  apply inh.continuous_iff.mpr
  let : SeparatelyContinuousMul B := matrixZariski_separatelyContinuousMul B
  let J : B := ⟨j, Subgroup.mem_top _⟩
  let F' : B → B := fun g => ⟨Matrix.GeneralLinearGroup.map F g.1, Subgroup.mem_top _⟩
  have hF' : Continuous F' := continuous_matrixZariski_frobenius F hF B
    (fun _ _ => Subgroup.mem_top _)
  exact (continuous_mul_const J⁻¹).comp ((continuous_const_mul J).comp (hF'.comp inh.continuous))

/-- The identity component inherits stability under a twisted Frobenius. -/
theorem matrixTwistedFrobenius_mem_identityComponent {K : Type} [Field K] {n q : ℕ}
    (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (j : Matrix.GeneralLinearGroup (Fin n) K)
    (hG : ∀ g ∈ G, j * Matrix.GeneralLinearGroup.map F g * j⁻¹ ∈ G)
    {g : Matrix.GeneralLinearGroup (Fin n) K} (hg : g ∈ matrixIdentityComponent G) :
    j * Matrix.GeneralLinearGroup.map F g * j⁻¹ ∈ matrixIdentityComponent G := by
  let : TopologicalSpace G := matrixZariski G
  obtain ⟨g, hgc, rfl⟩ := mem_matrixIdentityComponent_iff.mp hg
  let f : G → G := fun g => ⟨j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹, hG g.1 g.2⟩
  have hf : Continuous f := continuous_matrixZariski_twisted_frobenius F hF G j hG
  have h1 : f 1 = 1 := Subtype.ext (by simp [f])
  refine mem_matrixIdentityComponent_iff.mpr ⟨f g, ?_, rfl⟩
  rw [← h1]
  exact hf.mapsTo_connectedComponent 1 hgc

/-- Twisted Lang surjectivity on the identity component of an algebraic
matrix group preserved by the same twisted Frobenius. -/
theorem lang_surjective_matrixIdentityComponent {K : Type} [Field K] [IsAlgClosed K] {n q : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hG : ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
      matrixPairLocus G = zeroLocus K I)
    (hq : 1 < q) (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (j : Matrix.GeneralLinearGroup (Fin n) K)
    (hJ : ∀ g ∈ G, j * Matrix.GeneralLinearGroup.map F g * j⁻¹ ∈ G)
    (a : matrixIdentityComponent G) :
    ∃ b : matrixIdentityComponent G,
      b.1 * (j * Matrix.GeneralLinearGroup.map F b.1 * j⁻¹)⁻¹ = a.1 := by
  obtain ⟨hp, he⟩ := matrixIdentityComponent_matrixPair G hG
  let : (vanishingIdeal K (matrixPairLocus (matrixIdentityComponent G))).IsPrime := hp
  obtain ⟨b, hb⟩ := lang_surjective_matrix_pair (matrixIdentityComponent G) he hq F hF j
    (fun _ hg => matrixTwistedFrobenius_mem_identityComponent F hF G j hJ hg) a
  exact ⟨b, congrArg Subtype.val hb⟩

end OMA.KacQuasifree

namespace OMA.KacQuasifree

/-- A Frobenius-fixed vector is a vector over the fixed field. -/
def frobeniusFixedVectorEquiv {K : Type*} [Field K] (F : K →+* K) (n : ℕ) :
    {v : Fin n → K // F ∘ v = v} ≃ (Fin n → F.eqLocusField (RingHom.id K)) where
  toFun v i := ⟨v.1 i, congrFun v.2 i⟩
  invFun v := ⟨fun i => (v i : K), funext fun i => (v i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A matrix fixed by Frobenius lifts to a unique invertible matrix over
the fixed field. The inverse has fixed entries as well. -/
def frobeniusFixedGeneralLinearEquiv {K : Type*} [Field K] (F : K →+* K) (n : ℕ) :
    {g : Matrix.GeneralLinearGroup (Fin n) K // Matrix.GeneralLinearGroup.map F g = g} ≃
      Matrix.GeneralLinearGroup (Fin n) (F.eqLocusField (RingHom.id K)) := by
  let E := F.eqLocusField (RingHom.id K)
  let ι : E →+* K := E.subtype
  have hm : Function.Injective (ι.mapMatrix :
      Matrix (Fin n) (Fin n) E →+* Matrix (Fin n) (Fin n) K) := by
    intro a b h
    exact Matrix.ext fun i j => ι.injective (congrArg (fun M => M i j) h)
  let V := {g : Matrix.GeneralLinearGroup (Fin n) K // Matrix.GeneralLinearGroup.map F g = g}
  let a (g : V) : Matrix (Fin n) (Fin n) E := fun i j => ⟨g.1.val i j,
    congrArg (fun v : Matrix.GeneralLinearGroup (Fin n) K => v.val i j) g.2⟩
  let b (g : V) : Matrix (Fin n) (Fin n) E := fun i j => ⟨g.1.inv i j,
    congrArg (fun v : Matrix.GeneralLinearGroup (Fin n) K => v.inv i j) g.2⟩
  have ha (g : V) : ι.mapMatrix (a g) = g.1.val := rfl
  have hb (g : V) : ι.mapMatrix (b g) = g.1.inv := rfl
  let lift (g : V) : Matrix.GeneralLinearGroup (Fin n) E :=
    ⟨a g, b g,
      hm (by rw [map_mul, ha, hb, map_one]; exact g.1.mul_inv),
      hm (by rw [map_mul, ha, hb, map_one]; exact g.1.inv_mul)⟩
  let lower (g : Matrix.GeneralLinearGroup (Fin n) E) :
      {g : Matrix.GeneralLinearGroup (Fin n) K // Matrix.GeneralLinearGroup.map F g = g} :=
    ⟨Matrix.GeneralLinearGroup.map ι g, Units.ext (Matrix.ext fun i j => (g.val i j).2)⟩
  exact ⟨lift, lower, fun _ => Subtype.ext (Units.ext rfl), fun _ => Units.ext rfl⟩

/-- Frobenius-fixed matrices in any subgroup form a finite type. -/
theorem finite_matrixGroup_fixedBy_frobenius {K : Type*} [Field K] {n q : ℕ}
    (F : K →+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Finite {g : G // Matrix.GeneralLinearGroup.map F g.1 = g.1} := by
  let E := F.eqLocusField (RingHom.id K)
  let : Finite E := finite_frobeniusFixedField F hq hF
  let : Finite (Matrix.GeneralLinearGroup (Fin n) E) :=
    Finite.of_injective Units.val Units.val_injective
  let : Finite {g : Matrix.GeneralLinearGroup (Fin n) K // Matrix.GeneralLinearGroup.map F g = g} :=
    Finite.of_equiv _ (frobeniusFixedGeneralLinearEquiv F n).symm
  exact Finite.of_injective
    (fun g => (⟨g.1.1, g.2⟩ :
      {g : Matrix.GeneralLinearGroup (Fin n) K // Matrix.GeneralLinearGroup.map F g = g}))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg
      (fun g : {g : Matrix.GeneralLinearGroup (Fin n) K // Matrix.GeneralLinearGroup.map F g = g} =>
        g.1) h)))

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

private def diagonalCocharacter {K : Type} [Field K] {n : ℕ} (a : Fin n → ℤ) :
    Kˣ →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun t :=
    ⟨Matrix.diagonal (fun i => (t ^ a i : Kˣ).val),
      Matrix.diagonal (fun i => ((t ^ a i : Kˣ)⁻¹).val),
      by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
        exact funext fun i => (t ^ a i : Kˣ).mul_inv,
      by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
        exact funext fun i => (t ^ a i : Kˣ).inv_mul⟩
  map_one' := Units.ext (by
    change Matrix.diagonal (fun i => ((1 : Kˣ) ^ a i).val) = 1
    simp)
  map_mul' t u := Units.ext (by
    change Matrix.diagonal (fun i => ((t * u) ^ a i).val) = _ * _
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => by rw [mul_zpow, Units.val_mul]))

/-- The cocharacters in the quasifree test as group homomorphisms. -/
def matrixCocharacter {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (a : Fin n → ℤ) :
    Kˣ →* Matrix.GeneralLinearGroup (Fin n) K :=
  (MulAut.conj P).toMonoidHom.comp (diagonalCocharacter a)

theorem matrixCocharacter_val {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (a : Fin n → ℤ) (t : Kˣ) :
    (matrixCocharacter P a t).val =
      P.val * Matrix.diagonal (fun i => (t ^ a i : Kˣ).val) * P.inv := rfl

private theorem laurent_eq_zero_of_eval_eq_zero {K : Type} [Field K] [Infinite K]
    (f : LaurentPolynomial K) (h : ∀ t : Kˣ, LaurentPolynomial.eval₂ (RingHom.id K) t f = 0) :
    f = 0 := by
  obtain ⟨m, g, hg⟩ := LaurentPolynomial.exists_T_pow f
  have he (x : K) (hx : x ≠ 0) : g.eval x = 0 := by
    let t := Units.mk0 x hx
    have hh := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) t) hg
    simpa [map_mul, h t, LaurentPolynomial.eval₂_toLaurent, t, Polynomial.eval₂_id] using hh
  have hg0 : Polynomial.X * g = 0 := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero]
    by_cases hx : x = 0
    · rw [hx, zero_mul]
    · rw [he x hx, mul_zero]
  have hzero : g = 0 := (mul_eq_zero.mp hg0).resolve_left Polynomial.X_ne_zero
  rw [hzero, map_zero] at hg
  obtain ⟨u, hu⟩ := LaurentPolynomial.isUnit_T (R := K) (m : ℤ)
  have hh := congrArg (fun x : LaurentPolynomial K => x * u.inv) hg.symm
  change (f * LaurentPolynomial.T (m : ℤ)) * u.inv = 0 * u.inv at hh
  have hui : u.val * u.inv = 1 := u.mul_inv
  rw [← hu, mul_assoc, hui, mul_one, zero_mul] at hh
  exact hh

/-- A curve with Laurent-polynomial coordinates has prime vanishing ideal. -/
theorem isPrime_vanishingIdeal_laurent_curve {K ι : Type} [Field K] [Infinite K]
    (p : ι → LaurentPolynomial K) :
    (vanishingIdeal K (Set.range fun t : Kˣ =>
      fun i => LaurentPolynomial.eval₂ (RingHom.id K) t (p i))).IsPrime := by
  let R := LaurentPolynomial K
  let : IsDomain R :=
    IsLocalization.Away.isDomain R (Polynomial.X_ne_zero (R := K))
  let φ := MvPolynomial.eval₂Hom LaurentPolynomial.C p
  have he (t : Kˣ) : (LaurentPolynomial.eval₂ (RingHom.id K) t).comp φ =
      eval (fun i => LaurentPolynomial.eval₂ (RingHom.id K) t (p i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ, eval₂Hom_C]
    · intro i
      simp [φ, eval₂Hom_X']
  suffices hh : vanishingIdeal K (Set.range fun t : Kˣ =>
      fun i => LaurentPolynomial.eval₂ (RingHom.id K) t (p i)) = RingHom.ker φ by
    rw [hh]
    exact RingHom.ker_isPrime _
  ext f
  change (∀ x ∈ Set.range _, eval x f = 0) ↔ φ f = 0
  constructor
  · intro hf
    apply laurent_eq_zero_of_eval_eq_zero
    intro t
    rw [show LaurentPolynomial.eval₂ (RingHom.id K) t (φ f) = _ from
      DFunLike.congr_fun (he t) f]
    exact hf _ ⟨t, rfl⟩
  · rintro hf _ ⟨t, rfl⟩
    rw [← he t]
    change LaurentPolynomial.eval₂ (RingHom.id K) t (φ f) = 0
    rw [hf, map_zero]

/-- The image of a matrix cocharacter is geometrically irreducible. -/
theorem isIrreducible_matrixCocharacter_range {K : Type} [Field K] [Infinite K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (a : Fin n → ℤ)
    (hG : ∀ t : Kˣ, matrixCocharacter P a t ∈ G) :
    @IsIrreducible G (matrixZariski G) (Set.range fun t : Kˣ =>
      (⟨matrixCocharacter P a t, hG t⟩ : G)) := by
  let : TopologicalSpace G := matrixZariski G
  let γ (t : Kˣ) : G := ⟨matrixCocharacter P a t, hG t⟩
  let M := P.val.map (LaurentPolynomial.C (R := K))
  let Minv := P.inv.map (LaurentPolynomial.C (R := K))
  let A (b : Bool) := M * Matrix.diagonal (fun i => LaurentPolynomial.T
    (if b then -a i else a i)) * Minv
  let f (i : MatrixPairIndices n) := A i.1 i.2.1 i.2.2
  have he (s : Kˣ) : matrixPairEntries (γ s).1 =
      fun i => LaurentPolynomial.eval₂ (RingHom.id K) s (f i) := by
    let ev := LaurentPolynomial.eval₂ (RingHom.id K) s
    have hA (b : Bool) : (A b).map ev = P.val *
        Matrix.diagonal (fun i => (s ^ (if b then -a i else a i) : Kˣ).val) * P.inv := by
      have hM : M.map ev = P.val := Matrix.ext fun i j => LaurentPolynomial.eval₂_C _ _ _
      have hMi : Minv.map ev = P.inv := Matrix.ext fun i j => LaurentPolynomial.eval₂_C _ _ _
      dsimp only [A]
      rw [Matrix.map_mul, Matrix.map_mul, hM, hMi, Matrix.diagonal_map (map_zero ev)]
      have hdiag : (fun i => ev (LaurentPolynomial.T (if b then -a i else a i))) =
          (fun i => (s ^ (if b then -a i else a i) : Kˣ).val) :=
        funext fun i => LaurentPolynomial.eval₂_T (RingHom.id K) s (if b then -a i else a i)
      rw [hdiag]
    funext ⟨b, i, j⟩
    cases b
    · exact congrArg (fun B : Matrix (Fin n) (Fin n) K => B i j) (hA false).symm
    · change ((matrixCocharacter P a s)⁻¹).val i j = ev (A true i j)
      rw [← map_inv, matrixCocharacter_val]
      have hh := congrArg (fun B : Matrix (Fin n) (Fin n) K => B i j) (hA true).symm
      simpa only [if_true, inv_zpow, zpow_neg, Matrix.map_apply] using hh
  change IsIrreducible (Set.range γ)
  exact matrixZariski_irreducible_iff.mpr (by
    rw [← Set.range_comp']
    exact (congrArg Set.range (funext he)).symm ▸ isPrime_vanishingIdeal_laurent_curve f)

end OMA.KacQuasifree

namespace OMA.KacQuasifree

/-- The identity component of the centralizer, viewed as a subgroup of
the normalizer. -/
noncomputable def connectedCentralizerInNormalizer {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (T : Subgroup G) :
    Subgroup (Subgroup.normalizer (T : Set G)) :=
  let C := (Subgroup.centralizer (T : Set G)).map G.subtype
  ((matrixIdentityComponent C).subgroupOf G).subgroupOf (Subgroup.normalizer (T : Set G))

theorem connectedCentralizerInNormalizer_normal {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (T : Subgroup G) :
    (connectedCentralizerInNormalizer T).Normal := by
  let C := Subgroup.centralizer (T : Set G)
  let N := Subgroup.normalizer (T : Set G)
  let H := C.map G.subtype
  have hc : C ≤ N := Subgroup.centralizer_le_normalizer _
  let hn : (C.subgroupOf N).Normal := inferInstance
  refine ⟨fun z hz j => ?_⟩
  have hj : ∀ g ∈ H,
      j.1.1 * Matrix.GeneralLinearGroup.map (RingHom.id K) g * j.1.1⁻¹ ∈ H := by
    rintro _ ⟨g, hg, rfl⟩
    let x : N := ⟨g, hc hg⟩
    have hh := hn.conj_mem x (show x ∈ C.subgroupOf N from hg) j
    refine ⟨(j * x * j⁻¹).1, hh, ?_⟩
    simp only [Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply, map_mul, map_inv,
      Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, x]
  change ((j * z * j⁻¹ : N).1.1) ∈ matrixIdentityComponent H
  have hz' : z.1.1 ∈ matrixIdentityComponent H := hz
  have hh := matrixTwistedFrobenius_mem_identityComponent (q := 1) (RingHom.id K)
    (fun a => by simp) H j.1.1 hj hz'
  simpa only [Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply, Subgroup.coe_mul,
    Subgroup.coe_inv] using hh

/-- The connected centralizer has finite index in the normalizer of a
simultaneously diagonal subgroup. -/
theorem finite_normalizer_quotient_connectedCentralizer_of_diagonal {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (T : Subgroup G)
    (P : Matrix.GeneralLinearGroup (Fin n) K)
    (hT : ∀ t : T, ∀ i j : Fin n, i ≠ j → (P⁻¹ * t.1.1 * P).val i j = 0) :
    Finite (Subgroup.normalizer (T : Set G) ⧸ connectedCentralizerInNormalizer T) := by
  let C := Subgroup.centralizer (T : Set G)
  let N := Subgroup.normalizer (T : Set G)
  let H := C.map G.subtype
  let H₀ := matrixIdentityComponent H
  let D := H₀.subgroupOf G
  have hc : C ≤ N := Subgroup.centralizer_le_normalizer _
  have hd : D ≤ C := by
    intro g hg
    have hh : g.1 ∈ H := matrixIdentityComponent_le H hg
    obtain ⟨x, hx, hxg⟩ := hh
    exact (G.subtype_injective hxg) ▸ hx
  let e := C.equivMapOfInjective G.subtype G.subtype_injective
  let K₀ := H₀.subgroupOf H
  have hk : K₀.FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.mpr (matrixIdentityComponent_normal_finite H).2
  have he : D.subgroupOf C = K₀.comap e.toMonoidHom := by
    ext x
    change x.1.1 ∈ H₀ ↔ (e x).1 ∈ H₀
    rw [Subgroup.coe_equivMapOfInjective_apply]
    rfl
  have hD : D.relIndex C ≠ 0 := by
    change (D.subgroupOf C).index ≠ 0
    rw [he, Subgroup.index_comap_of_surjective _ e.surjective]
    exact hk.index_ne_zero
  have hC : C.relIndex N ≠ 0 := (Subgroup.finiteIndex_iff_finite_quotient.mpr
    (finite_normalizer_quotient_centralizer_of_diagonal T P hT)).index_ne_zero
  apply Subgroup.finiteIndex_iff_finite_quotient.mp
  apply Subgroup.finiteIndex_iff.mpr
  change D.relIndex N ≠ 0
  rw [← Subgroup.relIndex_mul_relIndex D C N hd hc]
  exact mul_ne_zero hD hC

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MulAction

private def smulNormalOrbits {G X : Type*} [Group G] [MulAction G X]
    (N : Subgroup G) [N.Normal] (g : G) : orbitRel.Quotient N X → orbitRel.Quotient N X :=
  Quotient.map' (fun x => g • x) (by
    intro x y h
    obtain ⟨a, ha⟩ := orbitRel_apply.mp h
    have ha' : (a : G) • y = x := ha
    exact orbitRel_apply.mpr ⟨⟨g * (a : G) * g⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› _ a.2 g⟩, by
      change (g * (a : G) * g⁻¹) • (g • y) = g • x
      rw [mul_smul, inv_smul_smul, mul_smul, ha']⟩)

/-- The quotient group acts on the orbits of a normal subgroup. -/
scoped instance quotientGroupNormalOrbitsAction {G X : Type*} [Group G] [MulAction G X]
    (N : Subgroup G) [N.Normal] : MulAction (G ⧸ N) (orbitRel.Quotient N X) where
  smul q z := Quotient.liftOn' q (fun g => smulNormalOrbits N g z) (by
    intro g h hgh
    rw [QuotientGroup.leftRel_apply] at hgh
    induction z using Quotient.inductionOn' with
    | h x =>
      change (Quotient.mk'' (g • x) : orbitRel.Quotient N X) = Quotient.mk'' (h • x)
      apply Quotient.sound'
      have hh := Subgroup.Normal.conj_mem ‹N.Normal› _ (N.inv_mem hgh) h
      have he : h * (g⁻¹ * h)⁻¹ * h⁻¹ = g * h⁻¹ := by group
      refine ⟨⟨g * h⁻¹, he ▸ hh⟩, ?_⟩
      change (g * h⁻¹) • (h • x) = g • x
      rw [mul_smul, inv_smul_smul])
  one_smul z := by
    induction z using Quotient.inductionOn' with
    | h x =>
      change (Quotient.mk'' ((1 : G) • x) : orbitRel.Quotient N X) = Quotient.mk'' x
      rw [one_smul]
  mul_smul q r z := by
    induction q using QuotientGroup.induction_on with | H g =>
    induction r using QuotientGroup.induction_on with | H h =>
    induction z using Quotient.inductionOn' with | h x =>
    change (Quotient.mk'' ((g * h) • x) : orbitRel.Quotient N X) = Quotient.mk'' (g • (h • x))
    rw [mul_smul]

theorem quotientGroup_smul_orbit_mk {G X : Type*} [Group G] [MulAction G X]
    (N : Subgroup G) [N.Normal] (g : G) (x : X) :
    (g : G ⧸ N) • (Quotient.mk'' x : orbitRel.Quotient N X) = Quotient.mk'' (g • x) :=
  rfl

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Group/GroupAction/NormalizerOrbit.lean#L686
/-- Taking quotient-group orbits of normal-subgroup orbits recovers the
ambient group orbit space. -/
def orbitRelQuotientQuotientGroupEquiv {G X : Type*} [Group G] [MulAction G X]
    (N : Subgroup G) [N.Normal] :
    orbitRel.Quotient (G ⧸ N) (orbitRel.Quotient N X) ≃ orbitRel.Quotient G X where
  toFun := Quotient.lift (Quotient.map' id fun _ _ ⟨n, hn⟩ ↦
      ⟨(n : G), by simpa [Subgroup.smul_def] using hn⟩) <| by
    intro a b hab
    induction a using Quotient.inductionOn' with | h x =>
    induction b using Quotient.inductionOn' with | h y =>
    obtain ⟨q, hq⟩ := hab
    induction q using QuotientGroup.induction_on with | H g =>
    change (g : G ⧸ N) • Quotient.mk'' y = Quotient.mk'' x at hq
    rw [quotientGroup_smul_orbit_mk, Quotient.eq'', orbitRel_apply, mem_orbit_iff] at hq
    obtain ⟨n, hn⟩ := hq
    refine Quotient.sound' ⟨(n : G)⁻¹ * g, ?_⟩
    have hn' : (n : G) • x = g • y := hn
    change ((n : G)⁻¹ * g) • y = x
    rw [mul_smul, ← hn', inv_smul_smul]
  invFun := Quotient.lift (fun x : X ↦
      (Quotient.mk'' (Quotient.mk'' x : orbitRel.Quotient N X) :
        orbitRel.Quotient (G ⧸ N) (orbitRel.Quotient N X)))
    fun x y ⟨g, hg⟩ ↦ Quotient.sound' ⟨(g : G ⧸ N), by
      change (g : G ⧸ N) • Quotient.mk'' y = Quotient.mk'' x
      rw [quotientGroup_smul_orbit_mk]
      exact congrArg Quotient.mk'' hg⟩
  left_inv q := Quotient.inductionOn' q fun a ↦ Quotient.inductionOn' a fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open S_mo_289073

theorem isQuasifree_coordinateAction_of_mem {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (dual : Bool)
    {g : Matrix.GeneralLinearGroup (Fin n) K} (hg : g ∈ G) {x : Fin n → K}
    (hx : IsQuasifree G (coordinateAction dual) x) :
    IsQuasifree G (coordinateAction dual) (coordinateAction dual g x) := by
  rintro ⟨P, a, ha, hP⟩
  apply hx
  refine ⟨g⁻¹ * P, a, ha, fun t => ?_⟩
  obtain ⟨h, hh, he, hf⟩ := hP t
  refine ⟨g⁻¹ * h * g, G.mul_mem (G.mul_mem (G.inv_mem hg) hh) hg, ?_, ?_⟩
  · change g.inv * h.val * g.val =
      (g.inv * P.val) * Matrix.diagonal (fun i => (t ^ a i : Kˣ).val) * (P.inv * g.val)
    rw [he]
    noncomm_ring
  · rw [(coordinateAction_one_mul dual).2, (coordinateAction_one_mul dual).2, hf,
      ← (coordinateAction_one_mul dual).2, inv_mul_cancel, (coordinateAction_one_mul dual).1]

/-- The coordinate action restricts to geometrically quasifree points. -/
abbrev quasifreeCoordinateMulAction {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (dual : Bool) :
    MulAction G {x : Fin n → K // IsQuasifree G (coordinateAction dual) x} where
  smul g x := ⟨coordinateAction dual g.1 x.1,
    isQuasifree_coordinateAction_of_mem G dual g.2 x.2⟩
  one_smul x := Subtype.ext ((coordinateAction_one_mul dual).1 x.1)
  mul_smul g h x := Subtype.ext ((coordinateAction_one_mul dual).2 g.1 h.1 x.1)

/-- The set-valued orbit type in the statement is equivalent to the
ordinary quotient by the restricted group action. -/
noncomputable def quasifreeOrbitsEquivOrbitRel {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (dual : Bool) :
    let _ := quasifreeCoordinateMulAction G dual
    MulAction.orbitRel.Quotient G {x : Fin n → K // IsQuasifree G (coordinateAction dual) x} ≃
      quasifreeOrbits G (coordinateAction dual) := by
  let : MulAction G {x : Fin n → K // IsQuasifree G (coordinateAction dual) x} :=
    quasifreeCoordinateMulAction G dual
  let Y := {x : Fin n → K // IsQuasifree G (coordinateAction dual) x}
  let f (x : Y) : quasifreeOrbits G (coordinateAction dual) :=
    ⟨orbitOf G (coordinateAction dual) x.1, ⟨x.1, x.2, rfl⟩⟩
  have hf (x y : Y) : f x = f y ↔ MulAction.orbitRel G Y x y := by
    change f x = f y ↔ ∃ g : G, g • y = x
    rw [show (f x = f y) ↔ (f y = f x) from eq_comm, Subtype.ext_iff, show (f x).1 = orbitOf G (coordinateAction dual) x.1 from rfl,
      show (f y).1 = orbitOf G (coordinateAction dual) y.1 from rfl, orbitOf_eq_iff_mem]
    constructor
    · rintro ⟨g, hg, he⟩
      exact ⟨⟨g, hg⟩, Subtype.ext he⟩
    · rintro ⟨g, hg⟩
      exact ⟨g.1, g.2, congrArg Subtype.val hg⟩
  refine Equiv.ofBijective (Quotient.lift f fun a b h => (hf a b).mpr h) ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn' with | h x =>
    induction b using Quotient.inductionOn' with | h y =>
    intro he
    exact Quotient.sound' ((hf x y).mp he)
  · rintro ⟨O, x, hx, rfl⟩
    exact ⟨Quotient.mk'' ⟨x, hx⟩, rfl⟩

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial
open scoped BigOperators

/-- A tuple of units as a diagonal invertible matrix. -/
def diagonalMatrixUnits {K : Type} [Field K] {n : ℕ} :
    (Fin n → Kˣ) →* Matrix.GeneralLinearGroup (Fin n) K where
  toFun d :=
    ⟨Matrix.diagonal (fun i => (d i).val), Matrix.diagonal (fun i => (d i).inv),
      by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
        exact funext fun i => (d i).mul_inv,
      by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
        exact funext fun i => (d i).inv_mul⟩
  map_one' := Units.ext (by
    change Matrix.diagonal (fun _ => (1 : K)) = 1
    exact Matrix.diagonal_one)
  map_mul' d e := Units.ext (by
    change Matrix.diagonal (fun i => (d i * e i).val) =
      Matrix.diagonal (fun i => (d i).val) * Matrix.diagonal (fun i => (e i).val)
    rw [Matrix.diagonal_mul_diagonal]
    rfl)

/-- The diagonal group in the basis given by the columns of `P`. -/
def matrixDiagonalEmbedding {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) : (Fin n → Kˣ) →*
    Matrix.GeneralLinearGroup (Fin n) K :=
  (MulAut.conj P).toMonoidHom.comp diagonalMatrixUnits

theorem matrixDiagonalEmbedding_val {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (d : Fin n → Kˣ) :
    (matrixDiagonalEmbedding P d).val =
      P.val * Matrix.diagonal (fun i => (d i).val) * P.inv := rfl

theorem matrixDiagonalEmbedding_injective {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) : Function.Injective (matrixDiagonalEmbedding P) := by
  intro d e h
  have he : diagonalMatrixUnits d = diagonalMatrixUnits e := (MulAut.conj P).injective h
  funext i
  have hi := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) K => g.val i i) he
  exact Units.ext (by simpa [diagonalMatrixUnits] using hi)

theorem mem_matrixDiagonalEmbedding_range_iff {K : Type} [Field K] {n : ℕ}
    (P g : Matrix.GeneralLinearGroup (Fin n) K) :
    g ∈ (matrixDiagonalEmbedding P).range ↔
      ∀ i j : Fin n, i ≠ j → (P⁻¹ * g * P).val i j = 0 := by
  constructor
  · rintro ⟨d, rfl⟩
    have hh : P⁻¹ * matrixDiagonalEmbedding P d * P = diagonalMatrixUnits d := by
      change P⁻¹ * (P * diagonalMatrixUnits d * P⁻¹) * P = diagonalMatrixUnits d
      simp only [mul_assoc, inv_mul_cancel, mul_one]
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    intro i j hij
    rw [hh]
    exact Matrix.diagonal_apply_ne _ hij
  · intro h
    let B := P⁻¹ * g * P
    have hB : B.val = Matrix.diagonal (fun i => B.val i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · rw [Matrix.diagonal_apply_ne _ hij, h i j hij]
    have hu : IsUnit (fun i => B.val i i) :=
      Matrix.isUnit_diagonal.mp (hB ▸ B.isUnit)
    let d (i : Fin n) : Kˣ := ((Pi.isUnit_iff.mp hu) i).unit
    have hd : diagonalMatrixUnits d = B := Units.ext (by
      change Matrix.diagonal (fun i => (d i).val) = B.val
      rw [hB]
      exact congrArg Matrix.diagonal (funext fun i => IsUnit.unit_spec ((Pi.isUnit_iff.mp hu) i)))
    refine ⟨d, ?_⟩
    change P * diagonalMatrixUnits d * P⁻¹ = g
    rw [hd]
    simp [B, mul_assoc]

def diagonalCharacter {K : Type} [Field K] {n : ℕ} (a : Fin n → ℤ) :
    (Fin n → Kˣ) →* Kˣ where
  toFun d := ∏ i, d i ^ a i
  map_one' := by simp
  map_mul' d e := by
    change ∏ i, (d i * e i) ^ a i = (∏ i, d i ^ a i) * ∏ i, e i ^ a i
    simp only [mul_zpow, Finset.prod_mul_distrib]

private def diagonalCharacterMap {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (Fin n → Kˣ)) : (Fin n → ℤ) →ₗ[ℤ] Additive (S → Kˣ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a => Additive.ofMul (fun d : S => diagonalCharacter a d.1)
      map_zero' := by
        change (fun d : S => diagonalCharacter 0 d.1) = 1
        ext d
        simp [diagonalCharacter]
      map_add' := by
        intro a b
        change (fun d : S => diagonalCharacter (a + b) d.1) =
          (fun d : S => diagonalCharacter a d.1) * (fun d : S => diagonalCharacter b d.1)
        ext d
        simp [diagonalCharacter, zpow_add, Finset.prod_mul_distrib] }

def diagonalRelations {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (Fin n → Kˣ)) : Submodule ℤ (Fin n → ℤ) :=
  LinearMap.ker (diagonalCharacterMap S)

theorem mem_diagonalRelations_iff {K : Type} [Field K] {n : ℕ}
    {S : Subgroup (Fin n → Kˣ)} (a : Fin n → ℤ) :
    a ∈ diagonalRelations S ↔ ∀ d ∈ S, diagonalCharacter a d = 1 := by
  rw [diagonalRelations, LinearMap.mem_ker]
  change (fun d : S => diagonalCharacter a d.1) = 1 ↔ _
  constructor
  · intro h d hd
    exact congrFun h ⟨d, hd⟩
  · intro h
    funext d
    exact h d.1 d.2

private theorem diagonalCharacter_single {K : Type} [Field K] {n : ℕ}
    (i : Fin n) (a : ℤ) (d : Fin n → Kˣ) : diagonalCharacter (Pi.single i a) d = d i ^ a := by
  change (∏ j, d j ^ ((Pi.single i a : Fin n → ℤ) j)) = d i ^ a
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private def diagonalCharacterAt {K : Type} [Field K] {n : ℕ} (d : Fin n → Kˣ) :
    (Fin n → ℤ) →ₗ[ℤ] Additive Kˣ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a => Additive.ofMul (diagonalCharacter a d)
      map_zero' := by
        change diagonalCharacter 0 d = 1
        simp [diagonalCharacter]
      map_add' := fun a b => by
        change diagonalCharacter (a + b) d = diagonalCharacter a d * diagonalCharacter b d
        simp [diagonalCharacter, zpow_add, Finset.prod_mul_distrib] }

private theorem injective_monoidAlgebra_lift_of_injective_characters
    {K M X : Type*} [Field K] [Monoid M] [Monoid X]
    (χ : M →* (X → K))
    (hχ : ∀ a, ∃ f : X →* K, χ a = f)
    (hi : Function.Injective χ) :
    Function.Injective (MonoidAlgebra.lift K (X → K) M χ) := by
  classical
  choose f hf using hχ
  have hfi : Function.Injective f := by
    intro a b he
    apply hi
    rw [hf a, hf b, he]
  have hlin := (linearIndependent_monoidHom X K).comp f hfi
  have hb (a : M) : (MonoidAlgebra.lift K (X → K) M χ)
      (MonoidAlgebra.basis M K a) = (f a : X → K) := by
    change (MonoidAlgebra.lift K (X → K) M χ) (MonoidAlgebra.single a 1) = _
    rw [MonoidAlgebra.lift_single, one_smul, hf a]
  let b := MonoidAlgebra.basis M K
  have he : (MonoidAlgebra.lift K (X → K) M χ).toLinearMap =
      b.constr K (fun a => (f a : X → K)) := by
    apply b.ext
    intro a
    rw [Module.Basis.constr_basis, AlgHom.toLinearMap_apply]
    exact hb a
  change Function.Injective (MonoidAlgebra.lift K (X → K) M χ).toLinearMap
  rw [he]
  exact b.injective_constr_of_linearIndependent hlin

/-- Closedness in the ambient invertible-matrix locus. -/
def MatrixZariskiClosed {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  @IsClosed _ (matrixZariski (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)))
    (T.subgroupOf ⊤ : Set (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)))

/-- A closed subgroup in diagonal coordinates is determined by the monomial
characters that are trivial on it. -/
theorem mem_matrixDiagonalEmbedding_comap_iff_relations {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K)
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hT : MatrixZariskiClosed T)
    (d : Fin n → Kˣ) :
    matrixDiagonalEmbedding P d ∈ T ↔
      ∀ a ∈ diagonalRelations (T.comap (matrixDiagonalEmbedding P)), diagonalCharacter a d = 1 := by
  let S := T.comap (matrixDiagonalEmbedding P)
  constructor
  · intro hd a ha
    exact (mem_diagonalRelations_iff a).mp ha d hd
  · intro hd
    classical
    let L := diagonalRelations S
    let Q := Multiplicative ((Fin n → ℤ) ⧸ L)
    let q (a : Fin n → ℤ) : Q := Multiplicative.ofAdd (L.mkQ a)
    have hq : Function.Surjective q := Submodule.Quotient.mk_surjective L
    let u : Q →* (S → Kˣ) :=
      (L.liftQ (diagonalCharacterMap S) le_rfl).toAddMonoidHom.toMultiplicative
    have hu : Function.Injective u :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' L _ rfl)
    let χ : Q →* (S → K) :=
      { toFun := fun a t => (u a t).val
        map_one' := funext fun t => by simp [map_one]
        map_mul' := fun a b => funext fun t => by simp [map_mul] }
    have hinj : Function.Injective χ := fun a b h => hu (funext fun t =>
      Units.ext (congrFun h t))
    have hchars (a : Q) : ∃ f : S →* K, χ a = f := by
      obtain ⟨a, rfl⟩ := hq a
      exact ⟨(Units.coeHom K).comp ((diagonalCharacter a).comp S.subtype), rfl⟩
    let R := MonoidAlgebra K Q
    let ψ : R →ₐ[K] (S → K) := MonoidAlgebra.lift K (S → K) Q χ
    have hψ : Function.Injective ψ := injective_monoidAlgebra_lift_of_injective_characters χ hchars hinj
    have hd' : L ≤ LinearMap.ker (diagonalCharacterAt d) := fun a ha => hd a ha
    let θ : Q →* Kˣ := (L.liftQ (diagonalCharacterAt d) hd').toAddMonoidHom.toMultiplicative
    let ψd : R →ₐ[K] K := MonoidAlgebra.lift K K Q ((Units.coeHom K).comp θ)
    let Y (b : Bool) : Matrix (Fin n) (Fin n) R :=
      P.val.map (algebraMap K R) *
        Matrix.diagonal (fun i => MonoidAlgebra.of K Q (q (Pi.single i (if b then -1 else 1)))) *
        P.inv.map (algebraMap K R)
    let φ : MvPolynomial (MatrixPairIndices n) K →ₐ[K] R :=
      aeval (fun bi => Y bi.1 bi.2.1 bi.2.2)
    have eval_phi {e : Fin n → Kˣ} (v : R →ₐ[K] K)
        (hv : ∀ a, v (MonoidAlgebra.of K Q (q a)) = (diagonalCharacter a e).val)
        (p : MvPolynomial (MatrixPairIndices n) K) :
        v (φ p) = eval (matrixPairEntries (matrixDiagonalEmbedding P e)) p := by
      have hh : v.comp φ = aeval (matrixPairEntries (matrixDiagonalEmbedding P e)) := by
        ext ⟨b, i, j⟩
        simp only [AlgHom.comp_apply, φ, aeval_X]
        change (Y b).map v i j = _
        have hy : (Y b).map v =
            P.val * Matrix.diagonal (fun i => ((e i) ^ (if b then (-1 : ℤ) else 1)).val) * P.inv := by
          have hc (A : Matrix (Fin n) (Fin n) K) : (A.map (algebraMap K R)).map v = A :=
            Matrix.ext fun i j => v.commutes _
          dsimp only [Y]
          rw [Matrix.map_mul, Matrix.map_mul, hc, hc, Matrix.diagonal_map (map_zero v)]
          have hdiag : (fun i : Fin n => v (MonoidAlgebra.of K Q
              (q (Pi.single i (if b then -1 else 1))))) =
              fun i => ((e i) ^ (if b then (-1 : ℤ) else 1)).val := by
            funext i
            rw [hv, diagonalCharacter_single]
          rw [hdiag]
        rw [hy]
        cases b
        · simp only [if_false, Bool.false_eq_true, zpow_one]
          rfl
        · change _ = (matrixDiagonalEmbedding P e).inv i j
          change _ = ((matrixDiagonalEmbedding P e)⁻¹).val i j
          rw [← map_inv, matrixDiagonalEmbedding_val]
          simp [zpow_neg, Pi.inv_apply]
      exact DFunLike.congr_fun hh p
    have hψd (a : Fin n → ℤ) :
        ψd (MonoidAlgebra.of K Q (q a)) = (diagonalCharacter a d).val := by
      rw [MonoidAlgebra.lift_of]
      rfl
    have hψt (t : S) (a : Fin n → ℤ) :
        (Pi.evalAlgHom K (fun _ : S => K) t).comp ψ (MonoidAlgebra.of K Q (q a)) =
          (diagonalCharacter a t.1).val := by
      change ψ (MonoidAlgebra.of K Q (q a)) t = _
      rw [MonoidAlgebra.lift_of]
      rfl
    obtain ⟨J, hJ⟩ := matrixZariski_isClosed_iff.mp hT
    let D : (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :=
      ⟨matrixDiagonalEmbedding P d, Subgroup.mem_top _⟩
    have hD : D ∈ T.subgroupOf ⊤ := by
      change D ∈ (T.subgroupOf ⊤ : Set (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)))
      rw [hJ]
      intro p hp
      change eval (matrixPairEntries (matrixDiagonalEmbedding P d)) p = 0
      have hz : ψ (φ p) = 0 := by
        funext t
        let A : (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :=
          ⟨matrixDiagonalEmbedding P t.1, Subgroup.mem_top _⟩
        have hA : A ∈ T.subgroupOf ⊤ := t.2
        have hz' : matrixPairEntries A.1 ∈ zeroLocus K J := (Set.ext_iff.mp hJ A).mp hA
        exact (eval_phi _ (hψt t) p).trans (hz' p hp)
      rw [← eval_phi _ hψd p, hψ (hz.trans (map_zero ψ).symm), map_zero]
    exact hD

/-- A torus in matrix coordinates is a closed irreducible subgroup that
becomes diagonal after a change of basis. -/
structure IsMatrixTorus {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop where
  closed : MatrixZariskiClosed T
  irreducible : @IsIrreducible T (matrixZariski T) Set.univ
  diagonal : ∃ P, T ≤ (matrixDiagonalEmbedding P).range

theorem matrixZariskiClosed_of_isAlgebraic {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hG : S_mo_289073.IsAlgebraicSubgroup K n G) : MatrixZariskiClosed G := by
  obtain ⟨E, hE⟩ := hG
  let f (i : Fin n × Fin n) : MatrixPairIndices n := (false, i)
  apply matrixZariski_isClosed_iff.mpr
  refine ⟨Ideal.span (rename f '' E), ?_⟩
  ext g
  rw [zeroLocus_span]
  change g.1 ∈ G ↔ ∀ p ∈ rename f '' E, eval (matrixPairEntries g.1) p = 0
  rw [hE]
  simp only [Set.forall_mem_image, eval_rename]
  rfl

private noncomputable def matrixConjEntryPolynomial {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (b : Bool) (i j : Fin n) :
    MvPolynomial (MatrixPairIndices n) K :=
  let Xb : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
    fun r s => X (b, r, s)
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
    P.val.map C * Xb * P.inv.map C
  B i j

private theorem eval_matrixConjEntryPolynomial {K : Type} [Field K] {n : ℕ}
    (P g : Matrix.GeneralLinearGroup (Fin n) K) (b : Bool) (i j : Fin n) :
    eval (matrixPairEntries g) (matrixConjEntryPolynomial P b i j) =
      (P.val * (if b then g.inv else g.val) * P.inv) i j := by
  let v := eval (matrixPairEntries g)
  let Xb : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
    fun r s => X (b, r, s)
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
    P.val.map C * Xb * P.inv.map C
  change (B.map v) i j = _
  dsimp only [B]
  have hC (A : Matrix (Fin n) (Fin n) K) : (A.map C).map v = A :=
    Matrix.ext fun r s => eval_C _
  rw [Matrix.map_mul, Matrix.map_mul, hC, hC]
  have hX : Xb.map v = if b then g.inv else g.val := by
    ext r s
    cases b <;> exact eval_X _
  rw [hX]

theorem matrixZariskiClosed_matrixDiagonalEmbedding_range {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) :
    MatrixZariskiClosed (matrixDiagonalEmbedding P).range := by
  apply matrixZariski_isClosed_iff.mpr
  refine ⟨Ideal.span {p | ∃ i j : Fin n, i ≠ j ∧ p = matrixConjEntryPolynomial P⁻¹ false i j}, ?_⟩
  ext g
  rw [zeroLocus_span]
  change g.1 ∈ (matrixDiagonalEmbedding P).range ↔ _
  rw [mem_matrixDiagonalEmbedding_range_iff]
  constructor
  · intro h p hp
    obtain ⟨i, j, hij, rfl⟩ := hp
    exact (eval_matrixConjEntryPolynomial P⁻¹ g.1 false i j).trans (h i j hij)
  · intro h i j hij
    exact (eval_matrixConjEntryPolynomial P⁻¹ g.1 false i j).symm.trans
      (h _ ⟨i, j, hij, rfl⟩)

private theorem matrixDiagonalEmbedding_cancel_conj {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (d : Fin n → Kˣ) :
    P⁻¹ * matrixDiagonalEmbedding P d * P = diagonalMatrixUnits d := by
  change P⁻¹ * (P * diagonalMatrixUnits d * P⁻¹) * P = diagonalMatrixUnits d
  simp [mul_assoc]

private noncomputable def diagonalCharacterPolynomial {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (a : Fin n → ℤ) :
    MvPolynomial (MatrixPairIndices n) K :=
  ∏ i, match a i with
    | .ofNat m => matrixConjEntryPolynomial P⁻¹ false i i ^ m
    | .negSucc m => matrixConjEntryPolynomial P⁻¹ true i i ^ (m + 1)

private theorem eval_diagonalCharacterPolynomial {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (a : Fin n → ℤ) (d : Fin n → Kˣ) :
    eval (matrixPairEntries (matrixDiagonalEmbedding P d)) (diagonalCharacterPolynomial P a) =
      (diagonalCharacter a d).val := by
  have hf (i : Fin n) : eval (matrixPairEntries (matrixDiagonalEmbedding P d))
      (matrixConjEntryPolynomial P⁻¹ false i i) = (d i).val := by
    rw [eval_matrixConjEntryPolynomial]
    change (P⁻¹ * matrixDiagonalEmbedding P d * P).val i i = _
    rw [matrixDiagonalEmbedding_cancel_conj]
    exact Matrix.diagonal_apply_eq _ _
  have ht (i : Fin n) : eval (matrixPairEntries (matrixDiagonalEmbedding P d))
      (matrixConjEntryPolynomial P⁻¹ true i i) = (d i).inv := by
    rw [eval_matrixConjEntryPolynomial]
    change (P⁻¹ * (matrixDiagonalEmbedding P d)⁻¹ * P).val i i = _
    rw [← map_inv, matrixDiagonalEmbedding_cancel_conj]
    exact Matrix.diagonal_apply_eq _ _
  simp only [diagonalCharacterPolynomial, map_prod]
  change (∏ i, eval _ _) = Units.coeHom K (∏ i, d i ^ a i)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases a i with
  | ofNat m => simp only [map_pow, hf, Units.coeHom_apply]
               rfl
  | negSucc m => simp only [map_pow, ht, zpow_negSucc, ← inv_pow, Units.coeHom_apply]
                 rfl

/-- Finite-range regular functions on an irreducible matrix group are constant. -/
private theorem eq_constant_of_finite_polynomial_image {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hT : @IsIrreducible T (matrixZariski T) Set.univ)
    (p : MvPolynomial (MatrixPairIndices n) K) (s : Finset K)
    (hs : ∀ t : T, eval (matrixPairEntries t.1) p ∈ s) :
    ∀ t : T, eval (matrixPairEntries t.1) p = eval (matrixPairEntries (1 : T).1) p := by
  classical
  let I := vanishingIdeal K (matrixPairLocus T)
  have hprime : I.IsPrime := by
    have hh := matrixZariski_irreducible_iff.mp hT
    rwa [Set.image_univ] at hh
  let : I.IsPrime := hprime
  have hprod : ∏ c ∈ s, (p - C c) ∈ I := by
    rintro _ ⟨t, rfl⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (hs t) (by simp)
  obtain ⟨c, _, hc⟩ := (Ideal.IsPrime.prod_mem_iff (p := I)).mp hprod
  have he (t : T) : eval (matrixPairEntries t.1) p = c := by
    have hh := hc (matrixPairEntries t.1) ⟨t, rfl⟩
    simpa [map_sub, sub_eq_zero] using hh
  exact fun t => (he t).trans (he 1).symm

/-- The diagonal character lattice of a torus has torsion-free quotient. -/
theorem diagonalRelations_saturated_of_isMatrixTorus {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hT : IsMatrixTorus T) (P : Matrix.GeneralLinearGroup (Fin n) K)
    (hP : T ≤ (matrixDiagonalEmbedding P).range) (m : ℤ) (hm : m ≠ 0) (a : Fin n → ℤ)
    (ha : m • a ∈ diagonalRelations (T.comap (matrixDiagonalEmbedding P))) :
    a ∈ diagonalRelations (T.comap (matrixDiagonalEmbedding P)) := by
  have hp (d : Fin n → Kˣ) (hd : matrixDiagonalEmbedding P d ∈ T) :
      diagonalCharacter a d ^ m.natAbs = 1 := by
    apply pow_natAbs_eq_one.mpr
    have he := (mem_diagonalRelations_iff _).mp ha d hd
    have hh := (diagonalCharacterAt d).map_smul m a
    change diagonalCharacter (m • a) d = _ at he
    change diagonalCharacter (m • a) d = diagonalCharacter a d ^ m at hh
    exact hh.symm.trans he
  let p := diagonalCharacterPolynomial P a
  let s := Polynomial.nthRootsFinset m.natAbs (1 : K)
  have hs (t : T) : eval (matrixPairEntries t.1) p ∈ s := by
    obtain ⟨d, hd⟩ := hP t.2
    rw [← hd, eval_diagonalCharacterPolynomial]
    exact (Polynomial.mem_nthRootsFinset (Int.natAbs_pos.mpr hm) (1 : K)).mpr
      (by simpa using congrArg Units.val (hp d (hd.symm ▸ t.2)))
  apply (mem_diagonalRelations_iff a).mpr
  intro d hd
  have h := eq_constant_of_finite_polynomial_image hT.irreducible p s hs
    (⟨matrixDiagonalEmbedding P d, hd⟩ : T)
  change eval (matrixPairEntries (matrixDiagonalEmbedding P d)) p =
    eval (matrixPairEntries (1 : Matrix.GeneralLinearGroup (Fin n) K)) p at h
  rw [← (matrixDiagonalEmbedding P).map_one, eval_diagonalCharacterPolynomial,
    eval_diagonalCharacterPolynomial, map_one] at h
  exact Units.ext h

theorem matrixCocharacter_eq_matrixDiagonalEmbedding {K : Type} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (a : Fin n → ℤ) (t : Kˣ) :
    matrixCocharacter P a t = matrixDiagonalEmbedding P (fun i => t ^ a i) :=
  Units.ext (matrixCocharacter_val P a t)

/-- A finite family of cocharacters parametrizes a torus by multiplication. -/
theorem exists_matrixCocharacter_generators_of_isMatrixTorus {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hT : IsMatrixTorus T) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin n) K) (r : ℕ) (a : Fin r → Fin n → ℤ),
      (∀ j t, matrixCocharacter P (a j) t ∈ T) ∧
      ∀ g ∈ T, ∃ t : Fin r → Kˣ,
        g = matrixDiagonalEmbedding P (∏ j, fun i => (t j) ^ a j i) := by
  classical
  obtain ⟨P, hP⟩ := hT.diagonal
  let S := T.comap (matrixDiagonalEmbedding P)
  let L := diagonalRelations S
  let Q := (Fin n → ℤ) ⧸ L
  let : Module.IsTorsionFree ℤ Q := Module.IsTorsionFree.of_smul_eq_zero (by
    intro m x hx
    by_cases hm : m = 0
    · exact Or.inl hm
    · right
      obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective L x
      have hh : L.mkQ (m • e) = 0 := (map_smul L.mkQ m e).trans hx
      exact (Submodule.Quotient.mk_eq_zero L).mpr
        (diagonalRelations_saturated_of_isMatrixTorus hT P hP m hm e
          ((Submodule.Quotient.mk_eq_zero L).mp hh)))
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Q)
  let a (j : Fin r) (i : Fin n) : ℤ := b.repr (L.mkQ (Pi.single i 1)) j
  refine ⟨P, r, a, ?_, ?_⟩
  · intro j t
    rw [matrixCocharacter_eq_matrixDiagonalEmbedding]
    apply (mem_matrixDiagonalEmbedding_comap_iff_relations P T hT.closed _).mpr
    let l : (Fin n → ℤ) →ₗ[ℤ] Additive Kˣ :=
      (LinearMap.toSpanSingleton ℤ _ (Additive.ofMul t)).comp ((b.coord j).comp L.mkQ)
    have hl : diagonalCharacterAt (fun i => t ^ a j i) = l := by
      apply (Pi.basisFun ℤ (Fin n)).ext
      intro i
      rw [Pi.basisFun_apply]
      change Additive.ofMul (diagonalCharacter (Pi.single i 1) (fun i => t ^ a j i)) =
        Additive.ofMul (t ^ a j i)
      rw [diagonalCharacter_single, zpow_one]
    intro e he
    change diagonalCharacterAt (fun i => t ^ a j i) e = 0
    rw [hl]
    have he' : L.mkQ e = 0 := (Submodule.Quotient.mk_eq_zero L).mpr he
    simp [l, he']
  · intro g hg
    obtain ⟨d, rfl⟩ := hP hg
    have hd : L ≤ LinearMap.ker (diagonalCharacterAt d) := fun e he =>
      (mem_diagonalRelations_iff e).mp he d hg
    let l := L.liftQ (diagonalCharacterAt d) hd
    refine ⟨fun j => Additive.toMul (l (b j)), congrArg (matrixDiagonalEmbedding P) ?_⟩
    funext i
    rw [Finset.prod_apply]
    have hs := congrArg l (b.sum_repr (L.mkQ (Pi.single i 1)))
    rw [map_sum] at hs
    simp only [map_smul] at hs
    change (∏ j, Additive.toMul (l (b j)) ^ a j i) = diagonalCharacter (Pi.single i 1) d at hs
    rw [diagonalCharacter_single, zpow_one] at hs
    exact hs.symm

/-- A nontrivial matrix torus contains a nontrivial cocharacter. -/
theorem exists_nontrivial_matrixCocharacter_of_isMatrixTorus {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hT : IsMatrixTorus T) (hne : T ≠ ⊥) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin n) K) (a : Fin n → ℤ),
      a ≠ 0 ∧ ∀ t, matrixCocharacter P a t ∈ T := by
  obtain ⟨P, r, a, ha, hgen⟩ := exists_matrixCocharacter_generators_of_isMatrixTorus hT
  by_contra! h
  have haz (j : Fin r) : a j = 0 := by
    by_contra hj
    obtain ⟨t, ht⟩ := h P (a j) hj
    exact ht (ha j t)
  apply hne
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨t, rfl⟩ := hgen g hg
  have he : (∏ j, (fun i => t j ^ a j i)) = (1 : Fin n → Kˣ) := by
    funext i
    rw [Finset.prod_apply]
    simp [haz]
  rw [he, map_one]
  exact Subgroup.one_mem _

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

/-- The irreducibility condition in the torus definition can be checked in
the ambient matrix group. -/
theorem matrixZariski_irreducible_subgroupOf_top_iff {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    @IsIrreducible _ (matrixZariski (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)))
      (T.subgroupOf ⊤ : Set (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))) ↔
      @IsIrreducible T (matrixZariski T) Set.univ := by
  rw [matrixZariski_irreducible_iff, matrixZariski_irreducible_iff, Set.image_univ]
  have he : (fun g : (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) => matrixPairEntries g.1) ''
      (T.subgroupOf ⊤ : Set (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))) =
      matrixPairLocus T := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g.1, hg⟩, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.1, Subgroup.mem_top _⟩, g.2, rfl⟩
  rw [he]
  rfl

theorem matrixZariski_irreducible_univ_iff {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    @IsIrreducible T (matrixZariski T) Set.univ ↔
      (vanishingIdeal K (matrixPairLocus T)).IsPrime := by
  rw [matrixZariski_irreducible_iff, Set.image_univ]
  rfl

theorem matrixZariski_continuous_inv {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    @Continuous G G (matrixZariski G) (matrixZariski G) Inv.inv := by
  refine continuous_matrixZariski_of_polynomials Inv.inv (fun p => X (!p.1, p.2)) ?_
  rintro g ⟨b, i, j⟩
  rw [eval_X]
  cases b <;> rfl

private noncomputable def matrixSubgroupClosureInTop {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Subgroup (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) := by
  let G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) := ⊤
  let : TopologicalSpace G := matrixZariski G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  let A := S.subgroupOf G
  refine { (A.toSubmonoid.topologicalClosure) with inv_mem' := ?_ }
  intro g hg
  exact map_mem_closure (matrixZariski_continuous_inv G) hg (fun _ hx => A.inv_mem hx)

/-- The matrix Zariski closure of a subgroup, viewed as an ambient subgroup. -/
noncomputable def matrixSubgroupClosure {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  (matrixSubgroupClosureInTop S).map (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)).subtype

theorem matrixSubgroupClosure_subgroupOf_top {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    let G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) := ⊤
    let : TopologicalSpace G := matrixZariski G
    (matrixSubgroupClosure S).subgroupOf G =
      (@closure G (matrixZariski G) (S.subgroupOf G : Set G)) := by
  intro G _
  change (((matrixSubgroupClosureInTop S).map G.subtype).comap G.subtype : Set G) = _
  rw [Subgroup.comap_map_eq_self_of_injective G.subtype_injective]
  rfl

theorem matrixZariskiClosed_matrixSubgroupClosure {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    MatrixZariskiClosed (matrixSubgroupClosure S) := by
  dsimp only [MatrixZariskiClosed]
  rw [matrixSubgroupClosure_subgroupOf_top]
  exact @isClosed_closure _ (matrixZariski (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))) _

theorem le_matrixSubgroupClosure {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : S ≤ matrixSubgroupClosure S := by
  let G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) := ⊤
  let : TopologicalSpace G := matrixZariski G
  intro g hg
  let a : G := ⟨g, Subgroup.mem_top _⟩
  change a ∈ ((matrixSubgroupClosure S).subgroupOf G : Set G)
  rw [matrixSubgroupClosure_subgroupOf_top]
  exact subset_closure (show a ∈ (S.subgroupOf G : Set G) from hg)

theorem matrixSubgroupClosure_le {K : Type} [Field K] {n : ℕ}
    {S T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (h : S ≤ T)
    (hT : MatrixZariskiClosed T) : matrixSubgroupClosure S ≤ T := by
  let G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) := ⊤
  let : TopologicalSpace G := matrixZariski G
  intro g hg
  let a : G := ⟨g, Subgroup.mem_top _⟩
  change a ∈ (T.subgroupOf G : Set G)
  change a ∈ ((matrixSubgroupClosure S).subgroupOf G : Set G) at hg
  rw [matrixSubgroupClosure_subgroupOf_top] at hg
  have hST : (S.subgroupOf G : Set G) ⊆ (T.subgroupOf G : Set G) := fun _ hb => h hb
  exact closure_minimal hST hT hg

/-- The Zariski closure of the image of a matrix cocharacter is a torus. -/
theorem isMatrixTorus_matrixSubgroupClosure_cocharacter_range
    {K : Type} [Field K] [Infinite K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (a : Fin n → ℤ) :
    IsMatrixTorus (matrixSubgroupClosure (matrixCocharacter P a).range) := by
  let G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) := ⊤
  let : TopologicalSpace G := matrixZariski G
  let S := (matrixCocharacter P a).range
  let γ (t : Kˣ) : G := ⟨matrixCocharacter P a t, Subgroup.mem_top _⟩
  refine ⟨matrixZariskiClosed_matrixSubgroupClosure S, ?_, ⟨P, ?_⟩⟩
  · apply (matrixZariski_irreducible_subgroupOf_top_iff _).mp
    rw [matrixSubgroupClosure_subgroupOf_top]
    have he : (S.subgroupOf G : Set G) = Set.range γ := by
      ext g
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨t, Subtype.ext ht⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, rfl⟩
    rw [he]
    exact (isIrreducible_matrixCocharacter_range P a (fun _ => Subgroup.mem_top _)).closure
  · apply matrixSubgroupClosure_le _ (matrixZariskiClosed_matrixDiagonalEmbedding_range P)
    rintro - ⟨t, rfl⟩
    exact ⟨fun i => t ^ a i, (matrixCocharacter_eq_matrixDiagonalEmbedding P a t).symm⟩

theorem matrixCocharacter_range_ne_bot {K : Type} [Field K] [Infinite K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (a : Fin n → ℤ) (ha : a ≠ 0) :
    (matrixCocharacter P a).range ≠ ⊥ := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨t, ht⟩ := exists_zpow_ne_one K hi
  intro h
  have he : matrixCocharacter P a t = 1 := by
    have hm : matrixCocharacter P a t ∈ (matrixCocharacter P a).range := ⟨t, rfl⟩
    exact Subgroup.mem_bot.mp (h ▸ hm)
  rw [matrixCocharacter_eq_matrixDiagonalEmbedding, ← (matrixDiagonalEmbedding P).map_one] at he
  exact ht (congrFun (matrixDiagonalEmbedding_injective P he) i)

/-- The formal quasifree predicate is equivalent to triviality of every torus
in the stabilizer. -/
theorem isQuasifree_iff_all_matrixTori_trivial {K : Type} [Field K] [Infinite K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (dual : Bool) (x : Fin n → K)
    (hG : MatrixZariskiClosed (coordinateStabilizer G dual x)) :
    S_mo_289073.IsQuasifree G (coordinateAction dual) x ↔
      ∀ T ≤ coordinateStabilizer G dual x, IsMatrixTorus T → T = ⊥ := by
  constructor
  · intro h T hT htor
    by_contra hne
    obtain ⟨P, a, ha, hc⟩ := exists_nontrivial_matrixCocharacter_of_isMatrixTorus htor hne
    refine h ⟨P, a, ha, fun t => ?_⟩
    have ht := hT (hc t)
    exact ⟨matrixCocharacter P a t, ht.1, matrixCocharacter_val P a t, ht.2⟩
  · rintro h ⟨P, a, ha, hc⟩
    let S := (matrixCocharacter P a).range
    have hS : S ≤ coordinateStabilizer G dual x := by
      rintro - ⟨t, rfl⟩
      obtain ⟨g, hg, he, hf⟩ := hc t
      have hh : g = matrixCocharacter P a t :=
        Units.ext (he.trans (matrixCocharacter_val P a t).symm)
      exact hh ▸ And.intro hg hf
    have he := h (matrixSubgroupClosure S) (matrixSubgroupClosure_le hS hG)
      (isMatrixTorus_matrixSubgroupClosure_cocharacter_range P a)
    exact matrixCocharacter_range_ne_bot P a ha
      (eq_bot_iff.mpr (he ▸ le_matrixSubgroupClosure S))

/-- A strictly larger matrix subgroup has a strictly smaller vanishing ideal
when the smaller subgroup is closed. -/
theorem matrixPairLocus_vanishingIdeal_lt_of_lt {K : Type} [Field K] {n : ℕ}
    {H J : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hH : MatrixZariskiClosed H)
    (hlt : H < J) :
    vanishingIdeal K (matrixPairLocus J) < vanishingIdeal K (matrixPairLocus H) := by
  apply lt_of_le_not_ge
  · apply vanishingIdeal_anti_mono
    rintro - ⟨g, rfl⟩
    exact ⟨⟨g.1, hlt.le g.2⟩, rfl⟩
  · intro hn
    obtain ⟨I, hI⟩ := matrixZariski_isClosed_iff.mp hH
    apply hlt.not_ge
    intro g hg
    let a : (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :=
      ⟨g, Subgroup.mem_top _⟩
    change a ∈ (H.subgroupOf ⊤ : Set (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)))
    rw [hI]
    intro f hf
    have hh : f ∈ vanishingIdeal K (matrixPairLocus H) := by
      rintro - ⟨b, rfl⟩
      let c : (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :=
        ⟨b.1, Subgroup.mem_top _⟩
      have hb : c ∈ (H.subgroupOf ⊤ : Set (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))) := b.2
      rw [hI] at hb
      exact hb f hf
    exact (hn hh) _ ⟨⟨g, hg⟩, rfl⟩

private def matrixSubgroupPrime {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hT : @IsIrreducible T (matrixZariski T) Set.univ) :
    PrimeSpectrum (MvPolynomial (MatrixPairIndices n) K) :=
  ⟨vanishingIdeal K (matrixPairLocus T), (matrixZariski_irreducible_univ_iff T).mp hT⟩

/-- A natural-valued dimension measure for an irreducible matrix subgroup. -/
noncomputable def matrixSubgroupCoheight {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hT : @IsIrreducible T (matrixZariski T) Set.univ) : ℕ :=
  (Order.coheight (matrixSubgroupPrime T hT)).toNat

private theorem matrixSubgroupPrime_coheight_bound {K : Type} [Field K] {n : ℕ}
    (p : PrimeSpectrum (MvPolynomial (MatrixPairIndices n) K)) :
    Order.coheight p ≤ (Nat.card (MatrixPairIndices n) : ℕ∞) := by
  have hh := Order.coheight_le_krullDim p
  change ((Order.coheight p : ℕ∞) : WithBot ℕ∞) ≤
    ringKrullDim (MvPolynomial (MatrixPairIndices n) K) at hh
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at hh
  exact WithBot.coe_le_coe.mp hh

theorem matrixSubgroupCoheight_le {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hT : @IsIrreducible T (matrixZariski T) Set.univ) :
    matrixSubgroupCoheight T hT ≤ Nat.card (MatrixPairIndices n) :=
  (ENat.toNat_le_toNat (matrixSubgroupPrime_coheight_bound (matrixSubgroupPrime T hT))
    (ENat.natCast_lt_top _).ne).trans_eq (ENat.toNat_natCast _)

theorem matrixSubgroupCoheight_lt_of_lt {K : Type} [Field K] {n : ℕ}
    {H J : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hH : MatrixZariskiClosed H)
    (hH' : @IsIrreducible H (matrixZariski H) Set.univ)
    (hJ' : @IsIrreducible J (matrixZariski J) Set.univ) (hlt : H < J) :
    matrixSubgroupCoheight H hH' < matrixSubgroupCoheight J hJ' := by
  let p := matrixSubgroupPrime H hH'
  let q := matrixSubgroupPrime J hJ'
  have hp : Order.coheight p ≠ ⊤ := ne_of_lt
    ((matrixSubgroupPrime_coheight_bound p).trans_lt (ENat.natCast_lt_top _))
  have hq : Order.coheight q ≠ ⊤ := ne_of_lt
    ((matrixSubgroupPrime_coheight_bound q).trans_lt (ENat.natCast_lt_top _))
  have he : Order.coheight p < Order.coheight q :=
    Order.coheight_strictAnti (show q < p from matrixPairLocus_vanishingIdeal_lt_of_lt hH hlt) hp.lt_top
  change (Order.coheight p).toNat < (Order.coheight q).toNat
  rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat hp, ENat.natCast_toNat hq]
  exact he

/-- Maximality among matrix tori contained in a given subgroup. -/
def IsMatrixMaximalTorus {K : Type} [Field K] {n : ℕ}
    (G T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  T ≤ G ∧ IsMatrixTorus T ∧ ∀ U ≤ G, IsMatrixTorus U → T ≤ U → U = T

/-- Any torus in a matrix subgroup is contained in a maximal torus. -/
theorem exists_matrixMaximalTorus_containing {K : Type} [Field K] {n : ℕ}
    {G S : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hS : IsMatrixTorus S) (hle : S ≤ G) :
    ∃ T, IsMatrixMaximalTorus G T ∧ S ≤ T := by
  let X := {T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) // S ≤ T ∧ T ≤ G ∧ IsMatrixTorus T}
  let d (T : X) := matrixSubgroupCoheight T.1 T.2.2.2.irreducible
  have hfinite : (d '' Set.univ).Finite := (Set.finite_Iic (Nat.card (MatrixPairIndices n))).subset (by
    rintro _ ⟨T, _, rfl⟩
    exact matrixSubgroupCoheight_le T.1 T.2.2.2.irreducible)
  obtain ⟨T, _, hT⟩ := Set.Finite.exists_maximalFor' d Set.univ hfinite
    ⟨⟨S, le_rfl, hle, hS⟩, Set.mem_univ _⟩
  refine ⟨T.1, ⟨T.2.2.1, T.2.2.2, ?_⟩, T.2.1⟩
  intro U hU hUt hTU
  by_contra hne
  let U' : X := ⟨U, T.2.1.trans hTU, hU, hUt⟩
  have hlt : d T < d U' := matrixSubgroupCoheight_lt_of_lt T.2.2.2.closed
    T.2.2.2.irreducible hUt.irreducible (lt_of_le_of_ne hTU (Ne.symm hne))
  exact (not_le_of_gt hlt) (hT (Set.mem_univ U') hlt.le)

theorem isMatrixTorus_bot {K : Type} [Field K] {n : ℕ} :
    IsMatrixTorus (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) := by
  refine ⟨?_, ?_, ⟨1, bot_le⟩⟩
  · apply matrixZariskiClosed_of_isAlgebraic
    refine ⟨Set.range (fun p : Fin n × Fin n => X p - C ((1 : Matrix (Fin n) (Fin n) K) p.1 p.2)), ?_⟩
    intro g
    simp only [Subgroup.mem_bot, Set.forall_mem_range, map_sub, eval_X, eval_C, sub_eq_zero]
    exact ⟨fun h p => by simp [h], fun h => Units.ext (Matrix.ext fun i j => h (i,j))⟩
  · let T := (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    let : TopologicalSpace T := matrixZariski T
    have he : (Set.univ : Set T) = {1} := by
      ext g
      simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
      exact Subtype.ext (Subgroup.mem_bot.mp g.2)
    rw [he]
    exact isIrreducible_singleton

theorem exists_matrixMaximalTorus {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    ∃ T, IsMatrixMaximalTorus G T := by
  obtain ⟨T, hT, _⟩ := exists_matrixMaximalTorus_containing isMatrixTorus_bot (bot_le (a := G))
  exact ⟨T, hT⟩

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial
open scoped Pointwise

/-- A finite-order matrix of order prime to the characteristic is semisimple. -/
theorem isSemisimple_mulVecLin_of_primeToOrder {K : Type} [Field K] {p n : ℕ} [CharP K p]
    (g : Matrix.GeneralLinearGroup (Fin n) K) (h : p.Coprime (orderOf g)) (hp : p.Prime) :
    Module.End.IsSemisimple (g.val.mulVecLin : Module.End K (Fin n → K)) := by
  have hd : ¬ p ∣ orderOf g := (hp.coprime_iff_not_dvd).mp h
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C' p (orderOf g) (1 : K) hd one_ne_zero).squarefree
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  have he := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) K => g.val) (pow_orderOf_eq_one g)
  have hm : (g.val : Matrix (Fin n) (Fin n) K) ^ orderOf g = 1 := he
  let e := Matrix.toLinAlgEquiv' (n := Fin n) (R := K)
  change e g.val ^ orderOf g - 1 = 0
  rw [← map_pow e, hm, map_one, sub_self]

/-- A pairwise commuting family of semisimple matrices can be diagonalized
in one basis over an algebraically closed field. -/
theorem exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute
    {K I : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (g : I → Matrix.GeneralLinearGroup (Fin n) K)
    (hss : ∀ i, Module.End.IsSemisimple ((g i).val.mulVecLin : Module.End K (Fin n → K)))
    (hc : ∀ i j, Commute (g i) (g j)) :
    ∃ P, ∀ i, g i ∈ (matrixDiagonalEmbedding P).range := by
  classical
  let f (i : I) : Module.End K (Fin n → K) := (g i).val.mulVecLin
  have hcomm : Pairwise fun i j => Commute (f i) (f j) := by
    intro i j _
    show (g i).val.mulVecLin ∘ₗ (g j).val.mulVecLin =
      (g j).val.mulVecLin ∘ₗ (g i).val.mulVecLin
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
    exact congrArg Matrix.mulVecLin (congrArg Units.val (hc i j).eq)
  have heq (i : I) (a : K) : (f i).maxGenEigenspace a = (f i).eigenspace a :=
    (hss i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace a
  have htop : (⨆ a : I → K, ⨅ i, (f i).eigenspace (a i)) = ⊤ := by
    have hh := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      f hcomm (fun i => Module.End.iSup_maxGenEigenspace_eq_top (f i))
    have hfun (a : I → K) : (fun i => (f i).maxGenEigenspace (a i)) =
      (fun i => (f i).eigenspace (a i)) := funext fun i => heq i (a i)
    simp_rw [hfun] at hh
    exact hh
  let S : Set (Fin n → K) := ⋃ a : I → K, ((⨅ i, (f i).eigenspace (a i)) : Submodule K (Fin n → K))
  have hS : Submodule.span K S = ⊤ := by
    rw [Submodule.span_iUnion]
    simpa only [Submodule.span_eq] using htop
  -- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/Diagonalizable/SimultaneousSimilarity.lean#L480
  obtain ⟨t, htS, htCard, htSpan, htLin⟩ := Submodule.exists_finset_span_eq_linearIndepOn K S
  rw [hS] at htCard htSpan
  have hcard : Fintype.card t = Fintype.card (Fin n) := by
    rw [Fintype.card_coe, htCard, finrank_top, Module.finrank_pi]
  let e : Fin n ≃ t := (Fintype.equivOfCardEq hcard).symm
  let v (j : Fin n) : Fin n → K := e j
  have hv : LinearIndependent K v := htLin.comp e e.injective
  have hvS : Set.range v = (t : Set (Fin n → K)) := by
    ext x
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp [v]⟩⟩
  let b := Module.Basis.mk hv (by rw [hvS, htSpan])
  let b₀ := Pi.basisFun K (Fin n)
  let P : Matrix.GeneralLinearGroup (Fin n) K :=
    ⟨b₀.toMatrix b, b.toMatrix b₀, b₀.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip b₀⟩
  refine ⟨P, fun i => (mem_matrixDiagonalEmbedding_range_iff P (g i)).mpr ?_⟩
  intro j k hjk
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (htS (e k).2)
  have hek : (f i) (b k) = a i • b k := by
    simpa [b, v] using Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp ha i)
  have hcol : ∀ (u : Fin n), P.val.mulVec (Pi.single u 1) = b u := by
    intro u
    ext l
    rw [Matrix.mulVec_single_one]
    simp [P, b₀, Module.Basis.toMatrix_apply]
  have htest : (P⁻¹ * g i * P).val.mulVec (Pi.single k 1) = a i • Pi.single k 1 := by
    change (P.inv * (g i).val * P.val).mulVec _ = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol]
    change P.inv.mulVec (f i (b k)) = _
    rw [hek, Matrix.mulVec_smul, ← hcol, Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec]
  have hh := congrFun htest j
  rw [Matrix.mulVec_single_one] at hh
  simpa [Pi.single_eq_of_ne hjk] using hh

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/LinearAlgebra/Eigenspace/Semisimple.lean#L58
open Module Polynomial in
private theorem isSemisimple_of_iSup_eigenspace_eq_top {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] {f : End K V}
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) : f.IsSemisimple := by
  have hinv (μ : K) : f.eigenspace μ ∈ (Algebra.lsmul K K V f).invtSubmodule :=
    f.eigenspace_mem_invtSubmodule μ
  set e := AEval.mapSubmodule K V f
  have hss (μ : K) : IsSemisimpleModule K[X] (e ⟨f.eigenspace μ, hinv μ⟩) := by
    refine (AEval.restrict_equiv_mapSubmodule f _ (hinv μ)).isSemisimpleModule_iff.mp ?_
    have : End.IsSemisimple (f.restrict (f.mem_invtSubmodule_iff_forall_mem_of_mem.mp
        (f.eigenspace_mem_invtSubmodule μ))) := by
      rw [End.restrict_eigenspace, ← Module.algebraMap_end_eq_smul_id,
        ← End.isSemisimple_sub_algebraMap_iff (μ := μ), sub_self]
      exact End.isSemisimple_zero
    exact this
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' hss ?_
  rw [eq_top_iff, ← e.map_top, ← e.le_symm_apply, ← Subtype.coe_le_coe]
  exact hf.ge.trans <| iSup_le fun μ => Subtype.coe_le_coe.2 <| e.le_symm_apply.2 <|
    le_iSup (fun μ => e ⟨_, hinv μ⟩) μ

/-- A matrix which is diagonal in some basis acts semisimply. -/
theorem isSemisimple_of_mem_matrixDiagonalEmbedding {K : Type} [Field K] {n : ℕ}
    (P g : Matrix.GeneralLinearGroup (Fin n) K) (hg : g ∈ (matrixDiagonalEmbedding P).range) :
    Module.End.IsSemisimple (g.val.mulVecLin : Module.End K (Fin n → K)) := by
  obtain ⟨d, rfl⟩ := hg
  apply isSemisimple_of_iSup_eigenspace_eq_top
  let f : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofLinearMap P.val.mulVecLin P.inv.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, P.val_inv, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, P.inv_val, Matrix.mulVecLin_one])
  let b := (Pi.basisFun K (Fin n)).map f
  apply (Submodule.eq_top_iff_forall_basis_mem b).mpr
  intro i
  apply Submodule.mem_iSup_of_mem (d i).val
  apply Module.End.mem_eigenspace_iff.mpr
  rw [matrixDiagonalEmbedding_val]
  have hb : b i = P.val.mulVec (Pi.single i 1) := by
    simp [b, f, Pi.basisFun_apply]
  rw [hb]
  change (P.val * Matrix.diagonal (fun j => (d j).val) * P.inv).mulVec
    (P.val.mulVec (Pi.single i 1)) = (d i).val • P.val.mulVec (Pi.single i 1)
  have hp : P.inv.mulVec (P.val.mulVec (Pi.single i 1)) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  ext j
  by_cases h : j = i
  · subst j
    simp [Matrix.mulVec_diagonal]
  · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne h]

private theorem isIrreducible_set_mul {M : Type*} [TopologicalSpace M] [Monoid M]
    [SeparatelyContinuousMul M] {A B : Set M} (hA : IsIrreducible A) (hB : IsIrreducible B) :
    IsIrreducible (A * B) := by
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨b, hb⟩ := hB.nonempty
  refine ⟨⟨a * b, ⟨a, ha, b, hb, rfl⟩⟩, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro C D hC hD hcov
  let E (Z : Set M) := ⋂ b ∈ B, (fun a : M => a * b) ⁻¹' Z
  have hE (Z : Set M) (hZ : IsClosed Z) : IsClosed (E Z) := by
    exact isClosed_iInter fun b => isClosed_iInter fun _ => hZ.preimage (continuous_mul_const b)
  have hc : A ⊆ E C ∪ E D := by
    intro x hx
    have hu : B ⊆ (fun b => x * b) ⁻¹' C ∪ (fun b => x * b) ⁻¹' D := by
      intro y hy
      exact hcov (show x * y ∈ A * B from ⟨x, hx, y, hy, rfl⟩)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hB.isPreirreducible
      _ _ (hC.preimage (continuous_const_mul x)) (hD.preimage (continuous_const_mul x)) hu with h | h
    · exact Or.inl (Set.mem_iInter₂.mpr h)
    · exact Or.inr (Set.mem_iInter₂.mpr h)
  have he (Z : Set M) (hZ : A ⊆ E Z) : A * B ⊆ Z := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact Set.mem_iInter₂.mp (hZ hx) y hy
  exact (isPreirreducible_iff_isClosed_union_isClosed.mp hA.isPreirreducible
      _ _ (hE C hC) (hE D hD) hc).imp (he C) (he D)

private theorem commute_of_same_matrixDiagonalEmbedding {K : Type} [Field K] {n : ℕ}
    {P g h : Matrix.GeneralLinearGroup (Fin n) K}
    (hg : g ∈ (matrixDiagonalEmbedding P).range) (hh : h ∈ (matrixDiagonalEmbedding P).range) :
    Commute g h := by
  obtain ⟨d, rfl⟩ := hg
  obtain ⟨e, rfl⟩ := hh
  exact (Commute.all d e).map (matrixDiagonalEmbedding P)

/-- The closure of the product of two commuting tori is a torus. -/
theorem isMatrixTorus_matrixSubgroupClosure_sup {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {S T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hS : IsMatrixTorus S) (hT : IsMatrixTorus T) (hST : ∀ s ∈ S, ∀ t ∈ T, Commute s t) :
    IsMatrixTorus (matrixSubgroupClosure (S ⊔ T)) := by
  let G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) := ⊤
  let : TopologicalSpace G := matrixZariski G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  refine ⟨matrixZariskiClosed_matrixSubgroupClosure _, ?_, ?_⟩
  · apply (matrixZariski_irreducible_subgroupOf_top_iff _).mp
    rw [matrixSubgroupClosure_subgroupOf_top]
    have hn : S ≤ Subgroup.normalizer (T : Set (Matrix.GeneralLinearGroup (Fin n) K)) := by
      apply Subgroup.le_normalizer_iff.mpr
      intro s hs t ht
      rwa [(hST s hs t ht).eq, mul_assoc, mul_inv_cancel, mul_one]
    have he : (((S ⊔ T).subgroupOf G) : Set G) =
        (S.subgroupOf G : Set G) * (T.subgroupOf G : Set G) := by
      ext g
      change g.1 ∈ ((S ⊔ T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Set _) ↔ _
      rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hn]
      constructor
      · rintro ⟨s, hs, t, ht, hg⟩
        exact ⟨⟨s, Subgroup.mem_top _⟩, hs, ⟨t, Subgroup.mem_top _⟩, ht, Subtype.ext hg⟩
      · rintro ⟨s, hs, t, ht, hg⟩
        exact ⟨s.1, hs, t.1, ht, congrArg Subtype.val hg⟩
    rw [he]
    exact (isIrreducible_set_mul ((matrixZariski_irreducible_subgroupOf_top_iff S).mpr hS.irreducible)
      ((matrixZariski_irreducible_subgroupOf_top_iff T).mpr hT.irreducible)).closure
  · obtain ⟨P, hP⟩ := hS.diagonal
    obtain ⟨Q, hQ⟩ := hT.diagonal
    let g : S ⊕ T → Matrix.GeneralLinearGroup (Fin n) K := Sum.elim Subtype.val Subtype.val
    have hss (i : S ⊕ T) : Module.End.IsSemisimple ((g i).val.mulVecLin :
        Module.End K (Fin n → K)) := by
      cases i with
      | inl s => exact isSemisimple_of_mem_matrixDiagonalEmbedding P s.1 (hP s.2)
      | inr t => exact isSemisimple_of_mem_matrixDiagonalEmbedding Q t.1 (hQ t.2)
    have hc (i j : S ⊕ T) : Commute (g i) (g j) := by
      rcases i with s | t <;> rcases j with s' | t'
      · exact commute_of_same_matrixDiagonalEmbedding (hP s.2) (hP s'.2)
      · exact hST s.1 s.2 t'.1 t'.2
      · exact (hST s'.1 s'.2 t.1 t.2).symm
      · exact commute_of_same_matrixDiagonalEmbedding (hQ t.2) (hQ t'.2)
    obtain ⟨R, hR⟩ := exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute g hss hc
    exact ⟨R, matrixSubgroupClosure_le
      (sup_le (fun s hs => hR (Sum.inl ⟨s, hs⟩)) (fun t ht => hR (Sum.inr ⟨t, ht⟩)))
      (matrixZariskiClosed_matrixDiagonalEmbedding_range R)⟩

/-- Every central torus in a closed group is contained in every maximal torus. -/
theorem le_matrixMaximalTorus_of_central {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {G S T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hG : MatrixZariskiClosed G) (hS : IsMatrixTorus S) (hSG : S ≤ G)
    (hT : IsMatrixMaximalTorus G T) (hcent : ∀ s ∈ S, ∀ g ∈ G, Commute s g) : S ≤ T := by
  have hcl := matrixSubgroupClosure_le (sup_le hSG hT.1) hG
  have htor := isMatrixTorus_matrixSubgroupClosure_sup hS hT.2.1
    (fun s hs t ht => hcent s hs t (hT.1 ht))
  have hs : S ≤ matrixSubgroupClosure (S ⊔ T) := le_sup_left.trans (le_matrixSubgroupClosure _)
  have ht : T ≤ matrixSubgroupClosure (S ⊔ T) := le_sup_right.trans (le_matrixSubgroupClosure _)
  rw [hT.2.2 _ hcl htor ht] at hs
  exact hs

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

theorem matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    MatrixZariskiClosed G ↔
      ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K), matrixPairLocus G = zeroLocus K I := by
  let A : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) := ⊤
  change @IsClosed A (matrixZariski A) (G.subgroupOf A : Set A) ↔ _
  rw [matrixZariski_isClosed_iff]
  obtain ⟨J, hJ⟩ := matrixPairLocus_isAlgebraic
    (show S_mo_289073.IsAlgebraicSubgroup K n A from ⟨∅, fun g => by simp [A]⟩)
  constructor
  · rintro ⟨I, hI⟩
    refine ⟨I ⊔ J, ?_⟩
    ext x
    have hz : x ∈ zeroLocus K (I ⊔ J) ↔ x ∈ zeroLocus K I ∧ x ∈ zeroLocus K J := by
      constructor
      · intro hx
        have hIle : I ≤ I ⊔ J := le_sup_left
        have hJle : J ≤ I ⊔ J := le_sup_right
        exact ⟨fun f hf => hx f (hIle hf), fun f hf => hx f (hJle hf)⟩
      · rintro ⟨hi, hj⟩ f hf
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
        rw [map_add, hi a ha, hj b hb, add_zero]
    rw [hz, ← hJ]
    constructor
    · rintro ⟨g, rfl⟩
      let a : A := ⟨g.1, Subgroup.mem_top _⟩
      have ha : a ∈ (G.subgroupOf A : Set A) := g.2
      rw [hI] at ha
      exact ⟨ha, ⟨a, rfl⟩⟩
    · rintro ⟨ha, a, rfl⟩
      have hA : a ∈ (G.subgroupOf A : Set A) := (Set.ext_iff.mp hI a).mpr ha
      exact ⟨⟨a.1, hA⟩, rfl⟩
  · rintro ⟨I, hI⟩
    refine ⟨I, ?_⟩
    ext a
    rw [← hI]
    constructor
    · intro ha
      exact ⟨⟨a.1, ha⟩, rfl⟩
    · rintro ⟨g, hg⟩
      have he : g.1 = a.1 := Units.ext (Matrix.ext fun i j => congrFun hg (false, i, j))
      change a.1 ∈ G
      rw [← he]
      exact g.2

theorem matrixZariskiClosed_inf {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hG : MatrixZariskiClosed G) (hH : MatrixZariskiClosed H) :
    MatrixZariskiClosed (G ⊓ H) := by
  let A : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) := ⊤
  let : TopologicalSpace A := matrixZariski A
  exact IsClosed.inter hG hH

theorem matrixZariskiClosed_centralizer {K : Type} [Field K] {n : ℕ}
    (A : Set (Matrix.GeneralLinearGroup (Fin n) K)) :
    MatrixZariskiClosed (Subgroup.centralizer A) := by
  have hd : HasEquationsOfDegree (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) 1 :=
    ⟨∅, by simp, by simp⟩
  obtain ⟨S, _, hS⟩ := hasEquationsOfDegree_inf_centralizer hd le_rfl A
  apply matrixZariskiClosed_of_isAlgebraic
  refine ⟨(S : Set _), fun g => ?_⟩
  rw [← top_inf_eq (Subgroup.centralizer A), hS]
  rfl

theorem matrixZariskiClosed_irreducible_matrixIdentityComponent {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hG : MatrixZariskiClosed G) :
    MatrixZariskiClosed (matrixIdentityComponent G) ∧
      @IsIrreducible _ (matrixZariski (matrixIdentityComponent G)) Set.univ := by
  obtain ⟨hp, hc⟩ := matrixIdentityComponent_matrixPair G
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic G).mp hG)
  exact ⟨(matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic _).mpr hc,
    (matrixZariski_irreducible_univ_iff _).mpr hp⟩

theorem le_matrixIdentityComponent_of_irreducible {K : Type} [Field K] {n : ℕ}
    {G T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hT : T ≤ G)
    (hi : @IsIrreducible T (matrixZariski T) Set.univ) : T ≤ matrixIdentityComponent G := by
  let : TopologicalSpace T := matrixZariski T
  let : TopologicalSpace G := matrixZariski G
  let f := Subgroup.inclusion hT
  have hf : Continuous f := (matrixZariski_isInducing_inclusion hT).continuous
  have hr : IsIrreducible (Set.range f) := by
    rw [← Set.image_univ]
    exact hi.image f hf.continuousOn
  intro g hg
  refine mem_matrixIdentityComponent_iff.mpr ⟨f ⟨g, hg⟩, ?_, rfl⟩
  exact hr.isConnected.subset_connectedComponent ⟨1, map_one f⟩ ⟨⟨g, hg⟩, rfl⟩

theorem eq_matrixIdentityComponent_of_irreducible {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hG : @IsIrreducible G (matrixZariski G) Set.univ) :
    matrixIdentityComponent G = G :=
  (matrixIdentityComponent_le G).antisymm (le_matrixIdentityComponent_of_irreducible le_rfl hG)

theorem isMatrixTorus_commute {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hT : IsMatrixTorus T)
    {g h : Matrix.GeneralLinearGroup (Fin n) K} (hg : g ∈ T) (hh : h ∈ T) : Commute g h := by
  obtain ⟨P, hP⟩ := hT.diagonal
  obtain ⟨a, rfl⟩ := hP hg
  obtain ⟨b, rfl⟩ := hP hh
  exact (Commute.all a b).map (matrixDiagonalEmbedding P)

/-- A maximal torus is the unique maximal torus of its connected centralizer. -/
theorem isMatrixMaximalTorus_connectedCentralizer_iff {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {G T U : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hG : MatrixZariskiClosed G)
    (hT : IsMatrixMaximalTorus G T) :
    IsMatrixMaximalTorus (matrixIdentityComponent (G ⊓ Subgroup.centralizer (T : Set _))) U
      ↔ U = T := by
  let A := Matrix.GeneralLinearGroup (Fin n) K
  let C : Subgroup A := G ⊓ Subgroup.centralizer (T : Set A)
  let D : Subgroup A := matrixIdentityComponent C
  change IsMatrixMaximalTorus D U ↔ U = T
  have hDC : D ≤ C := matrixIdentityComponent_le C
  have hCG : C ≤ G := inf_le_left
  have hCC : C ≤ Subgroup.centralizer (T : Set A) := inf_le_right
  have hTC : T ≤ C := le_inf hT.1 (fun _t ht =>
    Subgroup.mem_centralizer_iff.mpr fun _s hs => (isMatrixTorus_commute hT.2.1 hs ht).eq)
  have hTD : T ≤ D := le_matrixIdentityComponent_of_irreducible hTC hT.2.1.irreducible
  have hC : MatrixZariskiClosed C := matrixZariskiClosed_inf hG (matrixZariskiClosed_centralizer _)
  have hD : MatrixZariskiClosed D := (matrixZariskiClosed_irreducible_matrixIdentityComponent hC).1
  constructor
  · intro hU
    have hcent : ∀ s ∈ T, ∀ g ∈ D, Commute s g := fun s hs g hg =>
      Subgroup.mem_centralizer_iff.mp (hCC (hDC hg)) s hs
    have hTU : T ≤ U := le_matrixMaximalTorus_of_central hD hT.2.1 hTD hU hcent
    exact hT.2.2 U (hU.1.trans (hDC.trans hCG)) hU.2.1 hTU
  · rintro rfl
    exact ⟨hTD, hT.2.1, fun V hV hV' hTV =>
      hT.2.2 V (hV.trans (hDC.trans hCG)) hV' hTV⟩

private theorem torus_le_connectedCentralizer_of_mem {K : Type} [Field K] {n : ℕ}
    {G T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hT : IsMatrixTorus T) (hTG : T ≤ G)
    {g : Matrix.GeneralLinearGroup (Fin n) K} (hg : g ∈ T) :
    T ≤ matrixIdentityComponent (G ⊓ Subgroup.centralizer ({g} : Set _)) := by
  apply le_matrixIdentityComponent_of_irreducible _ hT.irreducible
  refine le_inf hTG fun t ht => Subgroup.mem_centralizer_iff.mpr ?_
  rintro a (rfl : a = g)
  exact (isMatrixTorus_commute hT hg ht).eq

/-- Assuming conjugacy in the connected centralizer, the maximal tori there
are exactly the maximal tori of the original group that contain the element. -/
theorem isMatrixMaximalTorus_connectedCentralizer_singleton_iff
    {K : Type} [Field K] {n : ℕ} {G T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (g : Matrix.GeneralLinearGroup (Fin n) K)
    (hcover : ∃ U ≤ G, IsMatrixTorus U ∧ g ∈ U)
    (hconj : ∀ U V : Subgroup (Matrix.GeneralLinearGroup (Fin n) K),
      IsMatrixMaximalTorus (matrixIdentityComponent (G ⊓ Subgroup.centralizer ({g} : Set _))) U →
      IsMatrixMaximalTorus (matrixIdentityComponent (G ⊓ Subgroup.centralizer ({g} : Set _))) V →
      ∃ c ∈ matrixIdentityComponent (G ⊓ Subgroup.centralizer ({g} : Set _)),
        U.map (MulAut.conj c).toMonoidHom = V) :
    IsMatrixMaximalTorus (matrixIdentityComponent (G ⊓ Subgroup.centralizer ({g} : Set _))) T ↔
      IsMatrixMaximalTorus G T ∧ g ∈ T := by
  let C := G ⊓ Subgroup.centralizer ({g} : Set (Matrix.GeneralLinearGroup (Fin n) K))
  let D := matrixIdentityComponent C
  have hDC : D ≤ C := matrixIdentityComponent_le C
  have hDG : D ≤ G := hDC.trans inf_le_left
  have hmax (U : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
      (hU : IsMatrixMaximalTorus G U) (hg : g ∈ U) : IsMatrixMaximalTorus D U := by
    refine ⟨torus_le_connectedCentralizer_of_mem hU.2.1 hU.1 hg, hU.2.1, ?_⟩
    exact fun V hV hVt hUV => hU.2.2 V (hV.trans hDG) hVt hUV
  constructor
  · intro hT
    obtain ⟨U, hU, hUt, hg⟩ := hcover
    obtain ⟨V, hV, hUV⟩ := exists_matrixMaximalTorus_containing hUt hU
    obtain ⟨c, hc, he⟩ := hconj V T (hmax V hV (hUV hg)) hT
    have hgT : g ∈ T := by
      rw [← he]
      refine ⟨g, hUV hg, ?_⟩
      change c * g * c⁻¹ = g
      have hh := Subgroup.mem_centralizer_iff.mp (hDC hc).2 g (Set.mem_singleton g)
      rw [← hh, mul_assoc, mul_inv_cancel, mul_one]
    refine ⟨⟨hT.1.trans hDG, hT.2.1, ?_⟩, hgT⟩
    intro W hW hWt hTW
    exact hT.2.2 W (torus_le_connectedCentralizer_of_mem hWt hW (hTW hgT)) hWt hTW
  · exact fun ⟨hT, hg⟩ => hmax T hT hg

/-- The connected centralizer of a larger torus absorbs a prior centralizer
condition for a contained torus. -/
theorem matrixIdentityComponent_centralizer_inf_of_le {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    {S T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hST : S ≤ T) :
    matrixIdentityComponent
        (matrixIdentityComponent (G ⊓ Subgroup.centralizer (S : Set _)) ⊓
          Subgroup.centralizer (T : Set _)) =
      matrixIdentityComponent (G ⊓ Subgroup.centralizer (T : Set _)) := by
  have hC : Subgroup.centralizer (T : Set (Matrix.GeneralLinearGroup (Fin n) K)) ≤
      Subgroup.centralizer (S : Set (Matrix.GeneralLinearGroup (Fin n) K)) := by
    apply Subgroup.centralizer_le
    exact fun _ hs => hST hs
  rw [matrixIdentityComponent_inf_eq, inf_assoc, inf_eq_right.mpr hC]

theorem isMatrixMaximalTorus_iff_of_centralizer_intersection {K : Type} [Field K] {n : ℕ}
    {G S T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hT : IsMatrixTorus T) (hTG : T ≤ G) (hST : S ≤ T) :
    IsMatrixMaximalTorus (matrixIdentityComponent (G ⊓ Subgroup.centralizer (S : Set _))) T ↔
      IsMatrixMaximalTorus G T := by
  let C := G ⊓ Subgroup.centralizer (S : Set (Matrix.GeneralLinearGroup (Fin n) K))
  let D := matrixIdentityComponent C
  have hDC : D ≤ C := matrixIdentityComponent_le C
  have hDG : D ≤ G := hDC.trans inf_le_left
  have aux {U : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hU : IsMatrixTorus U)
      (hUG : U ≤ G) (hSU : S ≤ U) : U ≤ D := by
    apply le_matrixIdentityComponent_of_irreducible _ hU.irreducible
    refine le_inf hUG fun u hu => Subgroup.mem_centralizer_iff.mpr ?_
    exact fun s hs => (isMatrixTorus_commute hU (hSU hs) hu).eq
  constructor
  · intro h
    exact ⟨hTG, hT, fun U hUG hU hTU => h.2.2 U (aux hU hUG (hST.trans hTU)) hU hTU⟩
  · intro h
    exact ⟨aux hT hTG hST, hT, fun U hUD hU hTU => h.2.2 U (hUD.trans hDG) hU hTU⟩

end OMA.KacQuasifree

namespace OMA.KacQuasifree

theorem coprime_orderOf_of_mem_matrixDiagonalEmbedding {K : Type} [Field K] {p n : ℕ}
    [CharP K p] (hp : p.Prime) (P g : Matrix.GeneralLinearGroup (Fin n) K)
    (hfin : IsOfFinOrder g) (hg : g ∈ (matrixDiagonalEmbedding P).range) :
    p.Coprime (orderOf g) := by
  let : Fact p.Prime := ⟨hp⟩
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨m, hm⟩
  have hgpow : (g ^ m) ^ p = 1 := by
    rw [← pow_mul, mul_comm m, ← hm, pow_orderOf_eq_one]
  have hconj : g ^ m = 1 := by
    obtain ⟨a, rfl⟩ := hg
    rw [← map_pow, ← map_pow, ← (matrixDiagonalEmbedding P).map_one] at hgpow
    have ha := matrixDiagonalEmbedding_injective P hgpow
    have hb : a ^ m = 1 := by
      funext i
      apply Units.ext
      apply frobenius_inj K p
      change ((a i).val ^ m) ^ p = (1 : K) ^ p
      have hi := congrArg Units.val (congrFun ha i)
      change ((a i ^ m) ^ p).val = (1 : K) at hi
      simpa only [Units.val_pow_eq_pow_val, one_pow] using hi
    rw [← map_pow, hb, map_one]
  have hle := Nat.le_of_dvd (show 0 < m by
    have hpos := hfin.orderOf_pos
    rw [hm] at hpos
    exact Nat.pos_of_mul_pos_left hpos) (orderOf_dvd_of_pow_eq_one hconj)
  have hmpos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hfin.orderOf_pos)
  rw [hm] at hle
  exact (not_lt_of_ge hle) (by
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hmpos)

theorem coprime_orderOf_of_mem_matrixTorus {K : Type} [Field K] {p n : ℕ}
    [CharP K p] (hp : p.Prime) {T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hT : IsMatrixTorus T) {g : Matrix.GeneralLinearGroup (Fin n) K} (hfin : IsOfFinOrder g)
    (hg : g ∈ T) : p.Coprime (orderOf g) := by
  obtain ⟨P, hP⟩ := hT.diagonal
  exact coprime_orderOf_of_mem_matrixDiagonalEmbedding hp P g hfin (hP hg)

end OMA.KacQuasifree

namespace OMA.KacQuasifree.Lang

open MulAction
open scoped BigOperators

/-- A transitive Frobenius-compatible action has a rational base point. With
a suitable kernel in its stabilizer, Lang's fixed-coset mass counts its
fixed points with their conjugated fixed-kernel weights. -/
theorem finite_and_card_fixed_conjugate_kernel_of_transitive
    {H X : Type*} [Group H] [MulAction H X] [Nonempty X]
    (F : H →* H) (σ : X → X) (hσ : ∀ h x, σ (h • x) = F h • σ x)
    (htrans : ∀ x y : X, y ∈ orbit H x)
    (hLang : Function.Surjective fun h : H => h * (F h)⁻¹)
    (U : X → Subgroup H)
    (hU : ∀ (g : H) (x : X), (U x).map (MulAut.conj g).toMonoidHom = U (g • x))
    (hN : ∀ x, U x ≤ stabilizer H x)
    (hnormal : ∀ x, ((U x).subgroupOf (stabilizer H x)).Normal)
    (hfinite : ∀ x, Finite (stabilizer H x ⧸ (U x).subgroupOf (stabilizer H x)))
    (hker : ∀ x, σ x = x → ∀ n ∈ U x, F n ∈ U x)
    (hLangKer : ∀ x, σ x = x → ∀ (j : stabilizer H x) (a : U x),
      ∃ n : U x, (n : H) * ((j : H) * F (n : H) * (j : H)⁻¹)⁻¹ = (a : H))
    [Finite {h : H // F h = h}] :
    Finite {x : X // σ x = x} ∧
      Nat.card (Σ x : {x : X // σ x = x}, {u : U x.1 // F (u : H) = (u : H)}) =
        Nat.card {h : H // F h = h} := by
  classical
  obtain ⟨x, _, hx⟩ := exists_fixed_in_orbit F σ hσ hLang (Classical.choice ‹Nonempty X›)
    (htrans _ _)
  let S := stabilizer H x
  let N := (U x).subgroupOf S
  let : N.Normal := hnormal x
  let A := S ⧸ N
  let : Finite A := hfinite x
  let : Fintype A := Fintype.ofFinite A
  let π : S →* A := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk_surjective
  have hπker (s : S) : s ∈ π.ker ↔ s.1 ∈ U x := by
    change (QuotientGroup.mk s : S ⧸ N) = 1 ↔ s.1 ∈ U x
    rw [QuotientGroup.eq_one_iff]
    rfl
  have hS : ∀ s ∈ S, F s ∈ S := by
    intro s hs
    change s • x = x at hs
    change F s • x = x
    simpa only [hσ, hx] using congrArg σ hs
  have hker' (n : π.ker) : ∃ t : π.ker, (t : H) = F (n : H) :=
    ⟨⟨⟨F (n : H), hS _ (n : S).2⟩,
      (hπker _).mpr (hker x hx _ ((hπker _).mp n.2))⟩, rfl⟩
  have hLangKer' (j : S) (a : π.ker) : ∃ n : π.ker,
      (n : H) * ((j : H) * F (n : H) * (j : H)⁻¹)⁻¹ = (a : H) := by
    obtain ⟨n, hn⟩ := hLangKer x hx j ⟨a, (hπker _).mp a.2⟩
    exact ⟨⟨⟨n, hN x n.2⟩, (hπker _).mpr n.2⟩, hn⟩
  obtain ⟨hfin, hmass⟩ :=
    finite_and_card_fixedConjugateKernel S π hπ F hS hker' hLang hLangKer'
  let Q := {q : H ⧸ S // frobCosets S F hS q = q}
  let E : (H ⧸ S) ≃ X := (orbitEquivQuotientStabilizer H x).symm.trans
    (Equiv.Set.univ X |>.symm.trans (Equiv.setCongr (Set.eq_univ_of_forall (htrans x))).symm).symm
  have he (q : H ⧸ S) : E q = q.out • x := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    exact orbitEquivQuotientStabilizer_symm_apply H x q.out
  have heF (q : H ⧸ S) : E (frobCosets S F hS q) = σ (E q) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change F g • x = σ (g • x)
    rw [hσ, hx]
  let e : Q ≃ {x : X // σ x = x} := E.subtypeEquiv fun q => by
    rw [← heF]
    exact ⟨congrArg E, fun h => E.injective h⟩
  refine ⟨Finite.of_equiv Q e, ?_⟩
  have he' (q : Q) : (e q).1 = q.1.out • x := he q.1
  have ef (q : Q) : fixedConjugateKernel π F q.1.out ≃
      {u : U (e q).1 // F (u : H) = (u : H)} := by
    let g := q.1.out
    have hEq : (U x).map (MulAut.conj g).toMonoidHom = U (e q).1 := by
      rw [he']
      exact hU g x
    refine Equiv.ofBijective (fun u => ⟨⟨g * (u.1 : H) * g⁻¹, ?_⟩, u.2⟩) ⟨?_, ?_⟩
    · rw [← hEq]
      exact ⟨u.1, (hπker _).mp u.1.2, rfl⟩
    · intro u v huv
      have h := congrArg (fun w => ((w.1 : U (e q).1) : H)) huv
      exact Subtype.ext (Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h))))
    · rintro ⟨⟨u, hu⟩, hFu⟩
      rw [← hEq] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      let k : π.ker := ⟨⟨v, hN x hv⟩, (hπker _).mpr hv⟩
      exact ⟨⟨k, hFu⟩, rfl⟩
  exact (Nat.card_congr (Equiv.sigmaCongr e ef)).symm.trans hmass

end OMA.KacQuasifree.Lang

namespace OMA.KacQuasifree

open MvPolynomial

/-- An irreducible matrix group has a point separating every pair in a
finite list of distinct regular functions. -/
theorem exists_separates_matrixRegularFunctions {K I : Type} [Field K] [Finite I] {n : ℕ}
    {T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)}
    (hT : @IsIrreducible T (matrixZariski T) Set.univ)
    (p : I → MvPolynomial (MatrixPairIndices n) K) :
    ∃ g : T, ∀ i j : I, eval (matrixPairEntries g.1) (p i) =
      eval (matrixPairEntries g.1) (p j) →
      ∀ t : T, eval (matrixPairEntries t.1) (p i) = eval (matrixPairEntries t.1) (p j) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let f (i : I) (g : T) := eval (matrixPairEntries g.1) (p i)
  let A := Finset.univ.filter fun ij : I × I => f ij.1 ≠ f ij.2
  let J := vanishingIdeal K (matrixPairLocus T)
  let : J.IsPrime := (matrixZariski_irreducible_univ_iff T).mp hT
  have hd (ij : I × I) (hij : ij ∈ A) : p ij.1 - p ij.2 ∉ J := by
    intro h
    apply (Finset.mem_filter.mp hij).2
    funext t
    have ht := h (matrixPairEntries t.1) ⟨t, rfl⟩
    change (aeval (matrixPairEntries t.1)) (p ij.1 - p ij.2) = 0 at ht
    rw [map_sub, sub_eq_zero] at ht
    exact ht
  have hp : (∏ ij ∈ A, (p ij.1 - p ij.2)) ∉ J :=
    fun h => by
      obtain ⟨ij, hmem, hz⟩ := (Ideal.IsPrime.prod_mem_iff (p := J)).mp h
      exact hd ij hmem hz
  by_contra! h
  apply hp
  rintro _ ⟨g, rfl⟩
  obtain ⟨i, j, he, t, ht⟩ := h g
  have hij : (i, j) ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun hh => ht (congrFun hh t)⟩
  rw [map_prod]
  apply Finset.prod_eq_zero hij
  rw [map_sub, sub_eq_zero]
  exact he

private theorem matrixCentralizer_singleton_eq_of_separates {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} {P t : Matrix.GeneralLinearGroup (Fin n) K}
    (hP : T ≤ (matrixDiagonalEmbedding P).range) (htmem : t ∈ T)
    (ht : ∀ i j : Fin n,
      ((P⁻¹).val * t.val * (P⁻¹).inv) i i = ((P⁻¹).val * t.val * (P⁻¹).inv) j j →
      ∀ a : T, ((P⁻¹).val * a.1.val * (P⁻¹).inv) i i =
        ((P⁻¹).val * a.1.val * (P⁻¹).inv) j j) :
    Subgroup.centralizer ({t} : Set (Matrix.GeneralLinearGroup (Fin n) K)) =
      Subgroup.centralizer (T : Set (Matrix.GeneralLinearGroup (Fin n) K)) := by
  refine le_antisymm ?_ (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr htmem))
  intro g hg
  have hgt := Subgroup.mem_centralizer_iff.mp hg t (Set.mem_singleton _)
  apply Subgroup.mem_centralizer_iff.mpr
  intro s hs
  let c := (MulAut.conj P⁻¹).toMonoidHom
  let B := (c g).val
  let d (v : Matrix.GeneralLinearGroup (Fin n) K) (i : Fin n) := (c v).val i i
  have hd (v : Matrix.GeneralLinearGroup (Fin n) K) (hv : v ∈ T) :
      (c v).val = Matrix.diagonal (d v) := by
    obtain ⟨a, rfl⟩ := hP hv
    have h : (c (matrixDiagonalEmbedding P a)).val =
        Matrix.diagonal (fun i => (a i).val) := by
      change ((MulAut.conj P⁻¹) (matrixDiagonalEmbedding P a)).val = _
      rw [MulAut.conj_apply, inv_inv]
      rw [matrixDiagonalEmbedding_cancel_conj]
      rfl
    have hh : d (matrixDiagonalEmbedding P a) = fun i => (a i).val := by
      funext i
      simpa only [d, Matrix.diagonal_apply_eq] using
        congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i) h
    rw [hh]
    exact h
  have hb (i j : Fin n) : d t i * B i j = B i j * d t j := by
    have hh := congrArg (fun v : Matrix.GeneralLinearGroup (Fin n) K => (c v).val i j) hgt
    change _ * _ = _
    change ((c (t * g)).val) i j = ((c (g * t)).val) i j at hh
    rw [map_mul, map_mul] at hh
    change ((c t).val * B) i j = (B * (c t).val) i j at hh
    rwa [hd t htmem, Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
  apply (MulAut.conj P⁻¹).injective
  change c (s * g) = c (g * s)
  rw [map_mul, map_mul]
  apply Units.ext
  change (c s).val * B = B * (c s).val
  rw [hd s hs]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hB : B i j = 0
  · rw [hB, zero_mul, mul_zero]
  · have htij : d t i = d t j :=
      mul_right_cancel₀ hB ((hb i j).trans (mul_comm _ _))
    have hsij : d s i = d s j := ht i j htij ⟨s, hs⟩
    rw [hsij, mul_comm]

end OMA.KacQuasifree

namespace OMA.KacQuasifree

/-- In a torus-free group with semisimple containment, every finite-order
element has prime-power order. -/
theorem isPrimePowerOrder_of_torusFree_of_semisimple_containment {K : Type} [Field K]
    {p n : ℕ} (hp : p.Prime)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hT : ∀ T ≤ G, IsMatrixTorus T → T = ⊥)
    (hcover : ∀ s : G, p.Coprime (orderOf s) → ∃ T ≤ G, IsMatrixTorus T ∧ s.1 ∈ T)
    (g : G) (hgFin : IsOfFinOrder g) : IsPrimePowerOrder p g := by
  let S := Subgroup.zpowers g
  let : Finite S := hgFin.finite_zpowers
  let a : S := ⟨g, Subgroup.mem_zpowers g⟩
  let z := (primePowerOrderDecomposition (G := S) hp).symm a
  have hz : z.1.1 * z.2.1 = a := (primePowerOrderDecomposition (G := S) hp).apply_symm_apply a
  have hc : p.Coprime (orderOf (z.1.1 : G)) := by
    change p.Coprime (orderOf (S.subtype z.1.1))
    rw [orderOf_injective S.subtype S.subtype_injective]
    exact z.1.2
  obtain ⟨T, hTG, hTor, hg⟩ := hcover z.1.1 hc
  rw [hT T hTG hTor, Subgroup.mem_bot] at hg
  have hone : (z.1.1 : S) = 1 := Subtype.ext (Subtype.ext hg)
  have hza : z.2.1 = a :=
    ((congrArg (fun s : S => s * z.2.1) hone).trans (one_mul _)).symm.trans hz
  obtain ⟨k, hk⟩ := z.2.2.1
  exact ⟨k, by
    change g ^ (p ^ k) = 1
    exact congrArg (fun x : S => (x : G)) (hza ▸ hk)⟩

/-- In a connected centralizer, semisimple containment puts every finite-order
prime-to-characteristic element into the maximal torus. -/
theorem mem_matrixMaximalTorus_iff_primeToOrder_in_connectedCentralizer
    {K : Type} [Field K] [IsAlgClosed K] {p n : ℕ} [CharP K p] (hp : p.Prime)
    {G T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hG : MatrixZariskiClosed G)
    (hT : IsMatrixMaximalTorus G T)
    (hcover : ∀ g ∈ matrixIdentityComponent (G ⊓ Subgroup.centralizer (T : Set _)),
      p.Coprime (orderOf g) → ∃ S ≤ matrixIdentityComponent (G ⊓ Subgroup.centralizer (T : Set _)),
        IsMatrixTorus S ∧ g ∈ S)
    {g : Matrix.GeneralLinearGroup (Fin n) K}
    (hg : g ∈ matrixIdentityComponent (G ⊓ Subgroup.centralizer (T : Set _)))
    (hf : IsOfFinOrder g) : g ∈ T ↔ p.Coprime (orderOf g) := by
  constructor
  · exact coprime_orderOf_of_mem_matrixTorus hp hT.2.1 hf
  · intro h
    obtain ⟨S, hSD, hS, hgS⟩ := hcover g hg h
    obtain ⟨U, hU, hSU⟩ := exists_matrixMaximalTorus_containing hS hSD
    have he := (isMatrixMaximalTorus_connectedCentralizer_iff hG hT).mp hU
    exact he ▸ hSU hgS

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

private abbrev KacMatrixGroup (K : Type) [Field K] (n : ℕ) :=
  Matrix.GeneralLinearGroup (Fin n) K

private abbrev KacMatrixAmbient (K : Type) [Field K] (n : ℕ) : Subgroup (KacMatrixGroup K n) := ⊤

section MatrixAutomorphisms

variable {K : Type} [Field K] {n : ℕ}

private def matrixEntryAut (F : K ≃+* K) : KacMatrixGroup K n ≃* KacMatrixGroup K n where
  toFun := Matrix.GeneralLinearGroup.map F.toRingHom
  invFun := Matrix.GeneralLinearGroup.map F.symm.toRingHom
  left_inv g := Units.ext (Matrix.ext fun i j => F.symm_apply_apply (g.val i j))
  right_inv g := Units.ext (Matrix.ext fun i j => F.apply_symm_apply (g.val i j))
  map_mul' := map_mul _

private theorem continuous_matrixEntryAut (F : K ≃+* K) :
    @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨matrixEntryAut F g.1, Subgroup.mem_top _⟩) := by
  let : TopologicalSpace (KacMatrixAmbient K n) := matrixZariski (KacMatrixAmbient K n)
  let e : KacMatrixAmbient K n → KacMatrixAmbient K n :=
    fun g => ⟨matrixEntryAut F g.1, Subgroup.mem_top _⟩
  apply continuous_iff_isClosed.mpr
  intro S hS
  obtain ⟨I, rfl⟩ := matrixZariski_isClosed_iff.mp hS
  apply matrixZariski_isClosed_iff.mpr
  refine ⟨I.map (MvPolynomial.map F.symm.toRingHom), ?_⟩
  rw [Ideal.map, zeroLocus_span]
  ext g
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.forall_mem_image]
  apply forall_congr' fun p => forall_congr' fun _ => ?_
  change eval (matrixPairEntries (e g).1) p = 0 ↔
    eval (matrixPairEntries g.1) (MvPolynomial.map F.symm.toRingHom p) = 0
  have he : F.symm.toRingHom ∘ matrixPairEntries (e g).1 = matrixPairEntries g.1 := by
    funext ⟨b, i, j⟩
    cases b <;> exact F.symm_apply_apply _
  have hh : F.symm (eval (matrixPairEntries (e g).1) p) =
      eval (matrixPairEntries g.1) (MvPolynomial.map F.symm.toRingHom p) := by
    rw [eval_map]
    change F.symm.toRingHom (eval₂ (RingHom.id K) (matrixPairEntries (e g).1) p) = _
    rw [eval₂_comp_left, RingHom.comp_id, he]
  rw [← hh]
  exact ⟨fun h => by rw [h, map_zero], fun h => F.symm.injective (h.trans (map_zero F.symm).symm)⟩

private theorem continuous_matrixConj (c : KacMatrixGroup K n) :
    @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨(MulAut.conj c) g.1, Subgroup.mem_top _⟩) := by
  simpa only [MulAut.conj_apply, Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply]
    using continuous_matrixZariski_twisted_frobenius (q := 1) (RingHom.id K)
      (fun a => (pow_one a).symm) (KacMatrixAmbient K n) c (fun _ _ => Subgroup.mem_top _)

private noncomputable def matrixSubgroupHomeomorph (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (h : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e g.1, Subgroup.mem_top _⟩))
    (hi : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩))
    (G : Subgroup (KacMatrixGroup K n)) : @Homeomorph G (G.map e.toMonoidHom)
      (matrixZariski G) (matrixZariski (G.map e.toMonoidHom)) := by
  let H := G.map e.toMonoidHom
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace H := matrixZariski H
  let : TopologicalSpace (KacMatrixAmbient K n) := matrixZariski (KacMatrixAmbient K n)
  let f := G.equivMapOfInjective e.toMonoidHom e.injective
  let iG := matrixZariski_isInducing_inclusion (show G ≤ KacMatrixAmbient K n from le_top)
  let iH := matrixZariski_isInducing_inclusion (show H ≤ KacMatrixAmbient K n from le_top)
  have hf (g : G) : (f g).1 = e g.1 := rfl
  have hg (g : H) : (f.symm g).1 = e.symm g.1 := by
    apply e.injective
    rw [e.apply_symm_apply, ← hf, f.apply_symm_apply]
  refine ⟨f.toEquiv, iH.continuous_iff.mpr ?_, iG.continuous_iff.mpr ?_⟩
  · exact h.comp iG.continuous
  · have hh := hi.comp iH.continuous
    convert hh using 1
    funext x
    exact Subtype.ext (hg x)

private theorem matrixIdentityComponent_map (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (h : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e g.1, Subgroup.mem_top _⟩))
    (hi : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩))
    (G : Subgroup (KacMatrixGroup K n)) :
    (matrixIdentityComponent G).map e.toMonoidHom =
      matrixIdentityComponent (G.map e.toMonoidHom) := by
  let H := G.map e.toMonoidHom
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace H := matrixZariski H
  let f := matrixSubgroupHomeomorph e h hi G
  have hf (g : G) : (f g).1 = e g.1 := rfl
  have hone : f (1 : G) = 1 := Subtype.ext (map_one e)
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_matrixIdentityComponent_iff.mp hg
    refine mem_matrixIdentityComponent_iff.mpr ⟨f x, ?_, hf x⟩
    rw [← hone]
    exact f.continuous.mapsTo_connectedComponent 1 hx
  · intro ha
    obtain ⟨x, hx, rfl⟩ := mem_matrixIdentityComponent_iff.mp ha
    refine ⟨(f.symm x).1, mem_matrixIdentityComponent_iff.mpr ⟨f.symm x, ?_, rfl⟩, ?_⟩
    · rw [← f.symm_apply_apply 1, hone]
      exact f.symm.continuous.mapsTo_connectedComponent 1 hx
    · change e (f.symm x).1 = x.1
      rw [← hf, f.apply_symm_apply]

private theorem matrixZariskiClosed_map (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (hi : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩))
    {G : Subgroup (KacMatrixGroup K n)} (hG : MatrixZariskiClosed G) :
    MatrixZariskiClosed (G.map e.toMonoidHom) := by
  let : TopologicalSpace (KacMatrixAmbient K n) := matrixZariski (KacMatrixAmbient K n)
  let f : KacMatrixAmbient K n → KacMatrixAmbient K n := fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩
  have he : ((G.map e.toMonoidHom).subgroupOf (KacMatrixAmbient K n) : Set (KacMatrixAmbient K n)) =
      f ⁻¹' (G.subgroupOf (KacMatrixAmbient K n) : Set (KacMatrixAmbient K n)) := by
    ext g
    change (∃ x ∈ G, e x = g.1) ↔ e.symm g.1 ∈ G
    exact ⟨by rintro ⟨x, hx, hxg⟩; rwa [← hxg, e.symm_apply_apply],
      fun hg => ⟨e.symm g.1, hg, e.apply_symm_apply _⟩⟩
  change IsClosed ((G.map e.toMonoidHom).subgroupOf (KacMatrixAmbient K n) : Set (KacMatrixAmbient K n))
  rw [he]
  exact (show IsClosed (G.subgroupOf (KacMatrixAmbient K n) : Set (KacMatrixAmbient K n)) from hG).preimage hi

private theorem map_map_matrixAut_symm (e : KacMatrixGroup K n ≃* KacMatrixGroup K n) (G : Subgroup (KacMatrixGroup K n)) :
    (G.map e.toMonoidHom).map e.symm.toMonoidHom = G := by
  rw [Subgroup.map_map]
  have he : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id (KacMatrixGroup K n) := by
    apply MonoidHom.ext
    exact e.symm_apply_apply
  rw [he, Subgroup.map_id]

private theorem map_symm_map_matrixAut (e : KacMatrixGroup K n ≃* KacMatrixGroup K n) (G : Subgroup (KacMatrixGroup K n)) :
    (G.map e.symm.toMonoidHom).map e.toMonoidHom = G := by
  simpa only [MulEquiv.symm_symm] using map_map_matrixAut_symm e.symm G

private theorem map_matrixCentralizer (e : KacMatrixGroup K n ≃* KacMatrixGroup K n) (G T : Subgroup (KacMatrixGroup K n)) :
    (G ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n))).map e.toMonoidHom =
      G.map e.toMonoidHom ⊓ Subgroup.centralizer (T.map e.toMonoidHom : Set (KacMatrixGroup K n)) := by
  have h (f : KacMatrixGroup K n →* KacMatrixGroup K n) (G T : Subgroup (KacMatrixGroup K n)) :
      (G ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n))).map f ≤
        G.map f ⊓ Subgroup.centralizer (T.map f : Set (KacMatrixGroup K n)) :=
    le_inf (Subgroup.map_mono inf_le_left)
      ((Subgroup.map_mono inf_le_right).trans (Subgroup.map_centralizer_le_centralizer_image _ _))
  apply le_antisymm (h _ _ _)
  have hw := Subgroup.map_mono (f := e.toMonoidHom)
    (h e.symm.toMonoidHom (G.map e.toMonoidHom) (T.map e.toMonoidHom))
  simpa only [map_map_matrixAut_symm, map_symm_map_matrixAut] using hw

private theorem isMatrixTorus_map (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (h : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e g.1, Subgroup.mem_top _⟩))
    (hi : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩))
    (hdiag : ∀ P : KacMatrixGroup K n, ∃ Q : KacMatrixGroup K n, (matrixDiagonalEmbedding P).range.map e.toMonoidHom ≤
      (matrixDiagonalEmbedding Q).range)
    {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixTorus T) : IsMatrixTorus (T.map e.toMonoidHom) := by
  let : TopologicalSpace T := matrixZariski T
  let : TopologicalSpace (T.map e.toMonoidHom) := matrixZariski (T.map e.toMonoidHom)
  let f := matrixSubgroupHomeomorph e h hi T
  refine ⟨matrixZariskiClosed_map e hi hT.closed, ?_, ?_⟩
  · rw [← Set.image_univ_of_surjective f.surjective]
    exact hT.irreducible.image f f.continuous.continuousOn
  · obtain ⟨P, hP⟩ := hT.diagonal
    obtain ⟨Q, hQ⟩ := hdiag P
    exact ⟨Q, (Subgroup.map_mono hP).trans hQ⟩

private theorem isMatrixTorus_map_conj (g : KacMatrixGroup K n) {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixTorus T) :
    IsMatrixTorus (T.map (MulAut.conj g).toMonoidHom) := by
  apply isMatrixTorus_map (MulAut.conj g) (continuous_matrixConj g) _ _ hT
  · exact continuous_matrixConj g⁻¹
  · intro P
    refine ⟨g * P, ?_⟩
    rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    refine ⟨d, ?_⟩
    change MulAut.conj (g * P) _ = MulAut.conj g (MulAut.conj P _)
    simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]

private theorem isMatrixTorus_map_entries (F : K ≃+* K)
    {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixTorus T) : IsMatrixTorus (T.map (matrixEntryAut F).toMonoidHom) := by
  apply isMatrixTorus_map _ (continuous_matrixEntryAut F) (continuous_matrixEntryAut F.symm) _ hT
  intro P
  refine ⟨matrixEntryAut F P, ?_⟩
  rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
  refine ⟨fun i => Units.map F.toRingHom.toMonoidHom (d i), ?_⟩
  apply Units.ext
  rw [matrixDiagonalEmbedding_val]
  change _ = (P.val * Matrix.diagonal (fun i => (d i).val) * P.inv).map F
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero F)]
  rfl

private theorem isMatrixMaximalTorus_map (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (h : ∀ {T : Subgroup (KacMatrixGroup K n)}, IsMatrixTorus T → IsMatrixTorus (T.map e.toMonoidHom))
    (hi : ∀ {T : Subgroup (KacMatrixGroup K n)}, IsMatrixTorus T → IsMatrixTorus (T.map e.symm.toMonoidHom))
    {J T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixMaximalTorus J T) :
    IsMatrixMaximalTorus (J.map e.toMonoidHom) (T.map e.toMonoidHom) := by
  refine ⟨Subgroup.map_mono hT.1, h hT.2.1, ?_⟩
  intro U hU hUt hTU
  have hback := hT.2.2 (U.map e.symm.toMonoidHom)
    (by simpa only [map_map_matrixAut_symm] using Subgroup.map_mono (f := e.symm.toMonoidHom) hU)
    (hi hUt)
    (by simpa only [map_map_matrixAut_symm] using Subgroup.map_mono (f := e.symm.toMonoidHom) hTU)
  have hh := congrArg (Subgroup.map e.toMonoidHom) hback
  rwa [map_symm_map_matrixAut] at hh

end MatrixAutomorphisms

section RationalTori

variable {K : Type} [Field K] {n : ℕ}

/-- Maximal geometric tori which are preserved by Frobenius. -/
def RationalMatrixMaximalTori (F : K →+* K) (J : Subgroup (KacMatrixGroup K n)) :=
  {T : Subgroup (KacMatrixGroup K n) // IsMatrixMaximalTorus J T ∧ T.map (Matrix.GeneralLinearGroup.map F) = T}

/-- The geometric identity component of the centralizer of a subgroup in a matrix group. -/
noncomputable def matrixConnectedCentralizer (J T : Subgroup (KacMatrixGroup K n)) : Subgroup (KacMatrixGroup K n) :=
  matrixIdentityComponent (J ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n)))

private theorem map_conj_mul (g h : KacMatrixGroup K n) (T : Subgroup (KacMatrixGroup K n)) :
    (T.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom =
      T.map (MulAut.conj (g * h)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro a
  change MulAut.conj g (MulAut.conj h a) = MulAut.conj (g * h) a
  simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]

private theorem map_conj_group {J : Subgroup (KacMatrixGroup K n)} (g : J) :
    J.map (MulAut.conj g.1).toMonoidHom = J :=
  Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer g.2)

private abbrev matrixMaximalTorusAction (J : Subgroup (KacMatrixGroup K n)) :
    MulAction J {T : Subgroup (KacMatrixGroup K n) // IsMatrixMaximalTorus J T} where
  smul g T := ⟨T.1.map (MulAut.conj g.1).toMonoidHom, by
    have hm := isMatrixMaximalTorus_map (MulAut.conj g.1)
      (isMatrixTorus_map_conj g.1) (isMatrixTorus_map_conj g.1⁻¹) T.2
    rwa [map_conj_group g] at hm⟩
  one_smul T := Subtype.ext (by
    change T.1.map (MulAut.conj (1 : KacMatrixGroup K n)).toMonoidHom = T.1
    have he : (MulAut.conj (1 : KacMatrixGroup K n)).toMonoidHom = MonoidHom.id (KacMatrixGroup K n) := by
      apply MonoidHom.ext
      intro g
      change MulAut.conj (1 : KacMatrixGroup K n) g = g
      simp
    rw [he, Subgroup.map_id])
  mul_smul g h T := Subtype.ext (map_conj_mul g.1 h.1 T.1).symm

private theorem subgroupOf_centralizer_map {J T : Subgroup (KacMatrixGroup K n)} (hT : T ≤ J) :
    (Subgroup.centralizer (T.subgroupOf J : Set J)).map J.subtype =
      J ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g.2, Subgroup.mem_centralizer_iff.mpr fun t ht => ?_⟩
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hg ⟨t, hT ht⟩ ht)
  · rintro ⟨ha, hC⟩
    refine ⟨⟨a, ha⟩, Subgroup.mem_centralizer_iff.mpr fun t ht => ?_, rfl⟩
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hC t.1 ht)

private theorem matrixConnectedCentralizer_map_conj {J T : Subgroup (KacMatrixGroup K n)} (g : J) :
    (matrixConnectedCentralizer J T).map (MulAut.conj g.1).toMonoidHom =
      matrixConnectedCentralizer J (T.map (MulAut.conj g.1).toMonoidHom) := by
  unfold matrixConnectedCentralizer
  rw [matrixIdentityComponent_map (MulAut.conj g.1) (continuous_matrixConj g.1)
    (continuous_matrixConj g.1⁻¹), map_matrixCentralizer, map_conj_group g]

private theorem matrixMaximalTorus_stabilizer (J : Subgroup (KacMatrixGroup K n))
    (T : {T : Subgroup (KacMatrixGroup K n) // IsMatrixMaximalTorus J T}) :
    letI := matrixMaximalTorusAction J
    MulAction.stabilizer J T = Subgroup.normalizer (T.1.subgroupOf J : Set J) := by
  let := matrixMaximalTorusAction J
  ext g
  change g • T = T ↔ g ∈ Subgroup.normalizer (T.1.subgroupOf J : Set J)
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subtype.ext_iff]
  change T.1.map (MulAut.conj g.1).toMonoidHom = T.1 ↔
    (T.1.subgroupOf J).map (MulAut.conj g).toMonoidHom = T.1.subgroupOf J
  have he : ((T.1.subgroupOf J).map (MulAut.conj g).toMonoidHom).map J.subtype =
      T.1.map (MulAut.conj g.1).toMonoidHom := by
    calc
      _ = ((T.1.subgroupOf J).map J.subtype).map (MulAut.conj g.1).toMonoidHom := by
        rw [Subgroup.map_map, Subgroup.map_map]
        rfl
      _ = _ := by rw [Subgroup.map_subgroupOf_eq_of_le T.2.1]
  constructor
  · intro h
    have hh := he.trans (h.trans (Subgroup.map_subgroupOf_eq_of_le T.2.1).symm)
    simpa only [Subgroup.comap_map_eq_self_of_injective J.subtype_injective] using
      congrArg (Subgroup.comap J.subtype) hh
  · rintro h
    rw [← he, h, Subgroup.map_subgroupOf_eq_of_le T.2.1]

/-- Assuming conjugacy of geometric maximal tori, the Frobenius-stable maximal
tori form a finite set. The sum of the rational connected centralizer sizes
equals the number of rational points in the group. -/
theorem finite_and_card_rationalMatrixMaximalTori {K : Type} [Field K] [IsAlgClosed K]
    {n q : ℕ} (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (J : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    (hJF : J.map (Matrix.GeneralLinearGroup.map F.toRingHom) = J)
    (hconj : ∀ T U, IsMatrixMaximalTorus J T → IsMatrixMaximalTorus J U →
      ∃ g ∈ J, T.map (MulAut.conj g).toMonoidHom = U) :
    Finite (RationalMatrixMaximalTori F.toRingHom J) ∧
      Nat.card (Σ T : RationalMatrixMaximalTori F.toRingHom J,
        {g : matrixConnectedCentralizer J T.1 // Matrix.GeneralLinearGroup.map F.toRingHom g.1 = g.1}) =
      Nat.card {g : J // Matrix.GeneralLinearGroup.map F.toRingHom g.1 = g.1} := by
  classical
  let f := matrixEntryAut (n := n) F
  let X := {T : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) // IsMatrixMaximalTorus J T}
  let : MulAction J X := matrixMaximalTorusAction J
  let : Nonempty X := by
    obtain ⟨T, hT⟩ := exists_matrixMaximalTorus J
    exact ⟨⟨T, hT⟩⟩
  let FJ : J →* J := (f.toMonoidHom.comp J.subtype).codRestrict J (fun g => by
    change Matrix.GeneralLinearGroup.map F.toRingHom g.1 ∈ J
    exact hJF.le ⟨g.1, g.2, rfl⟩)
  let σ (T : X) : X := ⟨T.1.map f.toMonoidHom, by
    have hm := isMatrixMaximalTorus_map f (isMatrixTorus_map_entries F)
      (isMatrixTorus_map_entries F.symm) T.2
    change J.map f.toMonoidHom = J at hJF
    rwa [hJF] at hm⟩
  let C (T : X) := J ⊓ Subgroup.centralizer (T.1 : Set (Matrix.GeneralLinearGroup (Fin n) K))
  let U (T : X) := (matrixConnectedCentralizer J T.1).subgroupOf J
  have hUC (T : X) : U T ≤ Subgroup.centralizer (T.1.subgroupOf J : Set J) := by
    intro g hg
    apply Subgroup.mem_centralizer_iff.mpr
    intro t ht
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp
      (show g.1 ∈ Subgroup.centralizer (T.1 : Set _) from (matrixIdentityComponent_le (C T) hg).2) t.1 ht
  have hLang : Function.Surjective fun g : J => g * (FJ g)⁻¹ := by
    let : (MvPolynomial.vanishingIdeal K (matrixPairLocus J)).IsPrime :=
      (matrixZariski_irreducible_univ_iff J).mp hJi
    intro a
    obtain ⟨g, hg⟩ := lang_surjective_matrix_pair J
      ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic J).mp hJ) hq F.toRingHom hF 1
      (fun g hg => by
        change 1 * f g * 1⁻¹ ∈ J
        simpa only [one_mul, inv_one, mul_one] using (show f g ∈ J from (FJ ⟨g, hg⟩).2)) a
    refine ⟨g, Subtype.ext ?_⟩
    change g.1 * (Matrix.GeneralLinearGroup.map F.toRingHom g.1)⁻¹ = a.1
    simpa only [one_mul, inv_one, mul_one] using congrArg Subtype.val hg
  have hσ (g : J) (T : X) : σ (g • T) = FJ g • σ T := by
    apply Subtype.ext
    change (T.1.map (MulAut.conj g.1).toMonoidHom).map f.toMonoidHom =
      (T.1.map f.toMonoidHom).map (MulAut.conj (f g.1)).toMonoidHom
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    apply MonoidHom.ext
    intro a
    change f (g.1 * a * g.1⁻¹) = f g.1 * f a * (f g.1)⁻¹
    rw [map_mul, map_mul, map_inv]
  have hU (g : J) (T : X) : (U T).map (MulAut.conj g).toMonoidHom = U (g • T) := by
    have he := matrixConnectedCentralizer_map_conj (T := T.1) g
    change (matrixConnectedCentralizer J T.1).map (MulAut.conj g.1).toMonoidHom =
      matrixConnectedCentralizer J (g • T : X).1 at he
    ext a
    change (∃ b : J, b ∈ U T ∧ MulAut.conj g b = a) ↔
      a.1 ∈ matrixConnectedCentralizer J (g • T : X).1
    rw [← he]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.1, hb, rfl⟩
    · rintro ⟨b, hb, hba⟩
      exact ⟨⟨b, (matrixIdentityComponent_le (C T) hb).1⟩, hb, Subtype.ext hba⟩
  have hN (T : X) : U T ≤ MulAction.stabilizer J T := by
    rw [matrixMaximalTorus_stabilizer J T]
    exact (hUC T).trans (Subgroup.centralizer_le_normalizer _)
  have he (T : X) : (U T).subgroupOf (Subgroup.normalizer (T.1.subgroupOf J : Set J)) =
      connectedCentralizerInNormalizer (T.1.subgroupOf J) := by
    unfold connectedCentralizerInNormalizer
    rw [subgroupOf_centralizer_map T.2.1]
    rfl
  have hn (T : X) : ((U T).subgroupOf (MulAction.stabilizer J T)).Normal := by
    rw [matrixMaximalTorus_stabilizer J T, he T]
    exact connectedCentralizerInNormalizer_normal (T.1.subgroupOf J)
  have hfinite (T : X) : Finite (MulAction.stabilizer J T ⧸
      (U T).subgroupOf (MulAction.stabilizer J T)) := by
    rw [matrixMaximalTorus_stabilizer J T, he T]
    obtain ⟨P, hP⟩ := T.2.2.1.diagonal
    exact finite_normalizer_quotient_connectedCentralizer_of_diagonal (T.1.subgroupOf J) P
      (fun t => (mem_matrixDiagonalEmbedding_range_iff P t.1.1).mp (hP t.2))
  have htrans (T V : X) : V ∈ MulAction.orbit J T := by
    obtain ⟨g, hg, he⟩ := hconj T.1 V.1 T.2 V.2
    exact ⟨⟨g, hg⟩, Subtype.ext he⟩
  have hCF (T : X) (hT : σ T = T) : (C T).map f.toMonoidHom = C T := by
    have he := congrArg Subtype.val hT
    change T.1.map f.toMonoidHom = T.1 at he
    change J.map f.toMonoidHom = J at hJF
    change (J ⊓ Subgroup.centralizer (T.1 : Set _)).map f.toMonoidHom = _
    rw [map_matrixCentralizer, hJF, he]
  have hker (T : X) (hT : σ T = T) (g : J) (hg : g ∈ U T) : FJ g ∈ U T := by
    have hm : (matrixIdentityComponent (C T)).map f.toMonoidHom =
        matrixIdentityComponent (C T) := by
      rw [matrixIdentityComponent_map f (continuous_matrixEntryAut F)
        (continuous_matrixEntryAut F.symm), hCF T hT]
    change f g.1 ∈ matrixIdentityComponent (C T)
    rw [← hm]
    exact ⟨g.1, hg, rfl⟩
  have hLangKer (T : X) (hT : σ T = T) (j : MulAction.stabilizer J T) (a : U T) :
      ∃ u : U T, (u : J) * ((j : J) * FJ (u : J) * (j : J)⁻¹)⁻¹ = (a : J) := by
    have hj : (j.1 : J) • T = T := j.2
    have hJ' := map_conj_group j.1
    have hT' := congrArg Subtype.val hj
    change T.1.map (MulAut.conj j.1.1).toMonoidHom = T.1 at hT'
    have hc : (C T).map (MulAut.conj j.1.1).toMonoidHom = C T := by
      change (J ⊓ Subgroup.centralizer (T.1 : Set _)).map _ = _
      rw [map_matrixCentralizer, hJ', hT']
    have hstab (g : _) (hg : g ∈ C T) :
        j.1.1 * Matrix.GeneralLinearGroup.map F.toRingHom g * j.1.1⁻¹ ∈ C T := by
      rw [← hc]
      refine ⟨f g, ?_, rfl⟩
      rw [← hCF T hT]
      exact ⟨g, hg, rfl⟩
    have hclosed := matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer (T.1 : Set _))
    obtain ⟨u, hu⟩ := lang_surjective_matrixIdentityComponent (C T)
      ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic (C T)).mp hclosed)
      hq F.toRingHom hF j.1.1 hstab ⟨a.1.1, a.2⟩
    exact ⟨⟨⟨u.1, (matrixIdentityComponent_le (C T) u.2).1⟩, u.2⟩, Subtype.ext hu⟩
  let : Finite {g : J // Matrix.GeneralLinearGroup.map F.toRingHom g.1 = g.1} :=
    finite_matrixGroup_fixedBy_frobenius F.toRingHom hq hF J
  let eJ : {g : J // FJ g = g} ≃
      {g : J // Matrix.GeneralLinearGroup.map F.toRingHom g.1 = g.1} :=
    Equiv.subtypeEquivRight (fun _ => ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩)
  let : Finite {g : J // FJ g = g} := Finite.of_equiv _ eJ.symm
  obtain ⟨hfin, hcard⟩ := Lang.finite_and_card_fixed_conjugate_kernel_of_transitive
    FJ σ hσ htrans hLang U hU hN hn hfinite hker hLangKer
  let e : {T : X // σ T = T} ≃ RationalMatrixMaximalTori F.toRingHom J :=
    { toFun := fun T => ⟨T.1.1, T.1.2, congrArg Subtype.val T.2⟩
      invFun := fun T => ⟨⟨T.1, T.2.1⟩, Subtype.ext T.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eU (T : {T : X // σ T = T}) : {g : U T.1 // FJ (g : J) = (g : J)} ≃
      {g : matrixConnectedCentralizer J (e T).1 // Matrix.GeneralLinearGroup.map F.toRingHom g.1 = g.1} :=
    { toFun := fun g => ⟨⟨g.1.1.1, g.1.2⟩, congrArg Subtype.val g.2⟩
      invFun := fun g => ⟨⟨⟨g.1.1, (matrixIdentityComponent_le (C T.1) g.1.2).1⟩, g.1.2⟩,
        Subtype.ext g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := hfin
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr (Equiv.sigmaCongr e eU)).symm.trans
    (hcard.trans (Nat.card_congr eJ))⟩

end RationalTori

end OMA.KacQuasifree

namespace OMA.KacQuasifree

/-- Applying a field automorphism to the entries preserves the geometric identity component. -/
theorem matrixIdentityComponent_map_entries {K : Type} [Field K] {n : ℕ}
    (F : K ≃+* K) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) :
    (matrixIdentityComponent G).map (Matrix.GeneralLinearGroup.map F.toRingHom) =
      matrixIdentityComponent (G.map (Matrix.GeneralLinearGroup.map F.toRingHom)) :=
  matrixIdentityComponent_map (matrixEntryAut F) (continuous_matrixEntryAut F)
    (continuous_matrixEntryAut F.symm) G

/-- A field automorphism transports the centralizer of a set together with the ambient group. -/
theorem matrixCentralizer_map_entries {K : Type} [Field K] {n : ℕ}
    (F : K ≃+* K) (J : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (S : Set (Matrix.GeneralLinearGroup (Fin n) K)) :
    (J ⊓ Subgroup.centralizer S).map (Matrix.GeneralLinearGroup.map F.toRingHom) =
      J.map (Matrix.GeneralLinearGroup.map F.toRingHom) ⊓
        Subgroup.centralizer (Matrix.GeneralLinearGroup.map F.toRingHom '' S) := by
  let f := (matrixEntryAut (n := n) F).toMonoidHom
  change (J ⊓ Subgroup.centralizer S).map f = J.map f ⊓ Subgroup.centralizer (f '' S)
  apply le_antisymm
  · exact le_inf (Subgroup.map_mono inf_le_left)
      ((Subgroup.map_mono inf_le_right).trans (Subgroup.map_centralizer_le_centralizer_image S f))
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := ha.1
    refine ⟨b, ⟨hb, Subgroup.mem_centralizer_iff.mpr fun s hs => ?_⟩, rfl⟩
    apply (matrixEntryAut (n := n) F).injective
    change f (s * b) = f (b * s)
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.mp ha.2 (f s) ⟨s, hs, rfl⟩

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open scoped BigOperators

section WeightedTori

variable {K : Type} [Field K] {n : ℕ}

/-- The rational points of a matrix group, as a subgroup of the ambient group. -/
def matrixRationalSubgroup (F : K →+* K) (J : Subgroup (KacMatrixGroup K n)) : Subgroup (KacMatrixGroup K n) :=
  J ⊓ (Matrix.GeneralLinearGroup.map F).eqLocus (MonoidHom.id (KacMatrixGroup K n))

private def matrixRationalSubgroupEquiv (F : K →+* K) (J : Subgroup (KacMatrixGroup K n)) :
    matrixRationalSubgroup F J ≃ {g : J // Matrix.GeneralLinearGroup.map F g.1 = g.1} where
  toFun g := ⟨⟨g.1, g.2.1⟩, g.2.2⟩
  invFun g := ⟨g.1.1, g.1.2, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_matrixRationalSubgroup {q : ℕ} (F : K →+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q) (J : Subgroup (KacMatrixGroup K n)) :
    Finite (matrixRationalSubgroup F J) := by
  let := finite_matrixGroup_fixedBy_frobenius F hq hF J
  exact Finite.of_equiv _ (matrixRationalSubgroupEquiv F J).symm

private theorem isPrimePowerOrder_map_iff {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (p : ℕ) (g : G) :
    IsPrimePowerOrder p (f g) ↔ IsPrimePowerOrder p g := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hf (by simpa only [map_pow, map_one] using hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa only [map_pow, map_one] using congrArg f hk⟩

/-- The number of rational points of prime-power order. In characteristic
`p` for prime `p`, these are exactly the unipotent points. -/
noncomputable def matrixRationalUnipotentCount (p : ℕ) (F : K →+* K) (J : Subgroup (KacMatrixGroup K n)) : ℕ :=
  Nat.card {g : matrixRationalSubgroup F J // IsPrimePowerOrder p (g : KacMatrixGroup K n)}

private theorem matrixConnectedCentralizer_le (J T : Subgroup (KacMatrixGroup K n)) :
    matrixConnectedCentralizer J T ≤ J ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) :=
  matrixIdentityComponent_le _

private theorem matrixRationalSubgroup_mono (F : K →+* K) {J L : Subgroup (KacMatrixGroup K n)} (hJL : J ≤ L) :
    matrixRationalSubgroup F J ≤ matrixRationalSubgroup F L :=
  inf_le_inf_right _ hJL

private theorem matrixRationalSubgroup_eq_card_primePowerOrder {p : ℕ} (F : K →+* K)
    (J : Subgroup (KacMatrixGroup K n)) :
    Nat.card {g : matrixRationalSubgroup F J // IsPrimePowerOrder p g} =
      matrixRationalUnipotentCount p F J := by
  let L := matrixRationalSubgroup F J
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g =>
    (isPrimePowerOrder_map_iff L.subtype L.subtype_injective p g).symm)

private theorem card_rationalConnectedCentralizer {p : ℕ} [CharP K p] [IsAlgClosed K]
    (hp : p.Prime) (F : K →+* K) {J T : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    (hT : IsMatrixMaximalTorus J T) [Finite (matrixRationalSubgroup F (matrixConnectedCentralizer J T))]
    (hcover : ∀ g ∈ matrixConnectedCentralizer J T, p.Coprime (orderOf g) →
      ∃ S ≤ matrixConnectedCentralizer J T, IsMatrixTorus S ∧ g ∈ S) :
    Nat.card (matrixRationalSubgroup F (matrixConnectedCentralizer J T)) =
      Nat.card (matrixRationalSubgroup F T) *
        matrixRationalUnipotentCount p F (matrixConnectedCentralizer J T) := by
  let C := matrixConnectedCentralizer J T
  let L := matrixRationalSubgroup F C
  let D := matrixRationalSubgroup F T
  have hTC : T ≤ C := ((isMatrixMaximalTorus_connectedCentralizer_iff hJ hT).mpr rfl).1
  have hDL : D ≤ L := matrixRationalSubgroup_mono F hTC
  have ht (s : L) : s ∈ D.subgroupOf L ↔ p.Coprime (orderOf s) := by
    change s.1 ∈ D ↔ _
    rw [← orderOf_injective L.subtype L.subtype_injective s]
    exact (and_iff_left s.2.2).trans
      (mem_matrixMaximalTorus_iff_primeToOrder_in_connectedCentralizer hp hJ hT hcover s.2.1
        (L.subtype_injective.isOfFinOrder_iff.mpr (isOfFinOrder_of_finite s)))
  have hc (s : L) (hs : s ∈ D.subgroupOf L) (u : L) : Commute s u := by
    change s.1 ∈ D at hs
    apply L.subtype_injective
    exact Subgroup.mem_centralizer_iff.mp (matrixConnectedCentralizer_le J T u.2.1).2 s.1 hs.1
  rw [card_eq_card_mul_card_primePowerOrder hp (D.subgroupOf L) ht hc,
    matrixRationalSubgroup_eq_card_primePowerOrder]
  exact congrArg (· * matrixRationalUnipotentCount p F C)
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDL).toEquiv)

private theorem matrixRationalSemisimple_mem_card {p : ℕ} [CharP K p]
    (hp : p.Prime) (F : K →+* K) {J T : Subgroup (KacMatrixGroup K n)}
    (hle : T ≤ J) (hT : IsMatrixTorus T)
    [Finite (matrixRationalSubgroup F J)] :
    Nat.card (matrixRationalSubgroup F T) =
      Nat.card {s : {g : matrixRationalSubgroup F J // p.Coprime (orderOf g)} // s.1.1 ∈ T} := by
  let L := matrixRationalSubgroup F J
  let D := matrixRationalSubgroup F T
  have hDL : D ≤ L := matrixRationalSubgroup_mono F hle
  let := Finite.of_injective (Subgroup.inclusion hDL) (Subgroup.inclusion_injective hDL)
  refine Nat.card_congr
    { toFun := fun s => ⟨⟨⟨s.1, hDL s.2⟩, ?_⟩, s.2.1⟩
      invFun := fun s => ⟨s.1.1.1, s.2, s.1.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← orderOf_injective L.subtype L.subtype_injective]
  exact coprime_orderOf_of_mem_matrixTorus hp hT
    (D.subtype_injective.isOfFinOrder_iff.mpr (isOfFinOrder_of_finite s)) s.2.1

private theorem card_rationalCentralizer_of_semisimple {p : ℕ}
    (F : K →+* K) {J : Subgroup (KacMatrixGroup K n)} (s : matrixRationalSubgroup F J)
    (hpath : ∀ u ∈ J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n)), IsPrimePowerOrder p u →
      u ∈ matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n)))) :
    Nat.card {u : matrixRationalSubgroup F J // IsPrimePowerOrder p u ∧ Commute s u} =
      matrixRationalUnipotentCount p F
        (matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n)))) := by
  let L := matrixRationalSubgroup F J
  let C := J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n))
  let D := matrixIdentityComponent C
  let M := matrixRationalSubgroup F D
  refine Nat.card_congr
    { toFun := fun u => ⟨⟨u.1.1, hpath u.1.1
        ⟨u.1.2.1, Subgroup.mem_centralizer_iff.mpr fun t ht => ?_⟩
        ((isPrimePowerOrder_map_iff L.subtype L.subtype_injective p u.1).mpr u.2.1),
        u.1.2.2⟩, (isPrimePowerOrder_map_iff L.subtype L.subtype_injective p u.1).mpr u.2.1⟩
      invFun := fun u => ⟨⟨u.1.1, (matrixIdentityComponent_le C u.1.2.1).1, u.1.2.2⟩,
        (isPrimePowerOrder_map_iff L.subtype L.subtype_injective p _).mp u.2, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · rw [Set.mem_singleton_iff.mp ht]
    exact congrArg Subtype.val u.2.2.eq
  · apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp
      (matrixIdentityComponent_le C u.1.2.1).2 s.1 (Set.mem_singleton s.1)

/-- Geometric semisimple containment for the closed irreducible subgroups of a matrix group. -/
def MatrixSemisimpleContainment (p : ℕ) (G : Subgroup (KacMatrixGroup K n)) : Prop :=
  ∀ J ≤ G, MatrixZariskiClosed J → @IsIrreducible J (matrixZariski J) Set.univ →
    ∀ s ∈ J, p.Coprime (orderOf s) → ∃ T ≤ J, IsMatrixTorus T ∧ s ∈ T

/-- Geometric maximal torus conjugacy for the closed irreducible subgroups of a matrix group. -/
def MatrixMaximalToriConjugate (G : Subgroup (KacMatrixGroup K n)) : Prop :=
  ∀ J ≤ G, MatrixZariskiClosed J → @IsIrreducible J (matrixZariski J) Set.univ →
    ∀ T U, IsMatrixMaximalTorus J T → IsMatrixMaximalTorus J U →
      ∃ g ∈ J, T.map (MulAut.conj g).toMonoidHom = U

/-- The sum of connected-centralizer unipotent counts over rational maximal tori. -/
noncomputable def matrixRationalTorusWeightSum (p : ℕ) (F : K →+* K) (J : Subgroup (KacMatrixGroup K n)) : ℕ :=
  Nat.card (Σ T : RationalMatrixMaximalTori F J,
    {g : matrixRationalSubgroup F (matrixConnectedCentralizer J T.1) // IsPrimePowerOrder p (g : KacMatrixGroup K n)})

set_option maxHeartbeats 800000 in
/-- The inductive step of the weighted maximal-torus identity. -/
theorem matrixRationalUnipotentCount_eq_torusWeightSum_of_centralizers
    {p q : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K ≃+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    (hJF : J.map (Matrix.GeneralLinearGroup.map F.toRingHom) = J)
    (hcover : MatrixSemisimpleContainment p J) (hconj : MatrixMaximalToriConjugate J)
    (hpath : ∀ s u : KacMatrixGroup K n, u ∈ J ⊓ Subgroup.centralizer ({s} : Set (KacMatrixGroup K n)) →
      IsPrimePowerOrder p u → u ∈ matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s} : Set (KacMatrixGroup K n))))
    (hproper : ∀ s ∈ J, Matrix.GeneralLinearGroup.map F.toRingHom s = s →
      p.Coprime (orderOf s) → s ∉ Subgroup.centralizer (J : Set (KacMatrixGroup K n)) →
      let D := matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s} : Set (KacMatrixGroup K n)))
      matrixRationalUnipotentCount p F.toRingHom D = matrixRationalTorusWeightSum p F.toRingHom D) :
    matrixRationalUnipotentCount p F.toRingHom J =
      matrixRationalTorusWeightSum p F.toRingHom J := by
  classical
  let R := RationalMatrixMaximalTori F.toRingHom J
  let L := matrixRationalSubgroup F.toRingHom J
  let S := {s : L // p.Coprime (orderOf s)}
  let c (s : S) := s.1.1 ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n))
  let u (s : S) := Nat.card {g : L // IsPrimePowerOrder p g ∧ Commute s.1 g}
  let w (T : R) := matrixRationalUnipotentCount p F.toRingHom (matrixConnectedCentralizer J T.1)
  let contains (s : S) (T : R) := s.1.1 ∈ T.1
  let : ∀ J' : Subgroup (KacMatrixGroup K n), Finite (matrixRationalSubgroup F.toRingHom J') :=
    finite_matrixRationalSubgroup F.toRingHom hq hF
  let : Finite L := finite_matrixRationalSubgroup F.toRingHom hq hF J
  let : Fintype S := Fintype.ofFinite S
  obtain ⟨hfin, hmass⟩ := finite_and_card_rationalMatrixMaximalTori F hq hF J hJ hJi hJF
    (hconj J le_rfl hJ hJi)
  let : Finite R := hfin
  let : Fintype R := Fintype.ofFinite R
  have hcoverJ (s : S) : ∃ T ≤ J, IsMatrixTorus T ∧ s.1.1 ∈ T := by
    apply hcover J le_rfl hJ hJi s.1.1 s.1.2.1
    change p.Coprime (orderOf (L.subtype s.1))
    rw [orderOf_injective L.subtype L.subtype_injective]
    exact s.2
  have hmass' : (∑ T : R, Nat.card (matrixRationalSubgroup F.toRingHom
      (matrixConnectedCentralizer J T.1))) = Nat.card L := by
    let eC : (Σ T : R, matrixRationalSubgroup F.toRingHom (matrixConnectedCentralizer J T.1)) ≃
        (Σ T : R, {g : matrixConnectedCentralizer J T.1 //
          Matrix.GeneralLinearGroup.map F.toRingHom g.1 = g.1}) :=
      Equiv.sigmaCongrRight fun T => matrixRationalSubgroupEquiv F.toRingHom (matrixConnectedCentralizer J T.1)
    exact (Nat.card_sigma (β := fun T : R => matrixRationalSubgroup F.toRingHom
      (matrixConnectedCentralizer J T.1))).symm.trans ((Nat.card_congr eC).trans
      (hmass.trans (Nat.card_congr (matrixRationalSubgroupEquiv F.toRingHom J)).symm))
  have hterm (T : R) :
      Nat.card (matrixRationalSubgroup F.toRingHom (matrixConnectedCentralizer J T.1)) =
        ∑ s : S, if contains s T then w T else 0 := by
    let D := matrixConnectedCentralizer J T.1
    let : Finite (matrixRationalSubgroup F.toRingHom D) :=
      finite_matrixRationalSubgroup F.toRingHom hq hF D
    have hDi := matrixZariskiClosed_irreducible_matrixIdentityComponent
      (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer (T.1 : Set (KacMatrixGroup K n))))
    have hD : D ≤ J := (matrixConnectedCentralizer_le J T.1).trans inf_le_left
    rw [card_rationalConnectedCentralizer hp F.toRingHom hJ T.2.1 (hcover D hD hDi.1 hDi.2),
      matrixRationalSemisimple_mem_card hp F.toRingHom T.2.1.1 T.2.1.2.1, ← Finset.sum_filter]
    change Nat.card {s : S // contains s T} * w T = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hsums : (∑ s : S, u s) = ∑ T : R, ∑ s : S, if contains s T then w T else 0 :=
    (sum_card_primePowerOrder_centralizers (G := L) hp).trans (hmass'.symm.trans
      (Finset.sum_congr rfl fun T _ => hterm T))
  let central := Finset.univ.filter c
  have hn : central.Nonempty := by
    refine ⟨⟨1, by simp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change (1 : KacMatrixGroup K n) ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n))
    exact (Subgroup.centralizer (J : Set (KacMatrixGroup K n))).one_mem
  have hu (s : S) (hs : s ∈ central) : u s = matrixRationalUnipotentCount p F.toRingHom J := by
    have hc : c s := (Finset.mem_filter.mp hs).2
    have he : J ⊓ Subgroup.centralizer ({s.1.1} : Set (KacMatrixGroup K n)) = J := by
      apply inf_eq_left.mpr
      intro g hg
      apply Subgroup.mem_centralizer_iff.mpr
      rintro a (rfl : a = s.1.1)
      exact (Subgroup.mem_centralizer_iff.mp hc g hg).symm
    refine (card_rationalCentralizer_of_semisimple F.toRingHom s.1 (hpath s.1.1)).trans ?_
    rw [he, eq_matrixIdentityComponent_of_irreducible hJi]
  have ht (s : S) (hs : s ∈ central) (T : R) : contains s T := by
    have hc : c s := (Finset.mem_filter.mp hs).2
    obtain ⟨U, hU, hUt, hsu⟩ := hcoverJ s
    obtain ⟨V, hV, hUV⟩ := exists_matrixMaximalTorus_containing hUt hU
    obtain ⟨g, hg, he⟩ := hconj J le_rfl hJ hJi V T.1 hV T.2.1
    change s.1.1 ∈ T.1
    rw [← he]
    refine ⟨s.1.1, hUV hsu, ?_⟩
    change g * s.1.1 * g⁻¹ = s.1.1
    rw [Subgroup.mem_centralizer_iff.mp hc g hg, mul_assoc, mul_inv_cancel, mul_one]
  have hproper' (s : S) (hs : s ∉ central) :
      u s = ∑ T : R, if contains s T then w T else 0 := by
    let D := matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s.1.1} : Set (KacMatrixGroup K n)))
    have hD := matrixZariskiClosed_irreducible_matrixIdentityComponent
      (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer ({s.1.1} : Set (KacMatrixGroup K n))))
    have hle : D ≤ J := (matrixIdentityComponent_le _).trans inf_le_left
    have hCopr : p.Coprime (orderOf s.1.1) := by
      change p.Coprime (orderOf (L.subtype s.1))
      rw [orderOf_injective L.subtype L.subtype_injective]
      exact s.2
    have hnoncentral : ¬ c s := fun hc => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    refine (card_rationalCentralizer_of_semisimple F.toRingHom s.1 (hpath s.1.1)).trans
      ((hproper s.1.1 s.1.2.1 s.1.2.2 hCopr hnoncentral).trans ?_)
    change matrixRationalTorusWeightSum p F.toRingHom D = _
    have hab (T : Subgroup (KacMatrixGroup K n)) : IsMatrixMaximalTorus D T ↔
        IsMatrixMaximalTorus J T ∧ s.1.1 ∈ T :=
      isMatrixMaximalTorus_connectedCentralizer_singleton_iff s.1.1 (hcoverJ s)
        (hconj D hle hD.1 hD.2)
    let e : RationalMatrixMaximalTori F.toRingHom D ≃ {T : R // contains s T} :=
      { toFun := fun T => ⟨⟨T.1, (hab T.1).mp T.2.1 |>.1, T.2.2⟩, (hab T.1).mp T.2.1 |>.2⟩
        invFun := fun T => ⟨T.1.1, (hab T.1.1).mpr ⟨T.1.2.1, T.2⟩, T.1.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he (T : RationalMatrixMaximalTori F.toRingHom D) :
        matrixConnectedCentralizer D T.1 = matrixConnectedCentralizer J T.1 := by
      have hsub : Subgroup.centralizer (T.1 : Set (KacMatrixGroup K n)) ≤ Subgroup.centralizer ({s.1.1} : Set (KacMatrixGroup K n)) :=
        Subgroup.centralizer_le (Set.singleton_subset_iff.mpr (e T).2)
      unfold matrixConnectedCentralizer
      change matrixIdentityComponent (matrixIdentityComponent
        (J ⊓ Subgroup.centralizer ({s.1.1} : Set (KacMatrixGroup K n))) ⊓ Subgroup.centralizer (T.1 : Set (KacMatrixGroup K n))) = _
      rw [matrixIdentityComponent_inf_eq, inf_assoc, inf_eq_right.mpr hsub]
    have hcard : matrixRationalTorusWeightSum p F.toRingHom D =
        Nat.card (Σ T : {T : R // contains s T},
          {g : matrixRationalSubgroup F.toRingHom (matrixConnectedCentralizer J T.1.1) //
            IsPrimePowerOrder p (g : KacMatrixGroup K n)}) := by
      apply Nat.card_congr (Equiv.sigmaCongr e ?_)
      intro T
      change _ ≃ {g : matrixRationalSubgroup F.toRingHom (matrixConnectedCentralizer J T.1) //
        IsPrimePowerOrder p (g : KacMatrixGroup K n)}
      exact Equiv.cast (by rw [he T])
    rw [hcard, Nat.card_sigma, ← Finset.sum_filter]
    change (∑ T : {T : R // contains s T}, w T.1) = _
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  have hw := sum_torusWeights_eq_unipotentCount central hn contains u w
    (matrixRationalUnipotentCount p F.toRingHom J) hsums hu ht hproper'
  rw [hw]
  exact Nat.card_sigma.symm

private theorem matrixCentralizer_insert (s : KacMatrixGroup K n) (S : Set (KacMatrixGroup K n)) :
    Subgroup.centralizer (insert s S) =
      Subgroup.centralizer S ⊓ Subgroup.centralizer ({s} : Set (KacMatrixGroup K n)) := by
  ext a
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.forall_mem_insert,
    Set.mem_singleton_iff, forall_eq]
  exact and_comm

/-- For bounded-degree groups in sufficiently large characteristic, the
weighted maximal-torus identity reduces to geometric semisimple containment
and maximal-torus conjugacy. -/
theorem matrixRationalUnipotentCount_eq_torusWeightSum
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K ≃+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (hcover : MatrixSemisimpleContainment p G) (hconj : MatrixMaximalToriConjugate G)
    (S : Set (KacMatrixGroup K n))
    (hSF : (matrixIdentityComponent (G ⊓ Subgroup.centralizer S)).map
      (Matrix.GeneralLinearGroup.map F.toRingHom) = matrixIdentityComponent (G ⊓ Subgroup.centralizer S)) :
    matrixRationalUnipotentCount p F.toRingHom (matrixIdentityComponent (G ⊓ Subgroup.centralizer S)) =
      matrixRationalTorusWeightSum p F.toRingHom (matrixIdentityComponent (G ⊓ Subgroup.centralizer S)) := by
  let : Fact p.Prime := ⟨hp⟩
  let H (S : Set (KacMatrixGroup K n)) := G ⊓ Subgroup.centralizer S
  let J (S : Set (KacMatrixGroup K n)) := matrixIdentityComponent (H S)
  have hH (S : Set (KacMatrixGroup K n)) : HasEquationsOfDegree (H S) D :=
    hasEquationsOfDegree_inf_centralizer hG hD S
  have hclosed (S : Set (KacMatrixGroup K n)) : MatrixZariskiClosed (H S) := by
    obtain ⟨P, _, hP⟩ := hH S
    exact matrixZariskiClosed_of_isAlgebraic ⟨P, hP⟩
  have hJ (S : Set (KacMatrixGroup K n)) : MatrixZariskiClosed (J S) ∧ @IsIrreducible _ (matrixZariski (J S)) Set.univ :=
    matrixZariskiClosed_irreducible_matrixIdentityComponent (hclosed S)
  have hle (S : Set (KacMatrixGroup K n)) : J S ≤ G := (matrixIdentityComponent_le (H S)).trans inf_le_left
  let d (S : Set (KacMatrixGroup K n)) := matrixSubgroupCoheight (J S) (hJ S).2
  let f : KacMatrixGroup K n →* KacMatrixGroup K n := Matrix.GeneralLinearGroup.map F.toRingHom
  have hind (m : ℕ) : ∀ S : Set (KacMatrixGroup K n), d S = m → (J S).map f = J S →
      matrixRationalUnipotentCount p F.toRingHom (J S) = matrixRationalTorusWeightSum p F.toRingHom (J S) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hm hstable
      apply matrixRationalUnipotentCount_eq_torusWeightSum_of_centralizers hp F hq hF
        (J S) (hJ S).1 (hJ S).2 hstable
      · exact fun L hL => hcover L (hL.trans (hle S))
      · exact fun L hL => hconj L (hL.trans (hle S))
      · intro s u hu hpu
        exact unipotent_mem_matrixIdentityComponent_inf_centralizer (Or.inr hlarge) (hH S)
          hD {s} hu ((isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) u).mpr hpu)
      · intro s hs hsF _ hnoncentral
        let M := J S ⊓ Subgroup.centralizer ({s} : Set (KacMatrixGroup K n))
        have he : J (insert s S) = matrixIdentityComponent M := by
          change matrixIdentityComponent (G ⊓ Subgroup.centralizer (insert s S)) =
            matrixIdentityComponent (matrixIdentityComponent (G ⊓ Subgroup.centralizer S) ⊓
              Subgroup.centralizer ({s} : Set (KacMatrixGroup K n)))
          rw [matrixIdentityComponent_inf_eq, inf_assoc, matrixCentralizer_insert]
        have hM : M.map f = M := by
          change ((J S) ⊓ Subgroup.centralizer ({s} : Set (KacMatrixGroup K n))).map
              (Matrix.GeneralLinearGroup.map F.toRingHom) = M
          rw [matrixCentralizer_map_entries, hstable, Set.image_singleton, hsF]
        have hstable' : (J (insert s S)).map f = J (insert s S) := by
          rw [he]
          exact (matrixIdentityComponent_map_entries F M).trans (congrArg matrixIdentityComponent hM)
        have hle' : J (insert s S) ≤ J S := by
          rw [he]
          exact (matrixIdentityComponent_le M).trans inf_le_left
        have hlt : J (insert s S) < J S := by
          apply lt_of_le_of_ne hle'
          intro heq
          apply hnoncentral
          refine Subgroup.mem_centralizer_iff.mpr fun g hg => ?_
          have hg' : g ∈ J (insert s S) := heq.symm ▸ hg
          have hgM := matrixIdentityComponent_le M (he ▸ hg')
          exact Subgroup.mem_centralizer_singleton_iff.mp hgM.2
        have hdim : d (insert s S) < m := by
          rw [← hm]
          exact matrixSubgroupCoheight_lt_of_lt (hJ _).1 (hJ _).2 (hJ _).2 hlt
        have hrec := ih _ hdim (insert s S) rfl hstable'
        rw [he] at hrec
        exact hrec
  exact hind (d S) S rfl hSF

end WeightedTori

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open scoped BigOperators

section RationalIncidence

variable {K : Type} [Field K] {n : ℕ}

/-- The rational vectors in the geometric coordinate space. -/
def MatrixRationalVectors (F : K →+* K) (n : ℕ) := {x : Fin n → K // F ∘ x = x}

theorem finite_matrixRationalVectors {q : ℕ} (F : K →+* K) (hq : 1 < q)
    (hF : ∀ a : K, F a = a ^ q) : Finite (MatrixRationalVectors F n) := by
  let := finite_frobeniusFixedField F hq hF
  exact Finite.of_equiv _ (frobeniusFixedVectorEquiv F n).symm

theorem coordinateAction_map_entries (F : K →+* K) (dual : Bool)
    (g : KacMatrixGroup K n) (x : Fin n → K) :
    F ∘ coordinateAction dual g x =
      coordinateAction dual (Matrix.GeneralLinearGroup.map F g) (F ∘ x) := by
  funext i
  cases dual
  · exact F.map_mulVec g.val x i
  · exact F.map_mulVec (g⁻¹).val.transpose x i

theorem coordinateStabilizer_map_entries_of_fixedVector (F : K ≃+* K)
    {G : Subgroup (KacMatrixGroup K n)} (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (dual : Bool) (x : MatrixRationalVectors F.toRingHom n) :
    (coordinateStabilizer G dual x.1).map (Matrix.GeneralLinearGroup.map F.toRingHom) =
      coordinateStabilizer G dual x.1 := by
  let f : KacMatrixGroup K n →* KacMatrixGroup K n := Matrix.GeneralLinearGroup.map F.toRingHom
  ext a
  have hf (g : KacMatrixGroup K n) : coordinateAction dual (f g) x.1 = x.1 ↔ coordinateAction dual g x.1 = x.1 := by
    calc
      _ ↔ F.toRingHom ∘ coordinateAction dual g x.1 = F.toRingHom ∘ x.1 := by
        rw [coordinateAction_map_entries, x.2]
      _ ↔ _ := ⟨fun h => funext fun i => F.injective (congrFun h i), congrArg (F.toRingHom ∘ ·)⟩
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hGF.le ⟨g, hg.1, rfl⟩, (hf g).mpr hg.2⟩
  · intro ha
    have ha' : a ∈ G.map f := hGF.ge ha.1
    obtain ⟨g, hg, rfl⟩ := ha'
    exact ⟨g, ⟨hg, (hf g).mp ha.2⟩, rfl⟩

/-- Count pairs of a rational unipotent element centralizing the torus
and a rational vector fixed by both the torus and that element. -/
noncomputable def matrixTorusIncidenceCount (p : ℕ) (F : K →+* K)
    (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) (T : Subgroup (KacMatrixGroup K n)) : ℕ :=
  Nat.card (Σ u : {u : matrixRationalSubgroup F (G ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n))) //
      IsPrimePowerOrder p (u : KacMatrixGroup K n)},
    {x : MatrixRationalVectors F n // T ≤ coordinateStabilizer G dual x.1 ∧
      coordinateAction dual u.1.1 x.1 = x.1})

set_option maxHeartbeats 500000 in
/-- For a Frobenius-stable geometric torus, the two rational incidence counts
agree by transposing the common fixed-space projection. -/
theorem matrixTorusIncidenceCount_eq_dual {p q : ℕ}
    (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    {G T : Subgroup (KacMatrixGroup K n)} (hle : T ≤ G) (hT : IsMatrixTorus T)
    (hTF : T.map (Matrix.GeneralLinearGroup.map F.toRingHom) = T) :
    matrixTorusIncidenceCount p F.toRingHom G false T =
      matrixTorusIncidenceCount p F.toRingHom G true T := by
  classical
  let E := F.toRingHom.eqLocusField (RingHom.id K)
  let ι : E →+* K := E.subtype
  let : Finite E := finite_frobeniusFixedField F.toRingHom hq hF
  let B := Units.val '' (T : Set (KacMatrixGroup K n))
  let U := {u : matrixRationalSubgroup F.toRingHom (G ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n))) //
    IsPrimePowerOrder p (u : KacMatrixGroup K n)}
  let : Finite (matrixRationalSubgroup F.toRingHom (G ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n)))) :=
    finite_matrixRationalSubgroup F.toRingHom hq hF _
  let : Fintype U := Fintype.ofFinite U
  let : Finite (MatrixRationalVectors F.toRingHom n) := finite_matrixRationalVectors F.toRingHom hq hF
  have hι (a : K) : F a = a ↔ a ∈ Set.range ι :=
    ⟨fun h => ⟨⟨a, h⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact b.2⟩
  have hB : F.mapMatrix '' B = B := by
    calc
      _ = Units.val '' (T.map (Matrix.GeneralLinearGroup.map F.toRingHom) : Set (KacMatrixGroup K n)) := by
        change F.mapMatrix '' (Units.val '' (T : Set (KacMatrixGroup K n))) =
          Units.val '' (Matrix.GeneralLinearGroup.map F.toRingHom '' (T : Set (KacMatrixGroup K n)))
        rw [Set.image_image, Set.image_image]
        rfl
      _ = _ := by rw [hTF]
  obtain ⟨P, hP⟩ := hT.diagonal
  have hp (b : Matrix (Fin n) (Fin n) K) (hb : b ∈ B) (i j : Fin n) (hij : i ≠ j) :
      (P.inv * b * P.val) i j = 0 := by
    obtain ⟨t, ht, rfl⟩ := hb
    exact (mem_matrixDiagonalEmbedding_range_iff P t).mp (hP ht) i j hij
  have hfixed (u : U) (dual : Bool) :
      Nat.card {x : MatrixRationalVectors F.toRingHom n //
        T ≤ coordinateStabilizer G dual x.1 ∧ coordinateAction dual u.1.1 x.1 = x.1} =
      let b := frobeniusFixedGeneralLinearEquiv F.toRingHom n ⟨u.1.1, u.1.2.2⟩
      Nat.card {v : Fin n → E // (∀ a ∈ B,
        (if dual then a.transpose else a).mulVec (ι ∘ v) = ι ∘ v) ∧
        (if dual then b.val.transpose else b.val).mulVec v = v} := by
    let b := frobeniusFixedGeneralLinearEquiv F.toRingHom n ⟨u.1.1, u.1.2.2⟩
    have hb : ι.mapMatrix (if dual then b.val.transpose else b.val) =
        if dual then u.1.1.val.transpose else u.1.1.val := by
      cases dual <;> rfl
    let e : MatrixRationalVectors F.toRingHom n ≃ (Fin n → E) :=
      frobeniusFixedVectorEquiv F.toRingHom n
    apply Nat.card_congr (e.subtypeEquiv fun x => ?_)
    change (T ≤ coordinateStabilizer G dual x.1 ∧ coordinateAction dual u.1.1 x.1 = x.1) ↔
      (∀ a ∈ B, (if dual then a.transpose else a).mulVec x.1 = x.1) ∧
      (if dual then b.val.transpose else b.val).mulVec (e x) = e x
    apply and_congr
    · constructor
      · rintro h a ⟨t, ht, rfl⟩
        exact (fixedBy_coe_matrix_iff dual t x.1).mpr (h ht).2
      · intro h t ht
        exact ⟨hle ht, (fixedBy_coe_matrix_iff dual t x.1).mp (h t.val ⟨t, ht, rfl⟩)⟩
    · rw [← fixedBy_coe_matrix_iff, ← hb, funext_iff, funext_iff]
      apply forall_congr' fun i => ?_
      change ((((if dual then b.val.transpose else b.val) : Matrix (Fin n) (Fin n) E).map ι).mulVec (ι ∘ e x)) i =
        ι (e x i) ↔ _
      rw [← ι.map_mulVec, ι.injective.eq_iff]
  unfold matrixTorusIncidenceCount
  change Nat.card (Σ u : U, _) = Nat.card (Σ u : U, _)
  rw [Nat.card_sigma, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro u _
  rw [hfixed u false, hfixed u true]
  let b := frobeniusFixedGeneralLinearEquiv F.toRingHom n ⟨u.1.1, u.1.2.2⟩
  refine card_fixedSpaces_eq_transpose_of_simultaneousDiagonal ι F hι B P hp hB b.val ?_
  rintro _ ⟨t, ht, rfl⟩
  have hu := Subgroup.mem_centralizer_iff.mp u.1.2.1.2 t ht
  exact congrArg Units.val hu

/-- Count the torus incidence by its rational vectors. The polynomial paths
ensure that the unipotents in each stabilizer centralizer are connected. -/
theorem matrixTorusIncidenceCount_eq_sum_unipotents
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K →+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (dual : Bool) (T : Subgroup (KacMatrixGroup K n))
    [Fintype (MatrixRationalVectors F n)]
    [DecidablePred (fun x : MatrixRationalVectors F n => T ≤ coordinateStabilizer G dual x.1)] :
    matrixTorusIncidenceCount p F G dual T =
      ∑ x : MatrixRationalVectors F n,
        if T ≤ coordinateStabilizer G dual x.1 then
          matrixRationalUnipotentCount p F (matrixConnectedCentralizer (coordinateStabilizer G dual x.1) T)
        else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let X := MatrixRationalVectors F n
  let C := Subgroup.centralizer (T : Set (KacMatrixGroup K n))
  let U := {u : matrixRationalSubgroup F (G ⊓ C) // IsPrimePowerOrder p (u : KacMatrixGroup K n)}
  let : Finite (matrixRationalSubgroup F (G ⊓ C)) :=
    finite_matrixRationalSubgroup F hq hF _
  let P (x : X) (u : U) := T ≤ coordinateStabilizer G dual x.1 ∧
    coordinateAction dual u.1.1 x.1 = x.1
  let e : (Σ u : U, {x : X // P x u}) ≃ (Σ x : X, {u : U // P x u}) :=
    { toFun := fun y => ⟨y.2.1, ⟨y.1, y.2.2⟩⟩
      invFun := fun y => ⟨y.2.1, ⟨y.1, y.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (Nat.card_congr e).trans (Nat.card_sigma.trans ?_)
  apply Finset.sum_congr rfl
  intro x _
  by_cases hT : T ≤ coordinateStabilizer G dual x.1
  · rw [if_pos hT]
    let S := coordinateStabilizer G dual x.1
    let J := matrixIdentityComponent (S ⊓ C)
    have hs : HasEquationsOfDegree (S ⊓ C) D :=
      hasEquationsOfDegree_inf_centralizer
        (hasEquationsOfDegree_coordinateStabilizer hG hD dual x.1) hD T
    have hu (u : {u : U // P x u}) : u.1.1.1 ∈ J :=
      mem_matrixIdentityComponent_of_unipotent (Or.inr hlarge) hs
        ⟨⟨u.1.1.2.1.1, u.2.2⟩, u.1.1.2.1.2⟩
        ((isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) u.1.1.1).mpr u.1.2)
    have hj (u : J) : u.1 ∈ S ⊓ C := matrixIdentityComponent_le _ u.2
    exact Nat.card_congr
      { toFun := fun u => ⟨⟨u.1.1.1, hu u, u.1.1.2.2⟩, u.1.2⟩
        invFun := fun u =>
          let h := hj ⟨u.1.1, u.1.2.1⟩
          ⟨⟨⟨u.1.1, ⟨h.1.1, h.2⟩, u.1.2.2⟩, u.2⟩, ⟨hT, h.1.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · rw [if_neg hT]
    let : IsEmpty {u : U // P x u} := ⟨fun u => hT u.2.1⟩
    exact Nat.card_of_isEmpty

/-- Expand the torus incidence using the weighted count in the connected
centralizer of the torus in each vector stabilizer. -/
theorem matrixTorusIncidenceCount_eq_sum_torusWeights
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K ≃+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hcover : MatrixSemisimpleContainment p G) (hconj : MatrixMaximalToriConjugate G)
    (dual : Bool) (T : Subgroup (KacMatrixGroup K n))
    (hTF : T.map (Matrix.GeneralLinearGroup.map F.toRingHom) = T)
    [Fintype (MatrixRationalVectors F.toRingHom n)]
    [DecidablePred (fun x : MatrixRationalVectors F.toRingHom n => T ≤ coordinateStabilizer G dual x.1)] :
    matrixTorusIncidenceCount p F.toRingHom G dual T =
      ∑ x : MatrixRationalVectors F.toRingHom n,
        if T ≤ coordinateStabilizer G dual x.1 then
          matrixRationalTorusWeightSum p F.toRingHom (matrixConnectedCentralizer (coordinateStabilizer G dual x.1) T)
        else 0 := by
  rw [matrixTorusIncidenceCount_eq_sum_unipotents hp F.toRingHom hq hF G hG hD hlarge dual T]
  apply Finset.sum_congr rfl
  intro x _
  by_cases ht : T ≤ coordinateStabilizer G dual x.1
  · rw [if_pos ht, if_pos ht]
    let S := coordinateStabilizer G dual x.1
    have hS : HasEquationsOfDegree S D := hasEquationsOfDegree_coordinateStabilizer hG hD dual x.1
    have hs : S ≤ G := fun _ ha => ha.1
    have hStable : (S ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n))).map (Matrix.GeneralLinearGroup.map F.toRingHom) =
        S ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
      rw [matrixCentralizer_map_entries, coordinateStabilizer_map_entries_of_fixedVector F hGF dual x]
      change S ⊓ Subgroup.centralizer (T.map (Matrix.GeneralLinearGroup.map F.toRingHom) : Set (KacMatrixGroup K n)) = _
      rw [hTF]
    have hcStable := (matrixIdentityComponent_map_entries F (S ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n)))).trans
      (congrArg matrixIdentityComponent hStable)
    exact matrixRationalUnipotentCount_eq_torusWeightSum hp F hq hF S hS hD hlarge
      (fun J hJ => hcover J (hJ.trans hs)) (fun J hJ => hconj J (hJ.trans hs)) T hcStable
  · rw [if_neg ht, if_neg ht]

/-- A maximal torus of the connected centralizer of a torus is a maximal
torus of the original group containing that torus. -/
theorem isMatrixMaximalTorus_matrixConnectedCentralizer_iff
    [IsAlgClosed K] {S T U : Subgroup (KacMatrixGroup K n)} (hS : MatrixZariskiClosed S)
    (hT : IsMatrixTorus T) (hTS : T ≤ S) :
    IsMatrixMaximalTorus (matrixConnectedCentralizer S T) U ↔
      IsMatrixMaximalTorus S U ∧ T ≤ U := by
  let C := S ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n))
  let J := matrixIdentityComponent C
  have hTC : T ≤ C := le_inf hTS (fun _t ht =>
    Subgroup.mem_centralizer_iff.mpr fun _s hs => (isMatrixTorus_commute hT hs ht).eq)
  have hTJ := le_matrixIdentityComponent_of_irreducible hTC hT.irreducible
  have hJ := (matrixZariskiClosed_irreducible_matrixIdentityComponent
    (matrixZariskiClosed_inf hS (matrixZariskiClosed_centralizer (T : Set (KacMatrixGroup K n))))).1
  constructor
  · intro hU
    have hcent : ∀ t ∈ T, ∀ g ∈ J, Commute t g := fun t ht g hg =>
      Subgroup.mem_centralizer_iff.mp (matrixIdentityComponent_le C hg).2 t ht
    have hTU := le_matrixMaximalTorus_of_central hJ hT hTJ hU hcent
    have hUS : U ≤ S := hU.1.trans ((matrixIdentityComponent_le C).trans inf_le_left)
    exact ⟨(isMatrixMaximalTorus_iff_of_centralizer_intersection hU.2.1 hUS hTU).mp hU, hTU⟩
  · rintro ⟨hU, hTU⟩
    exact (isMatrixMaximalTorus_iff_of_centralizer_intersection hU.2.1 hU.1 hTU).mpr hU

/-- Rational geometric tori can be compared by their underlying subgroups. -/
def MatrixRationalTori (F : K →+* K) (G : Subgroup (KacMatrixGroup K n)) :=
  {T : Subgroup (KacMatrixGroup K n) // T ≤ G ∧ IsMatrixTorus T ∧ T.map (Matrix.GeneralLinearGroup.map F) = T}

private theorem isMatrixMaximalTorus_matrixIdentityComponent_iff
    {S T : Subgroup (KacMatrixGroup K n)} :
    IsMatrixMaximalTorus (matrixIdentityComponent S) T ↔ IsMatrixMaximalTorus S T := by
  have hle (U : Subgroup (KacMatrixGroup K n)) (hU : U ≤ S) (ht : IsMatrixTorus U) :
      U ≤ matrixIdentityComponent S := le_matrixIdentityComponent_of_irreducible hU ht.irreducible
  constructor
  · intro hT
    exact ⟨hT.1.trans (matrixIdentityComponent_le S), hT.2.1,
      fun U hU hu hTU => hT.2.2 U (hle U hU hu) hu hTU⟩
  · intro hT
    exact ⟨hle T hT.1 hT.2.1, hT.2.1, fun U hU hu hTU =>
      hT.2.2 U (hU.trans (matrixIdentityComponent_le S)) hu hTU⟩

/-- Only finitely many rational tori occur as maximal tori of any of the
rational vector or covector stabilizers. -/
theorem finite_rationalTori_maximal_in_coordinateStabilizers
    [IsAlgClosed K] {q D : ℕ} (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hconj : MatrixMaximalToriConjugate G) :
    {T : MatrixRationalTori F.toRingHom G | ∃ (dual : Bool) (x : MatrixRationalVectors F.toRingHom n),
      IsMatrixMaximalTorus (coordinateStabilizer G dual x.1) T.1}.Finite := by
  classical
  let X := Bool × MatrixRationalVectors F.toRingHom n
  let : Finite (MatrixRationalVectors F.toRingHom n) := finite_matrixRationalVectors F.toRingHom hq hF
  let P (x : X) := {T : MatrixRationalTori F.toRingHom G |
    IsMatrixMaximalTorus (coordinateStabilizer G x.1 x.2.1) T.1}
  have hf (x : X) : (P x).Finite := by
    let S := coordinateStabilizer G x.1 x.2.1
    let J := matrixIdentityComponent S
    have hs : MatrixZariskiClosed S := by
      obtain ⟨E, _, hE⟩ := hasEquationsOfDegree_coordinateStabilizer hG hD x.1 x.2.1
      exact matrixZariskiClosed_of_isAlgebraic ⟨E, hE⟩
    have hJi := matrixZariskiClosed_irreducible_matrixIdentityComponent hs
    have hJF := (matrixIdentityComponent_map_entries F S).trans
      (congrArg matrixIdentityComponent (coordinateStabilizer_map_entries_of_fixedVector F hGF x.1 x.2))
    have hle : J ≤ G := (matrixIdentityComponent_le S).trans (fun _ hg => hg.1)
    let : Finite (RationalMatrixMaximalTori F.toRingHom J) :=
      (finite_and_card_rationalMatrixMaximalTori F hq hF J hJi.1 hJi.2 hJF
        (hconj J hle hJi.1 hJi.2)).1
    let e (T : P x) : RationalMatrixMaximalTori F.toRingHom J :=
      ⟨T.1.1, isMatrixMaximalTorus_matrixIdentityComponent_iff.mpr T.2, T.1.2.2.2⟩
    let : Finite (P x) := Finite.of_injective e (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun t : RationalMatrixMaximalTori F.toRingHom J => t.1) h)))
    exact Set.toFinite _
  have he : {T : MatrixRationalTori F.toRingHom G | ∃ (dual : Bool) (x : MatrixRationalVectors F.toRingHom n),
      IsMatrixMaximalTorus (coordinateStabilizer G dual x.1) T.1} = ⋃ x : X, P x := by
    ext T
    constructor
    · rintro ⟨dual, x, h⟩
      exact Set.mem_iUnion.mpr ⟨(dual, x), h⟩
    · intro h
      obtain ⟨⟨dual, x⟩, hx⟩ := Set.mem_iUnion.mp h
      exact ⟨dual, x, hx⟩
  rw [he]
  exact Set.finite_iUnion hf

/-- The contribution of one torus at the vectors whose stabilizer has it
as a maximal torus. -/
noncomputable def matrixMaximalTorusIncidenceWeight (p : ℕ) (F : K →+* K)
    (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) (T : Subgroup (KacMatrixGroup K n)) [Fintype (MatrixRationalVectors F n)] : ℕ := by
  classical
  exact ∑ x : MatrixRationalVectors F n, if IsMatrixMaximalTorus (coordinateStabilizer G dual x.1) T then
    matrixRationalUnipotentCount p F (matrixConnectedCentralizer (coordinateStabilizer G dual x.1) T)
    else 0

set_option maxHeartbeats 600000 in
/-- Reindex the weighted stabilizer count over a finite list of containing tori. -/
theorem matrixTorusIncidenceCount_eq_sum_maximal
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K ≃+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hcover : MatrixSemisimpleContainment p G) (hconj : MatrixMaximalToriConjugate G)
    (dual : Bool) (T : MatrixRationalTori F.toRingHom G)
    [Fintype (MatrixRationalVectors F.toRingHom n)]
    (upper : Finset (MatrixRationalTori F.toRingHom G))
    (hle : ∀ U ∈ upper, T.1 ≤ U.1)
    (hmem : ∀ (x : MatrixRationalVectors F.toRingHom n) (U : MatrixRationalTori F.toRingHom G),
      T.1 ≤ U.1 → IsMatrixMaximalTorus (coordinateStabilizer G dual x.1) U.1 → U ∈ upper) :
    matrixTorusIncidenceCount p F.toRingHom G dual T.1 =
      ∑ U ∈ upper, matrixMaximalTorusIncidenceWeight p F.toRingHom G dual U.1 := by
  classical
  rw [matrixTorusIncidenceCount_eq_sum_torusWeights hp F hq hF G hG hD hlarge hGF hcover hconj dual T.1 T.2.2.2]
  unfold matrixMaximalTorusIncidenceWeight
  rw [Finset.sum_comm (s := upper)]
  apply Finset.sum_congr rfl
  intro x _
  let S := coordinateStabilizer G dual x.1
  let R := MatrixRationalTori F.toRingHom G
  let w (U : R) := matrixRationalUnipotentCount p F.toRingHom (matrixConnectedCentralizer S U.1)
  change (if T.1 ≤ S then matrixRationalTorusWeightSum p F.toRingHom (matrixConnectedCentralizer S T.1) else 0) =
    ∑ U ∈ upper, if IsMatrixMaximalTorus S U.1 then w U else 0
  by_cases hTS : T.1 ≤ S
  · rw [if_pos hTS, ← Finset.sum_filter]
    have hS : MatrixZariskiClosed S := by
      obtain ⟨E, _, hE⟩ := hasEquationsOfDegree_coordinateStabilizer hG hD dual x.1
      exact matrixZariskiClosed_of_isAlgebraic ⟨E, hE⟩
    let J := matrixConnectedCentralizer S T.1
    let V := RationalMatrixMaximalTori F.toRingHom J
    have hmax (U : Subgroup (KacMatrixGroup K n)) : IsMatrixMaximalTorus J U ↔ IsMatrixMaximalTorus S U ∧ T.1 ≤ U :=
      isMatrixMaximalTorus_matrixConnectedCentralizer_iff hS T.2.2.1 hTS
    have hSG : S ≤ G := fun _ hg => hg.1
    let e : V ↪ R :=
      ⟨fun U => ⟨U.1, ((hmax U.1).mp U.2.1).1.1.trans hSG,
          U.2.1.2.1, U.2.2⟩,
        fun _ _ h => Subtype.ext (congrArg (fun t : R => t.1) h)⟩
    let f := upper.filter (fun U => IsMatrixMaximalTorus S U.1)
    have he (U : V) : e U ∈ f := by
      obtain ⟨hUS, hTU⟩ := (hmax U.1).mp U.2.1
      exact Finset.mem_filter.mpr ⟨hmem x (e U) hTU hUS, hUS⟩
    let : Finite V := Finite.of_injective (fun U => (⟨e U, he U⟩ : f))
      (fun _ _ h => e.injective (congrArg (fun t : f => t.1) h))
    let : Fintype V := Fintype.ofFinite V
    have hf : f = Finset.univ.map e := by
      ext U
      constructor
      · intro hU
        obtain ⟨hUp, hUmax⟩ := Finset.mem_filter.mp hU
        let U' : V := ⟨U.1, (hmax U.1).mpr ⟨hUmax, hle U hUp⟩, U.2.2.2⟩
        exact Finset.mem_map.mpr ⟨U', Finset.mem_univ U', Subtype.ext rfl⟩
      · rintro hU
        obtain ⟨U', _, rfl⟩ := Finset.mem_map.mp hU
        exact he U'
    change matrixRationalTorusWeightSum p F.toRingHom J = ∑ U ∈ f, w U
    rw [hf, Finset.sum_map]
    have hfinite (U : V) : Finite (matrixRationalSubgroup F.toRingHom
        (matrixConnectedCentralizer J U.1)) :=
      finite_matrixRationalSubgroup F.toRingHom hq hF _
    let : ∀ U : V, Finite {g : matrixRationalSubgroup F.toRingHom
        (matrixConnectedCentralizer J U.1) // IsPrimePowerOrder p (g : KacMatrixGroup K n)} :=
      fun U => by
        let := hfinite U
        infer_instance
    unfold matrixRationalTorusWeightSum
    rw [Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro U _
    change matrixRationalUnipotentCount p F.toRingHom (matrixConnectedCentralizer J U.1) =
      matrixRationalUnipotentCount p F.toRingHom (matrixConnectedCentralizer S U.1)
    exact congrArg (matrixRationalUnipotentCount p F.toRingHom)
      (matrixIdentityComponent_centralizer_inf_of_le S ((hmax U.1).mp U.2.1).2)
  · rw [if_neg hTS]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro U hU
    exact if_neg (fun h => hTS ((hle U hU).trans h.1))

/-- Descend through the finite collection of rational stabilizer tori to
compare each maximal-torus contribution. -/
theorem matrixMaximalTorusIncidenceWeight_eq_dual
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K ≃+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hcover : MatrixSemisimpleContainment p G) (hconj : MatrixMaximalToriConjugate G)
    [Fintype (MatrixRationalVectors F.toRingHom n)] (T : MatrixRationalTori F.toRingHom G) :
    matrixMaximalTorusIncidenceWeight p F.toRingHom G false T.1 =
      matrixMaximalTorusIncidenceWeight p F.toRingHom G true T.1 := by
  classical
  let R := MatrixRationalTori F.toRingHom G
  let support := (finite_rationalTori_maximal_in_coordinateStabilizers F hq hF G hG hD hGF hconj).toFinset
  let upper (T : R) := insert T (support.filter fun U => T.1 ≤ U.1)
  have hle (T U : R) (h : U ∈ upper T) : T.1 ≤ U.1 := by
    rcases Finset.mem_insert.mp h with rfl | hm
    · exact le_rfl
    · exact (Finset.mem_filter.mp hm).2
  let d (T : R) := matrixSubgroupCoheight T.1 T.2.2.1.irreducible
  let remaining (T : R) := Nat.card (MatrixPairIndices n) - d T
  let w (dual : Bool) (T : R) := matrixMaximalTorusIncidenceWeight p F.toRingHom G dual T.1
  have hs (dual : Bool) (T : R) : matrixTorusIncidenceCount p F.toRingHom G dual T.1 =
      ∑ U ∈ upper T, w dual U := by
    apply matrixTorusIncidenceCount_eq_sum_maximal hp F hq hF G hG hD hlarge hGF hcover hconj
      dual T (upper T) (hle T)
    intro x U hTU hU
    have hUmem : U ∈ support := by
      dsimp only [support]
      rw [Set.Finite.mem_toFinset]
      exact ⟨dual, x, hU⟩
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hUmem, hTU⟩))
  have hr (T U : R) (hm : U ∈ upper T) (hne : U ≠ T) : remaining U < remaining T := by
    have hlt : d T < d U := matrixSubgroupCoheight_lt_of_lt T.2.2.1.closed
      T.2.2.1.irreducible U.2.2.1.irreducible
      (lt_of_le_of_ne (hle T U hm) (fun e => hne (Subtype.ext e.symm)))
    have hb : d U ≤ Nat.card (MatrixPairIndices n) :=
      matrixSubgroupCoheight_le _ U.2.2.1.irreducible
    change Nat.card (MatrixPairIndices n) - d U < Nat.card (MatrixPairIndices n) - d T
    omega
  have heq := eq_of_sum_eq_over_larger_tori remaining upper (w false) (w true)
    (fun T => Finset.mem_insert_self _ _) hr
    (fun T => (hs false T).symm.trans
      ((matrixTorusIncidenceCount_eq_dual F hq hF T.2.1 T.2.2.1 T.2.2.2).trans (hs true T)))
  exact congrFun heq T

/-- Count rational quasifree vectors together with rational unipotents in
their stabilizers. -/
noncomputable def matrixQuasifreeIncidenceCount (p : ℕ) (F : K →+* K)
    (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) [Fintype (MatrixRationalVectors F n)] : ℕ := by
  classical
  exact ∑ x : MatrixRationalVectors F n,
    if S_mo_289073.IsQuasifree G (coordinateAction dual) x.1 then
      matrixRationalUnipotentCount p F (matrixIdentityComponent (coordinateStabilizer G dual x.1))
    else 0

/-- The finite-field quasifree incidence comparison follows from
semisimple containment and geometric maximal-torus conjugacy. -/
theorem matrixQuasifreeIncidenceCount_eq_dual
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K ≃+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hcover : MatrixSemisimpleContainment p G) (hconj : MatrixMaximalToriConjugate G)
    [Fintype (MatrixRationalVectors F.toRingHom n)] :
    matrixQuasifreeIncidenceCount p F.toRingHom G false =
      matrixQuasifreeIncidenceCount p F.toRingHom G true := by
  classical
  let T : MatrixRationalTori F.toRingHom G := ⟨⊥, bot_le, isMatrixTorus_bot, Subgroup.map_bot _⟩
  have he (dual : Bool) : matrixQuasifreeIncidenceCount p F.toRingHom G dual =
      matrixMaximalTorusIncidenceWeight p F.toRingHom G dual T.1 := by
    unfold matrixQuasifreeIncidenceCount matrixMaximalTorusIncidenceWeight
    apply Finset.sum_congr rfl
    intro x _
    let S := coordinateStabilizer G dual x.1
    have hS : MatrixZariskiClosed S := by
      obtain ⟨E, _, hE⟩ := hasEquationsOfDegree_coordinateStabilizer hG hD dual x.1
      exact matrixZariskiClosed_of_isAlgebraic ⟨E, hE⟩
    have ht : S_mo_289073.IsQuasifree G (coordinateAction dual) x.1 ↔ IsMatrixMaximalTorus S T.1 := by
      rw [isQuasifree_iff_all_matrixTori_trivial G dual x.1 hS]
      exact ⟨fun h => ⟨bot_le, isMatrixTorus_bot, fun U hU hUt _ => h U hU hUt⟩,
        fun h U hU hUt => h.2.2 U hU hUt bot_le⟩
    have hC : matrixConnectedCentralizer S T.1 = matrixIdentityComponent S := by
      change matrixIdentityComponent (S ⊓ Subgroup.centralizer ((⊥ : Subgroup (KacMatrixGroup K n)) : Set (KacMatrixGroup K n))) = _
      have hbot : Subgroup.centralizer ((⊥ : Subgroup (KacMatrixGroup K n)) : Set (KacMatrixGroup K n)) = ⊤ := by
        apply top_unique
        intro g _
        apply Subgroup.mem_centralizer_iff.mpr
        intro a ha
        change a ∈ (⊥ : Subgroup (KacMatrixGroup K n)) at ha
        rw [Subgroup.mem_bot.mp ha, one_mul, mul_one]
      rw [hbot, inf_top_eq]
    by_cases h : IsMatrixMaximalTorus S T.1
    · rw [if_pos (ht.mpr h), if_pos h, hC]
    · rw [if_neg (ht.not.mpr h), if_neg h]
  rw [he false, he true]
  exact matrixMaximalTorusIncidenceWeight_eq_dual hp F hq hF G hG hD hlarge hGF hcover hconj T

end RationalIncidence

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open scoped BigOperators

section QuasifreeStabilizers

variable {K : Type} [Field K] {n : ℕ}

/-- For a quasifree stabilizer in large characteristic, its identity
component consists exactly of the prime-power-order elements. -/
theorem mem_matrixIdentityComponent_coordinateStabilizer_iff_of_quasifree
    {p D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (hlarge : (D + 1) * n < p) (hcover : MatrixSemisimpleContainment p G)
    (dual : Bool) {x : Fin n → K} (hx : S_mo_289073.IsQuasifree G (coordinateAction dual) x)
    {g : KacMatrixGroup K n} (hg : g ∈ coordinateStabilizer G dual x) (hfin : IsOfFinOrder g) :
    g ∈ matrixIdentityComponent (coordinateStabilizer G dual x) ↔ IsPrimePowerOrder p g := by
  let : Fact p.Prime := ⟨hp⟩
  let S := coordinateStabilizer G dual x
  let C := matrixIdentityComponent S
  have hd : HasEquationsOfDegree S D := hasEquationsOfDegree_coordinateStabilizer hG hD dual x
  have hs : MatrixZariskiClosed S := by
    obtain ⟨E, _, hE⟩ := hd
    exact matrixZariskiClosed_of_isAlgebraic ⟨E, hE⟩
  have hC := matrixZariskiClosed_irreducible_matrixIdentityComponent hs
  have hCG : C ≤ G := (matrixIdentityComponent_le S).trans (fun _ hs => hs.1)
  have ht : ∀ T ≤ C, IsMatrixTorus T → T = ⊥ := fun T hT hTor =>
    (isQuasifree_iff_all_matrixTori_trivial G dual x hs).mp hx T
      (hT.trans (matrixIdentityComponent_le S)) hTor
  constructor
  · intro h
    let v : C := ⟨g, h⟩
    have hv : IsOfFinOrder v := C.subtype_injective.isOfFinOrder_iff.mp hfin
    have hc (s : C) (hs : p.Coprime (orderOf s)) :
        ∃ T ≤ C, IsMatrixTorus T ∧ s.1 ∈ T := by
      apply hcover C hCG hC.1 hC.2 s.1 s.2
      change p.Coprime (orderOf (C.subtype s))
      rwa [orderOf_injective C.subtype C.subtype_injective]
    obtain ⟨k, hk⟩ := isPrimePowerOrder_of_torusFree_of_semisimple_containment hp C ht hc v hv
    exact ⟨k, congrArg Subtype.val hk⟩
  · intro hu
    exact mem_matrixIdentityComponent_of_unipotent (Or.inr hlarge) hd hg
      ((isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) g).mpr hu)

/-- Recover the rational quasifree incidence as a set of pairs for the
fixed-orbit form of Lang counting. -/
theorem matrixQuasifreeIncidenceCount_eq_card_pair
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K →+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (dual : Bool) [Fintype (MatrixRationalVectors F n)] :
    matrixQuasifreeIncidenceCount p F G dual =
      Nat.card {z : (Fin n → K) × KacMatrixGroup K n //
        S_mo_289073.IsQuasifree G (coordinateAction dual) z.1 ∧
        F ∘ z.1 = z.1 ∧ Matrix.GeneralLinearGroup.map F z.2 = z.2 ∧
        IsPrimePowerOrder p z.2 ∧ z.2 ∈ coordinateStabilizer G dual z.1} := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let X := MatrixRationalVectors F n
  let P (x : X) := S_mo_289073.IsQuasifree G (coordinateAction dual) x.1
  let J (x : X) := matrixIdentityComponent (coordinateStabilizer G dual x.1)
  let U (x : X) := {g : matrixRationalSubgroup F (J x) // IsPrimePowerOrder p (g : KacMatrixGroup K n)}
  let : ∀ x : X, Finite (U x) := fun x => by
    let := finite_matrixRationalSubgroup F hq hF (J x)
    infer_instance
  have hsum : matrixQuasifreeIncidenceCount p F G dual = Nat.card (Σ x : {x : X // P x}, U x.1) := by
    unfold matrixQuasifreeIncidenceCount
    rw [Nat.card_sigma, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    rfl
  have hj (x : X) (g : KacMatrixGroup K n) (hg : g ∈ coordinateStabilizer G dual x.1)
      (hu : IsPrimePowerOrder p g) : g ∈ J x :=
    mem_matrixIdentityComponent_of_unipotent (Or.inr hlarge)
      (hasEquationsOfDegree_coordinateStabilizer hG hD dual x.1) hg
      ((isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) g).mpr hu)
  exact hsum.trans (Nat.card_congr
    { toFun := fun y => ⟨(y.1.1.1, y.2.1.1), y.1.2, y.1.1.2, y.2.1.2.2, y.2.2,
        matrixIdentityComponent_le _ y.2.1.2.1⟩
      invFun := fun z =>
        let x : X := ⟨z.1.1, z.2.2.1⟩
        ⟨⟨x, z.2.1⟩, ⟨⟨z.1.2, hj x z.1.2 z.2.2.2.2.2 z.2.2.2.2.1, z.2.2.2.1⟩, z.2.2.2.2.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

/-- Entrywise application of a field homomorphism sends the stated
cocharacter to the same cocharacter in the transported basis. -/
theorem matrixCocharacter_map_entries (F : K →+* K) (P : KacMatrixGroup K n) (a : Fin n → ℤ) (t : Kˣ) :
    Matrix.GeneralLinearGroup.map F (matrixCocharacter P a t) =
      matrixCocharacter (Matrix.GeneralLinearGroup.map F P) a (Units.map F.toMonoidHom t) := by
  apply Units.ext
  change (matrixCocharacter P a t).val.map F = _
  rw [matrixCocharacter_val, matrixCocharacter_val, Matrix.map_mul, Matrix.map_mul,
    Matrix.diagonal_map (map_zero F)]
  have h : (fun i => F ((t ^ a i : Kˣ) : K)) =
      fun i => ((Units.map F.toMonoidHom t ^ a i : Kˣ) : K) := by
    funext i
    exact congrArg Units.val (map_zpow (Units.map F.toMonoidHom) t (a i))
  rw [h]
  rfl

/-- Geometric quasifreeness is preserved by every field automorphism
preserving the matrix group. -/
theorem isQuasifree_map_entries_of_preserves
    (F : K ≃+* K) {G : Subgroup (KacMatrixGroup K n)} (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (dual : Bool) {x : Fin n → K} (hx : S_mo_289073.IsQuasifree G (coordinateAction dual) x) :
    S_mo_289073.IsQuasifree G (coordinateAction dual) (F.toRingHom ∘ x) := by
  let R := F.symm.toRingHom
  let f : KacMatrixGroup K n →* KacMatrixGroup K n := Matrix.GeneralLinearGroup.map F.toRingHom
  let r : KacMatrixGroup K n →* KacMatrixGroup K n := Matrix.GeneralLinearGroup.map R
  have hr (g : KacMatrixGroup K n) : r (f g) = g := Units.ext (Matrix.ext fun i j => F.symm_apply_apply (g.val i j))
  have hrG (g : KacMatrixGroup K n) (hg : g ∈ G) : r g ∈ G := by
    obtain ⟨g', hg', rfl⟩ := show g ∈ G.map f from hGF.ge hg
    rw [hr]
    exact hg'
  rintro ⟨P, a, ha, hP⟩
  apply hx
  refine ⟨r P, a, ha, fun t => ?_⟩
  let t' := Units.map F.toRingHom.toMonoidHom t
  obtain ⟨g, hg, he, hfix⟩ := hP t'
  have hco : g = matrixCocharacter P a t' := Units.ext (he.trans (matrixCocharacter_val P a t').symm)
  have ht : Units.map R.toMonoidHom t' = t := Units.ext (F.symm_apply_apply (t : K))
  have he' : r g = matrixCocharacter (r P) a t := by
    change Matrix.GeneralLinearGroup.map R g = _
    rw [hco, matrixCocharacter_map_entries, ht]
  refine ⟨r g, hrG g hg, ?_, ?_⟩
  · rw [he', matrixCocharacter_val]
    rfl
  · have hf : R ∘ (F.toRingHom ∘ x) = x := funext fun i => F.symm_apply_apply (x i)
    have hs := congrArg (R ∘ ·) hfix
    rw [coordinateAction_map_entries, hf] at hs
    exact hs

end QuasifreeStabilizers

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open Polynomial

section ConjugationFiber

variable {K : Type} [Field K] {n : ℕ}

/-- If a commuting perturbation of a matrix is conjugate to it, the order
of the perturbing element divides the order of the original element. -/
theorem pow_orderOf_eq_one_of_commute_mul_isConj (s c : KacMatrixGroup K n)
    (hcomm : Commute s c) (hconj : IsConj (s * c) s) : c ^ orderOf s = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  have he : (MulAut.conj g) (s * c) = s := hg
  have hpow : (s * c) ^ orderOf s = 1 := by
    apply (MulAut.conj g).injective
    rw [map_pow, he, pow_orderOf_eq_one, map_one]
  rwa [hcomm.mul_pow, pow_orderOf_eq_one, one_mul] at hpow

/-- For exponent prime to the characteristic, matrices annihilated by
that exponent have only finitely many characteristic polynomials. -/
theorem finite_charpoly_of_pow_eq_one {p m : ℕ} [CharP K p] [IsAlgClosed K]
    (hp : p.Prime) (hm : 0 < m) (hpm : p.Coprime m) :
    {P : K[X] | ∃ g : KacMatrixGroup K n, g ^ m = 1 ∧ g.val.charpoly = P}.Finite := by
  classical
  let R := {x : K | ((X : K[X]) ^ m - C 1).IsRoot x}
  let : Finite R := (finite_setOfPred_isRoot (X_pow_sub_C_ne_zero hm (1 : K))).to_subtype
  let f (d : Fin n → R) := ∏ i, (X - C ((d i : R) : K))
  apply (Set.finite_range f).subset
  rintro _ ⟨g, hg, rfl⟩
  have hdvd := orderOf_dvd_of_pow_eq_one hg
  have hcop := hpm.coprime_dvd_right hdvd
  obtain ⟨P, hP⟩ := exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute
    (fun _ : Unit => g) (fun _ => isSemisimple_mulVecLin_of_primeToOrder g hcop hp)
    (fun _ _ => Commute.refl g)
  obtain ⟨d, rfl⟩ := hP ()
  have hdm : d ^ m = 1 := matrixDiagonalEmbedding_injective P (by
    rwa [map_pow, map_one])
  have hroot (i : Fin n) : (d i).val ∈ R := by
    have hi := congrArg Units.val (congrFun hdm i)
    change ((d i) ^ m).val = (1 : K) at hi
    rw [Units.val_pow_eq_pow_val] at hi
    change ((X : K[X]) ^ m - C 1).eval (d i).val = 0
    rw [eval_sub, eval_pow, eval_X, eval_C, hi, sub_self]
  refine ⟨fun i => ⟨(d i).val, hroot i⟩, ?_⟩
  symm
  rw [matrixDiagonalEmbedding_val]
  change (P.val * Matrix.diagonal (fun i => (d i).val) * (P⁻¹ : KacMatrixGroup K n).val).charpoly = _
  rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]

/-- The characteristic polynomial of the identity distinguishes it from
every other semisimple matrix. -/
theorem eq_one_of_isSemisimple_of_charpoly_eq_one [IsAlgClosed K]
    (g : KacMatrixGroup K n)
    (hg : Module.End.IsSemisimple (Matrix.mulVecLin g.val))
    (hpoly : g.val.charpoly = (1 : Matrix (Fin n) (Fin n) K).charpoly) : g = 1 := by
  classical
  obtain ⟨P, hP⟩ := exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute
    (fun _ : Unit => g) (fun _ => hg) (fun _ _ => Commute.refl g)
  obtain ⟨d, rfl⟩ := hP ()
  have hprod : (∏ i, (X - C (d i).val)) = (X - 1 : K[X]) ^ n := by
    rw [matrixDiagonalEmbedding_val] at hpoly
    change (P.val * Matrix.diagonal (fun i => (d i).val) * (P⁻¹ : KacMatrixGroup K n).val).charpoly = _ at hpoly
    rwa [Matrix.GeneralLinearGroup.coe_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal,
      Matrix.charpoly_one, Fintype.card_fin] at hpoly
  have hd (i : Fin n) : d i = 1 := by
    have hv := congrArg (Polynomial.eval (d i).val) hprod
    rw [eval_prod] at hv
    have hz : (∏ j, (X - C (d j).val).eval (d i).val) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hz, eval_pow, eval_sub, eval_X, eval_one, eq_comm] at hv
    exact Units.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hv))
  have he : d = 1 := funext hd
  rw [he, map_one]

/-- A characteristic-polynomial coefficient is a polynomial in matrix-pair
coordinates, with the Boolean flag selecting the matrix or its inverse. -/
noncomputable def matrixPairCharpolyCoeff (K : Type) [Field K] (n : ℕ)
    (b : Bool) (j : ℕ) : MvPolynomial (MatrixPairIndices n) K :=
  MvPolynomial.rename (fun ij : Fin n × Fin n => (b, ij)) ((Matrix.charpoly.univ K (Fin n)).coeff j)

theorem eval_matrixPairCharpolyCoeff (g : KacMatrixGroup K n) (b : Bool) (j : ℕ) :
    MvPolynomial.eval (matrixPairEntries g) (matrixPairCharpolyCoeff K n b j) =
      (if b then g.inv else g.val).charpoly.coeff j := by
  rw [matrixPairCharpolyCoeff, MvPolynomial.eval_rename]
  change MvPolynomial.eval₂Hom (RingHom.id K) (matrixPairEntries g ∘ fun ij => (b, ij))
    ((Matrix.charpoly.univ K (Fin n)).coeff j) = _
  rw [Matrix.charpoly.univ_coeff_eval₂Hom]
  cases b <;> rfl

/-- A single principal open separates the identity spectrum from any finite
set of other characteristic polynomials. -/
theorem exists_polynomial_separating_finite_charpoly_set
    (S : Set K[X]) (hS : S.Finite) :
    ∃ f : MvPolynomial (MatrixPairIndices n) K,
      MvPolynomial.eval (matrixPairEntries (1 : KacMatrixGroup K n)) f ≠ 0 ∧
      ∀ g : KacMatrixGroup K n, MvPolynomial.eval (matrixPairEntries g) f ≠ 0 →
        g.val.charpoly ∈ S →
        g.val.charpoly = (1 : Matrix (Fin n) (Fin n) K).charpoly := by
  classical
  let P := (1 : Matrix (Fin n) (Fin n) K).charpoly
  let E := (hS.sdiff (t := {P})).toFinset
  have hE (Q : K[X]) (hQ : Q ∈ E) : ∃ j : ℕ, P.coeff j ≠ Q.coeff j := by
    have hn : Q ≠ P := ((Set.Finite.mem_toFinset _).mp hQ).2
    by_contra! h
    exact hn (Polynomial.ext fun j => (h j).symm)
  choose j hj using hE
  let F (Q : E) := matrixPairCharpolyCoeff K n false (j Q.1 Q.2) -
    MvPolynomial.C (Q.1.coeff (j Q.1 Q.2))
  refine ⟨∏ Q : E, F Q, ?_, ?_⟩
  · rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro Q _
    simp only [F, map_sub, eval_matrixPairCharpolyCoeff, Bool.false_eq_true, ↓reduceIte, MvPolynomial.eval_C]
    exact sub_ne_zero.mpr (hj Q.1 Q.2)
  · intro g hg hgp
    by_contra hne
    have hm : g.val.charpoly ∈ E := (Set.Finite.mem_toFinset _).mpr ⟨hgp, hne⟩
    let Q : E := ⟨g.val.charpoly, hm⟩
    apply hg
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ Q)
    simp [F, Q, eval_matrixPairCharpolyCoeff]

/-- Over the identity-spectrum principal open of the connected centralizer,
the special conjugation fiber consists exactly of the centralizer times the identity. -/
theorem exists_polynomial_isolating_conjugation_fiber {p : ℕ} [CharP K p] [IsAlgClosed K]
    (hp : p.Prime) (s : KacMatrixGroup K n) (hs : IsOfFinOrder s)
    (hps : p.Coprime (orderOf s)) :
    ∃ f : MvPolynomial (MatrixPairIndices n) K,
      MvPolynomial.eval (matrixPairEntries (1 : KacMatrixGroup K n)) f ≠ 0 ∧
      ∀ c g : KacMatrixGroup K n, Commute s c →
        MvPolynomial.eval (matrixPairEntries c) f ≠ 0 →
        (MulAut.conj g (s * c) = s ↔ c = 1 ∧ Commute s g) := by
  let S : Set K[X] := {P | ∃ u : KacMatrixGroup K n, u ^ orderOf s = 1 ∧ u.val.charpoly = P}
  have hS : S.Finite := finite_charpoly_of_pow_eq_one (n := n) hp hs.orderOf_pos hps
  obtain ⟨f, hf, hsep⟩ := exists_polynomial_separating_finite_charpoly_set S hS
  refine ⟨f, hf, fun c g hc hc' => ?_⟩
  constructor
  · intro h
    have hpow := pow_orderOf_eq_one_of_commute_mul_isConj s c hc (isConj_iff.mpr ⟨g, h⟩)
    have hsem := isSemisimple_mulVecLin_of_primeToOrder c
      (hps.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hpow)) hp
    have he := eq_one_of_isSemisimple_of_charpoly_eq_one c hsem (hsep c hc' ⟨c, hpow, rfl⟩)
    refine ⟨he, ?_⟩
    rw [he, mul_one, MulAut.conj_apply] at h
    exact ((mul_inv_eq_iff_eq_mul.mp h)).symm
  · rintro ⟨rfl, h⟩
    rw [mul_one, MulAut.conj_apply, ← h.eq, mul_inv_cancel_right]

end ConjugationFiber

end OMA.KacQuasifree

namespace OMA.KacQuasifree

section AffineFiberDimension

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-361229.R1.H2.R1.H3.lean#L2988
private theorem height_under_integral_goingDown {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Algebra.HasGoingDown A B] (P : Ideal B) [P.IsPrime] :
    P.height = (P.under A).height := by
  let f := PrimeSpectrum.comap (algebraMap A B)
  have hf : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have hlift : ∀ a : PrimeSpectrum B, ∀ b : PrimeSpectrum A,
      b < f a → ∃ a' : PrimeSpectrum B, a' < a ∧ f a' = b := by
    intro a b hb
    obtain ⟨Q, hQa, hQ, hlo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt
      (p := b.asIdeal) (q := a.asIdeal.under A) a.asIdeal hb
    let : Q.LiesOver b.asIdeal := hlo
    exact ⟨⟨Q, hQ⟩, hQa, PrimeSpectrum.ext_iff.mpr (Q.over_def b.asIdeal).symm⟩
  let a : PrimeSpectrum B := ⟨P, inferInstance⟩
  exact a.height_eq_orderHeight.trans ((Order.height_eq_of_strictMono f hf hlift a).trans
    (f a).height_eq_orderHeight.symm)
private theorem maxHeight_of_equiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (n : ℕ) (h : ∀ P : Ideal B, P.IsMaximal → P.height = n)
    (P : Ideal A) (hP : P.IsMaximal) : P.height = n := by
  let : P.IsMaximal := hP
  exact (e.height_map P).symm.trans (h _ (Ideal.map_isMaximal_of_equiv e))
private theorem maxHeight_polynomial {A : Type*} [CommRing A] [IsNoetherianRing A] [IsJacobsonRing A]
    (n : ℕ) (h : ∀ P : Ideal A, P.IsMaximal → P.height = n)
    (P : Ideal (Polynomial A)) (hP : P.IsMaximal) : P.height = n+1 := by
  let : P.IsMaximal := hP
  let p := P.under A
  have hp : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
  rw [Polynomial.height_eq_height_add_one p P, h p hp]
private theorem height_maximal_mvPolynomial (K : Type*) [Field K] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) K)) (hP : P.IsMaximal) : P.height = n := by
  induction n with
  | zero =>
    apply maxHeight_of_equiv (MvPolynomial.isEmptyRingEquiv K (Fin 0)) 0 _ P hP
    intro J hJ
    simp only [(IsSimpleOrder.eq_bot_or_eq_top J).resolve_right hJ.ne_top, Ideal.height_bot, Nat.cast_zero]
  | succ n ih =>
    apply maxHeight_of_equiv (MvPolynomial.finSuccEquiv K n).toRingEquiv (n+1) _ P hP
    intro J hJ
    exact_mod_cast maxHeight_polynomial n ih J hJ
private theorem exists_uniform_maxHeight_of_finiteType_field (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A] :
    ∃ n : ℕ, ∀ P : Ideal A, P.IsMaximal → P.height = n := by
  obtain ⟨n, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let C := MvPolynomial (Fin n) K
  let : Algebra C A := g.toRingHom.toAlgebra
  let : FaithfulSMul C A := (faithfulSMul_iff_algebraMap_injective C A).mpr hg
  let : Algebra.IsIntegral C A := ⟨hint⟩
  refine ⟨n, fun P hP => ?_⟩
  let : P.IsMaximal := hP
  exact (height_under_integral_goingDown (A := C) P).trans
    (height_maximal_mvPolynomial K n (P.under C) (Ideal.IsMaximal.under C P))

/-- Every maximal ideal of an affine domain over a field has height equal
to the dimension of that domain. -/
theorem height_maximal_eq_ringKrullDim_of_finiteType {K A : Type} [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A]
    (m : Ideal A) [m.IsMaximal] : (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, hn⟩ := exists_uniform_maxHeight_of_finiteType_field K A
  refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top') ?_
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro P hP
  rw [hn P hP, hn m inferInstance]

/-- A quotient retaining all primes of the closed fiber below a selected
maximal ideal gives a bound for the source dimension. -/
theorem ringKrullDim_le_add_fiber_of_isMaximal_of_primes_below {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsDomain B]
    (φ : A →ₐ[K] B) (P : Ideal B) [P.IsMaximal] (L : Ideal B)
    (hL : ∀ J : Ideal B, J.IsPrime → (P.comap φ.toRingHom).map φ.toRingHom ≤ J →
      J ≤ P → L ≤ J) :
    ringKrullDim B ≤ ringKrullDim A + ringKrullDim (B ⧸ L) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  let : Algebra A B := φ.toRingHom.toAlgebra
  let p := P.under A
  let : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
  let : P.LiesOver p := ⟨rfl⟩
  let I := p.map (algebraMap A B)
  have hp : I ≤ P := Ideal.map_comap_le
  let q := Ideal.Quotient.mk I
  let Q := P.map q
  let : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    rwa [Ideal.mk_ker])
  have hq : Q.comap q = P := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hp]
  let U : PrimeSpectrum (B ⧸ I) := ⟨Q, inferInstance⟩
  have hd : (Q.height : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ L) := by
    rw [U.height_eq_orderHeight, Order.height_eq_krullDim_Iic, ringKrullDim_quotient]
    let f (t : Set.Iic U) : PrimeSpectrum.zeroLocus (L : Set B) :=
      ⟨PrimeSpectrum.comap q t.1, (PrimeSpectrum.mem_zeroLocus _ _).mpr (hL _
        (PrimeSpectrum.comap q t.1).isPrime
        (by intro a ha; change Ideal.Quotient.mk I a ∈ t.1.asIdeal
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ I from ha)]; exact t.1.asIdeal.zero_mem)
        (by rw [← hq]; exact Ideal.comap_mono t.2))⟩
    apply Order.krullDim_le_of_strictMono f
    intro a b hab
    change a.1.asIdeal.comap q < b.1.asIdeal.comap q
    rw [lt_iff_le_not_ge, Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    exact lt_iff_le_not_ge.mp hab
  have h := Ideal.height_le_height_add_of_liesOver p P
  change P.height ≤ p.height + Q.height at h
  rw [← height_maximal_eq_ringKrullDim_of_finiteType (K := K) P]
  calc
    (P.height : WithBot ℕ∞) ≤ ((p.height + Q.height : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr h
    _ ≤ _ := by
      rw [WithBot.coe_add]
      exact add_le_add (Ideal.height_le_ringKrullDim_of_ne_top ‹p.IsPrime›.ne_top) hd

open MvPolynomial

/-- The affine coordinate ring, defined using the polynomials vanishing
on the given set of points. -/
abbrev AffineCoordinateRing {K ι : Type} [Field K] (S : Set (ι → K)) :=
  MvPolynomial ι K ⧸ vanishingIdeal K S

private noncomputable def affinePointEval {K ι : Type} [Field K] {S : Set (ι → K)} {x : ι → K}
    (hx : x ∈ S) : AffineCoordinateRing S →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (aeval x) (fun _ hp => hp x hx)

private theorem affinePointEval_surjective {K ι : Type} [Field K] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ S) : Function.Surjective (affinePointEval hx) :=
  fun z => ⟨algebraMap K (AffineCoordinateRing S) z, (affinePointEval hx).commutes z⟩

/-- An irreducible affine set has dimension bounded by the sum of the
dimensions of the image of a principal open and a nonempty fiber in that open. -/
theorem affineCoordinateRing_dim_le_add_image_open_fiber
    {K ι κ : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    [(vanishingIdeal K S).IsPrime] (P : κ → MvPolynomial ι K) {x : ι → K} (hx : x ∈ S)
    (r : MvPolynomial ι K) (hr : eval x r ≠ 0) :
    let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
    ringKrullDim (AffineCoordinateRing S) ≤
      ringKrullDim (AffineCoordinateRing (F '' {y ∈ S | eval y r ≠ 0})) +
        ringKrullDim (AffineCoordinateRing {y ∈ S | F y = F x ∧ eval y r ≠ 0}) := by
  dsimp only
  let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
  let T := F '' S
  let A := AffineCoordinateRing T
  let B := AffineCoordinateRing S
  let mA := Ideal.Quotient.mkₐ K (vanishingIdeal K T)
  let mB := Ideal.Quotient.mkₐ K (vanishingIdeal K S)
  have heval (y : ι → K) (f : MvPolynomial κ K) :
      aeval y (bind₁ P f) = aeval (F y) f := aeval_bind₁ y P f
  let φ : A →ₐ[K] B := Ideal.Quotient.liftₐ _ (mB.comp (bind₁ P)) (fun f hf => by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro y hy
    change aeval y (bind₁ P f) = 0
    rw [heval]
    exact hf _ ⟨y, hy, rfl⟩)
  have hφ (f : MvPolynomial κ K) : φ (mA f) = mB (bind₁ P f) := rfl
  let J := (RingHom.ker (affinePointEval hx).toRingHom).comap φ.toRingHom
  let L := J.map φ.toRingHom
  let Q := L.comap mB.toRingHom
  let U := {y ∈ S | F y = F x}
  have hQ : zeroLocus K Q = U := by
    ext y
    constructor
    · intro hy
      have hyS : y ∈ S := by
        obtain ⟨I, hI⟩ := hS
        rw [hI]
        intro f hf
        apply hy f
        have hf' : f ∈ vanishingIdeal K S := by
          intro a ha
          exact (hI ▸ ha : a ∈ zeroLocus K I) f hf
        change mB f ∈ L
        have hz : mB f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf'
        rw [hz]
        exact L.zero_mem
      refine ⟨hyS, funext fun i => ?_⟩
      let f := X i - C (F x i)
      have hf : mA f ∈ J := by
        change affinePointEval hx (φ (mA f)) = 0
        rw [hφ]
        change aeval x (bind₁ P f) = 0
        rw [heval]
        simp [f]
      have hf' : bind₁ P f ∈ Q := by
        change mB (bind₁ P f) ∈ L
        rw [← hφ]
        exact Ideal.mem_map_of_mem φ.toRingHom hf
      have he := hy (bind₁ P f) hf'
      change aeval y (bind₁ P f) = 0 at he
      rw [heval] at he
      simpa [f, sub_eq_zero] using he
    · rintro ⟨hy, hEq⟩
      have hcomm : (affinePointEval hy).comp φ = (affinePointEval hx).comp φ := by
        apply AlgHom.ext
        intro a
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := vanishingIdeal K T) a
        change affinePointEval hy (φ (mA f)) = affinePointEval hx (φ (mA f))
        rw [hφ]
        change aeval y (bind₁ P f) = aeval x (bind₁ P f)
        rw [heval, heval, hEq]
      have hL : L ≤ RingHom.ker (affinePointEval hy).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro b hb
        change (affinePointEval hy).comp φ b = 0
        rw [hcomm]
        exact hb
      intro f hf
      exact hL hf
  let U' := {y ∈ S | F y = F x ∧ eval y r ≠ 0}
  let I := vanishingIdeal K U'
  let L' := I.map mB.toRingHom
  have hd : ringKrullDim (B ⧸ L') = ringKrullDim (AffineCoordinateRing U') := by
    have hi : vanishingIdeal K S ≤ I := vanishingIdeal_anti_mono (fun _ hy => hy.1)
    let ψ := Ideal.Quotient.factor hi
    have hker : RingHom.ker ψ = L' := Ideal.Quotient.factor_ker hi
    rw [← hker]
    exact (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.factor_surjective hi)).ringKrullDim
  let E := RingHom.ker (affinePointEval hx).toRingHom
  let : E.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (affinePointEval_surjective hx)
  have hL' (M : Ideal B) (hM : M.IsPrime) (hLM : L ≤ M) (hME : M ≤ E) : L' ≤ M := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    have hmul : r * f ∈ Q.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), hQ]
      rintro y ⟨hy, hFy⟩
      change eval y (r * f) = 0
      rw [map_mul, mul_eq_zero]
      exact or_iff_not_imp_left.mpr fun hr' => hf y ⟨hy, hFy, hr'⟩
    have hQle : Q ≤ M.comap mB.toRingHom := fun _ h => hLM h
    have hfM := (hM.comap mB.toRingHom).radical_le_iff.mpr hQle hmul
    change mB (r * f) ∈ M at hfM
    rw [map_mul] at hfM
    exact (hM.mem_or_mem hfM).resolve_left (fun h => hr (hME h))
  have h := ringKrullDim_le_add_fiber_of_isMaximal_of_primes_below φ E L' hL'
  rw [hd] at h
  have him : vanishingIdeal K (F '' {y ∈ S | eval y r ≠ 0}) = vanishingIdeal K (F '' S) := by
    apply le_antisymm _ (vanishingIdeal_anti_mono (Set.image_mono fun _ hp => hp.1))
    intro f hf
    have hmul : r * bind₁ P f ∈ vanishingIdeal K S := by
      intro y hy
      rw [map_mul, heval, mul_eq_zero]
      exact or_iff_not_imp_left.mpr fun hry => hf _ ⟨y, ⟨hy, hry⟩, rfl⟩
    have hf' := (Ideal.IsPrime.mem_or_mem (I := vanishingIdeal K S) inferInstance hmul).resolve_left
      (fun h => hr (h x hx))
    rintro _ ⟨y, hy, rfl⟩
    have hfy := hf' y hy
    change aeval y (bind₁ P f) = 0 at hfy
    rwa [heval] at hfy
  change ringKrullDim B ≤ ringKrullDim (MvPolynomial κ K ⧸
    vanishingIdeal K (F '' {y ∈ S | eval y r ≠ 0})) + _
  rw [him]
  exact h

/-- Restricting the chosen fiber to a principal open still bounds the source dimension. -/
theorem affineCoordinateRing_dim_le_add_image_separated_fiber
    {K ι κ : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    [(vanishingIdeal K S).IsPrime] (P : κ → MvPolynomial ι K) {x : ι → K} (hx : x ∈ S)
    (r : MvPolynomial ι K) (hr : eval x r ≠ 0)
    (_hsep : ∀ y ∈ S, (∀ i, eval y (P i) = eval x (P i)) → eval y r = 0 ∨ eval y r = eval x r) :
    let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
    ringKrullDim (AffineCoordinateRing S) ≤
      ringKrullDim (AffineCoordinateRing (F '' S)) +
        ringKrullDim (AffineCoordinateRing {y ∈ S | F y = F x ∧ eval y r ≠ 0}) := by
  let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
  have hsub : F '' {y ∈ S | eval y r ≠ 0} ⊆ F '' S := Set.image_mono (fun _ hy => hy.1)
  have hdim : ringKrullDim (AffineCoordinateRing (F '' {y ∈ S | eval y r ≠ 0})) ≤
      ringKrullDim (AffineCoordinateRing (F '' S)) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective (vanishingIdeal_anti_mono hsub))
  exact (affineCoordinateRing_dim_le_add_image_open_fiber S hS P hx r hr).trans
    (add_le_add hdim le_rfl)

end AffineFiberDimension

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

section AffineProduct

variable {K ι κ : Type}

/-- Cartesian product of point sets expressed in disjoint affine coordinates. -/
def affineProduct (S : Set (ι → K)) (T : Set (κ → K)) : Set ((ι ⊕ κ) → K) :=
  {z | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T}

theorem sumElim_mem_affineProduct {S : Set (ι → K)} {T : Set (κ → K)} {x : ι → K} {y : κ → K}
    (hx : x ∈ S) (hy : y ∈ T) : Sum.elim x y ∈ affineProduct S T := ⟨hx, hy⟩

private theorem affineProduct_eq_sumElim (z : (ι ⊕ κ) → K) :
    Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
  funext i
  cases i <;> rfl

variable [Field K]

private theorem eval_affineProduct_left (x : ι → K) (y : κ → K) (f : MvPolynomial (ι ⊕ κ) K) :
    eval x (bind₁ (Sum.elim X (C ∘ y)) f) = eval (Sum.elim x y) f := by
  change aeval x (bind₁ (Sum.elim X (C ∘ y)) f) = aeval (Sum.elim x y) f
  rw [aeval_bind₁]
  congr 2
  funext i
  cases i <;> simp

private theorem eval_affineProduct_right (x : ι → K) (y : κ → K) (f : MvPolynomial (ι ⊕ κ) K) :
    eval y (bind₁ (Sum.elim (C ∘ x) X) f) = eval (Sum.elim x y) f := by
  change aeval y (bind₁ (Sum.elim (C ∘ x) X) f) = aeval (Sum.elim x y) f
  rw [aeval_bind₁]
  congr 2
  funext i
  cases i <;> simp

private theorem exists_eval_ne_zero_of_not_mem_vanishingIdeal {S : Set (ι → K)}
    {f : MvPolynomial ι K} (h : f ∉ vanishingIdeal K S) :
    ∃ x ∈ S, eval x f ≠ 0 := by
  by_contra! hn
  exact h hn

private theorem exists_eval_mul_ne_zero_of_not_mem_vanishingIdeal {S : Set (ι → K)}
    [(vanishingIdeal K S).IsPrime]
    {f g : MvPolynomial ι K} (hf : f ∉ vanishingIdeal K S) (hg : g ∉ vanishingIdeal K S) :
    ∃ x ∈ S, eval x f ≠ 0 ∧ eval x g ≠ 0 := by
  have hp : f * g ∉ vanishingIdeal K S := fun h =>
    (Ideal.IsPrime.mem_or_mem (I := vanishingIdeal K S) inferInstance h).elim hf hg
  obtain ⟨x, hx, h⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hp
  rw [map_mul, mul_ne_zero_iff] at h
  exact ⟨x, hx, h⟩

/-- Products of irreducible affine point sets are irreducible. -/
theorem vanishingIdeal_affineProduct_isPrime (S : Set (ι → K)) (T : Set (κ → K))
    [(vanishingIdeal K S).IsPrime] [(vanishingIdeal K T).IsPrime] :
    (vanishingIdeal K (affineProduct S T)).IsPrime := by
  have hS : (1 : MvPolynomial ι K) ∉ vanishingIdeal K S := fun h => Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  have hT : (1 : MvPolynomial κ K) ∉ vanishingIdeal K T := fun h => Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  obtain ⟨x₀, hx₀, _⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hS
  obtain ⟨y₀, hy₀, _⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hT
  refine ⟨fun h => ?_, fun {f g} h => ?_⟩
  · have h1 : (1 : MvPolynomial (ι ⊕ κ) K) ∈ vanishingIdeal K (affineProduct S T) :=
      h ▸ Submodule.mem_top
    have h0 := h1 _ (sumElim_mem_affineProduct hx₀ hy₀)
    simp at h0
  · by_contra! hn
    obtain ⟨z₁, hz₁, hf⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hn.1
    obtain ⟨z₂, hz₂, hg⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hn.2
    let f' := bind₁ (Sum.elim X (C ∘ (z₁ ∘ Sum.inr))) f
    let g' := bind₁ (Sum.elim X (C ∘ (z₂ ∘ Sum.inr))) g
    have hf' : f' ∉ vanishingIdeal K S := fun hh => hf (by
      have hz := hh _ hz₁.1
      change eval (z₁ ∘ Sum.inl) (bind₁ (Sum.elim X (C ∘ (z₁ ∘ Sum.inr))) f) = 0 at hz
      rwa [eval_affineProduct_left, affineProduct_eq_sumElim] at hz)
    have hg' : g' ∉ vanishingIdeal K S := fun hh => hg (by
      have hz := hh _ hz₂.1
      change eval (z₂ ∘ Sum.inl) (bind₁ (Sum.elim X (C ∘ (z₂ ∘ Sum.inr))) g) = 0 at hz
      rwa [eval_affineProduct_left, affineProduct_eq_sumElim] at hz)
    obtain ⟨x, hx, hfx, hgx⟩ := exists_eval_mul_ne_zero_of_not_mem_vanishingIdeal hf' hg'
    let f'' := bind₁ (Sum.elim (C ∘ x) X) f
    let g'' := bind₁ (Sum.elim (C ∘ x) X) g
    have hf'' : f'' ∉ vanishingIdeal K T := fun hh => hfx (by
      have hz := hh _ hz₁.2
      change eval (z₁ ∘ Sum.inr) (bind₁ (Sum.elim (C ∘ x) X) f) = 0 at hz
      rw [eval_affineProduct_right] at hz
      change eval x (bind₁ (Sum.elim X (C ∘ (z₁ ∘ Sum.inr))) f) = 0
      rwa [eval_affineProduct_left])
    have hg'' : g'' ∉ vanishingIdeal K T := fun hh => hgx (by
      have hz := hh _ hz₂.2
      change eval (z₂ ∘ Sum.inr) (bind₁ (Sum.elim (C ∘ x) X) g) = 0 at hz
      rw [eval_affineProduct_right] at hz
      change eval x (bind₁ (Sum.elim X (C ∘ (z₂ ∘ Sum.inr))) g) = 0
      rwa [eval_affineProduct_left])
    obtain ⟨y, hy, hfy, hgy⟩ := exists_eval_mul_ne_zero_of_not_mem_vanishingIdeal hf'' hg''
    change eval y (bind₁ (Sum.elim (C ∘ x) X) f) ≠ 0 at hfy
    change eval y (bind₁ (Sum.elim (C ∘ x) X) g) ≠ 0 at hgy
    rw [eval_affineProduct_right] at hfy hgy
    have hz := h (Sum.elim x y) (sumElim_mem_affineProduct hx hy)
    change eval (Sum.elim x y) (f * g) = 0 at hz
    rw [map_mul] at hz
    exact (mul_eq_zero.mp hz).elim hfy hgy

/-- Products of Zariski-dense sets of affine points are Zariski dense. -/
theorem vanishingIdeal_affineProduct_eq_bot [Infinite K]
    {S : Set (ι → K)} {T : Set (κ → K)}
    (hS : vanishingIdeal K S = ⊥) (hT : vanishingIdeal K T = ⊥) :
    vanishingIdeal K (affineProduct S T) = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  apply Ideal.mem_bot.mpr
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  have h₁ (y : κ → K) (hy : y ∈ T) : bind₁ (Sum.elim X (C ∘ y)) f = 0 := by
    apply Ideal.mem_bot.mp
    rw [← hS]
    intro x hx
    change eval x (bind₁ (Sum.elim X (C ∘ y)) f) = 0
    rw [eval_affineProduct_left]
    exact hf _ (sumElim_mem_affineProduct hx hy)
  have h₂ (x : ι → K) : bind₁ (Sum.elim (C ∘ x) X) f = 0 := by
    apply Ideal.mem_bot.mp
    rw [← hT]
    intro y hy
    change eval y (bind₁ (Sum.elim (C ∘ x) X) f) = 0
    rw [eval_affineProduct_right, ← eval_affineProduct_left x y f, h₁ y hy, map_zero]
  rw [← affineProduct_eq_sumElim z, ← eval_affineProduct_right, h₂, map_zero]

/-- Products of affine algebraic sets are affine algebraic in disjoint
coordinates. -/
theorem affineProduct_isAlgebraic {S : Set (ι → K)} {T : Set (κ → K)}
    (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    (hT : ∃ J : Ideal (MvPolynomial κ K), T = zeroLocus K J) :
    ∃ I : Ideal (MvPolynomial (ι ⊕ κ) K), affineProduct S T = zeroLocus K I := by
  obtain ⟨I, rfl⟩ := hS
  obtain ⟨J, rfl⟩ := hT
  let l : MvPolynomial ι K →ₐ[K] MvPolynomial (ι ⊕ κ) K := rename Sum.inl
  let r : MvPolynomial κ K →ₐ[K] MvPolynomial (ι ⊕ κ) K := rename Sum.inr
  refine ⟨I.map l.toRingHom ⊔ J.map r.toRingHom, ?_⟩
  ext z
  change (z ∘ Sum.inl ∈ zeroLocus K I ∧ z ∘ Sum.inr ∈ zeroLocus K J) ↔ _
  constructor
  · rintro ⟨hl, hr⟩
    have hl' : I ≤ (RingHom.ker (eval z)).comap l.toRingHom := by
      intro f hf
      change eval z (rename Sum.inl f) = 0
      rw [eval_rename]
      exact hl f hf
    have hr' : J ≤ (RingHom.ker (eval z)).comap r.toRingHom := by
      intro f hf
      change eval z (rename Sum.inr f) = 0
      rw [eval_rename]
      exact hr f hf
    exact sup_le (Ideal.map_le_iff_le_comap.mpr hl') (Ideal.map_le_iff_le_comap.mpr hr')
  · intro hz
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · change eval (z ∘ Sum.inl) f = 0
      rw [← eval_rename Sum.inl z]
      exact hz _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem l.toRingHom hf))
    · change eval (z ∘ Sum.inr) f = 0
      rw [← eval_rename Sum.inr z]
      exact hz _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem r.toRingHom hf))

private noncomputable def affinePolynomialsToCoordinateRing (S : Set (ι → K))
    (P : κ → MvPolynomial ι K) : MvPolynomial κ K →ₐ[K] AffineCoordinateRing S :=
  (Ideal.Quotient.mkₐ K (vanishingIdeal K S)).comp (bind₁ P)

private theorem affinePolynomialsToCoordinateRing_eq_zero_iff (S : Set (ι → K))
    (P : κ → MvPolynomial ι K) (f : MvPolynomial κ K) :
    affinePolynomialsToCoordinateRing S P f = 0 ↔
      f ∈ vanishingIdeal K ((fun y i => eval y (P i)) '' S) := by
  change Ideal.Quotient.mk _ (bind₁ P f) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    change aeval (fun i => aeval x (P i)) f = 0
    rw [← aeval_bind₁ x P]
    exact h x hx
  · intro h x hx
    rw [aeval_bind₁]
    exact h _ ⟨x, hx, rfl⟩

/-- Pullback identifies the image coordinate ring with a subalgebra of
the source coordinate ring. -/
noncomputable def affineCoordinateRingPullback (S : Set (ι → K))
    (P : κ → MvPolynomial ι K) :
    AffineCoordinateRing ((fun y i => eval y (P i)) '' S) →ₐ[K] AffineCoordinateRing S :=
  Ideal.Quotient.liftₐ _ (affinePolynomialsToCoordinateRing S P) (fun f =>
    (affinePolynomialsToCoordinateRing_eq_zero_iff S P f).mpr)

theorem affineCoordinateRingPullback_injective (S : Set (ι → K)) (P : κ → MvPolynomial ι K) :
    Function.Injective (affineCoordinateRingPullback S P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    ((affinePolynomialsToCoordinateRing_eq_zero_iff S P f).mp ha)

private theorem ringKrullDim_le_of_injective_finiteType_domains {A B : Type}
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B] (φ : A →ₐ[K] B) (hφ : Function.Injective φ) :
    ringKrullDim A ≤ ringKrullDim B := by
  obtain ⟨d, hd, ht⟩ := exists_dimension_eq_trdeg (K := K) (A := A)
  obtain ⟨e, he, hu⟩ := exists_dimension_eq_trdeg (K := K) (A := B)
  rw [hd, he]
  have h := trdeg_le_of_injective φ hφ
  rw [ht, hu] at h
  exact_mod_cast h

/-- A polynomial image of an irreducible affine set has dimension at
most the dimension of that set. -/
theorem affineCoordinateRing_dim_image_le [Finite ι] [Finite κ]
    (S : Set (ι → K)) [(vanishingIdeal K S).IsPrime] (P : κ → MvPolynomial ι K) :
    ringKrullDim (AffineCoordinateRing ((fun y i => eval y (P i)) '' S)) ≤
      ringKrullDim (AffineCoordinateRing S) := by
  let pull := affineCoordinateRingPullback S P
  let : IsDomain (AffineCoordinateRing S) := Ideal.Quotient.isDomain _
  let : IsDomain (AffineCoordinateRing ((fun y i => eval y (P i)) '' S)) :=
    Function.Injective.isDomain pull (affineCoordinateRingPullback_injective S P)
  exact ringKrullDim_le_of_injective_finiteType_domains pull (affineCoordinateRingPullback_injective S P)

/-- Noether normalization gives a Zariski-dense polynomial image in an
affine space with the same dimension. -/
theorem exists_affine_normalization_polynomials [Finite ι] (S : Set (ι → K))
    [(vanishingIdeal K S).IsPrime] :
    ∃ d : ℕ, ∃ P : Fin d → MvPolynomial ι K,
      ringKrullDim (AffineCoordinateRing S) = (d : WithBot ℕ∞) ∧
      vanishingIdeal K ((fun y i => eval y (P i)) '' S) = ⊥ := by
  let : IsDomain (AffineCoordinateRing S) := Ideal.Quotient.isDomain _
  obtain ⟨d, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K (AffineCoordinateRing S)
  have hp (i : Fin d) : ∃ a, Ideal.Quotient.mk (vanishingIdeal K S) a = g (X i) :=
    Ideal.Quotient.mk_surjective (g (X i))
  choose P hP using hp
  refine ⟨d, P, ?_, ?_⟩
  · let R := MvPolynomial (Fin d) K
    let : Algebra R (AffineCoordinateRing S) := g.toRingHom.toAlgebra
    let : FaithfulSMul R (AffineCoordinateRing S) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
    let : Algebra.IsIntegral R (AffineCoordinateRing S) := ⟨hint⟩
    rw [integral_dimension (R := R), MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp [ringKrullDim_eq_zero_of_field]
  · have he : affinePolynomialsToCoordinateRing S P = g := by
      ext i
      simp only [affinePolynomialsToCoordinateRing, AlgHom.comp_apply, bind₁_X_right, Ideal.Quotient.mkₐ_eq_mk]
      exact hP i
    apply eq_bot_iff.mpr
    intro f hf
    apply Ideal.mem_bot.mpr
    have hz := (affinePolynomialsToCoordinateRing_eq_zero_iff S P f).mpr hf
    rw [he] at hz
    exact hg (hz.trans (map_zero g).symm)

/-- The dimension of an irreducible product is at least the sum of the
dimensions of its factors. -/
theorem add_dim_le_affineProduct_dim [Infinite K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (T : Set (κ → K))
    [(vanishingIdeal K S).IsPrime] [(vanishingIdeal K T).IsPrime] :
    ringKrullDim (AffineCoordinateRing S) + ringKrullDim (AffineCoordinateRing T) ≤
      ringKrullDim (AffineCoordinateRing (affineProduct S T)) := by
  obtain ⟨d, P, hd, hP⟩ := exists_affine_normalization_polynomials S
  obtain ⟨e, Q, he, hQ⟩ := exists_affine_normalization_polynomials T
  let R : Fin d ⊕ Fin e → MvPolynomial (ι ⊕ κ) K :=
    Sum.elim (fun i => rename Sum.inl (P i)) (fun i => rename Sum.inr (Q i))
  have hEq : (fun y i => eval y (R i)) '' affineProduct S T =
      affineProduct ((fun y i => eval y (P i)) '' S) ((fun y i => eval y (Q i)) '' T) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨_, hy.1, funext fun i => (eval_rename _ _ _).symm⟩,
        ⟨_, hy.2, funext fun i => (eval_rename _ _ _).symm⟩⟩
    · rintro ⟨⟨x, hx, hxz⟩, ⟨y, hy, hyz⟩⟩
      refine ⟨Sum.elim x y, sumElim_mem_affineProduct hx hy, funext fun i => ?_⟩
      cases i with
      | inl i =>
        change eval (Sum.elim x y) (rename Sum.inl (P i)) = z (Sum.inl i)
        rw [eval_rename]
        exact congrFun hxz i
      | inr i =>
        change eval (Sum.elim x y) (rename Sum.inr (Q i)) = z (Sum.inr i)
        rw [eval_rename]
        exact congrFun hyz i
  have hb : vanishingIdeal K ((fun y i => eval y (R i)) '' affineProduct S T) = ⊥ :=
    hEq ▸ vanishingIdeal_affineProduct_eq_bot hP hQ
  let : (vanishingIdeal K (affineProduct S T)).IsPrime := vanishingIdeal_affineProduct_isPrime S T
  have hle := affineCoordinateRing_dim_image_le (affineProduct S T) R
  change ringKrullDim (MvPolynomial (Fin d ⊕ Fin e) K ⧸
    vanishingIdeal K ((fun y i => eval y (R i)) '' affineProduct S T)) ≤ _ at hle
  rw [hb] at hle
  rw [RingEquiv.ringKrullDim (RingEquiv.quotientBot _), MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add] at hle
  rw [hd, he]
  simpa using hle

end AffineProduct

section AffineSetDimension

variable {K ι : Type} [Field K]

/-- Inclusion of affine point sets induces a quotient of coordinate rings. -/
theorem affineCoordinateRing_dim_mono {S T : Set (ι → K)} (h : S ⊆ T) :
    ringKrullDim (AffineCoordinateRing S) ≤ ringKrullDim (AffineCoordinateRing T) :=
  ringKrullDim_le_of_surjective _
    (Ideal.Quotient.factor_surjective (vanishingIdeal_anti_mono (k := K) h))

private theorem affineCoordinateRing_dim_union (S T : Set (ι → K)) :
    ringKrullDim (AffineCoordinateRing (S ∪ T)) =
      max (ringKrullDim (AffineCoordinateRing S)) (ringKrullDim (AffineCoordinateRing T)) := by
  have h : vanishingIdeal K (S ∪ T) = vanishingIdeal K S ⊓ vanishingIdeal K T := by
    ext f
    simp only [mem_vanishingIdeal_iff, Ideal.mem_inf, Set.mem_union]
    grind
  unfold AffineCoordinateRing
  rw [h, ringKrullDim_quotient_inf]

/-- A finite cover by sets of bounded dimension bounds the dimension of
the covered set. -/
theorem affineCoordinateRing_dim_le_of_finite_cover {J : Type} [Finite J]
    {S : Set (ι → K)} (T : J → Set (ι → K)) {d : WithBot ℕ∞}
    (hST : S ⊆ ⋃ j, T j) (hT : ∀ j, ringKrullDim (AffineCoordinateRing (T j)) ≤ d) :
    ringKrullDim (AffineCoordinateRing S) ≤ d := by
  classical
  let : Fintype J := Fintype.ofFinite J
  apply (affineCoordinateRing_dim_mono hST).trans
  have h (s : Finset J) : ringKrullDim (AffineCoordinateRing (⋃ j ∈ s, T j)) ≤ d := by
    induction s using Finset.induction with
    | empty =>
      have hEmpty : (⋃ j ∈ (∅ : Finset J), T j) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨j, hj, _⟩ := Set.mem_iUnion₂.mp hx
        exact Finset.notMem_empty j hj
      rw [hEmpty]
      unfold AffineCoordinateRing
      rw [vanishingIdeal_empty]
      let : Subsingleton (MvPolynomial ι K ⧸ (⊤ : Ideal (MvPolynomial ι K))) :=
        Ideal.Quotient.subsingleton_iff.mpr rfl
      rw [ringKrullDim_eq_bot_of_subsingleton]
      exact bot_le
    | insert j s _ hs =>
      rw [Finset.set_biUnion_insert, affineCoordinateRing_dim_union]
      exact max_le (hT j) hs
  have he : (⋃ j ∈ (Finset.univ : Finset J), T j) = ⋃ j, T j := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    · intro hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj⟩
  rw [← he]
  exact h Finset.univ

/-- An affine subset of the same dimension as an irreducible ambient
affine set is Zariski dense in it. -/
theorem vanishingIdeal_eq_of_affineCoordinateRing_dim_le [Finite ι]
    {S T : Set (ι → K)} [(vanishingIdeal K T).IsPrime] (h : S ⊆ T)
    (hd : ringKrullDim (AffineCoordinateRing T) ≤ ringKrullDim (AffineCoordinateRing S)) :
    vanishingIdeal K S = vanishingIdeal K T := by
  let I := vanishingIdeal K T
  let J := vanishingIdeal K S
  let hIJ : I ≤ J := vanishingIdeal_anti_mono h
  let A := AffineCoordinateRing T
  let : IsDomain A := Ideal.Quotient.isDomain _
  by_contra hne
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hIJ (Ne.symm hne))
  let a : A := Ideal.Quotient.mk I f
  have ha : a ≠ 0 := fun h0 => hf' (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hb : Ideal.Quotient.factor hIJ a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have hs := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hIJ)
    (Ideal.Quotient.factor_surjective hIJ) (mem_nonZeroDivisors_of_ne_zero ha) hb
  obtain ⟨d, hdA, _⟩ := exists_dimension_eq_trdeg (K := K) (A := A)
  have hh : ringKrullDim A + 1 ≤ ringKrullDim A := (add_le_add hd le_rfl).trans hs
  rw [hdA, ← Nat.cast_one, ← Nat.cast_add] at hh
  exact (Nat.not_succ_le_self d) (by exact_mod_cast hh)

end AffineSetDimension

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

section MatrixConjugationDominance

variable {K : Type} [Field K] {n : ℕ}

private theorem matrixPairEntries_injective :
    Function.Injective (matrixPairEntries (K := K) (n := n)) := by
  intro g h he
  apply Units.ext
  ext i j
  exact congrFun he (false, i, j)

private noncomputable def matrixPairVariablesAt {ι : Type} (K : Type) [Field K] (n : ℕ)
    (e : MatrixPairIndices n → ι) (b : Bool) :
    Matrix (Fin n) (Fin n) (MvPolynomial ι K) :=
  fun i j => X (e (b, i, j))

private theorem eval_matrixPairVariablesAt {ι : Type} (e : MatrixPairIndices n → ι) (x : ι → K)
    (g : KacMatrixGroup K n) (he : x ∘ e = matrixPairEntries g) (b : Bool) :
    (matrixPairVariablesAt K n e b).map (eval x) = if b then g.inv else g.val := by
  ext i j
  change eval x (X (e (b, i, j))) = _
  rw [eval_X]
  have h := congrFun he (b, i, j)
  cases b <;> exact h

private noncomputable def matrixConjugationPairPolynomials (s : KacMatrixGroup K n) :
    MatrixPairIndices n → MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K
  | (false, i, j) =>
    (matrixPairVariablesAt K n Sum.inl false * s.val.map C *
      matrixPairVariablesAt K n Sum.inr false * matrixPairVariablesAt K n Sum.inl true :
        Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K)) i j
  | (true, i, j) =>
    (matrixPairVariablesAt K n Sum.inl false * matrixPairVariablesAt K n Sum.inr true *
      s.inv.map C * matrixPairVariablesAt K n Sum.inl true :
        Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K)) i j

private theorem eval_matrixConjugationPairPolynomials
    (s g c : KacMatrixGroup K n) (x : (MatrixPairIndices n ⊕ MatrixPairIndices n) → K)
    (hg : x ∘ Sum.inl = matrixPairEntries g) (hc : x ∘ Sum.inr = matrixPairEntries c) :
    (fun i => eval x (matrixConjugationPairPolynomials s i)) =
      matrixPairEntries (MulAut.conj g (s * c)) := by
  have hk (a : Matrix (Fin n) (Fin n) K) :
      (a.map C).map (eval x) = a := Matrix.ext fun i j => eval_C _
  funext bi
  obtain ⟨b, i, j⟩ := bi
  cases b
  · change (((matrixPairVariablesAt K n Sum.inl false * s.val.map C *
        matrixPairVariablesAt K n Sum.inr false * matrixPairVariablesAt K n Sum.inl true).map (eval x)) i j) = _
    simp only [Matrix.map_mul, eval_matrixPairVariablesAt _ _ _ hg, eval_matrixPairVariablesAt _ _ _ hc,
      hk, Bool.false_eq_true, ↓reduceIte, MulAut.conj_apply, matrixPairEntries, Units.val_mul]
    simp only [mul_assoc]
    rfl
  · change (((matrixPairVariablesAt K n Sum.inl false * matrixPairVariablesAt K n Sum.inr true *
        s.inv.map C * matrixPairVariablesAt K n Sum.inl true).map (eval x)) i j) = _
    simp only [Matrix.map_mul, eval_matrixPairVariablesAt _ _ _ hg, eval_matrixPairVariablesAt _ _ _ hc,
      hk, Bool.false_eq_true, ↓reduceIte]
    change _ = ((g * (s * c) * g⁻¹)⁻¹).val i j
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
    rfl

private noncomputable def matrixTranslateAndOnePolynomials (g : KacMatrixGroup K n) :
    MatrixPairIndices n ⊕ MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K
  | Sum.inl (false, i, j) =>
    (g.val.map C * matrixPairVariablesAt K n id false :
      Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K)) i j
  | Sum.inl (true, i, j) =>
    (matrixPairVariablesAt K n id true * g.inv.map C :
      Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K)) i j
  | Sum.inr i => C (matrixPairEntries (1 : KacMatrixGroup K n) i)

private theorem eval_matrixTranslateAndOnePolynomials
    (g h : KacMatrixGroup K n) :
    (fun i => eval (matrixPairEntries h) (matrixTranslateAndOnePolynomials g i)) =
      Sum.elim (matrixPairEntries (g * h)) (matrixPairEntries (1 : KacMatrixGroup K n)) := by
  have hk (a : Matrix (Fin n) (Fin n) K) :
      (a.map C).map (eval (matrixPairEntries h)) = a := Matrix.ext fun i j => eval_C _
  have hh : matrixPairEntries h ∘ id = matrixPairEntries h := rfl
  funext i
  rcases i with ⟨b, i, j⟩ | i
  · cases b
    · change ((g.val.map C * matrixPairVariablesAt K n id false).map (eval (matrixPairEntries h))) i j = _
      rw [Matrix.map_mul, hk, eval_matrixPairVariablesAt _ _ _ hh]
      rfl
    · change ((matrixPairVariablesAt K n id true * g.inv.map C).map (eval (matrixPairEntries h))) i j = _
      rw [Matrix.map_mul, hk, eval_matrixPairVariablesAt _ _ _ hh]
      rfl
  · exact eval_C _

/-- The coordinate-pair locus of a closed matrix group with a second
matrix fixed to the identity has dimension at most that of the identity
component of the group. -/
private theorem dim_matrixPairLocus_times_one_le_identityComponent
    (G : Subgroup (KacMatrixGroup K n)) (hG : MatrixZariskiClosed G) :
    ringKrullDim (AffineCoordinateRing
      (Set.range fun g : G => Sum.elim (matrixPairEntries g.1)
        (matrixPairEntries (1 : KacMatrixGroup K n)))) ≤
      ringKrullDim (AffineCoordinateRing (matrixPairLocus (matrixIdentityComponent G))) := by
  classical
  let H := matrixIdentityComponent G
  let N := H.subgroupOf G
  let : N.Normal := (matrixIdentityComponent_normal_finite G).1
  let : Finite (G ⧸ N) := (matrixIdentityComponent_normal_finite G).2
  let repr (q : G ⧸ N) : G := Classical.choose (QuotientGroup.mk'_surjective N q)
  have hrepr (q : G ⧸ N) : QuotientGroup.mk' N (repr q) = q :=
    Classical.choose_spec (QuotientGroup.mk'_surjective N q)
  let T (q : G ⧸ N) := (fun x i => eval x (matrixTranslateAndOnePolynomials (repr q).1 i)) '' matrixPairLocus H
  let : (vanishingIdeal K (matrixPairLocus H)).IsPrime :=
    (matrixZariski_irreducible_univ_iff H).mp (matrixZariskiClosed_irreducible_matrixIdentityComponent hG).2
  apply affineCoordinateRing_dim_le_of_finite_cover T
  · rintro z ⟨g, rfl⟩
    let q := QuotientGroup.mk' N g
    let a : G := (repr q)⁻¹ * g
    have ha : a ∈ N := QuotientGroup.eq.mp (hrepr q)
    have he : repr q * a = g := by simp [a]
    refine Set.mem_iUnion.mpr ⟨q, _, ⟨⟨a.1, ha⟩, rfl⟩, ?_⟩
    change (fun i => eval (matrixPairEntries a.1) (matrixTranslateAndOnePolynomials (repr q).1 i)) =
      Sum.elim (matrixPairEntries g.1) (matrixPairEntries (1 : KacMatrixGroup K n))
    rw [eval_matrixTranslateAndOnePolynomials, show (repr q).1 * a.1 = g.1 from congrArg Subtype.val he]
  · intro q
    exact affineCoordinateRing_dim_image_le (matrixPairLocus H) (matrixTranslateAndOnePolynomials (repr q).1)

/-- For a finite-order prime-to-characteristic matrix in a closed irreducible
group, conjugates of its coset of the connected centralizer are Zariski dense. -/
theorem vanishingIdeal_matrixConjugation_connectedCentralizer_eq
    {p : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime)
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    (s : J) (hs : IsOfFinOrder s.1) (hps : p.Coprime (orderOf s.1)) :
    let C := matrixIdentityComponent (J ⊓ Subgroup.centralizer {s.1})
    vanishingIdeal K (Set.range fun gc : J × C =>
      matrixPairEntries (MulAut.conj gc.1.1 (s.1 * gc.2.1))) =
      vanishingIdeal K (matrixPairLocus J) := by
  classical
  let G := J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n))
  let C := matrixIdentityComponent G
  let A := matrixPairLocus J
  let B := matrixPairLocus C
  let S := affineProduct A B
  let P := matrixConjugationPairPolynomials s.1
  let F := fun x i => eval x (P i)
  let x := Sum.elim (matrixPairEntries (1 : KacMatrixGroup K n))
    (matrixPairEntries (1 : KacMatrixGroup K n))
  have hx : x ∈ S :=
    sumElim_mem_affineProduct (⟨1, rfl⟩ : matrixPairEntries _ ∈ A)
      (⟨1, rfl⟩ : matrixPairEntries _ ∈ B)
  have hG : MatrixZariskiClosed G := matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer _)
  obtain ⟨hC, hCi⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent hG
  have hS := affineProduct_isAlgebraic
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic J).mp hJ)
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic C).mp hC)
  let : (vanishingIdeal K A).IsPrime := (matrixZariski_irreducible_univ_iff J).mp hJi
  let : (vanishingIdeal K B).IsPrime := (matrixZariski_irreducible_univ_iff C).mp hCi
  let : (vanishingIdeal K S).IsPrime := vanishingIdeal_affineProduct_isPrime A B
  obtain ⟨f, hf, hsep⟩ := exists_polynomial_isolating_conjugation_fiber hp s.1 hs hps
  let r : MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K := rename Sum.inr f
  have hr : eval x r ≠ 0 := by
    change eval x (rename Sum.inr f) ≠ 0
    rw [eval_rename]
    exact hf
  have hFs : F x = matrixPairEntries s.1 := by
    change (fun i => eval x (matrixConjugationPairPolynomials s.1 i)) = _
    rw [eval_matrixConjugationPairPolynomials s.1 1 1 x rfl rfl]
    simp
  have hfiber (y : _) (hy : y ∈ S) (hFy : F y = F x) (hyr : eval y r ≠ 0) :
      y ∈ Set.range fun g : G => Sum.elim (matrixPairEntries g.1)
        (matrixPairEntries (1 : KacMatrixGroup K n)) := by
    obtain ⟨g, hg⟩ := hy.1
    obtain ⟨c, hc⟩ := hy.2
    have hcG := matrixIdentityComponent_le G c.2
    have hcomm : Commute s.1 c.1 := (Subgroup.mem_centralizer_singleton_iff.mp hcG.2).symm
    have hce : eval (matrixPairEntries c.1) f ≠ 0 := by
      change eval y (rename Sum.inr f) ≠ 0 at hyr
      rwa [eval_rename, ← hc] at hyr
    have hconj := (eval_matrixConjugationPairPolynomials s.1 g.1 c.1 y hg.symm hc.symm).symm.trans (hFy.trans hFs)
    obtain ⟨hc1, hgG⟩ := (hsep c.1 g.1 hcomm hce).mp (matrixPairEntries_injective hconj)
    refine ⟨⟨g.1, g.2, Subgroup.mem_centralizer_singleton_iff.mpr hgG.symm.eq⟩, ?_⟩
    change Sum.elim (matrixPairEntries g.1) (matrixPairEntries (1 : KacMatrixGroup K n)) = y
    change matrixPairEntries g.1 = y ∘ Sum.inl at hg
    change matrixPairEntries c.1 = y ∘ Sum.inr at hc
    rw [hg, ← hc1, hc]
    exact affineProduct_eq_sumElim y
  have hsplit (y : _) (hy : y ∈ S) (hFy : ∀ i, eval y (P i) = eval x (P i)) :
      eval y r = 0 ∨ eval y r = eval x r := by
    by_cases hzero : eval y r = 0
    · exact Or.inl hzero
    · obtain ⟨g, rfl⟩ := hfiber y hy (funext hFy) hzero
      right
      change eval _ (rename Sum.inr f) = eval _ (rename Sum.inr f)
      simp only [eval_rename]
      rfl
  have hle := affineCoordinateRing_dim_le_add_image_separated_fiber S hS P hx r hr hsplit
  have hfd := (affineCoordinateRing_dim_mono (show {y ∈ S | F y = F x ∧ eval y r ≠ 0} ⊆ _ from
      fun y hy => hfiber y hy.1 hy.2.1 hy.2.2)).trans (dim_matrixPairLocus_times_one_le_identityComponent G hG)
  have hdim : ringKrullDim (AffineCoordinateRing A) + ringKrullDim (AffineCoordinateRing B) ≤
      ringKrullDim (AffineCoordinateRing (F '' S)) + ringKrullDim (AffineCoordinateRing B) :=
    (add_dim_le_affineProduct_dim A B).trans (hle.trans (add_le_add le_rfl hfd))
  let : IsDomain (AffineCoordinateRing B) := Ideal.Quotient.isDomain _
  obtain ⟨d, hd, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing B)
  let : IsDomain (AffineCoordinateRing A) := Ideal.Quotient.isDomain _
  let : IsDomain (AffineCoordinateRing S) := Ideal.Quotient.isDomain _
  let : IsDomain (AffineCoordinateRing (F '' S)) :=
    Function.Injective.isDomain (affineCoordinateRingPullback S P) (affineCoordinateRingPullback_injective S P)
  obtain ⟨a, ha, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing A)
  obtain ⟨b, hb, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing (F '' S))
  rw [hd, ha, hb, ← Nat.cast_add, ← Nat.cast_add] at hdim
  have hab : a + d ≤ b + d := by exact_mod_cast hdim
  have hdim' : ringKrullDim (AffineCoordinateRing A) ≤ ringKrullDim (AffineCoordinateRing (F '' S)) := by
    rw [ha, hb]
    exact_mod_cast (Nat.le_of_add_le_add_right hab)
  have hI : F '' S = Set.range fun gc : J × C => matrixPairEntries (MulAut.conj gc.1.1 (s.1 * gc.2.1)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨g, hg⟩ := hz.1
      obtain ⟨c, hc⟩ := hz.2
      exact ⟨(g, c), (eval_matrixConjugationPairPolynomials s.1 g.1 c.1 z hg.symm hc.symm).symm⟩
    · rintro ⟨⟨g, c⟩, rfl⟩
      exact ⟨_, sumElim_mem_affineProduct ⟨g, rfl⟩ ⟨c, rfl⟩,
        eval_matrixConjugationPairPolynomials s.1 g.1 c.1 _ rfl rfl⟩
  change vanishingIdeal K (Set.range _) = vanishingIdeal K A
  rw [← hI]
  apply vanishingIdeal_eq_of_affineCoordinateRing_dim_le _ hdim'
  rw [hI]
  rintro _ ⟨⟨g, c⟩, rfl⟩
  exact ⟨⟨_, J.mul_mem (J.mul_mem g.2 (J.mul_mem s.2 (matrixIdentityComponent_le G c.2).1)) (J.inv_mem g.2)⟩, rfl⟩

end MatrixConjugationDominance

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

/-- An integral polynomial map from an affine algebraic set has a closed
image on points over an algebraically closed field. -/
theorem polynomial_image_eq_zeroLocus_of_integral_pullback
    {K ι κ : Type} [Field K] [IsAlgClosed K] [Finite ι]
    (S : Set (ι → K)) (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    (P : κ → MvPolynomial ι K) (hP : (affineCoordinateRingPullback S P).toRingHom.IsIntegral) :
    let F : (ι → K) → (κ → K) := fun x i => eval x (P i)
    F '' S = zeroLocus K (vanishingIdeal K (F '' S)) := by
  let F : (ι → K) → (κ → K) := fun x i => eval x (P i)
  let T := F '' S
  let A := AffineCoordinateRing T
  let B := AffineCoordinateRing S
  let mA := Ideal.Quotient.mkₐ K (vanishingIdeal K T)
  let mB := Ideal.Quotient.mkₐ K (vanishingIdeal K S)
  let φ : A →ₐ[K] B := affineCoordinateRingPullback S P
  change T = zeroLocus K (vanishingIdeal K T)
  refine Set.Subset.antisymm (zeroLocus_vanishingIdeal_le _) ?_
  intro y hy
  let e : A →ₐ[K] K := Ideal.Quotient.liftₐ _ (aeval y) (fun f hf => hy f hf)
  have ht : φ.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K A)
    rw [show φ.toRingHom.comp (algebraMap K A) = algebraMap K B from RingHom.ext φ.commutes]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨p, hp⟩ := hP.comap_surjective (affineCoordinateRingPullback_injective S P)
    (PrimeSpectrum.comap e.toRingHom (IsLocalRing.closedPoint K))
  obtain ⟨q, hq, _⟩ := exists_ring_lift_of_comap_eq φ.toRingHom ht e.toRingHom
    (T := Set.univ) Topology.IsConstructible.univ ⟨p, Set.mem_univ _, hp⟩
  let x (i : ι) := q (mB (X i))
  have he : q.comp mB.toRingHom = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h := DFunLike.congr_fun hq (algebraMap K A c)
      change q (φ (algebraMap K A c)) = e (algebraMap K A c) at h
      rw [φ.commutes, e.commutes] at h
      change q (algebraMap K B c) = c at h
      change q (mB (C c)) = eval x (C c)
      rw [eval_C, show mB (C c) = algebraMap K B c from mB.commutes c, h]
    · intro i
      change x i = eval x (X i)
      rw [eval_X]
  have heval (f : MvPolynomial ι K) : q (mB f) = eval x f :=
    DFunLike.congr_fun he f
  have hx : x ∈ S := by
    obtain ⟨I, hI⟩ := hS
    rw [hI]
    intro f hf
    have hv : f ∈ vanishingIdeal K S := fun z hz => (hI ▸ hz : z ∈ zeroLocus K I) f hf
    have h0 : mB f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
    change eval x f = 0
    rw [← heval, h0, map_zero]
  refine ⟨x, hx, funext fun i => ?_⟩
  change eval x (P i) = y i
  have hi := DFunLike.congr_fun hq (mA (X i))
  change q (mB (bind₁ P (X i))) = aeval y (X i) at hi
  rw [bind₁_X_right, aeval_X, heval] at hi
  exact hi

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open Polynomial

section CharacteristicPolynomialOfPrimaryParts

variable {K : Type} [Field K] {n : ℕ}

private theorem det_one_sub_of_isNilpotent {N : Matrix (Fin n) (Fin n) K}
    (hN : IsNilpotent N) : (1 - N).det = 1 := by
  have hpoly := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN).eq_zero
  have he := congrArg (Polynomial.eval (1 : K)) (sub_eq_zero.mp hpoly)
  rw [Matrix.eval_charpoly, eval_pow, eval_X, one_pow] at he
  simpa using he

variable [Infinite K]

/-- Adding a commuting nilpotent matrix leaves the characteristic
polynomial unchanged. -/
theorem charpoly_add_eq_of_isNilpotent_of_commute
    (A N : Matrix (Fin n) (Fin n) K) (hN : IsNilpotent N) (hc : Commute N A) :
    (A + N).charpoly = A.charpoly := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff
    (finite_setOfPred_isRoot (Matrix.charpoly_monic A).ne_zero)).mono
  rintro t ⟨_, ht⟩
  let M := Matrix.scalar (Fin n) t - A
  have ht' : A.charpoly.eval t ≠ 0 := ht
  rw [Matrix.eval_charpoly] at ht'
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr ht'
  obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hM
  have hcomm : Commute N M :=
    (Matrix.scalar_commute t (Commute.all t) N).symm.sub_right hc
  have hgN : Commute N g.val := hg ▸ hcomm
  have hgNi : Commute g.inv N := hgN.units_inv_right.symm
  obtain ⟨d, hd⟩ := hN
  have hnil : IsNilpotent (g.inv * N) := ⟨d, by rw [hgNi.mul_pow, hd, mul_zero]⟩
  have hfactor : M - N = M * (1 - g.inv * N) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hg, g.val_inv, one_mul]
  change (A + N).charpoly.eval t = A.charpoly.eval t
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, sub_add_eq_sub_sub]
  change (M - N).det = M.det
  rw [hfactor, Matrix.det_mul, det_one_sub_of_isNilpotent hnil, mul_one]

/-- Multiplying a matrix by a commuting unipotent matrix leaves the
characteristic polynomial unchanged. -/
theorem charpoly_mul_eq_of_isNilpotent_sub_one_of_commute
    (A U : Matrix (Fin n) (Fin n) K) (hU : IsNilpotent (U - 1)) (hc : Commute A U) :
    (A * U).charpoly = A.charpoly := by
  have h : Commute A (U - 1) := hc.sub_right (Commute.one_right A)
  obtain ⟨d, hd⟩ := hU
  have hn : IsNilpotent (A * (U - 1)) := ⟨d, by rw [h.mul_pow, hd, mul_zero]⟩
  have he : A + A * (U - 1) = A * U := by rw [mul_sub, mul_one, add_sub_cancel]
  rw [← he]
  exact charpoly_add_eq_of_isNilpotent_of_commute A _ hn
    ((Commute.refl A).mul_right h).symm

end CharacteristicPolynomialOfPrimaryParts

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

section DiagonalCharacteristicPolynomials

variable {K : Type} [Field K] {n : ℕ}

private noncomputable def diagonalSpectrumPolynomial (K : Type) [Field K] (n : ℕ)
    (b : Bool) : Polynomial (MvPolynomial (Bool × Fin n) K) :=
  ∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X (b, j)))

/-- The coefficients of the monic polynomial with a prescribed list of roots. -/
noncomputable def diagonalSpectrumPolynomials (K : Type) [Field K] (n : ℕ) :
    Bool × Fin (n + 1) → MvPolynomial (Bool × Fin n) K :=
  fun bi => (diagonalSpectrumPolynomial K n bi.1).coeff bi.2

theorem eval_diagonalSpectrumPolynomials (x : Bool × Fin n → K) (b : Bool) (j : Fin (n + 1)) :
    eval x (diagonalSpectrumPolynomials K n (b, j)) =
      (Matrix.diagonal (fun i => x (b, i))).charpoly.coeff j := by
  rw [Matrix.charpoly_diagonal]
  change (eval x) ((diagonalSpectrumPolynomial K n b).coeff j) = _
  rw [← Polynomial.coeff_map, diagonalSpectrumPolynomial, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_X]

/-- Specifying the two coefficient lists gives integral equations for
the original diagonal and inverse-diagonal coordinates. -/
theorem isIntegral_affineCoordinateRingPullback_diagonalSpectrum (S : Set (Bool × Fin n → K)) :
    (affineCoordinateRingPullback S (diagonalSpectrumPolynomials K n)).toRingHom.IsIntegral := by
  classical
  let P := diagonalSpectrumPolynomials K n
  let T := (fun x i => eval x (P i)) '' S
  let A := AffineCoordinateRing T
  let B := AffineCoordinateRing S
  let φ : A →ₐ[K] B := affineCoordinateRingPullback S P
  let mA := Ideal.Quotient.mkₐ K (vanishingIdeal K T)
  let mB := Ideal.Quotient.mkₐ K (vanishingIdeal K S)
  let : Algebra A B := φ.toRingHom.toAlgebra
  have hcomm (c : K) : algebraMap A B (algebraMap K A c) = algebraMap K B c := φ.commutes c
  have hvar (i : Bool × Fin n) : IsIntegral A (mB (MvPolynomial.X i)) := by
    rcases i with ⟨b, i⟩
    let H := diagonalSpectrumPolynomial K n b
    let Q := H.map mB.toRingHom
    have hQ : Q = ∏ j : Fin n, (Polynomial.X - Polynomial.C (mB (MvPolynomial.X (b, j)))) := by
      simp [Q, H, diagonalSpectrumPolynomial, Polynomial.map_prod]
    have hQm : Q.Monic := by
      rw [hQ]
      exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hHdeg : H.natDegree = n := by
      change (diagonalSpectrumPolynomial K n b).natDegree = n
      rw [diagonalSpectrumPolynomial,
        Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp
    have hQdeg : Q.natDegree ≤ n :=
      Polynomial.natDegree_map_le.trans_eq hHdeg
    have hL : Q ∈ Polynomial.lifts φ.toRingHom := by
      apply (Polynomial.lifts_iff_coeff_lifts Q).mpr
      intro j
      by_cases hj : j < n + 1
      · refine ⟨mA (MvPolynomial.X (b, ⟨j, hj⟩)), ?_⟩
        change mB (bind₁ P (MvPolynomial.X (b, ⟨j, hj⟩))) = (H.map mB.toRingHom).coeff j
        rw [bind₁_X_right, Polynomial.coeff_map]
        rfl
      · refine ⟨0, ?_⟩
        rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg (by omega))]
    obtain ⟨U, hU, _, hUm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hL hQm
    refine ⟨U, hUm, ?_⟩
    change Polynomial.eval₂ φ.toRingHom (mB (MvPolynomial.X (b, i))) U = 0
    rw [Polynomial.eval₂_eq_eval_map, hU, hQ, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  intro z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := vanishingIdeal K S) z
  change IsIntegral A (mB f)
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [show mB (MvPolynomial.C c) = algebraMap K B c from mB.commutes c, ← hcomm]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hvar i)

/-- Both coefficient lists of the diagonal coordinates of an affine
algebraic set form an affine algebraic set. -/
theorem diagonalSpectrum_image_eq_zeroLocus [IsAlgClosed K] (S : Set (Bool × Fin n → K))
    (hS : ∃ I : Ideal (MvPolynomial (Bool × Fin n) K), S = zeroLocus K I) :
    let F : (Bool × Fin n → K) → (Bool × Fin (n + 1) → K) :=
      fun x i => eval x (diagonalSpectrumPolynomials K n i)
    F '' S = zeroLocus K (vanishingIdeal K (F '' S)) :=
  polynomial_image_eq_zeroLocus_of_integral_pullback S hS _ (isIntegral_affineCoordinateRingPullback_diagonalSpectrum S)

end DiagonalCharacteristicPolynomials

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/RealAlgebraic/AlgebraicSet.lean#L421
private theorem polynomial_preimage_zeroLocus {K ι κ : Type} [Field K]
    (P : κ → MvPolynomial ι K) (I : Ideal (MvPolynomial κ K)) :
    (fun x i => eval x (P i)) ⁻¹' zeroLocus K I =
      zeroLocus K (I.map (bind₁ P).toRingHom) := by
  ext x
  change (∀ f ∈ I, aeval (fun i => aeval x (P i)) f = 0) ↔
    I.map (bind₁ P).toRingHom ≤ RingHom.ker (aeval x).toRingHom
  rw [Ideal.map_le_iff_le_comap]
  exact forall_congr' fun f => forall_congr' fun _ => (aeval_bind₁ x P f).symm.congr_left

/-- Polynomial equations satisfied on a dense set are satisfied on its
ambient affine set. -/
theorem polynomial_mapsTo_of_vanishingIdeal_eq {K ι κ : Type} [Field K]
    {S T : Set (ι → K)} (hST : vanishingIdeal K S = vanishingIdeal K T)
    (P : κ → MvPolynomial ι K) {U : Set (κ → K)}
    (hU : ∃ I : Ideal (MvPolynomial κ K), U = zeroLocus K I)
    (h : Set.MapsTo (fun x i => eval x (P i)) S U) :
    Set.MapsTo (fun x i => eval x (P i)) T U := by
  obtain ⟨I, rfl⟩ := hU
  change S ⊆ (fun x i => eval x (P i)) ⁻¹' zeroLocus K I at h
  change T ⊆ (fun x i => eval x (P i)) ⁻¹' zeroLocus K I
  rw [polynomial_preimage_zeroLocus] at h ⊢
  rw [le_zeroLocus_iff_le_vanishingIdeal, ← hST]
  exact le_zeroLocus_iff_le_vanishingIdeal.mp h

section DiagonalCosetCoordinates

variable {K : Type} [Field K] {n : ℕ}

def diagonalPairEntries (d : Fin n → Kˣ) : Bool × Fin n → K
  | (false, i) => (d i).val
  | (true, i) => (d i).inv

private noncomputable def diagonalCosetMatrixPolynomials (P s : KacMatrixGroup K n)
    (bi : MatrixPairIndices n) : MvPolynomial (Bool × Fin n) K :=
  rename (fun i => (bi.1, i)) (if bi.1 then
    diagonalConjugationForms P.val (P.inv * s.val) bi.2
    else diagonalConjugationForms (s.inv * P.val) P.inv bi.2)

private theorem eval_diagonalCosetMatrixPolynomials (P s : KacMatrixGroup K n) (d : Fin n → Kˣ) :
    (fun bi => eval (diagonalPairEntries d) (diagonalCosetMatrixPolynomials P s bi)) =
      matrixPairEntries (s⁻¹ * matrixDiagonalEmbedding P d) := by
  have he (a b : Matrix (Fin n) (Fin n) K) (x : Fin n → K) (i j : Fin n) :
      eval x (diagonalConjugationForms a b (i, j)) = (a * Matrix.diagonal x * b) i j := by
    simpa only [aeval_X, eval_X] using
      eval_diagonalConjugationForms a b x (MvPolynomial.X (i, j))
  funext bi
  obtain ⟨b, i, j⟩ := bi
  rw [diagonalCosetMatrixPolynomials, eval_rename]
  cases b
  · change eval (fun i => (d i).val) (diagonalConjugationForms (s.inv * P.val) P.inv (i, j)) =
      (s.inv * (matrixDiagonalEmbedding P d).val) i j
    rw [he, matrixDiagonalEmbedding_val]
    simp only [mul_assoc]
  · change eval (fun i => (d i).inv) (diagonalConjugationForms P.val (P.inv * s.val) (i, j)) =
      ((s⁻¹ * matrixDiagonalEmbedding P d)⁻¹).val i j
    rw [he, mul_inv_rev, inv_inv, ← map_inv]
    change _ = ((matrixDiagonalEmbedding P d⁻¹).val * s.val) i j
    rw [matrixDiagonalEmbedding_val]
    simp only [mul_assoc]
    rfl

/-- Coordinates for the part of the coset (sT) that is diagonal in basis (P). -/
def diagonalCosetCoordinateLocus (P s : KacMatrixGroup K n)
    (T : Subgroup (KacMatrixGroup K n)) : Set (Bool × Fin n → K) :=
  {x | ∃ d : Fin n → Kˣ, s⁻¹ * matrixDiagonalEmbedding P d ∈ T ∧ x = diagonalPairEntries d}

/-- Diagonal coordinates and their inverses give an affine algebraic
presentation of the intersection of a closed coset with a diagonal torus. -/
theorem diagonalCosetCoordinateLocus_isAlgebraic (P s : KacMatrixGroup K n)
    (T : Subgroup (KacMatrixGroup K n)) (hT : MatrixZariskiClosed T) :
    ∃ I : Ideal (MvPolynomial (Bool × Fin n) K),
      diagonalCosetCoordinateLocus P s T = zeroLocus K I := by
  obtain ⟨I, hI⟩ := (matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic T).mp hT
  let p (i : Fin n) : MvPolynomial (Bool × Fin n) K := X (false, i) * X (true, i) - 1
  let J := Ideal.span (Set.range p)
  let F := diagonalCosetMatrixPolynomials P s
  have hJ (x : Bool × Fin n → K) :
      x ∈ zeroLocus K J ↔ ∀ i, x (false, i) * x (true, i) = 1 := by
    rw [zeroLocus_span, Set.mem_ofPred_eq, Set.forall_mem_range]
    simp only [p, map_sub, map_mul, aeval_X, map_one, sub_eq_zero]
  have hElt (g : KacMatrixGroup K n) : matrixPairEntries g ∈ zeroLocus K I ↔ g ∈ T := by
    rw [← hI]
    constructor
    · rintro ⟨u, hu⟩
      exact (matrixPairEntries_injective hu) ▸ u.2
    · intro hg
      exact ⟨⟨g, hg⟩, rfl⟩
  let L := I.map (bind₁ F).toRingHom
  have hL (x : Bool × Fin n → K) :
      x ∈ zeroLocus K L ↔ (fun i => eval x (F i)) ∈ zeroLocus K I := by
    rw [← polynomial_preimage_zeroLocus F I]
    rfl
  refine ⟨J ⊔ L, ?_⟩
  ext x
  have hsup : x ∈ zeroLocus K (J ⊔ L) ↔ x ∈ zeroLocus K J ∧ x ∈ zeroLocus K L := by
    let N := RingHom.ker (aeval (R := K) x).toRingHom
    change J ⊔ L ≤ N ↔ J ≤ N ∧ L ≤ N
    exact sup_le_iff
  rw [hsup, hJ, hL]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨fun i => (d i).val_inv, ?_⟩
    rw [show F = diagonalCosetMatrixPolynomials P s from rfl, eval_diagonalCosetMatrixPolynomials]
    exact (hElt _).mpr hd
  · rintro ⟨hx, hF⟩
    let d (i : Fin n) : Kˣ := ⟨x (false, i), x (true, i), hx i, by rw [mul_comm, hx]⟩
    have hd : x = diagonalPairEntries d := by
      funext bi
      obtain ⟨b, i⟩ := bi
      cases b <;> rfl
    refine ⟨d, (hElt _).mp ?_, hd⟩
    rw [← eval_diagonalCosetMatrixPolynomials, ← hd]
    exact hF

end DiagonalCosetCoordinates

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

section StructuralInduction

variable {K : Type} [Field K] {n p : ℕ} [CharP K p]

private theorem charpoly_conj_matrix (g a : KacMatrixGroup K n) :
    (MulAut.conj g a).val.charpoly = a.val.charpoly := by
  change (g.val * a.val * (g⁻¹).val).charpoly = _
  rw [Matrix.GeneralLinearGroup.coe_inv]
  exact Matrix.charpoly_units_conj g a.val

private noncomputable def matrixPairCharpoly (a : KacMatrixGroup K n) (b : Bool) :
    Polynomial K := (if b then a.inv else a.val).charpoly

private theorem matrixPairCharpoly_conj (g a : KacMatrixGroup K n) (b : Bool) :
    matrixPairCharpoly (MulAut.conj g a) b = matrixPairCharpoly a b := by
  cases b
  · exact charpoly_conj_matrix g a
  · change (((MulAut.conj g) a)⁻¹).val.charpoly = (a⁻¹).val.charpoly
    rw [← map_inv]
    exact charpoly_conj_matrix g a⁻¹

private theorem matrixPairCharpoly_mul_unipotent [IsAlgClosed K] (hp : p.Prime) (a u : KacMatrixGroup K n)
    (hcomm : Commute a u) (hu : IsPrimePowerOrder p u) (b : Bool) :
    matrixPairCharpoly (a * u) b = matrixPairCharpoly a b := by
  let : Fact p.Prime := ⟨hp⟩
  have aux (v w : KacMatrixGroup K n) (hvw : Commute v w) (hw : IsPrimePowerOrder p w) :
      (v * w).val.charpoly = v.val.charpoly := by
    exact charpoly_mul_eq_of_isNilpotent_sub_one_of_commute _ _
      ((isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) w).mpr hw)
      (show Commute v.val w.val from congrArg Units.val hvw.eq)
  cases b
  · exact aux a u hcomm hu
  · change ((a * u)⁻¹).val.charpoly = (a⁻¹).val.charpoly
    have hcomm' := hcomm.inv_left.inv_right
    rw [mul_inv_rev, ← hcomm'.eq]
    obtain ⟨e, he⟩ := hu
    exact aux a⁻¹ u⁻¹ hcomm' ⟨e, by rw [inv_pow, he, inv_one]⟩

set_option maxHeartbeats 600000 in
private theorem eval_diagonalSpectrumPolynomials_diagonalPair
    (P : KacMatrixGroup K n) (d : Fin n → Kˣ) (b : Bool) (j : Fin (n + 1)) :
    eval (diagonalPairEntries d) (diagonalSpectrumPolynomials K n (b, j)) =
      (matrixPairCharpoly (matrixDiagonalEmbedding P d) b).coeff j := by
  have h (e : Fin n → Kˣ) :
      (matrixDiagonalEmbedding P e).val.charpoly = (Matrix.diagonal (fun i => (e i).val)).charpoly := by
    rw [matrixDiagonalEmbedding_val]
    change (P.val * Matrix.diagonal (fun i => (e i).val) * (P⁻¹ : KacMatrixGroup K n).val).charpoly = _
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact Matrix.charpoly_units_conj P _
  rw [eval_diagonalSpectrumPolynomials]
  cases b
  · exact congrArg (fun Q : Polynomial K => Q.coeff j) (h d).symm
  · change (Matrix.diagonal (fun i => (d i).inv)).charpoly.coeff j =
      ((matrixDiagonalEmbedding P d)⁻¹).val.charpoly.coeff j
    rw [← map_inv]
    exact congrArg (fun Q : Polynomial K => Q.coeff j) (h d⁻¹).symm

/-- If the prime-to-characteristic elements of the connected centralizer
are all conjugate into one torus there, that torus contains the original element. -/
private theorem matrixMem_torus_of_connectedCentralizer_conjugates [IsAlgClosed K]
    (hp : p.Prime) (hfinite : ∀ a : KacMatrixGroup K n, IsOfFinOrder a)
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    (s : J) (hps : p.Coprime (orderOf s.1))
    (T : Subgroup (KacMatrixGroup K n)) (hT : IsMatrixTorus T)
    (hTC : T ≤ matrixIdentityComponent (J ⊓ Subgroup.centralizer {s.1}))
    (hconj : ∀ a ∈ matrixIdentityComponent (J ⊓ Subgroup.centralizer {s.1}),
      p.Coprime (orderOf a) →
      ∃ g ∈ matrixIdentityComponent (J ⊓ Subgroup.centralizer {s.1}), MulAut.conj g a ∈ T) :
    s.1 ∈ T := by
  classical
  let C := matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n)))
  have hcent (c : C) : Commute s.1 c.1 :=
    (Subgroup.mem_centralizer_singleton_iff.mp (matrixIdentityComponent_le _ c.2).2).symm
  have hsim : ∃ P : KacMatrixGroup K n, s.1 ∈ (matrixDiagonalEmbedding P).range ∧
      T ≤ (matrixDiagonalEmbedding P).range := by
    obtain ⟨Q, hQ⟩ := hT.diagonal
    let g : Unit ⊕ T → KacMatrixGroup K n := Sum.elim (fun _ => s.1) Subtype.val
    have hss (i : Unit ⊕ T) : Module.End.IsSemisimple ((g i).val.mulVecLin :
        Module.End K (Fin n → K)) := by
      cases i with
      | inl _ => exact isSemisimple_mulVecLin_of_primeToOrder s.1 hps hp
      | inr t => exact isSemisimple_of_mem_matrixDiagonalEmbedding Q t.1 (hQ t.2)
    have hc (i j : Unit ⊕ T) : Commute (g i) (g j) := by
      rcases i with a | a <;> rcases j with b | b
      · exact Commute.refl s.1
      · exact hcent ⟨b.1, hTC b.2⟩
      · exact (hcent ⟨a.1, hTC a.2⟩).symm
      · exact isMatrixTorus_commute hT a.2 b.2
    obtain ⟨P, hP⟩ := exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute g hss hc
    exact ⟨P, hP (.inl ()), fun t ht => hP (.inr ⟨t, ht⟩)⟩
  obtain ⟨P, hsP, hTP⟩ := hsim
  let L := diagonalCosetCoordinateLocus P s.1 T
  let D (x : Bool × Fin n → K) (i : Bool × Fin (n + 1)) :=
    eval x (diagonalSpectrumPolynomials K n i)
  let Q (i : Bool × Fin (n + 1)) := matrixPairCharpolyCoeff K n i.1 i.2
  have hQ (g : KacMatrixGroup K n) (i : Bool × Fin (n + 1)) :
      eval (matrixPairEntries g) (Q i) = (matrixPairCharpoly g i.1).coeff i.2 :=
    eval_matrixPairCharpolyCoeff _ _ _
  have hL := diagonalCosetCoordinateLocus_isAlgebraic P s.1 T hT.closed
  have hD : ∃ I : Ideal (MvPolynomial (Bool × Fin (n + 1)) K), D '' L = zeroLocus K I :=
    ⟨_, diagonalSpectrum_image_eq_zeroLocus L hL⟩
  have hmaps : Set.MapsTo (fun x i => eval x (Q i))
      (Set.range fun gc : J × C => matrixPairEntries (MulAut.conj gc.1.1 (s.1 * gc.2.1))) (D '' L) := by
    rintro _ ⟨⟨g, c⟩, rfl⟩
    have hcf := C.subtype_injective.isOfFinOrder_iff.mp (hfinite c.1)
    obtain ⟨a, u, ha, hu, hau, hmul⟩ := exists_primeToOrder_mul_primePowerOrder hp c hcf
    have ha' : p.Coprime (orderOf a.1) := by
      change p.Coprime (orderOf (C.subtype a))
      rwa [orderOf_injective C.subtype C.subtype_injective a]
    obtain ⟨r, hr, hrat⟩ := hconj a.1 a.2 ha'
    let f := MulAut.conj r
    have hrs : f s.1 = s.1 := by
      change r * s.1 * r⁻¹ = s.1
      rw [(hcent ⟨r, hr⟩).eq.symm, mul_assoc, mul_inv_cancel, mul_one]
    obtain ⟨d, hd⟩ := ((matrixDiagonalEmbedding P).range).mul_mem hsP (hTP hrat)
    have hdL : diagonalPairEntries d ∈ L :=
      ⟨d, by simpa only [hd, inv_mul_cancel_left] using hrat, rfl⟩
    have hcu : f (s.1 * c.1) = (s.1 * f a.1) * f u.1 := by
      rw [← hmul, map_mul, hrs, Subgroup.coe_mul, map_mul, mul_assoc]
    have hu' : IsPrimePowerOrder p (f u.1) := by
      obtain ⟨k, hk⟩ := hu
      exact ⟨k, by rw [← map_pow, ← Subgroup.coe_pow, hk]; exact map_one f⟩
    have hcomm : Commute (s.1 * f a.1) (f u.1) :=
      ((hrs ▸ (hcent u).map f) : Commute s.1 (f u.1)).mul_left
        ((hau.map C.subtype).map f)
    refine ⟨diagonalPairEntries d, hdL, ?_⟩
    funext i
    obtain ⟨b, j⟩ := i
    change eval (diagonalPairEntries d) (diagonalSpectrumPolynomials K n (b, j)) =
      eval (matrixPairEntries (MulAut.conj g.1 (s.1 * c.1))) (Q (b, j))
    rw [eval_diagonalSpectrumPolynomials_diagonalPair P, hQ, matrixPairCharpoly_conj, hd]
    rw [← matrixPairCharpoly_conj r (s.1 * c.1) b, hcu,
      matrixPairCharpoly_mul_unipotent hp _ _ hcomm hu']
  have hwhole := polynomial_mapsTo_of_vanishingIdeal_eq
    (vanishingIdeal_matrixConjugation_connectedCentralizer_eq hp J hJ hJi s (hfinite s.1) hps)
    Q hD hmaps
  have hidentity := hwhole (show matrixPairEntries (1 : KacMatrixGroup K n) ∈ matrixPairLocus J
    from ⟨1, rfl⟩)
  obtain ⟨_, ⟨d, hdT, rfl⟩, hd⟩ := hidentity
  have hchar : (matrixDiagonalEmbedding P d).val.charpoly =
      (1 : Matrix (Fin n) (Fin n) K).charpoly := by
    ext j
    by_cases hj : j < n + 1
    · let i : Fin (n + 1) := ⟨j, hj⟩
      have h := congrFun hd (false, i)
      change eval (diagonalPairEntries d) (diagonalSpectrumPolynomials K n (false, i)) =
        eval (matrixPairEntries (1 : KacMatrixGroup K n)) (Q (false, i)) at h
      rw [eval_diagonalSpectrumPolynomials_diagonalPair P, hQ] at h
      exact h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, Polynomial.coeff_eq_zero_of_natDegree_lt]
      all_goals rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
  have hd1 := eq_one_of_isSemisimple_of_charpoly_eq_one _
    (isSemisimple_of_mem_matrixDiagonalEmbedding P _ ⟨d, rfl⟩) hchar
  rw [hd1, mul_one] at hdT
  exact T.inv_mem_iff.mp hdT

end StructuralInduction

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-497448.lean#L1322
private theorem exists_basicOpen_of_constructible {R : Type*} [CommRing R] [IsDomain R]
    (S : Set (PrimeSpectrum R)) (hS : Topology.IsConstructible S)
    (hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ S) :
    ∃ r : R, r ≠ 0 ∧ ∀ x : PrimeSpectrum R, r ∉ x.asIdeal → x ∈ S := by
  obtain ⟨parts, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hS
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus] at hgen
  obtain ⟨part, hp, hV, hD⟩ := hgen
  have hzero (i : Fin part.n) : part.g i = 0 := Ideal.mem_bot.mp (hV (Set.mem_range_self i))
  have hnon : part.f ≠ 0 := by
    intro H
    exact hD (fun z hz => by rw [Set.mem_singleton_iff.mp hz, H]; exact Ideal.zero_mem _)
  refine ⟨part.f, hnon, fun x hx => ?_⟩
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus]
  refine ⟨part, hp, ?_, ?_⟩
  · rintro y ⟨i, rfl⟩
    rw [hzero]
    exact Ideal.zero_mem _
  · exact fun H => hx (H (Set.mem_singleton _))

/-- The image of a nonempty principal open of an irreducible affine set
contains a nonempty principal open of the image closure. -/
theorem polynomial_image_principalOpen_contains_principalOpen
    {K ι κ : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    (hprime : (vanishingIdeal K S).IsPrime)
    (P : κ → MvPolynomial ι K) (q : MvPolynomial ι K) (hq : q ∉ vanishingIdeal K S) :
    let F (x : ι → K) (i : κ) := eval x (P i)
    ∃ r : MvPolynomial κ K, r ∉ vanishingIdeal K (F '' S) ∧
      ∀ y ∈ zeroLocus K (vanishingIdeal K (F '' S)), eval y r ≠ 0 →
        ∃ x ∈ S, eval x q ≠ 0 ∧ F x = y := by
  let F (x : ι → K) (i : κ) := eval x (P i)
  let T := F '' S
  let A := AffineCoordinateRing T
  let B := AffineCoordinateRing S
  let mA := Ideal.Quotient.mkₐ K (vanishingIdeal K T)
  let mB := Ideal.Quotient.mkₐ K (vanishingIdeal K S)
  let φ : A →ₐ[K] B := affineCoordinateRingPullback S P
  let : (vanishingIdeal K S).IsPrime := hprime
  let : IsDomain B := Ideal.Quotient.isDomain _
  let : IsDomain A := Function.Injective.isDomain φ (affineCoordinateRingPullback_injective S P)
  have ht : φ.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K A)
    rw [show φ.toRingHom.comp (algebraMap K A) = algebraMap K B from RingHom.ext φ.commutes]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let U : Set (PrimeSpectrum B) := PrimeSpectrum.basicOpen (mB q)
  have hU : Topology.IsConstructible U := PrimeSpectrum.isConstructible_basicOpen
  have hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.comap φ.toRingHom '' U := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_, ?_⟩
    · change mB q ∉ (⊥ : Ideal B)
      exact fun h => hq (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp h))
    · apply PrimeSpectrum.ext
      change Ideal.comap φ.toRingHom ⊥ = ⊥
      rw [← RingHom.ker_eq_comap_bot]
      exact (RingHom.injective_iff_ker_eq_bot _).mp (affineCoordinateRingPullback_injective S P)
  obtain ⟨r', hr', hrOpen⟩ := exists_basicOpen_of_constructible _
    (PrimeSpectrum.isConstructible_comap_image (RingHom.FinitePresentation.of_finiteType.mp ht) hU) hgen
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := vanishingIdeal K T) r'
  change mA r = r' at hr
  refine ⟨r, fun h => hr' (hr.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)), ?_⟩
  intro y hy hyr
  let e : A →ₐ[K] K := Ideal.Quotient.liftₐ _ (aeval y) (fun f hf => hy f hf)
  let z := PrimeSpectrum.comap e.toRingHom (IsLocalRing.closedPoint K)
  have hzr : r' ∉ z.asIdeal := by
    intro h
    change e r' ∈ (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal at h
    rw [← hr, closedPoint_field_asIdeal, Ideal.mem_bot] at h
    exact hyr h
  obtain ⟨b, hb, hbU⟩ := exists_ring_lift_of_comap_eq φ.toRingHom ht e.toRingHom hU (hrOpen z hzr)
  let x (i : ι) := b (mB (X i))
  have he : b.comp mB.toRingHom = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h := DFunLike.congr_fun hb (algebraMap K A c)
      change b (φ (algebraMap K A c)) = e (algebraMap K A c) at h
      rw [φ.commutes, e.commutes] at h
      change b (algebraMap K B c) = c at h
      change b (mB (C c)) = eval x (C c)
      rw [eval_C, show mB (C c) = algebraMap K B c from mB.commutes c, h]
    · intro i
      change x i = eval x (X i)
      rw [eval_X]
  have heval (f : MvPolynomial ι K) : b (mB f) = eval x f := DFunLike.congr_fun he f
  refine ⟨x, ?_, ?_, funext fun i => ?_⟩
  · obtain ⟨I, hI⟩ := hS
    rw [hI]
    intro f hf
    have hv : f ∈ vanishingIdeal K S := fun z hz => (hI ▸ hz : z ∈ zeroLocus K I) f hf
    have h0 : mB f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
    change eval x f = 0
    rw [← heval, h0, map_zero]
  · change b (mB q) ∉ (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal at hbU
    rwa [closedPoint_field_asIdeal, Ideal.mem_bot, heval] at hbU
  · have hi := DFunLike.congr_fun hb (mA (X i))
    change b (mB (bind₁ P (X i))) = aeval y (X i) at hi
    rw [bind₁_X_right, aeval_X, heval] at hi
    exact hi

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

section MatrixPrimaryPower

variable {K : Type} [Field K] {n p : ℕ}

private theorem matrix_primeToOrder_mul_primePowerOrder
    (hp : p.Prime) {C : Subgroup (KacMatrixGroup K n)} {c : KacMatrixGroup K n}
    (hc : c ∈ C) (hfinite : IsOfFinOrder c) :
    ∃ a ∈ C, ∃ u ∈ C, p.Coprime (orderOf a) ∧ IsPrimePowerOrder p u ∧
      Commute a u ∧ a * u = c := by
  let c' : C := ⟨c, hc⟩
  have hc' : IsOfFinOrder c' := C.subtype_injective.isOfFinOrder_iff.mp hfinite
  obtain ⟨a, u, ha, hu, hcomm, he⟩ := exists_primeToOrder_mul_primePowerOrder hp c' hc'
  refine ⟨a.1, a.2, u.1, u.2, ?_, ?_, hcomm.map C.subtype, congrArg Subtype.val he⟩
  · change p.Coprime (orderOf (C.subtype a))
    rwa [orderOf_injective C.subtype C.subtype_injective]
  · exact (isPrimePowerOrder_map_iff C.subtype C.subtype_injective p u).mpr hu

private theorem matrix_pow_eq_one_of_primePowerOrder [CharP K p]
    (hp : p.Prime) (hn : n ≤ p) {u : KacMatrixGroup K n}
    (hu : IsPrimePowerOrder p u) : u ^ p = 1 := by
  cases n with
  | zero => exact Units.ext (Subsingleton.elim _ _)
  | succ n =>
    let : Fact p.Prime := ⟨hp⟩
    let N := u.val - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    have hnil : IsNilpotent N := (isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) u).mpr hu
    have hchar := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
    have hN := Matrix.aeval_self_charpoly N
    rw [hchar, map_pow, Polynomial.aeval_X, Fintype.card_fin] at hN
    have hz : N ^ p = 0 := pow_eq_zero_of_le hn hN
    apply Units.ext
    change u.val ^ p = 1
    rwa [show N = u.val - 1 from rfl, sub_pow_char_of_commute p (Commute.one_right u.val),
      one_pow, sub_eq_zero] at hz

private noncomputable def matrixPowerPairPolynomials (e : ℕ) :
    MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K :=
  fun i => (pairVariables K n i.1 ^ e) i.2.1 i.2.2

private theorem eval_matrixPowerPairPolynomials (e : ℕ) (g : KacMatrixGroup K n) :
    (fun i => eval (matrixPairEntries g) (matrixPowerPairPolynomials e i)) =
      matrixPairEntries (g ^ e) := by
  funext i
  obtain ⟨b, i, j⟩ := i
  change (((pairVariables K n b) ^ e).map (eval (matrixPairEntries g))) i j = _
  rw [Matrix.map_pow, eval_pairVariables]
  cases b
  · exact congrArg (fun A : Matrix (Fin n) (Fin n) K => A i j)
      (Units.val_pow_eq_pow_val g e).symm
  · change (g.inv ^ e) i j = ((g ^ e)⁻¹).val i j
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    rfl

private theorem continuous_matrixZariski_pow (e : ℕ) (J : Subgroup (KacMatrixGroup K n)) :
    @Continuous J J (matrixZariski J) (matrixZariski J) (fun g : J => g ^ e) := by
  apply continuous_matrixZariski_of_polynomials _ (matrixPowerPairPolynomials e)
  intro g i
  exact (congrFun (eval_matrixPowerPairPolynomials e g.1) i).symm

end MatrixPrimaryPower

section RegularConjugates

variable {K : Type} [Field K] {n p : ℕ}

private theorem matrixZariski_isOpen_nonvanishing (J : Subgroup (KacMatrixGroup K n))
    (f : MvPolynomial (MatrixPairIndices n) K) :
    @IsOpen J (matrixZariski J) {g : J | eval (matrixPairEntries g.1) f ≠ 0} := by
  let : TopologicalSpace J := matrixZariski J
  apply isClosed_compl_iff.mp
  apply matrixZariski_isClosed_iff.mpr
  refine ⟨Ideal.span {f}, ?_⟩
  ext g
  simp [zeroLocus_span, aeval_eq_eval]

private theorem matrixCentralizer_conj_eq_of_centralizer_eq
    {T : Subgroup (KacMatrixGroup K n)} {a : KacMatrixGroup K n}
    (g : KacMatrixGroup K n)
    (h : Subgroup.centralizer ({a} : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (T : Set (KacMatrixGroup K n))) :
    Subgroup.centralizer ({MulAut.conj g a} : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (T.map (MulAut.conj g).toMonoidHom : Set (KacMatrixGroup K n)) := by
  let f := MulAut.conj g
  ext b
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_iff]
  have ha : Commute (f.symm b) a ↔ f.symm b ∈ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
    rw [← h, Subgroup.mem_centralizer_singleton_iff]
    rfl
  constructor
  · intro hb c hc
    obtain ⟨d, hd, rfl⟩ := hc
    have hb' : Commute (f.symm b) a := by
      apply f.injective
      simpa only [map_mul, MulEquiv.apply_symm_apply] using hb
    have hd' := Subgroup.mem_centralizer_iff.mp (ha.mp hb') d hd
    have hmap := congrArg f hd'
    change f d * b = b * f d
    simpa only [map_mul, MulEquiv.apply_symm_apply] using hmap
  · intro hb
    have hb' : f.symm b ∈ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro d hd
      apply f.injective
      simpa only [map_mul, MulEquiv.apply_symm_apply] using hb (f d) ⟨d, hd, rfl⟩
    have he := congrArg f (ha.mpr hb').eq
    simpa only [map_mul, MulEquiv.apply_symm_apply] using he

set_option maxHeartbeats 1800000 in
private theorem exists_isOpen_nonempty_regular_conjugates [IsAlgClosed K] [CharP K p]
    (hp : p.Prime) (hn : n ≤ p) (hfinite : ∀ a : KacMatrixGroup K n, IsOfFinOrder a)
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixMaximalTorus J T)
    (hcover : ∀ a ∈ matrixConnectedCentralizer J T, p.Coprime (orderOf a) →
      ∃ U ≤ matrixConnectedCentralizer J T, IsMatrixTorus U ∧ a ∈ U) :
    ∃ O : Set J, @IsOpen J (matrixZariski J) O ∧ O.Nonempty ∧
      ∀ x ∈ O, ∃ g : J,
        x.1 ^ p ∈ T.map (MulAut.conj g.1).toMonoidHom ∧
        Subgroup.centralizer ({x.1 ^ p} : Set (KacMatrixGroup K n)) =
          Subgroup.centralizer (T.map (MulAut.conj g.1).toMonoidHom : Set (KacMatrixGroup K n)) := by
  classical
  let C₀ := matrixConnectedCentralizer J T
  have hC₀ := matrixZariskiClosed_irreducible_matrixIdentityComponent
    (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer (T : Set (KacMatrixGroup K n))))
  obtain ⟨P, hP⟩ := hT.2.1.diagonal
  let δ (i : Fin n) := matrixConjEntryPolynomial P⁻¹ false i i
  let w (i : Fin n) (a : T) := eval (matrixPairEntries a.1) (δ i)
  have hδ (a : KacMatrixGroup K n) (i : Fin n) :
      eval (matrixPairEntries a) (δ i) = ((P⁻¹).val * a.val * (P⁻¹).inv) i i :=
    eval_matrixConjEntryPolynomial P⁻¹ a false i i
  have hcent (a : T) (ha : ∀ i j, w i a = w j a → w i = w j) :
      Subgroup.centralizer ({a.1} : Set (KacMatrixGroup K n)) =
        Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
    apply matrixCentralizer_singleton_eq_of_separates hP a.2
    intro i j hij t
    rw [← hδ a.1, ← hδ a.1] at hij
    rw [← hδ t.1, ← hδ t.1]
    exact congrFun (ha i j hij) t
  obtain ⟨t, ht⟩ := exists_separates_matrixRegularFunctions hT.2.1.irreducible δ
  have htsep (i j) : w i t = w j t → w i = w j := fun h => funext (ht i j h)
  let s : J := ⟨t.1, hT.1 t.2⟩
  have hCs : matrixIdentityComponent (J ⊓ Subgroup.centralizer {s.1}) = C₀ := by
    change matrixIdentityComponent (J ⊓ Subgroup.centralizer {t.1}) = _
    rw [hcent t htsep]
    rfl
  let S := affineProduct (matrixPairLocus J) (matrixPairLocus C₀)
  let M := matrixConjugationPairPolynomials s.1
  let F (z : (MatrixPairIndices n ⊕ MatrixPairIndices n) → K) (i : MatrixPairIndices n) :=
    eval z (M i)
  have hSalg := affineProduct_isAlgebraic
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic J).mp hJ)
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic C₀).mp hC₀.1)
  let : (vanishingIdeal K (matrixPairLocus J)).IsPrime := (matrixZariski_irreducible_univ_iff J).mp hJi
  let : (vanishingIdeal K (matrixPairLocus C₀)).IsPrime := (matrixZariski_irreducible_univ_iff C₀).mp hC₀.2
  have hSprime := vanishingIdeal_affineProduct_isPrime (matrixPairLocus J) (matrixPairLocus C₀)
  have himage : vanishingIdeal K (F '' S) = vanishingIdeal K (matrixPairLocus J) := by
    have H := vanishingIdeal_matrixConjugation_connectedCentralizer_eq hp J hJ hJi s
      (hfinite s.1) (coprime_orderOf_of_mem_matrixTorus hp hT.2.1 (hfinite s.1) t.2)
    rw [hCs] at H
    convert H using 2
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨g, hg⟩ := hx.1
      obtain ⟨c, hc⟩ := hx.2
      exact ⟨(g, c), (eval_matrixConjugationPairPolynomials s.1 g.1 c.1 x hg.symm hc.symm).symm⟩
    · rintro ⟨⟨g, c⟩, rfl⟩
      let x := Sum.elim (matrixPairEntries g.1) (matrixPairEntries c.1)
      refine ⟨x, sumElim_mem_affineProduct ⟨g, rfl⟩ ⟨c, rfl⟩, ?_⟩
      exact eval_matrixConjugationPairPolynomials s.1 g.1 c.1 x rfl rfl
  let L (i : MatrixPairIndices n) := matrixTranslateAndOnePolynomials s.1 (Sum.inl i)
  let R (i : Fin n) := bind₁ L (bind₁ (matrixPowerPairPolynomials p) (δ i))
  have hL (c : KacMatrixGroup K n) :
      (fun i => eval (matrixPairEntries c) (L i)) = matrixPairEntries (s.1 * c) := by
    funext i
    exact congrFun (eval_matrixTranslateAndOnePolynomials s.1 c) (Sum.inl i)
  have hR (c : KacMatrixGroup K n) (i : Fin n) :
      eval (matrixPairEntries c) (R i) =
        eval (matrixPairEntries ((s.1 * c) ^ p)) (δ i) := by
    change eval (matrixPairEntries c) (bind₁ L (bind₁ (matrixPowerPairPolynomials p) (δ i))) = _
    rw [eval_bind₁_matrix _ _ L (fun j => (congrFun (hL c) j).symm),
      eval_bind₁_matrix _ _ (matrixPowerPairPolynomials p)
        (fun j => (congrFun (eval_matrixPowerPairPolynomials p (s.1 * c)) j).symm)]
  let A := Finset.univ.filter (fun ij : Fin n × Fin n => w ij.1 ≠ w ij.2)
  let q : MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K := rename Sum.inr (∏ ij ∈ A, (R ij.1 - R ij.2))
  have hqEval (g c : KacMatrixGroup K n) :
      eval (Sum.elim (matrixPairEntries g) (matrixPairEntries c)) q =
        ∏ ij ∈ A, (eval (matrixPairEntries ((s.1 * c) ^ p)) (δ ij.1) -
          eval (matrixPairEntries ((s.1 * c) ^ p)) (δ ij.2)) := by
    change eval (Sum.elim (matrixPairEntries g) (matrixPairEntries c))
      (rename Sum.inr (∏ ij ∈ A, (R ij.1 - R ij.2))) = _
    rw [eval_rename, map_prod]
    simp only [map_sub]
    apply Finset.prod_congr rfl
    intro ij _
    exact congrArg₂ (· - ·) (hR c _) (hR c _)
  have hwpow (a : T) (i : Fin n) :
      w i (a ^ p) = (w i a) ^ p := by
    obtain ⟨d, hd⟩ := hP a.2
    change eval (matrixPairEntries (a.1 ^ p)) (δ i) = eval (matrixPairEntries a.1) (δ i) ^ p
    have h (e : Fin n → Kˣ) :
        eval (matrixPairEntries (matrixDiagonalEmbedding P e)) (δ i) = (e i).val := by
      rw [hδ]
      change (P⁻¹ * matrixDiagonalEmbedding P e * P).val i i = _
      rw [matrixDiagonalEmbedding_cancel_conj]
      exact Matrix.diagonal_apply_eq _ _
    rw [← hd, ← map_pow, h, h]
    exact Units.val_pow_eq_pow_val (d i) p
  let : Fact p.Prime := ⟨hp⟩
  have hpowSep (a : T) (i j : Fin n) (he : w i (a ^ p) = w j (a ^ p)) : w i a = w j a := by
    rw [hwpow, hwpow] at he
    exact frobenius_inj K p he
  have hq : q ∉ vanishingIdeal K S := by
    intro h
    let x := Sum.elim (matrixPairEntries (1 : KacMatrixGroup K n)) (matrixPairEntries (1 : KacMatrixGroup K n))
    have hx : x ∈ S := sumElim_mem_affineProduct
      (⟨1, rfl⟩ : matrixPairEntries _ ∈ matrixPairLocus J)
      (⟨1, rfl⟩ : matrixPairEntries _ ∈ matrixPairLocus C₀)
    have he : eval x q = 0 := h x hx
    rw [hqEval, mul_one] at he
    obtain ⟨ij, hij, heq⟩ := Finset.prod_eq_zero_iff.mp he
    exact (Finset.mem_filter.mp hij).2 (htsep _ _ (hpowSep t _ _ (sub_eq_zero.mp heq)))
  obtain ⟨r, hr, hRopen⟩ := polynomial_image_principalOpen_contains_principalOpen S hSalg
    hSprime M q hq
  rw [himage] at hr hRopen
  refine ⟨_, matrixZariski_isOpen_nonvanishing J r, ?_, ?_⟩
  · by_contra h
    apply hr
    rintro _ ⟨g, rfl⟩
    by_contra hg
    exact h ⟨g, hg⟩
  · intro x hx
    have hx' : matrixPairEntries x.1 ∈ zeroLocus K (vanishingIdeal K (matrixPairLocus J)) :=
      zeroLocus_vanishingIdeal_le _ ⟨x, rfl⟩
    obtain ⟨z, hz, hzq, hzx⟩ := hRopen _ hx' hx
    obtain ⟨g, hg⟩ := hz.1
    obtain ⟨c, hc⟩ := hz.2
    obtain ⟨b, hb, u, hu, hpb, hpu, hbu, hmul⟩ :=
      matrix_primeToOrder_mul_primePowerOrder hp c.2 (hfinite c.1)
    have hbT : b ∈ T := (mem_matrixMaximalTorus_iff_primeToOrder_in_connectedCentralizer
      hp hJ hT hcover hb (hfinite b)).mpr hpb
    let a : T := t * ⟨b, hbT⟩
    have htcomm : Commute t.1 u := Subgroup.mem_centralizer_iff.mp (matrixConnectedCentralizer_le J T hu).2 t.1 t.2
    have hau : Commute a.1 u := htcomm.mul_left hbu
    have hsc : s.1 * c.1 = a.1 * u := by
      rw [← hmul, ← mul_assoc]
      rfl
    have hpowe : (s.1 * c.1) ^ p = (a.1 ^ p) := by
      rw [hsc, hau.mul_pow, matrix_pow_eq_one_of_primePowerOrder hp hn hpu, mul_one]
    rw [← affineProduct_eq_sumElim z, ← hg, ← hc, hqEval, hpowe] at hzq
    have hasep (i j) (h : w i (a ^ p) = w j (a ^ p)) : w i = w j := by
      by_contra hd
      have hmem : (i, j) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
      have he : eval (matrixPairEntries (a.1 ^ p)) (δ i) -
          eval (matrixPairEntries (a.1 ^ p)) (δ j) = 0 := sub_eq_zero.mpr h
      exact hzq (Finset.prod_eq_zero hmem he)
    have hxg : MulAut.conj g.1 (s.1 * c.1) = x.1 := by
      apply matrixPairEntries_injective
      exact (eval_matrixConjugationPairPolynomials s.1 g.1 c.1 z hg.symm hc.symm).symm.trans hzx
    have hxp : MulAut.conj g.1 (a.1 ^ p) = x.1 ^ p := by
      rw [← hpowe, map_pow, hxg]
    refine ⟨g, ⟨a.1 ^ p, T.pow_mem a.2 p, hxp⟩, ?_⟩
    rw [← hxp]
    exact matrixCentralizer_conj_eq_of_centralizer_eq g.1 (hcent (a ^ p) hasep)

end RegularConjugates

end OMA.KacQuasifree

namespace OMA.KacQuasifree

section MatrixToriInduction

variable {K : Type} [Field K] {n p : ℕ}

private theorem matrixMaximalTori_eq_of_centralizer_eq [IsAlgClosed K]
    {J T U : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    (hT : IsMatrixMaximalTorus J T) (hU : IsMatrixMaximalTorus J U)
    (h : Subgroup.centralizer (T : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (U : Set (KacMatrixGroup K n))) : T = U := by
  have hh := (isMatrixMaximalTorus_connectedCentralizer_iff hJ hU).mpr rfl
  rw [← h] at hh
  exact ((isMatrixMaximalTorus_connectedCentralizer_iff hJ hT).mp hh).symm

private theorem matrixCentralizer_mul_eq_of_central
    {J : Subgroup (KacMatrixGroup K n)} {s a : KacMatrixGroup K n}
    (h : s ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n))) :
    J ⊓ Subgroup.centralizer ({s * a} : Set (KacMatrixGroup K n)) =
      J ⊓ Subgroup.centralizer ({a} : Set (KacMatrixGroup K n)) := by
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  apply and_congr_right
  intro hg
  have hgs := Subgroup.mem_centralizer_iff.mp h g hg
  rw [← mul_assoc, hgs, mul_assoc, mul_assoc, mul_right_inj]

private theorem matrixMaximalTori_eq_of_connectedCentralizer_eq [IsAlgClosed K]
    {J T U : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    (hT : IsMatrixMaximalTorus J T) (hU : IsMatrixMaximalTorus J U)
    (h : matrixConnectedCentralizer J T = matrixConnectedCentralizer J U) :
    T = U := by
  have hh := (isMatrixMaximalTorus_connectedCentralizer_iff hJ hU).mpr rfl
  change IsMatrixMaximalTorus (matrixConnectedCentralizer J U) U at hh
  rw [← h] at hh
  exact ((isMatrixMaximalTorus_connectedCentralizer_iff hJ hT).mp hh).symm

private theorem isMatrixMaximalTorus_map_conj_mem {J T : Subgroup (KacMatrixGroup K n)}
    (hT : IsMatrixMaximalTorus J T) (g : J) :
    IsMatrixMaximalTorus J (T.map (MulAut.conj g.1).toMonoidHom) := by
  have hm := isMatrixMaximalTorus_map (MulAut.conj g.1)
    (isMatrixTorus_map_conj g.1) (isMatrixTorus_map_conj g.1⁻¹) hT
  rwa [map_conj_group g] at hm

private theorem matrixSemisimpleContainment_of_all_central [IsAlgClosed K] [CharP K p]
    (hp : p.Prime) (hn : n ≤ p) (hfinite : ∀ a : KacMatrixGroup K n, IsOfFinOrder a)
    {J : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    (hcent : ∀ s ∈ J, p.Coprime (orderOf s) →
      s ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n))) :
    ∃ T ≤ J, IsMatrixTorus T ∧ ∀ s ∈ J, p.Coprime (orderOf s) → s ∈ T := by
  let S : Subgroup (KacMatrixGroup K n) :=
    { carrier := {g | g ∈ J ∧ p.Coprime (orderOf g)}
      one_mem' := ⟨J.one_mem, by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨J.mul_mem ha.1 hb.1,
        (ha.2.mul_right hb.2).coprime_dvd_right
          (Commute.orderOf_mul_dvd_mul_orderOf
            (show Commute a b from (Subgroup.mem_centralizer_iff.mp (hcent a ha.1 ha.2) b hb.1).symm))⟩
      inv_mem' := fun {a} ha => ⟨J.inv_mem ha.1, (orderOf_inv a).symm ▸ ha.2⟩ }
  let A : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace A := matrixZariski A
  let : TopologicalSpace J := matrixZariski J
  let f : J → A := fun g => ⟨g.1 ^ p, Subgroup.mem_top _⟩
  have hf : Continuous f :=
    (matrixZariski_isInducing_inclusion (show J ≤ A from le_top)).continuous.comp
      (continuous_matrixZariski_pow p J)
  have he : f '' (Set.univ : Set J) = (S.subgroupOf A : Set A) := by
    ext x
    constructor
    · rintro ⟨g, -, rfl⟩
      obtain ⟨a, _, u, _, ha, hu, hau, he⟩ :=
        matrix_primeToOrder_mul_primePowerOrder hp g.2 (hfinite g.1)
      refine ⟨J.pow_mem g.2 p, ?_⟩
      change p.Coprime (orderOf (g.1 ^ p))
      rw [← he, hau.mul_pow, matrix_pow_eq_one_of_primePowerOrder hp hn hu, mul_one]
      exact ha.coprime_dvd_right (orderOf_pow_dvd _)
    · intro hx
      have hx' : x.1 ∈ J ∧ p.Coprime (orderOf x.1) := hx
      obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hx'.2
      refine ⟨⟨x.1 ^ m, J.pow_mem hx'.1 m⟩, Set.mem_univ _, Subtype.ext ?_⟩
      change (x.1 ^ m) ^ p = x.1
      rwa [pow_right_comm]
  obtain ⟨P, hP⟩ := exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute
    (fun s : S => s.1)
    (fun s => isSemisimple_mulVecLin_of_primeToOrder s.1 s.2.2 hp)
    (fun a b => (Subgroup.mem_centralizer_iff.mp (hcent a.1 a.2.1 a.2.2) b.1 b.2.1).symm)
  refine ⟨matrixSubgroupClosure S, matrixSubgroupClosure_le (fun _ hg => hg.1) hJ,
    ⟨matrixZariskiClosed_matrixSubgroupClosure S, ?_,
      ⟨P, matrixSubgroupClosure_le (fun g hg => hP ⟨g, hg⟩)
        (matrixZariskiClosed_matrixDiagonalEmbedding_range P)⟩⟩, ?_⟩
  · apply (matrixZariski_irreducible_subgroupOf_top_iff _).mp
    rw [matrixSubgroupClosure_subgroupOf_top, ← he]
    exact (hJi.image f hf.continuousOn).closure
  · exact fun s hs hps => le_matrixSubgroupClosure S (show s ∈ S from ⟨hs, hps⟩)

private theorem matrixMem_torus_of_regular_conjugates [IsAlgClosed K]
    {J T : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ) (hT : IsMatrixMaximalTorus J T)
    (s : J) (hps : p.Coprime (orderOf s.1))
    (hsc : s.1 ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n)))
    (O : Set J) (hO : @IsOpen J (matrixZariski J) O) (hOne : O.Nonempty)
    (hregular : ∀ x ∈ O, ∃ g : J,
      x.1 ^ p ∈ T.map (MulAut.conj g.1).toMonoidHom ∧
      Subgroup.centralizer ({x.1 ^ p} : Set (KacMatrixGroup K n)) =
        Subgroup.centralizer (T.map (MulAut.conj g.1).toMonoidHom : Set (KacMatrixGroup K n))) :
    s.1 ∈ T := by
  let : TopologicalSpace J := matrixZariski J
  let : PreirreducibleSpace J := ⟨hJi.2⟩
  let : SeparatelyContinuousMul J := matrixZariski_separatelyContinuousMul J
  have hpre : IsOpen ((fun x : J => s * x) ⁻¹' O) := hO.preimage (continuous_const_mul s)
  have hne : ((fun x : J => s * x) ⁻¹' O).Nonempty := by
    obtain ⟨y, hy⟩ := hOne
    exact ⟨s⁻¹ * y, by simpa only [Set.mem_preimage, mul_inv_cancel_left] using hy⟩
  obtain ⟨x, hx, hsx⟩ := nonempty_preirreducible_inter hO hpre hOne hne
  obtain ⟨g, hg, hgc⟩ := hregular x hx
  obtain ⟨j, hj, hjc⟩ := hregular (s * x) hsx
  let T' := T.map (MulAut.conj g.1).toMonoidHom
  let U' := T.map (MulAut.conj j.1).toMonoidHom
  have hscomm : Commute s.1 x.1 := (Subgroup.mem_centralizer_iff.mp hsc x.1 x.2).symm
  have hsp : s.1 ^ p ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n)) :=
    (Subgroup.centralizer (J : Set (KacMatrixGroup K n))).pow_mem hsc p
  have hcent : J ⊓ Subgroup.centralizer ({(s * x).1 ^ p} : Set (KacMatrixGroup K n)) =
      J ⊓ Subgroup.centralizer ({x.1 ^ p} : Set (KacMatrixGroup K n)) := by
    change J ⊓ Subgroup.centralizer ({(s.1 * x.1) ^ p} : Set (KacMatrixGroup K n)) = _
    rw [hscomm.mul_pow, matrixCentralizer_mul_eq_of_central hsp]
  have hTU : T' = U' := by
    apply matrixMaximalTori_eq_of_connectedCentralizer_eq hJ
      (isMatrixMaximalTorus_map_conj_mem hT g) (isMatrixMaximalTorus_map_conj_mem hT j)
    change matrixIdentityComponent (J ⊓ Subgroup.centralizer (T' : Set _)) =
      matrixIdentityComponent (J ⊓ Subgroup.centralizer (U' : Set _))
    rw [← hgc, ← hjc, hcent]
  have hsT' : s.1 ^ p ∈ T' := by
    change (s.1 * x.1) ^ p ∈ U' at hj
    rw [hscomm.mul_pow, ← hTU] at hj
    have hh := T'.mul_mem hj (T'.inv_mem hg)
    simpa only [mul_inv_cancel_right] using hh
  obtain ⟨a, ha, he⟩ := hsT'
  have he' : MulAut.conj g.1 a = s.1 ^ p := he
  have hgs := Subgroup.mem_centralizer_iff.mp hsp g.1 g.2
  have hfix : MulAut.conj g.1 (s.1 ^ p) = s.1 ^ p := by
    rw [MulAut.conj_apply, hgs, mul_inv_cancel_right]
  have hmem : s.1 ^ p ∈ T := (MulAut.conj g.1).injective (he'.trans hfix.symm) ▸ ha
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hps
  exact hm ▸ T.pow_mem hmem m

set_option maxHeartbeats 1000000 in
/-- In characteristic at least the matrix size, every connected closed
matrix group over an algebraic closure of a finite field contains each
semisimple element in a torus, and its maximal tori are conjugate. -/
theorem matrixSemisimpleContainment_and_maximalToriConjugate [IsAlgClosed K] [CharP K p]
    (hp : p.Prime) (hn : n ≤ p) (hfinite : ∀ a : KacMatrixGroup K n, IsOfFinOrder a)
    (G : Subgroup (KacMatrixGroup K n)) :
    MatrixSemisimpleContainment p G ∧ MatrixMaximalToriConjugate G := by
  let Cover (J : Subgroup (KacMatrixGroup K n)) :=
    ∀ s ∈ J, p.Coprime (orderOf s) → ∃ T ≤ J, IsMatrixTorus T ∧ s ∈ T
  let Conj (J : Subgroup (KacMatrixGroup K n)) :=
    ∀ T U, IsMatrixMaximalTorus J T → IsMatrixMaximalTorus J U →
      ∃ g ∈ J, T.map (MulAut.conj g).toMonoidHom = U
  have H (d : ℕ) : ∀ (J : Subgroup (KacMatrixGroup K n)), MatrixZariskiClosed J →
      ∀ hJi : @IsIrreducible J (matrixZariski J) Set.univ,
        matrixSubgroupCoheight J hJi = d → Cover J ∧ Conj J := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro J hJ hJi hd
      have hproper {D : Subgroup (KacMatrixGroup K n)} (hD : MatrixZariskiClosed D)
          (hDi : @IsIrreducible D (matrixZariski D) Set.univ) (hlt : D < J) :
          Cover D ∧ Conj D :=
        ih _ ((matrixSubgroupCoheight_lt_of_lt hD hDi hJi hlt).trans_eq hd) D hD hDi rfl
      have hnoncent (s : J) (hps : p.Coprime (orderOf s.1))
          (hs : s.1 ∉ Subgroup.centralizer (J : Set (KacMatrixGroup K n))) :
          ∃ T ≤ J, IsMatrixTorus T ∧ s.1 ∈ T := by
        let C := matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n)))
        have hCJ : C ≤ J := (matrixIdentityComponent_le _).trans inf_le_left
        have hlt : C < J := by
          refine lt_of_le_of_ne hCJ (fun he => hs ?_)
          apply Subgroup.mem_centralizer_iff.mpr
          intro a ha
          have ha' : a ∈ C := he.symm ▸ ha
          exact Subgroup.mem_centralizer_singleton_iff.mp (matrixIdentityComponent_le _ ha').2
        obtain ⟨hC, hCi⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent
          (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer {s.1}))
        obtain ⟨hcoverC, hconjC⟩ := hproper hC hCi hlt
        obtain ⟨T, hT⟩ := exists_matrixMaximalTorus C
        refine ⟨T, hT.1.trans hCJ, hT.2.1, ?_⟩
        apply matrixMem_torus_of_connectedCentralizer_conjugates hp hfinite J hJ hJi s hps T hT.2.1 hT.1
        intro a ha hpa
        obtain ⟨A, hAC, hA, haA⟩ := hcoverC a ha hpa
        obtain ⟨B, hB, hAB⟩ := exists_matrixMaximalTorus_containing hA hAC
        obtain ⟨g, hg, he⟩ := hconjC B T hB hT
        exact ⟨g, hg, he ▸ ⟨a, hAB haA, rfl⟩⟩
      by_cases hall : ∀ T, IsMatrixMaximalTorus J T →
          T ≤ Subgroup.centralizer (J : Set (KacMatrixGroup K n))
      · have hallsem (s : KacMatrixGroup K n) (hs : s ∈ J) (hps : p.Coprime (orderOf s)) :
            s ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n)) := by
          by_contra hn
          obtain ⟨T, hTJ, hT, hsT⟩ := hnoncent ⟨s, hs⟩ hps hn
          obtain ⟨U, hU, hTU⟩ := exists_matrixMaximalTorus_containing hT hTJ
          exact hn (hall U hU (hTU hsT))
        obtain ⟨T, hTJ, hT, hTall⟩ :=
          matrixSemisimpleContainment_of_all_central hp hn hfinite hJ hJi hallsem
        refine ⟨fun s hs hps => ⟨T, hTJ, hT, hTall s hs hps⟩, ?_⟩
        have huniq (U : Subgroup (KacMatrixGroup K n)) (hU : IsMatrixMaximalTorus J U) : T = U := by
          have hUT : U ≤ T := fun s hs => hTall s (hU.1 hs)
            (coprime_orderOf_of_mem_matrixTorus hp hU.2.1 (hfinite s) hs)
          exact hU.2.2 T hTJ hT hUT
        intro A B hA hB
        refine ⟨1, J.one_mem, ?_⟩
        have he : A = B := (huniq A hA).symm.trans (huniq B hB)
        rw [← he]
        exact map_conj_group (⟨1, A.one_mem⟩ : A)
      · push Not at hall
        obtain ⟨T, hT, hTnc⟩ := hall
        have hproperT (U : Subgroup (KacMatrixGroup K n)) (hU : IsMatrixMaximalTorus J U) :
            matrixConnectedCentralizer J U < J := by
          let C := matrixConnectedCentralizer J U
          have hCJ : C ≤ J := (matrixConnectedCentralizer_le J U).trans inf_le_left
          refine lt_of_le_of_ne hCJ (fun he => hTnc ?_)
          have hUc (u : KacMatrixGroup K n) (hu : u ∈ U) (x : KacMatrixGroup K n) (hx : x ∈ J) :
              Commute u x := Subgroup.mem_centralizer_iff.mp
                (matrixConnectedCentralizer_le J U (he.symm ▸ hx)).2 u hu
          have hUT := le_matrixMaximalTorus_of_central hJ hU.2.1 hU.1 hT hUc
          have he' := hU.2.2 T hT.1 hT.2.1 hUT
          rw [he']
          exact fun u hu => Subgroup.mem_centralizer_iff.mpr fun x hx => (hUc u hu x hx).symm.eq
        have hregular (U : Subgroup (KacMatrixGroup K n)) (hU : IsMatrixMaximalTorus J U) :
            ∃ O : Set J, @IsOpen J (matrixZariski J) O ∧ O.Nonempty ∧
              ∀ x ∈ O, ∃ g : J,
                x.1 ^ p ∈ U.map (MulAut.conj g.1).toMonoidHom ∧
                Subgroup.centralizer ({x.1 ^ p} : Set (KacMatrixGroup K n)) =
                  Subgroup.centralizer (U.map (MulAut.conj g.1).toMonoidHom : Set (KacMatrixGroup K n)) := by
          obtain ⟨hC, hCi⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent
            (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer (U : Set (KacMatrixGroup K n))))
          exact exists_isOpen_nonempty_regular_conjugates hp hn hfinite J hJ hJi hU
            (hproper hC hCi (hproperT U hU)).1
        constructor
        · intro s hs hps
          by_cases hsc : s ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n))
          · obtain ⟨O, hO, hne, hreg⟩ := hregular T hT
            exact ⟨T, hT.1, hT.2.1, matrixMem_torus_of_regular_conjugates hJ hJi
              hT ⟨s, hs⟩ hps hsc O hO hne hreg⟩
          · exact hnoncent ⟨s, hs⟩ hps hsc
        · intro U V hU hV
          obtain ⟨Ou, hOu, hUne, hUreg⟩ := hregular U hU
          obtain ⟨Ov, hOv, hVne, hVreg⟩ := hregular V hV
          let : TopologicalSpace J := matrixZariski J
          let : PreirreducibleSpace J := ⟨hJi.2⟩
          obtain ⟨x, hxu, hxv⟩ := nonempty_preirreducible_inter hOu hOv hUne hVne
          obtain ⟨g, -, hgc⟩ := hUreg x hxu
          obtain ⟨j, -, hjc⟩ := hVreg x hxv
          have he := matrixMaximalTori_eq_of_centralizer_eq hJ (isMatrixMaximalTorus_map_conj_mem hU g)
            (isMatrixMaximalTorus_map_conj_mem hV j) (hgc.symm.trans hjc)
          refine ⟨j.1⁻¹ * g.1, J.mul_mem (J.inv_mem j.2) g.2, ?_⟩
          rw [← map_conj_mul, he, map_conj_mul, inv_mul_cancel]
          exact map_conj_group (⟨1, V.one_mem⟩ : V)
  exact ⟨fun J _ hJ hJi => (H _ J hJ hJi rfl).1, fun J _ hJ hJi => (H _ J hJ hJi rfl).2⟩

end MatrixToriInduction

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open S_mo_289073 MulAction

section FixedMatrixOrbits

variable {K : Type} [Field K] {n : ℕ}

private theorem map_entries_mem_of_group_preserved (F : K →+* K)
    {G : Subgroup (KacMatrixGroup K n)} (hG : G.map (Matrix.GeneralLinearGroup.map F) = G)
    {g : KacMatrixGroup K n} (hg : g ∈ G) : Matrix.GeneralLinearGroup.map F g ∈ G :=
  hG ▸ ⟨g, hg, rfl⟩

private def frobeniusSubgroupHom (F : K →+* K) (H : Subgroup (KacMatrixGroup K n))
    (hH : H.map (Matrix.GeneralLinearGroup.map F) = H) : H →* H :=
  (Matrix.GeneralLinearGroup.map F).comp H.subtype |>.codRestrict H
    (fun g => map_entries_mem_of_group_preserved F hH g.2)

private abbrev MatrixQuasifreePoints (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) :=
  {x : Fin n → K // IsQuasifree G (coordinateAction dual) x}

private def quasifreeFrobenius (F : K ≃+* K) (G : Subgroup (KacMatrixGroup K n))
    (hG : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G) (dual : Bool) :
    MatrixQuasifreePoints G dual → MatrixQuasifreePoints G dual :=
  fun x => ⟨F.toRingHom ∘ x.1, isQuasifree_map_entries_of_preserves F hG dual x.2⟩

private def coordinateStabilizerEquiv (H : Subgroup (KacMatrixGroup K n)) (dual : Bool)
    {X : Type} [MulAction H X] (v : X → Fin n → K) (hv : Function.Injective v)
    (hact : ∀ (g : H) (x : X), v (g • x) = coordinateAction dual g.1 (v x))
    (x : X) : stabilizer H x ≃* coordinateStabilizer H dual (v x) where
  toFun g := ⟨g.1.1, g.1.2, (hact _ _).symm.trans (congrArg v g.2)⟩
  invFun g := ⟨⟨g.1, g.2.1⟩, hv ((hact _ _).trans g.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem coordinateStabilizer_eq_inf_of_le
    {G H : Subgroup (KacMatrixGroup K n)} (hHG : H ≤ G) (dual : Bool) (x : Fin n → K) :
    coordinateStabilizer H dual x = H ⊓ coordinateStabilizer G dual x := by
  ext g
  exact ⟨fun h => ⟨h.1, hHG h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- The Lang kernel in a connected-orbit stabilizer is its unipotent subgroup. -/
private theorem matrix_quasifree_connected_stabilizer_eq_primePowerOrder
    {p D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (hlarge : (D + 1) * n < p) (hcover : MatrixSemisimpleContainment p G)
    (dual : Bool) (x : MatrixQuasifreePoints G dual)
    (g : coordinateStabilizer (matrixIdentityComponent G) dual x.1) (hfin : IsOfFinOrder g.1) :
    g.1 ∈ matrixIdentityComponent (coordinateStabilizer (matrixIdentityComponent G) dual x.1) ↔
      IsPrimePowerOrder p g.1 := by
  have he := coordinateStabilizer_eq_inf_of_le (matrixIdentityComponent_le G) dual x.1
  have he' : matrixIdentityComponent (coordinateStabilizer (matrixIdentityComponent G) dual x.1) =
      matrixIdentityComponent (coordinateStabilizer G dual x.1) := by
    rw [he, matrixIdentityComponent_inf_eq, inf_eq_right.mpr (fun _ hg => hg.1)]
  rw [he']
  exact mem_matrixIdentityComponent_coordinateStabilizer_iff_of_quasifree hp G hG hD hlarge hcover dual
    x.2 ⟨matrixIdentityComponent_le G g.2.1, g.2.2⟩ hfin

private theorem identityComponent_frobenius_preserved (F : K ≃+* K)
    {G : Subgroup (KacMatrixGroup K n)} (hG : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G) :
    (matrixIdentityComponent G).map (Matrix.GeneralLinearGroup.map F.toRingHom) =
      matrixIdentityComponent G :=
  (matrixIdentityComponent_map_entries F G).trans (congrArg matrixIdentityComponent hG)

private theorem lang_surjective_frobeniusSubgroupHom_identityComponent [IsAlgClosed K]
    {q : ℕ} (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : MatrixZariskiClosed G)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G) :
    let H := matrixIdentityComponent G
    let f := frobeniusSubgroupHom F.toRingHom H (identityComponent_frobenius_preserved F hGF)
    Function.Surjective fun a : H => a * (f a)⁻¹ := by
  intro H f a
  obtain ⟨b, hb⟩ := lang_surjective_matrixIdentityComponent G
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic _).mp hG) hq F.toRingHom hF 1
    (fun _ hg => by simpa only [one_mul, inv_one, mul_one] using
      (map_entries_mem_of_group_preserved F.toRingHom hGF hg)) a
  refine ⟨b, Subtype.ext ?_⟩
  change b.1 * (Matrix.GeneralLinearGroup.map F.toRingHom b.1)⁻¹ = a.1
  simpa only [one_mul, inv_one, mul_one] using hb

private theorem finite_fixed_frobeniusSubgroupHom {q : ℕ}
    (F : K →+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (H : Subgroup (KacMatrixGroup K n)) (hHF : H.map (Matrix.GeneralLinearGroup.map F) = H) :
    Finite {u : H // frobeniusSubgroupHom F H hHF u = u} := by
  let : Finite (matrixRationalSubgroup F H) := finite_matrixRationalSubgroup F hq hF H
  exact Finite.of_injective
    (fun u => (⟨u.1.1, u.1.2, congrArg Subtype.val u.2⟩ : matrixRationalSubgroup F H))
    (fun u v h => by
      have h' : u.1.1 = v.1.1 := congrArg (fun g : matrixRationalSubgroup F H => g.1) h
      exact Subtype.ext (Subtype.ext h'))

set_option maxHeartbeats 800000 in
private theorem lang_card_fixed_quasifreeOrbit
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime)
    (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D)
    (hlarge : (D + 1) * n < p) (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hcover : MatrixSemisimpleContainment p G)
    (hfinite : ∀ g : KacMatrixGroup K n, IsOfFinOrder g) (dual : Bool) :
    let H := matrixIdentityComponent G
    let hHF : H.map (Matrix.GeneralLinearGroup.map F.toRingHom) = H :=
      (matrixIdentityComponent_map_entries F G).trans (congrArg matrixIdentityComponent hGF)
    let X := MatrixQuasifreePoints G dual
    let : MulAction G X := quasifreeCoordinateMulAction G dual
    let : MulAction H X := MulAction.compHom X (Subgroup.inclusion (matrixIdentityComponent_le G))
    let f := frobeniusSubgroupHom F.toRingHom H hHF
    let σ := quasifreeFrobenius F G hGF dual
    ∀ x : X, σ x = x →
      Nat.card (Σ y : {y : orbit H x // σ y.1 = y.1},
        {u : H // f u = u ∧ IsPrimePowerOrder p u.1 ∧ u • y.1.1 = y.1.1}) =
          Nat.card {u : H // f u = u} := by
  classical
  intro H hHF X _ _ f σ x hx
  let hGcl : MatrixZariskiClosed G := by
    obtain ⟨P, _, hP⟩ := hG
    exact matrixZariskiClosed_of_isAlgebraic ⟨P, hP⟩
  have hHcl : MatrixZariskiClosed H := (matrixZariskiClosed_irreducible_matrixIdentityComponent hGcl).1
  let M : KacMatrixGroup K n →* KacMatrixGroup K n := Matrix.GeneralLinearGroup.map F.toRingHom
  have hequiv (g : H) (y : X) : σ (g • y) = f g • σ y :=
    Subtype.ext (coordinateAction_map_entries F.toRingHom dual g.1 y.1)
  have hLang : Function.Surjective fun a : H => a * (f a)⁻¹ :=
    lang_surjective_frobeniusSubgroupHom_identityComponent F hq hF G hGcl hGF
  let R := coordinateStabilizer H dual x.1
  let e : stabilizer H x ≃* R := coordinateStabilizerEquiv H dual Subtype.val
    Subtype.val_injective (fun _ _ => rfl) x
  have he_val (s : stabilizer H x) : (e s).1 = s.1.1 := rfl
  let N := (matrixIdentityComponent R).subgroupOf R
  let : N.Normal := (matrixIdentityComponent_normal_finite R).1
  let : Finite (R ⧸ N) := (matrixIdentityComponent_normal_finite R).2
  let : Fintype (R ⧸ N) := Fintype.ofFinite _
  let π := (QuotientGroup.mk' N).comp e.toMonoidHom
  have hπ : Function.Surjective π := (QuotientGroup.mk_surjective (s := N)).comp e.surjective
  have hπN (g : stabilizer H x) : g ∈ π.ker ↔ g.1.1 ∈ matrixIdentityComponent R := by
    change QuotientGroup.mk (e g) = (1 : R ⧸ N) ↔ _
    exact QuotientGroup.eq_one_iff _
  have hπU (g : stabilizer H x) : g ∈ π.ker ↔ IsPrimePowerOrder p g.1.1 :=
    (hπN g).trans (matrix_quasifree_connected_stabilizer_eq_primePowerOrder hp G hG hD hlarge
      hcover dual x (e g) (hfinite g.1.1))
  have hRu (g : KacMatrixGroup K n) (hg : g ∈ R) : M g ∈ R := by
    refine ⟨map_entries_mem_of_group_preserved F.toRingHom hHF hg.1, ?_⟩
    have hh := congrArg (F.toRingHom ∘ ·) hg.2
    have hxF := congrArg Subtype.val hx
    change F.toRingHom ∘ x.1 = x.1 at hxF
    rw [coordinateAction_map_entries, hxF] at hh
    exact hh
  have hRcl : MatrixZariskiClosed R := by
    rw [show R = H ⊓ coordinateStabilizer G dual x.1 from
      coordinateStabilizer_eq_inf_of_le (matrixIdentityComponent_le G) dual x.1]
    apply matrixZariskiClosed_inf hHcl
    obtain ⟨P, _, hP⟩ := hasEquationsOfDegree_coordinateStabilizer hG hD dual x.1
    exact matrixZariskiClosed_of_isAlgebraic ⟨P, hP⟩
  have hkerToMem (a : π.ker) : a.1.1.1 ∈ matrixIdentityComponent R := (hπN a.1).mp a.2
  let kerOf (a : matrixIdentityComponent R) : π.ker :=
    ⟨e.symm ⟨a.1, matrixIdentityComponent_le R a.2⟩, (hπN _).mpr (by
      have h := congrArg Subtype.val (e.apply_symm_apply ⟨a.1, matrixIdentityComponent_le R a.2⟩)
      rw [he_val] at h
      rw [h]
      exact a.2)⟩
  have hkerOf (a : matrixIdentityComponent R) : (kerOf a : H).1 = a.1 := by
    have h := congrArg Subtype.val (e.apply_symm_apply ⟨a.1, matrixIdentityComponent_le R a.2⟩)
    rw [he_val] at h
    exact h
  have hker (a : π.ker) : ∃ t : π.ker, (t : H) = f (a : H) := by
    have ha := matrixTwistedFrobenius_mem_identityComponent F.toRingHom hF R 1
      (fun g hg => by simpa only [one_mul, inv_one, mul_one] using hRu g hg) (hkerToMem a)
    simp only [one_mul, inv_one, mul_one] at ha
    exact ⟨kerOf ⟨M a.1.1.1, ha⟩, Subtype.ext (hkerOf _)⟩
  have hLangKer (j : stabilizer H x) (a : π.ker) : ∃ b : π.ker,
      (b : H) * ((j : H) * f (b : H) * (j : H)⁻¹)⁻¹ = (a : H) := by
    obtain ⟨b, hb⟩ := lang_surjective_matrixIdentityComponent R
      ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic _).mp hRcl) hq F.toRingHom hF j.1.1
      (fun g hg => R.mul_mem (R.mul_mem (e j).2 (hRu g hg)) (R.inv_mem (e j).2)) ⟨a.1.1.1, hkerToMem a⟩
    refine ⟨kerOf b, Subtype.ext ?_⟩
    change (kerOf b : H).1 * (j.1.1 * M (kerOf b : H).1 * j.1.1⁻¹)⁻¹ = a.1.1.1
    rw [hkerOf]
    exact hb
  let : Finite {u : H // f u = u} := finite_fixed_frobeniusSubgroupHom F.toRingHom hq hF H hHF
  exact Lang.card_fixed_incidence_orbit f σ hequiv x hx _ (fun g u =>
    isPrimePowerOrder_map_iff (MulAut.conj g.1).toMonoidHom (MulAut.conj g.1).injective p u.1)
    π hπ hπU hker hLang hLangKer

private abbrev QuasifreeConnectedOrbits (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) :=
  let X := MatrixQuasifreePoints G dual
  let : MulAction G X := quasifreeCoordinateMulAction G dual
  let : MulAction (matrixIdentityComponent G) X :=
    MulAction.compHom X (Subgroup.inclusion (matrixIdentityComponent_le G))
  orbitRel.Quotient (matrixIdentityComponent G) X

private noncomputable def quasifreeConnectedFrobenius (F : K ≃+* K) (G : Subgroup (KacMatrixGroup K n))
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G) (dual : Bool) :
    QuasifreeConnectedOrbits G dual → QuasifreeConnectedOrbits G dual :=
  let X := MatrixQuasifreePoints G dual
  let : MulAction G X := quasifreeCoordinateMulAction G dual
  let : MulAction (matrixIdentityComponent G) X :=
    MulAction.compHom X (Subgroup.inclusion (matrixIdentityComponent_le G))
  Lang.frobOrbits (frobeniusSubgroupHom F.toRingHom _ (identityComponent_frobenius_preserved F hGF))
    (quasifreeFrobenius F G hGF dual) (fun g x =>
      Subtype.ext (coordinateAction_map_entries F.toRingHom dual g.1 x.1))

set_option maxHeartbeats 800000 in
private theorem matrixQuasifreeIncidenceCount_eq_fixedConnectedOrbits_mul
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime)
    (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D)
    (hlarge : (D + 1) * n < p) (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hcover : MatrixSemisimpleContainment p G)
    (hfinite : ∀ g : KacMatrixGroup K n, IsOfFinOrder g)
    (dual : Bool) [Fintype (MatrixRationalVectors F.toRingHom n)] :
    let Ω := {o : QuasifreeConnectedOrbits G dual // quasifreeConnectedFrobenius F G hGF dual o = o}
    Finite Ω ∧ matrixQuasifreeIncidenceCount p F.toRingHom G dual =
      Nat.card Ω * Nat.card (matrixRationalSubgroup F.toRingHom (matrixIdentityComponent G)) := by
  classical
  intro Ω
  let : Fact p.Prime := ⟨hp⟩
  let H := matrixIdentityComponent G
  let X := MatrixQuasifreePoints G dual
  let : MulAction G X := quasifreeCoordinateMulAction G dual
  let : MulAction H X := MulAction.compHom X (Subgroup.inclusion (matrixIdentityComponent_le G))
  let hHF := identityComponent_frobenius_preserved F hGF
  let f := frobeniusSubgroupHom F.toRingHom H hHF
  let σ := quasifreeFrobenius F G hGF dual
  have hequiv (g : H) (y : X) : σ (g • y) = f g • σ y :=
    Subtype.ext (coordinateAction_map_entries F.toRingHom dual g.1 y.1)
  have hGcl : MatrixZariskiClosed G := by
    obtain ⟨P, _, hP⟩ := hG
    exact matrixZariskiClosed_of_isAlgebraic ⟨P, hP⟩
  let : Finite {u : H // f u = u} := finite_fixed_frobeniusSubgroupHom F.toRingHom hq hF H hHF
  let : Finite {x : X // σ x = x} := Finite.of_injective (β := MatrixRationalVectors F.toRingHom n)
    (fun x => (⟨x.1.1, congrArg Subtype.val x.2⟩ : MatrixRationalVectors F.toRingHom n)) (by
      intro x y he
      have hh := congrArg (fun x : MatrixRationalVectors F.toRingHom n => x.1) he
      exact Subtype.ext (Subtype.ext hh))
  have hone : IsPrimePowerOrder p (1 : KacMatrixGroup K n) := ⟨0, one_pow _⟩
  obtain ⟨hΩ, hcount⟩ := Lang.card_fixed_incidence_eq_card_fixed_orbits_mul f σ hequiv
    (lang_surjective_frobeniusSubgroupHom_identityComponent F hq hF G hGcl hGF)
    (fun g => IsPrimePowerOrder p g.1) hone
    (lang_card_fixed_quasifreeOrbit hp F hq hF G hG hD hlarge hGF hcover hfinite dual)
  let A := {z : (Fin n → K) × KacMatrixGroup K n //
    IsQuasifree G (coordinateAction dual) z.1 ∧ F.toRingHom ∘ z.1 = z.1 ∧
    Matrix.GeneralLinearGroup.map F.toRingHom z.2 = z.2 ∧
    IsPrimePowerOrder p z.2 ∧ z.2 ∈ coordinateStabilizer G dual z.1}
  let B := {z : X × H // σ z.1 = z.1 ∧ f z.2 = z.2 ∧
    IsPrimePowerOrder p z.2.1 ∧ z.2 • z.1 = z.1}
  have hAH (a : A) : a.1.2 ∈ H :=
    mem_matrixIdentityComponent_of_unipotent (Or.inr hlarge) hG a.2.2.2.2.2.1
      ((isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) a.1.2).mpr a.2.2.2.2.1)
  let e : A ≃ B :=
    { toFun := fun a => ⟨(⟨a.1.1, a.2.1⟩, ⟨a.1.2, hAH a⟩),
        Subtype.ext a.2.2.1, Subtype.ext a.2.2.2.1, a.2.2.2.2.1, Subtype.ext a.2.2.2.2.2.2⟩
      invFun := fun b => ⟨(b.1.1.1, b.1.2.1), b.1.1.2, congrArg Subtype.val b.2.1,
        congrArg Subtype.val b.2.2.1, b.2.2.2.1, matrixIdentityComponent_le G b.1.2.2,
        congrArg Subtype.val b.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ef : {u : H // f u = u} ≃ matrixRationalSubgroup F.toRingHom H :=
    { toFun := fun u => ⟨u.1.1, u.1.2, congrArg Subtype.val u.2⟩
      invFun := fun u => ⟨⟨u.1, u.2.1⟩, Subtype.ext u.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨hΩ, (matrixQuasifreeIncidenceCount_eq_card_pair hp F.toRingHom hq hF G hG hD hlarge dual).trans
    ((Nat.card_congr e).trans (hcount.trans (congrArg (_ * ·) (Nat.card_congr ef))))⟩

/-- The two quasifree connected-orbit spaces have the same finite
Frobenius-fixed point counts in the given rational form. -/
theorem finite_and_card_fixed_quasifreeConnectedFrobenius_eq
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime)
    (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D)
    (hlarge : (D + 1) * n < p) (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hfinite : ∀ g : KacMatrixGroup K n, IsOfFinOrder g) :
    let Y (dual : Bool) := {o : QuasifreeConnectedOrbits G dual //
      quasifreeConnectedFrobenius F G hGF dual o = o}
    (∀ dual, Finite (Y dual)) ∧ Nat.card (Y false) = Nat.card (Y true) := by
  classical
  intro Y
  have hn : n ≤ p := (Nat.le_mul_of_pos_left n (by omega : 0 < D + 1)).trans hlarge.le
  obtain ⟨hcover, hconj⟩ := matrixSemisimpleContainment_and_maximalToriConjugate hp hn hfinite G
  let : Finite (MatrixRationalVectors F.toRingHom n) := finite_matrixRationalVectors F.toRingHom hq hF
  let : Fintype (MatrixRationalVectors F.toRingHom n) := Fintype.ofFinite _
  have h (dual : Bool) := matrixQuasifreeIncidenceCount_eq_fixedConnectedOrbits_mul
    hp F hq hF G hG hD hlarge hGF hcover hfinite dual
  have he := matrixQuasifreeIncidenceCount_eq_dual hp F hq hF G hG hD hlarge hGF hcover hconj
  let H := matrixIdentityComponent G
  let : Finite (matrixRationalSubgroup F.toRingHom H) := finite_matrixRationalSubgroup F.toRingHom hq hF H
  exact ⟨fun dual => (h dual).1, Nat.eq_of_mul_eq_mul_right Nat.card_pos
    ((h false).2.symm.trans (he.trans (h true).2))⟩

end FixedMatrixOrbits

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open S_mo_289073 MvPolynomial MulAction

section QuasifreeBasisChange

variable {K : Type} [Field K] {n : ℕ}

private theorem matrix_mem_map_conj_iff (G : Subgroup (KacMatrixGroup K n)) (P g : KacMatrixGroup K n) :
    g ∈ G.map (MulAut.conj P).toMonoidHom ↔ MulAut.conj P⁻¹ g ∈ G := by
  let e := MulAut.conj P
  change (∃ h ∈ G, e h = g) ↔ e.symm g ∈ G
  exact ⟨by rintro ⟨h, hh, rfl⟩; rwa [e.symm_apply_apply], fun hg => ⟨_, hg, e.apply_symm_apply _⟩⟩

private noncomputable def matrixConjugationForms (P : KacMatrixGroup K n) (ij : MatrixIndices n) :
    MvPolynomial (MatrixIndices n) K :=
  ∑ rs : MatrixIndices n, C (P.val ij.1 rs.1 * P.inv rs.2 ij.2) * X rs

private theorem eval_matrixConjugationForms (P g : KacMatrixGroup K n) (ij : MatrixIndices n) :
    eval (fun p : MatrixIndices n => g.val p.1 p.2) (matrixConjugationForms P ij) =
      (MulAut.conj P g).val ij.1 ij.2 := by
  simp only [matrixConjugationForms, map_sum, map_mul, eval_C, eval_X]
  exact (matrix_mul_mul_apply_sum P.val g.val P.inv ij.1 ij.2).symm

/-- Linear conjugation of the matrix variables preserves the degree bound
on defining polynomial equations. -/
theorem hasEquationsOfDegree_map_matrixConj {D : ℕ} (G : Subgroup (KacMatrixGroup K n))
    (hG : HasEquationsOfDegree G D) (P : KacMatrixGroup K n) :
    HasEquationsOfDegree (G.map (MulAut.conj P).toMonoidHom) D := by
  classical
  obtain ⟨S, hS, hG⟩ := hG
  let L := matrixConjugationForms P⁻¹
  have hL (i : MatrixIndices n) : (L i).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])
  refine ⟨S.image (aeval L), ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    simpa only [mul_one] using (totalDegree_substitute_le g L hL).trans (Nat.mul_le_mul_right 1 (hS g hg))
  · intro g
    rw [matrix_mem_map_conj_iff, hG]
    have he (f : MvPolynomial (MatrixIndices n) K) :
        eval (fun p : MatrixIndices n => g.val p.1 p.2) (aeval L f) =
          eval (fun p : MatrixIndices n => (MulAut.conj P⁻¹ g).val p.1 p.2) f := by
      exact eval_bind₁_matrix _ _ L (fun i => (eval_matrixConjugationForms P⁻¹ g i).symm) f
    simp only [Finset.forall_mem_image, he]

private theorem coordinateAction_conj (P g : KacMatrixGroup K n) (dual : Bool) (x : Fin n → K) :
    coordinateAction dual (MulAut.conj P g) (coordinateAction dual P x) =
      coordinateAction dual P (coordinateAction dual g x) := by
  rw [← (coordinateAction_one_mul dual).2, MulAut.conj_apply, inv_mul_cancel_right,
    (coordinateAction_one_mul dual).2]

private theorem matrixCocharacter_conj (P Q : KacMatrixGroup K n) (a : Fin n → ℤ) (t : Kˣ) :
    MulAut.conj P (matrixCocharacter Q a t) = matrixCocharacter (P * Q) a t := by
  rw [matrixCocharacter_eq_matrixDiagonalEmbedding, matrixCocharacter_eq_matrixDiagonalEmbedding]
  change MulAut.conj P (MulAut.conj Q _) = MulAut.conj (P * Q) _
  simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]

private theorem isQuasifree_of_map_conj (G : Subgroup (KacMatrixGroup K n))
    (P : KacMatrixGroup K n) (dual : Bool) {x : Fin n → K}
    (hx : IsQuasifree (G.map (MulAut.conj P).toMonoidHom) (coordinateAction dual)
      (coordinateAction dual P x)) : IsQuasifree G (coordinateAction dual) x := by
  rintro ⟨Q, a, ha, hQ⟩
  apply hx
  refine ⟨P * Q, a, ha, fun t => ?_⟩
  obtain ⟨g, hg, he, hfix⟩ := hQ t
  have hg' : g = matrixCocharacter Q a t := Units.ext (he.trans (matrixCocharacter_val Q a t).symm)
  refine ⟨MulAut.conj P g, ⟨g, hg, rfl⟩, ?_, ?_⟩
  · rw [hg', matrixCocharacter_conj]
    exact matrixCocharacter_val _ _ _
  · rw [coordinateAction_conj, hfix]

theorem isQuasifree_map_conj_iff (G : Subgroup (KacMatrixGroup K n))
    (P : KacMatrixGroup K n) (dual : Bool) (x : Fin n → K) :
    IsQuasifree (G.map (MulAut.conj P).toMonoidHom) (coordinateAction dual)
      (coordinateAction dual P x) ↔ IsQuasifree G (coordinateAction dual) x := by
  constructor
  · exact isQuasifree_of_map_conj G P dual
  · intro hx
    apply isQuasifree_of_map_conj _ P⁻¹ dual
    rw [map_conj_mul, inv_mul_cancel, map_conj_group (⟨1, G.one_mem⟩ : G),
      ← (coordinateAction_one_mul dual).2, inv_mul_cancel, (coordinateAction_one_mul dual).1]
    exact hx

private def quasifreePointsEquivMapConj (P : KacMatrixGroup K n)
    (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) :
    MatrixQuasifreePoints G dual ≃ MatrixQuasifreePoints (G.map (MulAut.conj P).toMonoidHom) dual where
  toFun x := ⟨coordinateAction dual P x.1, (isQuasifree_map_conj_iff G P dual x.1).mpr x.2⟩
  invFun x := ⟨coordinateAction dual P⁻¹ x.1, by
    have h := (isQuasifree_map_conj_iff (G.map (MulAut.conj P).toMonoidHom) P⁻¹ dual x.1).mpr x.2
    rwa [map_conj_mul, inv_mul_cancel, map_conj_group (⟨1, G.one_mem⟩ : G)] at h⟩
  left_inv x := Subtype.ext (by
    change coordinateAction dual P⁻¹ (coordinateAction dual P x.1) = x.1
    rw [← (coordinateAction_one_mul dual).2, inv_mul_cancel, (coordinateAction_one_mul dual).1])
  right_inv x := Subtype.ext (by
    change coordinateAction dual P (coordinateAction dual P⁻¹ x.1) = x.1
    rw [← (coordinateAction_one_mul dual).2, mul_inv_cancel, (coordinateAction_one_mul dual).1])

end QuasifreeBasisChange

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open S_mo_289073 MulAction

section TwistedFixedOrbits

variable {K : Type} [Field K] {n : ℕ}

private theorem matrixIdentityComponent_map_conj (P : KacMatrixGroup K n)
    (J : Subgroup (KacMatrixGroup K n)) :
    (matrixIdentityComponent J).map (MulAut.conj P).toMonoidHom =
      matrixIdentityComponent (J.map (MulAut.conj P).toMonoidHom) :=
  matrixIdentityComponent_map (MulAut.conj P) (continuous_matrixConj P)
    (continuous_matrixConj P⁻¹) J

private def quasifreePointsEquivOfConj (P : KacMatrixGroup K n)
    (J G : Subgroup (KacMatrixGroup K n))
    (hJG : J.map (MulAut.conj P).toMonoidHom = G) (dual : Bool) :
    MatrixQuasifreePoints J dual ≃ MatrixQuasifreePoints G dual :=
  hJG ▸ quasifreePointsEquivMapConj P J dual

private theorem quasifreePointsEquivOfConj_val (P : KacMatrixGroup K n)
    (J G : Subgroup (KacMatrixGroup K n))
    (hJG : J.map (MulAut.conj P).toMonoidHom = G) (dual : Bool) (x : MatrixQuasifreePoints J dual) :
    (quasifreePointsEquivOfConj P J G hJG dual x).1 = coordinateAction dual P x.1 := by
  subst G
  rfl

private noncomputable def quasifreeConnectedOrbitsEquivOfConj (P : KacMatrixGroup K n)
    (J G : Subgroup (KacMatrixGroup K n))
    (hJG : J.map (MulAut.conj P).toMonoidHom = G) (dual : Bool) :
    QuasifreeConnectedOrbits J dual ≃ QuasifreeConnectedOrbits G dual := by
  let X := MatrixQuasifreePoints J dual
  let Y := MatrixQuasifreePoints G dual
  let H := matrixIdentityComponent J
  let L := matrixIdentityComponent G
  let : MulAction J X := quasifreeCoordinateMulAction J dual
  let : MulAction G Y := quasifreeCoordinateMulAction G dual
  let : MulAction H X := MulAction.compHom X (Subgroup.inclusion (matrixIdentityComponent_le J))
  let : MulAction L Y := MulAction.compHom Y (Subgroup.inclusion (matrixIdentityComponent_le G))
  let e := quasifreePointsEquivOfConj P J G hJG dual
  have hHL : H.map (MulAut.conj P).toMonoidHom = L :=
    (matrixIdentityComponent_map_conj P J).trans (congrArg matrixIdentityComponent hJG)
  have he (g : H) (x : X) : e (g • x) = (⟨MulAut.conj P g.1, hHL ▸ ⟨g.1, g.2, rfl⟩⟩ : L) • e x := by
    apply Subtype.ext
    change (e (g • x)).1 = coordinateAction dual (MulAut.conj P g.1) (e x).1
    rw [quasifreePointsEquivOfConj_val, quasifreePointsEquivOfConj_val, coordinateAction_conj]
    rfl
  change orbitRel.Quotient H X ≃ orbitRel.Quotient L Y
  refine Quotient.congr e fun x y => ?_
  constructor
  · intro h
    obtain ⟨g, hg⟩ := orbitRel_apply.mp h
    exact orbitRel_apply.mpr ⟨⟨MulAut.conj P g.1, hHL ▸ ⟨g.1, g.2, rfl⟩⟩, (he g y).symm.trans (congrArg e hg)⟩
  · intro h
    obtain ⟨l, hl⟩ := orbitRel_apply.mp h
    obtain ⟨g, hg, heg⟩ := show l.1 ∈ H.map (MulAut.conj P).toMonoidHom from hHL.symm ▸ l.2
    let a : H := ⟨g, hg⟩
    have hh := he a y
    have hlg : (⟨MulAut.conj P a.1, hHL ▸ ⟨a.1, a.2, rfl⟩⟩ : L) = l := Subtype.ext heg
    exact orbitRel_apply.mpr ⟨a, e.injective (hh.trans (hlg ▸ hl))⟩

private noncomputable def quasifreeTwistedConnectedFrobenius (F : K ≃+* K)
    (G : Subgroup (KacMatrixGroup K n))
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (j : G) (dual : Bool) : QuasifreeConnectedOrbits G dual → QuasifreeConnectedOrbits G dual :=
  quasifreeConnectedOrbitsEquivOfConj j.1 G G (map_conj_group j) dual ∘
    quasifreeConnectedFrobenius F G hGF dual

set_option maxHeartbeats 800000 in
/-- The descended Frobenius may be composed with any component representative
without losing the equality or finiteness of the two fixed-point counts. -/
theorem finite_and_card_fixed_quasifreeTwistedConnectedFrobenius_eq
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime)
    (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D)
    (hlarge : (D + 1) * n < p) (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hfinite : ∀ g : KacMatrixGroup K n, IsOfFinOrder g) (j : G) :
    let Y (dual : Bool) := {o : QuasifreeConnectedOrbits G dual //
      quasifreeTwistedConnectedFrobenius F G hGF j dual o = o}
    (∀ dual, Finite (Y dual)) ∧ Nat.card (Y false) = Nat.card (Y true) := by
  intro Y
  obtain ⟨P, hPmat, hPvec⟩ := exists_basis_change_of_inner_frobenius hq F.toRingHom hF j.1
  let J := G.map (MulAut.conj P⁻¹).toMonoidHom
  have hJG : J.map (MulAut.conj P).toMonoidHom = G :=
    map_symm_map_matrixAut (MulAut.conj P) G
  let M := matrixEntryAut F (n := n)
  have hm (g : KacMatrixGroup K n) : M g ∈ J ↔ g ∈ J := by
    change M g ∈ G.map (MulAut.conj P⁻¹).toMonoidHom ↔ g ∈ G.map (MulAut.conj P⁻¹).toMonoidHom
    rw [matrix_mem_map_conj_iff, matrix_mem_map_conj_iff, inv_inv]
    have hgm : MulAut.conj P (M g) = MulAut.conj j.1 (M (MulAut.conj P g)) := (hPmat g).symm
    rw [hgm]
    have hc (a : KacMatrixGroup K n) : MulAut.conj j.1 a ∈ G ↔ a ∈ G := by
      constructor
      · intro h
        have he := (matrix_mem_map_conj_iff G j.1 (MulAut.conj j.1 a)).mp ((map_conj_group j).symm ▸ h)
        change (MulAut.conj j.1).symm (MulAut.conj j.1 a) ∈ G at he
        rwa [MulEquiv.symm_apply_apply] at he
      · intro h
        exact (map_conj_group j).le ⟨a, h, rfl⟩
    rw [hc]
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := show M (MulAut.conj P g) ∈ G.map (Matrix.GeneralLinearGroup.map F.toRingHom)
        from hGF.symm ▸ h
      exact M.injective he ▸ ha
    · exact map_entries_mem_of_group_preserved F.toRingHom hGF
  have hJF : J.map (Matrix.GeneralLinearGroup.map F.toRingHom) = J := by
    apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact (hm g).mpr hg
    · intro g hg
      exact ⟨M.symm g, (hm (M.symm g)).mp (by rwa [M.apply_symm_apply]), M.apply_symm_apply g⟩
  obtain ⟨hFinit, hcount⟩ := finite_and_card_fixed_quasifreeConnectedFrobenius_eq hp F hq hF J
    (hasEquationsOfDegree_map_matrixConj G hG P⁻¹) hD hlarge hJF hfinite
  let X (dual : Bool) := {o : QuasifreeConnectedOrbits J dual //
    quasifreeConnectedFrobenius F J hJF dual o = o}
  have e (dual : Bool) : X dual ≃ Y dual := by
    let E := quasifreeConnectedOrbitsEquivOfConj P J G hJG dual
    refine E.subtypeEquiv fun o => ?_
    have he : E (quasifreeConnectedFrobenius F J hJF dual o) =
        quasifreeTwistedConnectedFrobenius F G hGF j dual (E o) := by
      induction o using Quotient.inductionOn' with
      | h x =>
        change Quotient.mk'' (quasifreePointsEquivOfConj P J G hJG dual
            (quasifreeFrobenius F J hJF dual x)) =
          Quotient.mk'' (quasifreePointsEquivOfConj j.1 G G (map_conj_group j) dual
            (quasifreeFrobenius F G hGF dual (quasifreePointsEquivOfConj P J G hJG dual x)))
        apply congrArg Quotient.mk''
        apply Subtype.ext
        rw [quasifreePointsEquivOfConj_val, quasifreePointsEquivOfConj_val]
        change coordinateAction dual P (F.toRingHom ∘ x.1) =
          coordinateAction dual j.1 (F.toRingHom ∘ (quasifreePointsEquivOfConj P J G hJG dual x).1)
        rw [quasifreePointsEquivOfConj_val]
        exact (hPvec dual x.1).symm
    rw [← he, E.injective.eq_iff]
  refine ⟨fun dual => ?_, (Nat.card_congr (e false)).symm.trans (hcount.trans (Nat.card_congr (e true)))⟩
  let : Finite (X dual) := hFinit dual
  exact Finite.of_equiv _ (e dual)

end TwistedFixedOrbits

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open S_mo_289073 MulAction Function

section ComponentsAndPeriods

variable {K : Type} [Field K] {n : ℕ}

private noncomputable abbrev matrixComponentKernel (G : Subgroup (KacMatrixGroup K n)) :=
  (matrixIdentityComponent G).subgroupOf G

private noncomputable def quasifreeNormalOrbitsEquivConnected (G : Subgroup (KacMatrixGroup K n))
    (dual : Bool) :
    let : MulAction G (MatrixQuasifreePoints G dual) := quasifreeCoordinateMulAction G dual
    orbitRel.Quotient (matrixComponentKernel G) (MatrixQuasifreePoints G dual) ≃
      QuasifreeConnectedOrbits G dual := by
  let X := MatrixQuasifreePoints G dual
  let H := matrixIdentityComponent G
  let N := matrixComponentKernel G
  let : MulAction G X := quasifreeCoordinateMulAction G dual
  let : MulAction H X := MulAction.compHom X (Subgroup.inclusion (matrixIdentityComponent_le G))
  change orbitRel.Quotient N X ≃ orbitRel.Quotient H X
  refine Quotient.congrRight fun x y => ?_
  rw [orbitRel_apply, orbitRel_apply]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨g.1.1, g.2⟩, hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨⟨g.1, matrixIdentityComponent_le G g.2⟩, g.2⟩, hg⟩

private theorem matrixGroup_preserves_frobenius_pow (F : K ≃+* K)
    (G : Subgroup (KacMatrixGroup K n))
    (hG : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G) (m : ℕ) :
    G.map (Matrix.GeneralLinearGroup.map (F ^ m).toRingHom) = G := by
  induction m with
  | zero =>
    rw [pow_zero]
    change G.map (Matrix.GeneralLinearGroup.map (RingHom.id K)) = G
    rw [Matrix.GeneralLinearGroup.map_id, Subgroup.map_id]
  | succ k ih =>
    rw [pow_succ]
    have he : (F ^ k * F).toRingHom = (F ^ k).toRingHom.comp F.toRingHom := rfl
    rw [he, Matrix.GeneralLinearGroup.map_comp, ← Subgroup.map_map, hG, ih]

private theorem quasifreeConnectedFrobenius_iterate (F : K ≃+* K)
    (G : Subgroup (KacMatrixGroup K n))
    (hG : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G) (dual : Bool) (m : ℕ)
    (o : QuasifreeConnectedOrbits G dual) :
    (quasifreeConnectedFrobenius F G hG dual)^[m] o =
      quasifreeConnectedFrobenius (F ^ m) G (matrixGroup_preserves_frobenius_pow F G hG m) dual o := by
  induction m generalizing o with
  | zero =>
    induction o using Quotient.inductionOn' with
    | h x => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    induction o using Quotient.inductionOn' with
    | h x =>
      apply congrArg Quotient.mk''
      apply Subtype.ext
      funext i
      change F ((F ^ k) (x.1 i)) = (F ^ (k + 1)) (x.1 i)
      rw [pow_succ', RingAut.mul_apply]

private theorem ringAut_pow_eq_power {q : ℕ} (F : K ≃+* K) (hF : ∀ a : K, F a = a ^ q)
    (m : ℕ) (a : K) : (F ^ m) a = a ^ (q ^ m) := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ', RingAut.mul_apply, hF, ih, ← pow_mul, pow_succ]

set_option maxHeartbeats 1000000 in
/-- Finite geometric orbit counts agree over a positive-characteristic
algebraic closure once the degree bound permits the incidence argument. -/
theorem finite_geometric_quasifreeOrbit_count_iff
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime)
    (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (hperiod : ∀ a : K, a ∈ periodicPts F)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D)
    (hlarge : (D + 1) * n < p) (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hfinite : ∀ g : KacMatrixGroup K n, IsOfFinOrder g) (b : ℕ) :
    Cardinal.mk (quasifreeOrbits G stdAct) = (b : Cardinal) ↔
      Cardinal.mk (quasifreeOrbits G dualAct) = (b : Cardinal) := by
  classical
  let N := matrixComponentKernel G
  let : N.Normal := (matrixIdentityComponent_normal_finite G).1
  let : Finite (G ⧸ N) := (matrixIdentityComponent_normal_finite G).2
  let : Fintype (G ⧸ N) := Fintype.ofFinite _
  let X (dual : Bool) := MatrixQuasifreePoints G dual
  let (dual : Bool) : MulAction G (X dual) := quasifreeCoordinateMulAction G dual
  let Z (dual : Bool) := orbitRel.Quotient N (X dual)
  let (dual : Bool) : MulAction (G ⧸ N) (Z dual) := quotientGroupNormalOrbitsAction N
  let E (dual : Bool) : Z dual ≃ QuasifreeConnectedOrbits G dual :=
    quasifreeNormalOrbitsEquivConnected G dual
  let f (dual : Bool) := (E dual).symm ∘ quasifreeConnectedFrobenius F G hGF dual ∘ E dual
  have hiter (dual : Bool) (m : ℕ) (z : Z dual) :
      E dual ((f dual)^[m] z) =
        quasifreeConnectedFrobenius (F ^ m) G (matrixGroup_preserves_frobenius_pow F G hGF m) dual (E dual z) := by
    rw [← quasifreeConnectedFrobenius_iterate F G hGF]
    have H (y : Z dual) : E dual (f dual y) =
        quasifreeConnectedFrobenius F G hGF dual (E dual y) :=
      (E dual).apply_symm_apply _
    exact (show Semiconj (E dual) (f dual) (quasifreeConnectedFrobenius F G hGF dual) from H).iterate_right m z
  have hper (dual : Bool) (z : Z dual) : z ∈ periodicPts (f dual) := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    obtain ⟨m, hm, hfix⟩ := exists_pos_common_period (F : K → K) x.1 (fun i => hperiod (x.1 i))
    refine mem_periodicPts.mpr ⟨m, hm, (E dual).injective ?_⟩
    rw [hiter]
    apply congrArg Quotient.mk''
    apply Subtype.ext
    funext i
    change (F ^ m) (x.1 i) = x.1 i
    rw [RingAut.coe_pow]
    exact hfix i
  have efix (dual : Bool) (j : G) (m : ℕ) :
      {z : Z dual // (j : G ⧸ N) • (f dual)^[m] z = z} ≃
        {o : QuasifreeConnectedOrbits G dual //
          quasifreeTwistedConnectedFrobenius (F ^ m) G
            (matrixGroup_preserves_frobenius_pow F G hGF m) j dual o = o} := by
    refine (E dual).subtypeEquiv fun z => ?_
    have hsmul (y : Z dual) : E dual ((j : G ⧸ N) • y) =
        quasifreeConnectedOrbitsEquivOfConj j.1 G G (map_conj_group j) dual (E dual y) := by
      induction y using Quotient.inductionOn' with
      | h x =>
        rw [quotientGroup_smul_orbit_mk]
        apply congrArg Quotient.mk''
        apply Subtype.ext
        exact (quasifreePointsEquivOfConj_val j.1 G G (map_conj_group j) dual x).symm
    rw [← (E dual).injective.eq_iff, hsmul, hiter]
    rfl
  have hcnt (j : G) (m : ℕ) (hm : 0 < m) := finite_and_card_fixed_quasifreeTwistedConnectedFrobenius_eq
    hp (F ^ m) (one_lt_pow₀ hq hm.ne') (ringAut_pow_eq_power F hF m) G hG hD hlarge
    (matrixGroup_preserves_frobenius_pow F G hGF m) hfinite j
  have hfin (dual : Bool) (m : ℕ) (hm : 0 < m) : Finite {x : Z dual // IsPeriodicPt (f dual) m x} := by
    let : Finite {o : QuasifreeConnectedOrbits G dual //
      quasifreeTwistedConnectedFrobenius (F ^ m) G
        (matrixGroup_preserves_frobenius_pow F G hGF m) 1 dual o = o} := (hcnt 1 m hm).1 dual
    have H := Finite.of_equiv _ (efix dual 1 m).symm
    simpa only [QuotientGroup.mk_one, one_smul, IsPeriodicPt, IsFixedPt] using H
  have hcounts (a : G ⧸ N) (m : ℕ) (hm : 0 < m) :
      Nat.card {x : Z false // a • (f false)^[m] x = x} =
        Nat.card {y : Z true // a • (f true)^[m] y = y} := by
    obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective a
    exact (Nat.card_congr (efix false j m)).trans ((hcnt j m hm).2.trans (Nat.card_congr (efix true j m)).symm)
  have he (dual : Bool) : orbitRel.Quotient (G ⧸ N) (Z dual) ≃
      quasifreeOrbits G (coordinateAction dual) :=
    (orbitRelQuotientQuotientGroupEquiv N).trans (quasifreeOrbitsEquivOrbitRel G dual)
  have hcard (dual : Bool) :
      Cardinal.mk (quasifreeOrbits G (coordinateAction dual)) = (b : Cardinal) ↔
        Finite (orbitRel.Quotient (G ⧸ N) (Z dual)) ∧ Nat.card (orbitRel.Quotient (G ⧸ N) (Z dual)) = b := by
    rw [← Cardinal.mk_congr (he dual)]
    constructor
    · intro h
      obtain ⟨e⟩ := Cardinal.eq.mp (h.trans (Cardinal.mk_fin b).symm)
      exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans (Nat.card_fin b)⟩
    · rintro ⟨hf, hb⟩
      let : Finite (orbitRel.Quotient (G ⧸ N) (Z dual)) := hf
      rw [← Nat.cast_card, hb]
  exact (hcard false).trans ((exact_orbit_count_iff_of_twisted_periodic_counts (f false) (f true)
    (hper false) (hper true) (hfin false) (hfin true) hcounts b).trans (hcard true).symm)

/-- The finite orbit comparison needed by the characteristic-zero transfer. -/
theorem largePrime_finite_geometric_quasifreeOrbit_count_iff (n b D : ℕ) :
    ∃ B, ∀ p : Nat.Primes, B < p.1 →
      letI : Fact p.1.Prime := ⟨p.2⟩
      let k := AlgebraicClosure (ZMod p.1)
      ∀ G : Subgroup (KacMatrixGroup k n), HasEquationsOfDegree G D →
        (Cardinal.mk (quasifreeOrbits G stdAct) = (b : Cardinal) ↔
          Cardinal.mk (quasifreeOrbits G dualAct) = (b : Cardinal)) := by
  let E := max D 1
  refine ⟨(E + 1) * n, fun p hp => ?_⟩
  let : Fact p.1.Prime := ⟨p.2⟩
  let k := AlgebraicClosure (ZMod p.1)
  dsimp only
  intro G hG
  have hE : HasEquationsOfDegree G E := by
    obtain ⟨S, hS, hG⟩ := hG
    exact ⟨S, fun f hf => (hS f hf).trans (le_max_left _ _), hG⟩
  obtain ⟨m, hm, hM⟩ := exists_iterateFrobenius_preserves_matrix_group p.1 hE
  let F := iterateFrobeniusEquiv k p.1 m
  let M := matrixEntryAut F (n := n)
  have hMF (g : KacMatrixGroup k n) : M g ∈ G ↔ g ∈ G := hM g
  have hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G := by
    apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact (hMF g).mpr hg
    · intro g hg
      exact ⟨M.symm g, (hMF (M.symm g)).mp (by rwa [M.apply_symm_apply]), M.apply_symm_apply g⟩
  apply finite_geometric_quasifreeOrbit_count_iff p.2 F
    (one_lt_pow₀ p.2.one_lt hm.ne') (iterateFrobeniusEquiv_def k p.1 m) _ G hE
    (le_max_right _ _) hp hGF (fun g => matrix_isOfFinOrder_of_finite_base (F := ZMod p.1) g) b
  intro a
  obtain ⟨j, hj, hjfix⟩ := mem_periodicPts.mp (mem_periodicPts_frobenius_of_algebraic p.1 a)
  refine mem_periodicPts.mpr ⟨j, hj, ?_⟩
  change (⇑F)^[j] a = a
  rw [show (F : k → k) = (frobenius k p.1)^[m] from
    (coe_iterateFrobeniusEquiv k p.1 m).trans (coe_iterateFrobenius k p.1 m),
    ← iterate_mul, Nat.mul_comm]
  exact hjfix.mul_const m

end ComponentsAndPeriods

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial S_mo_289073

theorem affineCoordinateRing_dim_reindex {K ι κ : Type} [Field K]
    (S : Set (ι → K)) (e : κ ≃ ι) :
    ringKrullDim (AffineCoordinateRing ((fun x : ι → K => x ∘ e) '' S)) =
      ringKrullDim (AffineCoordinateRing S) := by
  let R := renameEquiv (R := K) e
  have he : vanishingIdeal K S =
      (vanishingIdeal K ((fun x : ι → K => x ∘ e) '' S)).map R.toRingHom := by
    change _ = Ideal.map (R.toRingEquiv : MvPolynomial κ K →+* MvPolynomial ι K) _
    rw [Ideal.map_comap_of_equiv]
    ext f
    constructor
    · intro hf
      rintro _ ⟨x, hx, rfl⟩
      change eval (x ∘ e) (rename e.symm f) = 0
      rw [eval_rename]
      simpa [Function.comp_assoc] using hf x hx
    · intro hf x hx
      have hz := hf (x ∘ e) ⟨x, hx, rfl⟩
      change eval (x ∘ e) (rename e.symm f) = 0 at hz
      rw [eval_rename] at hz
      simpa [Function.comp_assoc] using hz
  exact (Ideal.quotientEquiv _ _ R.toRingEquiv he).ringKrullDim

theorem affineCoordinateRing_dim_ge_iff_dense_coordinate_projection
    {K ι : Type} [Field K] [Finite ι] (S : Set (ι → K)) (d : ℕ) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing S) ↔
      ∃ j : Fin d → ι, vanishingIdeal K ((fun x : ι → K => x ∘ j) '' S) = ⊥ := by
  let : Fintype ι := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  let R := (fun x : ι → K => x ∘ e) '' S
  rw [← affineCoordinateRing_dim_reindex S e]
  change _ ≤ zariskiDim R ↔ _
  rw [zariskiDim_ge_iff_exists_dense_coordinate_projection]
  simp only [R, Set.image_image]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨e ∘ j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨e.symm ∘ j, ?_⟩
    simpa [Function.comp_def] using hj

theorem affineCoordinateRing_add_le_dim_of_fibers
    {K ι κ : Type} [Field K] [Infinite K] [Finite ι] [Finite κ] {e d : ℕ}
    (S : Set ((ι ⊕ κ) → K))
    (T : Set (ι → K))
    (hT : (e : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing T))
    (h : ∀ x ∈ T, (d : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing {y | Sum.elim x y ∈ S})) :
    ((e + d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing S) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let V (x : ι → K) := {y : κ → K | Sum.elim x y ∈ S}
  let T' (j : Fin d → κ) := {x ∈ T |
    vanishingIdeal K ((fun y : κ → K => y ∘ j) '' V x) = ⊥}
  have hcover : T ⊆ ⋃ j, T' j := by
    intro x hx
    obtain ⟨j, hj⟩ := (affineCoordinateRing_dim_ge_iff_dense_coordinate_projection (V x) d).mp (h x hx)
    exact Set.mem_iUnion.mpr ⟨j, hx, hj⟩
  have hex : ∃ j, (e : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing (T' j)) := by
    by_contra! hn
    let f (j : Fin d → κ) := ringKrullDim (AffineCoordinateRing (T' j))
    let D := Finset.univ.sup f
    have ht : ringKrullDim (AffineCoordinateRing T) ≤ D :=
      affineCoordinateRing_dim_le_of_finite_cover T' hcover
        (fun j => Finset.le_sup (f := f) (Finset.mem_univ j))
    have hD : D < (e : WithBot ℕ∞) :=
      (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr (fun j _ => hn j)
    exact (not_lt_of_ge hT) (ht.trans_lt hD)
  obtain ⟨j, hj⟩ := hex
  obtain ⟨i, hi⟩ := (affineCoordinateRing_dim_ge_iff_dense_coordinate_projection (T' j) e).mp hj
  let p : Fin e ⊕ Fin d → ι ⊕ κ := Sum.map i j
  let F : ((ι ⊕ κ) → K) → (Fin e ⊕ Fin d → K) := fun z => z ∘ p
  have hF : vanishingIdeal K (F '' S) = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    apply Ideal.mem_bot.mpr
    apply MvPolynomial.funext
    intro z
    let v : Fin d → K := z ∘ Sum.inr
    let g := bind₁ (Sum.elim X (C ∘ v)) f
    have hg : g ∈ vanishingIdeal K ((fun x : ι → K => x ∘ i) '' T' j) := by
      rintro _ ⟨x, hx, rfl⟩
      change aeval (x ∘ i) g = 0
      dsimp only [g]
      rw [aeval_bind₁]
      have he : (aeval (x ∘ i) : MvPolynomial (Fin e) K →ₐ[K] K) ∘ Sum.elim X (C ∘ v) =
          Sum.elim (x ∘ i) v := by
        funext t
        cases t <;> simp
      change aeval ((aeval (x ∘ i) : MvPolynomial (Fin e) K →ₐ[K] K) ∘ _) f = 0
      rw [he]
      let f' := bind₁ (Sum.elim (C ∘ (x ∘ i)) X) f
      have hf' : f' ∈ vanishingIdeal K ((fun y : κ → K => y ∘ j) '' V x) := by
        rintro _ ⟨y, hy, rfl⟩
        change aeval (y ∘ j) f' = 0
        dsimp only [f']
        rw [aeval_bind₁]
        have he' : (aeval (y ∘ j) : MvPolynomial (Fin d) K →ₐ[K] K) ∘
            Sum.elim (C ∘ (x ∘ i)) X = F (Sum.elim x y) := by
          funext t
          cases t <;> simp [F, p]
        change aeval ((aeval (y ∘ j) : MvPolynomial (Fin d) K →ₐ[K] K) ∘ _) f = 0
        rw [he']
        exact hf _ ⟨_, hy, rfl⟩
      rw [hx.2, Ideal.mem_bot] at hf'
      have he' : (aeval v : MvPolynomial (Fin d) K →ₐ[K] K) ∘
          Sum.elim (C ∘ (x ∘ i)) X = Sum.elim (x ∘ i) v := by
        funext t
        cases t <;> simp
      have hz := congrArg (aeval v : MvPolynomial (Fin d) K →ₐ[K] K) hf'
      change aeval v (bind₁ _ f) = aeval v 0 at hz
      rw [map_zero, aeval_bind₁] at hz
      change aeval ((aeval v : MvPolynomial (Fin d) K →ₐ[K] K) ∘ _) f = 0 at hz
      rwa [he'] at hz
    rw [hi, Ideal.mem_bot] at hg
    have he : (aeval (z ∘ Sum.inl) : MvPolynomial (Fin e) K →ₐ[K] K) ∘
        Sum.elim X (C ∘ v) = z := by
      funext t
      cases t <;> simp [v]
    have hz := congrArg (aeval (z ∘ Sum.inl) : MvPolynomial (Fin e) K →ₐ[K] K) hg
    change aeval (z ∘ Sum.inl) (bind₁ _ f) = aeval (z ∘ Sum.inl) 0 at hz
    rw [map_zero, aeval_bind₁] at hz
    change aeval ((aeval (z ∘ Sum.inl) : MvPolynomial (Fin e) K →ₐ[K] K) ∘ _) f = 0 at hz
    rwa [he] at hz
  let ed : Fin (e + d) ≃ Fin e ⊕ Fin d := finSumFinEquiv.symm
  apply (affineCoordinateRing_dim_ge_iff_dense_coordinate_projection S (e + d)).mpr
  refine ⟨p ∘ ed, ?_⟩
  rw [show (fun x : (ι ⊕ κ) → K => x ∘ p ∘ ed) '' S =
      (fun y : (Fin e ⊕ Fin d) → K => y ∘ ed) '' (F '' S) by
    rw [Set.image_image]
    rfl]
  apply eq_bot_iff.mpr
  intro f hf
  apply Ideal.mem_bot.mpr
  have hf' : rename ed f ∈ vanishingIdeal K (F '' S) := by
    intro y hy
    change eval y (rename ed f) = 0
    rw [eval_rename]
    exact hf _ ⟨y, hy, rfl⟩
  rw [hF, Ideal.mem_bot] at hf'
  exact rename_injective _ ed.injective (hf'.trans (map_zero _).symm)

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

/-- A finite cover by locally closed affine sets lets us bound the dimension
of a family's projection and fibers using the dimension estimate on each open piece. -/
theorem affineCoordinateRing_dim_le_add_image_fibers_of_finite_presentation
    {K ι κ J : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ] [Finite J]
    (S : Set (ι → K)) (I : J → Ideal (MvPolynomial ι K)) (r : J → MvPolynomial ι K)
    (hS : S = ⋃ j, {z ∈ zeroLocus K (I j) | eval z (r j) ≠ 0})
    (P : κ → MvPolynomial ι K) (e d : WithBot ℕ∞)
    (hbase : ringKrullDim (AffineCoordinateRing ((fun z i => eval z (P i)) '' S)) ≤ e)
    (hfiber : ∀ y, ringKrullDim (AffineCoordinateRing {z ∈ S | (fun i => eval z (P i)) = y}) ≤ d) :
    ringKrullDim (AffineCoordinateRing S) ≤ e + d := by
  let F : (ι → K) → (κ → K) := fun z i => eval z (P i)
  let T (j : J) := {z ∈ zeroLocus K (I j) | eval z (r j) ≠ 0}
  apply affineCoordinateRing_dim_le_of_finite_cover T hS.le
  intro j
  let A := (I j).minimalPrimes
  let : Finite A := (I j).finite_minimalPrimes_of_isNoetherianRing
  let C (q : A) := zeroLocus K q.val
  let U (q : A) := {z ∈ C q | eval z (r j) ≠ 0}
  have hcover : T j ⊆ ⋃ q, U q := by
    rintro z ⟨hz, hrz⟩
    let Q := RingHom.ker (eval z : MvPolynomial ι K →+* K)
    let : Q.IsPrime := RingHom.ker_isPrime _
    have hIQ : I j ≤ Q := fun f hf => hz f hf
    obtain ⟨q, hq, hqQ⟩ := Ideal.exists_minimalPrimes_le hIQ
    exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, fun f hf => hqQ hf, hrz⟩
  apply affineCoordinateRing_dim_le_of_finite_cover U hcover
  intro q
  have hUS : U q ⊆ S := by
    rintro z ⟨hz, hrz⟩
    rw [hS]
    exact Set.mem_iUnion.mpr ⟨j, fun f hf => hz f (q.2.1.2 hf), hrz⟩
  by_cases h : (U q).Nonempty
  · obtain ⟨z, hz, hrz⟩ := h
    let : q.val.IsPrime := q.2.1.1
    let : (vanishingIdeal K (C q)).IsPrime := by
      change (vanishingIdeal K (zeroLocus K q.val)).IsPrime
      rw [vanishingIdeal_zeroLocus_eq_radical, q.2.1.1.radical]
      exact q.2.1.1
    apply (affineCoordinateRing_dim_mono (show U q ⊆ C q from fun _ hv => hv.1)).trans
    apply (affineCoordinateRing_dim_le_add_image_open_fiber (C q) ⟨q.val, rfl⟩ P hz (r j) hrz).trans
    apply add_le_add
    · exact (affineCoordinateRing_dim_mono (Set.image_mono hUS)).trans hbase
    · apply (affineCoordinateRing_dim_mono (T := {w ∈ S | F w = F z}) ?_).trans (hfiber (F z))
      exact fun w hw => ⟨hUS ⟨hw.1, hw.2.2⟩, hw.2.1⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    unfold AffineCoordinateRing
    rw [vanishingIdeal_empty]
    let : Subsingleton (MvPolynomial ι K ⧸ (⊤ : Ideal (MvPolynomial ι K))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le

/-- A polynomial map with a polynomial left inverse on the source preserves dimension. -/
theorem affineCoordinateRing_dim_of_polynomial_leftInverse
    {K ι κ : Type} [Field K] (S : Set (ι → K)) (P : κ → MvPolynomial ι K)
    (Q : ι → MvPolynomial κ K)
    (hQ : ∀ y ∈ S, ∀ i, eval (fun j => eval y (P j)) (Q i) = y i) :
    ringKrullDim (AffineCoordinateRing ((fun y i => eval y (P i)) '' S)) =
      ringKrullDim (AffineCoordinateRing S) := by
  let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
  let f := affineCoordinateRingPullback S P
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk (vanishingIdeal K (F '' S)) (bind₁ Q g), ?_⟩
    change Ideal.Quotient.mk (vanishingIdeal K S) (bind₁ P (bind₁ Q g)) =
      Ideal.Quotient.mk (vanishingIdeal K S) g
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    intro y hy
    have hPa : (aeval y : MvPolynomial ι K →ₐ[K] K) ∘ P = F y := rfl
    have hQa : (aeval (F y) : MvPolynomial κ K →ₐ[K] K) ∘ Q = y :=
      funext (hQ y hy)
    change aeval y (bind₁ P (bind₁ Q g) - g) = 0
    rw [map_sub, aeval_bind₁]
    change aeval ((aeval y : MvPolynomial ι K →ₐ[K] K) ∘ P) (bind₁ Q g) - aeval y g = 0
    rw [hPa, aeval_bind₁]
    change aeval ((aeval (F y) : MvPolynomial κ K →ₐ[K] K) ∘ Q) g - aeval y g = 0
    rw [hQa, sub_self]
  exact (RingEquiv.ofBijective f.toRingHom ⟨affineCoordinateRingPullback_injective S P, hf⟩).ringKrullDim

theorem affineCoordinateRing_dim_fiber_fst
    {K ι κ : Type} [Field K] (S : Set ((ι ⊕ κ) → K)) (x : ι → K) :
    ringKrullDim (AffineCoordinateRing {z ∈ S | z ∘ Sum.inl = x}) =
      ringKrullDim (AffineCoordinateRing {y | Sum.elim x y ∈ S}) := by
  let T := {y | Sum.elim x y ∈ S}
  let P : ι ⊕ κ → MvPolynomial κ K := Sum.elim (C ∘ x) X
  let Q : κ → MvPolynomial (ι ⊕ κ) K := X ∘ Sum.inr
  have hp (y : κ → K) : (fun i => eval y (P i)) = Sum.elim x y := by
    funext i
    cases i <;> simp [P]
  have hdim := affineCoordinateRing_dim_of_polynomial_leftInverse T P Q (fun y _ i => by
    rw [hp]
    simp [Q])
  rw [show (fun (y : κ → K) i => eval y (P i)) = Sum.elim x from funext hp] at hdim
  have heq : {z ∈ S | z ∘ Sum.inl = x} = (Sum.elim x) '' T := by
    ext z
    constructor
    · rintro ⟨hz, hx⟩
      have he : Sum.elim x (z ∘ Sum.inr) = z := by
        funext i
        cases i with
        | inl i => exact (congrFun hx i).symm
        | inr i => rfl
      exact ⟨z ∘ Sum.inr, he.symm ▸ hz, he⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, rfl⟩
  rw [heq]
  exact hdim

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial

private theorem affineCoordinateRing_dim_empty {K ι : Type} [Field K] :
    ringKrullDim (AffineCoordinateRing (∅ : Set (ι → K))) = ⊥ := by
  unfold AffineCoordinateRing
  rw [vanishingIdeal_empty]
  let : Subsingleton (MvPolynomial ι K ⧸ (⊤ : Ideal (MvPolynomial ι K))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact ringKrullDim_eq_bot_of_subsingleton

/-- After specializing its parameters, a ring formula over an algebraically closed
field gives a finite union of principal opens of affine algebraic sets. -/
theorem exists_finite_presentation_of_formula {α ι K : Type} [Finite α] [Finite ι]
    [Field K] [IsAlgClosed K] [CompatibleRing K]
    (φ : Language.ring.Formula (α ⊕ ι)) (v : α → K) :
    ∃ (J : Type) (_ : Finite J) (I : J → Ideal (MvPolynomial ι K)) (r : J → MvPolynomial ι K),
      {z | φ.Realize (Sum.elim v z)} = ⋃ j, {z ∈ zeroLocus K (I j) | eval z (r j) ≠ 0} := by
  obtain ⟨D, hD⟩ := exists_constructible_formula_data φ
  let J := ↥D
  let I (b : J) : Ideal (MvPolynomial ι K) :=
    Ideal.span (Set.range fun i => specializePolynomial v (b.val.g i))
  let r (b : J) : MvPolynomial ι K := specializePolynomial v b.val.f
  refine ⟨J, inferInstance, I, r, ?_⟩
  ext z
  rw [Set.mem_ofPred_eq, hD K, evaluationPoint_mem_constructible_data, Set.mem_iUnion]
  simp only [Set.mem_ofPred_eq, zeroLocus_span, Set.forall_mem_range, I, r]
  change _ ↔ ∃ b : ↥D, (∀ i, eval z (specializePolynomial v (b.val.g i)) = 0) ∧
    eval z (specializePolynomial v b.val.f) ≠ 0
  simp only [eval_specializePolynomial]
  exact ⟨fun ⟨b, hb, h⟩ => ⟨⟨b, hb⟩, h⟩, fun ⟨b, h⟩ => ⟨b.val, b.property, h⟩⟩

/-- A definable family with nonempty fibers of dimension d over a base of
dimension e has dimension e + d. -/
theorem affineCoordinateRing_dim_of_definable_uniform_fibers
    {α ι κ K : Type} [Finite α] [Finite ι] [Finite κ]
    [Field K] [IsAlgClosed K] [CompatibleRing K]
    (φ : Language.ring.Formula (α ⊕ (ι ⊕ κ))) (v : α → K)
    (T : Set (ι → K)) (e d : ℕ)
    (hT : ringKrullDim (AffineCoordinateRing T) = (e : WithBot ℕ∞))
    (hsub : ∀ z, φ.Realize (Sum.elim v z) → z ∘ Sum.inl ∈ T)
    (hf : ∀ x ∈ T, ringKrullDim (AffineCoordinateRing {y : κ → K |
      φ.Realize (Sum.elim v (Sum.elim x y))}) = (d : WithBot ℕ∞)) :
    ringKrullDim (AffineCoordinateRing {z | φ.Realize (Sum.elim v z)}) =
      ((e + d : ℕ) : WithBot ℕ∞) := by
  let S := {z | φ.Realize (Sum.elim v z)}
  refine le_antisymm ?_ (affineCoordinateRing_add_le_dim_of_fibers S T hT.ge
    (fun x hx => (hf x hx).ge))
  obtain ⟨J, hJ, I, r, hp⟩ := exists_finite_presentation_of_formula φ v
  let : Finite J := hJ
  let P := fun i : ι => (X (Sum.inl i) : MvPolynomial (ι ⊕ κ) K)
  have hP : (fun z i => eval z (P i)) = (fun z : (ι ⊕ κ) → K => z ∘ Sum.inl) := by
    funext z i
    simp [P]
  have hbase : ringKrullDim (AffineCoordinateRing ((fun z i => eval z (P i)) '' S)) ≤
      (e : WithBot ℕ∞) := by
    rw [hP, ← hT]
    exact affineCoordinateRing_dim_mono (Set.image_subset_iff.mpr hsub)
  have hfiber (x : ι → K) : ringKrullDim (AffineCoordinateRing {z ∈ S |
      (fun i => eval z (P i)) = x}) ≤ (d : WithBot ℕ∞) := by
    change ringKrullDim (AffineCoordinateRing {z ∈ S | (fun z i => eval z (P i)) z = x}) ≤ _
    rw [hP, affineCoordinateRing_dim_fiber_fst]
    by_cases hx : x ∈ T
    · exact (hf x hx).le
    · have he : {y | Sum.elim x y ∈ S} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ hy => hx (hsub _ hy)
      rw [he, affineCoordinateRing_dim_empty]
      exact bot_le
  simpa only [Nat.cast_add] using
    affineCoordinateRing_dim_le_add_image_fibers_of_finite_presentation S I r hp P e d hbase hfiber

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial S_mo_289073

theorem exists_affineCoordinateRing_dim_eq_nat {K ι : Type} [Field K] [Finite ι]
    {S : Set (ι → K)} (hS : S.Nonempty) :
    ∃ d : ℕ, ringKrullDim (AffineCoordinateRing S) = (d : WithBot ℕ∞) := by
  let : Fintype ι := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  obtain ⟨d, _, hd⟩ := exists_zariskiDim_eq_nat (hS.image fun x : ι → K => x ∘ e)
  exact ⟨d, (affineCoordinateRing_dim_reindex S e).symm.trans hd⟩

/-- Dimension additivity for a polynomial map on a closed affine set with
constant fiber dimension. -/
theorem affineCoordinateRing_dim_of_uniform_polynomial_fibers
    {K ι κ : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (I : Ideal (MvPolynomial ι K)) (hS : S = zeroLocus K I)
    (P : κ → MvPolynomial ι K) (e d : ℕ)
    (hbase : ringKrullDim (AffineCoordinateRing ((fun z i => eval z (P i)) '' S)) = (e : WithBot ℕ∞))
    (hfiber : ∀ y ∈ (fun z i => eval z (P i)) '' S,
      ringKrullDim (AffineCoordinateRing {z ∈ S | (fun i => eval z (P i)) = y}) = (d : WithBot ℕ∞)) :
    ringKrullDim (AffineCoordinateRing S) = ((e + d : ℕ) : WithBot ℕ∞) := by
  let F : (ι → K) → (κ → K) := fun z i => eval z (P i)
  apply le_antisymm
  · have hcover : S = ⋃ _ : Unit, {z ∈ zeroLocus K I | eval z (1 : MvPolynomial ι K) ≠ 0} := by
      rw [hS]
      ext z
      rw [Set.mem_iUnion]
      exact ⟨fun hz => ⟨(), hz, by simp⟩, fun ⟨_, hz, _⟩ => hz⟩
    have hf (y : κ → K) : ringKrullDim (AffineCoordinateRing {z ∈ S | F z = y}) ≤
        (d : WithBot ℕ∞) := by
      by_cases h : y ∈ F '' S
      · exact (hfiber y h).le
      · have he : {z ∈ S | F z = y} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro z ⟨hz, hFz⟩
          exact h ⟨z, hz, hFz⟩
        rw [he, affineCoordinateRing_dim_empty]
        exact bot_le
    have h := affineCoordinateRing_dim_le_add_image_fibers_of_finite_presentation S
      (fun _ : Unit => I) (fun _ => 1) hcover P e d hbase.le hf
    simpa only [Nat.cast_add] using h
  · let R : κ ⊕ ι → MvPolynomial ι K := Sum.elim P X
    let Q : ι → MvPolynomial (κ ⊕ ι) K := X ∘ Sum.inr
    let graph := (fun z => Sum.elim (F z) z) '' S
    have hR (z : ι → K) : (fun i => eval z (R i)) = Sum.elim (F z) z := by
      funext i
      cases i <;> simp [F, R]
    have hd := affineCoordinateRing_dim_of_polynomial_leftInverse S R Q (fun z _ i => by
      rw [hR]
      simp [Q])
    rw [show (fun (z : ι → K) i => eval z (R i)) = (fun z => Sum.elim (F z) z) from funext hR] at hd
    apply (affineCoordinateRing_add_le_dim_of_fibers graph (F '' S) hbase.ge ?_).trans_eq hd
    intro y hy
    have he : {z | Sum.elim y z ∈ graph} = {z ∈ S | F z = y} := by
      ext z
      constructor
      · rintro ⟨z', hz', he⟩
        have hz : z' = z := funext fun i => congrFun he (Sum.inr i)
        subst z'
        exact ⟨hz', funext fun i => congrFun he (Sum.inl i)⟩
      · rintro ⟨hz, rfl⟩
        exact ⟨z, hz, rfl⟩
    rw [he]
    exact (hfiber y hy).ge

private noncomputable def matrixOrbitPolynomials {K : Type} [Field K] {n : ℕ}
    (dual : Bool) (x : Fin n → K) (i : Fin n) : MvPolynomial (MatrixPairIndices n) K :=
  ∑ j : Fin n, X (if dual then (true, j, i) else (false, i, j)) * C (x j)

private theorem eval_matrixOrbitPolynomials {K : Type} [Field K] {n : ℕ}
    (dual : Bool) (x : Fin n → K) (g : KacMatrixGroup K n) :
    (fun i => eval (matrixPairEntries g) (matrixOrbitPolynomials dual x i)) =
      coordinateAction dual g x := by
  funext i
  cases dual <;> simp [matrixOrbitPolynomials, matrixPairEntries, coordinateAction,
    stdAct, dualAct, Matrix.mulVec, dotProduct]

private noncomputable def matrixLeftTranslatePolynomials {K : Type} [Field K] {n : ℕ}
    (g : KacMatrixGroup K n) (i : MatrixPairIndices n) : MvPolynomial (MatrixPairIndices n) K :=
  matrixTranslateAndOnePolynomials g (Sum.inl i)

private theorem eval_matrixLeftTranslatePolynomials {K : Type} [Field K] {n : ℕ}
    (g h : KacMatrixGroup K n) :
    (fun i => eval (matrixPairEntries h) (matrixLeftTranslatePolynomials g i)) =
      matrixPairEntries (g * h) := by
  funext i
  exact congrFun (eval_matrixTranslateAndOnePolynomials g h) (Sum.inl i)

theorem dim_matrixPairLocus_eq_dim_identityComponent
    {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) (hG : MatrixZariskiClosed G) :
    ringKrullDim (AffineCoordinateRing (matrixPairLocus G)) =
      ringKrullDim (AffineCoordinateRing (matrixPairLocus (matrixIdentityComponent G))) := by
  let z := matrixPairEntries (1 : KacMatrixGroup K n)
  let P : MatrixPairIndices n ⊕ MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K :=
    Sum.elim X (C ∘ z)
  have hp (a : MatrixPairIndices n → K) : (fun i => eval a (P i)) = Sum.elim a z := by
    funext i
    cases i <;> simp [P]
  have hd := affineCoordinateRing_dim_of_polynomial_leftInverse (matrixPairLocus G) P (X ∘ Sum.inl)
    (fun a _ i => by rw [hp]; simp)
  have he : (fun a i => eval a (P i)) '' matrixPairLocus G =
      Set.range fun g : G => Sum.elim (matrixPairEntries g.1) z := by
    ext a
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (hp _).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, hp _⟩
  rw [he] at hd
  exact le_antisymm (hd.symm.le.trans (dim_matrixPairLocus_times_one_le_identityComponent G hG))
    (affineCoordinateRing_dim_mono fun _ ⟨g, hg⟩ =>
      ⟨⟨g.1, matrixIdentityComponent_le G g.2⟩, hg⟩)

theorem dim_matrixPairLocus_eq_add_orbit_stabilizer
    {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) (hG : MatrixZariskiClosed G)
    (dual : Bool) (x : Fin n → K) (s t : ℕ)
    (hs : zariskiDim (orbitOf G (coordinateAction dual) x) = (s : WithBot ℕ∞))
    (ht : ringKrullDim (AffineCoordinateRing (matrixPairLocus (coordinateStabilizer G dual x))) =
      (t : WithBot ℕ∞)) :
    ringKrullDim (AffineCoordinateRing (matrixPairLocus G)) = ((s + t : ℕ) : WithBot ℕ∞) := by
  obtain ⟨h1, hmul⟩ := coordinateAction_one_mul (K := K) (n := n) dual
  let S := matrixPairLocus G
  let T := matrixPairLocus (coordinateStabilizer G dual x)
  let P := matrixOrbitPolynomials dual x
  let F : (MatrixPairIndices n → K) → (Fin n → K) := fun a i => eval a (P i)
  have hbase : F '' S = orbitOf G (coordinateAction dual) x := by
    ext y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g.1, g.2, (eval_matrixOrbitPolynomials dual x g.1).symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨matrixPairEntries g, ⟨⟨g, hg⟩, rfl⟩, eval_matrixOrbitPolynomials dual x g⟩
  obtain ⟨I, hI⟩ := (matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic G).mp hG
  apply affineCoordinateRing_dim_of_uniform_polynomial_fibers S I hI P s t
  · rw [show (fun a i => eval a (P i)) '' S = F '' S from rfl, hbase]
    exact hs
  · intro y hy
    obtain ⟨g, hg, he⟩ := hbase ▸ hy
    let L := matrixLeftTranslatePolynomials g
    let M := matrixLeftTranslatePolynomials g⁻¹
    have hd := affineCoordinateRing_dim_of_polynomial_leftInverse T L M (by
      rintro _ ⟨h, rfl⟩ i
      change eval (fun j => eval (matrixPairEntries h.1) (matrixLeftTranslatePolynomials g j))
        (matrixLeftTranslatePolynomials g⁻¹ i) = _
      rw [eval_matrixLeftTranslatePolynomials]
      have H := congrFun (eval_matrixLeftTranslatePolynomials g⁻¹ (g * h.1)) i
      simpa only [inv_mul_cancel_left] using H)
    have hset : (fun a i => eval a (L i)) '' T = {a ∈ S | F a = y} := by
      ext a
      constructor
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
        change (fun i => eval (matrixPairEntries h.1) (matrixLeftTranslatePolynomials g i)) ∈ S ∧
          F (fun i => eval (matrixPairEntries h.1) (matrixLeftTranslatePolynomials g i)) = y
        rw [eval_matrixLeftTranslatePolynomials]
        exact ⟨⟨⟨g * h.1, G.mul_mem hg h.2.1⟩, rfl⟩, by
            rw [show F (matrixPairEntries (g * h.1)) = coordinateAction dual (g * h.1) x
              from eval_matrixOrbitPolynomials _ _ _, hmul, h.2.2, he]⟩
      · rintro ⟨⟨h, rfl⟩, hhy⟩
        have hEq : coordinateAction dual h.1 x = coordinateAction dual g x :=
          (eval_matrixOrbitPolynomials dual x h.1).symm.trans (hhy.trans he.symm)
        have hx : coordinateAction dual (g⁻¹ * h.1) x = x := by
          rw [hmul, hEq, ← hmul, inv_mul_cancel, h1]
        let u : coordinateStabilizer G dual x := ⟨g⁻¹ * h.1, G.mul_mem (G.inv_mem hg) h.2, hx⟩
        refine ⟨matrixPairEntries u.1, ⟨u, rfl⟩, ?_⟩
        change (fun i => eval (matrixPairEntries u.1) (matrixLeftTranslatePolynomials g i)) =
          matrixPairEntries h.1
        rw [eval_matrixLeftTranslatePolynomials]
        simp [u]
    rw [hset] at hd
    exact hd.trans ht

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial S_mo_289073 FirstOrder FirstOrder.Language FirstOrder.Ring

/-- The affine locus of quasifree vectors together with unipotents in their stabilizer. -/
def matrixQuasifreeIncidenceLocus {K : Type} [Field K] {n : ℕ}
    (p : ℕ) (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) :
    Set ((Fin n ⊕ MatrixPairIndices n) → K) :=
  {z | IsQuasifree G (coordinateAction dual) (z ∘ Sum.inl) ∧
    ∃ g ∈ coordinateStabilizer G dual (z ∘ Sum.inl),
      IsPrimePowerOrder p g ∧ matrixPairEntries g = z ∘ Sum.inr}

theorem matrixQuasifreeIncidence_fiber_eq_component
    {K : Type} [Field K] [IsAlgClosed K] {n p D : ℕ} [CharP K p] (hp : p.Prime)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (hlarge : (D + 1) * n < p) (hcover : MatrixSemisimpleContainment p G)
    (hfinite : ∀ g : KacMatrixGroup K n, IsOfFinOrder g)
    (dual : Bool) {x : Fin n → K} (hx : IsQuasifree G (coordinateAction dual) x) :
    {u | Sum.elim x u ∈ matrixQuasifreeIncidenceLocus p G dual} =
      matrixPairLocus (matrixIdentityComponent (coordinateStabilizer G dual x)) := by
  ext u
  change (IsQuasifree G (coordinateAction dual) x ∧
    ∃ g ∈ coordinateStabilizer G dual x, IsPrimePowerOrder p g ∧ matrixPairEntries g = u) ↔ _
  constructor
  · rintro ⟨_, g, hg, hgp, rfl⟩
    exact ⟨⟨g, (mem_matrixIdentityComponent_coordinateStabilizer_iff_of_quasifree
      hp G hG hD hlarge hcover dual hx hg (hfinite g)).mpr hgp⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    have hg := matrixIdentityComponent_le _ g.2
    exact ⟨hx, g.1, hg, (mem_matrixIdentityComponent_coordinateStabilizer_iff_of_quasifree
      hp G hG hD hlarge hcover dual hx hg (hfinite g.1)).mp g.2, rfl⟩

private noncomputable def nilpotentMatrixFormula {α : Type} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (FreeCommRing α)) : Language.ring.Formula α :=
  entriesEqual (fun p : MatrixIndices n => ((A - 1) ^ n) p.1 p.2) fun _ => 0

private theorem realize_nilpotentMatrixFormula {α K : Type} [Field K] [CompatibleRing K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (FreeCommRing α)) (v : α → K) :
    (nilpotentMatrixFormula A).Realize v ↔ IsNilpotent (A.map (FreeCommRing.lift v) - 1) := by
  rw [nilpotentMatrixFormula, realize_entriesEqual]
  have he : (((A - 1) ^ n).map (FreeCommRing.lift v)) =
      (A.map (FreeCommRing.lift v) - 1) ^ n := by
    rw [Matrix.map_pow, Matrix.map_sub _ (map_sub (FreeCommRing.lift v)),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hz : (∀ p : MatrixIndices n, FreeCommRing.lift v (((A - 1) ^ n) p.1 p.2) =
      FreeCommRing.lift v 0) ↔ (A.map (FreeCommRing.lift v) - 1) ^ n = 0 := by
    simp only [map_zero]
    rw [← he]
    exact ⟨fun h => Matrix.ext fun i j => h (i, j),
      fun h p => congrFun (congrFun h p.1) p.2⟩
  exact hz.trans ⟨fun h => ⟨n, h⟩, matrix_pow_dimension_eq_zero_of_nilpotent⟩

private noncomputable def matrixQuasifreeIncidenceFormula {δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (dual : Bool)
    (φ : Language.ring.Formula (CoefficientIndices mons ⊕ Fin n)) :
    Language.ring.Formula (CoefficientIndices mons ⊕ (Fin n ⊕ MatrixPairIndices n)) :=
  let A := matrixVariables fun p => Sum.inr (Sum.inr (false, p))
  let B := matrixVariables fun p => Sum.inr (Sum.inr (true, p))
  let x := fun i => FreeCommRing.of (Sum.inr (Sum.inl i))
  φ.relabel (Sum.map id Sum.inl) ⊓
    (inversePair A B ⊓ (matrixEquationsFormula mons Sum.inl A ⊓
      (vectorImageFormula dual A B x x ⊓ nilpotentMatrixFormula A)))

set_option maxHeartbeats 1200000 in
private theorem realize_matrixQuasifreeIncidenceFormula {δ K : Type} [Finite δ] [Field K]
    [CompatibleRing K] {n p : ℕ} [CharP K p] [Fact p.Prime]
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (dual : Bool)
    (φ : Language.ring.Formula (CoefficientIndices mons ⊕ Fin n))
    (c : CoefficientIndices mons → K) (G : Subgroup (KacMatrixGroup K n))
    (hG : ∀ g : KacMatrixGroup K n, g ∈ G ↔
      ∀ i, eval (fun q => g.val q.1 q.2) (polynomialWithCoefficients mons c i) = 0)
    (hφ : ∀ x, φ.Realize (Sum.elim c x) ↔ IsQuasifree G (coordinateAction dual) x)
    (z : (Fin n ⊕ MatrixPairIndices n) → K) :
    (matrixQuasifreeIncidenceFormula mons dual φ).Realize (Sum.elim c z) ↔
      z ∈ matrixQuasifreeIncidenceLocus p G dual := by
  let A : Matrix (Fin n) (Fin n) K := fun i j => z (Sum.inr (false, i, j))
  let B : Matrix (Fin n) (Fin n) K := fun i j => z (Sum.inr (true, i, j))
  let x := z ∘ Sum.inl
  have hv : Sum.elim c z ∘ Sum.map id Sum.inl = Sum.elim c x := by
    funext i
    cases i <;> rfl
  let V := CoefficientIndices mons ⊕ (Fin n ⊕ MatrixPairIndices n)
  let var (b : Bool) : MatrixIndices n → V := fun q => Sum.inr (Sum.inr (b, q))
  let lift := FreeCommRing.lift (Sum.elim c z)
  have hA : (matrixVariables (var false)).map lift = A :=
    eval_matrixVariables (var false) (Sum.elim c z)
  have hB : (matrixVariables (var true)).map lift = B :=
    eval_matrixVariables (var true) (Sum.elim c z)
  have hmap : ((if dual then (matrixVariables (var true)).transpose
      else matrixVariables (var false)).map lift) = if dual then B.transpose else A := by
    cases dual
    · simpa only [Bool.false_eq_true, ↓reduceIte] using hA
    · simpa only [↓reduceIte, Matrix.transpose_map] using congrArg Matrix.transpose hB
  simp only [matrixQuasifreeIncidenceFormula, Formula.realize_inf, Formula.realize_relabel,
    hv, hφ, realize_inversePair, realize_matrixEquationsFormula, realize_vectorImageFormula,
    realize_nilpotentMatrixFormula, show ∀ (b : Bool), (fun q : MatrixIndices n =>
      (Sum.inr (Sum.inr (b, q)) : V)) = var b from fun _ => rfl,
    show FreeCommRing.lift (Sum.elim c z) = lift from rfl, hmap, hA, hB, Sum.elim_comp_inl]
  have hxvar : (fun i : Fin n => lift (FreeCommRing.of (Sum.inr (Sum.inl i)))) = x := by
    funext i
    exact FreeCommRing.lift_of (Sum.elim c z) (Sum.inr (Sum.inl i))
  rw [hxvar]
  change (IsQuasifree G (coordinateAction dual) x ∧
    (A * B = 1 ∧ B * A = 1) ∧
    (∀ i, eval (fun q => A q.1 q.2) (polynomialWithCoefficients mons c i) = 0) ∧
    (if dual then B.transpose else A).mulVec x = x ∧ IsNilpotent (A - 1)) ↔ _
  constructor
  · rintro ⟨hx, ⟨hAB, hBA⟩, he, hfix, hnil⟩
    let g : KacMatrixGroup K n := ⟨A, B, hAB, hBA⟩
    refine ⟨hx, g, ⟨(hG g).mpr he, ?_⟩,
      (isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) g).mp hnil, ?_⟩
    · cases dual <;> exact hfix
    · funext i
      rcases i with ⟨b, i, j⟩
      cases b <;> rfl
  · rintro ⟨hx, g, ⟨hg, hfix⟩, hunip, he⟩
    have hA : A = g.val := Matrix.ext fun i j => (congrFun he (false, i, j)).symm
    have hB : B = g.inv := Matrix.ext fun i j => (congrFun he (true, i, j)).symm
    rw [hA, hB]
    exact ⟨hx, ⟨g.val_inv, g.inv_val⟩, (hG g).mp hg, by cases dual <;> exact hfix,
      (isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) g).mpr hunip⟩

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial S_mo_289073 FirstOrder FirstOrder.Language FirstOrder.Ring

private theorem exists_quasifree_incidence_formula
    {K : Type} [Field K] [IsAlgClosed K] [CompatibleRing K]
    {n p D : ℕ} [CharP K p] [Fact p.Prime]
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (dual : Bool) :
    ∃ (α : Type) (_ : Finite α) (φ : Language.ring.Formula (α ⊕ (Fin n ⊕ MatrixPairIndices n)))
      (c : α → K), ∀ z, φ.Realize (Sum.elim c z) ↔ z ∈ matrixQuasifreeIncidenceLocus p G dual := by
  classical
  obtain ⟨E, hEd, hE⟩ := hG
  let δ := ↥E
  let mons (i : δ) := i.val.support
  let c : CoefficientIndices mons → K := fun i => i.1.val.coeff i.2.val
  have hd (i : δ) (e : MatrixIndices n →₀ ℕ) (he : e ∈ mons i) :
      (e.sum fun _ k => k) ≤ D := (MvPolynomial.le_totalDegree he).trans (hEd i.val i.property)
  have hg (g : KacMatrixGroup K n) : g ∈ G ↔
      ∀ i, eval (fun q => g.val q.1 q.2) (polynomialWithCoefficients mons c i) = 0 := by
    rw [hE g]
    simp only [show ∀ d : δ, polynomialWithCoefficients mons c d = d.val from
      polynomialWithCoefficients_eq Subtype.val]
    exact ⟨fun h d => h d.val d.property, fun h f hf => h ⟨f, hf⟩⟩
  obtain ⟨φ, hφ⟩ := exists_quasifree_formula mons D hD hd
  exact ⟨CoefficientIndices mons, inferInstance, matrixQuasifreeIncidenceFormula mons dual (φ dual), c,
    realize_matrixQuasifreeIncidenceFormula mons dual (φ dual) c G hg (hφ K c G hg dual)⟩

set_option maxHeartbeats 1200000 in
/-- Modality is the dimension of the total quasifree incidence minus the group dimension. -/
theorem modalityAtLeast_iff_dim_quasifree_incidence
    {K : Type} [Field K] [IsAlgClosed K] {n p D : ℕ} [CharP K p] (hp : p.Prime)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (hlarge : (D + 1) * n < p) (hcover : MatrixSemisimpleContainment p G)
    (hfinite : ∀ g : KacMatrixGroup K n, IsOfFinOrder g)
    (dual : Bool) (g m : ℕ)
    (hg : ringKrullDim (AffineCoordinateRing (matrixPairLocus G)) = (g : WithBot ℕ∞)) :
    ModalityAtLeast G (coordinateAction dual) m ↔ ((g + m : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (AffineCoordinateRing (matrixQuasifreeIncidenceLocus p G dual)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let := compatibleRingOfRing K
  have hEqns := hG
  obtain ⟨E, _, hE⟩ := hEqns
  have hGa : IsAlgebraicSubgroup K n G := ⟨E, hE⟩
  have hGc : MatrixZariskiClosed G := matrixZariskiClosed_of_isAlgebraic hGa
  let I := matrixQuasifreeIncidenceLocus p G dual
  let T (s : ℕ) := quasifreeStratum G (coordinateAction dual) s
  let J (s : ℕ) := {z ∈ I | z ∘ Sum.inl ∈ T s}
  have hstab (x : Fin n → K) : MatrixZariskiClosed (coordinateStabilizer G dual x) := by
    obtain ⟨E', _, hE'⟩ := hasEquationsOfDegree_coordinateStabilizer hG hD dual x
    exact matrixZariskiClosed_of_isAlgebraic ⟨E', hE'⟩
  have hd (s : ℕ) (x : Fin n → K) (hx : x ∈ T s) : ∃ t : ℕ, s + t = g ∧
      ringKrullDim (AffineCoordinateRing (matrixPairLocus (coordinateStabilizer G dual x))) =
        (t : WithBot ℕ∞) := by
    obtain ⟨t, ht⟩ := exists_affineCoordinateRing_dim_eq_nat
      (show (matrixPairLocus (coordinateStabilizer G dual x)).Nonempty from ⟨_, 1, rfl⟩)
    have hs := (dim_matrixPairLocus_eq_add_orbit_stabilizer G hGc dual x s t hx.2 ht).symm.trans hg
    exact ⟨t, by exact_mod_cast hs, ht⟩
  obtain ⟨α, hα, φ, c, hφ⟩ := exists_quasifree_incidence_formula (p := p) G hG hD dual
  let : Finite α := hα
  have hjdim (s e : ℕ) (he : zariskiDim (T s) = (e : WithBot ℕ∞)) (hT : (T s).Nonempty) :
      ∃ t : ℕ, s + t = g ∧ ringKrullDim (AffineCoordinateRing (J s)) =
        ((e + t : ℕ) : WithBot ℕ∞) := by
    obtain ⟨x₀, hx₀⟩ := hT
    obtain ⟨t, hst, _⟩ := hd s x₀ hx₀
    refine ⟨t, hst, ?_⟩
    obtain ⟨β, hβ, ψ, v, hψ⟩ := exists_quasifreeStratum_formula G hGa dual s
    let : Finite β := hβ
    let χ : Language.ring.Formula ((α ⊕ β) ⊕ (Fin n ⊕ MatrixPairIndices n)) :=
      φ.relabel (Sum.map Sum.inl id) ⊓ ψ.relabel (Sum.map Sum.inr Sum.inl)
    let w := Sum.elim c v
    have hχ (z : (Fin n ⊕ MatrixPairIndices n) → K) :
        χ.Realize (Sum.elim w z) ↔ z ∈ J s := by
      have hA : Sum.elim w z ∘ Sum.map Sum.inl id = Sum.elim c z := by
        funext i
        cases i <;> rfl
      have hB : Sum.elim w z ∘ Sum.map Sum.inr Sum.inl = Sum.elim v (z ∘ Sum.inl) := by
        funext i
        cases i <;> rfl
      simp only [χ, Formula.realize_inf, Formula.realize_relabel, hA, hB, hφ, hψ]
      rfl
    have hJ : {z | χ.Realize (Sum.elim w z)} = J s := Set.ext hχ
    rw [← hJ]
    refine affineCoordinateRing_dim_of_definable_uniform_fibers χ w (T s) e t he
      (fun z hz => ((hχ z).mp hz).2) fun x hx => ?_
    have hf : {y | χ.Realize (Sum.elim w (Sum.elim x y))} =
        {y | Sum.elim x y ∈ I} := by
      ext y
      rw [Set.mem_ofPred_eq, hχ]
      change (_ ∧ x ∈ T s) ↔ _
      exact and_iff_left hx
    rw [hf, matrixQuasifreeIncidence_fiber_eq_component hp G hG hD hlarge hcover hfinite dual hx.1,
      ← dim_matrixPairLocus_eq_dim_identityComponent _ (hstab x)]
    obtain ⟨t', hst', ht'⟩ := hd s x hx
    have h : t' = t := by omega
    rwa [h] at ht'
  constructor
  · rintro ⟨s, hs⟩
    have hT : (T s).Nonempty := by
      by_contra h
      have h' := Set.not_nonempty_iff_eq_empty.mp h
      change _ ≤ zariskiDim (T s) at hs
      rw [h', zariskiDim_empty] at hs
      exact (not_le_of_gt (WithBot.bot_lt_coe _) hs)
    obtain ⟨e, _, he⟩ := exists_zariskiDim_eq_nat hT
    obtain ⟨t, hst, hJ⟩ := hjdim s e he hT
    have hsem : s + m ≤ e := by
      change _ ≤ zariskiDim (T s) at hs
      rw [he] at hs
      exact_mod_cast hs
    have hlem : g + m ≤ e + t := by omega
    apply le_trans _ (affineCoordinateRing_dim_mono (show J s ⊆ I from fun _ hz => hz.1))
    rw [hJ]
    exact_mod_cast hlem
  · intro hI
    have hcover' : I ⊆ ⋃ s : Fin (n + 1), J s := by
      intro z hz
      let x := z ∘ Sum.inl
      obtain ⟨h1, _⟩ := coordinateAction_one_mul (K := K) (n := n) dual
      obtain ⟨s, hs, hs'⟩ := exists_zariskiDim_eq_nat
        (show (orbitOf G (coordinateAction dual) x).Nonempty from ⟨x, 1, G.one_mem, h1 x⟩)
      exact Set.mem_iUnion.mpr ⟨⟨s, by omega⟩, hz, hz.1, hs'⟩
    have hex : ∃ s : Fin (n + 1), ((g + m : ℕ) : WithBot ℕ∞) ≤
        ringKrullDim (AffineCoordinateRing (J s)) := by
      by_contra! h
      let f (s : Fin (n + 1)) := ringKrullDim (AffineCoordinateRing (J s))
      have hsup : Finset.univ.sup f < ((g + m : ℕ) : WithBot ℕ∞) :=
        (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr (fun s _ => h s)
      have hbound : ringKrullDim (AffineCoordinateRing I) ≤ Finset.univ.sup f := by
        apply affineCoordinateRing_dim_le_of_finite_cover (fun s : Fin (n + 1) => J s) hcover'
        intro s
        exact Finset.le_sup (f := f) (Finset.mem_univ s)
      change ((g + m : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing I) at hI
      exact (not_lt_of_ge hI) (hbound.trans_lt hsup)
    obtain ⟨s, hs⟩ := hex
    have hJs : (J s).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, affineCoordinateRing_dim_empty] at hs
      exact (not_le_of_gt (WithBot.bot_lt_coe _) hs)
    have hT : (T s).Nonempty := by
      obtain ⟨z, hz⟩ := hJs
      exact ⟨z ∘ Sum.inl, hz.2⟩
    obtain ⟨e, _, he⟩ := exists_zariskiDim_eq_nat hT
    obtain ⟨t, hst, hJ⟩ := hjdim s e he hT
    rw [hJ] at hs
    have hgem : g + m ≤ e + t := by exact_mod_cast hs
    have hm : s.val + m ≤ e := by omega
    refine ⟨s.val, ?_⟩
    change _ ≤ zariskiDim (T s)
    rw [he]
    exact_mod_cast hm

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open S_mo_289073

/-- Fixed affine points of the incidence locus are the rational vector–matrix pairs. -/
noncomputable def matrixQuasifreeIncidenceFixedEquiv
    {K : Type} [Field K] {n : ℕ} (p : ℕ) (F : K →+* K)
    (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) :
    {z : (Fin n ⊕ MatrixPairIndices n) → K //
      z ∈ matrixQuasifreeIncidenceLocus p G dual ∧ F ∘ z = z} ≃
    {z : (Fin n → K) × KacMatrixGroup K n //
      IsQuasifree G (coordinateAction dual) z.1 ∧ F ∘ z.1 = z.1 ∧
      Matrix.GeneralLinearGroup.map F z.2 = z.2 ∧ IsPrimePowerOrder p z.2 ∧
      z.2 ∈ coordinateStabilizer G dual z.1} := by
  have hmap (g : KacMatrixGroup K n) :
      matrixPairEntries (Matrix.GeneralLinearGroup.map F g) = F ∘ matrixPairEntries g := by
    funext ⟨b, i, j⟩
    cases b <;> rfl
  let e (z : (Fin n → K) × KacMatrixGroup K n) :=
    Sum.elim z.1 (matrixPairEntries z.2)
  have he : Function.Injective e := by
    intro x y h
    exact Prod.ext (congrArg (fun z => z ∘ Sum.inl) h)
      (matrixPairEntries_injective (congrArg (fun z => z ∘ Sum.inr) h))
  apply Equiv.symm
  refine Equiv.ofBijective (fun z => ⟨e z.1, ⟨z.2.1, z.1.2, z.2.2.2.2.2, z.2.2.2.2.1, rfl⟩, ?_⟩)
    ⟨fun x y h => Subtype.ext (he (congrArg Subtype.val h)), ?_⟩
  · funext i
    cases i with
    | inl i => exact congrFun z.2.2.1 i
    | inr i => exact congrFun ((hmap z.1.2).symm.trans (congrArg matrixPairEntries z.2.2.2.1)) i
  · rintro ⟨z, ⟨hx, g, hg, hp, he⟩, hF⟩
    have hv : F ∘ (z ∘ Sum.inl) = z ∘ Sum.inl :=
      congrArg (fun x => x ∘ Sum.inl) hF
    have hgF : Matrix.GeneralLinearGroup.map F g = g := by
      apply matrixPairEntries_injective
      rw [hmap, he]
      exact congrArg (fun x => x ∘ Sum.inr) hF
    refine ⟨⟨(z ∘ Sum.inl, g), hx, hv, hgF, hp, hg⟩, Subtype.ext ?_⟩
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun he i

/-- The two affine incidence loci have equal point counts over every extension of a rational form. -/
theorem natCard_matrixQuasifreeIncidenceLocus_fixed_pow_eq_dual
    {K : Type} [Field K] [IsAlgClosed K] {n p q D : ℕ} [CharP K p] (hp : p.Prime)
    (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hcover : MatrixSemisimpleContainment p G) (hconj : MatrixMaximalToriConjugate G)
    (m : ℕ) (hm : 0 < m) :
    Nat.card {z : (Fin n ⊕ MatrixPairIndices n) → K //
      z ∈ matrixQuasifreeIncidenceLocus p G false ∧ (F ^ m).toRingHom ∘ z = z} =
    Nat.card {z : (Fin n ⊕ MatrixPairIndices n) → K //
      z ∈ matrixQuasifreeIncidenceLocus p G true ∧ (F ^ m).toRingHom ∘ z = z} := by
  let E := F ^ m
  have hq' := one_lt_pow₀ hq hm.ne'
  have hF' := ringAut_pow_eq_power F hF m
  have hG' := matrixGroup_preserves_frobenius_pow F G hGF m
  let : Finite (MatrixRationalVectors E.toRingHom n) :=
    finite_matrixRationalVectors E.toRingHom hq' hF'
  let : Fintype (MatrixRationalVectors E.toRingHom n) := Fintype.ofFinite _
  have hcount (dual : Bool) :=
    (matrixQuasifreeIncidenceCount_eq_card_pair hp E.toRingHom hq' hF' G hG hD hlarge dual).trans
      (Nat.card_congr (matrixQuasifreeIncidenceFixedEquiv p E.toRingHom G dual)).symm
  exact (hcount false).symm.trans
    ((matrixQuasifreeIncidenceCount_eq_dual hp E hq' hF' G hG hD hlarge hG' hcover hconj).trans
      (hcount true))

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

/-- Polynomial evaluation preserves rational coordinates when its coefficients are fixed. -/
private theorem fixed_eval_of_fixed_coefficients {K ι : Type} [Field K]
    (F : K →+* K) {x : ι → K} (hx : F ∘ x = x) {P : MvPolynomial ι K}
    (hP : map F P = P) : F (eval x P) = eval x P := by
  have h := hom_eval₂ P (RingHom.id K) F x
  rw [RingHom.comp_id, ← Function.comp_def, hx] at h
  change F (eval x P) = eval₂ F x P at h
  rw [← eval_map, hP] at h
  exact h

/-- Each positive power of Frobenius fixes a field of the expected size. -/
theorem natCard_iterateFrobenius_fixedField {K : Type} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {j : ℕ} (hj : 0 < j) :
    Nat.card ((iterateFrobenius K p j).eqLocusField (RingHom.id K)) = p ^ j := by
  let P : Polynomial K := Polynomial.X ^ p ^ j - Polynomial.X
  have hp := (Fact.out : p.Prime)
  have hdeg : P.natDegree = p ^ j :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq K hj.ne' hp.one_lt
  have hsep : P.Separable := galois_poly_separable p _ (dvd_pow (dvd_refl p) hj.ne')
  have he : ((iterateFrobenius K p j).eqLocusField (RingHom.id K) : Set K) = P.rootSet K := by
    ext x
    rw [Polynomial.mem_rootSet_of_ne (FiniteField.X_pow_card_pow_sub_X_ne_zero K hj.ne' hp.one_lt)]
    change (iterateFrobenius K p j) x = x ↔ P.eval x = 0
    rw [show P = Polynomial.X ^ p ^ j - Polynomial.X from rfl, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    exact Iff.rfl
  change Nat.card (↥((iterateFrobenius K p j).eqLocusField (RingHom.id K) : Set K)) = _
  rw [he, Nat.card_eq_fintype_card, Polynomial.card_rootSet_eq_natDegree hsep ?_, hdeg]
  exact IsAlgClosed.splits _

/-- Noether normalization bounds the rational-point growth of an affine set from above. -/
theorem exists_natCard_affine_fixed_iterateFrobenius_le
    {K ι : Type} [Field K] [IsAlgClosed K] [Fintype ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] {S : Set (ι → K)} (hS : S.Nonempty)
    {d : ℕ} (hd : ringKrullDim (AffineCoordinateRing S) = (d : WithBot ℕ∞)) :
    ∃ B a : ℕ, 0 < a ∧ ∀ j : ℕ, 0 < j → a ∣ j →
      Nat.card {x : ι → K // x ∈ S ∧ iterateFrobenius K p j ∘ x = x} ≤
        B * (p ^ j) ^ d := by
  classical
  let I := vanishingIdeal K S
  let A := AffineCoordinateRing S
  let mk := Ideal.Quotient.mkₐ K I
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr fun h => by
    obtain ⟨x, hx⟩ := hS
    have h1 : (1 : MvPolynomial ι K) ∈ vanishingIdeal K S := by rw [h]; trivial
    exact one_ne_zero ((map_one (eval x)).symm.trans (h1 x hx))
  obtain ⟨e, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg K A
  let R := MvPolynomial (Fin e) K
  let : Algebra R A := g.toRingHom.toAlgebra
  let : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  let : Algebra.IsIntegral R A := ⟨hgi⟩
  have he : ringKrullDim A = (e : WithBot ℕ∞) := by
    rw [integral_dimension (R := R), MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp [ringKrullDim_eq_zero_of_field]
  have hed : e = d := by exact_mod_cast he.symm.trans hd
  have hpre (i : Fin e) : ∃ t, mk t = g (X i) :=
    Ideal.Quotient.mk_surjective _
  choose P hP using hpre
  have hmk : mk.comp (bind₁ P) = g := by
    ext i
    simpa only [AlgHom.comp_apply, bind₁_X_right] using hP i
  have hint (i : ι) : ∃ f : Polynomial R, f.Monic ∧ Polynomial.aeval (mk (X i)) f = 0 :=
    Algebra.IsIntegral.isIntegral (R := R) (mk (X i))
  choose Q hQ hQeval using hint
  have hroot (x : ι → K) (hx : x ∈ S) (i : ι) :
      (Q i).eval₂ (eval (fun k => eval x (P k))) (x i) = 0 := by
    let act : A →ₐ[K] K := Ideal.Quotient.liftₐ I (aeval x) (fun f hf => hf x hx)
    have hcomp' : act.comp g = aeval (fun k => eval x (P k)) := by
      rw [← hmk]
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, bind₁_X_right, aeval_X]
      rfl
    have hcomp : act.toRingHom.comp g.toRingHom = eval (fun k => eval x (P k)) :=
      congrArg AlgHom.toRingHom hcomp'
    have hf := congrArg act.toRingHom (hQeval i)
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at hf
    have hs : algebraMap R (MvPolynomial ι K ⧸ I) = g.toRingHom := rfl
    have hi : act.toRingHom (mk (X i)) = x i := by
      change aeval x (X i) = x i
      exact aeval_X _ _
    rwa [hs, hi, hcomp] at hf
  obtain ⟨a, ha, haP⟩ := exists_iterateFrobenius_fixes_polynomial_finset p (Finset.univ.image P)
  refine ⟨∏ i, (Q i).natDegree, a, ha, fun j hj haj => ?_⟩
  let F := iterateFrobenius K p j
  let E := F.eqLocusField (RingHom.id K)
  let : Finite E := finite_frobeniusFixedField F (one_lt_pow₀ (Fact.out : p.Prime).one_lt hj.ne')
    (fun x => show iterateFrobenius K p j x = x ^ (p ^ j) from iterateFrobenius_def p j x)
  let : Fintype E := Fintype.ofFinite E
  have hfix (k : Fin e) : map F (P k) = P k := by
    have h := haP (P k) (Finset.mem_image_of_mem P (Finset.mem_univ k))
    have hper (s : ι →₀ ℕ) : Function.IsPeriodicPt (frobenius K p) a ((P k).coeff s) := by
      change (frobenius K p)^[a] ((P k).coeff s) = (P k).coeff s
      rw [← coe_iterateFrobenius, ← coeff_map, h]
    ext s
    rw [coeff_map]
    change iterateFrobenius K p j ((P k).coeff s) = (P k).coeff s
    rw [coe_iterateFrobenius]
    obtain ⟨r, hr⟩ := haj
    rw [hr]
    exact (hper s).mul_const r
  let Roots (y : Fin e → E) (i : ι) :=
    ((Q i).map (eval (fun k => (y k : K)))).rootSet K
  let f (z : {x : ι → K // x ∈ S ∧ F ∘ x = x}) : Σ y : Fin e → E, ∀ i, Roots y i := by
    let y : Fin e → E := fun k => ⟨eval z.1 (P k), fixed_eval_of_fixed_coefficients F z.2.2 (hfix k)⟩
    refine ⟨y, fun i => ⟨z.1 i, ?_⟩⟩
    rw [Polynomial.mem_rootSet_of_ne ((hQ i).map _).ne_zero]
    change ((Q i).map (eval (fun k => (y k : K)))).eval (z.1 i) = 0
    rw [Polynomial.eval_map]
    exact hroot z.1 z.2.1 i
  have hf : Function.Injective f := by
    intro x y h
    have h' := congrArg (fun z : Σ a : Fin e → E, ∀ i, Roots a i => fun i => (z.2 i : K)) h
    exact Subtype.ext (funext fun i => congrFun h' i)
  have hroots (y : Fin e → E) (i : ι) : Nat.card (Roots y i) ≤ (Q i).natDegree := by
    exact (Polynomial.ncard_rootSet_le _ _).trans Polynomial.natDegree_map_le
  calc
    _ ≤ Nat.card (Σ y : Fin e → E, ∀ i, Roots y i) := Nat.card_le_card_of_injective f hf
    _ = ∑ y : Fin e → E, Nat.card (∀ i, Roots y i) := Nat.card_sigma
    _ ≤ ∑ _y : Fin e → E, ∏ i, (Q i).natDegree := Finset.sum_le_sum fun y _ => by
      rw [Nat.card_pi]
      exact Finset.prod_le_prod' fun i _ => hroots y i
    _ = _ := by
      have hEc : Fintype.card E = p ^ j :=
        Nat.card_eq_fintype_card.symm.trans (natCard_iterateFrobenius_fixedField p hj)
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, hEc, hed, Nat.mul_comm]

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial FirstOrder FirstOrder.Language FirstOrder.Ring S_mo_289073

private theorem exists_pos_period_affine_point {K ι : Type} [Field K] [Finite ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] (x : ι → K) :
    ∃ a : ℕ, 0 < a ∧ ∀ j : ℕ, a ∣ j → iterateFrobenius K p j ∘ x = x := by
  obtain ⟨a, ha, hax⟩ := exists_pos_common_period (frobenius K p) x
    (fun i => mem_periodicPts_frobenius_of_algebraic p (x i))
  refine ⟨a, ha, fun j hj => ?_⟩
  obtain ⟨r, rfl⟩ := hj
  funext i
  change iterateFrobenius K p (a * r) (x i) = x i
  rw [coe_iterateFrobenius]
  exact (hax i).mul_const r

private theorem finite_fixed_affine_points {K ι : Type} [Field K] [Finite ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] (S : Set (ι → K)) {j : ℕ} (hj : 0 < j) :
    Finite {x : ι → K // x ∈ S ∧ iterateFrobenius K p j ∘ x = x} := by
  let F := iterateFrobenius K p j
  let E := F.eqLocusField (RingHom.id K)
  let : Finite E := finite_frobeniusFixedField F (one_lt_pow₀ (Fact.out : p.Prime).one_lt hj.ne')
    (iterateFrobenius_def p j)
  exact Finite.of_injective (fun x i => (⟨x.1 i, congrFun x.2.2 i⟩ : E))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

/-- The lower estimate needed for a positive-dimensional principal open of an
irreducible affine variety over the algebraic closure of the prime field. -/
def PrimeOpenPointLowerBound (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  ∀ {n d : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K),
    P.IsPrime → f ∉ P → 0 < d → (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ P) →
    ∃ C a b : ℕ, 0 < C ∧ 0 < a ∧ ∀ j : ℕ, b ≤ j → 0 < j → a ∣ j →
      (p ^ j) ^ d ≤ C * Nat.card {x : Fin n → K //
        (x ∈ zeroLocus K P ∧ eval x f ≠ 0) ∧ iterateFrobenius K p j ∘ x = x}

private theorem exists_natCard_affine_fixed_iterateFrobenius_ge_of_primeOpen
    {K α ι : Type} [Field K] [IsAlgClosed K] [CompatibleRing K] [Finite α] [Fintype ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] (hLower : PrimeOpenPointLowerBound K p)
    (φ : Language.ring.Formula (α ⊕ ι)) (v : α → K) {S : Set (ι → K)}
    (hS : ∀ x, φ.Realize (Sum.elim v x) ↔ x ∈ S)
    {d : ℕ} (hd : (d : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing S)) :
    ∃ C a b : ℕ, 0 < C ∧ 0 < a ∧ ∀ j : ℕ, b ≤ j → 0 < j → a ∣ j →
      (p ^ j) ^ d ≤ C * Nat.card {x : ι → K // x ∈ S ∧ iterateFrobenius K p j ∘ x = x} := by
  classical
  by_cases h0 : d = 0
  · subst d
    have hn : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, affineCoordinateRing_dim_empty] at hd
      exact (not_le_of_gt (WithBot.bot_lt_coe _) hd)
    obtain ⟨x, hx⟩ := hn
    obtain ⟨a, ha, hax⟩ := exists_pos_period_affine_point p x
    refine ⟨1, a, 0, by decide, ha, fun j _ hj haj => ?_⟩
    let : Finite {y : ι → K // y ∈ S ∧ iterateFrobenius K p j ∘ y = y} :=
      finite_fixed_affine_points p S hj
    let : Nonempty {y : ι → K // y ∈ S ∧ iterateFrobenius K p j ∘ y = y} :=
      ⟨⟨x, hx, hax j haj⟩⟩
    have hpos := Nat.card_pos (α := {y : ι → K // y ∈ S ∧ iterateFrobenius K p j ∘ y = y})
    rw [pow_zero, one_mul]
    omega
  let e := Fintype.equivFin ι
  let T := (fun x : ι → K => x ∘ e.symm) '' S
  let ψ := φ.relabel (Sum.map id e)
  have hψ (y : Fin (Fintype.card ι) → K) : ψ.Realize (Sum.elim v y) ↔ y ∈ T := by
    have he : Sum.elim v y ∘ Sum.map id e = Sum.elim v (y ∘ e) := by
      funext i
      cases i <;> rfl
    rw [Formula.realize_relabel, he, hS]
    constructor
    · intro hy
      exact ⟨y ∘ e, hy, funext fun i => congrArg y (e.apply_symm_apply i)⟩
    · rintro ⟨x, hx, rfl⟩
      have h : (x ∘ e.symm) ∘ e = x := funext fun i => congrArg x (e.symm_apply_apply i)
      rwa [h]
  have hT : {y | ψ.Realize (Sum.elim v y)} = T := Set.ext hψ
  have hdT : (d : WithBot ℕ∞) ≤ zariskiDim {y | ψ.Realize (Sum.elim v y)} := by
    rw [hT]
    change _ ≤ ringKrullDim (AffineCoordinateRing T)
    rwa [affineCoordinateRing_dim_reindex S e.symm]
  obtain ⟨P, f, hP, hf, hdP, hsub⟩ := exists_prime_open_subset_definable ψ v hdT
  obtain ⟨C, a, b, hC, ha, hbound⟩ := hLower P f hP hf (Nat.pos_of_ne_zero h0) hdP
  refine ⟨C, a, b, hC, ha, fun j hbj hj haj => (hbound j hbj hj haj).trans ?_⟩
  let F := iterateFrobenius K p j
  let J := {x : Fin (Fintype.card ι) → K // (x ∈ zeroLocus K P ∧ eval x f ≠ 0) ∧ F ∘ x = x}
  let L := {x : ι → K // x ∈ S ∧ F ∘ x = x}
  let : Finite L := finite_fixed_affine_points p S hj
  let g (x : J) : L := ⟨x.1 ∘ e, (hS _).mp (by
    have h := hsub x.1 x.2.1.1 x.2.1.2
    have he : Sum.elim v x.1 ∘ Sum.map id e = Sum.elim v (x.1 ∘ e) := by
      funext i
      cases i <;> rfl
    rwa [Formula.realize_relabel, he] at h), congrArg (· ∘ e) x.2.2⟩
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    funext i
    have hxy := congrFun (congrArg Subtype.val h) (e.symm i)
    change x.1 (e (e.symm i)) = y.1 (e (e.symm i)) at hxy
    rwa [e.apply_symm_apply] at hxy
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective g hg)

/-- Equal rational point counts determine the dimensions of two ring-definable
sets once the point lower bound for irreducible principal opens is available. -/
theorem affineCoordinateRing_dim_eq_of_fixed_iterateFrobenius_eq
    {K ι : Type} [Field K] [IsAlgClosed K] [CompatibleRing K] [Fintype ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] (hLower : PrimeOpenPointLowerBound K p)
    (S : Bool → Set (ι → K))
    (hS : ∀ u, ∃ (α : Type) (_ : Finite α) (φ : Language.ring.Formula (α ⊕ ι)) (v : α → K),
      ∀ x, φ.Realize (Sum.elim v x) ↔ x ∈ S u)
    {m : ℕ} (hm : 0 < m)
    (hcount : ∀ j : ℕ, 0 < j → m ∣ j →
      Nat.card {x : ι → K // x ∈ S false ∧ iterateFrobenius K p j ∘ x = x} =
      Nat.card {x : ι → K // x ∈ S true ∧ iterateFrobenius K p j ∘ x = x}) :
    ringKrullDim (AffineCoordinateRing (S false)) = ringKrullDim (AffineCoordinateRing (S true)) := by
  have hle (u : Bool) :
      ringKrullDim (AffineCoordinateRing (S u)) ≤ ringKrullDim (AffineCoordinateRing (S (!u))) := by
    have heq (j : ℕ) (hj : 0 < j) (hmj : m ∣ j) :
        Nat.card {x : ι → K // x ∈ S u ∧ iterateFrobenius K p j ∘ x = x} =
        Nat.card {x : ι → K // x ∈ S (!u) ∧ iterateFrobenius K p j ∘ x = x} := by
      cases u
      · exact hcount j hj hmj
      · exact (hcount j hj hmj).symm
    rcases (S u).eq_empty_or_nonempty with hE | hN
    · rw [hE, affineCoordinateRing_dim_empty]
      exact bot_le
    obtain ⟨x, hx⟩ := hN
    have hN : (S u).Nonempty := ⟨x, hx⟩
    obtain ⟨r, hr, hrx⟩ := exists_pos_period_affine_point p x
    have hN' : (S (!u)).Nonempty := by
      let j := m * r
      have hj : 0 < j := Nat.mul_pos hm hr
      let A := {x : ι → K // x ∈ S u ∧ iterateFrobenius K p j ∘ x = x}
      let : Finite A := finite_fixed_affine_points p (S u) hj
      let : Nonempty A := ⟨⟨x, hx, hrx j (dvd_mul_left r m)⟩⟩
      have hpos := Nat.card_pos (α := A)
      change 0 < Nat.card {x : ι → K // x ∈ S u ∧ iterateFrobenius K p j ∘ x = x} at hpos
      rw [heq j hj (dvd_mul_right m r)] at hpos
      obtain ⟨⟨y, hy, _⟩⟩ := (Nat.card_pos_iff.mp hpos).1
      exact ⟨y, hy⟩
    obtain ⟨d, hd⟩ := exists_affineCoordinateRing_dim_eq_nat hN
    obtain ⟨e, he⟩ := exists_affineCoordinateRing_dim_eq_nat hN'
    rw [hd, he]
    by_contra! h
    have hde : e + 1 ≤ d := by
      have h' : e < d := by exact_mod_cast h
      exact h'
    obtain ⟨α, hα, φ, v, hφ⟩ := hS u
    let : Finite α := hα
    obtain ⟨C, a, b, _, ha, hlo⟩ := exists_natCard_affine_fixed_iterateFrobenius_ge_of_primeOpen
      p hLower φ v hφ (d := e + 1) (hd ▸ (by exact_mod_cast hde))
    obtain ⟨B, a', ha', hup⟩ := exists_natCard_affine_fixed_iterateFrobenius_le p hN' he
    let j := m * a * a' * (b + C * B + 1)
    have hj : 0 < j := by dsimp only [j]; positivity
    have hlarge : b + C * B + 1 ≤ j := Nat.le_mul_of_pos_left _ (by positivity)
    have hmj : m ∣ j := (dvd_mul_right m a).trans ((dvd_mul_right _ a').trans (dvd_mul_right _ _))
    have haj : a ∣ j := (dvd_mul_left a m).trans ((dvd_mul_right _ a').trans (dvd_mul_right _ _))
    have haj' : a' ∣ j := (dvd_mul_left a' (m * a)).trans (dvd_mul_right _ _)
    have hh := hlo j (by omega) hj haj
    rw [heq j hj hmj] at hh
    have hineq := hh.trans (Nat.mul_le_mul_left C (hup j hj haj'))
    have hc : p ^ j ≤ C * B := by
      rw [pow_succ, ← mul_assoc, mul_comm ((p ^ j) ^ e)] at hineq
      exact Nat.le_of_mul_le_mul_right hineq (pow_pos (pow_pos (Fact.out : p.Prime).pos j) e)
    have hp : j < p ^ j := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    omega
  exact le_antisymm (hle false) (hle true)

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open S_mo_289073 FirstOrder FirstOrder.Language FirstOrder.Ring

/-- The positive-characteristic modality comparison follows from the lower
point estimate for irreducible affine principal opens. -/
theorem largePrime_modality_of_primeOpenPointLowerBound
    (hLower : ∀ p : Nat.Primes, letI : Fact p.1.Prime := ⟨p.2⟩
      PrimeOpenPointLowerBound (AlgebraicClosure (ZMod p.1)) p.1)
    (n m D : ℕ) :
    ∃ B, ∀ p : Nat.Primes, B < p.1 →
      letI : Fact p.1.Prime := ⟨p.2⟩
      let K := AlgebraicClosure (ZMod p.1)
      ∀ G : Subgroup (KacMatrixGroup K n), HasEquationsOfDegree G D →
        (ModalityAtLeast G stdAct m ↔ ModalityAtLeast G dualAct m) := by
  let E := max D 1
  refine ⟨(E + 1) * n, fun p hp => ?_⟩
  let : Fact p.1.Prime := ⟨p.2⟩
  let K := AlgebraicClosure (ZMod p.1)
  dsimp only
  intro G hG
  let := compatibleRingOfRing K
  have hE : HasEquationsOfDegree G E := by
    obtain ⟨P, hP, hG⟩ := hG
    exact ⟨P, fun f hf => (hP f hf).trans (le_max_left _ _), hG⟩
  have hE1 : 1 ≤ E := le_max_right _ _
  have hnp : n ≤ p.1 := (Nat.le_mul_of_pos_left _ (by positivity : 0 < E + 1)).trans hp.le
  have hfin (g : KacMatrixGroup K n) : IsOfFinOrder g :=
    matrix_isOfFinOrder_of_finite_base (F := ZMod p.1) g
  obtain ⟨hcover, hconj⟩ := matrixSemisimpleContainment_and_maximalToriConjugate p.2 hnp hfin G
  obtain ⟨r, hr, hM⟩ := exists_iterateFrobenius_preserves_matrix_group p.1 hE
  let F := iterateFrobeniusEquiv K p.1 r
  let M := matrixEntryAut F (n := n)
  have hMF (g : KacMatrixGroup K n) : M g ∈ G ↔ g ∈ G := hM g
  have hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G := by
    apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact (hMF g).mpr hg
    · intro g hg
      exact ⟨M.symm g, (hMF (M.symm g)).mp (by rwa [M.apply_symm_apply]), M.apply_symm_apply g⟩
  let S := matrixQuasifreeIncidenceLocus p.1 G
  have hdim : ringKrullDim (AffineCoordinateRing (S false)) = ringKrullDim (AffineCoordinateRing (S true)) := by
    apply affineCoordinateRing_dim_eq_of_fixed_iterateFrobenius_eq p.1 (hLower p) S
      (exists_quasifree_incidence_formula G hE hE1) hr
    intro j hj hjr
    obtain ⟨a, rfl⟩ := hjr
    have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hj
    have hF : (F ^ a).toRingHom = iterateFrobenius K p.1 (r * a) := by
      change ((iterateFrobeniusEquiv K p.1 r) ^ a).toRingHom = _
      rw [iterateFrobeniusEquiv_eq_pow, ← pow_mul, ← iterateFrobeniusEquiv_eq_pow]
      rfl
    have hc := natCard_matrixQuasifreeIncidenceLocus_fixed_pow_eq_dual p.2 F
      (one_lt_pow₀ p.2.one_lt hr.ne') (iterateFrobeniusEquiv_def K p.1 r)
      G hE hE1 hp hGF hcover hconj a ha
    rwa [hF] at hc
  obtain ⟨g, hg⟩ := exists_affineCoordinateRing_dim_eq_nat
    (show (matrixPairLocus G).Nonempty from ⟨_, 1, rfl⟩)
  change ModalityAtLeast G (coordinateAction false) m ↔ ModalityAtLeast G (coordinateAction true) m
  rw [modalityAtLeast_iff_dim_quasifree_incidence p.2 G hE hE1 hp hcover hfin false g m hg,
    modalityAtLeast_iff_dim_quasifree_incidence p.2 G hE hE1 hp hcover hfin true g m hg]
  rw [hdim]

/-- Both characteristic-zero conclusions follow from the affine point lower bound. -/
theorem kac_comparison_of_primeOpenPointLowerBound
    (hLower : ∀ p : Nat.Primes, letI : Fact p.1.Prime := ⟨p.2⟩
      PrimeOpenPointLowerBound (AlgebraicClosure (ZMod p.1)) p.1)
    (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ)
    (G : Subgroup (KacMatrixGroup K n)) (hG : IsAlgebraicSubgroup K n G) :
    Cardinal.mk (quasifreeOrbits G stdAct) = Cardinal.mk (quasifreeOrbits G dualAct) ∧
      ∀ m, ModalityAtLeast G stdAct m ↔ ModalityAtLeast G dualAct m :=
  kac_comparison_of_large_prime_comparisons largePrime_finite_geometric_quasifreeOrbit_count_iff
    (largePrime_modality_of_primeOpenPointLowerBound hLower) K n G hG

end OMA.KacQuasifree

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/LangWeilHypersurface/UltraproductZeroLocus.lean#L503
noncomputable section
namespace MvPolynomial
open Filter
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin
universe u

noncomputable def rationalSubst {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {m : ℕ} (f : MvPolynomial (Fin m) R) (a : Fin m → S) (b : S) : S :=
  ∑ e ∈ f.support,
    algebraMap R S (f.coeff e) * b ^ (f.totalDegree - e.sum fun _ n ↦ n) *
      ∏ i : Fin m, a i ^ e i

end MvPolynomial
end

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/LangWeilHypersurface/UltraproductZeroLocus.lean#L510
noncomputable section
namespace MvPolynomial
open Filter
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin
universe u

theorem aeval_rationalSubst {K L : Type*} [Field K] [Field L] [Algebra K L] {σ : Type*}
    {m : ℕ} (f : MvPolynomial (Fin m) K) (a : Fin m → MvPolynomial σ K) (b : MvPolynomial σ K)
    (v : σ → L) (hb : aeval v b ≠ 0) :
    aeval v (rationalSubst f a b) =
      (aeval v b) ^ f.totalDegree * aeval (fun i ↦ aeval v (a i) / aeval v b) f := by
  rw [rationalSubst, map_sum,
    show aeval (fun i ↦ aeval v (a i) / aeval v b) f =
      ∑ e ∈ f.support, algebraMap K L (f.coeff e) *
        ∏ i : Fin m, (aeval v (a i) / aeval v b) ^ e i by rw [aeval_def, eval₂_eq']]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : e.sum (fun _ n ↦ n) ≤ f.totalDegree := le_totalDegree he
  simp only [map_mul, map_pow, map_prod, algebraMap_eq, aeval_C]
  have hdiv : (∏ i : Fin m, (aeval v (a i) / aeval v b) ^ e i) =
      (∏ i : Fin m, aeval v (a i) ^ e i) / (aeval v b) ^ (e.sum fun _ n ↦ n) := by
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  have hpow : (aeval v b) ^ f.totalDegree =
      (aeval v b) ^ (f.totalDegree - e.sum fun _ n ↦ n) * (aeval v b) ^ (e.sum fun _ n ↦ n) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hbe : (aeval v b) ^ (e.sum fun _ n ↦ n) ≠ 0 := pow_ne_zero _ hb
  rw [hdiv, hpow]; field_simp [hbe]

end MvPolynomial
end

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/LangWeilHypersurface/UltraproductZeroLocus.lean#L708
noncomputable section
namespace MvPolynomial
open Filter
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin
universe u

private lemma aeval_quotient_X {K : Type*} [Field K] {m : ℕ}
    (𝔭 : Ideal (MvPolynomial (Fin m) K)) (f : MvPolynomial (Fin m) K) :
    aeval (fun i ↦ algebraMap (MvPolynomial (Fin m) K ⧸ 𝔭)
      (FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (X i))) f =
      algebraMap (MvPolynomial (Fin m) K ⧸ 𝔭)
        (FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, show C c = algebraMap K _ c from rfl, Ideal.Quotient.mk_algebraMap,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m) K ⧸ 𝔭) _]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

end MvPolynomial
end

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/LangWeilHypersurface/UltraproductZeroLocus.lean#L723
noncomputable section
namespace MvPolynomial
open Filter
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin
universe u

private lemma exists_hypersurface_forward_map {K : Type} [Field K] [IsAlgClosed K]
    {m : ℕ} {𝔭 : Ideal (MvPolynomial (Fin m) K)} [𝔭.IsPrime]
    {s : ℕ}
    (htr : Algebra.trdeg K (FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭)) = (s : Cardinal)) :
    ∃ (tf : Fin s → FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭))
      (y : FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭))
      (H : MvPolynomial (Option (Fin s)) K)
      (a : Fin m → MvPolynomial (Option (Fin s)) K)
      (b : MvPolynomial (Fin s) K),
      Irreducible H ∧
      aeval (Option.elim' y tf) (rename Option.some b) ≠ 0 ∧
      (∀ f : MvPolynomial (Option (Fin s)) K, aeval (Option.elim' y tf) f = 0 ↔ H ∣ f) ∧
      (∀ i : Fin m, aeval (Option.elim' y tf) (a i) /
        aeval (Option.elim' y tf) (rename Option.some b) =
        algebraMap (MvPolynomial (Fin m) K ⧸ 𝔭) _ (Ideal.Quotient.mk 𝔭 (X i))) := by
  classical
  let A := MvPolynomial (Fin m) K ⧸ 𝔭
  let L := FractionRing A
  have : Algebra.EssFiniteType K A := inferInstance
  have : Algebra.EssFiniteType A L :=
    Algebra.EssFiniteType.of_isLocalization (S := L) (nonZeroDivisors A)
  have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.comp K A L
  obtain ⟨t, ht_tb, ht_sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K L
  have hcard : t.card = s := by
    have h := ht_tb.cardinalMk_eq_trdeg.trans htr
    rw [Cardinal.mk_fintype, Fintype.card_coe] at h
    exact_mod_cast h
  let xL : Fin m → L := fun i ↦ algebraMap A L (Ideal.Quotient.mk 𝔭 (X i))
  let e_t : t ≃ Fin s := t.equivFin.trans (finCongr hcard)
  let tf : Fin s → L := fun l ↦ (e_t.symm l : L)
  have hrange_tf : Set.range tf = (t : Set L) := by
    ext x; simp only [Set.mem_range, tf, Finset.mem_coe]
    exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ (e_t.symm l).2, fun hx ↦ ⟨e_t ⟨x, hx⟩, by simp⟩⟩
  have htf_indep : AlgebraicIndependent K tf := ht_tb.1.comp e_t.symm e_t.symm.injective
  let Rring := Algebra.adjoin K (Set.range tf)
  let Efield := IntermediateField.adjoin K (Set.range tf)
  have hE_eq_t : Efield = IntermediateField.adjoin K (t : Set L) := by simp only [Efield, hrange_tf]
  have : Algebra.IsAlgebraic Efield L := by
    have h1 := ht_tb.isAlgebraic_field
    rwa [show Set.range ((↑) : t → L) = Set.range tf by
      rw [hrange_tf]; exact Subtype.range_coe_subtype] at h1
  have : Algebra.EssFiniteType Efield L := Algebra.EssFiniteType.of_comp K Efield L
  have : Module.Finite Efield L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.IsSeparable Efield L := by rwa [hE_eq_t]
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element Efield L
  have : IsIntegrallyClosed Rring := IsIntegrallyClosed.of_equiv htf_indep.aevalEquiv.toRingEquiv
  have : IsFractionRing Rring Efield := inferInstance
  obtain ⟨⟨m₀, hm₀⟩, hy_int⟩ :=
    (Algebra.IsIntegral.isIntegral (R := Efield) α).exists_multiple_integral_of_isLocalization
      (nonZeroDivisors Rring) α
  set y : L := (⟨m₀, hm₀⟩ : nonZeroDivisors Rring) • α
  have hm₀_ne : (m₀ : L) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hm₀ (Subtype.ext h0)
  have hy_top : IntermediateField.adjoin Efield {y} = ⊤ := by
    rw [eq_top_iff, ← hα_top, IntermediateField.adjoin_le_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz
    have hm₀_E : (m₀ : L) ∈ Efield := IntermediateField.algebra_adjoin_le_adjoin K _ m₀.2
    have hz_eq : z = (algebraMap Efield L ⟨m₀.1, hm₀_E⟩)⁻¹ * y := by
      rw [hz]; change α = (m₀.1)⁻¹ * (m₀.1 * α); rw [inv_mul_cancel_left₀ hm₀_ne]
    rw [hz_eq]
    exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton y))
  let eqR : MvPolynomial (Fin s) K ≃ₐ[K] Rring := htf_indep.aevalEquiv
  let pR : Polynomial Rring := minpoly Rring y
  have hpR_irr : Irreducible pR := minpoly.irreducible hy_int
  let H_poly : Polynomial (MvPolynomial (Fin s) K) := pR.map eqR.symm.toRingHom
  let H : MvPolynomial (Option (Fin s)) K := (optionEquivLeft K (Fin s)).symm H_poly
  have hH_opt : optionEquivLeft K (Fin s) H = H_poly :=
    (optionEquivLeft K (Fin s)).apply_symm_apply _
  have hH_irr : Irreducible (optionEquivLeft K (Fin s) H) := by
    rw [hH_opt]
    exact (MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv eqR.symm).toMulEquiv).mpr hpR_irr
  let vL : Option (Fin s) → L := Option.elim' y tf
  have haeval_eq : ∀ f : MvPolynomial (Option (Fin s)) K,
      aeval vL f =
        Polynomial.aeval y ((optionEquivLeft K (Fin s) f).map eqR.toRingHom) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c =>
      simp only [aeval_C, optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C]
      change algebraMap K L c = algebraMap Rring L (eqR (C c))
      rw [show C c = algebraMap K _ c from rfl, AlgEquiv.commutes,
        ← IsScalarTower.algebraMap_apply K Rring L]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      cases i with
      | none => simp [map_mul, hp, optionEquivLeft_X_none, vL]
      | some l =>
        simp only [map_mul, hp, optionEquivLeft_X_some, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.aeval_C, aeval_X, vL, Option.elim'_some]
        congr 1; have h := htf_indep.algebraMap_aevalEquiv (X l); rw [aeval_X] at h; exact h.symm
  have hcomp_LR : eqR.symm.toRingHom.comp eqR.toRingHom = RingHom.id (MvPolynomial (Fin s) K) :=
    RingHom.ext fun z ↦ eqR.symm_apply_apply z
  have hcomp_RL : eqR.toRingHom.comp eqR.symm.toRingHom = RingHom.id Rring :=
    RingHom.ext fun z ↦ eqR.apply_symm_apply z
  have hdvd_iff : ∀ f : MvPolynomial (Option (Fin s)) K, aeval vL f = 0 ↔ H ∣ f := fun f ↦ by
    rw [haeval_eq f, minpoly.isIntegrallyClosed_dvd_iff hy_int]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨(optionEquivLeft K (Fin s)).symm (q.map eqR.symm.toRingHom), ?_⟩
      apply (optionEquivLeft K (Fin s)).injective
      rw [map_mul, hH_opt, (optionEquivLeft K (Fin s)).apply_symm_apply, ← Polynomial.map_mul,
        ← hq, Polynomial.map_map, hcomp_LR, Polynomial.map_id]
    · rintro ⟨q, rfl⟩
      refine ⟨(optionEquivLeft K (Fin s) q).map eqR.toRingHom, ?_⟩
      rw [map_mul, hH_opt, Polynomial.map_mul, Polynomial.map_map, hcomp_RL, Polynomial.map_id]
  have hH_irreducible : Irreducible H :=
    (MulEquiv.irreducible_iff (optionEquivLeft K (Fin s)).toMulEquiv).mp hH_irr
  have hren_vL : ∀ p : MvPolynomial (Fin s) K, aeval vL (rename Option.some p) = aeval tf p :=
    fun p ↦ by rw [aeval_rename]; rfl
  have hclear_i : ∀ i : Fin m, ∃ (ai : MvPolynomial (Option (Fin s)) K)
      (bi : MvPolynomial (Fin s) K), bi ≠ 0 ∧ aeval vL ai = aeval tf bi * xL i := fun i ↦ by
    have hmem : xL i ∈ Algebra.adjoin Efield ({y} : Set L) := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z), hy_top]; trivial
    obtain ⟨gE, hgE⟩ := (Algebra.adjoin_singleton_eq_range_aeval Efield y).symm ▸ hmem
    let gR := IsLocalization.integerNormalization (nonZeroDivisors Rring) gE
    obtain ⟨bR, hbR, hbRmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors Rring) gE
    have hbR_ne := nonZeroDivisors.ne_zero hbR
    have hgR : Polynomial.C (algebraMap Rring Efield bR) * gE = gR.map (algebraMap Rring Efield) := by
      rw [← Polynomial.smul_eq_C_mul, algebraMap_smul]
      exact hbRmap.symm
    let bi : MvPolynomial (Fin s) K := eqR.symm bR
    let ai : MvPolynomial (Option (Fin s)) K :=
      (optionEquivLeft K (Fin s)).symm (gR.map eqR.symm.toRingHom)
    refine ⟨ai, bi, fun h0 ↦ hbR_ne (eqR.symm.injective (by simpa [bi] using h0)), ?_⟩
    rw [haeval_eq ai, (optionEquivLeft K (Fin s)).apply_symm_apply, Polynomial.map_map,
      hcomp_RL, Polynomial.map_id, ← Polynomial.aeval_map_algebraMap Efield y gR, ← hgR,
      map_mul, Polynomial.aeval_C, show Polynomial.aeval y gE = xL i from hgE,
      ← IsScalarTower.algebraMap_apply Rring Efield L]
    congr 1; simpa [bi, eqR] using htf_indep.algebraMap_aevalEquiv bi
  choose a0 b0 hb0_ne ha0_eq using hclear_i
  let b : MvPolynomial (Fin s) K := ∏ i : Fin m, b0 i
  have hb_ne : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb0_ne i
  let a : Fin m → MvPolynomial (Option (Fin s)) K := fun i ↦
    a0 i * rename Option.some (∏ j ∈ Finset.univ.erase i, b0 j)
  have hb_vL_ne : aeval vL (rename Option.some b) ≠ 0 := by
    rw [hren_vL]
    exact fun h0 ↦
      hb_ne ((algebraicIndependent_iff_injective_aeval.mp htf_indep) (by simpa using h0))
  have ha_div_b : ∀ i : Fin m, aeval vL (a i) / aeval vL (rename Option.some b) = xL i := fun i ↦ by
    rw [div_eq_iff hb_vL_ne]
    have hsplit : b = b0 i * ∏ j ∈ Finset.univ.erase i, b0 j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    simp only [a, map_mul, hren_vL, hsplit, ha0_eq i]; ring
  exact ⟨tf, y, H, a, b, hH_irreducible, hb_vL_ne, hdvd_iff, ha_div_b⟩

end MvPolynomial
end

namespace OMA.KacQuasifree

open MvPolynomial

/-- Every affine prime principal open contains the image of a principal open of
an irreducible hypersurface of the same dimension, via an injective rational map. -/
theorem exists_hypersurface_chart_of_prime_open
    {K : Type} [Field K] [IsAlgClosed K] {n s : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (f : MvPolynomial (Fin n) K) (hf : f ∉ I)
    (hs : Algebra.trdeg K (FractionRing (MvPolynomial (Fin n) K ⧸ I)) = (s : Cardinal)) :
    ∃ (H r : MvPolynomial (Option (Fin s)) K)
      (a : Fin n → MvPolynomial (Option (Fin s)) K) (b : MvPolynomial (Fin s) K),
      Irreducible H ∧ r ∉ Ideal.span {H} ∧
      (∀ z, eval z H = 0 → eval z r ≠ 0 →
        eval (z ∘ Option.some) b ≠ 0 ∧
        (fun i => eval z (a i) / eval (z ∘ Option.some) b) ∈ zeroLocus K I ∧
        eval (fun i => eval z (a i) / eval (z ∘ Option.some) b) f ≠ 0) ∧
      Set.InjOn (fun (z : Option (Fin s) → K) (i : Fin n) =>
        eval z (a i) / eval (z ∘ Option.some) b) {z | eval z H = 0 ∧ eval z r ≠ 0} := by
  classical
  let A := MvPolynomial (Fin n) K ⧸ I
  let L := FractionRing A
  obtain ⟨t, y, H, a, b, hH, hbl, hker, hparams⟩ :=
    exists_hypersurface_forward_map (𝔭 := I) hs
  let zL : Option (Fin s) → L := Option.elim' y t
  let xL (i : Fin n) : L := algebraMap A L (Ideal.Quotient.mk I (X i))
  let b' := rename Option.some b
  let sub (u : MvPolynomial (Fin n) K) := rationalSubst u a b'
  have hsub (u : MvPolynomial (Fin n) K) :
      aeval zL (sub u) = aeval zL b' ^ u.totalDegree * aeval xL u := by
    rw [aeval_rationalSubst u a b' zL hbl]
    simp only [show (fun i => aeval zL (a i) / aeval zL b') = xL from funext hparams]
  have hne (u : MvPolynomial (Fin n) K) (hu : u ∉ I) : aeval zL (sub u) ≠ 0 := by
    rw [hsub, aeval_quotient_X I]
    refine mul_ne_zero (pow_ne_zero _ hbl) (fun h => hu (Ideal.Quotient.eq_zero_iff_mem.mp ?_))
    exact IsFractionRing.injective A L (h.trans (map_zero _).symm)
  have hfrac (j : Option (Fin s)) :
      ∃ c d : MvPolynomial (Fin n) K, d ∉ I ∧ aeval xL c = zL j * aeval xL d := by
    obtain ⟨⟨num, ⟨den, hden⟩⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) (zL j)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective num
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective den
    refine ⟨c, d, fun hmem => nonZeroDivisors.ne_zero hden (hd ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hmem), ?_⟩
    rw [aeval_quotient_X I, aeval_quotient_X I, hd, h]
  choose c d hd hc using hfrac
  let r := b' * sub f * ∏ j, sub (d j)
  have hr : r ∉ Ideal.span {H} := by
    intro h
    have hz := (hker r).mpr (Ideal.mem_span_singleton.mp h)
    rw [show r = b' * sub f * ∏ j, sub (d j) from rfl, map_mul, map_mul, map_prod] at hz
    exact (mul_ne_zero (mul_ne_zero hbl (hne f hf))
      (Finset.prod_ne_zero_iff.mpr fun j _ => hne (d j) (hd j))) hz
  let F (z : Option (Fin s) → K) (i : Fin n) := eval z (a i) / eval (z ∘ Option.some) b
  have hsub_zero (z : Option (Fin s) → K) (hz : eval z H = 0)
      (u : MvPolynomial (Option (Fin s)) K) (hu : aeval zL u = 0) : eval z u = 0 := by
    obtain ⟨v, rfl⟩ := (hker u).mp hu
    rw [map_mul, hz, zero_mul]
  have hr_parts (z : Option (Fin s) → K) (hz : eval z r ≠ 0) :
      eval z b' ≠ 0 ∧ eval z (sub f) ≠ 0 ∧ ∀ j, eval z (sub (d j)) ≠ 0 := by
    change eval z (b' * sub f * ∏ j, sub (d j)) ≠ 0 at hz
    simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have hsub_eval (z : Option (Fin s) → K) (hz : eval z b' ≠ 0) (u : MvPolynomial (Fin n) K) :
      eval z (sub u) = eval z b' ^ u.totalDegree * eval (F z) u := by
    have h := aeval_rationalSubst u a b' z hz
    simp only [aeval_eq_eval, b', eval_rename, F] at h ⊢
    exact h
  have hinv (z : Option (Fin s) → K) (hH : eval z H = 0) (hr : eval z r ≠ 0) (j : Option (Fin s)) :
      z j = eval (F z) (c j) / eval (F z) (d j) := by
    obtain ⟨hbz, _, hdz⟩ := hr_parts z hr
    have hd' : eval (F z) (d j) ≠ 0 := right_ne_zero_of_mul (hsub_eval z hbz (d j) ▸ hdz j)
    let u := b' ^ (d j).totalDegree * sub (c j) - X j * b' ^ (c j).totalDegree * sub (d j)
    have hu : aeval zL u = 0 := by
      simp only [u, map_sub, map_mul, map_pow, aeval_X, hsub, hc j]
      ring
    have hz := hsub_zero z hH u hu
    have hb' : (eval z b') ^ ((d j).totalDegree + (c j).totalDegree) ≠ 0 := pow_ne_zero _ hbz
    simp only [u, map_sub, map_mul, map_pow, eval_X, hsub_eval z hbz] at hz
    apply (eq_div_iff hd').mpr
    apply mul_left_cancel₀ hb'
    rw [pow_add]
    linear_combination -hz
  refine ⟨H, r, a, b, hH, hr, ?_, ?_⟩
  · intro z hz hzr
    obtain ⟨hbz, hfz, _⟩ := hr_parts z hzr
    refine ⟨by simpa only [b', eval_rename] using hbz, ?_, ?_⟩
    · intro u hu
      have hu' : aeval zL (sub u) = 0 := by
        rw [hsub, aeval_quotient_X I, Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero, mul_zero]
      have hz' := hsub_zero z hz (sub u) hu'
      rw [hsub_eval z hbz] at hz'
      exact (mul_eq_zero.mp hz').resolve_left (pow_ne_zero _ hbz)
    · exact right_ne_zero_of_mul (hsub_eval z hbz f ▸ hfz)
  · intro z hz w hw h
    funext j
    rw [hinv z hz.1 hz.2, hinv w hw.1 hw.2]
    change F z = F w at h
    rw [h]

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

/-- Weak Lang–Weil for principal opens of irreducible hypersurfaces. -/
def HypersurfacePointLowerBound (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  ∀ {s : ℕ} (H R : MvPolynomial (Option (Fin s)) K), Irreducible H →
    R ∉ Ideal.span {H} → 0 < s →
    ∃ C a b : ℕ, 0 < C ∧ 0 < a ∧ ∀ j : ℕ, b ≤ j → 0 < j → a ∣ j →
      (p ^ j) ^ s ≤ C * Nat.card {z : Option (Fin s) → K //
        (eval z H = 0 ∧ eval z R ≠ 0) ∧ iterateFrobenius K p j ∘ z = z}

private theorem iterateFrobenius_map_polynomial_of_dvd
    {K ι : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {a j : ℕ} (haj : a ∣ j)
    {P : MvPolynomial ι K} (hP : map (iterateFrobenius K p a) P = P) :
    map (iterateFrobenius K p j) P = P := by
  ext e
  rw [coeff_map]
  have he := congrArg (coeff e) hP
  rw [coeff_map, coe_iterateFrobenius] at he
  rw [coe_iterateFrobenius]
  exact (show Function.IsPeriodicPt (frobenius K p) a (P.coeff e) from he).trans_dvd haj

/-- Transport points from the hypersurface principal open into the affine chart. -/
theorem primeOpenPointLowerBound_of_hypersurfacePointLowerBound
    {K : Type} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] (hLower : HypersurfacePointLowerBound K p) :
    PrimeOpenPointLowerBound K p := by
  classical
  intro n d I f hI hf hd hdI
  let : I.IsPrime := hI
  let A := MvPolynomial (Fin n) K ⧸ I
  let L := FractionRing A
  obtain ⟨s, hs, htrA⟩ := exists_dimension_eq_trdeg (K := K) (A := A)
  have hds : d ≤ s := by rw [hs] at hdI; exact_mod_cast hdI
  have htr : Algebra.trdeg K L = (s : Cardinal) := by
    let : Algebra.IsAlgebraic A L := IsFractionRing.comap_isAlgebraic_iff.mpr
      (inferInstance : Algebra.IsAlgebraic L L)
    obtain ⟨S, hS⟩ := exists_isTranscendenceBasis K A
    exact hS.algebraMap_comp (A := L) |>.cardinalMk_eq_trdeg.symm.trans
      (hS.cardinalMk_eq_trdeg.trans htrA)
  obtain ⟨H, r, a, b, hH, hr, hchart, hinj⟩ := exists_hypersurface_chart_of_prime_open I f hf htr
  obtain ⟨C, t, B, hC, ht, hlo⟩ := hLower H r hH hr (hd.trans_le hds)
  let b' := rename Option.some b
  let polys : Finset (MvPolynomial (Option (Fin s)) K) := insert b' (Finset.univ.image a)
  obtain ⟨u, hu, hfix⟩ := exists_iterateFrobenius_fixes_polynomial_finset p polys
  refine ⟨C, t * u, B, hC, Nat.mul_pos ht hu, fun j hB hj hjtu => ?_⟩
  have hjt : t ∣ j := (dvd_mul_right t u).trans hjtu
  have hju : u ∣ j := (dvd_mul_left u t).trans hjtu
  let F := iterateFrobenius K p j
  let Good := {z : Option (Fin s) → K // (eval z H = 0 ∧ eval z r ≠ 0) ∧ F ∘ z = z}
  let Target := {x : Fin n → K // (x ∈ zeroLocus K I ∧ eval x f ≠ 0) ∧ F ∘ x = x}
  let : Finite Target := finite_fixed_affine_points p _ hj
  let g (z : Good) : Target := by
    have hz := hchart z.1 z.2.1.1 z.2.1.2
    refine ⟨fun i => eval z.1 (a i) / eval (z.1 ∘ Option.some) b, hz.2, ?_⟩
    funext i
    change F (eval z.1 (a i) / eval (z.1 ∘ Option.some) b) = _
    rw [map_div₀]
    have hi := fixed_eval_of_fixed_coefficients F z.2.2 (iterateFrobenius_map_polynomial_of_dvd p hju
      (hfix (a i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i)))))
    have hb := fixed_eval_of_fixed_coefficients F z.2.2 (iterateFrobenius_map_polynomial_of_dvd p hju
      (hfix b' (Finset.mem_insert_self _ _)))
    rw [show b' = rename Option.some b from rfl, eval_rename] at hb
    rw [hi, hb]
  have hg : Nat.card Good ≤ Nat.card Target := Nat.card_le_card_of_injective g
    fun z w h => Subtype.ext (hinj z.2.1 w.2.1 (congrArg Subtype.val h))
  exact (Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos _) hds).trans
    ((hlo j hB hj hjt).trans (Nat.mul_le_mul_left _ hg))

end OMA.KacQuasifree

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-361229.R1.H2.R1.H2.lean
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
section

/-!
# Elementary plane-curve point bounds over square finite fields

The source uses Stepanov's method and Galois resolvents. The square-field
specialization uses ordinary vanishing of the auxiliary polynomial.
-/

-- Source: StacksFrontier/RingTheory/Polynomial/BivariateWeightedDegree.lean
section CurveSource01
/-!
# Weighted degree of bivariate polynomials

For `g ∈ R[X][Y]` and weights `1` on `X` and `w` on `Y`, we say `g` has *weighted degree at most
`n`* if `deg (coeff_j g) + w j ≤ n` for every `j` with `coeff_j g ≠ 0`. This filtration is closed
under sums, products, powers and derivatives, and reduction modulo a polynomial `Ψ` monic in `Y`
does not increase it when `Ψ` itself has weighted degree `w · deg_Y Ψ`.

## Main definitions

* `Polynomial.Bivariate.WeightedDegreeLE`: the predicate of having weighted degree at most `n`.
* `Polynomial.Bivariate.monomialXY`: the monomial `Xⁱ Yʲ` of `R[X][Y]`.

## Main results

* `Polynomial.Bivariate.WeightedDegreeLE.mul`: weighted degrees add under multiplication.
* `Polynomial.Bivariate.WeightedDegreeLE.modByMonic`: reduction modulo a monic `Ψ` of weighted
  degree `w · deg_Y Ψ` preserves weighted degree.
* `Polynomial.Bivariate.mem_span_monomialXY_of_natDegree_lt`: a polynomial of `Y`-degree `< m`
  all of whose coefficients have degree `≤ N` lies in the span of the `m (N + 1)` monomials
  `Xⁱ Yʲ`, `i ≤ N`, `j < m`.
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- `g` has weighted degree at most `n` for the weights `1` on `X` and `w` on `Y`. -/
def WeightedDegreeLE (w n : ℕ) (g : R[X][Y]) : Prop :=
  ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + w * j ≤ n

namespace WeightedDegreeLE

variable {w n n' : ℕ} {g h : R[X][Y]}

/-- The zero polynomial has weighted degree at most `n`. -/
theorem zero : WeightedDegreeLE w n (0 : R[X][Y]) := fun j hj => absurd (by simp) hj

/-- Weighted degree at most `n` implies weighted degree at most `n'` for `n ≤ n'`. -/
theorem mono (hg : WeightedDegreeLE w n g) (hn : n ≤ n') : WeightedDegreeLE w n' g :=
  fun j hj => (hg j hj).trans hn

/-- A sum of polynomials of weighted degree at most `n` has weighted degree at most `n`. -/
theorem add (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n h) :
    WeightedDegreeLE w n (g + h) := by
  intro j hj
  rw [coeff_add] at hj ⊢
  by_cases hgj : g.coeff j = 0
  · rw [hgj, zero_add] at hj ⊢; exact hh j hj
  by_cases hhj : h.coeff j = 0
  · rw [hhj, add_zero] at hj ⊢; exact hg j hj
  have := natDegree_add_le (g.coeff j) (h.coeff j)
  have h1 := hg j hgj
  have h2 := hh j hhj
  omega

/-- The negation of a polynomial of weighted degree at most `n` has weighted degree at most `n`. -/
theorem neg (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (-g) := by
  intro j hj
  rw [coeff_neg, natDegree_neg]
  exact hg j (by simpa using hj)

/-- A difference of polynomials of weighted degree at most `n` has weighted degree at most `n`. -/
theorem sub (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n h) :
    WeightedDegreeLE w n (g - h) := by
  rw [sub_eq_add_neg]; exact hg.add hh.neg

/-- If `deg a + w j ≤ n`, then `C a * Y ^ j` has weighted degree at most `n`. -/
theorem C_mul_X_pow {a : R[X]} {j : ℕ} (ha : a.natDegree + w * j ≤ n) :
    WeightedDegreeLE w n (C a * X ^ j) := by
  intro j' hj'
  rw [coeff_C_mul_X_pow] at hj' ⊢
  split_ifs at hj' ⊢ with h
  · subst h; exact ha
  · exact absurd rfl hj'

/-- If `deg a ≤ n`, then the constant `C a` has weighted degree at most `n`. -/
theorem C {a : R[X]} (ha : a.natDegree ≤ n) : WeightedDegreeLE w n (C a : R[X][Y]) := by
  simpa using C_mul_X_pow (w := w) (j := 0) (a := a) (by simpa using ha)

/-- A scalar multiple of a polynomial of weighted degree at most `n` has weighted degree at most
`n`. -/
theorem smul (hg : WeightedDegreeLE w n g) (c : R) : WeightedDegreeLE w n (c • g) := by
  intro j hj
  rw [coeff_smul] at hj ⊢
  exact (Nat.add_le_add_right (natDegree_smul_le c _) _).trans (hg j fun h => by simp [h] at hj)

/-- A finite sum of polynomials of weighted degree at most `n` has weighted degree at most `n`. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → R[X][Y]}
    (hf : ∀ i ∈ s, WeightedDegreeLE w n (f i)) : WeightedDegreeLE w n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- If `g` and `h` have weighted degrees at most `n` and `n'`, then `g * h` has weighted degree at
most `n + n'`. -/
theorem mul (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n' h) :
    WeightedDegreeLE w (n + n') (g * h) := by
  intro j hj
  rw [coeff_mul] at hj ⊢
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal j, g.coeff x.1 * h.coeff x.2 ≠ 0 →
      (g.coeff x.1 * h.coeff x.2).natDegree + w * j ≤ n + n' := by
    intro x hx hne
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h1 := hg x.1 (left_ne_zero_of_mul hne)
    have h2 := hh x.2 (right_ne_zero_of_mul hne)
    have : w * j = w * x.1 + w * x.2 := by rw [← mul_add, hx']
    have := natDegree_mul_le (p := g.coeff x.1) (q := h.coeff x.2)
    omega
  obtain ⟨x₀, hx₀, hne₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have := key x₀ hx₀ hne₀
  refine (Nat.add_le_add_right (natDegree_sum_le_of_forall_le _ _ (n := n + n' - w * j)
    fun x hx => ?_) _).trans (by omega)
  by_cases hne : g.coeff x.1 * h.coeff x.2 = 0
  · simp [hne]
  have := key x hx hne
  omega

/-- The polynomial `1` has weighted degree at most `n`. -/
theorem one : WeightedDegreeLE w n (1 : R[X][Y]) := by
  simpa using C (w := w) (n := n) (a := (1 : R[X])) (by simp)

/-- If `g` has weighted degree at most `n`, then `g ^ k` has weighted degree at most `k * n`. -/
theorem pow (hg : WeightedDegreeLE w n g) (k : ℕ) : WeightedDegreeLE w (k * n) (g ^ k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg

/-- The `Y`-derivative of a polynomial of weighted degree at most `n` has weighted degree at most
`n`. -/
theorem derivative (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (derivative g) := by
  intro j hj
  rw [coeff_derivative] at hj ⊢
  have hgj : g.coeff (j + 1) ≠ 0 := fun h => by simp [h] at hj
  have := hg (j + 1) hgj
  have h2 := natDegree_mul_le (p := g.coeff (j + 1)) (q := ((j : R[X]) + 1))
  have h3 : ((j : R[X]) + 1).natDegree = 0 := by
    rw [show ((j : R[X]) + 1) = ((j + 1 : ℕ) : R[X]) by push_cast; ring, natDegree_natCast]
  have : w * j ≤ w * (j + 1) := Nat.mul_le_mul_left _ (Nat.le_succ j)
  omega

/-- Every `Y`-coefficient of a polynomial of weighted degree at most `n` has degree at most `n`. -/
theorem coeff_natDegree_le (hg : WeightedDegreeLE w n g) (j : ℕ) : (g.coeff j).natDegree ≤ n := by
  by_cases hj : g.coeff j = 0
  · simp [hj]
  · exact (Nat.le_add_right _ _).trans (hg j hj)

/-- Reduction modulo a monic `Ψ` of weighted degree `w · deg_Y Ψ` preserves weighted degree. -/
theorem modByMonic {Ψ : R[X][Y]} (hΨ : Ψ.Monic) (hΨw : WeightedDegreeLE w (w * Ψ.natDegree) Ψ)
    (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (g %ₘ Ψ) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro j hj; exact absurd (Subsingleton.elim _ _) hj
  by_cases hΨ0 : Ψ.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hΨ hΨ0, modByMonic_one]; exact zero
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | _ d ih =>
  by_cases hlt : g.natDegree < Ψ.natDegree
  · rwa [(modByMonic_eq_self_iff hΨ).mpr ((degree_le_natDegree).trans_lt
      (by rwa [degree_eq_natDegree hΨ.ne_zero, Nat.cast_lt]))]
  push Not at hlt
  have hg0 : g ≠ 0 := by rintro rfl; simp at hlt; omega
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hlcdeg : g.leadingCoeff.natDegree + w * g.natDegree ≤ n := hg _ hlc
  set a := g.natDegree - Ψ.natDegree
  have ha : a + Ψ.natDegree = g.natDegree := Nat.sub_add_cancel hlt
  set t := Polynomial.C g.leadingCoeff * X ^ a * Ψ
  have hlct : (Polynomial.C g.leadingCoeff * X ^ a).leadingCoeff * Ψ.leadingCoeff ≠ 0 := by
    rwa [leadingCoeff_C_mul_X_pow, hΨ.leadingCoeff, mul_one]
  have htdeg : t.natDegree = g.natDegree := by
    simp only [t]; rw [natDegree_mul' hlct, natDegree_C_mul_X_pow _ _ hlc, ha]
  have htlc : t.leadingCoeff = g.leadingCoeff := by
    simp only [t]; rw [leadingCoeff_mul' hlct, leadingCoeff_C_mul_X_pow, hΨ.leadingCoeff, mul_one]
  have ht : WeightedDegreeLE w n t := by
    have h1 : WeightedDegreeLE w (g.leadingCoeff.natDegree + w * a)
        (Polynomial.C g.leadingCoeff * X ^ a) := C_mul_X_pow le_rfl
    refine (h1.mul hΨw).mono ?_
    have : w * a + w * Ψ.natDegree = w * g.natDegree := by rw [← mul_add, ha]
    omega
  have hdvd : Ψ ∣ g - (g - t) := ⟨Polynomial.C g.leadingCoeff * X ^ a, by simp only [t]; ring⟩
  rw [modByMonic_eq_of_dvd_sub hΨ hdvd]
  by_cases hz : g - t = 0
  · rw [hz, zero_modByMonic]; exact zero
  have ht0 : t ≠ 0 := fun h => hlc (by rw [← htlc, h, leadingCoeff_zero])
  have hdeg : (g - t).natDegree < g.natDegree := by
    refine (natDegree_lt_iff_degree_lt hz).mpr ?_
    refine (degree_eq_natDegree hg0).symm ▸ degree_sub_lt ?_ hg0 htlc.symm
    rw [degree_eq_natDegree hg0, degree_eq_natDegree ht0, htdeg]
  exact ih _ (hd ▸ hdeg) (hg.sub ht) rfl

end WeightedDegreeLE

/-- The monomial `Xⁱ Yʲ` of `R[X][Y]`. -/
noncomputable def monomialXY (ij : ℕ × ℕ) : R[X][Y] := Polynomial.C (X ^ ij.1) * X ^ ij.2

/-- The coefficient of `Xⁱ Yʲ` in the monomial `monomialXY ij` is `1` if `ij = (i, j)` and `0`
otherwise. -/
theorem coeff_coeff_monomialXY (ij : ℕ × ℕ) (i j : ℕ) :
    ((monomialXY ij : R[X][Y]).coeff j).coeff i = if ij = (i, j) then 1 else 0 := by
  obtain ⟨i', j'⟩ := ij
  simp only [monomialXY, coeff_C_mul_X_pow, Prod.mk.injEq]
  by_cases hj : j = j'
  · subst hj; simp [coeff_X_pow, eq_comm]
  · simp [hj, Ne.symm hj]

/-- If `i + w j ≤ n`, then the monomial `Xⁱ Yʲ` has weighted degree at most `n`. -/
theorem WeightedDegreeLE.monomialXY {w n : ℕ} {ij : ℕ × ℕ} (h : ij.1 + w * ij.2 ≤ n) :
    WeightedDegreeLE w n (monomialXY ij : R[X][Y]) :=
  WeightedDegreeLE.C_mul_X_pow ((Nat.add_le_add_right (natDegree_X_pow_le _) _).trans h)

/-- A polynomial of `Y`-degree `< m` whose coefficients all have degree `≤ N` lies in the span of
the monomials `Xⁱ Yʲ` with `i ≤ N` and `j < m`. -/
theorem mem_span_monomialXY_of_natDegree_lt {K : Type*} [Field K] [DecidableEq K[X][Y]]
    {g : K[X][Y]} {m N : ℕ} (hm : g.natDegree < m) (hN : ∀ j, (g.coeff j).natDegree ≤ N) :
    g ∈ Submodule.span K
      (((Finset.range (N + 1) ×ˢ Finset.range m).image (monomialXY (R := K)) :
        Finset K[X][Y]) : Set K[X][Y]) := by
  rw [as_sum_range' g m hm]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [← C_mul_X_pow_eq_monomial, as_sum_range' (g.coeff j) (N + 1) (Nat.lt_succ_of_le (hN j)),
    map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, mul_assoc,
    show (Polynomial.C (Polynomial.C ((g.coeff j).coeff i)) : K[X][Y]) =
      algebraMap K K[X][Y] ((g.coeff j).coeff i) from rfl, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
  exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩

end Polynomial.Bivariate

end CurveSource01

-- Source: StacksFrontier/RingTheory/Polynomial/PlaneCurveIntersection.lean
section CurveSource02
/-!
# Common zeros of two plane curves

Let `K` be a field and let `f, g ∈ K[X, Y]` with `f` irreducible and `f ∤ g`. Then `f` and `g`
have only finitely many common zeros in `K²`, and their number is bounded in terms of the degrees
of `f` and `g` alone. We prove the crude bound `2 D³` when every coefficient of `f` and `g`, viewed
as polynomials in `Y` over `K[X]`, has degree at most `D` and both have `Y`-degree at most `D`.
This is a weak form of Bézout's theorem: the `X`-coordinate of a common zero is a root of the
resultant `Res_Y(f, g)`, which is nonzero by Gauss's lemma, and above each such root the fibre of
`f` (or of `g`) is a nonzero polynomial of degree at most `D`.

## Main results

* `Polynomial.Bivariate.card_le_of_evalEval_eq_zero_of_not_dvd`: the bound for bivariate
  polynomials `K[X][Y]` and a finite set of common zeros.
* `MvPolynomial.ncard_zeroSet_inter_le_of_not_dvd`: the bound `2 d³` for `f, g ∈ K[X₀, X₁]` of
  total degree at most `d`.
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial

/-- The determinant of a square matrix of polynomials whose entries have degree at most `D`
has degree at most `D` times the size of the matrix. -/
theorem natDegree_det_le_card_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R[X]) {D : ℕ} (h : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card n * D := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => (M (σ i) i).natDegree) D
    fun i _ => h _ _
  rwa [Finset.card_univ, smul_eq_mul] at this

/-- The resultant of two polynomials over `R[X]` whose coefficients have degree at most `D` has
degree at most `(m + n) D`. -/
theorem natDegree_resultant_le_add_mul {R : Type*} [CommRing R] (f g : R[X][Y]) (m n : ℕ)
    {D : ℕ} (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (resultant f g m n).natDegree ≤ (m + n) * D := by
  refine (natDegree_det_le_card_mul (D := D) _ fun i j => ?_).trans (by simp)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg]

end Polynomial

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- The fibre of a bivariate polynomial `h` over `x = a` vanishes identically if and only if
`X - a` divides `h`. -/
theorem map_evalRingHom_eq_zero_iff {h : K[X][Y]} {a : K} :
    h.map (evalRingHom a) = 0 ↔ C (X - C a) ∣ h := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp [dvd_iff_isRoot]

/-- If `f` is irreducible and `f ∤ g`, the fibres of `f` and `g` over a point never both vanish
identically. -/
theorem map_evalRingHom_ne_zero_or {f g : K[X][Y]} (hf : Irreducible f) (hfg : ¬ f ∣ g) (a : K) :
    f.map (evalRingHom a) ≠ 0 ∨ g.map (evalRingHom a) ≠ 0 := by
  by_contra! h
  rw [map_evalRingHom_eq_zero_iff, map_evalRingHom_eq_zero_iff] at h
  have hu : ¬ IsUnit (C (X - C a) : K[X][Y]) := mt isUnit_C.mp (not_isUnit_X_sub_C a)
  obtain ⟨u, hu'⟩ := (hf.dvd_iff.mp h.1).resolve_left hu
  exact hfg (Units.mul_right_dvd.mp (hu' ▸ h.2))

/-- A polynomial of degree at most `D` has at most `D` distinct roots. -/
private theorem card_roots_toFinset_le [DecidableEq K] (p : K[X]) {D : ℕ} (h : p.natDegree ≤ D) :
    p.roots.toFinset.card ≤ D :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h)

/-- A finite set of points, each lying over a point of `A` and on the zero set of a nonzero
polynomial of degree at most `D` attached to that point, has at most `#A * D` elements. -/
theorem card_le_card_mul_of_fibres [DecidableEq K] (A : Finset K) (T : Finset (K × K))
    (h : K → K[X]) {D : ℕ} (hA : ∀ P ∈ T, P.1 ∈ A ∧ h P.1 ≠ 0 ∧ (h P.1).IsRoot P.2)
    (hD : ∀ a ∈ A, (h a).natDegree ≤ D) : T.card ≤ A.card * D := by
  classical
  have hT : T ⊆ A.biUnion fun a => {a} ×ˢ (h a).roots.toFinset := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hA P hP
    exact Finset.mem_biUnion.mpr ⟨P.1, h1, Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _, Multiset.mem_toFinset.mpr ((mem_roots h2).mpr h3)⟩⟩
  refine (Finset.card_le_card hT).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul A _ D fun a ha => ?_
  rw [Finset.card_product, Finset.card_singleton, one_mul]
  exact card_roots_toFinset_le _ (hD a ha)

end Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- If `f` is irreducible of positive `Y`-degree and `f ∤ g`, the resultant `Res_Y(f, g)` is
nonzero. -/
theorem resultant_ne_zero_of_irreducible_of_not_dvd {f g : K[X][Y]} (hf : Irreducible f)
    (hpos : f.natDegree ≠ 0) (hfg : ¬ f ∣ g) : resultant f g ≠ 0 := by
  let L := FractionRing K[X]
  have hinj : Function.Injective (algebraMap K[X] L) := IsFractionRing.injective _ _
  have hprim : f.IsPrimitive := hf.isPrimitive hpos
  have hfL : Irreducible (f.map (algebraMap K[X] L)) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hcop : IsCoprime (f.map (algebraMap K[X] L)) (g.map (algebraMap K[X] L)) :=
    (Irreducible.coprime_iff_not_dvd hfL).mpr
      (hfg ∘ (hprim.dvd_iff_fraction_map_dvd_fraction_map L).mpr)
  have hres := mt resultant_eq_zero_iff.mp (fun h => h.2 hcop)
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at hres
  exact fun h => hres (by rw [h, map_zero])

/-- **A weak Bézout bound.** Let `f, g ∈ K[X][Y]` with `f` irreducible and `f ∤ g`, and suppose
that `f` and `g` have `Y`-degree at most `D` and coefficients of degree at most `D`. Then any
finite set of common zeros of `f` and `g` in `K²` has at most `2 D³` elements. -/
theorem card_le_of_evalEval_eq_zero_of_not_dvd [DecidableEq K] {f g : K[X][Y]}
    (hf : Irreducible f) (hfg : ¬ f ∣ g) {D : ℕ} (hfD : ∀ i, (f.coeff i).natDegree ≤ D)
    (hgD : ∀ i, (g.coeff i).natDegree ≤ D) (hfn : f.natDegree ≤ D) (hgn : g.natDegree ≤ D)
    (T : Finset (K × K)) (hT : ∀ P ∈ T, f.evalEval P.1 P.2 = 0 ∧ g.evalEval P.1 P.2 = 0) :
    T.card ≤ 2 * D ^ 3 := by
  by_cases h0 : f.natDegree = 0
  · obtain ⟨p, rfl⟩ : ∃ p, f = C p := ⟨_, eq_C_of_natDegree_eq_zero h0⟩
    have hp0 : p ≠ 0 := C_ne_zero.mp hf.ne_zero
    refine (card_le_card_mul_of_fibres p.roots.toFinset T (fun a => g.map (evalRingHom a))
      (D := D) (fun P hP => ?_) (fun a _ => natDegree_map_le.trans hgn)).trans ?_
    · have h1 : p.eval P.1 = 0 := by simpa [evalEval_C] using (hT P hP).1
      refine ⟨Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr h1),
        (map_evalRingHom_ne_zero_or hf hfg P.1).resolve_left (not_not.mpr (by simp [h1])), ?_⟩
      simpa [IsRoot, map_evalRingHom_eval] using (hT P hP).2
    · have hp : p.natDegree ≤ D := by simpa using hfD 0
      calc p.roots.toFinset.card * D ≤ D * D :=
            Nat.mul_le_mul_right _ (card_roots_toFinset_le _ hp)
        _ ≤ 2 * D ^ 3 := by
            rcases Nat.eq_zero_or_pos D with rfl | hD
            · simp
            · nlinarith [Nat.one_le_pow 1 D hD]
  · have hr := resultant_ne_zero_of_irreducible_of_not_dvd hf h0 hfg
    obtain ⟨u, v, -, -, huv⟩ :=
      exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl h0)
    refine (card_le_card_mul_of_fibres (resultant f g).roots.toFinset T
      (fun a => f.map (evalRingHom a)) (D := D) (fun P hP => ?_)
      (fun a _ => natDegree_map_le.trans hfn)).trans ?_
    · have h1 : (resultant f g).eval P.1 = 0 := by
        simpa [evalEval_add, evalEval_mul, evalEval_C, (hT P hP).1, (hT P hP).2] using
          (congrArg (evalEval P.1 P.2) huv).symm
      refine ⟨Multiset.mem_toFinset.mpr ((mem_roots hr).mpr h1), fun hz => ?_, ?_⟩
      · obtain ⟨w, hw⟩ := (map_evalRingHom_eq_zero_iff).mp hz
        have hw0 : w ≠ 0 := by rintro rfl; exact hf.ne_zero (by simpa using hw)
        apply h0
        rw [hw, natDegree_mul (C_ne_zero.mpr (X_sub_C_ne_zero _)) hw0, natDegree_C, zero_add]
        exact natDegree_eq_zero_of_isUnit
          ((hf.isUnit_or_isUnit hw).resolve_left (mt isUnit_C.mp (not_isUnit_X_sub_C _)))
      · simpa [IsRoot, map_evalRingHom_eval] using (hT P hP).1
    · have hdeg : (resultant f g).natDegree ≤ (D + D) * D :=
        (natDegree_resultant_le_add_mul f g _ _ hfD hgD).trans
          (Nat.mul_le_mul_right _ (Nat.add_le_add hfn hgn))
      calc (resultant f g).roots.toFinset.card * D ≤ (D + D) * D * D :=
            Nat.mul_le_mul_right _ (card_roots_toFinset_le _ hdeg)
        _ = 2 * D ^ 3 := by ring

end Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- Evaluating `equivMvPolynomial R f` at `p` is evaluating `f` at `(p 0, p 1)`. -/
theorem eval_equivMvPolynomial (f : R[X][Y]) (p : Fin 2 → R) :
    MvPolynomial.eval p (equivMvPolynomial R f) = f.evalEval (p 0) (p 1) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, evalEval_add]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, evalEval_add, ha, hb]
    | monomial m c =>
      simp [equivMvPolynomial, ← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_pow,
        evalEval_X, evalEval_C]

/-- The coefficient of `X₀ⁱ X₁ʲ` in `equivMvPolynomial R f` is the coefficient of `Xⁱ` in the
coefficient of `Yʲ` in `f`. -/
theorem coeff_equivMvPolynomial (f : R[X][Y]) (i j : ℕ) :
    MvPolynomial.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (equivMvPolynomial R f) =
      (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial m c =>
      have hmon : equivMvPolynomial R (monomial n (monomial m c)) =
          MvPolynomial.monomial (Finsupp.single 0 m + Finsupp.single 1 n) c := by
        simp [equivMvPolynomial, ← C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq, mul_assoc]
      rw [hmon, MvPolynomial.coeff_monomial, coeff_monomial]
      by_cases hn : n = j
      · subst hn
        rw [if_pos rfl, coeff_monomial]
        by_cases hm : m = i
        · simp [hm]
        · rw [if_neg, if_neg hm]
          intro h
          exact hm (by simpa using congrArg (· 0) h)
      · rw [if_neg hn, coeff_zero, if_neg]
        intro h
        exact hn (by simpa using congrArg (· 1) h)

/-- The coefficients of `f`, and its `Y`-degree, are bounded by the total degree of the
corresponding polynomial in two variables. -/
theorem natDegree_coeff_add_le_totalDegree (f : R[X][Y]) (j : ℕ) (hj : f.coeff j ≠ 0) :
    (f.coeff j).natDegree + j ≤ (equivMvPolynomial R f).totalDegree := by
  have h := coeff_equivMvPolynomial f (f.coeff j).natDegree j
  rw [coeff_natDegree] at h
  have hne : MvPolynomial.coeff (Finsupp.single 0 (f.coeff j).natDegree + Finsupp.single 1 j)
      (equivMvPolynomial R f) ≠ 0 := by
    rw [h]
    exact leadingCoeff_ne_zero.mpr hj
  simpa [Finsupp.sum_add_index, Finsupp.sum_single_index] using
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)

/-- The `Y`-degree of `f` is at most the total degree of the corresponding polynomial in two
variables. -/
theorem natDegree_le_totalDegree (f : R[X][Y]) :
    f.natDegree ≤ (equivMvPolynomial R f).totalDegree := by
  by_cases hf : f = 0
  · simp [hf]
  · exact (Nat.le_add_left _ _).trans
      (natDegree_coeff_add_le_totalDegree f _ (leadingCoeff_ne_zero.mpr hf))

end Polynomial.Bivariate

namespace MvPolynomial

open Polynomial.Bivariate

variable {K : Type*} [Field K]

end MvPolynomial

end CurveSource02

-- Source: StacksFrontier/RingTheory/Polynomial/MonicNormalization.lean
section CurveSource03
/-!
# Normalizing an absolutely irreducible plane curve to be monic and separable in `Y`

Let `F` be a finite field and let `f ∈ F[x, y]` be irreducible over an algebraic closure of `F`,
of total degree `d`. If `F` has more than `d + 1` elements there is a shear
`(x, y) ↦ (x + a y, y)` of the plane after which `f`, rescaled by a constant, becomes a polynomial
`g ∈ F[X][Y]` which is monic of degree `d` in `Y`, has weighted degree at most `d` for the weights
`1, 1`, has nonzero `Y`-derivative, is still irreducible over the algebraic closure, and has as
many zeros in `F²` as `f`.

The leading coefficient of the sheared polynomial in `Y` is `f_d(a, 1)`, where `f_d` is the top
homogeneous component of `f`; it vanishes for at most `d` values of `a`. Its `Y`-derivative is the
shear of `a ∂f/∂x + ∂f/∂y`, which vanishes for at most one value of `a`: the two partial
derivatives cannot both vanish, since otherwise `f` would be a `p`-th power.

## Main definitions

* `MvPolynomial.shear`: the automorphism `(x, y) ↦ (x + a y, y)` of `R[x, y]`.

## Main results

* `MvPolynomial.exists_pow_eq_of_forall_pderiv_eq_zero`: over a perfect ring of characteristic
  `p`, a polynomial all of whose partial derivatives vanish is a `p`-th power.
* `MvPolynomial.irreducible_of_irreducible_map`: a polynomial over a field which is irreducible
  over an extension field is irreducible.
* `MvPolynomial.exists_monic_normalization`: the normalization.
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace MvPolynomial

section PthPower

variable {σ R : Type*} [CommRing R] [NoZeroDivisors R] (p : ℕ) [CharP R p]

/-- In characteristic `p`, if every partial derivative of `f` vanishes then every exponent of
every monomial of `f` is divisible by `p`. -/
theorem dvd_of_forall_pderiv_eq_zero {f : MvPolynomial σ R} (h : ∀ i, pderiv i f = 0)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) (i : σ) : p ∣ m i := by
  classical
  by_contra hp
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr fun h0 => hp (h0 ▸ dvd_zero p)
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr hmi
  have hc := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h i, coeff_zero, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same,
    eq_comm, mul_eq_zero] at hc
  rcases hc with hc | hc
  · exact (mem_support_iff.mp hm) hc
  · rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hmi,
      CharP.cast_eq_zero_iff R p] at hc
    exact hp hc

/-- Over a perfect ring of characteristic `p`, a polynomial all of whose partial derivatives
vanish is a `p`-th power. -/
theorem exists_pow_eq_of_forall_pderiv_eq_zero [Fact p.Prime] [PerfectRing R p]
    {f : MvPolynomial σ R} (h : ∀ i, pderiv i f = 0) : ∃ g : MvPolynomial σ R, g ^ p = f := by
  classical
  set g' : MvPolynomial σ R := ∑ m ∈ f.support,
    monomial (Finsupp.mapRange (· / p) (Nat.zero_div p) m) (coeff m f)
  have hg' : expand p g' = f := by
    conv_rhs => rw [← support_sum_monomial_coeff f]
    simp only [g', map_sum, expand_monomial]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : p • Finsupp.mapRange (· / p) (Nat.zero_div p) m = m := by
      ext i
      simp [Nat.mul_div_cancel' (dvd_of_forall_pderiv_eq_zero p h hm i)]
    rw [hm']
  refine ⟨map ((frobeniusEquiv R p).symm : R →+* R) g', ?_⟩
  have : (frobenius R p).comp ((frobeniusEquiv R p).symm : R →+* R) = RingHom.id R := by
    ext x; exact frobenius_apply_frobeniusEquiv_symm R p x
  rw [← map_frobenius_expand p, ← map_expand, map_map, this, map_id, hg']

end PthPower

section Shear

variable {R : Type*} [CommRing R]

/-- The shear `(x, y) ↦ (x + a y, y)` of the plane, as an automorphism of `R[x, y]`. -/
noncomputable def shear (a : R) : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom (aeval ![X 0 + C a * X 1, X 1]) (aeval ![X 0 - C a * X 1, X 1])
    (by ext i : 1; fin_cases i <;> simp) (by ext i : 1; fin_cases i <;> simp)

/-- The shear substitutes `x + a y` for `x` and `y` for `y`. -/
theorem shear_apply (a : R) (f : MvPolynomial (Fin 2) R) :
    shear a f = aeval ![X 0 + C a * X 1, X 1] f := rfl

/-- Evaluating a sheared polynomial at `(x₀, x₁)` is evaluating the original polynomial at
`(x₀ + a x₁, x₁)`. -/
theorem eval_shear (a : R) (f : MvPolynomial (Fin 2) R) (x : Fin 2 → R) :
    eval x (shear a f) = eval ![x 0 + a * x 1, x 1] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shear_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, hp]; fin_cases n <;> simp [shear_apply]

/-- The shear commutes with mapping the coefficients along a ring homomorphism `φ`. -/
theorem map_shear {S : Type*} [CommRing S] (φ : R →+* S) (a : R) (f : MvPolynomial (Fin 2) R) :
    map φ (shear a f) = shear (φ a) (map φ f) := by
  rw [shear_apply, shear_apply, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  refine congrArg (fun s => bind₁ s (map φ f)) (_root_.funext fun i => ?_)
  fin_cases i <;> simp

/-- The chain rule for the shear: `∂/∂y (f (x + a y, y)) = (a ∂f/∂x + ∂f/∂y) (x + a y, y)`. -/
theorem pderiv_one_shear (a : R) (f : MvPolynomial (Fin 2) R) :
    pderiv 1 (shear a f) = shear a (C a * pderiv 0 f + pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shear_apply]
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]; abel
  | mul_X p n hp =>
    rw [map_mul, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    fin_cases n <;> simp [shear_apply] <;> ring

/-- The shear is a linear change of variables, so it preserves homogeneity of every degree. -/
theorem isHomogeneous_shear (a : R) {f : MvPolynomial (Fin 2) R} {n : ℕ}
    (hf : f.IsHomogeneous n) : (shear a f).IsHomogeneous n := by
  have h := hf.aeval (![X 0 + C a * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1) fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).add ((isHomogeneous_C _ a).mul (isHomogeneous_X R 1))
    · simpa using isHomogeneous_X R 1
  rw [shear_apply]
  simpa [one_mul] using h

/-- The shear does not increase the total degree: it sends each homogeneous component of `f` to a
homogeneous polynomial of the same degree. -/
theorem totalDegree_shear_le (a : R) (f : MvPolynomial (Fin 2) R) :
    (shear a f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (isHomogeneous_shear a (homogeneousComponent_isHomogeneous i f)).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- The dehomogenization `G(t, 1)` of `G`, evaluated at `a`, is `G(a, 1)`. -/
theorem eval_aeval_X_one (a : R) (G : MvPolynomial (Fin 2) R) :
    (aeval ![Polynomial.X, 1] G).eval a = eval ![a, 1] G := by
  rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply,
    show (fun i => Polynomial.aeval a (![Polynomial.X, 1] i)) = ![a, 1] from by
      funext i; fin_cases i <;> simp]
  rfl

/-- The coefficient of `y ^ d` in a homogeneous polynomial of degree `d` in `x, y` is its value
at `(0, 1)`. -/
theorem IsHomogeneous.coeff_single_one_eq_eval {G : MvPolynomial (Fin 2) R} {d : ℕ}
    (hG : G.IsHomogeneous d) : coeff (Finsupp.single 1 d) G = eval ![0, 1] G := by
  conv_lhs => rw [← Polynomial.homogenize_eq_of_isHomogeneous hG rfl]
  rw [Polynomial.coeff_homogenize]
  simp only [Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), Finsupp.single_eq_same,
    zero_add, if_true, Polynomial.coeff_zero_eq_eval_zero, eval_aeval_X_one]

/-- The coefficient of `y ^ d` after the shear is the top homogeneous component evaluated at
`(a, 1)`. -/
theorem coeff_single_one_shear (a : R) (f : MvPolynomial (Fin 2) R) (d : ℕ) :
    coeff (Finsupp.single 1 d) (shear a f) = eval ![a, 1] (homogeneousComponent d f) := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, coeff_sum, Finset.sum_eq_single d]
  · rw [(isHomogeneous_shear a (homogeneousComponent_isHomogeneous d f)).coeff_single_one_eq_eval,
      eval_shear]
    simp
  · intro i _ hid
    refine (isHomogeneous_shear a (homogeneousComponent_isHomogeneous i f)).coeff_eq_zero ?_
    simpa using Ne.symm hid
  · intro hd'
    rw [homogeneousComponent_eq_zero d f (by simpa [Nat.lt_succ_iff] using hd'), map_zero,
      coeff_zero]

end Shear

end MvPolynomial

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- `equivMvPolynomial` commutes with change of coefficients. -/
theorem equivMvPolynomial_map {S : Type*} [CommRing S] (φ : R →+* S) (q : R[X][Y]) :
    equivMvPolynomial S (q.map (mapRingHom φ)) =
      MvPolynomial.map φ (equivMvPolynomial R q) := by
  ext m
  obtain ⟨i, j, rfl⟩ : ∃ i j, m = Finsupp.single 0 i + Finsupp.single 1 j :=
    ⟨m 0, m 1, by ext k; fin_cases k <;> simp⟩
  rw [coeff_equivMvPolynomial, MvPolynomial.coeff_map, coeff_equivMvPolynomial]
  simp [Polynomial.coeff_map]

end Polynomial.Bivariate

namespace MvPolynomial

open Polynomial.Bivariate

/-- **Normalization of an absolutely irreducible plane curve.** Let `F` be a finite field and
let `f ∈ F[x, y]` be irreducible over an algebraic closure of `F`, with `deg f + 1 < #F`. Then
after a shear `(x, y) ↦ (x + a y, y)` and a rescaling, `f` becomes `g ∈ F[X][Y]`, monic in `Y`
of degree `deg f > 0`, of weighted degree at most `deg f` for the weights `1, 1`, with nonzero
`Y`-derivative, still irreducible over the algebraic closure, and with as many zeros in `F²`. -/
theorem exists_monic_normalization {F : Type*} [Field F] [Fintype F]
    (f : MvPolynomial (Fin 2) F)
    (hf : Irreducible (f.map (algebraMap F (AlgebraicClosure F))))
    (hq : f.totalDegree + 1 < Fintype.card F) :
    ∃ g : F[X][X], g.Monic ∧ 0 < g.natDegree ∧ g.natDegree = f.totalDegree ∧
      Polynomial.Bivariate.WeightedDegreeLE 1 g.natDegree g ∧ derivative g ≠ 0 ∧
      Irreducible (g.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
      {p : Fin 2 → F | MvPolynomial.eval p f = 0}.ncard =
        {P : F × F | g.evalEval P.1 P.2 = 0}.ncard := by
  classical
  set φ := algebraMap F (AlgebraicClosure F)
  -- The two partial derivatives of `f` do not both vanish: otherwise `f` is a `p`-th power.
  have hpd : pderiv 0 f ≠ 0 ∨ pderiv 1 f ≠ 0 := by
    by_contra! h
    obtain ⟨p, _⟩ := CharP.exists F
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    obtain ⟨g, hg⟩ := exists_pow_eq_of_forall_pderiv_eq_zero p (f := f)
      (fun i => by fin_cases i; exacts [h.1, h.2])
    rw [← hg, map_pow] at hf
    exact not_irreducible_pow (Fact.out : p.Prime).ne_one hf
  -- Hence `a ∂f/∂x + ∂f/∂y ≠ 0` for all but at most one `a`.
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : F, ∀ a, a ≠ a₀ → C a * pderiv 0 f + pderiv 1 f ≠ 0 := by
    by_cases hex : ∃ a₀ : F, C a₀ * pderiv 0 f + pderiv 1 f = 0
    · obtain ⟨a₀, h₀⟩ := hex
      refine ⟨a₀, fun a ha h => ?_⟩
      have h₁ : C (a - a₀) * pderiv 0 f = 0 := by
        rw [C_sub]; linear_combination h - h₀
      rcases mul_eq_zero.mp h₁ with h₂ | h₂
      · exact ha (sub_eq_zero.mp (C_eq_zero.mp h₂))
      · rw [h₂, mul_zero, zero_add] at h₀
        exact hpd.elim (· h₂) (· h₀)
    · exact ⟨0, fun a _ h => hex ⟨a, h⟩⟩
  set d := f.totalDegree with hd
  have hf0 : f ≠ 0 := fun h => hf.ne_zero (by rw [h, map_zero])
  -- `f` is not constant.
  have hd0 : d ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C.mp h0, map_C] at hf
    by_cases hb : φ (coeff 0 f) = 0
    · exact hf.ne_zero (by rw [hb, map_zero])
    · exact hf.not_isUnit ((isUnit_iff_ne_zero.mpr hb).map C)
  -- The top homogeneous component `H` of `f`, and its dehomogenization `P(t) = H(t, 1)`.
  set H := homogeneousComponent d f
  have hH : H.IsHomogeneous d := homogeneousComponent_isHomogeneous d f
  have hH0 : H ≠ 0 := by
    obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf0)
      fun s => s.sum fun _ e => e
    intro h
    have := congrArg (coeff m) h
    rw [coeff_homogeneousComponent, if_pos (show m.degree = d from hmd.symm),
      coeff_zero] at this
    exact mem_support_iff.mp hm this
  set P : Polynomial F := aeval ![Polynomial.X, 1] H
  have hP0 : P ≠ 0 := fun h => hH0 <| by
    rw [← Polynomial.homogenize_eq_of_isHomogeneous hH h, Polynomial.homogenize_zero]
  have hPd : P.natDegree ≤ d :=
    (aeval_natDegree_le (n := 1) H hH.totalDegree_le _ fun i => by fin_cases i <;> simp).trans
      (by rw [mul_one])
  -- Choose `a` with `P(a) ≠ 0` and `a ≠ a₀`.
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := insert a₀ P.roots.toFinset) (t := Finset.univ) <| by
      rw [Finset.card_univ]
      refine lt_of_le_of_lt ((Finset.card_insert_le _ _).trans ?_) hq
      exact Nat.add_le_add_right ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' P).trans hPd)) 1
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hP0,
    Polynomial.IsRoot.def, eval_aeval_X_one] at ha
  obtain ⟨haa₀, hc⟩ := ha
  set c := eval ![a, 1] H
  -- The sheared polynomial, as a polynomial in `Y` over `F[X]`.
  set f' := shear a f
  set E := equivMvPolynomial F
  set g' : F[X][X] := E.symm f'
  have hEg' : E g' = f' := E.apply_symm_apply f'
  have htd : (E g').totalDegree ≤ d := hEg' ▸ totalDegree_shear_le a f
  have hcoeff : ∀ j, g'.coeff j ≠ 0 → (g'.coeff j).natDegree + j ≤ d := fun j hj =>
    (natDegree_coeff_add_le_totalDegree g' j hj).trans htd
  have hlead : g'.coeff d = Polynomial.C c := by
    ext i
    rw [← coeff_equivMvPolynomial g' i d, Polynomial.coeff_C]
    split_ifs with hi
    · rw [hi, Finsupp.single_zero, zero_add, hEg', coeff_single_one_shear]
    · by_contra hne
      have := (le_totalDegree (mem_support_iff.mpr hne)).trans htd
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl] at this
      omega
  have hnat' : g'.natDegree = d := by
    exact le_antisymm ((natDegree_le_totalDegree g').trans htd)
      (le_natDegree_of_ne_zero (by rw [hlead]; exact Polynomial.C_ne_zero.mpr hc))
  have hder' : derivative g' ≠ 0 := by
    intro h
    have := pderiv_one_equivMvPolynomial g'
    rw [h, map_zero, hEg', pderiv_one_shear] at this
    exact ha₀ a haa₀ ((shear a).injective (this.trans (map_zero _).symm))
  -- Rescale to make it monic.
  have hu : (Polynomial.C c⁻¹ : F[X]) ≠ 0 := Polynomial.C_ne_zero.mpr (inv_ne_zero hc)
  set g : F[X][X] := Polynomial.C (Polynomial.C c⁻¹) * g'
  have hnat : g.natDegree = d := by rw [Polynomial.natDegree_C_mul hu, hnat']
  have hEg : E g = C c⁻¹ * f' := by
    rw [map_mul, hEg', equivMvPolynomial_C_C]
  have hev : ∀ x y : F, g.evalEval x y = c⁻¹ * eval ![x + a * y, y] f := by
    intro x y
    have := eval_equivMvPolynomial g ![x, y]
    rw [hEg, map_mul, eval_C, eval_shear] at this
    simpa using this.symm
  refine ⟨g, ?_, by omega, hnat, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat, Polynomial.coeff_C_mul, hlead,
      ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  · intro j hj
    rw [Polynomial.coeff_C_mul] at hj ⊢
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hc), hnat, one_mul]
    exact hcoeff j (right_ne_zero_of_mul hj)
  · rw [Polynomial.derivative_C_mul]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hu) hder'
  · have hmap : equivMvPolynomial (AlgebraicClosure F) (g.map (mapRingHom φ)) =
        C (φ c⁻¹) * shear (φ a) (map φ f) := by
      rw [equivMvPolynomial_map, hEg, map_mul, map_C, map_shear]
    rw [← (equivMvPolynomial (AlgebraicClosure F)).symm_apply_apply (g.map (mapRingHom φ)), hmap,
      MulEquiv.irreducible_iff, irreducible_isUnit_mul
        ((isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr (inv_ne_zero hc))).map C),
      MulEquiv.irreducible_iff]
    exact hf
  · have hinj : Function.Injective fun P : F × F => ![P.1 + a * P.2, P.2] := by
      intro P Q h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact Prod.ext (by simpa [h1] using h0) h1
    have hset : {p : Fin 2 → F | eval p f = 0} =
        (fun P : F × F => ![P.1 + a * P.2, P.2]) '' {P : F × F | g.evalEval P.1 P.2 = 0} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_image, hev, mul_eq_zero, inv_eq_zero, hc, false_or]
      have hp : ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
      constructor
      · intro h
        exact ⟨(p 0 - a * p 1, p 1), by simpa [hp] using h, by simpa using hp⟩
      · rintro ⟨P, hP, rfl⟩
        exact hP
    rw [hset, Set.ncard_image_of_injective _ hinj]

end MvPolynomial

end CurveSource03

-- Source: StacksFrontier/RingTheory/Polynomial/GaloisResolvent.lean
section CurveSource04
/-!
# The Galois resolvent of a polynomial

Let `f ∈ A[X]` have roots `b₁, …, bₘ` (after some ring map `A → B`) and let `c ∈ Aᵐ`. For a
permutation `π` of the roots put `t(π) = ∑ᵢ cᵢ b_{π i}`. The **Galois resolvent**
`Φ(T) = ∏_π (T - t(π))`, its **discriminant** `Δ = ∏_{π ≠ π'} (t(π) - t(π'))` and the
**Lagrange-type polynomials** `R_τ` with `R_τ(t(π)) = Δ · t(π τ)` have coefficients which are
polynomials in the coefficients of `f` and in `c`: they are symmetric in the roots, so the
fundamental theorem of symmetric polynomials writes them in the elementary symmetric functions of
the roots, which are the signed coefficients of `f`.

They are built here as universal polynomials over `ℤ[γ₁, …, γₘ][u₁, …, uₘ]` and specialized.

## Main definitions

* `Polynomial.galoisResolvent`, `Polynomial.resolventDisc`, `Polynomial.resolventPerm`.
* `Polynomial.twistedComp`: the composite `Δ^{deg Ψ} Ψ^{fr}(R / Δ)`, without denominators.

## Main results

* `Polynomial.galoisResolvent_spec`: the three defining properties after a map splitting `f`.
* `Polynomial.galoisResolvent_monic`.
* `Polynomial.exists_natDegree_resolvent_le`: uniform degree bounds over `R[X]` for linear forms
  with constant coefficients.
* `Polynomial.exists_resolventDisc_ne_zero`: for separable monic `f` over a domain the
  discriminant does not vanish at some `c` with coordinates in any large enough finite set.
-/

open Polynomial Finset Nat

noncomputable section

namespace Polynomial

namespace GaloisResolvent

variable (m : ℕ)

/-- The ring `ℤ[γ₁, …, γₘ]` of the universal coefficients of the linear form. -/
abbrev CoeffRing := MvPolynomial (Fin m) ℤ

/-- The ring `ℤ[γ][u₁, …, uₘ]` of the universal roots. -/
abbrev RootRing := MvPolynomial (Fin m) (CoeffRing m)

/-- The universal value of the linear form `∑ γᵢ u_{π i}`. -/
def t (π : Equiv.Perm (Fin m)) : RootRing m :=
  ∑ i, MvPolynomial.C (MvPolynomial.X i) * MvPolynomial.X (π i)

/-- Permuting the universal roots by `e` sends `t(π)` to `t(e π)`. -/
theorem rename_t (e π : Equiv.Perm (Fin m)) :
    MvPolynomial.rename e (t m π) = t m (e * π) := by
  simp [t, map_sum, Equiv.Perm.mul_apply]

/-- The universal resolvent `∏_π (T - t(π))`. -/
def Φ : (RootRing m)[X] := ∏ π : Equiv.Perm (Fin m), (X - C (t m π))

/-- The universal discriminant `∏_{π ≠ π'} (t(π) - t(π'))`. -/
def Δ : RootRing m := ∏ π : Equiv.Perm (Fin m), ∏ π' ∈ univ.erase π, (t m π - t m π')

/-- The universal Lagrange-type polynomial with `R_τ(t(π)) = Δ · t(π τ)`. -/
def R (τ : Equiv.Perm (Fin m)) : (RootRing m)[X] :=
  ∑ π : Equiv.Perm (Fin m), C (t m (π * τ) * ∏ ρ ∈ univ.erase π, ∏ ρ' ∈ univ.erase ρ,
    (t m ρ - t m ρ')) * ∏ π' ∈ univ.erase π, (X - C (t m π'))

/-- Reindexing by left multiplication by `e`: the product of `F` over the permutations other than
`e π` equals the product of `F (e ρ)` over the permutations `ρ` other than `π`. -/
theorem prod_erase_mul_left {M : Type*} [CommMonoid M] (e π : Equiv.Perm (Fin m))
    (F : Equiv.Perm (Fin m) → M) :
    ∏ ρ ∈ univ.erase (e * π), F ρ = ∏ ρ ∈ univ.erase π, F (e * ρ) := by
  refine Finset.prod_nbij' (e⁻¹ * ·) (e * ·) ?_ ?_ ?_ ?_ ?_ <;> intro x hx
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hx ⊢
    exact fun h => hx (by rw [← h]; group)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hx ⊢
    exact fun h => hx (mul_left_cancel h)
  · simp
  · simp
  · simp

/-- The universal discriminant with the factor of index `π` removed. -/
def discOff (π : Equiv.Perm (Fin m)) : RootRing m :=
  ∏ ρ ∈ univ.erase π, ∏ ρ' ∈ univ.erase ρ, (t m ρ - t m ρ')

/-- The Lagrange basis numerator `∏_{π' ≠ π} (T - t(π'))`. -/
def lagNum (π : Equiv.Perm (Fin m)) : (RootRing m)[X] :=
  ∏ π' ∈ univ.erase π, (X - C (t m π'))

/-- Permuting the universal roots by `e` sends `discOff m π` to `discOff m (e * π)`. -/
theorem rename_discOff (e π : Equiv.Perm (Fin m)) :
    MvPolynomial.rename e (discOff m π) = discOff m (e * π) := by
  simp only [discOff, map_prod, map_sub, rename_t]
  rw [prod_erase_mul_left]
  refine Finset.prod_congr rfl fun ρ _ => ?_
  rw [prod_erase_mul_left]

/-- Permuting the universal roots by `e` sends `lagNum m π` to `lagNum m (e * π)`. -/
theorem map_rename_lagNum (e π : Equiv.Perm (Fin m)) :
    (lagNum m π).map (MvPolynomial.rename e).toRingHom = lagNum m (e * π) := by
  simp only [lagNum, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_t]
  rw [prod_erase_mul_left]

/-- The universal resolvent `Φ m` is invariant under permutations of the universal roots. -/
theorem map_rename_Φ (e : Equiv.Perm (Fin m)) :
    (Φ m).map (MvPolynomial.rename e).toRingHom = Φ m := by
  simp only [Φ, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, rename_t]
  exact Fintype.prod_equiv (Equiv.mulLeft e) _ _ (fun _ => rfl)

/-- The universal discriminant `Δ m` is invariant under permutations of the universal roots. -/
theorem rename_Δ (e : Equiv.Perm (Fin m)) : MvPolynomial.rename e (Δ m) = Δ m := by
  simp only [Δ, map_prod, map_sub, rename_t]
  exact Fintype.prod_equiv (Equiv.mulLeft e) _ _ fun π => (prod_erase_mul_left m e π
    (fun π' => t m (e * π) - t m π')).symm

/-- `R m τ = ∑_π t(π τ) · discOff m π · lagNum m π`. -/
theorem R_eq (τ : Equiv.Perm (Fin m)) :
    R m τ = ∑ π, C (t m (π * τ) * discOff m π) * lagNum m π := rfl

/-- The universal Lagrange-type polynomial `R m τ` is invariant under permutations of the
universal roots. -/
theorem map_rename_R (e τ : Equiv.Perm (Fin m)) :
    (R m τ).map (MvPolynomial.rename e).toRingHom = R m τ := by
  rw [R_eq, Polynomial.map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun π => ?_
  rw [Polynomial.map_mul, map_C, map_rename_lagNum]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, rename_t,
    rename_discOff, Equiv.coe_mulLeft, mul_assoc]

/-- Every coefficient of the universal resolvent `Φ m` is symmetric in the universal roots. -/
theorem isSymmetric_coeff_Φ (k : ℕ) : (Φ m |>.coeff k).IsSymmetric := fun e => by
  have := congrArg (fun P => P.coeff k) (map_rename_Φ m e)
  simpa using this

/-- The universal discriminant `Δ m` is symmetric in the universal roots. -/
theorem isSymmetric_Δ : (Δ m).IsSymmetric := rename_Δ m

/-- Every coefficient of `R m τ` is symmetric in the universal roots. -/
theorem isSymmetric_coeff_R (τ : Equiv.Perm (Fin m)) (k : ℕ) : ((R m τ).coeff k).IsSymmetric :=
  fun e => by
    have := congrArg (fun P => P.coeff k) (map_rename_R m e τ)
    simpa using this

/-- Write a symmetric polynomial in the universal roots as a polynomial in the elementary
symmetric polynomials (the fundamental theorem of symmetric polynomials). -/
def desym (s : RootRing m) (hs : s.IsSymmetric) : MvPolynomial (Fin m) (CoeffRing m) :=
  (MvPolynomial.esymmAlgEquiv (Fin m) (CoeffRing m) (Fintype.card_fin m)).symm ⟨s, hs⟩

/-- Substituting the elementary symmetric polynomials into `desym m s hs` recovers `s`. -/
theorem aeval_desym (s : RootRing m) (hs : s.IsSymmetric) :
    MvPolynomial.aeval (fun i : Fin m => MvPolynomial.esymm (Fin m) (CoeffRing m) (i + 1))
      (desym m s hs) = s := by
  rw [← MvPolynomial.esymmAlgHom_apply]
  show ((MvPolynomial.esymmAlgEquiv (Fin m) (CoeffRing m) (Fintype.card_fin m))
    ((MvPolynomial.esymmAlgEquiv (Fin m) (CoeffRing m) (Fintype.card_fin m)).symm ⟨s, hs⟩)).val = s
  rw [AlgEquiv.apply_symm_apply]

variable {m} {A B : Type*} [CommRing A] [CommRing B]

/-- Specialize the elementary symmetric polynomials to the signed coefficients of `f` and keep the
coefficients of the linear form as variables. -/
def κ (f : A[X]) : MvPolynomial (Fin m) (CoeffRing m) →+* MvPolynomial (Fin m) A :=
  MvPolynomial.eval₂Hom (MvPolynomial.map (Int.castRingHom A))
    (fun j : Fin m => MvPolynomial.C ((-1) ^ ((j : ℕ) + 1) * f.coeff (m - ((j : ℕ) + 1))))

/-- Evaluation of the universal roots at `b` and of the universal coefficients at `ψ ∘ c`. -/
def evalRoot (ψ : A →+* B) (c : Fin m → A) (b : Fin m → B) : RootRing m →+* B :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (Int.castRingHom B) fun i => ψ (c i)) b

/-- `evalRoot ψ c b` sends `t(π)` to `∑ᵢ ψ (c i) * b (π i)`. -/
theorem evalRoot_t (ψ : A →+* B) (c : Fin m → A) (b : Fin m → B) (π : Equiv.Perm (Fin m)) :
    evalRoot ψ c b (t m π) = ∑ i, ψ (c i) * b (π i) := by
  simp [evalRoot, t]

/-- Evaluating the `n`-th elementary symmetric polynomial at `b` gives the `n`-th elementary
symmetric function of the values of `b`. -/
theorem eval₂_esymm {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Fintype σ]
    (g : R →+* S) (b : σ → S) (n : ℕ) :
    MvPolynomial.eval₂ g b (MvPolynomial.esymm σ R n) = (univ.val.map b).esymm n := by
  simp_rw [MvPolynomial.esymm, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_prod,
    MvPolynomial.eval₂_X, Finset.esymm_map_val]

/-- **The specialization of a symmetric function.** If `f` maps to `∏ (X - b i)`, then evaluating
the specialization of a symmetric polynomial `s` at `c` is evaluating `s` at the roots `b`. -/
theorem map_eval_κ_desym (f : A[X]) (ψ : A →+* B) (b : Fin m → B)
    (hb : f.map ψ = ∏ i, (X - C (b i))) (c : Fin m → A) (s : RootRing m) (hs : s.IsSymmetric) :
    ψ (MvPolynomial.eval c (κ f (desym m s hs))) = evalRoot ψ c b s := by
  conv_rhs => rw [← aeval_desym m s hs]
  generalize desym m s hs = P
  have hγ : ∀ r : CoeffRing m, ψ (MvPolynomial.eval₂ (Int.castRingHom A) c r) =
      MvPolynomial.eval₂ (Int.castRingHom B) (fun i => ψ (c i)) r := by
    intro r
    rw [MvPolynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  have hvieta : ∀ j : Fin m, ψ ((-1) ^ ((j : ℕ) + 1) * f.coeff (m - ((j : ℕ) + 1))) =
      (univ.val.map b).esymm ((j : ℕ) + 1) := by
    intro j
    have hcoeff := congrArg (fun P => P.coeff (m - ((j : ℕ) + 1))) hb
    simp only [coeff_map] at hcoeff
    rw [Finset.prod_eq_multiset_prod] at hcoeff
    rw [show (univ.val.map fun i => X - C (b i)) = (univ.val.map b).map (fun t => X - C t) by
      rw [Multiset.map_map]; rfl] at hcoeff
    rw [Multiset.prod_X_sub_C_coeff _ (by simp)] at hcoeff
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hcoeff
    have hk : m - (m - ((j : ℕ) + 1)) = (j : ℕ) + 1 := by omega
    rw [hk] at hcoeff
    rw [map_mul, hcoeff, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  induction P using MvPolynomial.induction_on with
  | C a => simpa [κ, evalRoot] using hγ a
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X]
    congr 1
    simp only [κ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_C, evalRoot,
      MvPolynomial.coe_eval₂Hom, eval₂_esymm, hvieta]

variable (m) in
/-- The universal resolvent `Φ m` is monic. -/
theorem monic_Φ : (Φ m).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

variable (m) in
/-- The universal resolvent `Φ m` has degree `m !`. -/
theorem natDegree_Φ : (Φ m).natDegree = m ! := by
  rw [Φ, natDegree_prod_of_monic _ _ fun π _ => monic_X_sub_C _]
  simp [Fintype.card_perm]

variable (m) in
/-- The universal Lagrange-type polynomial `R m τ` has degree at most `m !`. -/
theorem natDegree_R_le (τ : Equiv.Perm (Fin m)) : (R m τ).natDegree ≤ m ! := by
  rw [R_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun π _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [lagNum, natDegree_prod_of_monic _ _ fun π _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact Nat.sub_le _ _

variable (m) in
/-- `Δ m` is the product of the factor `∏_{π' ≠ π} (t(π) - t(π'))` of index `π` and
`discOff m π`. -/
theorem Δ_eq_mul_discOff (π : Equiv.Perm (Fin m)) :
    Δ m = (∏ π' ∈ univ.erase π, (t m π - t m π')) * discOff m π := by
  rw [Δ, discOff, ← Finset.mul_prod_erase _ _ (Finset.mem_univ π)]

variable (m) in
/-- `R_τ(t(π)) = Δ · t(π τ)` for the universal polynomials. -/
theorem eval_R (τ π : Equiv.Perm (Fin m)) : (R m τ).eval (t m π) = Δ m * t m (π * τ) := by
  rw [R_eq, eval_finset_sum, Finset.sum_eq_single π]
  · rw [eval_mul, eval_C, lagNum, eval_prod, Δ_eq_mul_discOff m π]
    simp only [eval_sub, eval_X, eval_C]
    ring
  · intro ρ _ hρ
    rw [eval_mul, lagNum, eval_prod, Finset.prod_eq_zero (i := π)
      (Finset.mem_erase.mpr ⟨Ne.symm hρ, Finset.mem_univ π⟩) (by simp), mul_zero]
  · intro h; exact absurd (Finset.mem_univ π) h

/-- The specialization of a universal polynomial with symmetric coefficients of degree at most
`m !`. -/
def specPoly (f : A[X]) (c : Fin m → A) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) : A[X] :=
  ∑ k ∈ range (m ! + 1), C (MvPolynomial.eval c (κ f (desym m _ (hP k)))) * X ^ k

/-- If `f` maps to `∏ (X - b i)` under `ψ`, then the image under `ψ` of `specPoly f c P hP` is
`P` with its coefficients evaluated by `evalRoot ψ c b`. -/
theorem map_specPoly (f : A[X]) (ψ : A →+* B) (b : Fin m → B)
    (hb : f.map ψ = ∏ i, (X - C (b i))) (c : Fin m → A) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) (hdeg : P.natDegree ≤ m !) :
    (specPoly f c P hP).map ψ = P.map (evalRoot ψ c b) := by
  rw [specPoly, Polynomial.map_sum]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    map_eval_κ_desym f ψ b hb c]
  conv_rhs => rw [(P.map (evalRoot ψ c b)).as_sum_range' (m ! + 1)
    ((natDegree_map_le).trans_lt (Nat.lt_succ_of_le hdeg))]
  simp [coeff_map, C_mul_X_pow_eq_monomial]

/-- The `k`-th coefficient of `specPoly f c P hP`. -/
private theorem coeff_specPoly (f : A[X]) (c : Fin m → A) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) (k : ℕ) :
    (specPoly f c P hP).coeff k =
      if k ∈ range (m ! + 1) then MvPolynomial.eval c (κ f (desym m _ (hP k))) else 0 := by
  simp only [specPoly, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

end GaloisResolvent

open GaloisResolvent

variable {m : ℕ} {A B : Type*} [CommRing A] [CommRing B]

/-- The **Galois resolvent** `Φ(T) = ∏_π (T - ∑ᵢ cᵢ b_{π i})` of `f` for the linear form with
coefficients `c`, where the `b i` are the roots of `f`; its coefficients are polynomials in the
coefficients of `f` and in `c`, by the fundamental theorem of symmetric polynomials. -/
def galoisResolvent (f : A[X]) (c : Fin m → A) : A[X] :=
  specPoly f c (Φ m) (isSymmetric_coeff_Φ m)

variable (m) in
/-- The discriminant of the Galois resolvent as a polynomial in the coefficients `c` of the linear
form. -/
def resolventDiscPoly (f : A[X]) : MvPolynomial (Fin m) A :=
  κ f (desym m (Δ m) (isSymmetric_Δ m))

/-- The **resolvent discriminant** `∏_{π ≠ π'} (t(π) - t(π'))`. -/
def resolventDisc (f : A[X]) (c : Fin m → A) : A :=
  MvPolynomial.eval c (resolventDiscPoly m f)

/-- The **Lagrange-type polynomial** `R_τ`, with `R_τ(t(π)) = Δ · t(π τ)`. -/
def resolventPerm (f : A[X]) (c : Fin m → A) (τ : Equiv.Perm (Fin m)) : A[X] :=
  specPoly f c (R m τ) (isSymmetric_coeff_R m τ)

/-- The twisted composite `Δ^{deg Ψ} Ψ^{fr}(R / Δ)`, written without denominators. -/
def twistedComp (fr : A →+* A) (Ψ : A[X][X]) (R : A[X][X]) (Δ : A[X]) : A[X][X] :=
  ∑ k ∈ Finset.range (Ψ.natDegree + 1), C (Δ ^ (Ψ.natDegree - k) * (Ψ.coeff k).map fr) * R ^ k

/-- If `f` maps to `∏ (X - b i)` under `ψ`, then with `t(π) = ∑ᵢ ψ (c i) * b (π i)` the image of
`galoisResolvent f c` is `∏_π (X - t(π))`, the image of `resolventDisc f c` is
`Δ = ∏_{π ≠ π'} (t(π) - t(π'))`, and the image of `resolventPerm f c τ` takes the value
`Δ · t(π τ)` at `t(π)`. -/
theorem galoisResolvent_spec (f : A[X]) (c : Fin m → A) (ψ : A →+* B) (b : Fin m → B)
    (hb : f.map ψ = ∏ i, (X - C (b i))) :
    (galoisResolvent f c).map ψ = ∏ π : Equiv.Perm (Fin m), (X - C (∑ i, ψ (c i) * b (π i))) ∧
      ψ (resolventDisc f c) = ∏ π : Equiv.Perm (Fin m), ∏ π' ∈ Finset.univ.erase π,
        ((∑ i, ψ (c i) * b (π i)) - ∑ i, ψ (c i) * b (π' i)) ∧
      ∀ τ π : Equiv.Perm (Fin m), ((resolventPerm f c τ).map ψ).eval (∑ i, ψ (c i) * b (π i)) =
        ψ (resolventDisc f c) * ∑ i, ψ (c i) * b ((π * τ) i) := by
  have hΔ : ψ (resolventDisc f c) = evalRoot ψ c b (Δ m) := map_eval_κ_desym f ψ b hb c _ _
  refine ⟨?_, ?_, fun τ π => ?_⟩
  · rw [galoisResolvent, map_specPoly f ψ b hb c _ _ (natDegree_Φ m).le, Φ, Polynomial.map_prod]
    simp [evalRoot_t]
  · rw [hΔ, Δ]; simp [evalRoot_t]
  · rw [resolventPerm, map_specPoly f ψ b hb c _ _ (natDegree_R_le m τ), ← evalRoot_t ψ c b π,
      eval_map, eval₂_at_apply, eval_R, map_mul, hΔ, evalRoot_t]

/-- The Galois resolvent `galoisResolvent f c` is monic. -/
theorem galoisResolvent_monic (f : A[X]) (c : Fin m → A) : (galoisResolvent f c).Monic := by
  nontriviality A
  have hdeg : (galoisResolvent f c).natDegree ≤ m ! := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [galoisResolvent, coeff_specPoly, if_neg (by simpa using hk)]
  refine monic_of_natDegree_le_of_coeff_eq_one _ hdeg ?_
  rw [galoisResolvent, coeff_specPoly, if_pos (by simp)]
  have h1 : (Φ m).coeff (m !) = 1 := by
    rw [← natDegree_Φ m]; exact monic_Φ m
  have : desym m _ (isSymmetric_coeff_Φ m (m !)) = 1 := by
    rw [show desym m _ (isSymmetric_coeff_Φ m (m !)) = desym m 1 MvPolynomial.IsSymmetric.one
      by simp only [desym, h1]]
    simp only [desym]
    exact (MvPolynomial.esymmAlgEquiv (Fin m) (CoeffRing m) (Fintype.card_fin m)).symm.map_one
  rw [this, map_one, map_one]

namespace GaloisResolvent

/-- Evaluating a multivariate polynomial at polynomials of degree at most `d`, with constant
coefficients, gives a polynomial of degree at most `totalDegree * d`. -/
theorem natDegree_eval₂_le {σ S R : Type*} [CommSemiring S] [CommSemiring R] (g : S →+* R[X])
    (hg : ∀ s, (g s).natDegree = 0) (x : σ → R[X]) (d : ℕ) (hx : ∀ i, (x i).natDegree ≤ d)
    (P : MvPolynomial σ S) : (MvPolynomial.eval₂ g x P).natDegree ≤ P.totalDegree * d := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun α hα => ?_
  refine (natDegree_mul_le).trans ?_
  rw [hg, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ α.support, (x i ^ α i).natDegree ≤ ∑ i ∈ α.support, α i * d :=
        Finset.sum_le_sum fun i _ => (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hx i))
    _ = (α.sum fun _ e => e) * d := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ P.totalDegree * d := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hα)

/-- If the coefficients of `f ∈ R[X][X]` have degree at most `d`, then evaluating `κ f P` at
constants `C (c i)` gives a polynomial of degree at most `P.totalDegree * d`. -/
theorem natDegree_eval_κ_le {R : Type*} [CommRing R] (f : R[X][X]) (c : Fin m → R) (d : ℕ)
    (hf : ∀ j, (f.coeff j).natDegree ≤ d) (P : MvPolynomial (Fin m) (CoeffRing m)) :
    (MvPolynomial.eval (fun i => C (c i)) (κ f P)).natDegree ≤ P.totalDegree * d := by
  rw [κ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  refine natDegree_eval₂_le _ (fun r => ?_) _ d (fun j => ?_) P
  · have : (MvPolynomial.eval fun i => C (c i)) (MvPolynomial.map (Int.castRingHom R[X]) r) =
        C (MvPolynomial.eval₂ (Int.castRingHom R) c r) := by
      rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂]
      congr 1
    simp only [RingHom.comp_apply]
    rw [this, natDegree_C]
  simp only [Function.comp_apply, MvPolynomial.eval_C]
  refine (natDegree_mul_le).trans ?_
  rw [show ((-1 : R[X]) ^ ((j : ℕ) + 1)) = C ((-1) ^ ((j : ℕ) + 1)) by simp, natDegree_C, zero_add]
  exact hf _

/-- The coefficients of `specPoly` at constant `c` have degree at most `S * d`, if the total
degrees of the `desym` of the coefficients of `P` are at most `S`. -/
private theorem natDegree_coeff_specPoly_le {R : Type*} [CommRing R] (f : R[X][X]) (c : Fin m → R)
    (d : ℕ) (hf : ∀ j, (f.coeff j).natDegree ≤ d) (P : (RootRing m)[X])
    (hP : ∀ k, (P.coeff k).IsSymmetric) (S : ℕ)
    (hS : ∀ k ∈ range (m ! + 1), (desym m _ (hP k)).totalDegree ≤ S) (k : ℕ) :
    ((specPoly f (fun i => C (c i)) P hP).coeff k).natDegree ≤ S * d := by
  rw [coeff_specPoly]
  split_ifs with hk
  · exact (natDegree_eval_κ_le f c d hf _).trans (Nat.mul_le_mul_right _ (hS k hk))
  · simp

end GaloisResolvent

open GaloisResolvent in
/-- There is a bound `D`, depending only on `m` and `d`, such that for every monic `f ∈ R[X][X]`
of degree `m` whose coefficients have degree at most `d` and every `c` with constant coordinates,
the coefficients of `galoisResolvent f c`, the discriminant `resolventDisc f c`, and each
`resolventPerm f c τ` and its coefficients have degree at most `D`. -/
theorem exists_natDegree_resolvent_le (m d : ℕ) : ∃ D : ℕ, ∀ (R : Type*) [CommRing R]
    (f : R[X][X]) (c : Fin m → R), f.Monic → f.natDegree = m → (∀ j, (f.coeff j).natDegree ≤ d) →
      (∀ k, ((galoisResolvent f (fun i => C (c i))).coeff k).natDegree ≤ D) ∧
      (resolventDisc f (fun i => C (c i))).natDegree ≤ D ∧
      ∀ τ, (resolventPerm f (fun i => C (c i)) τ).natDegree ≤ D ∧
        ∀ k, ((resolventPerm f (fun i => C (c i)) τ).coeff k).natDegree ≤ D := by
  classical
  let S₁ := ∑ k ∈ range (m ! + 1), (desym m _ (isSymmetric_coeff_Φ m k)).totalDegree
  let S₂ := (desym m _ (isSymmetric_Δ m)).totalDegree
  let S₃ := ∑ τ : Equiv.Perm (Fin m), ∑ k ∈ range (m ! + 1),
    (desym m _ (isSymmetric_coeff_R m τ k)).totalDegree
  refine ⟨m ! + (S₁ + S₂ + S₃) * d, fun R _ f c _ _ hf =>
    ⟨fun k => ?_, ?_, fun τ => ⟨?_, fun k => ?_⟩⟩⟩
  · refine (natDegree_coeff_specPoly_le f c d hf _ _ S₁ (fun k hk => ?_) k).trans ?_
    · exact Finset.single_le_sum (f := fun k => (desym m _ (isSymmetric_coeff_Φ m k)).totalDegree)
        (fun _ _ => Nat.zero_le _) hk
    · nlinarith
  · rw [resolventDisc, resolventDiscPoly]
    refine (natDegree_eval_κ_le f c d hf _).trans ?_
    nlinarith
  · rw [resolventPerm, specPoly]
    refine (natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.mp hk
    omega
  · refine (natDegree_coeff_specPoly_le f c d hf _ _ S₃ (fun k hk => ?_) k).trans ?_
    · refine le_trans (Finset.single_le_sum (f := fun k =>
        (desym m _ (isSymmetric_coeff_R m τ k)).totalDegree) (fun _ _ => Nat.zero_le _) hk)
        (Finset.single_le_sum (f := fun τ => ∑ k ∈ range (m ! + 1),
          (desym m _ (isSymmetric_coeff_R m τ k)).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ τ))
    · nlinarith

namespace GaloisResolvent

/-- Specializing along `f` viewed with constant coefficients in `MvPolynomial (Fin m) A` and then
evaluating at the variables gives the specialization `κ f P`. -/
theorem eval_X_κ_map_C {A : Type*} [CommRing A] (f : A[X])
    (P : MvPolynomial (Fin m) (CoeffRing m)) :
    MvPolynomial.eval MvPolynomial.X (κ (f.map (MvPolynomial.C : A →+* MvPolynomial (Fin m) A)) P) =
      κ f P := by
  rw [κ, κ, MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => by simp)
    simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C]
    rfl
  · funext j; simp [coeff_map]

/-- Mapping the coefficients along an injective ring homomorphism preserves the total degree. -/
theorem totalDegree_map_of_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {g : R →+* S} (hg : Function.Injective g) (p : MvPolynomial σ R) :
    (MvPolynomial.map g p).totalDegree = p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective _ hg]

end GaloisResolvent

open GaloisResolvent in
/-- For a monic `f` of degree `m` over a domain, separable over the fraction field, and a finite
set `S` with more than `(m !) ^ 2` elements, some `c` with coordinates in `S` has
`resolventDisc f c ≠ 0`. -/
theorem exists_resolventDisc_ne_zero {A : Type*} [CommRing A] [IsDomain A] (f : A[X])
    (hf : f.Monic) (hm : f.natDegree = m)
    (hsep : (f.map (algebraMap A (FractionRing A))).Separable) (S : Finset A)
    (hS : (m !) ^ 2 < S.card) :
    ∃ c : Fin m → A, (∀ i, c i ∈ S) ∧ resolventDisc f c ≠ 0 := by
  classical
  let K := FractionRing A
  let L := SplittingField (f.map (algebraMap A K))
  let fL := f.map (algebraMap A L)
  have hfL : fL = (f.map (algebraMap A K)).map (algebraMap K L) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hsplit : Splits fL := hfL ▸ SplittingField.splits _
  have hsepL : fL.Separable := hfL ▸ hsep.map
  have hnodup := nodup_roots hsepL
  have hcard : fL.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
      show fL.natDegree = f.natDegree from hf.natDegree_map _, hm]
  let e : fL.roots.toFinset ≃ Fin m := Fintype.equivFinOfCardEq (by simpa using hcard)
  let b : Fin m → L := fun i => (e.symm i : L)
  have hbinj : Function.Injective b := fun i j h => e.symm.injective (Subtype.ext h)
  have hb : fL = ∏ i, (X - C (b i)) := by
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic (hf.map _)]
    rw [show fL.roots = fL.roots.toFinset.val by
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup], ← Finset.prod_eq_multiset_prod,
      ← Finset.prod_coe_sort]
    exact Fintype.prod_equiv e _ _ fun x => by simp [b]
  let A' := MvPolynomial (Fin m) A
  let ψ : A' →+* MvPolynomial (Fin m) L := MvPolynomial.map (algebraMap A L)
  have hAL : Function.Injective (algebraMap A L) := IsScalarTower.algebraMap_eq A K L ▸
    (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  let f' : A'[X] := f.map MvPolynomial.C
  have hb' : f'.map ψ = ∏ i, (X - C (MvPolynomial.C (b i))) := by
    have : f'.map ψ = fL.map MvPolynomial.C := by
      simp only [f', fL, Polynomial.map_map]; congr 1; exact MvPolynomial.map_comp_C _
    rw [this, hb, Polynomial.map_prod]; simp
  have hQ := (galoisResolvent_spec f' MvPolynomial.X ψ _ hb').2.1
  have hQeq : resolventDisc f' MvPolynomial.X = resolventDiscPoly m f := eval_X_κ_map_C f _
  rw [hQeq] at hQ
  have hfac : ∀ π : Equiv.Perm (Fin m), ∀ π' ∈ Finset.univ.erase π,
      ((∑ i, ψ (MvPolynomial.X i) * MvPolynomial.C (b (π i))) -
        ∑ i, ψ (MvPolynomial.X i) * MvPolynomial.C (b (π' i))) =
      ∑ i, MvPolynomial.C (b (π i) - b (π' i)) * MvPolynomial.X i := by
    intro π π' _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ψ (MvPolynomial.X i) = MvPolynomial.X i from MvPolynomial.map_X _ _, map_sub]
    ring
  have hlin : ∀ π : Equiv.Perm (Fin m), ∀ π' ∈ Finset.univ.erase π,
      (∑ i, MvPolynomial.C (b (π i) - b (π' i)) * MvPolynomial.X i : MvPolynomial (Fin m) L) ≠ 0 ∧
      (∑ i, MvPolynomial.C (b (π i) - b (π' i)) * MvPolynomial.X i :
        MvPolynomial (Fin m) L).totalDegree ≤ 1 := by
    intro π π' hπ'
    have hne : π' ≠ π := (Finset.mem_erase.mp hπ').1
    obtain ⟨i, hi⟩ : ∃ i, π i ≠ π' i := by
      by_contra! h; exact hne (Equiv.ext fun i => (h i).symm)
    refine ⟨fun h0 => ?_, ?_⟩
    · have := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h0
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X',
        MvPolynomial.coeff_zero, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      exact hi (hbinj (sub_eq_zero.mp this))
    · refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hQ0 : resolventDiscPoly m f ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hQ
    refine (Finset.prod_ne_zero_iff.mpr fun π _ => Finset.prod_ne_zero_iff.mpr fun π' hπ' => ?_)
      hQ.symm
    rw [hfac π π' hπ']; exact (hlin π π' hπ').1
  have hdeg : (resolventDiscPoly m f).totalDegree < S.card := by
    have hmap : (ψ (resolventDiscPoly m f)).totalDegree = (resolventDiscPoly m f).totalDegree :=
      totalDegree_map_of_injective hAL _
    rw [← hmap, hQ]
    refine lt_of_le_of_lt ?_ hS
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun π _ => ?_).trans (le_of_eq (show ∑ _π : Equiv.Perm (Fin m), m ! =
        (m !) ^ 2 by simp [Fintype.card_perm, sq])))
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun π' hπ' => ?_).trans (show ∑ _π' ∈ univ.erase π, 1 ≤ (m !) by
      simp [Finset.card_erase_of_mem (Finset.mem_univ π), Fintype.card_perm])
    rw [hfac π π' hπ']; exact (hlin π π' hπ').2
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hQ0 S
  by_contra! hall
  have hfilter : ({x ∈ Fintype.piFinset fun _ : Fin m => S |
      MvPolynomial.eval x (resolventDiscPoly m f) = 0} : Finset (Fin m → A)) =
      Fintype.piFinset fun _ => S :=
    Finset.filter_true_of_mem fun x hx => hall x (Fintype.mem_piFinset.mp hx)
  rw [hfilter, Fintype.card_piFinset_const, Nat.cast_pow] at hsz
  have hSpos : (0 : ℚ≥0) < S.card := by exact_mod_cast (Nat.zero_le _).trans_lt hS
  rw [div_self (pow_ne_zero _ hSpos.ne'), le_div_iff₀ hSpos, one_mul] at hsz
  exact absurd hsz (not_le.mpr (mod_cast hdeg))

end Polynomial

end -- original noncomputable section

end CurveSource04

-- Source: StacksFrontier/FieldTheory/GaloisResolventFactors.lean
section CurveSource05
/-!
# The factors of the Galois resolvent and the twisted count

Let `K` be a field and `f ∈ K[X][Y]` monic of `Y`-degree `m`, irreducible and separable over
`K(X)`. Let `fr` be a ring automorphism of `K` fixing `f` (coefficientwise) and the coefficients
`c` of a linear form whose resolvent discriminant does not vanish. The Galois resolvent of `f`
factors over `K[X]` into the minimal polynomials `Ψ` of the values `t(π)`, one for each orbit of
the Galois group `G` of `f` over `K(X)`. Twisting by `fr` permutes the roots of `f` by a
permutation `π_σ`, and

* the permutations `τ` with `Ψ ∣ Ψ^{fr}(R_τ / Δ)` number `m !` in total, `|G|` for each factor;
* their fixed points number `m !` in total, by a twisted Burnside count.

## Main results

* `Polynomial.GaloisResolventFactors.sum_card_fixed_mul`: twisted Burnside.
* `Polynomial.exists_factors_galoisResolvent`: the factorization and the two counts.
-/

open Polynomial Finset Nat

namespace Polynomial

namespace GaloisResolventFactors

/-- Conjugating a permutation does not change its number of fixed points. -/
theorem card_fixed_conj {n : ℕ} (α ρ : Equiv.Perm (Fin n)) :
    (univ.filter fun i => (ρ⁻¹ * α * ρ) i = i).card = (univ.filter fun i => α i = i).card := by
  refine Finset.card_bij (fun i _ ↦ ρ i) (fun i hi ↦ ?_) (fun i _ j _ h ↦ ρ.injective h)
    (fun j hj ↦ ⟨ρ⁻¹ j, ?_, by simp⟩)
  · have hi' := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [Equiv.Perm.mul_apply] using congrArg ρ hi'
  · have hj' := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [Equiv.Perm.mul_apply, hj']

/-- **Twisted Burnside.** If a finite group acts transitively on `Fin n` (`n > 0`) through `σ`,
then for every permutation `π` the elements `π σ(h)` have `|H|` fixed points in total. -/
theorem sum_card_fixed_mul {H : Type*} [Group H] [Fintype H] {n : ℕ} (hn : 0 < n)
    (σ : H →* Equiv.Perm (Fin n)) (htrans : ∀ i j, ∃ h, σ h i = j) (π : Equiv.Perm (Fin n)) :
    ∑ h : H, (univ.filter fun i => (π * σ h) i = i).card = Fintype.card H := by
  classical
  have hfib : ∀ i j, n * (univ.filter fun h : H ↦ σ h i = j).card = Fintype.card H := by
    intro i j
    have hsize : ∀ j', (univ.filter fun h : H ↦ σ h i = j').card =
        (univ.filter fun h : H ↦ σ h i = i).card := by
      intro j'
      obtain ⟨g, hg⟩ := htrans i j'
      refine Finset.card_bij (fun h _ ↦ g⁻¹ * h) (fun h hh ↦ ?_) (fun a _ b _ hab ↦ ?_)
        (fun h hh ↦ ⟨g * h, ?_, by simp⟩)
      · have hh' := (Finset.mem_filter.mp hh).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hh', ← hg, map_inv]
        simp [Equiv.Perm.inv_def]
      · simpa using hab
      · have hh' := (Finset.mem_filter.mp hh).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hh', hg]
    have htot : ∑ j' : Fin n, (univ.filter fun h : H ↦ σ h i = j').card = Fintype.card H := by
      rw [← Finset.card_univ, ← Finset.card_eq_sum_card_fiberwise (f := fun h : H ↦ σ h i)
        (fun _ _ ↦ Finset.mem_univ _)]
    simp only [hsize, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
    rw [hsize j, htot]
  have hswap : ∑ h : H, (univ.filter fun i ↦ (π * σ h) i = i).card =
      ∑ i : Fin n, (univ.filter fun h : H ↦ σ h i = π⁻¹ i).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq]
    congr
  rw [hswap]
  have : ∀ i : Fin n, (univ.filter fun h : H ↦ σ h i = π⁻¹ i).card = Fintype.card H / n :=
    fun i ↦ by rw [← hfib i (π⁻¹ i), Nat.mul_div_cancel_left _ hn]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h0 := hfib ⟨0, hn⟩ ⟨0, hn⟩
  rw [← h0, Nat.mul_div_cancel_left _ hn]

variable {K : Type*} [Field K]

/-- An element `x` of `L` lies in the root set of `p` exactly when it is a root of the image of
`p` in `L[X]`. -/
theorem mem_rootSet_iff_mem_roots_map {F L : Type*} [Field F] [Field L] [Algebra F L]
    (p : F[X]) (x : L) : x ∈ p.rootSet L ↔ x ∈ (p.map (algebraMap F L)).roots := by
  classical
  rw [rootSet_def, Finset.mem_coe, aroots_def, Multiset.mem_toFinset]

/-- The roots of a monic separable `f ∈ K[X][Y]` in the splitting field of its image over `K(X)`,
labelled by `Fin m`. -/
theorem exists_roots_labelling {m : ℕ} (f : K[X][X]) (hf : f.Monic) (hm : f.natDegree = m)
    (hsep : (f.map (algebraMap K[X] (FractionRing K[X]))).Separable) :
    ∃ e : Fin m ≃ (f.map (algebraMap K[X] (FractionRing K[X]))).rootSet
        (f.map (algebraMap K[X] (FractionRing K[X]))).SplittingField,
      f.map (algebraMap K[X] (f.map (algebraMap K[X] (FractionRing K[X]))).SplittingField) =
        ∏ i, (X - C (e i : (f.map (algebraMap K[X] (FractionRing K[X]))).SplittingField)) := by
  classical
  set F := FractionRing K[X]
  set fF := f.map (algebraMap K[X] F)
  set L := fF.SplittingField
  have hsplit : Splits (fF.map (algebraMap F L)) := SplittingField.splits fF
  have hfL : f.map (algebraMap K[X] L) = fF.map (algebraMap F L) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hmon : (f.map (algebraMap K[X] L)).Monic := hf.map _
  have hcard : Fintype.card (fF.rootSet L) = m := by
    rw [card_rootSet_eq_natDegree hsep hsplit, hf.natDegree_map, hm]
  let e : Fin m ≃ fF.rootSet L := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨e, ?_⟩
  have hnodup : (fF.map (algebraMap F L)).roots.Nodup := nodup_roots hsep.map
  rw [hfL, hsplit.eq_prod_roots_of_monic ((hf.map (algebraMap K[X] F)).map (algebraMap F L))]
  rw [show (fF.map (algebraMap F L)).roots = (fF.map (algebraMap F L)).roots.toFinset.val by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup], ← Finset.prod_eq_multiset_prod]
  refine (Finset.prod_bij (fun x hx ↦ e.symm ⟨x, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb h ↦ by simpa using congrArg (fun i ↦ ((e i : _) : L)) h)
    (fun i _ ↦ ⟨(e i : L), ?_, by simp⟩) (fun x hx ↦ by simp)).trans rfl
  · exact (mem_rootSet_iff_mem_roots_map fF x).mpr (Multiset.mem_toFinset.mp hx)
  · exact Multiset.mem_toFinset.mpr ((mem_rootSet_iff_mem_roots_map fF _).mp (e i).2)

/-- `L` with its `F`-algebra structure twisted by a ring endomorphism `tw` of `F`. -/
def TwistedField (F L : Type*) [Field F] [Field L] [Algebra F L] (_tw : F →+* F) : Type _ := L

/-- `TwistedField F L tw` is a field, namely `L`. -/
instance {F L : Type*} [Field F] [Field L] [Algebra F L] (tw : F →+* F) :
    Field (TwistedField F L tw) := inferInstanceAs (Field L)

/-- The `F`-algebra structure on `TwistedField F L tw` given by `algebraMap F L ∘ tw`. -/
instance {F L : Type*} [Field F] [Field L] [Algebra F L] (tw : F →+* F) :
    Algebra F (TwistedField F L tw) := ((algebraMap F L).comp tw).toAlgebra

/-- A ring endomorphism of `F` fixing `p` extends to the splitting field of `p`. -/
theorem exists_ringHom_extend {F L : Type*} [Field F] [Field L] [Algebra F L] (p : F[X])
    [IsSplittingField F L p] (tw : F →+* F) (hp : p.map tw = p) :
    ∃ σt : L →+* L, ∀ x, σt (algebraMap F L x) = algebraMap F L (tw x) := by
  have hspl : Splits (p.map (algebraMap F (TwistedField F L tw))) := by
    show Splits (p.map ((algebraMap F L).comp tw))
    rw [← Polynomial.map_map, hp]
    exact IsSplittingField.splits L p
  let l : L →ₐ[F] TwistedField F L tw := IsSplittingField.lift L p hspl
  exact ⟨l.toRingHom, fun x ↦ l.commutes x⟩

end GaloisResolventFactors

open GaloisResolventFactors in
open scoped Classical in
/-- Let `f ∈ K[X][Y]` be monic of `Y`-degree `m`, irreducible, and separable over `K(X)`, let
`fr` be a ring automorphism of `K` fixing `f` and the coefficients `c`, and suppose
`resolventDisc f c ≠ 0`. Then `galoisResolvent f c` is the product of a finite set `𝒪` of monic
irreducible polynomials `Ψ`, the permutations `τ` with
`Ψ ∣ twistedComp fr Ψ (resolventPerm f c τ) (resolventDisc f c)` number `m !` in total over
`Ψ ∈ 𝒪`, and the fixed points of these permutations also number `m !` in total. -/
theorem exists_factors_galoisResolvent {K : Type*} [Field K] {m : ℕ} (f : K[X][X])
    (hf : f.Monic) (hm : f.natDegree = m) (hirr : Irreducible f)
    (hsep : (f.map (algebraMap K[X] (FractionRing K[X]))).Separable)
    (fr : K ≃+* K) (hfr : f.map (mapRingHom (fr : K →+* K)) = f) (c : Fin m → K)
    (hc : ∀ i, fr (c i) = c i) (hΔ : resolventDisc f (fun i => C (c i)) ≠ 0) :
    ∃ 𝒪 : Finset K[X][X], (∀ Ψ ∈ 𝒪, Ψ.Monic ∧ Irreducible Ψ) ∧
      ∏ Ψ ∈ 𝒪, Ψ = galoisResolvent f (fun i => C (c i)) ∧
      ∑ Ψ ∈ 𝒪, (Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
        Ψ ∣ twistedComp (fr : K →+* K) Ψ (resolventPerm f (fun i => C (c i)) τ)
          (resolventDisc f (fun i => C (c i)))).card = m ! ∧
      ∑ Ψ ∈ 𝒪, ∑ τ ∈ (Finset.univ.filter fun τ : Equiv.Perm (Fin m) =>
        Ψ ∣ twistedComp (fr : K →+* K) Ψ (resolventPerm f (fun i => C (c i)) τ)
          (resolventDisc f (fun i => C (c i)))),
        (Finset.univ.filter fun i => τ i = i).card = m ! := by
  classical
  set c' : Fin m → K[X] := fun i ↦ C (c i)
  set F := FractionRing K[X]
  set fF := f.map (algebraMap K[X] F)
  set L := fF.SplittingField
  set ψ := algebraMap K[X] L
  have hψ : Function.Injective ψ := by
    rw [show ψ = (algebraMap F L).comp (algebraMap K[X] F) from IsScalarTower.algebraMap_eq _ _ _]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective K[X] F)
  have : IsGalois F L := IsGalois.of_separable_splitting_field hsep
  have hm0 : 0 < m := by
    rw [← hm]; exact Nat.pos_of_ne_zero fun h ↦ hirr.not_isUnit (by
      rw [eq_one_of_monic_natDegree_zero hf h]; exact isUnit_one)
  obtain ⟨e, hb⟩ := exists_roots_labelling f hf hm hsep
  set b : Fin m → L := fun i ↦ (e i : L)
  have hbinj : Function.Injective b := fun i j h ↦ e.injective (Subtype.ext h)
  have hirrF : Irreducible fF :=
    (hf.irreducible_iff_irreducible_map_fraction_map).mp hirr
  let G := fF.Gal
  have hbroot : ∀ i, b i ∈ fF.rootSet L := fun i ↦ (e i).2
  let σ : G →* Equiv.Perm (Fin m) :=
    (Equiv.permCongrHom e.symm).toMonoidHom.comp (MulAction.toPermHom G (fF.rootSet L))
  have hσ : ∀ g i, b (σ g i) = g (b i) := fun g i ↦ by
    simp [σ, b, Equiv.permCongrHom_coe, Equiv.permCongr_apply]; rfl
  have hσinj : Function.Injective σ := by
    intro g g' h
    refine Gal.ext fF fun x hx ↦ ?_
    have h1 := hσ g (e.symm ⟨x, hx⟩)
    have h2 := hσ g' (e.symm ⟨x, hx⟩)
    simp only [b, Equiv.apply_symm_apply] at h1 h2
    rw [← h1, ← h2, h]
  have hroot : ∀ i, Polynomial.aeval (b i) fF = 0 := fun i ↦
    (Polynomial.mem_rootSet.mp (hbroot i)).2
  have htrans : ∀ i j, ∃ g, σ g i = j := by
    intro i j
    have hi := minpoly.eq_of_irreducible hirrF (hroot i)
    have hj := minpoly.eq_of_irreducible hirrF (hroot j)
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := L)).mp (hj.symm.trans hi)
    exact ⟨g, hbinj ((hσ g i).trans hg)⟩
  let t : Equiv.Perm (Fin m) → L := fun π ↦ ∑ i, ψ (c' i) * b (π i)
  have hgψ : ∀ (g : G) (x : K[X]), g (ψ x) = ψ x := fun g x ↦ by
    rw [IsScalarTower.algebraMap_apply K[X] F L]; exact g.commutes _
  have htg : ∀ (g : G) π, g (t π) = t (σ g * π) := fun g π ↦ by
    simp only [t, map_sum, map_mul, hgψ, Equiv.Perm.mul_apply, hσ]
  have hΔψ : ψ (resolventDisc f c') ≠ 0 := by
    rw [ne_eq, ← map_zero ψ]; exact fun h0 ↦ hΔ (hψ h0)
  have htinj : Function.Injective t := by
    intro π π' h
    by_contra hne
    have hspec := (galoisResolvent_spec f c' ψ b hb).2.1
    rw [hspec] at hΔψ
    exact (Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hΔψ π (Finset.mem_univ _)) π'
      (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩)) (sub_eq_zero.mpr h)
  have hΦ : (galoisResolvent f c').map ψ = ∏ π, (X - C (t π)) :=
    (galoisResolvent_spec f c' ψ b hb).1
  let frX : K[X] ≃+* K[X] := Polynomial.mapEquiv fr
  let frF : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv frX
  have hfrF : ∀ x : K[X], frF (algebraMap K[X] F x) = algebraMap K[X] F (frX x) :=
    fun x ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap frX x
  have hfF : fF.map (frF : F →+* F) = fF := by
    simp only [fF, Polynomial.map_map]
    have : (frF : F →+* F).comp (algebraMap K[X] F) =
        (algebraMap K[X] F).comp (frX : K[X] →+* K[X]) :=
      RingHom.ext hfrF
    rw [this, ← Polynomial.map_map]
    congr 1
  obtain ⟨σt, hσtF⟩ := exists_ringHom_extend (L := L) fF (frF : F →+* F) hfF
  have hσtψ : ∀ x : K[X], σt (ψ x) = ψ (frX x) := fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K[X] F L, hσtF]
    show algebraMap F L (frF (algebraMap K[X] F x)) = _
    rw [hfrF, ← IsScalarTower.algebraMap_apply]
  have hσtroot : ∀ i, σt (b i) ∈ fF.rootSet L := by
    intro i
    rw [Polynomial.mem_rootSet]
    refine ⟨(hf.map _).ne_zero, ?_⟩
    have h0 := hroot i
    rw [Polynomial.aeval_def] at h0 ⊢
    have hcomp : σt.comp (algebraMap F L) = (algebraMap F L).comp (frF : F →+* F) :=
      RingHom.ext hσtF
    have := congrArg σt h0
    rwa [map_zero, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hfF] at this
  have hπinj : Function.Injective fun i ↦ e.symm ⟨σt (b i), hσtroot i⟩ := by
    intro i j h
    have := congrArg (fun x ↦ ((e x : fF.rootSet L) : L)) h
    simp only [Equiv.apply_symm_apply] at this
    exact hbinj (σt.injective this)
  let πσ : Equiv.Perm (Fin m) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hπinj)
  have hσtb : ∀ i, σt (b i) = b (πσ i) := fun i ↦ by
    simp [πσ, b, Equiv.ofBijective_apply]
  have hσtt : ∀ π, σt (t π) = t (πσ * π) := fun π ↦ by
    simp only [t, map_sum, map_mul, hσtψ, hσtb, Equiv.Perm.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    simp [frX, c', hc]
  have hΦmon : (galoisResolvent f c').Monic := galoisResolvent_monic f c'
  have hint : ∀ π, IsIntegral K[X] (t π) := fun π ↦ ⟨_, hΦmon, by
    rw [← Polynomial.eval_map, hΦ, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ π) (by simp)⟩
  have : Module.IsTorsionFree K[X] L := Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  let Ψ : Equiv.Perm (Fin m) → K[X][X] := fun π ↦ minpoly K[X] (t π)
  have hΨmon : ∀ π, (Ψ π).Monic := fun π ↦ minpoly.monic (hint π)
  have hΨirr : ∀ π, Irreducible (Ψ π) := fun π ↦
    (minpoly.prime_of_isIntegrallyClosed (hint π)).irreducible
  have hΨF : ∀ π, (Ψ π).map (algebraMap K[X] F) = minpoly F (t π) := fun π ↦
    (minpoly.isIntegrallyClosed_eq_field_fractions' F (hint π)).symm
  have hΨL : ∀ π, (Ψ π).map ψ = ∏ g : G, (X - C (t (σ g * π))) := by
    intro π
    set P : L[X] := ∏ g : G, (X - C (t (σ g * π)))
    have hPmon : P.Monic := monic_prod_of_monic _ _ fun g _ ↦ monic_X_sub_C _
    have hN : (Ψ π).map ψ = (minpoly F (t π)).map (algebraMap F L) := by
      rw [← hΨF, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    have hNmon : ((Ψ π).map ψ).Monic := (hΨmon π).map ψ
    have hinjG : Function.Injective fun g : G ↦ t (σ g * π) := fun g g' h ↦
      hσinj (mul_right_cancel (htinj h))
    have hdvd : P ∣ (Ψ π).map ψ := by
      have hle : (Finset.univ.val.map fun g : G ↦ t (σ g * π)) ≤ ((Ψ π).map ψ).roots := by
        refine (Multiset.le_iff_subset (Multiset.Nodup.map hinjG Finset.univ.nodup)).mpr ?_
        intro x hx
        obtain ⟨g, -, rfl⟩ := Multiset.mem_map.mp hx
        rw [mem_roots hNmon.ne_zero, IsRoot, hN, ← htg, eval_map, ← aeval_def]
        rw [show (g : L ≃ₐ[F] L) (t π) = (g : L ≃ₐ[F] L).toAlgHom (t π) from rfl,
          aeval_algHom_apply, minpoly.aeval, map_zero]
      have := (Multiset.prod_X_sub_C_dvd_iff_le_roots hNmon.ne_zero _).mpr hle
      rwa [Multiset.map_map] at this
    have hfix : ∀ n (h : G), (h : L ≃ₐ[F] L) (P.coeff n) = P.coeff n := by
      intro n h
      have : P.map ((h : L ≃ₐ[F] L) : L →+* L) = P := by
        simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
        refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
        simp only [Equiv.coe_mulLeft, RingHom.coe_coe, htg, map_mul, mul_assoc]
      simpa using congrArg (fun Q ↦ Q.coeff n) this
    have hlifts : P ∈ Polynomial.lifts (algebraMap F L) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      exact fun n ↦ (IsGalois.mem_range_algebraMap_iff_fixed (P.coeff n)).mpr fun h ↦ hfix n h
    obtain ⟨Q, hQ, hQdeg, hQmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts hPmon
    have hQroot : Polynomial.aeval (t π) Q = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hQ, eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
      simp
    have hdeg : ((Ψ π).map ψ).natDegree ≤ P.natDegree := by
      rw [hN, (minpoly.monic (hint π).tower_top).natDegree_map, ← hQdeg]
      exact natDegree_le_of_dvd (minpoly.dvd F (t π) hQroot) hQmon.ne_zero
    exact eq_of_monic_of_dvd_of_natDegree_le hPmon hNmon hdvd hdeg
  have hfibre : ∀ π π', Ψ π' = Ψ π ↔ ∃ g : G, π' = σ g * π := by
    intro π π'
    constructor
    · intro h
      have h0 : ((Ψ π).map ψ).eval (t π') = 0 := by
        rw [← h, eval_map, ← aeval_def]; exact minpoly.aeval _ _
      rw [hΨL, eval_prod] at h0
      obtain ⟨g, -, hg⟩ := Finset.prod_eq_zero_iff.mp h0
      exact ⟨g, htinj (sub_eq_zero.mp (by simpa using hg))⟩
    · rintro ⟨g, rfl⟩
      simp only [Ψ, ← htg]
      exact minpoly.algEquiv_eq ((g : L ≃ₐ[F] L).restrictScalars K[X]) (t π)
  have hfibre_eq : ∀ π, (Finset.univ.filter fun π' ↦ Ψ π' = Ψ π) =
      Finset.univ.image fun g : G ↦ σ g * π := by
    intro π
    ext π'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hfibre π π']
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩⟩
  have hσπinj : ∀ π, Function.Injective fun g : G ↦ σ g * π := fun π g g' h ↦
    hσinj (mul_right_cancel h)
  have hfibre_card : ∀ π, (Finset.univ.filter fun π' ↦ Ψ π' = Ψ π).card = Fintype.card G := by
    intro π
    rw [hfibre_eq, Finset.card_image_of_injective _ (hσπinj π), Finset.card_univ]
  set 𝒪 := Finset.univ.image Ψ with h𝒪
  have hrep : ∀ Ψ₀ ∈ 𝒪, ∃ π, Ψ π = Ψ₀ := fun Ψ₀ h ↦ by
    obtain ⟨π, -, hπ⟩ := Finset.mem_image.mp h; exact ⟨π, hπ⟩
  have hconst : ∀ F : K[X][X] → ℕ, (∀ π, F (Ψ π) = Fintype.card G) →
      ∑ Ψ₀ ∈ 𝒪, F Ψ₀ = m ! := fun F hF ↦ by
    have := Finset.card_eq_sum_card_fiberwise (f := Ψ) (s := Finset.univ) (t := 𝒪)
      (fun π _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ π))
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
    rw [this]
    refine Finset.sum_congr rfl fun Ψ₀ h ↦ ?_
    obtain ⟨π, rfl⟩ := hrep Ψ₀ h
    rw [hF, hfibre_card]
  have hprod : ∏ Ψ₀ ∈ 𝒪, Ψ₀ = galoisResolvent f c' := by
    apply Polynomial.map_injective ψ hψ
    rw [Polynomial.map_prod, hΦ, ← Finset.prod_fiberwise_of_maps_to (g := Ψ) (t := 𝒪)
      (fun π _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ π))]
    refine Finset.prod_congr rfl fun Ψ₀ h ↦ ?_
    obtain ⟨π, rfl⟩ := hrep Ψ₀ h
    rw [hΨL, hfibre_eq, Finset.prod_image fun g _ g' _ hg ↦ hσπinj π hg]
  have hcomp : ψ.comp (frX : K[X] →+* K[X]) = σt.comp ψ := RingHom.ext fun x ↦ (hσtψ x).symm
  have hTC : ∀ π₀ τ, Polynomial.aeval (t π₀) (twistedComp (fr : K →+* K) (Ψ π₀)
      (resolventPerm f c' τ) (resolventDisc f c')) =
      ψ (resolventDisc f c') ^ (Ψ π₀).natDegree *
        (((Ψ π₀).map ψ).map σt).eval (t (π₀ * τ)) := by
    intro π₀ τ
    have hR : Polynomial.aeval (t π₀) (resolventPerm f c' τ) =
        ψ (resolventDisc f c') * t (π₀ * τ) := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (galoisResolvent_spec f c' ψ b hb).2.2 τ π₀
    have hmap : ((Ψ π₀).map ψ).map σt = ((Ψ π₀).map (frX : K[X] →+* K[X])).map ψ := by
      rw [Polynomial.map_map, Polynomial.map_map, hcomp]
    have hdeg : (((Ψ π₀).map (frX : K[X] →+* K[X])).map ψ).natDegree < (Ψ π₀).natDegree + 1 :=
      Nat.lt_succ_of_le (natDegree_map_le.trans natDegree_map_le)
    rw [hmap, eval_eq_sum_range' hdeg, twistedComp]
    simp only [map_sum, map_mul, aeval_C, map_pow, hR]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ (Ψ π₀).natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [coeff_map, coeff_map]
    have : ((Ψ π₀).coeff k).map (fr : K →+* K) = frX ((Ψ π₀).coeff k) := rfl
    rw [show algebraMap K[X] L = ψ from rfl, this, mul_pow,
      show ψ (resolventDisc f c') ^ (Ψ π₀).natDegree =
          ψ (resolventDisc f c') ^ ((Ψ π₀).natDegree - k) * ψ (resolventDisc f c') ^ k by
        rw [← pow_add, Nat.sub_add_cancel hk']]
    simp only [RingEquiv.coe_toRingHom]
    ring
  have hT : ∀ π₀, (Finset.univ.filter fun τ : Equiv.Perm (Fin m) ↦
      Ψ π₀ ∣ twistedComp (fr : K →+* K) (Ψ π₀) (resolventPerm f c' τ) (resolventDisc f c')) =
      Finset.univ.image fun g : G ↦ π₀⁻¹ * (πσ * (σ g * π₀)) := by
    intro π₀
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [← minpoly.isIntegrallyClosed_dvd_iff (hint π₀), hTC]
    refine Iff.trans (mul_eq_zero.trans (or_iff_right (pow_ne_zero _ hΔψ))) ?_
    rw [hΨL, Polynomial.map_prod, eval_prod]
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, hσtt]
    rw [Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, sub_eq_zero]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      rw [← htinj hg]; group
    · rintro ⟨g, rfl⟩
      refine ⟨g, congrArg t ?_⟩
      group
  have hTinj : ∀ π₀, Function.Injective fun g : G ↦ π₀⁻¹ * (πσ * (σ g * π₀)) := by
    intro π₀ g g' h
    simp only [mul_left_cancel_iff, mul_right_cancel_iff] at h
    exact hσinj h
  refine ⟨𝒪, fun Ψ₀ h ↦ ?_, hprod, ?_, ?_⟩
  · obtain ⟨π, rfl⟩ := hrep Ψ₀ h
    exact ⟨hΨmon π, hΨirr π⟩
  · refine hconst _ fun π ↦ ?_
    rw [hT, Finset.card_image_of_injective _ (hTinj π), Finset.card_univ]
  · refine hconst _ fun π ↦ ?_
    rw [hT, Finset.sum_image fun g _ g' _ hg ↦ hTinj π hg, ← sum_card_fixed_mul hm0 σ htrans πσ]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simpa only [mul_assoc] using card_fixed_conj (πσ * σ g) π

end Polynomial

end CurveSource05

-- Source: StacksFrontier/RingTheory/Polynomial/GaloisResolventPoints.lean
section CurveSource06
/-!
# Points of the factors of the Galois resolvent

Auxiliary facts for counting points on the factors of the Galois resolvent of a plane curve over
a finite field.

## Main results

* `FiniteField.exists_algebraMap_eq_of_pow_card_eq`: an element fixed by the `q`-power map lies
  in the image of the field with `q` elements.
* `Polynomial.Bivariate.WeightedDegreeLE.of_dvd`: a divisor of a nonzero polynomial of total
  degree at most `T` has total degree at most `T`.
* `Polynomial.Bivariate.existsUnique_factor_root`: over a point where the resolvent splits into
  distinct linear factors, each root lies on exactly one factor, and is a simple point of it.
* `Polynomial.evalEval_twistedComp`: the twisted composite at a point.
* `Polynomial.Bivariate.weightedDegreeLE_zero_twistedComp`, `Polynomial.natDegree_twistedComp_le`:
  degree bounds for the twisted composite.
-/

open Polynomial Finset
open scoped Polynomial.Bivariate

/-- **Fixed points of the Frobenius are rational.** In an extension `L` of a finite field `F`
with `q` elements, an element `x` with `x ^ q = x` lies in the image of `F`. -/
theorem FiniteField.exists_algebraMap_eq_of_pow_card_eq {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {x : L} (hx : x ^ Fintype.card F = x) :
    ∃ a : F, algebraMap F L a = x := by
  classical
  by_contra hne
  push Not at hne
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  set p : L[X] := X ^ q - X
  have hp0 : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  set S := Finset.univ.image (algebraMap F L)
  have hS : S.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap F L).injective, Finset.card_univ]
  have hsub : insert x S ⊆ p.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      rw [← map_pow, FiniteField.pow_card]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun h => by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h; exact hne a ha), hS] at hcard
  have := (Multiset.toFinset_card_le _).trans (card_roots' p)
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq), natDegree_X_pow] at this
  omega

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- If `g` has weighted degree at most `T` for the weights `1` on `X` and `1` on `Y`, then the
total degree of `equivMvPolynomial R g` is at most `T`. -/
theorem totalDegree_equivMvPolynomial_le_of_weightedDegreeLE {g : R[X][Y]} {T : ℕ}
    (hg : WeightedDegreeLE 1 T g) : (equivMvPolynomial R g).totalDegree ≤ T := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  have hs' : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
    ext i; fin_cases i <;> simp
  have hcoeff := MvPolynomial.mem_support_iff.mp hs
  rw [hs', coeff_equivMvPolynomial] at hcoeff
  have hj : g.coeff (s 1) ≠ 0 := fun h => hcoeff (by rw [h, coeff_zero])
  have hi : s 0 ≤ (g.coeff (s 1)).natDegree := le_natDegree_of_ne_zero hcoeff
  have := hg (s 1) hj
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  omega

/-- A polynomial `g` has weighted degree, for the weights `1` on `X` and `1` on `Y`, at most the
total degree of `equivMvPolynomial R g`. -/
theorem weightedDegreeLE_one_totalDegree (g : R[X][Y]) :
    WeightedDegreeLE 1 (equivMvPolynomial R g).totalDegree g := fun j hj => by
  simpa using natDegree_coeff_add_le_totalDegree g j hj

/-- A divisor of a nonzero polynomial of total degree at most `T` has total degree at most
`T`. -/
theorem WeightedDegreeLE.of_dvd {K : Type*} [Field K] {Ψ Φ : K[X][X]} (hΦ : Φ ≠ 0) (h : Ψ ∣ Φ)
    {T : ℕ} (hT : WeightedDegreeLE 1 T Φ) : WeightedDegreeLE 1 T Ψ := by
  obtain ⟨Q, rfl⟩ := h
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hΦ
  have hΨ : Ψ ≠ 0 := left_ne_zero_of_mul hΦ
  have htot := totalDegree_equivMvPolynomial_le_of_weightedDegreeLE hT
  have hne : ∀ g : K[X][X], g ≠ 0 → equivMvPolynomial K g ≠ 0 := fun g hg => by
    rwa [ne_eq, map_eq_zero_iff _ (equivMvPolynomial K).injective]
  rw [map_mul, MvPolynomial.totalDegree_mul_of_isDomain (hne _ hΨ) (hne _ hQ)] at htot
  exact (weightedDegreeLE_one_totalDegree Ψ).mono (by omega)

end Polynomial.Bivariate

namespace Polynomial.Bivariate

/-- **Each root lies on exactly one factor, simply.** If `∏_{Ψ ∈ 𝒪} Ψ = Φ` and the fibre of `Φ`
over `a` splits into distinct linear factors `X - t i`, then each `t i` is a root of exactly one
`Ψ(a, ·)`, and a simple one. -/
theorem existsUnique_factor_root {K : Type*} [Field K] {𝒪 : Finset K[X][X]} {Φ : K[X][X]}
    (hΦ : ∏ Ψ ∈ 𝒪, Ψ = Φ) {a : K} {ι : Type*} [Fintype ι] {t : ι → K}
    (ht : Function.Injective t) (hspl : Φ.map (evalRingHom a) = ∏ i, (X - C (t i))) (i : ι) :
    (∃! Ψ, Ψ ∈ 𝒪 ∧ Ψ.evalEval a (t i) = 0) ∧
      ∀ Ψ ∈ 𝒪, Ψ.evalEval a (t i) = 0 → (derivative Ψ).evalEval a (t i) ≠ 0 := by
  classical
  set P : K[X][X] → K[X] := fun Ψ => Ψ.map (evalRingHom a)
  have hprod : ∏ Ψ ∈ 𝒪, P Ψ = ∏ j, (X - C (t j)) := by
    rw [← hspl, ← hΦ, Polynomial.map_prod]
  have hne : ∏ j, (X - C (t j)) ≠ 0 := (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _).ne_zero
  have hPne : ∀ Ψ ∈ 𝒪, P Ψ ≠ 0 := fun Ψ hΨ h =>
    hne (hprod ▸ Finset.prod_eq_zero hΨ h)
  -- multiplicities add up to one
  have hmult_prod : ∀ (s : Finset K[X][X]), s ⊆ 𝒪 →
      (∏ Ψ ∈ s, P Ψ).rootMultiplicity (t i) = ∑ Ψ ∈ s, (P Ψ).rootMultiplicity (t i) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert Ψ s hΨ ih =>
      have hs' : s ⊆ 𝒪 := (Finset.subset_insert _ _).trans hs
      rw [Finset.prod_insert hΨ, Finset.sum_insert hΨ, rootMultiplicity_mul, ih hs']
      exact mul_ne_zero (hPne Ψ (hs (Finset.mem_insert_self _ _)))
        (Finset.prod_ne_zero_iff.mpr fun Ψ' h => hPne Ψ' (hs' h))
  have hone : ∑ Ψ ∈ 𝒪, (P Ψ).rootMultiplicity (t i) = 1 := by
    rw [← hmult_prod 𝒪 subset_rfl, hprod, ← count_roots, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun j => X - C (t j)) =
        (Finset.univ.val.map t).map (fun x => X - C x) by rw [Multiset.map_map]; rfl,
      roots_multiset_prod_X_sub_C]
    rw [Multiset.count_eq_one_of_mem (Multiset.Nodup.map ht Finset.univ.nodup)
      (Multiset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
  have hroot : ∀ Ψ, Ψ.evalEval a (t i) = 0 ↔ (P Ψ).IsRoot (t i) := fun Ψ => by
    rw [IsRoot, map_evalRingHom_eval]
  refine ⟨?_, fun Ψ hΨ h0 h1 => ?_⟩
  · obtain ⟨Ψ, hΨ, hpos⟩ : ∃ Ψ ∈ 𝒪, 0 < (P Ψ).rootMultiplicity (t i) := by
      by_contra! h
      rw [Finset.sum_eq_zero fun Ψ hΨ => Nat.le_zero.mp (h Ψ hΨ)] at hone
      exact zero_ne_one hone
    refine ⟨Ψ, ⟨hΨ, (hroot Ψ).mpr ((rootMultiplicity_pos (hPne Ψ hΨ)).mp hpos)⟩, ?_⟩
    rintro Ψ' ⟨hΨ', h'⟩
    by_contra hne'
    have h1 : 0 < (P Ψ').rootMultiplicity (t i) :=
      (rootMultiplicity_pos (hPne Ψ' hΨ')).mpr ((hroot Ψ').mp h')
    have : (P Ψ).rootMultiplicity (t i) + (P Ψ').rootMultiplicity (t i) ≤
        ∑ Ψ ∈ 𝒪, (P Ψ).rootMultiplicity (t i) := by
      rw [← Finset.sum_pair (f := fun Ψ => (P Ψ).rootMultiplicity (t i)) (Ne.symm hne')]
      exact Finset.sum_le_sum_of_subset (by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hΨ
        · rw [Finset.mem_singleton.mp hx]; exact hΨ')
    omega
  · have hlt : 1 < (P Ψ).rootMultiplicity (t i) := by
      rw [one_lt_rootMultiplicity_iff_isRoot (hPne Ψ hΨ)]
      refine ⟨(hroot Ψ).mp h0, ?_⟩
      rw [IsRoot, show derivative (P Ψ) = (derivative Ψ).map (evalRingHom a) from
        derivative_map _ _, map_evalRingHom_eval]
      exact h1
    have := Finset.single_le_sum (f := fun Ψ => (P Ψ).rootMultiplicity (t i))
      (fun _ _ => Nat.zero_le _) hΨ
    omega

end Polynomial.Bivariate

namespace Polynomial

/-- **The twisted composite at a point.** If `fr a = a` and `R(a, u) = Δ(a) fr(u)`, then the
twisted composite `Δ^{deg Ψ} Ψ^{fr}(R / Δ)` takes the value `Δ(a)^{deg Ψ} fr(Ψ(a, u))` at
`(a, u)`. -/
theorem evalEval_twistedComp {K : Type*} [Field K] (fr : K →+* K) (Ψ R : K[X][X]) (Δ : K[X])
    {a u : K} (ha : fr a = a) (hR : R.evalEval a u = Δ.eval a * fr u) :
    (twistedComp fr Ψ R Δ).evalEval a u = Δ.eval a ^ Ψ.natDegree * fr (Ψ.evalEval a u) := by
  have hcoef : ∀ k, ((Ψ.coeff k).map fr).eval a = fr ((Ψ.coeff k).eval a) := fun k => by
    rw [eval_map, eval, hom_eval₂, RingHom.comp_id, ha]
  have hΨ : Ψ.evalEval a u = ∑ k ∈ range (Ψ.natDegree + 1), (Ψ.coeff k).eval a * u ^ k := by
    rw [← map_evalRingHom_eval, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
    simp [coeff_map]
  rw [twistedComp, evalEval_finsetSum, hΨ, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ Ψ.natDegree := Finset.mem_range_succ_iff.mp hk
  rw [evalEval_mul, evalEval_C, evalEval_pow, hR, eval_mul, eval_pow, hcoef, map_mul, map_pow,
    mul_pow, show Δ.eval a ^ Ψ.natDegree = Δ.eval a ^ (Ψ.natDegree - k) * Δ.eval a ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk']]
  ring

end Polynomial

namespace Polynomial.Bivariate

/-- **Coefficient degrees of the twisted composite.** If the coefficients of `Ψ` and `R` have
degree at most `DΨ` and `DR` and `Δ` has degree at most `DΔ`, then the coefficients of
`twistedComp fr Ψ R Δ` have degree at most `Ψ.natDegree * (DΔ + DR) + DΨ`. -/
theorem weightedDegreeLE_zero_twistedComp {K : Type*} [Field K] (fr : K →+* K) {Ψ R : K[X][X]}
    {Δ : K[X]} {DΨ DR DΔ : ℕ} (hΨ : WeightedDegreeLE 0 DΨ Ψ) (hR : WeightedDegreeLE 0 DR R)
    (hΔ : Δ.natDegree ≤ DΔ) :
    WeightedDegreeLE 0 (Ψ.natDegree * (DΔ + DR) + DΨ) (twistedComp fr Ψ R Δ) := by
  refine WeightedDegreeLE.sum _ fun k hk => ?_
  have hk' : k ≤ Ψ.natDegree := Finset.mem_range_succ_iff.mp hk
  have hC : (Δ ^ (Ψ.natDegree - k) * (Ψ.coeff k).map fr).natDegree ≤
      (Ψ.natDegree - k) * DΔ + DΨ :=
    (natDegree_mul_le).trans (Nat.add_le_add
      ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ hΔ))
      (natDegree_map_le.trans (hΨ.coeff_natDegree_le k)))
  refine ((WeightedDegreeLE.C hC).mul (hR.pow k)).mono ?_
  have : (Ψ.natDegree - k) * DΔ ≤ Ψ.natDegree * DΔ := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have : k * DR ≤ Ψ.natDegree * DR := Nat.mul_le_mul_right _ hk'
  nlinarith

end Polynomial.Bivariate

namespace Polynomial

/-- **The `Y`-degree of the twisted composite.** The degree of `twistedComp fr Ψ R Δ` is at most
`Ψ.natDegree * R.natDegree`. -/
theorem natDegree_twistedComp_le {K : Type*} [Field K] (fr : K →+* K) (Ψ R : K[X][X])
    (Δ : K[X]) : (twistedComp fr Ψ R Δ).natDegree ≤ Ψ.natDegree * R.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ Ψ.natDegree := Finset.mem_range_succ_iff.mp hk
  refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
  exact Nat.mul_le_mul_right _ hk'

end Polynomial

end CurveSource06

-- Source: StacksFrontier/RingTheory/Polynomial/CurveDerivation.lean
section CurveSource07

open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

section Branch

variable {K : Type*} [Field K]

/-- Evaluation of a bivariate polynomial along the power-series curve `s ↦ (a + s, β)`. -/
noncomputable def branchEval (a : K) (β : PowerSeries K) : K[X][Y] →+* PowerSeries K :=
  (eval₂RingHom (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom β)

/-- `branchEval a β g` is `g`, with `a + s` substituted for `X`, evaluated at `Y = β`. -/
theorem branchEval_apply (a : K) (β : PowerSeries K) (g : K[X][Y]) :
    branchEval a β g =
      (g.map (aeval (R := K)
        (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β := by
  rw [branchEval, coe_eval₂RingHom, eval_map]

/-- Evaluation along a branch commutes with scalar multiplication by `K`. -/
theorem branchEval_smul (a : K) (β : PowerSeries K) (c : K) (g : K[X][Y]) :
    branchEval a β (c • g) = c • branchEval a β g := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  congr 1
  simp [branchEval, Polynomial.algebraMap_apply]

end Branch

end Polynomial.Bivariate

end CurveSource07

-- Source: StacksFrontier/RingTheory/Polynomial/PowerSeriesBranch.lean
section CurveSource08
/-!
# Power series branches of a plane curve and the multiplicity zero count

Let `Ψ ∈ K[X][Y]` be monic in `Y`. At a point `(a, b)` of the curve `Ψ = 0` where `∂Ψ/∂Y` does not
vanish, Hensel's lemma in `K⟦s⟧` gives a branch: a power series `β(s)` with `β(0) = b` and
`Ψ(a + s, β(s)) = 0`. The order of vanishing of a second polynomial `g` along such branches is
controlled by the resultant: summed over finitely many branches through distinct points, the
orders of `g(a + s, β(s))` are at most the `X`-degree of `Res_Y(Ψ, g)`.

## Main results

* `Polynomial.exists_powerSeries_root_of_simple_root`: the branch through a simple point.
* `Polynomial.order_aeval_C_add_X`: the order of `r(a + s)` is the multiplicity of the root `a`.
* `Polynomial.sum_order_le_rootMultiplicity_resultant`: the branches over one value of `X`.
* `Polynomial.sum_order_le_natDegree_resultant`: the multiplicity zero count.
-/

open Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

/-- The constant coefficient of `r(a + s)` is `r(a)`, as an equality of ring homomorphisms. -/
private theorem constantCoeff_comp_aeval_C_add_X (a : K) :
    PowerSeries.constantCoeff.comp
      (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom =
      evalRingHom a := by
  ext <;> simp

/-- The constant coefficient of `Ψ(a + s, β(s))` is `Ψ(a, β(0))`. -/
theorem constantCoeff_eval_map_aeval_C_add_X (Ψ : K[X][X]) (a : K) (β : PowerSeries K) :
    PowerSeries.constantCoeff
        ((Ψ.map (aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β) =
      Ψ.evalEval a (PowerSeries.constantCoeff β) := by
  rw [eval_map, hom_eval₂, constantCoeff_comp_aeval_C_add_X, eval₂_evalRingHom]

/-- **Hensel's lemma along a branch.** If `b` is a simple root of `Ψ(a, Y)` for `Ψ ∈ K[X][Y]`
monic in `Y`, then there is a power series `β(s)` with `β(0) = b` and `Ψ(a + s, β(s)) = 0`. -/
theorem exists_powerSeries_root_of_simple_root {Ψ : K[X][X]} (hΨ : Ψ.Monic) {a b : K}
    (h0 : Ψ.evalEval a b = 0) (h1 : (derivative Ψ).evalEval a b ≠ 0) :
    ∃ β : PowerSeries K, PowerSeries.constantCoeff β = b ∧
      (Ψ.map (aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β = 0 := by
  set φ := (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom
  have hmon : (Ψ.map φ).Monic := hΨ.map φ
  have hc : ∀ f : K[X][X], PowerSeries.constantCoeff ((f.map φ).eval (PowerSeries.C b)) =
      f.evalEval a b := fun f => by
    rw [constantCoeff_eval_map_aeval_C_add_X]; simp
  have hmem : (Ψ.map φ).eval (PowerSeries.C b) ∈ Ideal.span {PowerSeries.X} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hc, h0]
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
      ((Ψ.map φ).derivative.eval (PowerSeries.C b))) := by
    refine IsUnit.map _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, derivative_map, hc]
    exact h1.isUnit
  obtain ⟨β, hβ, hβb⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (Ψ.map φ) hmon (PowerSeries.C b) hmem hunit
  refine ⟨β, ?_, hβ⟩
  rwa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
    sub_eq_zero] at hβb

end Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

/-- The order at `s = 0` of `r(a + s)` is the multiplicity of `a` as a root of `r`. -/
theorem order_aeval_C_add_X {r : K[X]} (hr : r ≠ 0) (a : K) :
    (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K) r).order =
      r.rootMultiplicity a := by
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr a
  have hq0 : q.eval a ≠ 0 := fun h => hdvd (dvd_iff_isRoot.mpr h)
  conv_lhs => rw [hq]
  rw [map_mul, map_pow, PowerSeries.order_mul, map_sub, aeval_X, aeval_C,
    show (PowerSeries.C a + PowerSeries.X : PowerSeries K) -
      algebraMap K (PowerSeries K) a = PowerSeries.X by simp,
    PowerSeries.order_X_pow, PowerSeries.order_zero_of_unit, add_zero]
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff (aeval (R := K)
      (PowerSeries.C a + PowerSeries.X : PowerSeries K) q) = q.eval a :=
    RingHom.congr_fun (constantCoeff_comp_aeval_C_add_X a) q
  rw [h]; exact hq0.isUnit

/-- The multiplicities of finitely many roots of a nonzero polynomial add up to at most its
degree. -/
theorem sum_rootMultiplicity_le_natDegree {p : K[X]} (hp : p ≠ 0) (A : Finset K) :
    ∑ a ∈ A, p.rootMultiplicity a ≤ p.natDegree := by
  classical
  calc ∑ a ∈ A, p.rootMultiplicity a = ∑ a ∈ A, p.roots.count a := by simp [count_roots]
    _ ≤ ∑ a ∈ A ∪ p.roots.toFinset, p.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ p.roots.toFinset, p.roots.count a := by
        refine (Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_).symm
        exact Multiset.count_eq_zero.mpr (by simpa using ha)
    _ = Multiset.card p.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ p.natDegree := card_roots' p

end Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

/-- **The branches over one point.** Fix `a`. If the power series `β t` for `t ∈ T` are pairwise
distinct roots of `Ψ(a + s, Y)`, then the orders of `g(a + s, β t)` add up to at most the
multiplicity of `a` as a root of `Res_Y(Ψ, g)`. -/
theorem sum_order_le_rootMultiplicity_resultant {Ψ g : K[X][X]} (hΨ : Ψ.Monic)
    (hres : resultant Ψ g ≠ 0) (a : K) (T : Finset (PowerSeries K))
    (hT : ∀ t ∈ T,
      (Ψ.map (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t
        = 0) :
    ∑ t ∈ T, ((g.map (aeval (R := K)
      (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t).order ≤
        ((resultant Ψ g).rootMultiplicity a : ℕ∞) := by
  classical
  set φ := (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom
  set Ψa := Ψ.map φ
  set ga := g.map φ
  have hΨa : Ψa.Monic := hΨ.map φ
  have hΨa0 : Ψa ≠ 0 := hΨa.ne_zero
  have hle : T.val ≤ Ψa.roots :=
    (Multiset.le_iff_subset T.nodup).mpr fun t ht =>
      (mem_roots hΨa0).mpr (hT t (Finset.mem_def.mpr ht))
  obtain ⟨H, hH⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hΨa0 T.val).mpr hle
  set Pr : (PowerSeries K)[X] := ∏ t ∈ T, (X - C t)
  have hPr : (T.val.map fun t => X - C t).prod = Pr := rfl
  rw [hPr] at hH
  have hPrm : Pr.Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hHm : H.Monic := hPrm.of_mul_monic_left (hH ▸ hΨa)
  have hdeg : Ψ.natDegree = Pr.natDegree + H.natDegree := by
    rw [← hΨ.natDegree_map φ, ← hPrm.natDegree_mul hHm, ← hH]
  have hga : ga.natDegree ≤ g.natDegree := natDegree_map_le
  have hφres : φ (resultant Ψ g) =
      (∏ t ∈ T, ga.eval t) * resultant H ga H.natDegree g.natDegree := by
    rw [resultant, ← resultant, ← resultant_map_map, hdeg]
    show Ψa.resultant ga _ _ = _
    rw [hH, resultant_mul_left _ _ _ _ hga,
      resultant_prod_left _ _ _ _ (by simp [leadingCoeff_X_sub_C]) hga]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [natDegree_X_sub_C, ← pow_one (X - C t), resultant_X_sub_C_pow_left _ _ _ _ hga, pow_one]
  have hord := order_aeval_C_add_X hres a
  rw [← hord]
  show _ ≤ (φ (resultant Ψ g)).order
  rw [hφres, PowerSeries.order_mul, PowerSeries.order_prod]
  exact le_self_add

/-- **The multiplicity zero count.** Let `Ψ ∈ K[X][Y]` be monic in `Y`, and let `S` be a finite set
of points `P = (P.1, P.2)` together with power series branches `β P` through them, i.e. roots of
`Ψ(P.1 + s, Y)` with `β P (0) = P.2`. Then the orders of vanishing of `g(P.1 + s, β P(s))` add up
to at most the `X`-degree of the resultant `Res_Y(Ψ, g)`, provided it is nonzero. -/
theorem sum_order_le_natDegree_resultant {Ψ g : K[X][X]} (hΨ : Ψ.Monic)
    (S : Finset (K × K)) (β : K × K → PowerSeries K)
    (hβ : ∀ P ∈ S, PowerSeries.constantCoeff (β P) = P.2 ∧
      (Ψ.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval (β P) = 0)
    (hres : resultant Ψ g ≠ 0) :
    ∑ P ∈ S, ((g.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval
      (β P)).order ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
  classical
  set A := S.image Prod.fst
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := A)
    (fun P hP => Finset.mem_image_of_mem _ hP)]
  calc ∑ a ∈ A, ∑ P ∈ S with P.1 = a,
        ((g.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval
          (β P)).order
      ≤ ∑ a ∈ A, ((resultant Ψ g).rootMultiplicity a : ℕ∞) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hinj : Set.InjOn β (S.filter fun P => P.1 = a) := by
          intro P hP P' hP' h
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at hP hP'
          have h2 : P.2 = P'.2 := by rw [← (hβ P hP.1).1, ← (hβ P' hP'.1).1, h]
          exact Prod.ext (hP.2.trans hP'.2.symm) h2
        rw [Finset.sum_congr rfl (g := fun P => ((g.map (aeval (R := K)
          (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval (β P)).order)
          (fun P hP => by rw [(Finset.mem_filter.mp hP).2]),
          ← Finset.sum_image (f := fun t => ((g.map (aeval (R := K)
            (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t).order) hinj]
        refine sum_order_le_rootMultiplicity_resultant hΨ hres a _ fun t ht => ?_
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hPS, rfl⟩ := Finset.mem_filter.mp hP
        exact (hβ P hPS).2
    _ = ((∑ a ∈ A, (resultant Ψ g).rootMultiplicity a : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
        exact_mod_cast sum_rootMultiplicity_le_natDegree hres A

end Polynomial

end CurveSource08

-- Source: StacksFrontier/RingTheory/Polynomial/ResultantWeightedDegree.lean
section CurveSource09
/-!
# A weighted degree bound for the resultant

For `Ψ, g ∈ R[X][Y]`, give `Y` the weight `w`. If every monomial of `Ψ` has weighted degree at most
`w · deg_Y Ψ` and every monomial of `g` has weighted degree at most `n`, then the resultant
`Res_Y(Ψ, g) ∈ R[X]` has degree at most `deg_Y Ψ · n`. The proof bounds the degree of each entry of
the Sylvester matrix by a row weight plus a column weight, and the determinant by their sums.

## Main results

* `Polynomial.natDegree_det_le_of_natDegree_le_add`: if the entries of a matrix of polynomials
  satisfy `deg M i j ≤ a i + b j`, the determinant has degree at most `∑ a + ∑ b`.
* `Polynomial.natDegree_resultant_le_of_weightedDegree_le`: the weighted degree bound.
-/

open Polynomial

namespace Polynomial

/-- If every nonzero entry `M i j` of a square matrix of polynomials has degree at most
`a i + b j`, then the determinant has degree at most `∑ i, a i + ∑ j, b j`. -/
theorem natDegree_det_le_of_natDegree_le_add {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R[X]) (a b : ι → ℤ)
    (hM : ∀ i j, M i j ≠ 0 → ((M i j).natDegree : ℤ) ≤ a i + b j) :
    M.det.natDegree ≤ (∑ i, a i + ∑ j, b j).toNat := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
  by_cases h0 : ∃ i, M (σ i) i = 0
  · obtain ⟨i, hi⟩ := h0
    have h : ∏ i, M (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [h, natDegree_zero]
    exact Nat.zero_le _
  push Not at h0
  refine (natDegree_prod_le _ _).trans ?_
  have hsum : ((∑ i, (M (σ i) i).natDegree : ℕ) : ℤ) ≤ ∑ i, a i + ∑ j, b j := by
    push_cast
    calc ∑ i, ((M (σ i) i).natDegree : ℤ) ≤ ∑ i, (a (σ i) + b i) :=
          Finset.sum_le_sum fun i _ => hM _ _ (h0 i)
      _ = ∑ i, a i + ∑ j, b j := by
          rw [Finset.sum_add_distrib, Equiv.sum_comp σ a]
  omega

end Polynomial

namespace Polynomial

/-- **Weighted degree bound for the resultant.** Let `Ψ, g ∈ R[X][Y]`. If the coefficient of `Yⁱ`
in `Ψ` has `X`-degree at most `w (deg_Y Ψ - i)` and that of `Yʲ` in `g` has `X`-degree at most
`n - w j`, then `Res_Y(Ψ, g)` has `X`-degree at most `deg_Y Ψ * n`. -/
theorem natDegree_resultant_le_of_weightedDegree_le {R : Type*} [CommRing R] {Ψ g : R[X][X]}
    (hΨ : Ψ.Monic) {w n : ℕ}
    (hΨw : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree)
    (hgw : ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + w * j ≤ n) :
    (resultant Ψ g).natDegree ≤ Ψ.natDegree * n := by
  classical
  set m := Ψ.natDegree
  set k := g.natDegree
  let a : Fin (m + k) → ℤ := fun i => -((w : ℤ) * (i : ℕ))
  let b : Fin (m + k) → ℤ := fun j => j.addCases (fun j₁ => (n : ℤ) + w * (j₁ : ℕ))
    (fun j₁ => (w : ℤ) * m + w * (j₁ : ℕ))
  have hbound := natDegree_det_le_of_natDegree_le_add (sylvester Ψ g m k) a b ?_
  · refine hbound.trans (le_of_eq ?_)
    have hsum : ∑ i, a i + ∑ j, b j = ((m * n : ℕ) : ℤ) := by
      simp [a, b, Fin.sum_univ_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hsum]; exact Int.toNat_natCast _
  · have key : ∀ (p : R[X][X]) (c d : ℕ), (∀ j, p.coeff j ≠ 0 → (p.coeff j).natDegree + w * j ≤ c) →
        ∀ i j : ℕ, (if i ∈ Set.Icc j (j + d) then p.coeff (i - j) else 0) ≠ 0 →
          ((if i ∈ Set.Icc j (j + d) then p.coeff (i - j) else 0).natDegree : ℤ) ≤
            -(w * i) + (c + w * j) := by
      intro p c d hp i j hij
      split_ifs at hij ⊢ with hi
      · have h' := hp _ hij
        zify [hi.1] at h'
        linarith
      · exact absurd rfl hij
    intro i j hij
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, b, a] at hij ⊢
      exact key g n k hgw _ _ hij
    | right j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right, b, a] at hij ⊢
      exact key Ψ (w * m) m hΨw _ _ hij

end Polynomial

end CurveSource09

-- Source: StacksFrontier/RingTheory/PowerSeries/FrobeniusIndependence.lean
section CurveSource11

namespace PowerSeries

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- Divide the coefficient series by their common initial power of `X`, then
reduce the relation modulo `X ^ p ^ a`. -/
theorem eq_zero_of_sum_mul_pow_eq_zero (a : ℕ) (U : Submodule K K⟦X⟧) [FiniteDimensional K U]
    (hU : ∀ u ∈ U, u ≠ 0 → u.order < (p ^ a : ℕ)) {ι : Type*} [Fintype ι] {y : ι → K⟦X⟧}
    (hy : LinearIndependent K y) {u : ι → K⟦X⟧} (hu : ∀ i, u i ∈ U)
    (h : ∑ i, u i * y i ^ p ^ a = 0) (i : ι) : u i = 0 := by
  classical
  let : CharP K⟦X⟧ p := charP_of_injective_algebraMap (algebraMap K K⟦X⟧).injective p
  let b := Module.finBasis K U
  let c j i := b.repr ⟨u i, hu i⟩ j
  let e j := (b j).1
  let fr := iterateFrobeniusEquiv K p a
  let z j : K⟦X⟧ := ∑ i, fr.symm (c j i) • y i
  have hrepr (i : ι) : ∑ j, c j i • e j = u i := by
    simpa only [e, c, Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (b.sum_repr (⟨u i, hu i⟩ : U))
  by_contra hi
  have hex : ∃ r : ℕ, ∃ j, z j ≠ 0 ∧ (z j).order = r := by
    by_contra! hnone
    have hz j : z j = 0 := by
      by_contra hj
      exact hnone (z j).order.toNat j hj (ENat.coe_toNat (order_eq_top.not.mpr hj)).symm
    have hc j : c j i = 0 := by
      simpa only [map_eq_zero_iff _ fr.symm.injective] using
        (Fintype.linearIndependent_iff.mp hy) (fun i => fr.symm (c j i)) (hz j) i
    exact hi (by simpa [hc] using (hrepr i).symm)
  let r := Nat.find hex
  obtain ⟨j₀, hj₀, hr⟩ := Nat.find_spec hex
  have hdvd j : X ^ r ∣ z j := by
    by_cases hz : z j = 0
    · exact hz.symm ▸ dvd_zero _
    · have ho := ENat.coe_toNat (order_eq_top.not.mpr hz)
      have hmin : r ≤ (z j).order.toNat := Nat.find_min' hex ⟨j, hz, ho.symm⟩
      exact (pow_dvd_pow X hmin).trans X_pow_order_dvd
  choose z' hz' using hdvd
  have hconst : constantCoeff (z' j₀) ≠ 0 := by
    rw [hz' j₀, order_mul, order_X_pow] at hr
    have hfin : (z' j₀).order ≠ ⊤ := by intro ht; simp [ht] at hr
    rw [← ENat.coe_toNat hfin, ← Nat.cast_add, ENat.coe_inj] at hr
    exact fun h => by
      have hz := order_ne_zero_iff_constCoeff_eq_zero.mpr h
      rw [← ENat.coe_toNat hfin, show (z' j₀).order.toNat = 0 by omega, Nat.cast_zero] at hz
      exact hz rfl
  have hpow j : z j ^ p ^ a = ∑ i, c j i • y i ^ p ^ a := by
    rw [sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow]
    congr 1
    simpa only [fr, iterateFrobeniusEquiv_def] using fr.apply_symm_apply (c j i)
  have hzsum : ∑ j, e j * z j ^ p ^ a = 0 := by
    calc
      _ = ∑ i, (∑ j, c j i • e j) * y i ^ p ^ a := by
        simp only [hpow, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]
        exact Finset.sum_comm
      _ = 0 := by simpa only [hrepr] using h
  have hz'sum : ∑ j, e j * z' j ^ p ^ a = 0 := by
    simp only [hz', mul_pow, mul_left_comm (e _), ← Finset.mul_sum] at hzsum
    exact (mul_eq_zero.mp hzsum).resolve_left (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))
  let w := ∑ j, constantCoeff (z' j) ^ p ^ a • e j
  have hwU : w ∈ U := U.sum_mem fun j _ => U.smul_mem _ (b j).2
  have hwdvd : X ^ p ^ a ∣ w := by
    have hs : X ^ p ^ a ∣ ∑ j, e j * ((C (constantCoeff (z' j))) ^ p ^ a - z' j ^ p ^ a) := by
      refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
      rw [← sub_pow_char_pow]
      exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp)) _
    convert hs using 1
    simp only [mul_sub, Finset.sum_sub_distrib, hz'sum, sub_zero, ← map_pow]
    exact Finset.sum_congr rfl fun j _ => by rw [map_pow, smul_eq_C_mul, mul_comm]
  have hw : w = 0 := by
    by_contra hne
    exact (not_le_of_gt (hU w hwU hne)) (nat_le_order w _ (X_pow_dvd_iff.mp hwdvd))
  have hw' : ∑ j, constantCoeff (z' j) ^ p ^ a • b j = 0 := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using hw
  exact (pow_ne_zero _ hconst) (Fintype.linearIndependent_iff.mp b.linearIndependent _ hw' j₀)

end PowerSeries

end CurveSource11

-- Source: StacksFrontier/RingTheory/Polynomial/StepanovUpperBound.lean
section CurveSource12

open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- If the power series `β` has constant coefficient `b`, then the constant coefficient of
`branchEval a β g` is the value `g(a, b)`. -/
theorem constantCoeff_branchEval {a b : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b) (g : K[X][Y]) :
    PowerSeries.constantCoeff (branchEval a β g) = g.evalEval a b := by
  rw [branchEval_apply, constantCoeff_eval_map_aeval_C_add_X, hβ0]

section Auxiliary

/-- Elements of the span of monomials `Xⁱ Yʲ` with `j < m` and `i + w j ≤ n` have `Y`-degree
`< m` and weighted degree `≤ n`. -/
theorem degree_lt_and_weightedDegreeLE_of_mem_span {ι : Type*} {f : ι → ℕ × ℕ} {m w n : ℕ}
    (hf : ∀ i, (f i).2 < m ∧ (f i).1 + w * (f i).2 ≤ n) {h : K[X][Y]}
    (hh : h ∈ Submodule.span K (Set.range fun i => (monomialXY (f i) : K[X][Y]))) :
    h.degree < m ∧ WeightedDegreeLE w n h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨?_, WeightedDegreeLE.monomialXY (hf i).2⟩
    simp only [monomialXY]
    rw [degree_C_mul_X_pow _ (pow_ne_zero _ X_ne_zero)]
    exact_mod_cast (hf i).1
  | zero => exact ⟨by simp, WeightedDegreeLE.zero⟩
  | add x y _ _ hx hy => exact ⟨(degree_add_le _ _).trans_lt (max_lt hx.1 hy.1), hx.2.add hy.2⟩
  | smul c x _ hx => exact ⟨(degree_smul_le _ _).trans_lt hx.1, hx.2.smul c⟩

/-- Monomials attached to an injective family of exponents are linearly independent. -/
theorem eq_zero_of_sum_smul_monomialXY_eq_zero' {ι : Type*} [Fintype ι] {f : ι → ℕ × ℕ}
    (hf : Function.Injective f) {c : ι → K}
    (h : ∑ i, c i • (monomialXY (f i) : K[X][Y]) = 0) (i : ι) : c i = 0 := by
  classical
  have := congrArg (fun g : K[X][Y] => (g.coeff (f i).2).coeff (f i).1) h
  simp only [finset_sum_coeff, coeff_smul, smul_eq_mul, coeff_coeff_monomialXY, Prod.mk.eta,
    mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at this
  rwa [Finset.sum_eq_single i (fun j _ hj => if_neg (hf.ne hj)) (by simp), if_pos rfl] at this

/-- A monic irreducible `Ψ ∈ K[X][Y]` with `∂Ψ/∂Y ≠ 0` over an algebraically closed field has a
point where `∂Ψ/∂Y` does not vanish. -/
theorem exists_simple_point [IsAlgClosed K] {Ψ : K[X][Y]} (hΨ : Ψ.Monic) (hirr : Irreducible Ψ)
    (hder : derivative Ψ ≠ 0) :
    ∃ a b : K, Ψ.evalEval a b = 0 ∧ (derivative Ψ).evalEval a b ≠ 0 := by
  classical
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have hndvd : ¬ Ψ ∣ derivative Ψ := fun h =>
    (natDegree_derivative_lt hdeg).not_ge (natDegree_le_of_dvd h hder)
  have hres := resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg hndvd
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (resultant Ψ (derivative Ψ)).roots.toFinset
  have hra : (resultant Ψ (derivative Ψ)).eval a ≠ 0 := fun h0 =>
    ha (Multiset.mem_toFinset.mpr ((mem_roots hres).mpr h0))
  have hmon : (Ψ.map (evalRingHom a)).Monic := hΨ.map _
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (Ψ.map (evalRingHom a))
    (by rw [degree_eq_natDegree hmon.ne_zero, hΨ.natDegree_map]; exact_mod_cast hdeg)
  have hb' : Ψ.evalEval a b = 0 := by rwa [IsRoot, map_evalRingHom_eval] at hb
  refine ⟨a, b, hb', fun h1 => hra ?_⟩
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant Ψ (derivative Ψ) le_rfl le_rfl
    (Or.inl hdeg)
  have := congrArg (evalEval a b) huv
  simpa [evalEval_add, evalEval_mul, evalEval_C, hb', h1] using this.symm

/-- Along a branch of `Ψ = 0`, a polynomial `g` with `Res_Y(Ψ, g) ≠ 0` vanishes to order at most
`deg Res_Y(Ψ, g)`. -/
theorem order_branchEval_le {Ψ g : K[X][Y]} (hΨ : Ψ.Monic) {a b : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b) (hβ : branchEval a β Ψ = 0)
    (hres : resultant Ψ g ≠ 0) :
    (branchEval a β g).order ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
  have := sum_order_le_natDegree_resultant hΨ {(a, b)} (fun _ => β)
    (fun P hP => by
      rw [Finset.mem_singleton] at hP
      subst hP
      exact ⟨hβ0, by rw [← branchEval_apply]; exact hβ⟩) hres
  simpa [branchEval_apply] using this

end Auxiliary

section Construction

/-- The monomial `Xⁱ Yʲ` indexed by `(i, j) ∈ Fin (A + 1) × Fin m`. -/
noncomputable abbrev monoFin {A m : ℕ} (x : Fin (A + 1) × Fin m) : K[X][Y] :=
  monomialXY ((x.1 : ℕ), (x.2 : ℕ))

/-- The map `Fin (A + 1) × Fin m → ℕ × ℕ` taking `(i, j)` to `((i : ℕ), (j : ℕ))` is injective. -/
theorem injective_val_prod {A m : ℕ} :
    Function.Injective fun x : Fin (A + 1) × Fin m => ((x.1 : ℕ), (x.2 : ℕ)) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- The exponents of a `monoFin` monomial satisfy `i + w j ≤ A + w (m - 1)`. -/
private theorem fin_add_mul_le {A m : ℕ} (w : ℕ) (x : Fin (A + 1) × Fin m) :
    (x.1 : ℕ) + w * (x.2 : ℕ) ≤ A + w * (m - 1) := by
  have := x.1.2; have := x.2.2
  have : w * (x.2 : ℕ) ≤ w * (m - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Elements of the span of the `monoFin` monomials have `Y`-degree `< m` and weighted degree
`≤ A + w (m - 1)`. -/
private theorem degree_lt_and_weightedDegreeLE_of_mem_span_monoFin {A m : ℕ} (w : ℕ)
    {h : K[X][Y]}
    (hh : h ∈ Submodule.span K (Set.range fun x : Fin (A + 1) × Fin m => (monoFin x : K[X][Y]))) :
    h.degree < m ∧ WeightedDegreeLE w (A + w * (m - 1)) h :=
  degree_lt_and_weightedDegreeLE_of_mem_span (f := fun x : Fin (A + 1) × Fin m => (x.1.1, x.2.1))
    (fun x => ⟨x.2.2, fin_add_mul_le w x⟩) hh

/-- The polynomial `Xⁱ Rʲ D^{m-1-j}`, whose value at a twisted Frobenius point `P` is
`D(P)^{m-1} (Xⁱ Yʲ)(P)^q`. -/
noncomputable def frobModel (R D : K[X][Y]) (m : ℕ) (x : ℕ × ℕ) : K[X][Y] :=
  C (X ^ x.1) * R ^ x.2 * D ^ (m - 1 - x.2)

/-- If `R` and `D` have weighted degree at most `r`, `x.2 < m` and `x.1 ≤ A`, then
`frobModel R D m x` has weighted degree at most `A + r (m - 1)`. -/
theorem WeightedDegreeLE.frobModel {R D : K[X][Y]} {w r m : ℕ} (hR : WeightedDegreeLE w r R)
    (hD : WeightedDegreeLE w r D) {x : ℕ × ℕ} (hx : x.2 < m) {A : ℕ} (hA : x.1 ≤ A) :
    WeightedDegreeLE w (A + r * (m - 1)) (frobModel R D m x) := by
  have h1 : WeightedDegreeLE w A (Polynomial.C (X ^ x.1) : K[X][Y]) :=
    WeightedDegreeLE.C ((natDegree_X_pow_le _).trans hA)
  refine ((h1.mul (hR.pow x.2)).mul (hD.pow (m - 1 - x.2))).mono (le_of_eq ?_)
  rw [add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 2000000 in
private theorem exists_square_auxiliary {Ψ R D : K[X][Y]} (hΨ : Ψ.Monic) {m w r : ℕ}
    (hm : Ψ.natDegree = m) (hm0 : 0 < m) (hΨw : WeightedDegreeLE w (w * m) Ψ)
    (hR : WeightedDegreeLE w r R) (hD : WeightedDegreeLE w r D) {a aV aW : ℕ}
    (hcount : m * (p ^ a * (aV + w * (m - 1)) + (aW + r * (m - 1)) + 1) <
      (m * (aW + 1)) * (m * (aV + 1))) :
    ∃ v : Fin (aW + 1) × Fin m → K[X][Y],
      (∀ ι, v ι ∈ Submodule.span K (Set.range fun β : Fin (aV + 1) × Fin m => monoFin β)) ∧
      (∃ ι, v ι ≠ 0) ∧
      Ψ ∣ ∑ ι, (v ι) ^ p ^ a * frobModel R D m ((ι.1 : ℕ), (ι.2 : ℕ)) := by
  classical
  set N := p ^ a * (aV + w * (m - 1)) + (aW + r * (m - 1))
  let Indices := (Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m)
  let vec (x : Indices) : K[X][Y] :=
    monoFin x.2 ^ p ^ a * frobModel R D m ((x.1.1 : ℕ), (x.1.2 : ℕ))
  let M : Submodule K K[X][Y] := Submodule.span K
    (((Finset.range (N + 1) ×ˢ Finset.range m).image (monomialXY (R := K)) : Finset K[X][Y]) :
      Set K[X][Y])
  let L₀ : (Indices → K) →ₗ[K] K[X][Y] :=
    ((modByMonicHom Ψ).restrictScalars K) ∘ₗ ∑ x, (LinearMap.proj x).smulRight (vec x)
  have hL₀ (d : Indices → K) : L₀ d = (∑ x, d x • vec x) %ₘ Ψ := by
    simp [L₀, modByMonicHom]
  have hvec (x : Indices) : WeightedDegreeLE w N (vec x) :=
    ((WeightedDegreeLE.monomialXY (R := K) (fin_add_mul_le w x.2)).pow (p ^ a)).mul
      (WeightedDegreeLE.frobModel hR hD (x := ((x.1.1 : ℕ), (x.1.2 : ℕ))) x.1.2.2
        (A := aW) (Nat.le_of_lt_succ x.1.1.2))
  have hmem (d : Indices → K) : L₀ d ∈ M := by
    rw [hL₀]
    have hsum : WeightedDegreeLE w N (∑ x, d x • vec x) :=
      WeightedDegreeLE.sum _ fun x _ => (hvec x).smul _
    have hred := WeightedDegreeLE.modByMonic hΨ (hm ▸ hΨw) hsum
    have hΨ1 : Ψ ≠ 1 := fun h => by rw [h, natDegree_one] at hm; omega
    exact mem_span_monomialXY_of_natDegree_lt
      ((natDegree_modByMonic_lt _ hΨ hΨ1).trans_eq hm) hred.coeff_natDegree_le
  let L := L₀.codRestrict M hmem
  letI : Module.Finite K M := Module.Finite.span_finset K _
  have hfin : Module.finrank K M < Module.finrank K (Indices → K) := by
    rw [Module.finrank_fintype_fun_eq_card]
    have hM : Module.finrank K M ≤ (N + 1) * m := by
      exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))
    refine hM.trans_lt ?_
    simp only [Indices, Fintype.card_prod, Fintype.card_fin]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hcount
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (K := K) (V := Indices → K) (V₂ := M) (f := L) hfin)
  have hdvd : Ψ ∣ ∑ x, d x • vec x := by
    have h0 := congrArg (fun x : M => (x : K[X][Y])) (LinearMap.mem_ker.mp hd)
    change L₀ d = 0 at h0
    rw [hL₀] at h0
    exact (modByMonic_eq_zero_iff_dvd hΨ).mp h0
  let fr := iterateFrobeniusEquiv K p a
  have hfr (x : K) : (fr.symm x) ^ p ^ a = x := by
    simpa only [fr, iterateFrobeniusEquiv_def] using fr.apply_symm_apply x
  let v (ι : Fin (aW + 1) × Fin m) : K[X][Y] := ∑ β, fr.symm (d (ι, β)) • monoFin β
  refine ⟨v, fun ι => Submodule.sum_mem _ fun β _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hd0
    refine ⟨x.1, fun h0 => hx ?_⟩
    have := eq_zero_of_sum_smul_monomialXY_eq_zero' (K := K) injective_val_prod h0 x.2
    rwa [Prod.mk.eta, map_eq_zero_iff _ fr.symm.injective] at this
  · convert hdvd using 1
    rw [show (∑ x, d x • vec x) = ∑ ι, ∑ β, d (ι, β) • vec (ι, β) from Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [v, vec, sum_pow_char_pow, _root_.smul_pow, hfr, Finset.sum_mul, smul_mul_assoc]

/-- **The auxiliary function is nonzero on the curve.** If the `v ι` lie in the span of the
monomials `Xⁱ Yʲ` (`i ≤ aV`, `j < m`), are not all zero, and `m (aV + w (m - 1)) < σ = p ^ b`,
then `Ψ` does not divide `∑ v ι · (Xⁱ Yʲ) ^ σ`, so their resultant is nonzero. This is
Bombieri's independence argument at a simple point of the curve. -/
theorem resultant_ne_zero_auxiliary [IsAlgClosed K] {Ψ : K[X][Y]} (hΨ : Ψ.Monic)
    (hirr : Irreducible Ψ) (hder : derivative Ψ ≠ 0) {m w : ℕ} (hm : Ψ.natDegree = m)
    (hΨw : WeightedDegreeLE w (w * m) Ψ) {b aV aW : ℕ} (hV : m * (aV + w * (m - 1)) < p ^ b)
    (v : Fin (aW + 1) × Fin m → K[X][Y])
    (hv : ∀ ι, v ι ∈ Submodule.span K (Set.range fun β : Fin (aV + 1) × Fin m => monoFin β))
    (hv0 : ∃ ι, v ι ≠ 0) :
    resultant Ψ (∑ ι, v ι * monoFin ι ^ p ^ b) ≠ 0 := by
  classical
  obtain ⟨a₀, b₀, h0, h1⟩ := exists_simple_point hΨ hirr hder
  obtain ⟨β₀, hβ₀, hβ⟩ := exists_powerSeries_root_of_simple_root hΨ h0 h1
  have hβ' : branchEval a₀ β₀ Ψ = 0 := by rw [branchEval_apply]; exact hβ
  set ι₀ := branchEval a₀ β₀
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have key : ∀ h : K[X][Y], h ≠ 0 → h.degree < m →
      ι₀ h ≠ 0 ∧ (ι₀ h).order ≤ ((resultant Ψ h).natDegree : ℕ∞) := by
    intro h hh hlt
    have hres : resultant Ψ h ≠ 0 := by
      refine resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg fun hd => ?_
      have h1 := natDegree_le_of_dvd hd hh
      have h2 := (natDegree_lt_iff_degree_lt hh).mpr hlt
      omega
    have hord := order_branchEval_le hΨ hβ₀ hβ' hres
    refine ⟨fun h0' => ?_, hord⟩
    rw [h0', PowerSeries.order_zero] at hord
    exact absurd hord (by simp)
  have hΨw' : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree :=
    hm ▸ hΨw
  let ι₀L : K[X][Y] →ₗ[K] PowerSeries K :=
    { toFun := ι₀, map_add' := map_add ι₀, map_smul' := branchEval_smul a₀ β₀ }
  set V := Submodule.span K (Set.range fun β : Fin (aV + 1) × Fin m => (monoFin β : K[X][Y]))
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
  set U := V.map ι₀L
  have hspanV : ∀ h ∈ V, h.degree < m ∧ WeightedDegreeLE w (aV + w * (m - 1)) h :=
    fun h hh => degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w hh
  have hU : ∀ u ∈ U, u ≠ 0 → u.order < (p ^ b : ℕ) := by
    intro u hu hu0
    obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hu
    have hh0 : h ≠ 0 := by rintro rfl; exact hu0 (map_zero _)
    obtain ⟨hlt, hw⟩ := hspanV h hh
    have hb : (resultant Ψ h).natDegree ≤ m * (aV + w * (m - 1)) :=
      (natDegree_resultant_le_of_weightedDegree_le hΨ hΨw' hw).trans_eq (by rw [hm])
    calc (ι₀L h).order ≤ ((resultant Ψ h).natDegree : ℕ∞) := (key h hh0 hlt).2
      _ ≤ ((m * (aV + w * (m - 1)) : ℕ) : ℕ∞) := by exact_mod_cast hb
      _ < ((p ^ b : ℕ) : ℕ∞) := by exact_mod_cast hV
  have hy : LinearIndependent K fun ι : Fin (aW + 1) × Fin m => ι₀ (monoFin ι) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have hc' : ι₀ (∑ ι, c ι • monoFin ι) = 0 := by
      rw [map_sum, Finset.sum_congr rfl fun i _ => branchEval_smul a₀ β₀ (c i) (monoFin i)]
      exact hc
    by_cases hz : ∑ ι, c ι • (monoFin ι : K[X][Y]) = 0
    · exact eq_zero_of_sum_smul_monomialXY_eq_zero' injective_val_prod hz i
    · have hlt := (degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w
        (h := ∑ ι, c ι • monoFin ι) (Submodule.sum_mem _ fun ι _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨ι, rfl⟩))).1
      exact absurd hc' (key _ hz hlt).1
  intro hres0
  have hdvd : Ψ ∣ ∑ ι, v ι * monoFin ι ^ p ^ b := by
    by_contra hnd
    exact resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg hnd hres0
  have hzero : ∑ ι, ι₀ (v ι) * ι₀ (monoFin ι) ^ p ^ b = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    have := congrArg ι₀ ht
    simpa [map_sum, map_mul, map_pow, hβ'] using this
  obtain ⟨ι, hι⟩ := hv0
  have := PowerSeries.eq_zero_of_sum_mul_pow_eq_zero p b U hU hy
    (u := fun ι => ι₀ (v ι)) (fun ι => Submodule.mem_map_of_mem (hv ι)) hzero ι
  exact (key _ hι (hspanV _ (hv ι)).1).1 this

/-- For a square field size, the auxiliary polynomial vanishes at each twisted point. -/
private theorem card_le_of_square_stepanov [IsAlgClosed K] {Ψ R D : K[X][Y]} (hΨ : Ψ.Monic)
    (hirr : Irreducible Ψ) (hder : derivative Ψ ≠ 0) {m w r : ℕ} (hm : Ψ.natDegree = m)
    (hΨw : WeightedDegreeLE w (w * m) Ψ) (hR : WeightedDegreeLE w r R)
    (hD : WeightedDegreeLE w r D) {a aV aW : ℕ}
    (hV : m * (aV + w * (m - 1)) < p ^ a)
    (hcount : m * (p ^ a * (aV + w * (m - 1)) + (aW + r * (m - 1)) + 1) <
      (m * (aW + 1)) * (m * (aV + 1)))
    (S : Finset (K × K))
    (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
      P.1 ^ p ^ (a + a) = P.1 ∧ D.evalEval P.1 P.2 ≠ 0 ∧
      D.evalEval P.1 P.2 * P.2 ^ p ^ (a + a) = R.evalEval P.1 P.2) :
    S.card ≤ m * (aV + w * (m - 1) + p ^ a * (aW + w * (m - 1))) := by
  classical
  have hm0 : 0 < m := hm ▸ hΨ.natDegree_pos.mpr hirr.ne_one
  obtain ⟨v, hv, hv0, ⟨t, ht⟩⟩ := exists_square_auxiliary p hΨ hm hm0 hΨw hR hD hcount
  let g : K[X][Y] := ∑ ι, v ι * monoFin ι ^ p ^ a
  have hres : resultant Ψ g ≠ 0 := resultant_ne_zero_auxiliary p hΨ hirr hder hm hΨw hV v hv hv0
  have hvanish (P : K × K) (hP : P ∈ S) : g.evalEval P.1 P.2 = 0 := by
    obtain ⟨h0, -, hq, hD0, hRD⟩ := hS P hP
    let c := D.evalEval P.1 P.2 ^ (m - 1)
    have hmodel (ι : Fin (aW + 1) × Fin m) :
        (frobModel R D m ((ι.1 : ℕ), (ι.2 : ℕ))).evalEval P.1 P.2 =
          c * (monoFin ι : K[X][Y]).evalEval P.1 P.2 ^ p ^ (a + a) := by
      have hl : (ι.2 : ℕ) + (m - 1 - ι.2) = m - 1 := by have := ι.2.2; omega
      simp only [frobModel, monoFin, monomialXY, evalEval_mul, evalEval_pow, evalEval_C,
        eval_pow, eval_X, evalEval_X, ← hRD, mul_pow, ← pow_mul]
      rw [pow_mul' P.1, hq, mul_comm (ι.2 : ℕ) (p ^ (a + a)), show c =
        D.evalEval P.1 P.2 ^ (ι.2 : ℕ) * D.evalEval P.1 P.2 ^ (m - 1 - ι.2) by rw [← pow_add, hl]]
      ring
    have hz := congrArg (fun f : K[X][Y] => f.evalEval P.1 P.2) ht
    simp only [evalEval_finsetSum, evalEval_mul, evalEval_pow, hmodel, h0, zero_mul] at hz
    have he : c * (g.evalEval P.1 P.2) ^ p ^ a = 0 := by
      simp only [g, evalEval_finsetSum]
      rw [sum_pow_char_pow, Finset.mul_sum, ← hz]
      refine Finset.sum_congr rfl fun ι _ => ?_
      simp only [evalEval_mul, evalEval_pow, mul_pow, ← pow_mul, pow_add]
      ring
    exact (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp
      ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hD0))
  choose! β hβ using fun P (hP : P ∈ S) =>
    exists_powerSeries_root_of_simple_root hΨ (hS P hP).1 (hS P hP).2.1
  have hord (P : K × K) (hP : P ∈ S) : (1 : ℕ∞) ≤ (branchEval P.1 (β P) g).order := by
    apply PowerSeries.nat_le_order
    intro i hi
    rw [show i = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_branchEval (hβ P hP).1, hvanish P hP]
  have hsum := sum_order_le_natDegree_resultant hΨ S β hβ hres
  simp only [← branchEval_apply] at hsum
  have hlow := Finset.card_nsmul_le_sum S (fun P => (branchEval P.1 (β P) g).order) (1 : ℕ∞) hord
  have hcard : S.card ≤ (resultant Ψ g).natDegree := by
    exact_mod_cast (by simpa [nsmul_eq_mul] using hlow.trans hsum :
      (S.card : ℕ∞) ≤ ((resultant Ψ g).natDegree : ℕ∞))
  refine hcard.trans ((natDegree_resultant_le_of_weightedDegree_le hΨ (hm ▸ hΨw) ?_).trans_eq (by rw [hm]))
  refine WeightedDegreeLE.sum _ fun ι _ => ?_
  have hvw := (degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w (hv ι)).2
  have hmw : WeightedDegreeLE w (aW + w * (m - 1)) (monoFin ι : K[X][Y]) :=
    WeightedDegreeLE.monomialXY (fin_add_mul_le w ι)
  exact hvw.mul (hmw.pow _)

end Construction

end Polynomial.Bivariate

end CurveSource12

-- Source: StacksFrontier/RingTheory/Polynomial/PlaneCurvePointUpperBound.lean
section CurveSource13

open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- **The trivial bound.** Points of `Ψ = 0` whose first coordinate satisfies `a ^ q = a`
(`q ≥ 2`) number at most `q · deg_Y Ψ`. -/
theorem card_le_mul_of_frobenius {Ψ : K[X][Y]} (hΨ : Ψ.Monic) {q : ℕ} (hq : 1 < q)
    (S : Finset (K × K)) (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ P.1 ^ q = P.1) :
    S.card ≤ q * Ψ.natDegree := by
  classical
  have hX : (X ^ q - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  refine (card_le_card_mul_of_fibres (X ^ q - X : K[X]).roots.toFinset S
    (fun a => Ψ.map (evalRingHom a)) (D := Ψ.natDegree) (fun P hP => ⟨?_, ?_, ?_⟩)
    (fun a _ => natDegree_map_le)).trans (Nat.mul_le_mul_right _ ?_)
  · refine Multiset.mem_toFinset.mpr ((mem_roots hX).mpr ?_)
    simp [(hS P hP).2]
  · exact (hΨ.map _).ne_zero
  · rw [IsRoot, map_evalRingHom_eval]
    exact (hS P hP).1
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (FiniteField.X_pow_card_sub_X_natDegree_eq K hq).le)

/-- One vanishing condition suffices when the two Frobenius exponents agree. -/
private theorem exists_square_stepanov_parameters (m w r : ℕ) (hm : 0 < m) :
    ∃ σ₀ C : ℕ, ∀ σ ≥ σ₀, ∃ aV aW : ℕ,
      m * (aV + w * (m - 1)) < σ ∧
      m * (σ * (aV + w * (m - 1)) + (aW + r * (m - 1)) + 1) <
        (m * (aW + 1)) * (m * (aV + 1)) ∧
      m * (aV + w * (m - 1) + σ * (aW + w * (m - 1))) ≤ σ * σ + σ * C := by
  let a := w * (m - 1)
  let d := r * (m - 1)
  let c := m * a
  refine ⟨(c + 1) * c + c + m * (d + 1) + 2, 1 + c + c, fun σ hσ => ?_⟩
  let t := (σ - 1) / m
  let u := (σ + c) / m
  have ht₁ : m * t ≤ σ - 1 := Nat.mul_div_le _ _
  have ht₂ : σ - 1 < m * (t + 1) := Nat.lt_mul_div_succ _ hm
  have hu₁ : m * u ≤ σ + c := Nat.mul_div_le _ _
  have hu₂ : σ + c < m * (u + 1) := Nat.lt_mul_div_succ _ hm
  have hat : a ≤ t := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact (show c ≤ σ - 1 by omega))
  have hta : t - a + a = t := Nat.sub_add_cancel hat
  let V := m * (t - a + 1)
  have hV : σ ≤ V + c := by
    have heq : V + c = m * (t + 1) := by simp only [V, c, ← Nat.mul_add]; congr 1; omega
    omega
  have hL : m * (σ * t + (u + d) + 1) ≤ σ * σ + c + m * (d + 1) := by
    have h := Nat.mul_le_mul_left σ (show m * t + 1 ≤ σ by omega)
    rw [mul_add, mul_one] at h
    rw [show m * (σ * t + (u + d) + 1) = σ * (m * t) + m * u + m * (d + 1) by ring]
    omega
  have hR : σ * σ + σ ≤ (σ + c + 1) * V + (c + 1) * c := by
    have h := Nat.mul_le_mul_left (σ + c + 1) hV
    linarith only [h]
  refine ⟨t - a, u, ?_, ?_, ?_⟩
  · rw [show w * (m - 1) = a from rfl, hta]
    omega
  · rw [show w * (m - 1) = a from rfl, hta, show r * (m - 1) = d from rfl]
    calc
      _ < (σ + c + 1) * V := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rw [show w * (m - 1) = a from rfl, hta]
    have h := Nat.mul_le_mul_left σ hu₁
    rw [mul_add] at h
    rw [show m * (t + σ * (u + a)) = m * t + σ * (m * u) + σ * c by simp only [c]; ring,
      show σ * σ + σ * (1 + c + c) = σ * σ + σ * c + σ * c + σ by ring]
    omega

theorem exists_card_le_add_mul_sqrt (m w r : ℕ) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ),
      0 < e → Even e → ∀ Ψ R D : K[X][Y], Ψ.Monic → Irreducible Ψ → derivative Ψ ≠ 0 →
      Ψ.natDegree = m → WeightedDegreeLE w (w * m) Ψ → WeightedDegreeLE w r R →
      WeightedDegreeLE w r D → ∀ S : Finset (K × K),
      (∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
        P.1 ^ p ^ e = P.1 ∧ D.evalEval P.1 P.2 ≠ 0 ∧
        D.evalEval P.1 P.2 * P.2 ^ p ^ e = R.evalEval P.1 P.2) →
      (S.card : ℝ) ≤ (p : ℝ) ^ e + C * √((p : ℝ) ^ e) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun K _ _ p _ _ e he heven Ψ R D hΨ hirr _ hm _ _ _ S hS => ?_⟩
    simpa [eq_one_of_monic_natDegree_zero hΨ hm] using hirr.not_isUnit
  obtain ⟨σ₀, C, hpar⟩ := exists_square_stepanov_parameters m w r hm
  refine ⟨max (C : ℝ) (m * σ₀), fun K _ _ p _ _ e he heven Ψ R D hΨ hirr hder hmΨ
    hΨw hR hD S hS => ?_⟩
  obtain ⟨a, rfl⟩ := heven
  have : PerfectRing K p := PerfectField.toPerfectRing p
  let σ := p ^ a
  have hq : (p : ℝ) ^ (a + a) = (σ : ℝ) ^ 2 := by simp [σ, pow_add, pow_two]
  rw [hq, Real.sqrt_sq (by positivity)]
  by_cases hσ : σ₀ ≤ σ
  · obtain ⟨aV, aW, hV, hcount, hbound⟩ := hpar σ hσ
    have h := (card_le_of_square_stepanov p hΨ hirr hder hmΨ hΨw hR hD hV hcount S hS).trans hbound
    have hr : (S.card : ℝ) ≤ (σ : ℝ) ^ 2 + σ * C := by rw [pow_two]; exact_mod_cast h
    calc
      _ ≤ _ := hr
      _ ≤ _ := by rw [mul_comm (σ : ℝ)]; gcongr; exact le_max_left _ _
  · have hq1 : 1 < p ^ (a + a) := one_lt_pow₀ (Fact.out : p.Prime).one_lt he.ne'
    have h := card_le_mul_of_frobenius hΨ hq1 S fun P hP => ⟨(hS P hP).1, (hS P hP).2.2.1⟩
    rw [hmΨ] at h
    have hr : (S.card : ℝ) ≤ (σ : ℝ) ^ 2 * m := by
      rw [← hq]; exact_mod_cast h
    have hσ' : (σ : ℝ) ≤ σ₀ := by exact_mod_cast (le_of_not_ge hσ)
    calc
      _ ≤ _ := hr
      _ ≤ (m * σ₀ : ℝ) * σ := by nlinarith only [mul_le_mul_of_nonneg_left hσ' (show 0 ≤ (σ : ℝ) * m by positivity)]
      _ ≤ _ := by
        have hl := mul_le_mul_of_nonneg_right (le_max_right (C : ℝ) ((m : ℝ) * σ₀)) (Nat.cast_nonneg σ)
        nlinarith only [hl, sq_nonneg (σ : ℝ)]

end Polynomial.Bivariate

end CurveSource13

-- Source: StacksFrontier/RingTheory/Polynomial/PlaneCurvePointLowerBound.lean
section CurveSource14
/-!
# The lower bound `q - C √q` for the points of an absolutely irreducible plane curve

Let `g ∈ 𝔽_q[X][Y]` be monic of `Y`-degree `m` and total degree `m`, with `∂g/∂Y ≠ 0`, and
absolutely irreducible. Over `Ω = 𝔽̄_q`, label the roots `b₁, …, b_m` of `g(a, Y)` at a good
`a ∈ 𝔽_q`; Frobenius permutes them by some `π_a`, and the number of `𝔽_q`-points of `g` over `a`
is the number of fixed points of `π_a`. The Galois resolvent `Φ(a, T) = ∏_π (T - Σ cᵢ b_{π i})`
factors over `Polynomial Ω` into absolutely irreducible `Ψ`, and for each `τ ∈ S_m` the points
`(a, t)` of `Ψ` with `Δ(a) t^q = R_τ(a, t)` are counted by Stepanov's upper bound when the twisted
Frobenius preserves `Ψ`, and by Bézout otherwise. The twisted orbit counts of the Galois group
turn these upper bounds into the lower bound.

## Main results

* `Polynomial.Bivariate.exists_card_ge_of_monic`: the lower bound `#C(𝔽_q) ≥ q - c √q`, with `c`
  depending only on the degree `m`, for every finite field.
* `Polynomial.Bivariate.fiber_twisted_count`, `Polynomial.Bivariate.global_twisted_count`: the
  counting identities over the fibres.
* `Polynomial.Bivariate.card_le_of_twisted_points`: the stable/unstable dichotomy for one factor
  of the resolvent and one twist.
* `Polynomial.Bivariate.le_of_twisted_counts`: the inequality bookkeeping.
-/

open Polynomial Finset
open scoped Polynomial.Bivariate Nat

namespace Polynomial.Bivariate

/-- **The bookkeeping.** Let `sᵢ ≤ eᵢ q + U` (`i ∈ I`), with `∑ sᵢ = M · n` and `q - D ≤ n`,
`∑ eᵢ = M`, `∑ fᵢ eᵢ = M` and `0 ≤ fᵢ ≤ μ`. Then `∑ fᵢ sᵢ ≥ M q - μ (#I U + M D)`. -/
theorem le_of_twisted_counts {ι : Type*} (I : Finset ι) (s e f : ι → ℝ) {q U M n D μ : ℝ}
    (hs : ∀ i ∈ I, s i ≤ e i * q + U) (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ μ)
    (hsum : ∑ i ∈ I, s i = M * n) (hn : q - D ≤ n) (he : ∑ i ∈ I, e i = M)
    (hfe : ∑ i ∈ I, f i * e i = M) (hU : 0 ≤ U) (_hq : 0 ≤ q) (hM : 0 ≤ M) (hμ : 0 ≤ μ) :
    M * q - μ * (I.card * U + M * D) ≤ ∑ i ∈ I, f i * s i := by
  set t : ι → ℝ := fun i => e i * q + U - s i
  have ht0 : ∀ i ∈ I, 0 ≤ t i := fun i hi => by simp only [t]; linarith [hs i hi]
  have hsumt : ∑ i ∈ I, t i ≤ I.card * U + M * D := by
    simp only [t, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, he,
      Finset.sum_const, nsmul_eq_mul, hsum]
    nlinarith
  have hft : ∑ i ∈ I, f i * t i ≤ μ * ∑ i ∈ I, t i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hf i hi).2 (ht0 i hi)
  have hfU : 0 ≤ ∑ i ∈ I, f i * U := Finset.sum_nonneg fun i hi => mul_nonneg (hf i hi).1 hU
  have hfs : ∑ i ∈ I, f i * s i = q * M + ∑ i ∈ I, f i * U - ∑ i ∈ I, f i * t i := by
    simp only [t, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [show ∑ i ∈ I, f i * (e i * q) = q * ∑ i ∈ I, f i * e i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hfe]
    ring
  rw [hfs]
  nlinarith [mul_le_mul_of_nonneg_left hsumt hμ]

/-- **The counting identities over one fibre.** Suppose every `π ∈ S_m` is attached to exactly
one `Ψ ∈ 𝒪` (through `Z Ψ π`), and let `α ∈ S_m`. Counting, for each `Ψ` and `τ`, the `π` attached
to `Ψ` with `α π = π τ`, the totals are `m!`, and `m!` times the number of fixed points of `α`
when each `τ` is weighted by its number of fixed points. -/
theorem fiber_twisted_count {m : ℕ} {X : Type*} (𝒪 : Finset X)
    (Z : X → Equiv.Perm (Fin m) → Prop) [∀ Ψ π, Decidable (Z Ψ π)]
    (hZ : ∀ π, ∃! Ψ, Ψ ∈ 𝒪 ∧ Z Ψ π) (α : Equiv.Perm (Fin m)) :
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), (univ.filter fun π => Z Ψ π ∧ α * π = π * τ).card = m ! ∧
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), (univ.filter fun i => τ i = i).card *
      (univ.filter fun π => Z Ψ π ∧ α * π = π * τ).card =
      m ! * (univ.filter fun i => α i = i).card := by
  classical
  have hconj : ∀ π τ : Equiv.Perm (Fin m), α * π = π * τ ↔ τ = π⁻¹ * α * π := fun π τ => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm]
  have hone : ∀ π : Equiv.Perm (Fin m), ∑ Ψ ∈ 𝒪, (if Z Ψ π then 1 else 0 : ℕ) = 1 := by
    intro π
    obtain ⟨Ψ, ⟨hΨ, hZΨ⟩, huniq⟩ := hZ π
    rw [Finset.sum_eq_single Ψ (fun Ψ' hΨ' hne => if_neg fun h => hne (huniq Ψ' ⟨hΨ', h⟩))
      (fun h => absurd hΨ h), if_pos hZΨ]
  have key : ∀ (w : Equiv.Perm (Fin m) → ℕ),
      ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), w τ *
        (univ.filter fun π => Z Ψ π ∧ α * π = π * τ).card =
      ∑ π : Equiv.Perm (Fin m), w (π⁻¹ * α * π) := by
    intro w
    calc ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), w τ *
          (univ.filter fun π => Z Ψ π ∧ α * π = π * τ).card
        = ∑ Ψ ∈ 𝒪, ∑ π : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
            w τ * (if Z Ψ π ∧ α * π = π * τ then 1 else 0) := by
          refine Finset.sum_congr rfl fun Ψ _ => ?_
          simp only [Finset.card_filter, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ π : Equiv.Perm (Fin m), ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m),
            w τ * (if Z Ψ π ∧ α * π = π * τ then 1 else 0) := Finset.sum_comm
      _ = _ := ?_
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [hconj, mul_ite, mul_one, mul_zero]
    have : ∀ Ψ ∈ 𝒪, (∑ τ : Equiv.Perm (Fin m),
        if Z Ψ π ∧ τ = π⁻¹ * α * π then w τ else 0) = if Z Ψ π then w (π⁻¹ * α * π) else 0 := by
      intro Ψ _
      by_cases h : Z Ψ π <;> simp [h]
    rw [Finset.sum_congr rfl this]
    calc ∑ Ψ ∈ 𝒪, (if Z Ψ π then w (π⁻¹ * α * π) else 0)
        = w (π⁻¹ * α * π) * ∑ Ψ ∈ 𝒪, (if Z Ψ π then 1 else 0 : ℕ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Ψ _ => by split_ifs <;> simp
      _ = w (π⁻¹ * α * π) := by rw [hone, mul_one]
  refine ⟨?_, ?_⟩
  · simpa only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul, mul_one] using key fun _ => 1
  · rw [key fun τ => (univ.filter fun i => τ i = i).card]
    simp only [GaloisResolventFactors.card_fixed_conj, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- A monic polynomial of degree `n` over an algebraically closed field is a product of `n`
linear factors, labelled by `Fin n`. -/
theorem exists_eq_prod_X_sub_C {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) {p : K[X]}, p.Monic → p.natDegree = n → ∃ b : Fin n → K, p = ∏ i, (X - C (b i)) := by
  intro n
  induction n with
  | zero =>
    intro p hp hn
    exact ⟨Fin.elim0, by rw [eq_one_of_monic_natDegree_zero hp hn]; simp⟩
  | succ n ih =>
    intro p hp hn
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp.ne_zero, hn]; exact_mod_cast Nat.succ_ne_zero n)
    obtain ⟨p', hp'⟩ := dvd_iff_isRoot.mpr hr
    have hmon' : p'.Monic := by
      have := hp; rw [hp'] at this; exact (monic_X_sub_C r).of_mul_monic_left this
    have hdeg' : p'.natDegree = n := by
      have := congrArg natDegree hp'
      rw [(monic_X_sub_C r).natDegree_mul hmon', natDegree_X_sub_C, hn] at this
      omega
    obtain ⟨b, hb⟩ := ih hmon' hdeg'
    exact ⟨Fin.cons r b, by rw [Fin.prod_univ_succ, Fin.cons_zero, hp', hb]; simp⟩

variable {Ω : Type*} [Field Ω]

/-- **The fibre of the resolvent at a good point.** Let `f ∈ Polynomial (Polynomial Ω)` be monic of `Y`-degree `m`,
`c : Fin m → Ω`, and let `α ∈ Ω` with `Δ(α) ≠ 0`. Then the roots `b` of `f(α, Y)` are distinct,
the values `t_π = ∑ cᵢ b_{π i}` are distinct and are the roots of `Φ(α, T)`, and
`R_τ(α, t_π) = Δ(α) t_{π τ}`. -/
theorem exists_fibre_labelling [IsAlgClosed Ω] {m : ℕ} {f : Polynomial (Polynomial Ω)} (hf : f.Monic)
    (hm : f.natDegree = m) (c : Fin m → Ω) {α : Ω}
    (hα : (resolventDisc f fun i => C (c i)).eval α ≠ 0) :
    ∃ b : Fin m → Ω, f.map (evalRingHom α) = ∏ i, (X - C (b i)) ∧ Function.Injective b ∧
      Function.Injective (fun π : Equiv.Perm (Fin m) => ∑ i, c i * b (π i)) ∧
      (galoisResolvent f fun i => C (c i)).map (evalRingHom α) =
        ∏ π : Equiv.Perm (Fin m), (X - C (∑ i, c i * b (π i))) ∧
      ∀ τ π : Equiv.Perm (Fin m), (resolventPerm f (fun i => C (c i)) τ).evalEval α
        (∑ i, c i * b (π i)) =
          (resolventDisc f fun i => C (c i)).eval α * ∑ i, c i * b ((π * τ) i) := by
  classical
  have hmon : (f.map (evalRingHom α)).Monic := hf.map _
  obtain ⟨b, hb⟩ := exists_eq_prod_X_sub_C m hmon (by rw [hf.natDegree_map, hm])
  obtain ⟨h1, h2, h3⟩ := galoisResolvent_spec f (fun i => C (c i)) (evalRingHom α) b hb
  simp only [coe_evalRingHom, eval_C] at h1 h2 h3
  have hu : Function.Injective (fun π : Equiv.Perm (Fin m) => ∑ i, c i * b (π i)) := by
    intro π π' h
    by_contra hne
    apply hα
    rw [h2]
    refine Finset.prod_eq_zero (Finset.mem_univ π) (Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩) ?_)
    exact sub_eq_zero.mpr h
  refine ⟨b, hb, fun i j hij => ?_, hu, h1, fun τ π => ?_⟩
  · by_contra hne
    have := @hu 1 (Equiv.swap i j) (by
      simp only [Equiv.Perm.one_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [Equiv.swap_apply_left, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [Equiv.swap_apply_right, hij]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj])
    exact hne (by simpa using congrArg (· i) this.symm |>.symm)
  · have := h3 τ π
    rw [← map_evalRingHom_eval, this]

/-- **Frobenius permutes the roots of a fibre.** If a ring automorphism `fr` of `Ω` fixes `f`,
the point `α` and the `cᵢ`, it permutes the roots `b` of `f(α, Y)` by some `π_α`, and then
`fr (t_π) = t_{π_α π}`. -/
theorem exists_frobenius_perm {m : ℕ} {f : Polynomial (Polynomial Ω)} (fr : Ω ≃+* Ω)
    (hfr : f.map (mapRingHom (fr : Ω →+* Ω)) = f) {α : Ω} (hα : fr α = α) {b : Fin m → Ω}
    (hb : f.map (evalRingHom α) = ∏ i, (X - C (b i))) (hbinj : Function.Injective b)
    (c : Fin m → Ω) (hc : ∀ i, fr (c i) = c i) :
    ∃ πa : Equiv.Perm (Fin m), (∀ i, b (πa i) = fr (b i)) ∧
      ∀ π : Equiv.Perm (Fin m), fr (∑ i, c i * b (π i)) = ∑ i, c i * b ((πa * π) i) := by
  classical
  have hP : (f.map (evalRingHom α)).map (fr : Ω →+* Ω) = f.map (evalRingHom α) := by
    conv_rhs => rw [← hfr]
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext h <;> simp [hα]
  have hroot : ∀ i, ∃ j, b j = fr (b i) := by
    intro i
    have h0 : (f.map (evalRingHom α)).eval (fr (b i)) = 0 := by
      have h := eval_map_apply (p := f.map (evalRingHom α)) (f := (fr : Ω →+* Ω)) (b i)
      rw [hP] at h
      rw [show fr (b i) = (fr : Ω →+* Ω) (b i) from rfl, h, hb]
      simp [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
    rw [hb, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    exact ⟨j, (sub_eq_zero.mp (by simpa using hj)).symm⟩
  choose σ hσ using hroot
  have hinj : Function.Injective σ := fun i j h => hbinj (fr.injective (by rw [← hσ, ← hσ, h]))
  let πa := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
  refine ⟨πa, fun i => hσ i, fun π => ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hc, Equiv.Perm.mul_apply]
  exact congrArg _ (hσ (π i)).symm

open scoped Classical in
/-- **The bound for one factor and one twist.** For a finite set `S` of points of `Ψ = 0` that
are fixed by the twisted Frobenius `(a, t) ↦ (a, R(a, t) / Δ(a))`: if `Ψ` divides its twisted
composite `G`, Stepanov's bound gives `#S ≤ q + C √q`; otherwise `S` lies on `Ψ = G = 0` and
Bézout gives `#S ≤ 2 D³`. -/
theorem card_le_of_twisted_points [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] {e : ℕ}
    (fr : Ω ≃+* Ω) (hfr : ∀ x, fr x = x ^ p ^ e) {Ψ R : Polynomial (Polynomial Ω)} {Δ : Polynomial Ω}
    (hirr : Irreducible Ψ) {Dz : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ S : Finset (Ω × Ω), (∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧
        (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧ P.1 ^ p ^ e = P.1 ∧
        (Polynomial.C Δ : Polynomial (Polynomial Ω)).evalEval P.1 P.2 ≠ 0 ∧
        (Polynomial.C Δ : Polynomial (Polynomial Ω)).evalEval P.1 P.2 * P.2 ^ p ^ e = R.evalEval P.1 P.2) →
      (S.card : ℝ) ≤ (p : ℝ) ^ e + C * √((p : ℝ) ^ e))
    (hΨD : ∀ j, (Ψ.coeff j).natDegree ≤ Dz) (hΨn : Ψ.natDegree ≤ Dz)
    (hGD : ∀ j, ((twistedComp (fr : Ω →+* Ω) Ψ R Δ).coeff j).natDegree ≤ Dz)
    (hGn : (twistedComp (fr : Ω →+* Ω) Ψ R Δ).natDegree ≤ Dz)
    (S : Finset (Ω × Ω))
    (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
      fr P.1 = P.1 ∧ Δ.eval P.1 ≠ 0 ∧ R.evalEval P.1 P.2 = Δ.eval P.1 * fr P.2)
    (hG : ∀ P ∈ S, (twistedComp (fr : Ω →+* Ω) Ψ R Δ).evalEval P.1 P.2 = 0) :
    (S.card : ℝ) ≤ (if Ψ ∣ twistedComp (fr : Ω →+* Ω) Ψ R Δ then 1 else 0) * (p : ℝ) ^ e +
      (C * √((p : ℝ) ^ e) + 2 * Dz ^ 3) := by
  classical
  have hsq : 0 ≤ C * √((p : ℝ) ^ e) := mul_nonneg hC0 (Real.sqrt_nonneg _)
  split_ifs with hdvd
  · have := hC S fun P hP => by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hS P hP
      refine ⟨h0, h1, by rw [← hfr]; exact h2, by simpa [evalEval_C] using h3, ?_⟩
      rw [h4, evalEval_C, hfr]
    have h2 : (0 : ℝ) ≤ 2 * Dz ^ 3 := by positivity
    linarith
  · have := card_le_of_evalEval_eq_zero_of_not_dvd hirr hdvd hΨD hGD hΨn hGn S
      fun P hP => ⟨(hS P hP).1, hG P hP⟩
    have h1 : (S.card : ℝ) ≤ 2 * Dz ^ 3 := by exact_mod_cast this
    linarith

/-- **The counting identities over all good fibres**, from `fiber_twisted_count`. -/
theorem global_twisted_count {m : ℕ} {A X : Type*} (good : Finset A) (𝒪 : Finset X)
    (Z : A → X → Equiv.Perm (Fin m) → Prop) [∀ a Ψ π, Decidable (Z a Ψ π)]
    (hZ : ∀ a ∈ good, ∀ π, ∃! Ψ, Ψ ∈ 𝒪 ∧ Z a Ψ π) (πF : A → Equiv.Perm (Fin m)) :
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), ((good ×ˢ univ).filter fun x : A × Equiv.Perm (Fin m) =>
        Z x.1 Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ).card = m ! * good.card ∧
    ∑ Ψ ∈ 𝒪, ∑ τ : Equiv.Perm (Fin m), (univ.filter fun i => τ i = i).card *
      ((good ×ˢ univ).filter fun x : A × Equiv.Perm (Fin m) =>
        Z x.1 Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ).card =
      m ! * ∑ a ∈ good, (univ.filter fun i => πF a i = i).card := by
  classical
  have hsplit : ∀ Ψ τ, ((good ×ˢ univ).filter fun x : A × Equiv.Perm (Fin m) =>
      Z x.1 Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ).card =
      ∑ a ∈ good, (univ.filter fun π => Z a Ψ π ∧ πF a * π = π * τ).card := by
    intro Ψ τ
    rw [Finset.card_filter, Finset.sum_product]
    simp only [Finset.card_filter]
  simp only [hsplit, Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun Ψ _ => Finset.sum_comm, Finset.sum_comm]
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm, (fiber_twisted_count 𝒪 (Z a) (hZ a ha) (πF a)).1, mul_one]
  · rw [Finset.sum_comm, Finset.sum_congr rfl fun Ψ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    exact (fiber_twisted_count 𝒪 (Z a) (hZ a ha) (πF a)).2

/-- The final arithmetic of the lower bound. -/
theorem sub_mul_sqrt_le_of_twisted_counts {M m q S N I C B D s : ℝ} (hM : 0 < M) (hm : 0 ≤ m)
    (hs : 1 ≤ s) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hI : I ≤ M * M)
    (key : M * q - m * (I * (C * s + B) + M * D) ≤ M * S) (hSN : S ≤ N) :
    q - (m * M * C + m * M * B + m * D + M) * s ≤ N := by
  have hU : 0 ≤ C * s + B := by positivity
  have h2 : m * (I * (C * s + B) + M * D) ≤ m * (M * M * (C * s + B) + M * D) := by
    gcongr
  have h3 : M * (q - m * (M * (C * s + B) + D)) ≤ M * S := by nlinarith
  have h4 : q - m * (M * (C * s + B) + D) ≤ S := le_of_mul_le_mul_left h3 hM
  have h5 : m * (M * (C * s + B) + D) ≤ (m * M * C + m * M * B + m * D + M) * s := by
    have : 0 ≤ m * M * B + m * D := by positivity
    nlinarith
  linarith

universe u

/-- **The lower bound `q - c √q` for a monic absolutely irreducible plane curve.** For every
`m` there is `c` such that for every finite field `𝔽_q` and every `g ∈ 𝔽_q[X][Y]` monic of
`Y`-degree and total degree `m`, with `∂g/∂Y ≠ 0` and `g` irreducible over `𝔽̄_q`, the curve
`g = 0` has at least `q - c √q` points in `𝔽_q²`. -/
theorem exists_card_ge_of_monic (m : ℕ) :
    ∃ c : ℝ, ∀ (F : Type u) [Field F] [Fintype F] (g : F[X][Y]), g.Monic → g.natDegree = m →
      WeightedDegreeLE 1 m g → derivative g ≠ 0 →
      (∃ s : ℕ, Fintype.card F = s ^ 2) →
      Irreducible (g.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
      (Fintype.card F : ℝ) - c * √(Fintype.card F) ≤
        ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun F _ _ g hg hgm _ _ _ hirr => ?_⟩
    exact (hirr.not_isUnit
      (by rw [eq_one_of_monic_natDegree_zero hg hgm, Polynomial.map_one]; exact isUnit_one)).elim
  obtain ⟨D, hD⟩ := exists_natDegree_resolvent_le.{u} m m
  set M := m.factorial
  set T := D + M
  set r := D + T * D
  choose Cf hCf using fun j => exists_card_le_add_mul_sqrt.{u} j T r
  set Cmax : ℝ := ∑ j ∈ range (M + 1), |Cf j|
  set Dz : ℕ := M * (D + D) + T + M * D + M
  set B : ℝ := 2 * (Dz : ℝ) ^ 3
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hB0 : 0 ≤ B := by positivity
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
  refine ⟨m * M * Cmax + m * M * B + m * D + M, fun F _ _ g hg hgm hgw hgd hSquare hirr => ?_⟩
  set q := Fintype.card F
  have hsq0 : (0 : ℝ) ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have hncard0 : (0 : ℝ) ≤ ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) := by positivity
  by_cases hq : q ≤ M ^ 2
  · -- small `q`: the left side is `≤ 0`
    have h1 : √(q : ℝ) ≤ M := by
      rw [show (M : ℝ) = √((M : ℝ) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
    have h2 : (q : ℝ) = √(q : ℝ) * √(q : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
    have h3 : 0 ≤ (m * M * Cmax + m * M * B + m * D : ℝ) := by positivity
    nlinarith
  push Not at hq
  -- the field `F`, its algebraic closure `Ω` and the Frobenius `fr = (·) ^ q`
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have := hchar
  have : Fact p.Prime := ⟨hp⟩
  set alg := algebraMap F (AlgebraicClosure F)
  have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap alg.injective p
  have : PerfectRing (AlgebraicClosure F) p := PerfectField.toPerfectRing p
  set e : ℕ := (n : ℕ)
  have he : 0 < e := n.pos
  have hqe : q = p ^ e := hcard
  have heven : Even e := by
    obtain ⟨s, hs⟩ := hSquare
    have hpow : p ^ e = s ^ 2 := hqe.symm.trans hs
    have h := congrArg (fun x : ℕ => x.factorization p) hpow
    rw [Nat.factorization_pow_self hp, Nat.factorization_pow] at h
    simp only [Finsupp.smul_apply, smul_eq_mul] at h
    exact ⟨s.factorization p, by omega⟩
  set fr := iterateFrobeniusEquiv (AlgebraicClosure F) p e
  have hfrx : ∀ x, fr x = x ^ p ^ e := fun x => iterateFrobeniusEquiv_def _ p e x
  have hfrφ : ∀ a : F, fr (alg a) = alg a := fun a => by
    rw [hfrx, ← map_pow, ← hqe, FiniteField.pow_card]
  -- the curve over `Ω`
  set f : (AlgebraicClosure F)[X][Y] := g.map (mapRingHom alg)
  have hf : f.Monic := hg.map _
  have hinjX : Function.Injective (mapRingHom alg) := Polynomial.map_injective _ alg.injective
  have hfm : f.natDegree = m := by rw [natDegree_map_eq_of_injective hinjX, hgm]
  have hfcoeff : ∀ j, (f.coeff j).natDegree ≤ m := fun j => by
    rw [coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (hgm ▸ hgw.coeff_natDegree_le j)
  have hfd : derivative f ≠ 0 := by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hinjX).mpr hgd
  have hfsep : (f.map (algebraMap (AlgebraicClosure F)[X]
      (FractionRing (AlgebraicClosure F)[X]))).Separable := by
    have hirrK := (hf.isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (AlgebraicClosure F)[X])).mp hirr
    refine (Polynomial.separable_iff_derivative_ne_zero hirrK).mpr ?_
    rw [derivative_map]
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective _ _)).mpr hfd
  have hfr : f.map (mapRingHom (fr : AlgebraicClosure F →+* AlgebraicClosure F)) = f := by
    simp only [f, Polynomial.map_map, mapRingHom_comp]
    congr 2
    exact RingHom.ext hfrφ
  -- the coefficients `cᵢ ∈ F` of the resolvent
  set S0 : Finset (AlgebraicClosure F)[X] := univ.image fun a : F => (C (alg a) : _)
  have hS0 : S0.card = q :=
    Finset.card_image_of_injective _ fun a b h => alg.injective (C_injective h)
  obtain ⟨c0, hc0S, hΔ0⟩ := exists_resolventDisc_ne_zero f hf hfm hfsep S0 (by rw [hS0]; exact hq)
  have hac : ∀ i, ∃ a : F, (C (alg a) : (AlgebraicClosure F)[X]) = c0 i := fun i => by
    simpa [S0] using hc0S i
  choose ac hac using hac
  set c' : Fin m → AlgebraicClosure F := fun i => alg (ac i)
  have hc0 : c0 = fun i => C (c' i) := _root_.funext fun i => (hac i).symm
  rw [hc0] at hΔ0
  have hc' : ∀ i, fr (c' i) = c' i := fun i => hfrφ _
  -- the factors of the resolvent and the degree bounds
  obtain ⟨𝒪, h𝒪, hprod, hcnt1, hcnt2⟩ :=
    exists_factors_galoisResolvent f hf hfm hirr hfsep fr hfr c' hc' hΔ0
  obtain ⟨hΦD, hΔD, hRD⟩ := hD _ f c' hf hfm hfcoeff
  set Φ := galoisResolvent f fun i => C (c' i)
  set Δ := resolventDisc f fun i => C (c' i)
  -- the good fibres
  set good : Finset F := univ.filter fun a => Δ.eval (alg a) ≠ 0
  have hgood : (q : ℝ) - D ≤ good.card := by
    have hbad : (univ.filter fun a : F => ¬ Δ.eval (alg a) ≠ 0).card ≤ D := by
      refine (Finset.card_le_card_of_injOn alg (t := Δ.roots.toFinset) (fun a ha => ?_)
        alg.injective.injOn).trans ((Multiset.toFinset_card_le _).trans
          ((card_roots' _).trans hΔD))
      have ha' := (Finset.mem_filter.mp ha).2
      push Not at ha'
      exact Multiset.mem_toFinset.mpr ((mem_roots hΔ0).mpr ha')
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset F))
      (fun a => Δ.eval (alg a) ≠ 0)
    rw [Finset.card_univ] at this
    have h' : (q : ℝ) = good.card + (univ.filter fun a : F => ¬ Δ.eval (alg a) ≠ 0).card := by
      exact_mod_cast this.symm
    have h'' : ((univ.filter fun a : F => ¬ Δ.eval (alg a) ≠ 0).card : ℝ) ≤ D := by
      exact_mod_cast hbad
    linarith
  -- the labelled fibres and the Frobenius permutations
  have hfib : ∀ a ∈ good, ∃ b : Fin m → AlgebraicClosure F, ∃ πa : Equiv.Perm (Fin m),
      f.map (evalRingHom (alg a)) = ∏ i, (X - C (b i)) ∧ Function.Injective b ∧
      Function.Injective (fun π : Equiv.Perm (Fin m) => ∑ i, c' i * b (π i)) ∧
      Φ.map (evalRingHom (alg a)) = ∏ π : Equiv.Perm (Fin m), (X - C (∑ i, c' i * b (π i))) ∧
      (∀ τ π : Equiv.Perm (Fin m), (resolventPerm f (fun i => C (c' i)) τ).evalEval (alg a)
        (∑ i, c' i * b (π i)) = Δ.eval (alg a) * ∑ i, c' i * b ((π * τ) i)) ∧
      (∀ i, b (πa i) = fr (b i)) ∧
      ∀ π : Equiv.Perm (Fin m), fr (∑ i, c' i * b (π i)) = ∑ i, c' i * b ((πa * π) i) := by
    intro a ha
    obtain ⟨b, hb, hbinj, hu, hΦa, hRa⟩ :=
      exists_fibre_labelling hf hfm c' (Finset.mem_filter.mp ha).2
    obtain ⟨πa, h1, h2⟩ := exists_frobenius_perm fr hfr (hfrφ a) hb hbinj c' hc'
    exact ⟨b, πa, hb, hbinj, hu, hΦa, hRa, h1, h2⟩
  choose! bF πF hbF using hfib
  set u : F → Equiv.Perm (Fin m) → AlgebraicClosure F := fun a π => ∑ i, c' i * bF a (π i)
  set Z : F → (AlgebraicClosure F)[X][Y] → Equiv.Perm (Fin m) → Prop :=
    fun a Ψ π => Ψ.evalEval (alg a) (u a π) = 0
  have hZ : ∀ a ∈ good, ∀ π, ∃! Ψ, Ψ ∈ 𝒪 ∧ Z a Ψ π := fun a ha π =>
    (existsUnique_factor_root hprod (hbF a ha).2.2.1 (hbF a ha).2.2.2.1 π).1
  have hsimple : ∀ a ∈ good, ∀ π, ∀ Ψ ∈ 𝒪, Z a Ψ π →
      (derivative Ψ).evalEval (alg a) (u a π) ≠ 0 := fun a ha π =>
    (existsUnique_factor_root hprod (hbF a ha).2.2.1 (hbF a ha).2.2.2.1 π).2
  -- degree bounds for the factors and the twists
  have hΦmon : Φ.Monic := galoisResolvent_monic _ _
  have hΦdeg : Φ.natDegree = M := by
    obtain ⟨b, hb⟩ := exists_eq_prod_X_sub_C m (hf.map (evalRingHom (0 : AlgebraicClosure F)))
      (by rw [hf.natDegree_map, hfm])
    have h := (galoisResolvent_spec f (fun i => C (c' i)) (evalRingHom 0) b hb).1
    rw [← hΦmon.natDegree_map (evalRingHom 0)]
    show (Φ.map _).natDegree = M
    rw [h, natDegree_prod_of_monic _ _ fun π _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, smul_eq_mul, mul_one, M]
  have hΦw : WeightedDegreeLE 1 T Φ := fun j hj => by
    have hjM : j ≤ M := hΦdeg ▸ le_natDegree_of_ne_zero hj
    have := hΦD j
    simp only [T]; omega
  have h𝒪deg : ∀ Ψ ∈ 𝒪, Ψ.natDegree ≤ M ∧ WeightedDegreeLE 1 T Ψ := by
    intro Ψ hΨ
    have hdvd : Ψ ∣ Φ := hprod ▸ Finset.dvd_prod_of_mem _ hΨ
    exact ⟨hΦdeg ▸ natDegree_le_of_dvd hdvd hΦmon.ne_zero,
      WeightedDegreeLE.of_dvd hΦmon.ne_zero hdvd hΦw⟩
  have h𝒪w : ∀ Ψ ∈ 𝒪, WeightedDegreeLE T (T * Ψ.natDegree) Ψ := by
    intro Ψ hΨ j hj
    have hj' : j ≤ Ψ.natDegree := le_natDegree_of_ne_zero hj
    rcases hj'.lt_or_eq with hlt | heq
    · have h1 := (h𝒪deg Ψ hΨ).2.coeff_natDegree_le j
      have : T * j + T ≤ T * Ψ.natDegree := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
      omega
    · subst heq
      rw [(h𝒪 Ψ hΨ).1.coeff_natDegree, natDegree_one, zero_add]
  have hRw : ∀ τ, WeightedDegreeLE T r (resolventPerm f (fun i => C (c' i)) τ) := by
    intro τ j hj
    have hj' : j ≤ D := (le_natDegree_of_ne_zero hj).trans (hRD τ).1
    exact Nat.add_le_add ((hRD τ).2 j) (Nat.mul_le_mul_left T hj')
  have hΔw : WeightedDegreeLE T r (C Δ : (AlgebraicClosure F)[X][Y]) :=
    WeightedDegreeLE.C (hΔD.trans (Nat.le_add_right _ _))
  -- the point sets and their bounds
  set G : (AlgebraicClosure F)[X][Y] → Equiv.Perm (Fin m) → (AlgebraicClosure F)[X][Y] :=
    fun Ψ τ => twistedComp (fr : AlgebraicClosure F →+* AlgebraicClosure F) Ψ
      (resolventPerm f (fun i => C (c' i)) τ) Δ
  set Fset : (AlgebraicClosure F)[X][Y] → Equiv.Perm (Fin m) → Finset (F × Equiv.Perm (Fin m)) :=
    fun Ψ τ => (good ×ˢ univ).filter fun x => Z x.1 Ψ x.2 ∧ πF x.1 * x.2 = x.2 * τ
  have hq' : (q : ℝ) = (p : ℝ) ^ e := by rw [hqe]; push_cast; ring
  have hbound : ∀ Ψ ∈ 𝒪, ∀ τ, ((Fset Ψ τ).card : ℝ) ≤
      (if Ψ ∣ G Ψ τ then 1 else 0) * (q : ℝ) + (Cmax * √(q : ℝ) + B) := by
    intro Ψ hΨ τ
    set Sset := (Fset Ψ τ).image fun x => (alg x.1, u x.1 x.2)
    have hcard : Sset.card = (Fset Ψ τ).card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      have hx' := (Finset.mem_filter.mp hx).1
      have hy' := (Finset.mem_filter.mp hy).1
      simp only [Prod.mk.injEq] at hxy
      have h1 : x.1 = y.1 := alg.injective hxy.1
      have hxg : x.1 ∈ good := (Finset.mem_product.mp hx').1
      have h2 : x.2 = y.2 := (hbF x.1 hxg).2.2.1 (by
        have := hxy.2; simp only [u] at this; rw [h1] at this ⊢; exact this)
      exact Prod.ext h1 h2
    -- the points of `Sset` satisfy the hypotheses of the one-factor bound
    have hS' : ∀ P ∈ Sset, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
        fr P.1 = P.1 ∧ Δ.eval P.1 ≠ 0 ∧ (resolventPerm f (fun i => C (c' i)) τ).evalEval P.1 P.2 =
          Δ.eval P.1 * fr P.2 := fun P hP => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨hx1, hx2, hx3⟩ := Finset.mem_filter.mp hx
      have hxg : x.1 ∈ good := (Finset.mem_product.mp hx1).1
      refine ⟨hx2, hsimple x.1 hxg x.2 Ψ hΨ hx2, hfrφ x.1, (Finset.mem_filter.mp hxg).2, ?_⟩
      simp only [u]
      rw [(hbF x.1 hxg).2.2.2.2.1 τ x.2, (hbF x.1 hxg).2.2.2.2.2.2 x.2, hx3]
    rw [← hcard, hq']
    refine card_le_of_twisted_points p fr hfrx (h𝒪 Ψ hΨ).2 hCmax0 (fun S hS => ?_)
      (fun j => ((h𝒪deg Ψ hΨ).2.coeff_natDegree_le j).trans (by simp only [Dz]; omega))
      ((h𝒪deg Ψ hΨ).1.trans (by simp only [Dz]; omega)) (fun j => ?_) ?_ Sset hS'
      (fun P hP => ?_)
    · -- Stepanov's bound for the factor `Ψ`
      by_cases hd : derivative Ψ = 0
      · have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun P hP =>
          (hS P hP).2.1 (by rw [hd]; simp)
        rw [hS0, Finset.card_empty, Nat.cast_zero]
        positivity
      · have h := hCf Ψ.natDegree (AlgebraicClosure F) p e he heven Ψ
          (resolventPerm f (fun i => C (c' i)) τ) (C Δ) (h𝒪 Ψ hΨ).1 (h𝒪 Ψ hΨ).2 hd rfl
          (h𝒪w Ψ hΨ) (hRw τ) hΔw S hS
        have hCle : Cf Ψ.natDegree ≤ Cmax :=
          (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Cf j|)
            (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (h𝒪deg Ψ hΨ).1)))
        nlinarith [Real.sqrt_nonneg ((p : ℝ) ^ e)]
    · -- the coefficients of the twisted composite
      have hw0 := weightedDegreeLE_zero_twistedComp (fr : AlgebraicClosure F →+* AlgebraicClosure F)
        (Ψ := Ψ) (R := resolventPerm f (fun i => C (c' i)) τ) (Δ := Δ) (DΨ := T) (DR := D)
        (DΔ := D) (fun j _ => by simpa using (h𝒪deg Ψ hΨ).2.coeff_natDegree_le j)
        (fun j _ => by simpa using (hRD τ).2 j) hΔD
      refine (hw0.coeff_natDegree_le j).trans ?_
      have : Ψ.natDegree * (D + D) ≤ M * (D + D) := Nat.mul_le_mul_right _ (h𝒪deg Ψ hΨ).1
      simp only [Dz]; omega
    · refine (natDegree_twistedComp_le _ _ _ _).trans ?_
      have : Ψ.natDegree * (resolventPerm f (fun i => C (c' i)) τ).natDegree ≤ M * D :=
        Nat.mul_le_mul (h𝒪deg Ψ hΨ).1 (hRD τ).1
      simp only [Dz]; omega
    · obtain ⟨h0, -, h2, -, h4⟩ := hS' P hP
      rw [evalEval_twistedComp _ _ _ _ h2 h4, h0, map_zero, mul_zero]
  -- the fixed points of the Frobenius permutations are the `F`-points of `g`
  have hfix : ∀ a ∈ good, (univ.filter fun i => πF a i = i).card =
      (univ.filter fun y : F => g.evalEval a y = 0).card := by
    intro a ha
    obtain ⟨hb, hbinj, -, -, -, hπ1, -⟩ := hbF a ha
    have hroot : ∀ x, f.evalEval (alg a) x = ∏ i, (x - bF a i) := fun x => by
      rw [← map_evalRingHom_eval, hb, eval_prod]; simp
    have halg : ∀ y : F, f.evalEval (alg a) (alg y) = alg (g.evalEval a y) := fun y =>
      map_mapRingHom_evalEval alg g a y
    have himg : (univ.filter fun i => πF a i = i).image (bF a) =
        (univ.filter fun y : F => g.evalEval a y = 0).image alg := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hfixi : fr (bF a i) = bF a i := by rw [← hπ1, hi]
        obtain ⟨y, hy⟩ := FiniteField.exists_algebraMap_eq_of_pow_card_eq (F := F)
          (x := bF a i) (by
            have h := hfrx (bF a i)
            rw [hfixi, ← hqe] at h
            exact h.symm)
        refine ⟨y, alg.injective ?_, hy⟩
        rw [map_zero, ← halg, hy, hroot]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
      · rintro ⟨y, hy, rfl⟩
        have h0 : ∏ i, (alg y - bF a i) = 0 := by rw [← hroot, halg, hy, map_zero]
        obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h0
        have hi' : alg y = bF a i := sub_eq_zero.mp hi
        refine ⟨i, hbinj ?_, hi'.symm⟩
        rw [hπ1, ← hi', hfrφ]
    rw [← Finset.card_image_of_injective _ hbinj, himg,
      Finset.card_image_of_injective _ alg.injective]
  -- the `F`-points over the good fibres
  have hpoints : ∑ a ∈ good, (univ.filter fun y : F => g.evalEval a y = 0).card ≤
      {P : F × F | g.evalEval P.1 P.2 = 0}.ncard := by
    rw [← Finset.card_sigma]
    have := Finset.card_le_card_of_injOn (fun x : Σ _ : F, F => (x.1, x.2))
      (s := good.sigma fun a => univ.filter fun y : F => g.evalEval a y = 0)
      (t := univ.filter fun P : F × F => g.evalEval P.1 P.2 = 0)
      (fun x hx => by
        obtain ⟨-, h⟩ := Finset.mem_sigma.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
      (fun x _ y _ h => by
        simp only [Prod.mk.injEq] at h
        exact Sigma.ext h.1 (heq_of_eq h.2))
    refine this.trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext P
    simp
  -- the number of factors
  have h𝒪card : 𝒪.card ≤ M := by
    calc 𝒪.card = ∑ Ψ ∈ 𝒪, 1 := by simp
      _ ≤ ∑ Ψ ∈ 𝒪, Ψ.natDegree := Finset.sum_le_sum fun Ψ hΨ =>
          (h𝒪 Ψ hΨ).1.natDegree_pos_of_not_isUnit (h𝒪 Ψ hΨ).2.not_isUnit
      _ = Φ.natDegree := by
          rw [← hprod, natDegree_prod_of_monic _ _ fun Ψ hΨ => (h𝒪 Ψ hΨ).1]
      _ = M := hΦdeg
  -- the bookkeeping
  obtain ⟨hsum1, hsum2⟩ := global_twisted_count good 𝒪 Z hZ πF
  set I := 𝒪 ×ˢ (univ : Finset (Equiv.Perm (Fin m)))
  set sF : (AlgebraicClosure F)[X][Y] × Equiv.Perm (Fin m) → ℝ :=
    fun x => ((Fset x.1 x.2).card : ℝ)
  set eF : (AlgebraicClosure F)[X][Y] × Equiv.Perm (Fin m) → ℝ :=
    fun x => if x.1 ∣ G x.1 x.2 then 1 else 0
  set fF : (AlgebraicClosure F)[X][Y] × Equiv.Perm (Fin m) → ℝ :=
    fun x => ((univ.filter fun i => x.2 i = i).card : ℝ)
  have hU : 0 ≤ Cmax * √(q : ℝ) + B := by positivity
  have hs : ∀ x ∈ I, sF x ≤ eF x * q + (Cmax * √(q : ℝ) + B) := fun x hx =>
    hbound x.1 (Finset.mem_product.mp hx).1 x.2
  have hfF : ∀ x ∈ I, 0 ≤ fF x ∧ fF x ≤ m := fun x _ => ⟨by positivity, by
    have := Finset.card_filter_le (univ : Finset (Fin m)) fun i => x.2 i = i
    simp only [Finset.card_univ, Fintype.card_fin] at this
    simp only [fF]
    exact_mod_cast this⟩
  have hsumI : ∑ x ∈ I, sF x = M * good.card := by
    rw [Finset.sum_product]
    simp only [sF]
    exact_mod_cast hsum1
  have heI : ∑ x ∈ I, eF x = M := by
    rw [Finset.sum_product]
    simp only [eF, Finset.sum_boole]
    exact_mod_cast hcnt1
  have hfeI : ∑ x ∈ I, fF x * eF x = M := by
    rw [Finset.sum_product]
    simp only [fF, eF, mul_ite, mul_one, mul_zero]
    simp only [← Finset.sum_filter]
    exact_mod_cast hcnt2
  have hfsI : ∑ x ∈ I, fF x * sF x =
      M * ∑ a ∈ good, ((univ.filter fun y : F => g.evalEval a y = 0).card : ℝ) := by
    rw [Finset.sum_product]
    have h := congrArg (Nat.cast : ℕ → ℝ) hsum2
    push_cast at h
    rw [Finset.sum_congr rfl fun a ha => (congrArg (Nat.cast : ℕ → ℝ) (hfix a ha)).symm]
    exact h
  have key := le_of_twisted_counts I sF eF fF hs hfF hsumI hgood heI hfeI hU (by positivity)
    (by positivity) (by positivity)
  rw [hfsI] at key
  have hpts : ∑ a ∈ good, ((univ.filter fun y : F => g.evalEval a y = 0).card : ℝ) ≤
      ({P : F × F | g.evalEval P.1 P.2 = 0}.ncard : ℝ) := by exact_mod_cast hpoints
  have hIcard : (I.card : ℝ) ≤ M * M := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_right _ h𝒪card
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hsq1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Fintype.card_pos
  exact sub_mul_sqrt_le_of_twisted_counts hMpos (by positivity) hsq1 hCmax0 hB0 (by positivity)
    hIcard key hpts

end Polynomial.Bivariate

end CurveSource14

-- Source: StacksFrontier/RingTheory/Polynomial/StepanovBound.lean
section CurveSource15
/-!
# The Weil lower bound for absolutely irreducible plane curves

Let `F` be a finite field with `q` elements and let `f ∈ F[x, y]` be irreducible over an algebraic
closure of `F`, of total degree at most `d`. Then `f` has at least `q - c √q` zeros in `F²`, where
`c` depends only on `d`.

## Main results

* `MvPolynomial.exists_card_zeroSet_ge_of_absolutelyIrreducible`: the Weil lower bound for
  absolutely irreducible plane curves.
-/

open Polynomial
open scoped Polynomial.Bivariate

universe u

namespace MvPolynomial

open Polynomial.Bivariate

/-- **The Weil lower bound for absolutely irreducible plane curves over square finite fields.** There is `c`, depending
only on `d`, such that over every finite field `F` with `q` elements every `f ∈ F[x, y]` of total
degree at most `d` which is irreducible over an algebraic closure of `F` has at least `q - c √q`
zeros in `F²`. -/
theorem exists_card_zeroSet_ge_of_absolutelyIrreducible (d : ℕ) :
    ∃ c : ℝ, ∀ (F : Type u) [Field F] [Fintype F] (f : MvPolynomial (Fin 2) F),
      f.totalDegree ≤ d → (∃ s : ℕ, Fintype.card F = s ^ 2) →
      Irreducible (f.map (algebraMap F (AlgebraicClosure F))) →
      (Fintype.card F : ℝ) - c * √(Fintype.card F) ≤
        ({p : Fin 2 → F | MvPolynomial.eval p f = 0}.ncard : ℝ) := by
  choose cm hcm using fun m => Polynomial.Bivariate.exists_card_ge_of_monic.{u} m
  set S : ℝ := ∑ m ∈ Finset.range (d + 1), |cm m|
  have hS : 0 ≤ S := Finset.sum_nonneg fun m _ => abs_nonneg (cm m)
  refine ⟨S + √(d + 2), fun F _ _ f hfd hSquare hirr => ?_⟩
  have hsq := Real.sqrt_nonneg (Fintype.card F : ℝ)
  have hss : √(Fintype.card F : ℝ) * √(Fintype.card F) = Fintype.card F :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  rcases le_or_gt (Fintype.card F) (d + 1) with hq | hq
  · have hle : √(Fintype.card F : ℝ) ≤ √(d + 2) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : Fintype.card F ≤ d + 2))
    have : (Fintype.card F : ℝ) ≤ (S + √(d + 2)) * √(Fintype.card F) := by
      nlinarith [mul_le_mul_of_nonneg_right hle hsq]
    exact (sub_nonpos.mpr this).trans (Nat.cast_nonneg _)
  · obtain ⟨g, hmon, -, hnat, hw, hder, hirr', hcard⟩ :=
      exists_monic_normalization f hirr (lt_of_le_of_lt (by omega) hq)
    rw [hnat] at hw
    have h := hcm f.totalDegree F g hmon hnat hw hder hSquare hirr'
    rw [← hcard] at h
    have hcS : cm f.totalDegree ≤ S + √(d + 2) :=
      (le_abs_self _).trans ((Finset.single_le_sum (fun m _ => abs_nonneg (cm m))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hfd))).trans
          (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    nlinarith [mul_le_mul_of_nonneg_right hcS hsq]

end MvPolynomial

end CurveSource15

end

namespace OMA.KacQuasifree

open MvPolynomial

/-- A geometric irreducible factor through a specified zero. -/
private theorem exists_factor_vanishing {K ι : Type} [Field K] [Finite ι]
    (a : ι → K) (P : MvPolynomial ι K) (hP : P ≠ 0) (ha : eval a P = 0) :
    ∃ g : MvPolynomial ι K, Irreducible g ∧ g ∣ P ∧ eval a g = 0 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hP rfl).elim
  | unit u hu => exact ((hu.map (eval a)).ne_zero ha).elim
  | mul b g _ hg ih =>
    rw [map_mul, mul_eq_zero] at ha
    rcases ha with ha | ha
    · exact ⟨g, hg, dvd_mul_right _ _, ha⟩
    · obtain ⟨r, hr, hdiv, hzero⟩ := ih (right_ne_zero_of_mul hP) ha
      exact ⟨r, hr, hdiv.trans (dvd_mul_left _ _), hzero⟩

/-- At a zero where a partial derivative is nonzero, the unique geometric
factor through the zero can be normalized to have fixed coefficients. -/
theorem exists_fixed_factor_at_simple_zero {K ι : Type} [Field K] [Finite ι]
    (F : K ≃+* K) (P : MvPolynomial ι K) (a : ι → K) (i : ι)
    (hP : map F.toRingHom P = P) (ha : F ∘ a = a)
    (hz : eval a P = 0) (hs : eval a (pderiv i P) ≠ 0) :
    ∃ g : MvPolynomial ι K, Irreducible g ∧ g ∣ P ∧ map F.toRingHom g = g ∧ eval a g = 0 := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨g, hg, ⟨q, hq⟩, hga⟩ := exists_factor_vanishing a P hP0 hz
  have hqa : eval a q ≠ 0 := by
    intro h
    apply hs
    rw [hq, pderiv_mul, map_add, map_mul, map_mul, h, hga, mul_zero, zero_mul, add_zero]
  let g' := map F.toRingHom g
  have hg' : Irreducible g' :=
    (MulEquiv.irreducible_iff (mapEquiv ι F).toMulEquiv).mpr hg
  have hg'a : eval a g' = 0 := by
    change eval a (map F.toRingHom g) = 0
    rw [eval_map, ← ha]
    exact (eval₂_comp F.toRingHom a g).symm.trans (by rw [hga, map_zero])
  have hdiv : g' ∣ P := by
    rw [← hP, hq, map_mul]
    exact dvd_mul_right _ _
  have hdivg : g' ∣ g := by
    rw [hq] at hdiv
    rcases hg'.prime.dvd_or_dvd hdiv with h | ⟨r, hr⟩
    · exact h
    · exact (hqa (by rw [hr, map_mul, hg'a, zero_mul])).elim
  obtain ⟨u, hu⟩ := hg'.associated_of_dvd hg hdivg
  obtain ⟨c, hc, huc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  change g' * (u : MvPolynomial ι K) = g at hu
  rw [huc] at hu
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hg.ne_zero
  let b := g.coeff m
  have hb : b ≠ 0 := hm
  let f := C b⁻¹ * g
  have hf : Associated f g := by
    refine associated_of_dvd_dvd ?_ (dvd_mul_left _ _)
    exact ⟨C b, by dsimp [f]; rw [mul_comm _ (C b), ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]⟩
  have hscalar : F b * c = b := by
    have he := congrArg (coeff m) hu
    rw [mul_comm, coeff_C_mul, coeff_map] at he
    exact (mul_comm _ _).trans he
  refine ⟨f, hf.irreducible_iff.mpr hg, hf.dvd.trans ⟨q, hq⟩, ?_, by simp [f, hga]⟩
  ext k
  rw [coeff_map]
  change F ((C b⁻¹ * g).coeff k) = (C b⁻¹ * g).coeff k
  have he := congrArg (coeff k) hu
  rw [mul_comm, coeff_C_mul, coeff_map] at he
  have hratio : (F b)⁻¹ = b⁻¹ * c := by
    field_simp [hb, (map_ne_zero F).mpr hb]
    simpa [mul_comm] using hscalar.symm
  rw [coeff_C_mul, map_mul, map_inv₀, hratio, mul_assoc]
  exact congrArg (b⁻¹ * ·) he

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

private theorem exists_polynomial_over_fixedField {ι K : Type} [Field K] (F : K →+* K)
    (H : MvPolynomial ι K) (hH : map F H = H) :
    ∃ P : MvPolynomial ι (F.eqLocusField (RingHom.id K)),
      map (F.eqLocusField (RingHom.id K)).subtype P = H := by
  classical
  let E := F.eqLocusField (RingHom.id K)
  have hcoeff (e : ι →₀ ℕ) : F (H.coeff e) = H.coeff e := by
    rw [← coeff_map, hH]
  let P := ∑ e ∈ H.support, monomial e (⟨H.coeff e, hcoeff e⟩ : E)
  refine ⟨P, ?_⟩
  simp only [P, map_sum, map_monomial]
  exact support_sum_monomial_coeff H

/-- The boundary of a plane section meets the component through the smooth
point in at most a bounded number of points. -/
private theorem plane_boundary_count {K L : Type} [Field K] [Field L] [Finite L]
    (e : L →+* K) (f g : MvPolynomial (Fin 2) K) (hf : Irreducible f) (hfg : ¬ f ∣ g)
    (D : ℕ) (hfd : f.totalDegree ≤ D) (hgd : g.totalDegree ≤ D) :
    Nat.card {z : Fin 2 → L // eval (e ∘ z) f = 0 ∧ eval (e ∘ z) g = 0} ≤ 2 * D ^ 3 := by
  classical
  let Z := {z : Fin 2 → L // eval (e ∘ z) f = 0 ∧ eval (e ∘ z) g = 0}
  let : Fintype Z := Fintype.ofFinite _
  let v (z : Z) := (e (z.1 0), e (z.1 1))
  have hv : Function.Injective v := by
    intro x y h
    apply Subtype.ext
    funext i
    fin_cases i
    · exact e.injective (congrArg Prod.fst h)
    · exact e.injective (congrArg Prod.snd h)
  let B := Polynomial.Bivariate.equivMvPolynomial K
  have hdeg (F : MvPolynomial (Fin 2) K) (hF : F.totalDegree ≤ D) :
      ∀ i, ((B.symm F).coeff i).natDegree ≤ D := by
    intro i
    by_cases h : (B.symm F).coeff i = 0
    · simp [h]
    · exact (Nat.le_add_right _ _).trans
        ((Polynomial.Bivariate.natDegree_coeff_add_le_totalDegree (B.symm F) i h).trans
          (by rwa [B.apply_symm_apply]))
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_image_of_injective _ hv]
  refine Polynomial.Bivariate.card_le_of_evalEval_eq_zero_of_not_dvd
    (f := B.symm f) (g := B.symm g) ((MulEquiv.irreducible_iff B.symm.toMulEquiv).mpr hf)
    (fun h => hfg (by simpa only [B.apply_symm_apply] using map_dvd B h))
    (hdeg f hfd) (hdeg g hgd) ?_ ?_ _ ?_
  · exact (Polynomial.Bivariate.natDegree_le_totalDegree _).trans (by rwa [B.apply_symm_apply])
  · exact (Polynomial.Bivariate.natDegree_le_totalDegree _).trans (by rwa [B.apply_symm_apply])
  · intro P hP
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hP
    have he (F : MvPolynomial (Fin 2) K) : eval (e ∘ z.1) F =
        (B.symm F).evalEval (v z).1 (v z).2 := by
      have h := Polynomial.Bivariate.eval_equivMvPolynomial (B.symm F) (e ∘ z.1)
      change eval (e ∘ z.1) (B (B.symm F)) = _ at h
      rwa [B.apply_symm_apply] at h
    rw [← he f, ← he g]
    exact z.2

/-- Every plane section with a smooth fixed point contains a rational component.
The uniform plane-curve estimate applies to that component alone. -/
private theorem exists_plane_count_threshold (D : ℕ) :
    ∃ B : ℕ, ∀ {K : Type} [Field K] (F : K ≃+* K)
      [Fintype (F.toRingHom.eqLocusField (RingHom.id K))]
      [IsAlgClosure (F.toRingHom.eqLocusField (RingHom.id K)) K],
      B ≤ Nat.card (F.toRingHom.eqLocusField (RingHom.id K)) →
      (∃ s : ℕ, Nat.card (F.toRingHom.eqLocusField (RingHom.id K)) = s ^ 2) →
      ∀ (P R : MvPolynomial (Fin 2) K) (a : Fin 2 → K), P.totalDegree ≤ D → R.totalDegree ≤ D →
        map F.toRingHom P = P → F ∘ a = a → eval a P = 0 → eval a R ≠ 0 → eval a (pderiv 0 P) ≠ 0 →
        let L := F.toRingHom.eqLocusField (RingHom.id K)
        Nat.card L ≤ 2 * Nat.card {z : Fin 2 → L // eval (L.subtype ∘ z) P = 0 ∧ eval (L.subtype ∘ z) R ≠ 0} := by
  classical
  obtain ⟨c, hc⟩ := exists_card_zeroSet_ge_of_absolutelyIrreducible.{0} D
  obtain ⟨B, hB⟩ := exists_nat_gt ((4 * |c|) ^ 2)
  refine ⟨max B (8 * D ^ 3), fun {K} _ F _ _ hq hSquare P R a hD hRD hP hF ha hRa hs => ?_⟩
  let L := F.toRingHom.eqLocusField (RingHom.id K)
  obtain ⟨g, hg, hdiv, hfix, hga⟩ := exists_fixed_factor_at_simple_zero F P a 0 hP hF ha hs
  obtain ⟨g₀, hg₀⟩ := exists_polynomial_over_fixedField F.toRingHom g hfix
  have hP0 : P ≠ 0 := by rintro rfl; simp at hs
  have hD₀ : g₀.totalDegree ≤ D := by
    have hdeg : (map L.subtype g₀).totalDegree = g₀.totalDegree := by
      simp only [totalDegree, support_map_of_injective _ L.subtype.injective]
    exact hdeg ▸ hg₀ ▸ (totalDegree_le_of_dvd_of_isDomain hdiv hP0).trans hD
  let e := IsAlgClosure.equiv L (AlgebraicClosure L) K
  have habs : Irreducible (map (algebraMap L (AlgebraicClosure L)) g₀) := by
    apply (MulEquiv.irreducible_iff (mapEquiv (Fin 2) e.toRingEquiv).toMulEquiv).mp
    change Irreducible (map e.toRingHom (map (algebraMap L (AlgebraicClosure L)) g₀))
    rw [map_map, show e.toRingHom.comp (algebraMap L (AlgebraicClosure L)) = L.subtype from
      RingHom.ext e.commutes, hg₀]
    exact hg
  let S := {z : Fin 2 → L | eval z g₀ = 0}
  let Good := {z : S // eval (L.subtype ∘ z.1) R ≠ 0}
  let Bad := {z : S // ¬ eval (L.subtype ∘ z.1) R ≠ 0}
  let T := {z : Fin 2 → L // eval (L.subtype ∘ z) P = 0 ∧ eval (L.subtype ∘ z) R ≠ 0}
  have hgS (z : S) : eval (L.subtype ∘ z.1) g = 0 := by
    have he := (eval₂_comp L.subtype z.1 g₀).symm
    rw [← eval_map, hg₀, show eval z.1 g₀ = 0 from z.2, map_zero] at he
    exact he
  let incl : Good → T := fun z => ⟨z.1.1, (by
    obtain ⟨w, rfl⟩ := hdiv
    rw [map_mul, hgS z.1, zero_mul]), z.2⟩
  have hGood : Nat.card Good ≤ Nat.card T := Nat.card_le_card_of_injective incl fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun w : T => w.1) h))
  have hgR : ¬ g ∣ R := by
    rintro ⟨u, rfl⟩
    exact hRa (by rw [map_mul, hga, zero_mul])
  have hBad : Nat.card Bad ≤ 2 * D ^ 3 := by
    let U := {z : Fin 2 → L // eval (L.subtype ∘ z) g = 0 ∧ eval (L.subtype ∘ z) R = 0}
    let f (z : Bad) : U := ⟨z.1.1, hgS z.1, not_ne_iff.mp z.2⟩
    exact (Nat.card_le_card_of_injective f fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun w : U => w.1) h))).trans
      (plane_boundary_count L.subtype g R hg hgR D ((totalDegree_le_of_dvd_of_isDomain hdiv hP0).trans hD) hRD)
  have hsum : Nat.card S = Nat.card Good + Nat.card Bad := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (fun z : S => eval (L.subtype ∘ z.1) R ≠ 0))).symm
  have hSquare' : ∃ s : ℕ, Fintype.card L = s ^ 2 := by
    rwa [← Nat.card_eq_fintype_card]
  have hlower := hc L g₀ hD₀ hSquare' habs
  rw [← Nat.card_eq_fintype_card] at hlower
  let q := Nat.card L
  have hq' : (4 * |c|) ^ 2 ≤ (q : ℝ) := hB.le.trans (by exact_mod_cast (le_max_left _ _).trans hq)
  have h4c : 4 * |c| ≤ √(q : ℝ) := by
    nlinarith [Real.sqrt_nonneg (q : ℝ), Real.sq_sqrt (Nat.cast_nonneg q : 0 ≤ (q : ℝ)), abs_nonneg c]
  have herr : 4 * c * √(q : ℝ) ≤ q := by
    calc
      _ ≤ √(q : ℝ) * √(q : ℝ) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_abs_self c) (by norm_num)).trans h4c) (Real.sqrt_nonneg _)
      _ = q := Real.mul_self_sqrt (Nat.cast_nonneg q)
  have hS : 3 * q ≤ 4 * Nat.card S := by
    have h : 3 * (q : ℝ) ≤ 4 * Nat.card S := by change (q : ℝ) - c * √(q : ℝ) ≤ Nat.card S at hlower; linarith
    exact_mod_cast h
  have hq'' : 8 * D ^ 3 ≤ q := (le_max_right _ _).trans hq
  change q ≤ 2 * Nat.card T
  omega


end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

/-- The `u`-th line through the projection of `a`, retaining the transverse coordinate. -/
private def radialCoordinates {R : Type} [CommRing R] {n : ℕ}
    (a : Option (Fin (n + 1)) → R) (u : Fin n → R) (z : Fin 2 → R) :
    Option (Fin (n + 1)) → R :=
  Option.elim' (z 0) (Fin.cons (a (some 0) + z 1)
    (fun i => a (some i.succ) + u i * z 1))

private theorem map_radialCoordinates {R S : Type} [CommRing R] [CommRing S]
    {n : ℕ} (f : R →+* S) (a : Option (Fin (n + 1)) → R) (u : Fin n → R) (z : Fin 2 → R) :
    f ∘ radialCoordinates a u z = radialCoordinates (f ∘ a) (f ∘ u) (f ∘ z) := by
  funext i
  rcases i with _ | i
  · rfl
  · cases i using Fin.cases <;> simp [radialCoordinates]

private noncomputable def radialSlice {R : Type} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Option (Fin (n + 1))) R)
    (a : Option (Fin (n + 1)) → R) (u : Fin n → R) : MvPolynomial (Fin 2) R :=
  aeval (radialCoordinates (C ∘ a) (C ∘ u) X) f

private theorem eval_radialSlice {R : Type} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Option (Fin (n + 1))) R)
    (a : Option (Fin (n + 1)) → R) (u : Fin n → R) (z : Fin 2 → R) :
    eval z (radialSlice f a u) = eval (radialCoordinates a u z) f := by
  let e : MvPolynomial (Fin 2) R →ₐ[R] R := aeval z
  change e (aeval (radialCoordinates (C ∘ a) (C ∘ u) X) f) = _
  rw [comp_aeval_apply]
  change aeval (e.toRingHom ∘ radialCoordinates (C ∘ a) (C ∘ u) X) f = _
  rw [map_radialCoordinates]
  have hc : e.toRingHom.comp C = RingHom.id R := by ext c; simp [e]
  have hx : e.toRingHom ∘ X = z := funext fun i => aeval_X z i
  rw [hx, ← Function.comp_assoc, ← Function.comp_assoc]
  change aeval (radialCoordinates (⇑(e.toRingHom.comp C) ∘ a)
    (⇑(e.toRingHom.comp C) ∘ u) z) f = _
  rw [hc]
  rfl

private theorem map_radialSlice {K L : Type} [Field K] [Field L] {n : ℕ}
    (φ : K →+* L) (f : MvPolynomial (Option (Fin (n + 1))) K)
    (a : Option (Fin (n + 1)) → K) (u : Fin n → K) :
    map φ (radialSlice f a u) = radialSlice (map φ f) (φ ∘ a) (φ ∘ u) := by
  simp only [radialSlice, aeval_eq_bind₁, map_bind₁]
  change bind₁ ((map φ) ∘ radialCoordinates (C ∘ a) (C ∘ u) X) (map φ f) = _
  rw [map_radialCoordinates]
  have hc : (map φ : MvPolynomial (Fin 2) K →+* _).comp C = C.comp φ := by ext c; simp
  have hx : (map φ : MvPolynomial (Fin 2) K →+* _) ∘ X = X := funext fun i => map_X _ _
  rw [hx, ← Function.comp_assoc, ← Function.comp_assoc]
  change bind₁ (radialCoordinates (⇑((map φ).comp C) ∘ a) (⇑((map φ).comp C) ∘ u) X) _ = _
  rw [hc]
  rfl

private theorem pderiv_radialSlice {R : Type} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Option (Fin (n + 1))) R)
    (a : Option (Fin (n + 1)) → R) (u : Fin n → R) :
    pderiv 0 (radialSlice f a u) = radialSlice (pderiv none f) a u := by
  classical
  let v := radialCoordinates (C ∘ a) (C ∘ u) (X : Fin 2 → MvPolynomial (Fin 2) R)
  have hv (i : Option (Fin (n + 1))) : (pderiv 0) (v i) =
      aeval v (pderiv none (X i : MvPolynomial (Option (Fin (n + 1))) R)) := by
    rcases i with _ | i
    · simp [v, radialCoordinates]
    · cases i using Fin.cases <;> simp [v, radialCoordinates, pderiv_X]
  change pderiv 0 (aeval v f) = aeval v (pderiv none f)
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add g h hg hh => simp only [map_add, hg, hh]
  | mul_X g i hg => simp only [map_mul, pderiv_mul, aeval_X, hg, hv, map_add]

private theorem totalDegree_aeval_le_of_linear {R ι κ : Type} [CommRing R]
    (v : ι → MvPolynomial κ R) (hv : ∀ i, (v i).totalDegree ≤ 1) (f : MvPolynomial ι R) :
    (aeval v f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff f, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow (v i) (e i)).trans (by simpa using Nat.mul_le_mul_left (e i) (hv i))).trans
      (le_totalDegree he)

private theorem totalDegree_radialSlice_le {K : Type} [Field K] {n : ℕ}
    (f : MvPolynomial (Option (Fin (n + 1))) K)
    (a : Option (Fin (n + 1)) → K) (u : Fin n → K) :
    (radialSlice f a u).totalDegree ≤ f.totalDegree := by
  apply totalDegree_aeval_le_of_linear
  rintro (_ | i)
  · simp [radialCoordinates]
  · cases i using Fin.cases with
    | zero => exact (totalDegree_add _ _).trans (by simp)
    | succ i =>
      apply (totalDegree_add _ _).trans
      simp only [Function.comp_apply, totalDegree_C, zero_le, max_eq_right]
      exact (totalDegree_mul _ _).trans (by simp)

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

private theorem exists_hypersurface_smooth_zero {K ι : Type} [Field K] [IsAlgClosed K] [Finite ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] {H R : MvPolynomial ι K} (hH : Irreducible H) (hR : R ∉ Ideal.span {H}) :
    ∃ (i : ι) (a : ι → K), eval a H = 0 ∧ eval a (pderiv i H) ≠ 0 ∧ eval a R ≠ 0 := by
  classical
  have hex : ∃ i, pderiv i H ≠ 0 := by
    by_contra! h
    obtain ⟨g, hg⟩ := exists_pow_eq_of_forall_pderiv_eq_zero p h
    exact not_irreducible_pow (Fact.out : p.Prime).ne_one (hg ▸ hH)
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < H.totalDegree := by
    by_contra! h
    obtain he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    rw [he, pderiv_C] at hi
    exact hi rfl
  have hdeg : (pderiv i H).totalDegree < H.totalDegree := by
    apply (Finset.sup_lt_iff hpos).2
    intro m hm
    have hm' : m + Finsupp.single i 1 ∈ H.support := by
      have hc := mem_support_iff.mp hm
      rw [coeff_pderiv] at hc
      exact mem_support_iff.mpr (left_ne_zero_of_mul hc)
    have he := le_totalDegree hm'
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at he
    omega
  let I : Ideal (MvPolynomial ι K) := Ideal.span {H}
  let : I.IsPrime := (Ideal.span_singleton_prime hH.ne_zero).mpr hH.prime
  have hmem : pderiv i H * R ∉ vanishingIdeal K (zeroLocus K I) := by
    rw [IsPrime.vanishingIdeal_zeroLocus]
    intro hm
    exact ((inferInstance : I.IsPrime).mem_or_mem hm).elim
      (fun h => hdeg.not_ge (totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp h) hi)) hR
  rw [mem_vanishingIdeal_iff] at hmem
  push Not at hmem
  obtain ⟨a, ha, hda⟩ := hmem
  rw [map_mul, mul_ne_zero_iff] at hda
  exact ⟨i, a, ha H (Ideal.subset_span (Set.mem_singleton H)), hda⟩

private theorem radialCoordinates_zero_last {K : Type} [Field K] {n : ℕ}
    (a : Option (Fin (n + 1)) → K) (u : Fin n → K) (z : Fin 2 → K) (hz : z 1 = 0) :
    radialCoordinates a u z = Option.elim' (z 0) (a ∘ some) := by
  funext i
  rcases i with _ | i
  · rfl
  · cases i using Fin.cases <;> simp [radialCoordinates, hz]

private theorem finite_radial_axis_zeros {K : Type} [Field K] {n : ℕ}
    (H : MvPolynomial (Option (Fin (n + 1))) K) (a : Option (Fin (n + 1)) → K)
    (ha : eval a (pderiv none H) ≠ 0) :
    Finite {y : K // eval (Option.elim' y (a ∘ some)) H = 0} := by
  let v := Option.elim' (Polynomial.X : Polynomial K) (Polynomial.C ∘ a ∘ some)
  have he (y : K) (f : MvPolynomial (Option (Fin (n + 1))) K) :
      (aeval v f).eval y = eval (Option.elim' y (a ∘ some)) f := by
    change Polynomial.aeval y (aeval v f) = _
    rw [comp_aeval_apply]
    change aeval (fun i => Polynomial.aeval y (v i)) f = aeval _ f
    apply congrArg (fun w => aeval w f)
    funext i
    cases i <;> simp [v]
  have hd (f : MvPolynomial (Option (Fin (n + 1))) K) :
      Polynomial.derivative (aeval v f) = aeval v (pderiv none f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, Polynomial.derivative_mul, hf, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      cases i <;> simp [v, pderiv_X, mul_comm, add_comm]
  have hA : Option.elim' (a none) (a ∘ some) = a := funext fun i => by cases i <;> rfl
  have hn : aeval v H ≠ 0 := by
    intro h
    have h' := he (a none) (pderiv none H)
    rw [hA, ← hd, h, map_zero, Polynomial.eval_zero] at h'
    exact ha h'.symm
  have hs : {y : K | (aeval v H).IsRoot y} = {y : K | eval (Option.elim' y (a ∘ some)) H = 0} := by
    ext y
    exact congrArg (· = 0) (he y H) |>.to_iff
  change Finite (↥{y : K | eval (Option.elim' y (a ∘ some)) H = 0})
  rw [← hs]
  exact (Polynomial.finite_setOfPred_isRoot hn).to_subtype

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

/-- Each line through the smooth point yields a plane section with a component
through that point defined over the fixed field. Away from the common axis,
the direction and the two plane coordinates are recovered from the point. -/
private theorem radial_count {K : Type} [Field K] {n : ℕ}
    (F : K ≃+* K) [Fintype (F.toRingHom.eqLocusField (RingHom.id K))]
    (H R : MvPolynomial (Option (Fin (n + 1))) K) (a : Option (Fin (n + 1)) → K)
    (hH : map F.toRingHom H = H) (hF : F ∘ a = a)
    (ha : eval a H = 0) (hd : eval a (pderiv none H) ≠ 0) (hRa : eval a R ≠ 0)
    (lower : ∀ P S : MvPolynomial (Fin 2) K, ∀ w : Fin 2 → K,
      P.totalDegree ≤ max H.totalDegree R.totalDegree → S.totalDegree ≤ max H.totalDegree R.totalDegree →
      map F.toRingHom P = P → F ∘ w = w → eval w P = 0 → eval w S ≠ 0 → eval w (pderiv 0 P) ≠ 0 →
      let L := F.toRingHom.eqLocusField (RingHom.id K)
      Nat.card L ≤ 2 * Nat.card {z : Fin 2 → L // eval (L.subtype ∘ z) P = 0 ∧ eval (L.subtype ∘ z) S ≠ 0})
    (hq : 4 * Nat.card {y : K // eval (Option.elim' y (a ∘ some)) H = 0} ≤
      Nat.card (F.toRingHom.eqLocusField (RingHom.id K))) :
    let L := F.toRingHom.eqLocusField (RingHom.id K)
    Nat.card L ^ (n + 1) ≤ 4 * Nat.card {x : Option (Fin (n + 1)) → L // eval (L.subtype ∘ x) H = 0 ∧ eval (L.subtype ∘ x) R ≠ 0} := by
  classical
  let L := F.toRingHom.eqLocusField (RingHom.id K)
  let T := {x : Option (Fin (n + 1)) → L // eval (L.subtype ∘ x) H = 0 ∧ eval (L.subtype ∘ x) R ≠ 0}
  let W := {y : K // eval (Option.elim' y (a ∘ some)) H = 0}
  let : Finite W := finite_radial_axis_zeros H a hd
  let V := Fin n → L
  let a₀ : Option (Fin (n + 1)) → L := fun i => ⟨a i, congrFun hF i⟩
  let P (u : V) := radialSlice H a (L.subtype ∘ u)
  let R' (u : V) := radialSlice R a (L.subtype ∘ u)
  let S (u : V) := {z : Fin 2 → L // eval (L.subtype ∘ z) (P u) = 0 ∧ eval (L.subtype ∘ z) (R' u) ≠ 0}
  let good (u : V) := {z : S u // z.1 1 ≠ 0}
  have hGood (u : V) : Nat.card L ≤ 4 * Nat.card (good u) := by
    let w : Fin 2 → K := ![a none, 0]
    have hw : F ∘ w = w := by
      funext i
      fin_cases i
      · exact congrFun hF none
      · exact map_zero F
    have hFu : F ∘ (L.subtype ∘ u) = L.subtype ∘ u := funext fun i => (u i).2
    have hP : map F.toRingHom (P u) = P u := by
      change map F.toRingHom (radialSlice H a (L.subtype ∘ u)) = _
      rw [map_radialSlice, hH]
      change radialSlice H (F ∘ a) (F ∘ (L.subtype ∘ u)) = _
      rw [hF, hFu]
    have hw' : radialCoordinates a (L.subtype ∘ u) w = a := by
      rw [radialCoordinates_zero_last _ _ _ rfl]
      funext i
      cases i <;> rfl
    have hwS : eval w (P u) = 0 := by
      rw [show P u = radialSlice H a (L.subtype ∘ u) from rfl, eval_radialSlice, hw', ha]
    have hdS : eval w (pderiv 0 (P u)) ≠ 0 := by
      rw [show P u = radialSlice H a (L.subtype ∘ u) from rfl, pderiv_radialSlice, eval_radialSlice, hw']
      exact hd
    have hwR : eval w (R' u) ≠ 0 := by
      rw [show R' u = radialSlice R a (L.subtype ∘ u) from rfl, eval_radialSlice, hw']
      exact hRa
    have hlow : Nat.card L ≤ 2 * Nat.card (S u) := lower (P u) (R' u) w
      ((totalDegree_radialSlice_le H a _).trans (le_max_left _ _))
      ((totalDegree_radialSlice_le R a _).trans (le_max_right _ _)) hP hw hwS hwR hdS
    let bad := {z : S u // ¬ z.1 1 ≠ 0}
    let incl : bad → W := fun z => ⟨z.1.1 0, by
      have hz := z.1.2.1
      have h0 : (L.subtype ∘ z.1.1) 1 = 0 := by
        change L.subtype (z.1.1 1) = 0
        rw [not_ne_iff.mp z.2, map_zero]
      change eval (L.subtype ∘ z.1.1) (radialSlice H a (L.subtype ∘ u)) = 0 at hz
      rw [eval_radialSlice, radialCoordinates_zero_last _ _ _ h0] at hz
      exact hz⟩
    have hbad : Nat.card bad ≤ Nat.card W := Nat.card_le_card_of_injective incl (by
      intro z z' h
      apply Subtype.ext
      apply Subtype.ext
      funext i
      fin_cases i
      · exact L.subtype.injective (congrArg (fun y : W => y.1) h)
      · exact (not_ne_iff.mp z.2).trans (not_ne_iff.mp z'.2).symm)
    have hsplit : Nat.card (good u) + Nat.card bad = Nat.card (S u) := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl (fun z : S u => z.1 1 ≠ 0))
    change 4 * Nat.card W ≤ Nat.card L at hq
    omega
  let incl : (Σ u : V, good u) → T := fun z =>
    ⟨radialCoordinates a₀ z.1 z.2.1.1, by
      rw [map_radialCoordinates L.subtype]
      rw [← eval_radialSlice, ← eval_radialSlice]
      exact z.2.1.2⟩
  have hinj : Function.Injective incl := by
    rintro ⟨u, z⟩ ⟨u', z'⟩ h
    have he := congrArg (fun x : T => x.1) h
    have h0 : z.1.1 0 = z'.1.1 0 := congrFun he none
    have h1 : z.1.1 1 = z'.1.1 1 := add_left_cancel (congrFun he (some 0))
    have hu : u = u' := by
      funext i
      have hi : a₀ (some i.succ) + u i * z.1.1 1 = a₀ (some i.succ) + u' i * z'.1.1 1 :=
        congrFun he (some i.succ)
      rw [← h1] at hi
      exact mul_right_cancel₀ z.2 (add_left_cancel hi)
    subst u'
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h0
    · exact h1
  change Nat.card L ^ (n + 1) ≤ 4 * Nat.card T
  calc
    _ = ∑ _u : V, Nat.card L := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, pow_succ]
      rfl
    _ ≤ ∑ u : V, 4 * Nat.card (good u) := Finset.sum_le_sum (fun u _ => hGood u)
    _ = 4 * Nat.card (Σ u : V, good u) := by rw [Nat.card_sigma, Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ hinj)

end OMA.KacQuasifree

namespace OMA.KacQuasifree

open MvPolynomial

private theorem fixedField_isAlgClosure {K : Type} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    (j : ℕ) : IsAlgClosure ((iterateFrobenius K p j).eqLocusField (RingHom.id K)) K := by
  let E := (iterateFrobenius K p j).eqLocusField (RingHom.id K)
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  obtain ⟨m, hm, hmx⟩ := Function.mem_periodicPts.mp (mem_periodicPts_frobenius_of_algebraic p x)
  change (frobenius K p)^[m] x = x at hmx
  rw [← coe_iterateFrobenius, iterateFrobenius_def] at hmx
  refine ⟨Polynomial.X ^ (p ^ m) - Polynomial.X,
    FiniteField.X_pow_card_pow_sub_X_ne_zero E hm.ne' (Fact.out : p.Prime).one_lt, ?_⟩
  simp [hmx]

private theorem radial_growth {K : Type} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    {n : ℕ} (H R : MvPolynomial (Option (Fin (n + 1))) K) (a : Option (Fin (n + 1)) → K)
    (ha : eval a H = 0) (hd : eval a (pderiv none H) ≠ 0) (hRa : eval a R ≠ 0) :
    ∃ r B : ℕ, 0 < r ∧ ∀ j : ℕ, B ≤ j → 0 < j → r ∣ j →
      (p ^ j) ^ (n + 1) ≤ 4 * Nat.card {z : Option (Fin (n + 1)) → K //
        (eval z H = 0 ∧ eval z R ≠ 0) ∧ iterateFrobenius K p j ∘ z = z} := by
  classical
  obtain ⟨M, hM⟩ := exists_plane_count_threshold (max H.totalDegree R.totalDegree)
  let W := {y : K // eval (Option.elim' y (a ∘ some)) H = 0}
  obtain ⟨r, hr, hH⟩ := exists_iterateFrobenius_fixes_polynomial_finset p {H}
  obtain ⟨s, hs, hsFix⟩ := exists_pos_common_period (frobenius K p) a
    (fun i => mem_periodicPts_frobenius_of_algebraic p (a i))
  refine ⟨r * s * 2, max M (4 * Nat.card W), by positivity, fun j hB hj hjrs => ?_⟩
  have hrs : r * s ∣ j := (dvd_mul_right (r * s) 2).trans hjrs
  have hSquarePeriod : 2 ∣ j := (dvd_mul_left 2 (r * s)).trans hjrs
  let F := iterateFrobeniusEquiv K p j
  let L := F.toRingHom.eqLocusField (RingHom.id K)
  let : Finite L := finite_frobeniusFixedField F.toRingHom
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt hj.ne') (iterateFrobeniusEquiv_def K p j)
  let : Fintype L := Fintype.ofFinite L
  let : IsAlgClosure L K := fixedField_isAlgClosure p j
  have hL : Nat.card L = p ^ j := natCard_iterateFrobenius_fixedField p hj
  have hlarge : max M (4 * Nat.card W) ≤ Nat.card L := by
    rw [hL]
    exact hB.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hH' : map F.toRingHom H = H := by
    apply iterateFrobenius_map_polynomial_of_dvd p ((dvd_mul_right r s).trans hrs)
    exact hH H (Finset.mem_singleton_self H)
  have ha' : F ∘ a = a := by
    funext i
    change (iterateFrobenius K p j) (a i) = a i
    rw [coe_iterateFrobenius]
    exact (hsFix i).trans_dvd ((dvd_mul_left s r).trans hrs)
  have hSquare : ∃ b : ℕ, Nat.card L = b ^ 2 := by
    obtain ⟨i, hi⟩ := hSquarePeriod
    exact ⟨p ^ i, by rw [hL, hi, mul_comm, pow_mul]⟩
  have lower := radial_count F H R a hH' ha' ha hd hRa (hM F ((le_max_left _ _).trans hlarge) hSquare)
    ((le_max_right _ _).trans hlarge)
  change Nat.card L ^ (n + 1) ≤
    4 * Nat.card {x : Option (Fin (n + 1)) → L // eval (L.subtype ∘ x) H = 0 ∧ eval (L.subtype ∘ x) R ≠ 0} at lower
  rw [hL] at lower
  let Y := {z : Option (Fin (n + 1)) → K // (eval z H = 0 ∧ eval z R ≠ 0) ∧ iterateFrobenius K p j ∘ z = z}
  let : Finite Y := finite_fixed_affine_points p {z | eval z H = 0 ∧ eval z R ≠ 0} hj
  let incl : {x : Option (Fin (n + 1)) → L // eval (L.subtype ∘ x) H = 0 ∧ eval (L.subtype ∘ x) R ≠ 0} → Y :=
    fun z => ⟨L.subtype ∘ z.1, z.2, funext fun i => (z.1 i).2⟩
  refine lower.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective incl ?_))
  intro x y h
  apply Subtype.ext
  funext i
  exact L.subtype.injective (congrFun (congrArg (fun z : Y => z.1) h) i)

/-- Weak Lang–Weil by plane sections through a smooth point. The choice of
axis is immaterial, and all coefficients and the smooth point are rational
simultaneously along a subsequence of field extensions. -/
theorem hypersurfacePointLowerBound_of_radial_slices {K : Type} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K] :
    HypersurfacePointLowerBound K p := by
  intro s H R hH hR hs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨i, a, ha, hd, hRa⟩ := exists_hypersurface_smooth_zero p hH hR
  let e := Equiv.swap (none : Option (Fin (n + 1))) i
  let H' := rename e H
  have he : e ∘ e = id := funext fun j => Equiv.swap_apply_self _ _ j
  have hrename (P : MvPolynomial (Option (Fin (n + 1))) K) :
      eval (a ∘ e) (rename e P) = eval a P := by
    rw [eval_rename, Function.comp_assoc, he, Function.comp_id]
  have hd' : eval (a ∘ e) (pderiv none H') ≠ 0 := by
    have he' : e i = none := Equiv.swap_apply_right _ _
    rw [← he', show H' = rename e H from rfl, pderiv_rename e.injective, hrename]
    exact hd
  obtain ⟨r, B, hr, hcount⟩ := radial_growth p H' (rename e R) (a ∘ e) ((hrename H).trans ha) hd'
    ((hrename R).symm ▸ hRa)
  refine ⟨4, r, B, by decide, hr, fun j hB hj hjr => (hcount j hB hj hjr).trans ?_⟩
  apply Nat.mul_le_mul_left
  let F := iterateFrobenius K p j
  let X := {z : Option (Fin (n + 1)) → K // (eval z H' = 0 ∧ eval z (rename e R) ≠ 0) ∧ F ∘ z = z}
  let Y := {z : Option (Fin (n + 1)) → K // (eval z H = 0 ∧ eval z R ≠ 0) ∧ F ∘ z = z}
  let : Finite Y := finite_fixed_affine_points p {z | eval z H = 0 ∧ eval z R ≠ 0} hj
  let incl : X → Y := fun z => ⟨z.1 ∘ e, ⟨(eval_rename e z.1 H).symm.trans z.2.1.1,
    (eval_rename e z.1 R) ▸ z.2.1.2⟩, by rw [← Function.comp_assoc, z.2.2]⟩
  apply Nat.card_le_card_of_injective incl
  intro x y h
  apply Subtype.ext
  funext j
  have hh : x.1 (e (e.symm j)) = y.1 (e (e.symm j)) := congrFun (congrArg (fun z : Y => z.1) h) _
  simpa only [Equiv.apply_symm_apply] using hh

end OMA.KacQuasifree

theorem OMA.solution : type_of% @OMA.S_mo_289073.main :=
  OMA.KacQuasifree.kac_comparison_of_primeOpenPointLowerBound (by
    intro p
    let : Fact p.1.Prime := ⟨p.2⟩
    let K := AlgebraicClosure (ZMod p.1)
    exact fun {n d} => OMA.KacQuasifree.primeOpenPointLowerBound_of_hypersurfacePointLowerBound
      (K := K) p.1 (OMA.KacQuasifree.hypersurfacePointLowerBound_of_radial_slices p.1)
      (n := n) (d := d))
