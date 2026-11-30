import OMAStatements.S_mo_420421

open MvPolynomial Matrix

-- A polynomial relation among the ratios would vanish at every nonzero point.
private theorem card_le_of_polynomial_ratios
    {F ι δ : Type} [Field F] [Infinite F] [Fintype ι] [Nonempty ι] [Fintype δ]
    (D : MvPolynomial δ F) (N : ι → MvPolynomial δ F)
    (h : ∀ x : ι → F, x ≠ 0 → ∃ t : δ → F, eval t D ≠ 0 ∧
      ∀ i, eval t (N i) = eval t D * x i) :
    Fintype.card ι ≤ Fintype.card δ := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  have hx₁ : (fun _ : ι => (1 : F)) ≠ 0 :=
    fun e => one_ne_zero (congrFun e i₀)
  obtain ⟨t₁, ht₁, _⟩ := h _ hx₁
  have hD : D ≠ 0 := fun e => ht₁ (by simp [e])
  let R := MvPolynomial δ F
  let A := Localization.Away D
  let : IsDomain A := Localization.Away.isDomain hD
  have hsub : Submonoid.powers D ≤ nonZeroDivisors R := by
    rintro a ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hD)
  have hinj : Function.Injective (algebraMap R A) := IsLocalization.injective A hsub
  let : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hinj
  let : Algebra.IsAlgebraic R A := IsLocalization.isAlgebraic A (Submonoid.powers D)
  let J : A := IsLocalization.Away.invSelf D
  let q (i : ι) : A := algebraMap R A (N i) * J
  have hq : AlgebraicIndependent F q := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP
    have hvanish (x : ι → F) (hx : x ≠ 0) : eval x P = 0 := by
      obtain ⟨t, hdt, hnt⟩ := h x hx
      have hu : IsUnit ((aeval t : R →ₐ[F] F) D) := isUnit_iff_ne_zero.mpr hdt
      let e : A →ₐ[F] F :=
        IsLocalization.Away.liftAlgHom D hu
      have he (r : R) : e (algebraMap R A r) = eval t r :=
        IsLocalization.Away.lift_eq D hu r
      have hprod : eval t D * e J = 1 := by
        calc
          eval t D * e J = e (algebraMap R A D * J) := by rw [map_mul, he D]
          _ = 1 := by rw [IsLocalization.Away.mul_invSelf (S := A) D, map_one]
      have heq (i : ι) : e (q i) = x i := by
        simp only [q, map_mul, he, hnt]
        rw [mul_right_comm, hprod, one_mul]
      have hz : (e.comp (aeval q)) P = 0 := by
        change e (aeval q P) = 0
        rw [hP, map_zero]
      rwa [MvPolynomial.comp_aeval, show (fun i => e (q i)) = x from funext heq] at hz
    have hp' : X i₀ * P = 0 := by
      apply MvPolynomial.funext
      intro x
      by_cases hx : x = 0
      · subst x
        simp
      · simp [hvanish x hx]
    exact (mul_eq_zero.mp hp').resolve_left (X_ne_zero i₀)
  have hdim := hq.cardinalMk_le_trdeg
  have ht : Algebra.trdeg F A = Algebra.trdeg F R := by
    rw [← trdeg_add_eq F R (A := A), trdeg_eq_zero (R := R) (A := A), add_zero]
  rw [ht, MvPolynomial.trdeg_of_isDomain] at hdim
  simpa using hdim

private noncomputable def linearPolynomial
    {F W δ : Type} [Field F] [AddCommGroup W] [Module F W] [Fintype δ]
    (b : Module.Basis δ F W) (l : W →ₗ[F] F) : MvPolynomial δ F :=
  ∑ j, C (l (b j)) * X j

private theorem eval_linearPolynomial
    {F W δ : Type} [Field F] [AddCommGroup W] [Module F W] [Fintype δ]
    (b : Module.Basis δ F W) (l : W →ₗ[F] F) (w : W) :
    eval (fun j => b.repr w j) (linearPolynomial b l) = l w := by
  classical
  calc
    _ = ∑ j, l (b.repr w j • b j) := by
      simp [linearPolynomial, mul_comm]
    _ = l w := by rw [← map_sum, b.sum_repr]

-- Apply the adjugate to the coordinate equation for multiplication by the second component.
private theorem exists_quotient_polynomials
    {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (V : Submodule F (K × K))
    (h : ∀ a : K, a ≠ 0 → ∃ w : V, (w : K × K).2 ≠ 0 ∧
      (w : K × K).1 = (w : K × K).2 * a) :
    ∃ (D : MvPolynomial (Fin (Module.finrank F V)) F)
      (N : Fin (Module.finrank F K) → MvPolynomial (Fin (Module.finrank F V)) F),
      ∀ x : Fin (Module.finrank F K) → F, x ≠ 0 →
        ∃ t : Fin (Module.finrank F V) → F, eval t D ≠ 0 ∧
          ∀ i, eval t (N i) = eval t D * x i := by
  classical
  let ι := Fin (Module.finrank F K)
  let δ := Fin (Module.finrank F V)
  let b := Module.finBasis F V
  let c := Module.finBasis F K
  let fst : V →ₗ[F] K := (LinearMap.fst F K K).comp V.subtype
  let snd : V →ₗ[F] K := (LinearMap.snd F K K).comp V.subtype
  let M : Matrix ι ι (MvPolynomial δ F) := fun i j =>
    linearPolynomial b ((c.coord i).comp ((LinearMap.mulRight F (c j)).comp snd))
  let U : ι → MvPolynomial δ F := fun i => linearPolynomial b ((c.coord i).comp fst)
  refine ⟨M.det, M.adjugate *ᵥ U, ?_⟩
  intro x hx
  let a := c.equivFun.symm x
  have hax : (fun i => c.repr a i) = x := c.equivFun.apply_symm_apply x
  have ha : a ≠ 0 := fun e => hx (by
    rw [← hax, e]
    ext i
    simp)
  obtain ⟨w, hw, hwu⟩ := h a ha
  let t : δ → F := fun j => b.repr w j
  let e := eval t
  let L := LinearMap.mulLeft F (snd w)
  let B := LinearMap.toMatrix c c L
  have hM : e.mapMatrix M = B := by
    ext i j
    change eval t (M i j) = B i j
    rw [show M i j =
      linearPolynomial b ((c.coord i).comp ((LinearMap.mulRight F (c j)).comp snd)) from rfl]
    rw [eval_linearPolynomial]
    change _ = LinearMap.toMatrix c c L i j
    rw [LinearMap.toMatrix_apply]
    rfl
  have hU : (fun i => e (U i)) = fun i => c.repr (fst w) i := by
    funext i
    exact eval_linearPolynomial b ((c.coord i).comp fst) w
  have hdet : e M.det = B.det := (e.map_det M).trans (congrArg Matrix.det hM)
  have hmul : B *ᵥ x = fun i => e (U i) := by
    rw [hU, ← hax]
    change B.mulVec (⇑(c.repr a)) = ⇑(c.repr (fst w))
    rw [LinearMap.toMatrix_mulVec_repr]
    exact congrArg (fun z : K => ⇑(c.repr z)) hwu.symm
  refine ⟨t, ?_, ?_⟩
  · change e M.det ≠ 0
    rw [hdet]
    change (LinearMap.toMatrix c c L).det ≠ 0
    rw [LinearMap.det_toMatrix]
    intro hzero
    apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero)
    apply LinearMap.ker_eq_bot.mpr
    intro x y hxy
    exact mul_left_cancel₀ hw hxy
  · intro i
    change e ((M.adjugate *ᵥ U) i) = e M.det * x i
    rw [e.map_mulVec, ← RingHom.mapMatrix_apply, e.map_adjugate, hM, hdet]
    change (B.adjugate *ᵥ (fun i => e (U i))) i = B.det * x i
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

private theorem finite_finrank_le
    {F K : Type} [Field F] [Finite F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (V : Submodule F (K × K))
    (h : ∀ a : K, a ≠ 0 → ∃ w : V, (w : K × K).2 ≠ 0 ∧
      (w : K × K).1 = (w : K × K).2 * a) :
    Module.finrank F K ≤ Module.finrank F V := by
  classical
  let g (a : K) : V := if ha : a ≠ 0 then Classical.choose (h a ha) else 0
  have hrel (a : K) : (g a : K × K).1 = (g a : K × K).2 * a := by
    by_cases ha : a ≠ 0
    · simpa only [g, dif_pos ha] using (Classical.choose_spec (h a ha)).2
    · simp [g, not_ne_iff.mp ha]
  have hnonzero (a : K) (ha : a ≠ 0) : (g a : K × K).2 ≠ 0 := by
    simpa only [g, dif_pos ha] using (Classical.choose_spec (h a ha)).1
  have hg : Function.Injective g := by
    intro a b hab
    by_cases ha : a ≠ 0
    · apply mul_left_cancel₀ (hnonzero a ha)
      rw [← hrel a, hab, hrel b]
    · by_cases hb : b ≠ 0
      · have hz : (g a : K × K).2 = 0 := by simp [g, not_ne_iff.mp ha]
        exact False.elim (hnonzero b hb (hab ▸ hz))
      · exact (not_ne_iff.mp ha).trans (not_ne_iff.mp hb).symm
  let : Finite V := Module.finite_of_finite F
  have hc := Nat.card_le_card_of_injective g hg
  rw [Module.natCard_eq_pow_finrank (K := F) (V := K),
    Module.natCard_eq_pow_finrank (K := F) (V := V)] at hc
  exact (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := F))).mp hc

theorem OMA.solution : type_of% @OMA.S_mo_420421.main := by
  intro F K _ _ _ _ _ _ _ _ σ
  classical
  let V := Submodule.span F
    (Set.range fun k : Kˣ => (((k * σ k : Kˣ) : K), (σ k : K)))
  change Module.finrank F K ≤ Module.finrank F V
  have h (a : K) (ha : a ≠ 0) : ∃ w : V, (w : K × K).2 ≠ 0 ∧
      (w : K × K).1 = (w : K × K).2 * a := by
    let k := Units.mk0 a ha
    refine ⟨⟨_, Submodule.subset_span (Set.mem_range_self k)⟩, (σ k).ne_zero, ?_⟩
    exact mul_comm a (σ k : K)
  rcases finite_or_infinite F with hF | hF
  · exact finite_finrank_le V h
  · let : Nonempty (Fin (Module.finrank F K)) :=
      Fin.pos_iff_nonempty.mp (Module.finrank_pos (R := F) (M := K))
    obtain ⟨D, N, hN⟩ := exists_quotient_polynomials V h
    simpa using card_le_of_polynomial_ratios D N hN
