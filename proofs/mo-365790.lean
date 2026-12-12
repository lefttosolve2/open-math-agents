import OMAStatements.S_mo_365790

open OMA.S_mo_365790

private lemma diagUnit2_inv_mem {R : Type*} [Ring R] (u : Rˣ) :
    diagUnit2 u u⁻¹ ∈ elementarySubgroup2 R := by
  have heq : diagUnit2 u u⁻¹ =
      elemUpperUnit (u : R) * elemLowerUnit (-((u⁻¹ : Rˣ) : R)) *
      elemUpperUnit (u : R) * elemUpperUnit (-1) *
      elemLowerUnit 1 * elemUpperUnit (-1) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagUnit2, elemUpperUnit, elemLowerUnit, Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  have hU : ∀ r : R, elemUpperUnit r ∈ elementarySubgroup2 R :=
    fun r => Subgroup.subset_closure (Or.inl ⟨r, rfl⟩)
  have hL : ∀ r : R, elemLowerUnit r ∈ elementarySubgroup2 R :=
    fun r => Subgroup.subset_closure (Or.inr ⟨r, rfl⟩)
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hU u) (hL (-((u⁻¹ : Rˣ) : R)))) (hU u))
    (hU (-1))) (hL 1)) (hU (-1))

private lemma diagUnit2_mul {R : Type*} [Ring R] (u₁ v₁ u₂ v₂ : Rˣ) :
    diagUnit2 u₁ v₁ * diagUnit2 u₂ v₂ = diagUnit2 (u₁ * u₂) (v₁ * v₂) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnit2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma monoidAlgebra_unit_eq_single (x : MonoidAlgebra ℤ Unit) :
    x = MonoidAlgebra.single () (x.coeff ()) := by
  apply MonoidAlgebra.ext
  ext
  simp

theorem OMA.solution : type_of% @OMA.S_mo_365790.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro R _ u a b
    refine ⟨diagUnit2_inv_mem u, ?_⟩
    have hcomm : diagUnit2 (a * b * a⁻¹ * b⁻¹) 1 =
        diagUnit2 a a⁻¹ * diagUnit2 b b⁻¹ * diagUnit2 (b * a)⁻¹ (b * a) := by
      rw [diagUnit2_mul, diagUnit2_mul]
      congr 1
      · rw [mul_inv_rev, mul_assoc]
      · simp [mul_assoc]
    rw [hcomm]
    have hba : diagUnit2 (b * a)⁻¹ (b * a) = diagUnit2 (b * a)⁻¹ ((b * a)⁻¹)⁻¹ := by
      simp
    rw [hba]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (diagUnit2_inv_mem a) (diagUnit2_inv_mem b))
      (diagUnit2_inv_mem (b * a)⁻¹)
  · refine ⟨fun x y => ?_⟩
    induction x using QuotientGroup.induction_on with
    | H u =>
      induction y using QuotientGroup.induction_on with
      | H v =>
        have hmem : ∀ w : (MonoidAlgebra ℤ Unit)ˣ, w ∈ trivialUnits Unit := by
          intro w
          have hw : (w : MonoidAlgebra ℤ Unit) =
              MonoidAlgebra.single () ((w : MonoidAlgebra ℤ Unit).coeff ()) :=
            monoidAlgebra_unit_eq_single w
          have hwi : ((w⁻¹ : (MonoidAlgebra ℤ Unit)ˣ) : MonoidAlgebra ℤ Unit) =
              MonoidAlgebra.single () (((w⁻¹ : (MonoidAlgebra ℤ Unit)ˣ) : MonoidAlgebra ℤ Unit).coeff ()) :=
            monoidAlgebra_unit_eq_single (w⁻¹ : (MonoidAlgebra ℤ Unit)ˣ)
          have hmul : (w : MonoidAlgebra ℤ Unit).coeff () *
              ((w⁻¹ : (MonoidAlgebra ℤ Unit)ˣ) : MonoidAlgebra ℤ Unit).coeff () = 1 := by
            have h1 : ((w : MonoidAlgebra ℤ Unit) *
                ((w⁻¹ : (MonoidAlgebra ℤ Unit)ˣ) : MonoidAlgebra ℤ Unit)).coeff () =
                (1 : MonoidAlgebra ℤ Unit).coeff () := by
              rw [Units.mul_inv]
            rw [hw, hwi, MonoidAlgebra.single_mul_single] at h1
            simpa [MonoidAlgebra.one_def] using h1
          have hpm : (w : MonoidAlgebra ℤ Unit).coeff () = 1 ∨
              (w : MonoidAlgebra ℤ Unit).coeff () = -1 :=
            Int.eq_one_or_neg_one_of_mul_eq_one hmul
          exact ⟨(w : MonoidAlgebra ℤ Unit).coeff (), (), hpm, hw⟩
        have hu1 : (QuotientGroup.mk u : WhiteheadAb Unit) = 1 :=
          (QuotientGroup.eq_one_iff u).mpr (hmem u)
        have hv1 : (QuotientGroup.mk v : WhiteheadAb Unit) = 1 :=
          (QuotientGroup.eq_one_iff v).mpr (hmem v)
        rw [hu1, hv1]
  · intro G H _ _ φ
    let ψ : (MonoidAlgebra ℤ G)ˣ →* (MonoidAlgebra ℤ H)ˣ :=
      Units.map (MonoidAlgebra.mapDomainRingHom ℤ φ).toMonoidHom
    refine ⟨QuotientGroup.lift (trivialUnits G) ((QuotientGroup.mk' (trivialUnits H)).comp ψ) ?_, ?_⟩
    · intro u hu
      rcases hu with ⟨s, g, hs, hgu⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      refine ⟨s, φ g, hs, ?_⟩
      change (MonoidAlgebra.mapDomainRingHom ℤ φ) (u : MonoidAlgebra ℤ G) =
        MonoidAlgebra.single (φ g) s
      rw [hgu, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    · intro u
      rfl
  · let t : Multiplicative (ZMod 5) := Multiplicative.ofAdd (1 : ZMod 5)
    let uAlg : MonoidAlgebra ℤ (Multiplicative (ZMod 5)) :=
      MonoidAlgebra.single 1 (-1) + MonoidAlgebra.single t 1 + MonoidAlgebra.single (t ^ 4) 1
    let vAlg : MonoidAlgebra ℤ (Multiplicative (ZMod 5)) :=
      MonoidAlgebra.single 1 (-1) + MonoidAlgebra.single (t ^ 2) 1 + MonoidAlgebra.single (t ^ 3) 1
    have ht1 : t ^ 4 * t ^ 2 = t := by decide
    have ht2 : t ^ 4 * t ^ 3 = t ^ 2 := by decide
    have ht3 : t * t ^ 2 = t ^ 3 := by decide
    have ht4 : t * t ^ 3 = t ^ 4 := by decide
    have huv : uAlg * vAlg = 1 := by
      dsimp only [uAlg, vAlg]
      simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul, mul_one,
        ht1, ht2, ht3, ht4]
      apply MonoidAlgebra.ext
      ext g
      simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    let u : (MonoidAlgebra ℤ (Multiplicative (ZMod 5)))ˣ :=
      ⟨uAlg, vAlg, huv, by rw [mul_comm]; exact huv⟩
    refine ⟨QuotientGroup.mk u, ?_⟩
    intro h1
    have hmem : u ∈ trivialUnits (Multiplicative (ZMod 5)) :=
      (QuotientGroup.eq_one_iff u).mp h1
    rcases hmem with ⟨s, g, _, hgu⟩
    have h1_ne_t : (1 : Multiplicative (ZMod 5)) ≠ t := by decide
    have h1_ne_t4 : (1 : Multiplicative (ZMod 5)) ≠ t ^ 4 := by decide
    have ht_ne_t4 : t ≠ t ^ 4 := by decide
    have heval1 : uAlg.coeff 1 = -1 := by
      dsimp only [uAlg]
      simp [MonoidAlgebra.coeff_add, h1_ne_t.symm, h1_ne_t4.symm]
    have hevalt : uAlg.coeff t = 1 := by
      dsimp only [uAlg]
      simp [MonoidAlgebra.coeff_add, h1_ne_t, ht_ne_t4.symm]
    have hval1 : (MonoidAlgebra.single g s).coeff (1 : Multiplicative (ZMod 5)) = -1 := by
      have := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative (ZMod 5)) => f.coeff 1) hgu
      exact this.symm.trans heval1
    have hvalt : (MonoidAlgebra.single g s).coeff t = 1 := by
      have := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative (ZMod 5)) => f.coeff t) hgu
      exact this.symm.trans hevalt
    by_cases hg1 : g = 1
    · rw [hg1] at hvalt
      simp [h1_ne_t] at hvalt
    · simp [hg1] at hval1
  · intro Obj W _ Hom idHom compHom isHomeo push τ hid hcomp htau_comp hchap hinv
      X' X Y Y' hX f hY hhX hhY
    have hmain : τ (compHom hY (compHom f hX)) = push hY (τ f) := by
      rw [htau_comp hY (compHom f hX), hchap hY hhY, zero_add,
        htau_comp f hX, hchap hX hhX, map_zero, add_zero]
    refine ⟨hmain, ?_⟩
    rw [hmain]
    constructor
    · intro hzero
      rcases hinv hY hhY with ⟨hYinv, hleft, _⟩
      have h1 : push hYinv (push hY (τ f)) = 0 := by rw [hzero, map_zero]
      have h2 : push (compHom hYinv hY) (τ f) = push hYinv (push hY (τ f)) := by
        rw [hcomp hYinv hY, AddMonoidHom.comp_apply]
      rw [hleft, hid Y, AddMonoidHom.id_apply] at h2
      rw [h2, h1]
    · intro hf0
      rw [hf0, map_zero]
