import OMAStatements.S_mo_157268

open OMA.S_mo_157268

namespace OMA.P_mo_157268

/-! ### Part 1: Exact specialization `HeckeAlgebra 3 k 1 ≃ₐ[k] k[S_3]` -/

private def s0 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def s1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private lemma s0_mul_s0 : s0 * s0 = 1 := by decide
private lemma s1_mul_s1 : s1 * s1 = 1 := by decide
private lemma braid_s0_s1 : s0 * s1 * s0 = s1 * s0 * s1 := by decide

private lemma perm3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = s0 ∨ σ = s1 ∨ σ = s0 * s1 ∨ σ = s1 * s0 ∨ σ = s0 * s1 * s0 := by
  decide +revert

private noncomputable def hecke3ToGrp (k : Type*) [CommRing k] :
    HeckeAlgebra 3 k 1 →ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin 3)) :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (fun i : Fin 2 =>
        if i.val = 0 then MonoidAlgebra.single s0 (1 : k) else MonoidAlgebra.single s1 (1 : k)),
      by
        intro a b h
        cases h with
        | quad i =>
          fin_cases i
          · simp only [map_mul, FreeAlgebra.lift_ι_apply, ↓reduceIte, map_one,
              sub_self, zero_smul, zero_add, one_smul]
            rw [MonoidAlgebra.single_mul_single, mul_one, s0_mul_s0, MonoidAlgebra.one_def]
          · simp only [map_mul, FreeAlgebra.lift_ι_apply, Nat.one_ne_zero, ↓reduceIte, map_one,
              sub_self, zero_smul, zero_add, one_smul]
            rw [MonoidAlgebra.single_mul_single, mul_one, s1_mul_s1, MonoidAlgebra.one_def]
        | braid i j hij =>
          fin_cases i <;> fin_cases j
          · simp at hij
          · simp only [map_mul, FreeAlgebra.lift_ι_apply, Nat.one_ne_zero, ↓reduceIte]
            rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
              MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
              mul_one, mul_one, braid_s0_s1]
          · simp at hij
          · simp at hij
        | comm i j hij =>
          fin_cases i <;> fin_cases j <;> simp at hij⟩

private def T0 (k : Type*) [CommRing k] : HeckeAlgebra 3 k 1 :=
  RingQuot.mkAlgHom k (HeckeRel 3 k 1) (FreeAlgebra.ι k (0 : Fin 2))

private def T1 (k : Type*) [CommRing k] : HeckeAlgebra 3 k 1 :=
  RingQuot.mkAlgHom k (HeckeRel 3 k 1) (FreeAlgebra.ι k (1 : Fin 2))

private lemma T0_mul_T0 (k : Type*) [CommRing k] : T0 k * T0 k = 1 := by
  have h := RingQuot.mkAlgHom_rel k (HeckeRel.quad (n := 3) (k := k) (q := 1) (0 : Fin 2))
  simpa only [T0, map_mul, map_add, map_smul, map_one, sub_self, zero_smul, zero_add, one_smul]
    using h

private lemma T1_mul_T1 (k : Type*) [CommRing k] : T1 k * T1 k = 1 := by
  have h := RingQuot.mkAlgHom_rel k (HeckeRel.quad (n := 3) (k := k) (q := 1) (1 : Fin 2))
  simpa only [T1, map_mul, map_add, map_smul, map_one, sub_self, zero_smul, zero_add, one_smul]
    using h

private lemma T0_T1_T0 (k : Type*) [CommRing k] :
    T0 k * T1 k * T0 k = T1 k * T0 k * T1 k := by
  have h := RingQuot.mkAlgHom_rel k
    (HeckeRel.braid (n := 3) (k := k) (q := 1) (0 : Fin 2) (1 : Fin 2) rfl)
  simpa only [T0, T1, map_mul] using h

private def perm3ToHeckeFun (k : Type*) [CommRing k] (σ : Equiv.Perm (Fin 3)) :
    HeckeAlgebra 3 k 1 :=
  match σ 0, σ 1 with
  | 0, 1 => 1
  | 1, 0 => T0 k
  | 0, 2 => T1 k
  | 1, 2 => T0 k * T1 k
  | 2, 0 => T1 k * T0 k
  | 2, 1 => T0 k * T1 k * T0 k
  | _, _ => 1

private def perm3ToHecke (k : Type*) [CommRing k] :
    Equiv.Perm (Fin 3) →* HeckeAlgebra 3 k 1 where
  toFun := perm3ToHeckeFun k
  map_one' := rfl
  map_mul' σ τ := by
    have h00 := T0_mul_T0 k
    have h11 := T1_mul_T1 k
    have hbr := T0_T1_T0 k
    rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases perm3_cases τ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [perm3ToHeckeFun, s0, s1, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
        Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_mul, mul_one, mul_assoc, h00, h11]
    all_goals
      try (rw [← mul_assoc (T0 k) (T1 k) (T0 k), hbr, mul_assoc, mul_assoc, h11, mul_one])
      try (rw [← mul_assoc (T1 k) (T0 k) (T1 k), ← hbr, mul_assoc, mul_assoc, h00, mul_one])
      try (rw [← mul_assoc (T0 k) (T1 k) (T0 k), hbr, mul_assoc])
      try (rw [← mul_assoc (T1 k) (T0 k) (T1 k), ← hbr, mul_assoc])
      try (rw [← mul_assoc (T0 k) (T0 k), h00, one_mul])
      try (rw [← mul_assoc (T1 k) (T1 k), h11, one_mul])
      try (rw [← mul_assoc (T0 k) (T1 k * T0 k), ← mul_assoc (T0 k) (T1 k) (T0 k), hbr,
        mul_assoc, h11, mul_one])
      try (rw [← mul_assoc (T1 k) (T0 k * T1 k), ← mul_assoc (T1 k) (T0 k) (T1 k), ← hbr,
        mul_assoc, h00, mul_one])
      try (rw [mul_assoc (T0 k) (T1 k) (T0 k * T1 k), ← mul_assoc (T1 k) (T0 k) (T1 k), ← hbr,
        ← mul_assoc, h00, one_mul])
      try (rw [mul_assoc (T1 k) (T0 k) (T1 k * T0 k), ← mul_assoc (T0 k) (T1 k) (T0 k), hbr,
        ← mul_assoc, h11, one_mul])
      try (rw [mul_assoc (T0 k) (T1 k) (T0 k * (T1 k * T0 k)),
        ← mul_assoc (T1 k) (T0 k) (T1 k * T0 k), ← mul_assoc (T1 k) (T0 k) (T1 k), ← hbr,
        mul_assoc, mul_assoc, h00, mul_one, ← mul_assoc, h00, one_mul])
      try (rw [h00])
      try (rw [h11])
      try (rw [mul_one])
      try (rw [← mul_assoc (T0 k) (T1 k) (T0 k), hbr, mul_assoc (T1 k) (T0 k) (T1 k),
        ← mul_assoc (T1 k) (T1 k), h11, one_mul])
      try (rw [← mul_assoc, h00, one_mul])

private lemma perm3ToHecke_one (k : Type*) [CommRing k] : perm3ToHecke k 1 = 1 := rfl
private lemma perm3ToHecke_s0 (k : Type*) [CommRing k] : perm3ToHecke k s0 = T0 k := rfl
private lemma perm3ToHecke_s1 (k : Type*) [CommRing k] : perm3ToHecke k s1 = T1 k := rfl
private lemma perm3ToHecke_s01 (k : Type*) [CommRing k] :
    perm3ToHecke k (s0 * s1) = T0 k * T1 k := rfl
private lemma perm3ToHecke_s10 (k : Type*) [CommRing k] :
    perm3ToHecke k (s1 * s0) = T1 k * T0 k := rfl
private lemma perm3ToHecke_s010 (k : Type*) [CommRing k] :
    perm3ToHecke k (s0 * s1 * s0) = T0 k * T1 k * T0 k := rfl

private noncomputable def grpToHecke3 (k : Type*) [CommRing k] :
    MonoidAlgebra k (Equiv.Perm (Fin 3)) →ₐ[k] HeckeAlgebra 3 k 1 :=
  MonoidAlgebra.lift k (HeckeAlgebra 3 k 1) (Equiv.Perm (Fin 3)) (perm3ToHecke k)

private noncomputable def hecke3OneEquiv (k : Type*) [CommRing k] :
    HeckeAlgebra 3 k 1 ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin 3)) :=
  AlgEquiv.ofAlgHom (hecke3ToGrp k) (grpToHecke3 k)
    (by
      apply MonoidAlgebra.algHom_ext
      · intro σ
        rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [hecke3ToGrp, grpToHecke3, perm3ToHecke_one, MonoidAlgebra.one_def]
        · simp [hecke3ToGrp, grpToHecke3, perm3ToHecke_s0, T0]
        · simp [hecke3ToGrp, grpToHecke3, perm3ToHecke_s1, T1]
        · simp [hecke3ToGrp, grpToHecke3, perm3ToHecke_s01, T0, T1,
            MonoidAlgebra.single_mul_single]
        · simp [hecke3ToGrp, grpToHecke3, perm3ToHecke_s10, T0, T1,
            MonoidAlgebra.single_mul_single]
        · simp [hecke3ToGrp, grpToHecke3, perm3ToHecke_s010, T0, T1,
            MonoidAlgebra.single_mul_single]
      · ext)
    (by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext i
      fin_cases i
      · simp [hecke3ToGrp, grpToHecke3, perm3ToHecke_s0, T0]
      · simp [hecke3ToGrp, grpToHecke3, perm3ToHecke_s1, T1])

/-! ### Part 2: Exact Iwahori–Matsumoto realization `H_2(Q, k) ≃ₐ[k] End_{kG}(1_B^G)` -/

section GL2Borel

variable (F : Type*) [Field F]

private abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) F
private abbrev Coset2 := GL2 F ⧸ borelSubgroup2 F

private lemma gl2_col0_ne_zero (g : GL2 F) : g.1 0 0 ≠ 0 ∨ g.1 1 0 ≠ 0 := by
  by_contra h
  push Not at h
  have hdet : g.1.det = 0 := by
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, mul_zero, sub_self]
  exact ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit).ne_zero hdet

private lemma borel_col0 (b : borelSubgroup2 F) : b.1.1 0 0 ≠ 0 := by
  have hb : b.1.1 1 0 = 0 := b.2
  rcases gl2_col0_ne_zero F b.1 with h0 | h1
  · exact h0
  · exact absurd hb h1

private noncomputable def gl2ToOptFun (g : GL2 F) : Option F := by
  classical
  exact if g.1 1 0 = 0 then none else some (g.1 0 0 * (g.1 1 0)⁻¹)

private lemma gl2ToOptFun_mul_borel (g : GL2 F) (b : borelSubgroup2 F) :
    gl2ToOptFun F (g * b.1) = gl2ToOptFun F g := by
  classical
  have hb0 : b.1.1 1 0 = 0 := b.2
  have hb00 : b.1.1 0 0 ≠ 0 := borel_col0 F b
  have hc0 : (g * b.1).1 0 0 = g.1 0 0 * b.1.1 0 0 := by
    change (g.1 * b.1.1) 0 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb0]
  have hc1 : (g * b.1).1 1 0 = g.1 1 0 * b.1.1 0 0 := by
    change (g.1 * b.1.1) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb0]
  unfold gl2ToOptFun
  rw [hc0, hc1]
  by_cases h : g.1 1 0 = 0
  · simp [h]
  · have hmul : g.1 1 0 * b.1.1 0 0 ≠ 0 := mul_ne_zero h hb00
    simp only [h, hmul, ↓reduceIte, Option.some.injEq]
    field_simp [h, hb00]

private noncomputable def coset2ToOpt : Coset2 F → Option F :=
  Quotient.lift (gl2ToOptFun F) (by
    intro g1 g2 hrel
    have hmem : g1⁻¹ * g2 ∈ borelSubgroup2 F := (QuotientGroup.leftRel_apply).mp hrel
    have hmul : g2 = g1 * (g1⁻¹ * g2) := by group
    rw [hmul]
    exact (gl2ToOptFun_mul_borel F g1 ⟨g1⁻¹ * g2, hmem⟩).symm)

private def matOfPair (a b c d : F) (hdet : a * d - b * c ≠ 0) : GL2 F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by
    rw [Matrix.det_fin_two]
    exact hdet)

private def optToGL2 : Option F → GL2 F
  | none => 1
  | some a => matOfPair F a 1 1 0 (by simp)

private noncomputable def coset2EquivOpt : Coset2 F ≃ Option F where
  toFun := coset2ToOpt F
  invFun o := QuotientGroup.mk (optToGL2 F o)
  left_inv x := by
    classical
    induction x using QuotientGroup.induction_on with
    | H g =>
      change QuotientGroup.mk (optToGL2 F (gl2ToOptFun F g)) = QuotientGroup.mk g
      rw [QuotientGroup.eq]
      change ((optToGL2 F (gl2ToOptFun F g))⁻¹ * g).1 1 0 = 0
      unfold gl2ToOptFun
      by_cases h : g.1 1 0 = 0
      · simp [h, optToGL2]
      · simp only [h, ↓reduceIte, optToGL2]
        let m := matOfPair F (g.1 0 0 * (g.1 1 0)⁻¹) 1 1 0 (by simp)
        let n : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, -(g.1 0 0 * (g.1 1 0)⁻¹)]
        have hmn : m.1 * n = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [m, n, matOfPair, Matrix.mul_apply, Fin.sum_univ_two]
        have hinv : m⁻¹.1 = n := by
          calc m⁻¹.1 = m⁻¹.1 * 1 := (mul_one _).symm
            _ = m⁻¹.1 * (m.1 * n) := by rw [hmn]
            _ = (m⁻¹.1 * m.1) * n := (Matrix.mul_assoc _ _ _).symm
            _ = 1 * n := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            _ = n := one_mul _
        change (m⁻¹.1 * g.1) 1 0 = 0
        rw [hinv]
        simp only [n, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul]
        field_simp [h]
        ring
  right_inv o := by
    classical
    cases o with
    | none =>
      change gl2ToOptFun F 1 = none
      simp [gl2ToOptFun]
    | some a =>
      change gl2ToOptFun F (matOfPair F a 1 1 0 (by simp)) = some a
      simp [gl2ToOptFun, matOfPair]

private def weyl2 : GL2 F := matOfPair F 0 1 1 0 (by simp)

private lemma coset2_two_transitive (x y : Coset2 F) (hxy : x ≠ y) :
    ∃ g : GL2 F, g • (QuotientGroup.mk 1 : Coset2 F) = x ∧
      g • (QuotientGroup.mk (weyl2 F) : Coset2 F) = y := by
  classical
  have hopt : coset2EquivOpt F x ≠ coset2EquivOpt F y := fun h => hxy ((coset2EquivOpt F).injective h)
  cases hx : coset2EquivOpt F x with
  | none =>
    cases hy : coset2EquivOpt F y with
    | none => exact absurd (hx.trans hy.symm) hopt
    | some b =>
      refine ⟨matOfPair F 1 b 0 1 (by simp), ?_, ?_⟩
      · apply (coset2EquivOpt F).injective
        rw [hx]
        change gl2ToOptFun F (matOfPair F 1 b 0 1 (by simp) * 1) = none
        simp [gl2ToOptFun, matOfPair]
      · apply (coset2EquivOpt F).injective
        rw [hy]
        change gl2ToOptFun F (matOfPair F 1 b 0 1 (by simp) * weyl2 F) = some b
        have hc0 : (matOfPair F 1 b 0 1 (by simp) * weyl2 F).1 0 0 = b := by
          change ((matOfPair F 1 b 0 1 (by simp)).1 * (weyl2 F).1) 0 0 = b
          simp [matOfPair, weyl2, Matrix.mul_apply, Fin.sum_univ_two]
        have hc1 : (matOfPair F 1 b 0 1 (by simp) * weyl2 F).1 1 0 = 1 := by
          change ((matOfPair F 1 b 0 1 (by simp)).1 * (weyl2 F).1) 1 0 = 1
          simp [matOfPair, weyl2, Matrix.mul_apply, Fin.sum_univ_two]
        simp [gl2ToOptFun, hc0, hc1]
  | some a =>
    cases hy : coset2EquivOpt F y with
    | none =>
      refine ⟨matOfPair F a 1 1 0 (by simp), ?_, ?_⟩
      · apply (coset2EquivOpt F).injective
        rw [hx]
        change gl2ToOptFun F (matOfPair F a 1 1 0 (by simp) * 1) = some a
        simp [gl2ToOptFun, matOfPair]
      · apply (coset2EquivOpt F).injective
        rw [hy]
        change gl2ToOptFun F (matOfPair F a 1 1 0 (by simp) * weyl2 F) = none
        have hc1 : (matOfPair F a 1 1 0 (by simp) * weyl2 F).1 1 0 = 0 := by
          change ((matOfPair F a 1 1 0 (by simp)).1 * (weyl2 F).1) 1 0 = 0
          simp [matOfPair, weyl2, Matrix.mul_apply, Fin.sum_univ_two]
        simp [gl2ToOptFun, hc1]
    | some b =>
      have hab : a ≠ b := fun h => hopt (by rw [hx, hy, h])
      have hdet : a * 1 - b * 1 ≠ 0 := by simpa [sub_ne_zero] using hab
      refine ⟨matOfPair F a b 1 1 hdet, ?_, ?_⟩
      · apply (coset2EquivOpt F).injective
        rw [hx]
        change gl2ToOptFun F (matOfPair F a b 1 1 hdet * 1) = some a
        simp [gl2ToOptFun, matOfPair]
      · apply (coset2EquivOpt F).injective
        rw [hy]
        change gl2ToOptFun F (matOfPair F a b 1 1 hdet * weyl2 F) = some b
        have hc0 : (matOfPair F a b 1 1 hdet * weyl2 F).1 0 0 = b := by
          change ((matOfPair F a b 1 1 hdet).1 * (weyl2 F).1) 0 0 = b
          simp [matOfPair, weyl2, Matrix.mul_apply, Fin.sum_univ_two]
        have hc1 : (matOfPair F a b 1 1 hdet * weyl2 F).1 1 0 = 1 := by
          change ((matOfPair F a b 1 1 hdet).1 * (weyl2 F).1) 1 0 = 1
          simp [matOfPair, weyl2, Matrix.mul_apply, Fin.sum_univ_two]
        simp [gl2ToOptFun, hc0, hc1]

private lemma coset2_one_ne_weyl :
    (QuotientGroup.mk 1 : Coset2 F) ≠ QuotientGroup.mk (weyl2 F) := by
  classical
  intro h
  have hopt := congr_arg (coset2EquivOpt F) h
  change gl2ToOptFun F 1 = gl2ToOptFun F (weyl2 F) at hopt
  simp [gl2ToOptFun, weyl2, matOfPair] at hopt

private noncomputable def heckeEndTs [Fintype F] (k : Type*) [CommRing k] :
    inducedBorelEnd F k := by
  classical
  letI : Fintype (Coset2 F) := Fintype.ofEquiv (Option F) (coset2EquivOpt F).symm
  refine ⟨{
    toFun := fun v x => ∑ y ∈ Finset.univ.erase x, v y
    map_add' := fun v w => by
      funext x
      simp [Finset.sum_add_distrib]
    map_smul' := fun r v => by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
  }, ?_⟩
  intro g v x
  change ∑ y ∈ Finset.univ.erase x, v (g⁻¹ • y) = ∑ y ∈ Finset.univ.erase (g⁻¹ • x), v y
  refine Finset.sum_nbij (fun y => g⁻¹ • y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy ⊢
    intro h
    exact hy (MulAction.injective g⁻¹ h)
  · intro y1 _ y2 _ h
    exact MulAction.injective g⁻¹ h
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hy
    refine ⟨g • y, ?_, inv_smul_smul g y⟩
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    intro h
    apply hy
    rw [← h, inv_smul_smul]

private lemma heckeEndTs_sq [Fintype F] (k : Type*) [CommRing k] :
    heckeEndTs F k * heckeEndTs F k =
      ((Fintype.card F : k) - 1) • heckeEndTs F k + (Fintype.card F : k) • 1 := by
  classical
  let _ : Fintype (Coset2 F) := Fintype.ofEquiv (Option F) (coset2EquivOpt F).symm
  have hcard : Fintype.card (Coset2 F) = Fintype.card F + 1 := by
    rw [Fintype.card_congr (coset2EquivOpt F), Fintype.card_option]
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  funext x
  change ∑ y ∈ Finset.univ.erase x, ∑ z ∈ Finset.univ.erase y, v z =
    ((Fintype.card F : k) - 1) * (∑ z ∈ Finset.univ.erase x, v z) +
      (Fintype.card F : k) * v x
  have h1 : ∀ y : Coset2 F, ∑ z ∈ Finset.univ.erase y, v z = (∑ z : Coset2 F, v z) - v y := by
    intro y
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ y)]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, hcard, Nat.add_sub_cancel, nsmul_eq_mul]
  have htot : ∑ z : Coset2 F, v z = v x + ∑ z ∈ Finset.univ.erase x, v z := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  rw [htot]
  ring

private noncomputable def hecke2ToBorelEnd [Fintype F] (k : Type*) [CommRing k] :
    HeckeAlgebra 2 k (Fintype.card F : k) →ₐ[k] inducedBorelEnd F k :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (fun _ : Fin 1 => heckeEndTs F k), by
      intro a b h
      cases h with
      | quad i =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, map_add, map_smul, map_one]
        exact heckeEndTs_sq F k
      | braid i j hij =>
        fin_cases i; fin_cases j; omega
      | comm i j hij =>
        fin_cases i; fin_cases j; omega⟩

private noncomputable def hecke2BorelEquiv [Fintype F] (k : Type*) [CommRing k] :
    HeckeAlgebra 2 k (Fintype.card F : k) ≃ₐ[k] inducedBorelEnd F k := by
  classical
  letI : Fintype (Coset2 F) := Fintype.ofEquiv (Option F) (coset2EquivOpt F).symm
  refine AlgEquiv.ofBijective (hecke2ToBorelEnd F k) ⟨?_, ?_⟩
  · -- Injectivity: every element of H_2(Q, k) is a • 1 + b • T_0, and evaluating at δ_{1B} recovers (a, b)
    let T : HeckeAlgebra 2 k (Fintype.card F : k) :=
      RingQuot.mkAlgHom k (HeckeRel 2 k (Fintype.card F : k)) (FreeAlgebra.ι k (0 : Fin 1))
    have hTsq : T * T = ((Fintype.card F : k) - 1) • T + (Fintype.card F : k) • 1 := by
      have h := RingQuot.mkAlgHom_rel k
        (HeckeRel.quad (n := 2) (k := k) (q := (Fintype.card F : k)) (0 : Fin 1))
      simpa only [T, map_mul, map_add, map_smul, map_one] using h
    have hspan : ∀ x : HeckeAlgebra 2 k (Fintype.card F : k),
        ∃ a b : k, x = algebraMap k _ a + b • T := by
      intro x
      obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (HeckeRel 2 k (Fintype.card F : k)) x
      induction y using FreeAlgebra.induction with
      | grade0 r =>
        exact ⟨r, 0, by simp⟩
      | grade1 i =>
        fin_cases i
        exact ⟨0, 1, by simp [T]⟩
      | add u v hu hv =>
        rcases hu with ⟨a1, b1, h1⟩
        rcases hv with ⟨a2, b2, h2⟩
        refine ⟨a1 + a2, b1 + b2, ?_⟩
        rw [map_add, h1, h2, map_add, add_smul]
        abel
      | mul u v hu hv =>
        rcases hu with ⟨a1, b1, h1⟩
        rcases hv with ⟨a2, b2, h2⟩
        refine ⟨a1 * a2 + b1 * b2 * (Fintype.card F : k),
          a1 * b2 + b1 * a2 + b1 * b2 * ((Fintype.card F : k) - 1), ?_⟩
        rw [map_mul, h1, h2]
        simp only [add_mul, mul_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one, smul_smul, hTsq, smul_add]
        calc (a2 * a1) • (1 : HeckeAlgebra 2 k (Fintype.card F : k)) + (a2 * b1) • T +
              ((b2 * a1) • T + ((b2 * (b1 * ((Fintype.card F : k) - 1))) • T +
                (b2 * (b1 * (Fintype.card F : k))) • 1))
            = ((a2 * a1) • 1 + (b2 * (b1 * (Fintype.card F : k))) • 1) +
              ((a2 * b1) • T + (b2 * a1) • T + (b2 * (b1 * ((Fintype.card F : k) - 1))) • T) := by
              abel
          _ = (a2 * a1 + b2 * (b1 * (Fintype.card F : k))) • 1 +
              (a2 * b1 + b2 * a1 + b2 * (b1 * ((Fintype.card F : k) - 1))) • T := by
              simp only [← add_smul]
          _ = (a1 * a2 + b1 * b2 * (Fintype.card F : k)) • 1 +
              (a1 * b2 + b1 * a2 + b1 * b2 * ((Fintype.card F : k) - 1)) • T := by
              congr 1
              · congr 1; ring
              · congr 1; ring
    intro x1 x2 hEq
    have hzero : hecke2ToBorelEnd F k (x1 - x2) = 0 := by
      rw [map_sub, hEq, sub_self]
    rcases hspan (x1 - x2) with ⟨a, b, hab⟩
    rw [hab, map_add, AlgHom.commutes, map_smul] at hzero
    have hToT : hecke2ToBorelEnd F k T = heckeEndTs F k := by
      simp [hecke2ToBorelEnd, T]
    rw [hToT] at hzero
    let x0 : Coset2 F := QuotientGroup.mk 1
    let xw : Coset2 F := QuotientGroup.mk (weyl2 F)
    let δ : Coset2 F → k := fun y => if y = x0 then 1 else 0
    have hval := fun y : Coset2 F =>
      congr_fun (congr_arg (fun f : inducedBorelEnd F k => f.1 δ) hzero) y
    have ha : a = 0 := by
      have h0 := hval x0
      change a * δ x0 + b * (∑ y ∈ Finset.univ.erase x0, δ y) = 0 at h0
      have hsum : ∑ y ∈ Finset.univ.erase x0, δ y = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        simp [δ, (Finset.mem_erase.mp hy).1]
      simpa [δ, hsum] using h0
    have hb : b = 0 := by
      have hw := hval xw
      change a * δ xw + b * (∑ y ∈ Finset.univ.erase xw, δ y) = 0 at hw
      have hne : xw ≠ x0 := (coset2_one_ne_weyl F).symm
      have hmem : x0 ∈ Finset.univ.erase xw := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      have hsum : ∑ y ∈ Finset.univ.erase xw, δ y = 1 := by
        rw [Finset.sum_eq_single x0]
        · simp [δ]
        · intro y _ hy0
          simp [δ, hy0]
        · intro hnot
          exact absurd hmem hnot
      simpa [δ, hne, ha, hsum] using hw
    have hdiff : x1 - x2 = 0 := by rw [hab, ha, hb, map_zero, zero_smul, add_zero]
    exact sub_eq_zero.mp hdiff
  · -- Surjectivity: every G-equivariant endomorphism is a • 1 + b • T_s
    intro φ
    let x0 : Coset2 F := QuotientGroup.mk 1
    let xw : Coset2 F := QuotientGroup.mk (weyl2 F)
    let δ : Coset2 F → Coset2 F → k := fun z y => if y = z then 1 else 0
    let a : k := φ.1 (δ x0) x0
    let b : k := φ.1 (δ xw) x0
    let T : HeckeAlgebra 2 k (Fintype.card F : k) :=
      RingQuot.mkAlgHom k (HeckeRel 2 k (Fintype.card F : k)) (FreeAlgebra.ι k (0 : Fin 1))
    refine ⟨algebraMap k _ a + b • T, ?_⟩
    have hToT : hecke2ToBorelEnd F k T = heckeEndTs F k := by
      simp [hecke2ToBorelEnd, T]
    rw [map_add, AlgHom.commutes, map_smul, hToT]
    have hdiag : ∀ x : Coset2 F, φ.1 (δ x) x = a := by
      intro x
      induction x using QuotientGroup.induction_on with
      | H g =>
        have heq := φ.2 g (δ x0) (QuotientGroup.mk g)
        have hfun : (fun y => δ x0 (g⁻¹ • y)) = δ (QuotientGroup.mk g) := by
          funext y
          simp only [δ, x0]
          by_cases hy : y = QuotientGroup.mk g
          · subst hy
            have h1 : g⁻¹ • (QuotientGroup.mk g : Coset2 F) = QuotientGroup.mk 1 := by
              change QuotientGroup.mk (g⁻¹ * g) = QuotientGroup.mk 1
              simp
            simp [h1]
          · have h2 : g⁻¹ • y ≠ QuotientGroup.mk 1 := by
              intro h
              apply hy
              have h' := congr_arg (g • ·) h
              simpa [smul_inv_smul] using h'
            simp [hy, h2]
        have hpt : g⁻¹ • (QuotientGroup.mk g : Coset2 F) = x0 := by
          change QuotientGroup.mk (g⁻¹ * g) = QuotientGroup.mk 1
          simp
        rw [hfun, hpt] at heq
        exact heq
    have hoff : ∀ x y : Coset2 F, x ≠ y → φ.1 (δ y) x = b := by
      intro x y hxy
      obtain ⟨g, hgx, hgy⟩ := coset2_two_transitive F x y hxy
      have heq := φ.2 g (δ xw) x
      have hptx : g⁻¹ • x = x0 := by rw [← hgx, inv_smul_smul]
      have hpty : g⁻¹ • y = xw := by rw [← hgy, inv_smul_smul]
      have hfun : (fun z => δ xw (g⁻¹ • z)) = δ y := by
        funext z
        simp only [δ]
        by_cases hz : z = y
        · subst hz; simp [hpty]
        · have hne : g⁻¹ • z ≠ xw := by
            intro h
            apply hz
            have h' := congr_arg (g • ·) h
            rw [smul_inv_smul, hgy] at h'
            exact h'
          simp [hz, hne]
      rw [hfun, hptx] at heq
      exact heq
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    funext x
    have hv : v = ∑ y : Coset2 F, v y • δ y := by
      funext z
      simp [δ, Finset.sum_apply]
    conv_rhs => rw [hv]
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hdiag x]
    have hsum : ∑ y ∈ Finset.univ.erase x, v y * φ.1 (δ y) x =
        b * ∑ y ∈ Finset.univ.erase x, v y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      rw [hoff x y (Finset.mem_erase.mp hy).1.symm, mul_comm]
    rw [hsum]
    change a * v x + b * ∑ y ∈ Finset.univ.erase x, v y =
      v x * a + b * ∑ y ∈ Finset.univ.erase x, v y
    ring

end GL2Borel

/-! ### Part 3: Positive realizability via Dirichlet's theorem -/

private theorem dirichlet_realizable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (n : ℕ) (a : ℕ) (hcop : a.Coprime p) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p ∧ (ℓ : k) = (a : k) ∧
      Nonempty (HeckeAlgebra n k (a : k) ≃ₐ[k] HeckeAlgebra n k (ℓ : k)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨ℓ, hgt, hℓp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq p hp hcop
  have hcast : (ℓ : k) = (a : k) := by
    rw [CharP.cast_eq_mod k p ℓ, CharP.cast_eq_mod k p a, hmod]
  refine ⟨ℓ, hℓp, ne_of_gt hgt, hcast, ?_⟩
  rw [hcast]
  exact ⟨AlgEquiv.refl⟩

/-! ### Part 4: Negative answer at `p = 2`, `e = 3`, `n = 3` -/

private def hecke3CharOne (k : Type*) [Field k] [CharP k 2] (q : k) :
    HeckeAlgebra 3 k q →ₐ[k] k :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (fun _ : Fin 2 => (1 : k)), by
      intro a b h
      cases h with
      | quad i =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_one, map_add, map_smul, map_one,
          smul_eq_mul]
        have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
        have hq2 : q + q = 0 := by
          calc q + q = (2 : k) * q := by ring
            _ = 0 := by rw [h2, zero_mul]
        have h11 : (1 : k) + 1 = 0 := by
          calc (1 : k) + 1 = (2 : k) := by ring
            _ = 0 := h2
        have hneg : (-1 : k) = 1 := by
          have := eq_neg_of_add_eq_zero_left h11
          exact this.symm
        calc (1 : k) = 0 + 1 := (zero_add 1).symm
          _ = (q + q) + (-1 : k) := by rw [hq2, hneg]
          _ = q - 1 + q := by ring
      | braid i j hij =>
        simp
      | comm i j hij =>
        simp⟩

private def hecke3CharQ (k : Type*) [Field k] (q : k) :
    HeckeAlgebra 3 k q →ₐ[k] k :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (fun _ : Fin 2 => q), by
      intro a b h
      cases h with
      | quad i =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, map_add, map_smul, map_one, smul_eq_mul]
        ring
      | braid i j hij =>
        simp
      | comm i j hij =>
        simp⟩

private theorem hecke3_two_chars (k : Type*) [Field k] [CharP k 2] (q : k) (hq1 : q ≠ 1) :
    ∃ χ₁ χ₂ : HeckeAlgebra 3 k q →ₐ[k] k, χ₁ ≠ χ₂ := by
  refine ⟨hecke3CharOne k q, hecke3CharQ k q, ?_⟩
  intro h
  have h0 := congr_arg
    (fun f : HeckeAlgebra 3 k q →ₐ[k] k =>
      f (RingQuot.mkAlgHom k (HeckeRel 3 k q) (FreeAlgebra.ι k (0 : Fin 2)))) h
  simp [hecke3CharOne, hecke3CharQ] at h0
  exact hq1 h0.symm

private theorem grpS3_unique_char (k : Type*) [Field k] [CharP k 2]
    (χ₁ χ₂ : MonoidAlgebra k (Equiv.Perm (Fin 3)) →ₐ[k] k) : χ₁ = χ₂ := by
  have heval : ∀ (χ : MonoidAlgebra k (Equiv.Perm (Fin 3)) →ₐ[k] k) (σ : Equiv.Perm (Fin 3)),
      χ (MonoidAlgebra.single σ 1) = 1 := by
    intro χ σ
    have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have hsq_one : ∀ τ : Equiv.Perm (Fin 3), τ * τ = 1 → χ (MonoidAlgebra.single τ 1) = 1 := by
      intro τ hτ
      have hsq : χ (MonoidAlgebra.single τ 1) * χ (MonoidAlgebra.single τ 1) = 1 := by
        rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one, hτ, ← MonoidAlgebra.one_def,
          map_one]
      have hsub : (χ (MonoidAlgebra.single τ 1) - 1) ^ 2 = 0 := by
        calc (χ (MonoidAlgebra.single τ 1) - 1) ^ 2
            = χ (MonoidAlgebra.single τ 1) * χ (MonoidAlgebra.single τ 1) -
              (2 : k) * χ (MonoidAlgebra.single τ 1) + 1 := by ring
          _ = 1 - 0 * χ (MonoidAlgebra.single τ 1) + 1 := by rw [hsq, h2]
          _ = (2 : k) := by ring
          _ = 0 := h2
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    have hs0 : χ (MonoidAlgebra.single s0 1) = 1 := hsq_one s0 s0_mul_s0
    have hs1 : χ (MonoidAlgebra.single s1 1) = 1 := hsq_one s1 s1_mul_s1
    rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← MonoidAlgebra.one_def, map_one]
    · exact hs0
    · exact hs1
    · rw [show MonoidAlgebra.single (s0 * s1) (1 : k) =
        MonoidAlgebra.single s0 1 * MonoidAlgebra.single s1 1 by
          simp [MonoidAlgebra.single_mul_single]]
      rw [map_mul, hs0, hs1, mul_one]
    · rw [show MonoidAlgebra.single (s1 * s0) (1 : k) =
        MonoidAlgebra.single s1 1 * MonoidAlgebra.single s0 1 by
          simp [MonoidAlgebra.single_mul_single]]
      rw [map_mul, hs1, hs0, mul_one]
    · rw [show MonoidAlgebra.single (s0 * s1 * s0) (1 : k) =
        MonoidAlgebra.single s0 1 * MonoidAlgebra.single s1 1 * MonoidAlgebra.single s0 1 by
          simp [MonoidAlgebra.single_mul_single]]
      rw [map_mul, map_mul, hs0, hs1, mul_one, mul_one]
  apply MonoidAlgebra.algHom_ext
  · intro σ
    rw [heval χ₁ σ, heval χ₂ σ]
  · ext

private theorem odd_prime_pow_cast_eq_one (k : Type*) [Field k] [CharP k 2]
    (ℓ m : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) : ((ℓ ^ m : ℕ) : k) = 1 := by
  have hodd : Odd (ℓ ^ m) := Odd.pow (hℓ.odd_of_ne_two hℓ2)
  rcases hodd with ⟨r, hr⟩
  rw [hr, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero k 2, zero_mul, zero_add, Nat.cast_one]

/-! ### Part 5: Concrete characteristic-2 field `𝔽_4` with primitive 3rd root of unity -/

private structure F4 : Type where
  re : ZMod 2
  im : ZMod 2
  deriving DecidableEq

private instance : Zero F4 := ⟨⟨0, 0⟩⟩
private instance : One F4 := ⟨⟨1, 0⟩⟩
private instance : Add F4 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg F4 := ⟨fun x => x⟩
private instance : Sub F4 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Mul F4 :=
  ⟨fun x y => ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩
private instance : Inv F4 :=
  ⟨fun x =>
    if x.re = 0 ∧ x.im = 0 then ⟨0, 0⟩
    else if x.im = 0 then ⟨1, 0⟩
    else if x.re = 0 then ⟨1, 1⟩
    else ⟨0, 1⟩⟩

private instance : CommRing F4 where
  add := (· + ·)
  add_assoc a b c := by
    rcases a with ⟨r1, i1⟩; rcases b with ⟨r2, i2⟩; rcases c with ⟨r3, i3⟩
    fin_cases r1 <;> fin_cases i1 <;> fin_cases r2 <;> fin_cases i2 <;>
      fin_cases r3 <;> fin_cases i3 <;> decide
  zero := 0
  zero_add a := by rcases a with ⟨r1, i1⟩; fin_cases r1 <;> fin_cases i1 <;> decide
  add_zero a := by rcases a with ⟨r1, i1⟩; fin_cases r1 <;> fin_cases i1 <;> decide
  nsmul := nsmulRec
  add_comm a b := by
    rcases a with ⟨r1, i1⟩; rcases b with ⟨r2, i2⟩
    fin_cases r1 <;> fin_cases i1 <;> fin_cases r2 <;> fin_cases i2 <;> decide
  neg := Neg.neg
  sub := (· - ·)
  zsmul := zsmulRec
  neg_add_cancel a := by rcases a with ⟨r1, i1⟩; fin_cases r1 <;> fin_cases i1 <;> decide
  sub_eq_add_neg _ _ := rfl
  mul := (· * ·)
  left_distrib a b c := by
    rcases a with ⟨r1, i1⟩; rcases b with ⟨r2, i2⟩; rcases c with ⟨r3, i3⟩
    fin_cases r1 <;> fin_cases i1 <;> fin_cases r2 <;> fin_cases i2 <;>
      fin_cases r3 <;> fin_cases i3 <;> decide
  right_distrib a b c := by
    rcases a with ⟨r1, i1⟩; rcases b with ⟨r2, i2⟩; rcases c with ⟨r3, i3⟩
    fin_cases r1 <;> fin_cases i1 <;> fin_cases r2 <;> fin_cases i2 <;>
      fin_cases r3 <;> fin_cases i3 <;> decide
  zero_mul a := by rcases a with ⟨r1, i1⟩; fin_cases r1 <;> fin_cases i1 <;> decide
  mul_zero a := by rcases a with ⟨r1, i1⟩; fin_cases r1 <;> fin_cases i1 <;> decide
  mul_assoc a b c := by
    rcases a with ⟨r1, i1⟩; rcases b with ⟨r2, i2⟩; rcases c with ⟨r3, i3⟩
    fin_cases r1 <;> fin_cases i1 <;> fin_cases r2 <;> fin_cases i2 <;>
      fin_cases r3 <;> fin_cases i3 <;> decide
  one := 1
  one_mul a := by rcases a with ⟨r1, i1⟩; fin_cases r1 <;> fin_cases i1 <;> decide
  mul_one a := by rcases a with ⟨r1, i1⟩; fin_cases r1 <;> fin_cases i1 <;> decide
  mul_comm a b := by
    rcases a with ⟨r1, i1⟩; rcases b with ⟨r2, i2⟩
    fin_cases r1 <;> fin_cases i1 <;> fin_cases r2 <;> fin_cases i2 <;> decide

private instance : Field F4 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv := Inv.inv
  mul_inv_cancel a ha := by
    rcases a with ⟨r, i⟩
    fin_cases r <;> fin_cases i
    · exact absurd rfl ha
    · decide
    · decide
    · decide
  inv_zero := by decide
  nnqsmul := _
  qsmul := _

private instance : CharP F4 2 := by
  constructor
  intro n
  have hcast : ∀ m : ℕ, (m : F4) = if m % 2 = 0 then 0 else 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.cast_succ, ih]
      by_cases h : m % 2 = 0
      · have h1 : (m + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h0 : (m + 1) % 2 = 0 := by omega
        simp only [h, h0, ↓reduceIte]
        decide
  rw [hcast n]
  by_cases h : n % 2 = 0
  · simp [h, Nat.dvd_iff_mod_eq_zero]
  · have hne : (1 : F4) ≠ 0 := by decide
    simp [h, hne, Nat.dvd_iff_mod_eq_zero]

private lemma exists_f4_prim3 :
    ∃ (k : Type) (_ : Field k) (_ : CharP k 2) (q : k),
      q ^ 2 + q + 1 = 0 ∧ q ≠ 1 ∧ q ^ 3 = 1 :=
  ⟨F4, inferInstance, inferInstance, ⟨0, 1⟩, by decide, by decide, by decide⟩

end OMA.P_mo_157268

theorem OMA.solution : type_of% @OMA.S_mo_157268.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _
    exact ⟨OMA.P_mo_157268.hecke3OneEquiv k⟩
  · intro F _ _ k _
    exact ⟨OMA.P_mo_157268.hecke2BorelEquiv F k⟩
  · intro p _ k _ _ n a hcop
    exact OMA.P_mo_157268.dirichlet_realizable p k n a hcop
  · intro k _ _ q _ hq1
    refine ⟨OMA.P_mo_157268.hecke3_two_chars k q hq1,
      OMA.P_mo_157268.grpS3_unique_char k, ?_, ?_⟩
    · intro ℓ m hℓ hℓ2 ⟨e⟩
      rw [OMA.P_mo_157268.odd_prime_pow_cast_eq_one k ℓ m hℓ hℓ2] at e
      let e' := e.trans (OMA.P_mo_157268.hecke3OneEquiv k)
      obtain ⟨χ₁, χ₂, hne⟩ := OMA.P_mo_157268.hecke3_two_chars k q hq1
      have hsame := OMA.P_mo_157268.grpS3_unique_char k
        (χ₁.comp e'.symm.toAlgHom) (χ₂.comp e'.symm.toAlgHom)
      apply hne
      apply AlgHom.ext
      intro x
      have hx := AlgHom.congr_fun hsame (e' x)
      simpa using hx
    · intro ⟨e⟩
      obtain ⟨χ₁, χ₂, hne⟩ := OMA.P_mo_157268.hecke3_two_chars k q hq1
      have hsame := OMA.P_mo_157268.grpS3_unique_char k
        (χ₁.comp e.symm.toAlgHom) (χ₂.comp e.symm.toAlgHom)
      apply hne
      apply AlgHom.ext
      intro x
      have hx := AlgHom.congr_fun hsame (e x)
      simpa using hx
  · exact OMA.P_mo_157268.exists_f4_prim3
