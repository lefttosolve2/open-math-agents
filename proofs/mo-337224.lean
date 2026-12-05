import OMAStatements.S_mo_337224

-- Problem: Branching rules for E6 into SU(3)^3
-- Upstream: formal-conjectures statements/mo-337224.lean:0 (declaration OMA.S_mo_337224.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_337224

private lemma bar_bar (A : M) : bar (bar A) = A := by
  ext i j
  simp [bar]

private lemma bar_mul (A B : M) : bar (A * B) = bar A * bar B := by
  ext i j
  simp [bar, Matrix.mul_apply, map_sum, map_mul]

private lemma bar_one : bar (1 : M) = 1 := by
  ext i j
  simp only [bar, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma bar_conjTranspose (A : M) : bar A.conjTranspose = (bar A).conjTranspose := by
  ext i j
  simp [bar, Matrix.conjTranspose_apply]

private lemma bar_transpose (A : M) : (bar A).transpose = A.conjTranspose := by
  ext i j
  simp [bar, Matrix.transpose_apply, Matrix.conjTranspose_apply]

private lemma conjTranspose_bar (A : M) : (bar A).conjTranspose = A.transpose := by
  ext i j
  simp [bar, Matrix.transpose_apply, Matrix.conjTranspose_apply]

private lemma su_inv_val (g : SU) : (g⁻¹ : SU).val = g.val.conjTranspose := by
  have h1 : g.val * (g⁻¹ : SU).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have h2 : g.val.conjTranspose * g.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp g.property.1
  calc
    (g⁻¹ : SU).val = 1 * (g⁻¹ : SU).val := (one_mul _).symm
    _ = (g.val.conjTranspose * g.val) * (g⁻¹ : SU).val := by rw [h2]
    _ = g.val.conjTranspose * (g.val * (g⁻¹ : SU).val) := mul_assoc _ _ _
    _ = g.val.conjTranspose := by rw [h1, mul_one]

private lemma bar_mem_su (g : SU) : bar g.val ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have ⟨hU, hdet⟩ := g.property
  refine ⟨?_, ?_⟩
  · change bar g.val ∈ Matrix.unitaryGroup (Fin 3) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    have hmul : g.val * g.val.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    change bar g.val * (bar g.val).conjTranspose = 1
    rw [← bar_conjTranspose, ← bar_mul, hmul, bar_one]
  · change ((starRingEnd ℂ).mapMatrix g.val).det = 1
    rw [← RingHom.map_det (starRingEnd ℂ) g.val]
    have hdet' : g.val.det = 1 := hdet
    rw [hdet', map_one]

private def conjSU : SU ≃* SU where
  toFun g := ⟨bar g.val, bar_mem_su g⟩
  invFun g := ⟨bar g.val, bar_mem_su g⟩
  left_inv g := Subtype.ext (bar_bar g.val)
  right_inv g := Subtype.ext (bar_bar g.val)
  map_mul' g1 g2 := Subtype.ext (bar_mul g1.val g2.val)

private def slTrans : sl ≃ₗ[ℂ] sl where
  toFun X := ⟨X.val.transpose, by
    change X.val.transpose.trace = 0
    rw [Matrix.trace_transpose]
    exact X.property⟩
  invFun X := ⟨X.val.transpose, by
    change X.val.transpose.trace = 0
    rw [Matrix.trace_transpose]
    exact X.property⟩
  left_inv X := Subtype.ext (Matrix.transpose_transpose X.val)
  right_inv X := Subtype.ext (Matrix.transpose_transpose X.val)
  map_add' X Y := Subtype.ext (Matrix.transpose_add X.val Y.val)
  map_smul' c X := Subtype.ext (Matrix.transpose_smul c X.val)

private lemma slTrans_adj_conj (g : SU) (X : sl) :
    slTrans (adj (conjSU g) X) = adj g (slTrans X) := by
  apply Subtype.ext
  change ((bar g.val) * X.val * ((conjSU g)⁻¹ : SU).val).transpose =
    g.val * X.val.transpose * (g⁻¹ : SU).val
  rw [su_inv_val (conjSU g), su_inv_val g]
  change ((bar g.val) * X.val * (bar g.val).conjTranspose).transpose =
    g.val * X.val.transpose * g.val.conjTranspose
  rw [Matrix.transpose_mul, Matrix.transpose_mul, conjTranspose_bar,
    Matrix.transpose_transpose, bar_transpose, mul_assoc]

private def autoH : H ≃* H where
  toFun g := (g.1, conjSU g.2.1, conjSU g.2.2)
  invFun g := (g.1, conjSU g.2.1, conjSU g.2.2)
  left_inv g := by
    rcases g with ⟨g1, g2, g3⟩
    exact Prod.ext rfl (Prod.ext (conjSU.left_inv g2) (conjSU.left_inv g3))
  right_inv g := by
    rcases g with ⟨g1, g2, g3⟩
    exact Prod.ext rfl (Prod.ext (conjSU.right_inv g2) (conjSU.right_inv g3))
  map_mul' g h := by
    rcases g with ⟨g1, g2, g3⟩
    rcases h with ⟨h1, h2, h3⟩
    exact Prod.ext rfl (Prod.ext (conjSU.map_mul g2 h2) (conjSU.map_mul g3 h3))

private def phiW : W ≃ₗ[ℂ] W where
  toFun w := (w.1, slTrans w.2.1, slTrans w.2.2.1, w.2.2.2.1, w.2.2.2.2)
  invFun w := (w.1, slTrans w.2.1, slTrans w.2.2.1, w.2.2.2.1, w.2.2.2.2)
  left_inv w := by
    rcases w with ⟨w1, w2, w3, x, y⟩
    exact Prod.ext rfl (Prod.ext (slTrans.left_inv w2)
      (Prod.ext (slTrans.left_inv w3) (Prod.ext rfl rfl)))
  right_inv w := by
    rcases w with ⟨w1, w2, w3, x, y⟩
    exact Prod.ext rfl (Prod.ext (slTrans.right_inv w2)
      (Prod.ext (slTrans.right_inv w3) (Prod.ext rfl rfl)))
  map_add' u v := by
    rcases u with ⟨u1, u2, u3, ux, uy⟩
    rcases v with ⟨v1, v2, v3, vx, vy⟩
    exact Prod.ext rfl (Prod.ext (slTrans.map_add u2 v2)
      (Prod.ext (slTrans.map_add u3 v3) (Prod.ext rfl rfl)))
  map_smul' c u := by
    rcases u with ⟨u1, u2, u3, ux, uy⟩
    exact Prod.ext rfl (Prod.ext (slTrans.map_smul c u2)
      (Prod.ext (slTrans.map_smul c u3) (Prod.ext rfl rfl)))

private lemma phiW_branching (g : H) (w : W) :
    phiW (branching false (autoH g) w) = branching true g (phiW w) := by
  rcases g with ⟨g1, g2, g3⟩
  rcases w with ⟨w1, w2, w3, x, y⟩
  refine Prod.ext rfl (Prod.ext (slTrans_adj_conj g2 w2)
    (Prod.ext (slTrans_adj_conj g3 w3) (Prod.ext ?_ ?_)))
  · rfl
  · change ten (bar g1.val) (bar (bar g2.val)) (bar (bar g3.val)) y =
      ten (bar g1.val) g2.val g3.val y
    rw [bar_bar, bar_bar]

theorem OMA.solution : type_of% @OMA.S_mo_337224.main := by
  refine ⟨autoH, ?_, ?_, ?_⟩
  · intro g
    exact ⟨rfl, rfl, rfl⟩
  · intro G _ i
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨autoH g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨autoH.symm g, by simp⟩
  · intro G V _ _ _ i ρ
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e.trans phiW, ?_⟩
      intro g v
      simp only [LinearEquiv.trans_apply, he (autoH g) v]
      exact phiW_branching g (e v)
    · rintro ⟨e, he⟩
      refine ⟨e.trans phiW.symm, ?_⟩
      intro g v
      simp only [LinearEquiv.trans_apply]
      have hinv : autoH (autoH g) = g := autoH.left_inv g
      have hstep : e (ρ (i g) v) = branching true (autoH g) (e v) := by
        simpa only [hinv] using he (autoH g) v
      rw [hstep]
      have hphi := phiW_branching (autoH g) (phiW.symm (e v))
      rw [hinv, phiW.apply_symm_apply] at hphi
      exact (phiW.symm_apply_eq.mpr hphi.symm)
