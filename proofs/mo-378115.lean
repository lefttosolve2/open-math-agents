import OMAStatements.S_mo_378115
namespace W378115
open CliffordAlgebra OMA.S_mo_378115

abbrev V := ℝ × ℝ

noncomputable def Q : QuadraticForm ℝ V := QuadraticMap.prod QuadraticMap.sq QuadraticMap.sq

lemma Q_apply (v : V) : Q v = v.1 * v.1 + v.2 * v.2 := by
  simp [Q, QuadraticMap.sq]

lemma key {q : QuadraticForm ℝ V} (hpol : QuadraticMap.polar q (1, 0) (0, 1) = 0)
    (y : CliffordAlgebra q) :
    involute y * (ι q (1, 0) * ι q (0, 1)) = (ι q (1, 0) * ι q (0, 1)) * y := by
  set e1 := ι q (1, 0) with he1
  set e2 := ι q (0, 1) with he2
  have h12 : e2 * e1 = -(e1 * e2) := by
    have h := ι_mul_ι_add_swap (Q := q) (1, 0) (0, 1)
    rw [hpol, map_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hA : e1 * e2 * e1 = -(e1 * (e1 * e2)) := by
    rw [mul_assoc e1 e2 e1, h12]; noncomm_ring
  have hB : e1 * e2 * e2 = -(e2 * (e1 * e2)) := by
    have : e2 * (e1 * e2) = (e2 * e1) * e2 := by noncomm_ring
    rw [this, h12]; noncomm_ring
  induction y using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Algebra.commutes r _
  | ι v =>
    rw [involute_ι]
    have hv : ι q v = v.1 • e1 + v.2 • e2 := by
      rw [he1, he2, ← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [hv]
    simp only [neg_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hA, hB, smul_neg,
      neg_add]
  | mul a b ha hb =>
    rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb =>
    rw [map_add, add_mul, mul_add, ha, hb]

lemma transfer {q : QuadraticForm ℝ V} (hpol : QuadraticMap.polar q (1, 0) (0, 1) = 0)
    {A : Type} [Ring A] [Algebra ℝ A] (φ : CliffordAlgebra q →ₐ[ℝ] A) (E1 E2 : A)
    (h1 : φ (ι q (1, 0)) = E1) (h2 : φ (ι q (0, 1)) = E2)
    (hmodel : ∀ X X' : A, -E1 * X = X' * E1 → -E2 * X = X' * E2 →
      X' * (E1 * E2) = (E1 * E2) * X → X * X = 1 → False) :
    ¬ ∃ x : CliffordAlgebra q, x * x = 1 ∧ ∀ v, -ι q v * x = involute x * ι q v := by
  rintro ⟨x, hxx, hv⟩
  apply hmodel (φ x) (φ (involute x))
  · have := congrArg φ (hv (1, 0))
    simpa [h1] using this
  · have := congrArg φ (hv (0, 1))
    simpa [h2] using this
  · have := congrArg φ (key hpol x)
    simpa [h1, h2] using this
  · have := congrArg φ hxx
    simpa using this

def D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def Sw : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

noncomputable def fpos : V →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight D + (LinearMap.snd ℝ ℝ ℝ).smulRight Sw

lemma fpos_sq (v : V) : fpos v * fpos v = algebraMap ℝ _ (Q v) := by
  rw [Q_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fpos, D, Sw, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply] <;>
    ring

lemma polar_pos : QuadraticMap.polar Q (1, 0) (0, 1) = 0 := by
  simp [QuadraticMap.polar, Q_apply]

lemma polar_neg : QuadraticMap.polar (-Q) (1, 0) (0, 1) = 0 := by
  simp [QuadraticMap.polar, Q_apply]

lemma contra_pos :
    ¬ ∃ x : CliffordAlgebra Q, x * x = 1 ∧ ∀ v, -ι Q v * x = involute x * ι Q v := by
  refine transfer polar_pos (CliffordAlgebra.lift Q ⟨fpos, fpos_sq⟩) D Sw ?_ ?_ ?_
  · rw [lift_ι_apply]; simp [fpos]
  · rw [lift_ι_apply]; simp [fpos]
  · intro X X' h1 h2 h3 h4
    have a1 := fun i j => congrFun (congrFun h1 i) j
    have a2 := fun i j => congrFun (congrFun h2 i) j
    have a3 := fun i j => congrFun (congrFun h3 i) j
    have a4 := congrFun (congrFun h4 0) 0
    have b1 := a1 0 0; have b2 := a1 0 1
    have c1 := a2 0 0; have c2 := a2 0 1; have c3 := a2 1 0
    have d1 := a3 0 0; have d2 := a3 0 1; have d3 := a3 1 0; have d4 := a3 1 1
    simp [D, Sw, Matrix.mul_apply, Fin.sum_univ_two] at b1 b2 c1 c2 c3 d1 d2 d3 d4 a4
    have ha : X 0 0 = 0 := by linarith
    have hc : X 1 0 = -X 0 1 := by linarith
    rw [ha, hc] at a4
    nlinarith [mul_self_nonneg (X 0 1)]

def qv (a b : ℝ) : Quaternion ℝ := ⟨0, a, b, 0⟩

@[simp] lemma qv_re (a b : ℝ) : (qv a b).re = 0 := rfl
@[simp] lemma qv_imI (a b : ℝ) : (qv a b).imI = a := rfl
@[simp] lemma qv_imJ (a b : ℝ) : (qv a b).imJ = b := rfl
@[simp] lemma qv_imK (a b : ℝ) : (qv a b).imK = 0 := rfl

noncomputable def fneg : V →ₗ[ℝ] Quaternion ℝ where
  toFun v := qv v.1 v.2
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

lemma fneg_apply (v : V) : fneg v = qv v.1 v.2 := rfl

lemma fneg_sq (v : V) : fneg v * fneg v = algebraMap ℝ _ ((-Q) v) := by
  have e : (-Q) v = -(v.1 * v.1 + v.2 * v.2) := by
    show -(Q v) = _
    rw [Q_apply]
  rw [e, fneg_apply]
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    ring

lemma contra_neg :
    ¬ ∃ x : CliffordAlgebra (-Q), x * x = 1 ∧ ∀ v, -ι (-Q) v * x = involute x * ι (-Q) v := by
  refine transfer polar_neg (CliffordAlgebra.lift (-Q) ⟨fneg, fneg_sq⟩) (qv 1 0) (qv 0 1) ?_ ?_ ?_
  · rw [lift_ι_apply]; rfl
  · rw [lift_ι_apply]; rfl
  · intro X X' h1 h2 h3 h4
    have b1 := congrArg (fun z : Quaternion ℝ => z.imI) h1
    have b2 := congrArg (fun z : Quaternion ℝ => z.imK) h1
    have c1 := congrArg (fun z : Quaternion ℝ => z.imK) h2
    have d1 := congrArg (fun z : Quaternion ℝ => z.re) h3
    have d2 := congrArg (fun z : Quaternion ℝ => z.imI) h3
    have d3 := congrArg (fun z : Quaternion ℝ => z.imJ) h3
    have d4 := congrArg (fun z : Quaternion ℝ => z.imK) h3
    have a4 := congrArg (fun z : Quaternion ℝ => z.re) h4
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at b1 b2 c1 d1 d2 d3 d4 a4
    have ha : X.re = 0 := by linarith
    have hb : X.imI = 0 := by linarith
    have hc : X.imJ = 0 := by linarith
    rw [ha, hb, hc] at a4
    change _ = (1 : ℝ) at a4
    nlinarith [mul_self_nonneg X.imK]

end W378115

open CliffordAlgebra OMA.S_mo_378115 W378115 in
theorem OMA.solution : type_of% @OMA.S_mo_378115.main := by
  intro h
  have hpos : Q.PosDef := by
    intro v hv
    rw [Q_apply]
    have h1 : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hv (Prod.ext hcon.1 hcon.2)
    rcases h1 with h1 | h1
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg v.2]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg v.1]
  let negE : orthogonal Q := ⟨LinearEquiv.neg ℝ, fun v => by
    show Q ((LinearEquiv.neg ℝ) v) = Q v
    simp [Q_apply]⟩
  let S : GroupExtension ℤˣ (ℤˣ × orthogonal Q) (orthogonal Q) :=
    { inl := MonoidHom.inl _ _
      rightHom := MonoidHom.snd _ _
      inl_injective := fun a b hab => by simpa using hab
      range_inl_eq_ker_rightHom := by
        ext ⟨n, g⟩
        rw [MonoidHom.mem_range, MonoidHom.mem_ker]
        constructor
        · rintro ⟨m, hm⟩
          have h1 := congrArg Prod.snd hm
          exact h1.symm
        · intro hg
          have h1 : g = 1 := hg
          exact ⟨n, by rw [h1]; rfl⟩
      rightHom_surjective := fun g => ⟨(1, g), rfl⟩ }
  have hcentral : S.inl.range ≤ Subgroup.center (ℤˣ × orthogonal Q) := by
    rintro _ ⟨n, rfl⟩
    rw [Subgroup.mem_center_iff]
    rintro ⟨m, g⟩
    show (m, g) * (n, 1) = (n, 1) * (m, g)
    ext1
    · simp [mul_comm]
    · simp
  obtain ⟨q, hq, j, _, _, _, hact⟩ := h V Q (Or.inl hpos) (ℤˣ × orthogonal Q) S hcentral
  let a : ℤˣ × orthogonal Q := (1, negE)
  have haa : a * a = 1 := by
    ext1
    · simp [a]
    · apply Subtype.ext
      apply LinearEquiv.ext
      intro v
      show (LinearEquiv.neg ℝ) ((LinearEquiv.neg ℝ) v) = v
      simp
  have hxx : j a * j a = 1 := by rw [← map_mul, haa, map_one]
  have hv : ∀ v, -ι q v * j a = involute (j a) * ι q v := by
    intro v
    have h1 := hact a v
    have e : ((S.rightHom a).1 v) = -v := rfl
    rw [e, map_neg] at h1
    exact h1
  rcases hq with rfl | rfl
  · exact contra_pos ⟨j a, hxx, hv⟩
  · exact contra_neg ⟨j a, hxx, hv⟩
