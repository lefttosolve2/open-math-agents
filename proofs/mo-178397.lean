import OMAStatements.S_mo_178397

open OMA.S_mo_178397

namespace OMAMo178397

noncomputable section

abbrev q0 := E →L[ℝ] E →L[ℝ] E

lemma q1 (Y : VF) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ Y.1) :=
  Y.2.fderiv_right (by simp)

def cov (A : q0) (X Y : VF) : VF :=
  ⟨fun p => fderiv ℝ Y.1 p (X.1 p) + A (X.1 p) (Y.1 p),
    ((q1 Y).clm_apply X.2).add ((A.contDiff.comp X.2).clm_apply Y.2)⟩

lemma q2 (A : q0) (X Y : VF) (p : E) :
    (cov A X Y).1 p = fderiv ℝ Y.1 p (X.1 p) + A (X.1 p) (Y.1 p) := rfl

lemma q3 (X : VF) (p : E) : DifferentiableAt ℝ X.1 p :=
  X.2.differentiable (by simp) p

def conn (A : q0) : AffineConnection where
  cov := cov A
  add_left := by
    intro X₁ X₂ Y
    apply Subtype.ext
    funext p
    change _ = (cov A X₁ Y).1 p + (cov A X₂ Y).1 p
    rw [q2, q2, q2]
    change fderiv ℝ Y.1 p (X₁.1 p + X₂.1 p) + A (X₁.1 p + X₂.1 p) (Y.1 p) = _
    simp only [map_add, add_apply]
    abel
  fSmul_left := by
    intro f X Y
    apply Subtype.ext
    funext p
    simp only [q2, fSmul, map_smul, smul_apply, smul_add]
  add_right := by
    intro X Y₁ Y₂
    apply Subtype.ext
    funext p
    change _ = (cov A X Y₁).1 p + (cov A X Y₂).1 p
    rw [q2, q2, q2]
    change fderiv ℝ (Y₁.1 + Y₂.1) p (X.1 p) + A (X.1 p) (Y₁.1 p + Y₂.1 p) = _
    rw [fderiv_add (q3 Y₁ p) (q3 Y₂ p)]
    simp only [add_apply, map_add]
    abel
  smul_right := by
    intro c X Y
    apply Subtype.ext
    funext p
    change _ = c • (cov A X Y).1 p
    rw [q2, q2]
    change fderiv ℝ (c • Y.1) p (X.1 p) + A (X.1 p) (c • Y.1 p) = _
    rw [fderiv_const_smul (q3 Y p) c]
    simp only [smul_apply, map_smul, smul_add]
  leibniz := by
    intro f X Y p
    rw [q2]
    change fderiv ℝ (f.1 • Y.1) p (X.1 p) + A (X.1 p) (f.1 p • Y.1 p) = _
    rw [fderiv_smul (f.2.differentiable (by simp) p) (q3 Y p)]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_smul]
    change _ = fderiv ℝ f.1 p (X.1 p) • Y.1 p +
      f.1 p • (fderiv ℝ Y.1 p (X.1 p) + A (X.1 p) (Y.1 p))
    rw [smul_add]
    abel

lemma metric (A : q0)
    (h : ∀ x y z, inner ℝ (A x y) z + inner ℝ y (A x z) = 0) :
    IsMetricCompatible (conn A) := by
  intro X Y Z p
  change _ = inner ℝ ((cov A X Y).1 p) (Z.1 p) + inner ℝ (Y.1 p) ((cov A X Z).1 p)
  rw [q2, q2,
    ((q3 Y p).hasFDerivAt.inner ℝ (q3 Z p).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    inner_add_left, inner_add_right]
  linarith only [h (X.1 p) (Y.1 p) (Z.1 p)]

lemma q4 (A : q0) (h : ∀ x y, A x y = A y x) :
    IsTorsionFree (conn A) := by
  intro X Y
  apply Subtype.ext
  funext p
  change (cov A X Y).1 p - (cov A Y X).1 p = _
  rw [q2, q2, h (X.1 p) (Y.1 p)]
  change _ = fderiv ℝ Y.1 p (X.1 p) - fderiv ℝ X.1 p (Y.1 p)
  abel

lemma q5 (A : q0) (Y Z : VF) (p v : E) :
    fderiv ℝ (cov A Y Z).1 p v =
      (fderiv ℝ (fderiv ℝ Z.1) p v) (Y.1 p) +
      fderiv ℝ Z.1 p (fderiv ℝ Y.1 p v) +
      A (fderiv ℝ Y.1 p v) (Z.1 p) + A (Y.1 p) (fderiv ℝ Z.1 p v) := by
  have hY := (q3 Y p).hasFDerivAt
  have hZ := (q3 Z p).hasFDerivAt
  have hD := ((q1 Z).differentiable (by simp) p).hasFDerivAt
  have hA := A.hasFDerivAt.comp p hY
  have h := ((hD.clm_apply hY).add (hA.clm_apply hZ)).fderiv
  change fderiv ℝ (cov A Y Z).1 p = _ at h
  rw [h]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply]
  abel

lemma flat (A : q0) (comm : ∀ x y z, A x (A y z) = A y (A x z))
    (X Y Z : VF) : (conn A).cov X ((conn A).cov Y Z) -
      (conn A).cov Y ((conn A).cov X Z) - (conn A).cov (lieBracket X Y) Z = 0 := by
  apply Subtype.ext
  funext p
  change (cov A X (cov A Y Z)).1 p - (cov A Y (cov A X Z)).1 p -
    (cov A (lieBracket X Y) Z).1 p = (0 : E)
  have hessian : IsSymmSndFDerivAt ℝ Z.1 p :=
    Z.2.contDiffAt.isSymmSndFDerivAt (by
      simp
      exact WithTop.coe_le_coe.2 le_top)
  have bracket : (lieBracket X Y).1 p =
      fderiv ℝ Y.1 p (X.1 p) - fderiv ℝ X.1 p (Y.1 p) := rfl
  simp only [q2, q5, bracket, map_add, map_sub, sub_apply]
  rw [hessian (X.1 p) (Y.1 p), comm (X.1 p) (Y.1 p) (Z.1 p)]
  abel

def q6 (a : E →L[ℝ] ℝ) (J : E →L[ℝ] E) : q0 :=
  a.smulRight J

lemma q7 (a : E →L[ℝ] ℝ) (J : E →L[ℝ] E) (x y : E) :
    q6 a J x y = a x • J y := rfl

lemma same (a : E →L[ℝ] ℝ) (J : E →L[ℝ] E) :
    SameCurvature (conn 0) (conn (q6 a J)) := by
  intro X Y Z
  rw [flat 0 (by simp), flat (q6 a J)]
  intro x y z
  simp only [q7, map_smul, smul_smul, mul_comm (a x) (a y)]

def q8 (i : Fin 2) : E := EuclideanSpace.single i 1

def coord (i : Fin 2) : E →L[ℝ] ℝ := innerSL ℝ (q8 i)

lemma q9 (i j : Fin 2) :
    coord i (q8 j) = if i = j then 1 else 0 := by
  change inner ℝ (q8 i) (q8 j) = _
  simp [q8, EuclideanSpace.inner_single_left]

lemma qa (i : Fin 2) : q8 i ≠ 0 := by
  intro h
  simpa [h] using q9 i i

def qb : E →L[ℝ] E :=
  (coord 0).smulRight (q8 1) - (coord 1).smulRight (q8 0)

def qc : E →L[ℝ] E := (coord 0).smulRight (q8 0)

lemma skew (x y z : E) :
    inner ℝ (q6 (coord 0) qb x y) z +
      inner ℝ y (q6 (coord 0) qb x z) = 0 := by
  simp only [q7, qb, sub_apply, ContinuousLinearMap.smulRight_apply,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
  rw [real_inner_comm (q8 1) y, real_inner_comm (q8 0) y]
  change coord 0 x * (coord 0 y * coord 1 z - coord 1 y * coord 0 z) +
    coord 0 x * (coord 0 z * coord 1 y - coord 1 z * coord 0 y) = 0
  ring

lemma symmetric (x y : E) :
    q6 (coord 0) qc x y = q6 (coord 0) qc y x := by
  simp only [q7, qc, ContinuousLinearMap.smulRight_apply, smul_smul,
    mul_comm (coord 0 x) (coord 0 y)]

lemma qd (A : q0) (x y : E) (h : A x y ≠ 0) : conn 0 ≠ conn A := by
  intro heq
  let X : VF := ⟨fun _ => x, contDiff_const⟩
  let Y : VF := ⟨fun _ => y, contDiff_const⟩
  have he := congrArg (fun c : AffineConnection => (c.cov X Y).1 (0 : E)) heq
  change (cov 0 X Y).1 0 = (cov A X Y).1 0 at he
  apply h
  simpa [q2, X, Y] using he.symm

lemma qe :
    q6 (coord 0) qb (q8 0) (q8 0) ≠ 0 := by
  simpa [q7, qb, q9] using qa 1

lemma qf :
    q6 (coord 0) qc (q8 0) (q8 0) ≠ 0 := by
  simpa [q7, qc, q9] using qa 0

end
end OMAMo178397

open OMAMo178397

theorem OMA.solution : type_of% @OMA.S_mo_178397.main := by
  have hm : IsMetricCompatible (conn 0) := metric 0 (by simp)
  have ht : IsTorsionFree (conn 0) := q4 0 (by simp)
  exact ⟨⟨conn 0, conn (q6 (coord 0) qb), hm, ht, metric _ skew,
      qd _ _ _ qe, same _ _⟩,
    ⟨conn 0, conn (q6 (coord 0) qc), hm, ht, q4 _ symmetric,
      qd _ _ _ qf, same _ _⟩⟩
