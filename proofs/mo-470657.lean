import OMAStatements.S_mo_470657
import Mathlib

open OMA.S_mo_470657

private noncomputable def unitSection (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Section X :=
  ⟨fun _ => 1, contDiff_const⟩

private noncomputable def exampleConnection (s : Section ℝ) : Form ℝ :=
  ⟨fun x => fderiv ℝ s.val x + s.val x • ContinuousLinearMap.id ℝ ℝ,
    (s.property.fderiv_right (m := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).add
      (s.property.smul contDiff_const)⟩

private lemma exampleConnection_isConnection : IsConnection ℝ exampleConnection := by
  constructor
  · intro s t x v
    have hs := s.property.differentiable (by simp) x
    have ht := t.property.differentiable (by simp) x
    simp [exampleConnection, fderiv_add hs ht]
    ring
  · intro a s x v
    have ha := a.property.differentiable (by simp) x
    have hs := s.property.differentiable (by simp) x
    simp [exampleConnection, fderiv_mul ha hs]
    ring

private noncomputable def liftForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Form X) : LineFrameForm X :=
  fun p => (A.val p.1).comp (ContinuousLinearMap.fst ℝ X ℝ) +
    p.2⁻¹ • ContinuousLinearMap.snd ℝ X ℝ

private lemma liftForm_isConnection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Form X) : IsLineFrameConnection X (liftForm A) := by
  constructor
  · have hA : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun p : X × ℝ => (A.val p.1).comp (ContinuousLinearMap.fst ℝ X ℝ)) :=
      (A.property.comp contDiff_fst).clm_comp contDiff_const
    have hinv : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun p : X × ℝ => p.2⁻¹)
        {p | p.2 ≠ 0} :=
      contDiff_snd.contDiffOn.inv (fun p hp => hp)
    exact hA.contDiffOn.add (hinv.smul contDiff_const.contDiffOn)
  constructor
  · intro x g h v
    have hg : (g : ℝ) ≠ 0 := Units.ne_zero g
    have hh : (h : ℝ) ≠ 0 := Units.ne_zero h
    simp [liftForm]
    field_simp
  · intro x g ξ
    have hg : (g : ℝ) ≠ 0 := Units.ne_zero g
    simp [liftForm]

theorem OMA.solution : type_of% @OMA.S_mo_470657.main := by
  constructor
  · refine ⟨exampleConnection, exampleConnection_isConnection, ?_⟩
    intro ω ρstar h
    have hz : ω 0 1 = 0 := Subsingleton.elim _ _
    have hh := h (unitSection ℝ) 0 1
    rw [hz, map_zero] at hh
    simp [exampleConnection, unitSection] at hh
  · intro X _ _ D hD
    let A : Form X := D (unitSection X)
    refine ⟨liftForm A, liftForm_isConnection A, ?_⟩
    intro s x v
    have h := hD.2 s (unitSection X) x v
    have he : (⟨s.val * (unitSection X).val,
        s.property.mul (unitSection X).property⟩ : Section X) = s := by
      apply Subtype.ext
      funext y
      simp [unitSection]
    rw [he] at h
    simpa [liftForm, A, unitSection, mul_comm] using h
