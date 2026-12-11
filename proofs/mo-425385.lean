import OMAStatements.S_mo_425385
import Mathlib.Tactic

namespace OMA.P_mo_425385

open OMA.S_mo_425385

private def qA1 (p : Fin 4 × Fin 4) : Fin 4 := p.1 * p.2
private def qB1 (p : Fin 2 × Fin 2) : Fin 4 := ⟨2 * (p.1.val * p.2.val) % 4, by omega⟩
private def qBit (c : Fin 2) : Fin 4 := ⟨c.val, by omega⟩

private lemma qA_eq (x : A) : qA x = qA1 (x.1, x.2.1) + qBit x.2.2 := by
  rcases x with ⟨x1, x2, x3⟩
  apply Fin.ext
  simp [qA, qA1, qBit, Fin.val_add, Fin.val_mul]

private lemma qB_eq (x : B) :
    qB x = qB1 (x.1, x.2.1) + qB1 (x.2.2.1, x.2.2.2.1) + qBit x.2.2.2.2 := by
  rcases x with ⟨x1, x2, x3, x4, x5⟩
  apply Fin.ext
  simp only [qB, qB1, qBit, Fin.val_add]
  omega

private lemma b_qA1_add (x y z : Fin 4 × Fin 4) :
    b qA1 (x + y) z = b qA1 x z + b qA1 y z := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  simp only [b, qA1, Prod.fst_add, Prod.snd_add, add_mul, mul_add]
  abel

private lemma b_qB1_add (x y z : Fin 2 × Fin 2) :
    b qB1 (x + y) z = b qB1 x z + b qB1 y z := by
  revert x y z
  decide

private lemma b_qBit_add (x y z : Fin 2) :
    b qBit (x + y) z = b qBit x z + b qBit y z := by
  revert x y z
  decide

private lemma b_qB_even (x y : B) : (b qB x y).val % 2 = 0 := by
  have h1 : ∀ u v : Fin 2 × Fin 2, (b qB1 u v).val % 2 = 0 := by decide
  have h2 : ∀ u v : Fin 2, (b qBit u v).val % 2 = 0 := by decide
  have hdecomp : b qB x y = b qB1 (x.1, x.2.1) (y.1, y.2.1) +
      b qB1 (x.2.2.1, x.2.2.2.1) (y.2.2.1, y.2.2.2.1) +
      b qBit x.2.2.2.2 y.2.2.2.2 := by
    simp only [b, qB_eq, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    abel
  rw [hdecomp]
  have e1 := h1 (x.1, x.2.1) (y.1, y.2.1)
  have e2 := h1 (x.2.2.1, x.2.2.2.1) (y.2.2.1, y.2.2.2.1)
  have e3 := h2 x.2.2.2.2 y.2.2.2.2
  simp only [Fin.val_add]
  omega

private lemma metric_qA : Metric qA := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro x y z
  have h : ∀ u v : A, b qA u v = b qA1 (u.1, u.2.1) (v.1, v.2.1) + b qBit u.2.2 v.2.2 := by
    intro u v
    simp only [b, qA_eq, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    abel
  rw [h (x + y) z, h x z, h y z]
  have h1 : ((x + y).1, (x + y).2.1) = (x.1, x.2.1) + (y.1, y.2.1) := rfl
  have h2 : (x + y).2.2 = x.2.2 + y.2.2 := rfl
  rw [h1, h2, b_qA1_add, b_qBit_add]
  abel

private lemma metric_qB : Metric qB := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro x y z
  have h : ∀ u v : B, b qB u v =
      b qB1 (u.1, u.2.1) (v.1, v.2.1) +
      b qB1 (u.2.2.1, u.2.2.2.1) (v.2.2.1, y.2.2.2.1) +
      b qBit u.2.2.2.2 v.2.2.2.2 := by
    intro u v
    simp only [b, qB_eq, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    abel
  rw [h (x + y) z, h x z, h y z]
  have h1 : ((x + y).1, (x + y).2.1) = (x.1, x.2.1) + (y.1, y.2.1) := rfl
  have h2 : ((x + y).2.2.1, (x + y).2.2.2.1) = (x.2.2.1, x.2.2.2.1) + (y.2.2.1, y.2.2.2.1) := rfl
  have h3 : (x + y).2.2.2.2 = x.2.2.2.2 + y.2.2.2.2 := rfl
  rw [h1, h2, h3, b_qB1_add, b_qB1_add, b_qBit_add]
  abel

private lemma same_q_equiv : ∃ e : A ≃ B, ∀ x, qB (e x) = qA x := by
  have hcard : ∀ k : Fin 4, Fintype.card {x : A // qA x = k} = Fintype.card {y : B // qB y = k} := by
    decide
  let ef : ∀ k : Fin 4, {x : A // qA x = k} ≃ {y : B // qB y = k} :=
    fun k => Fintype.equivOfCardEq (hcard k)
  let e : A ≃ B :=
    (Equiv.sigmaFiberEquiv qA).symm.trans ((Equiv.sigmaCongrRight ef).trans (Equiv.sigmaFiberEquiv qB))
  refine ⟨e, fun x => ?_⟩
  exact (ef (qA x) ⟨x, rfl⟩).2

private lemma no_b_equiv : ¬ ∃ e : A ≃ B, ∀ x y, b qB (e x) (e y) = b qA x y := by
  rintro ⟨e, he⟩
  have h1 : b qB (e (1, 0, 0)) (e (0, 1, 0)) = b qA (1, 0, 0) (0, 1, 0) := he (1, 0, 0) (0, 1, 0)
  have h2 : b qA (1, 0, 0) (0, 1, 0) = 1 := by decide
  rw [h2] at h1
  have heven := b_qB_even (e (1, 0, 0)) (e (0, 1, 0))
  rw [h1] at heven
  omega

lemma main_proof : type_of% @OMA.S_mo_425385.main :=
  ⟨metric_qA, metric_qB, same_q_equiv, no_b_equiv⟩

end OMA.P_mo_425385

theorem OMA.solution : type_of% @OMA.S_mo_425385.main :=
  OMA.P_mo_425385.main_proof
