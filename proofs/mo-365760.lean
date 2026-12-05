import OMAStatements.S_mo_365760
import Mathlib

namespace OMA.S_mo_365760

open scoped Pointwise
open Function

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

def XA : Set SL :=
  {g | (0 < g.1 1 0 ∧ g.1 1 0 ≤ g.1 0 0) ∨ (g.1 1 0 < 0 ∧ g.1 0 0 ≤ g.1 1 0)}
def YA : Set SL :=
  {g | g.1 1 0 = 0 ∨ (0 < g.1 1 0 ∧ g.1 0 0 < -g.1 1 0) ∨ (g.1 1 0 < 0 ∧ -g.1 1 0 < g.1 0 0)}
def XB : Set SL :=
  {g | (0 < g.1 1 0 ∧ 0 < g.1 0 0 ∧ g.1 0 0 < g.1 1 0) ∨
    (g.1 1 0 < 0 ∧ g.1 1 0 < g.1 0 0 ∧ g.1 0 0 < 0)}
def YB : Set SL :=
  {g | (0 < g.1 1 0 ∧ -g.1 1 0 ≤ g.1 0 0 ∧ g.1 0 0 ≤ 0) ∨
    (g.1 1 0 < 0 ∧ 0 ≤ g.1 0 0 ∧ g.1 0 0 ≤ -g.1 1 0)}

lemma col_ne (g : SL) : ¬ (g.1 0 0 = 0 ∧ g.1 1 0 = 0) := by
  rintro ⟨h1, h2⟩
  have h := g.2
  rw [Matrix.det_fin_two, h1, h2] at h
  simp at h

lemma A_mul (g : SL) :
    (A * g).1 0 0 = g.1 0 0 + 2 * g.1 1 0 ∧ (A * g).1 1 0 = g.1 1 0 := by
  have hA : (A * g).1 = !![1, 2; 0, 1] * g.1 := rfl
  rw [hA]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma Ainv_mul (g : SL) :
    (A⁻¹ * g).1 0 0 = g.1 0 0 - 2 * g.1 1 0 ∧ (A⁻¹ * g).1 1 0 = g.1 1 0 := by
  have hA : (A⁻¹ * g).1 = Matrix.adjugate !![1, 2; 0, 1] * g.1 := rfl
  rw [hA, Matrix.adjugate_fin_two_of]
  simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

lemma B_mul (g : SL) :
    (B * g).1 0 0 = g.1 0 0 ∧ (B * g).1 1 0 = g.1 1 0 + 2 * g.1 0 0 := by
  have hB : (B * g).1 = !![1, 0; 2, 1] * g.1 := rfl
  rw [hB]
  simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma Binv_mul (g : SL) :
    (B⁻¹ * g).1 0 0 = g.1 0 0 ∧ (B⁻¹ * g).1 1 0 = g.1 1 0 - 2 * g.1 0 0 := by
  have hB : (B⁻¹ * g).1 = Matrix.adjugate !![1, 0; 2, 1] * g.1 := rfl
  rw [hB, Matrix.adjugate_fin_two_of]
  simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

lemma hXA : A • YAᶜ ⊆ XA := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨h1, h2⟩ := A_mul g
  simp only [YA, XA, Set.mem_compl_iff, Set.mem_ofPred_eq, smul_eq_mul] at hg ⊢
  rw [h1, h2]
  omega

lemma hYA : A⁻¹ • XAᶜ ⊆ YA := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨h1, h2⟩ := Ainv_mul g
  simp only [YA, XA, Set.mem_compl_iff, Set.mem_ofPred_eq, smul_eq_mul] at hg ⊢
  rw [h1, h2]
  omega

lemma hXB : B • YBᶜ ⊆ XB := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨h1, h2⟩ := B_mul g
  have h3 := col_ne g
  simp only [YB, XB, Set.mem_compl_iff, Set.mem_ofPred_eq, smul_eq_mul] at hg ⊢
  rw [h1, h2]
  omega

lemma hYB : B⁻¹ • XBᶜ ⊆ YB := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨h1, h2⟩ := Binv_mul g
  have h3 := col_ne g
  simp only [YB, XB, Set.mem_compl_iff, Set.mem_ofPred_eq, smul_eq_mul] at hg ⊢
  rw [h1, h2]
  omega

lemma dXX : Disjoint XA XB := by
  rw [Set.disjoint_left]
  intro g h1 h2
  simp only [XA, XB, Set.mem_ofPred_eq] at h1 h2
  omega

lemma dYY : Disjoint YA YB := by
  rw [Set.disjoint_left]
  intro g h1 h2
  simp only [YA, YB, Set.mem_ofPred_eq] at h1 h2
  omega

lemma dXY : ∀ i j, Disjoint (![XA, XB] i) (![YA, YB] j) := by
  intro i j
  rw [Set.disjoint_left]
  intro g h1 h2
  fin_cases i <;> fin_cases j <;>
    simp only [XA, XB, YA, YB, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one] at h1 h2 <;> omega

lemma hne : ∀ i, (![XA, XB] i).Nonempty := by
  have hB0 : B.1 0 0 = 1 := rfl
  have hB1 : B.1 1 0 = 2 := rfl
  refine Fin.forall_fin_two.mpr ⟨⟨A * B, ?_⟩, ⟨B, ?_⟩⟩
  · show A * B ∈ XA
    obtain ⟨h1, h2⟩ := A_mul B
    simp only [XA, Set.mem_ofPred_eq]
    rw [h1, h2, hB0, hB1]
    omega
  · show B ∈ XB
    simp only [XB, Set.mem_ofPred_eq]
    rw [hB0, hB1]
    omega

lemma pXX : Pairwise (Disjoint on ![XA, XB]) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact dXX
  · exact dXX.symm
  · exact absurd rfl hij

lemma pYY : Pairwise (Disjoint on ![YA, YB]) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact dYY
  · exact dYY.symm
  · exact absurd rfl hij

end OMA.S_mo_365760

open OMA.S_mo_365760 in
theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  exact FreeGroup.injective_lift_of_ping_pong (α := SL) ![A, B] ![XA, XB] ![YA, YB] hne pXX pYY dXY
    (Fin.forall_fin_two.mpr ⟨hXA, hXB⟩) (Fin.forall_fin_two.mpr ⟨hYA, hYB⟩)
