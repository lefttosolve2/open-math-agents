import OMAStatements.S_mo_365760
import Mathlib

-- Problem: "Natural" embeddings of free groups
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- Sanov's example by ping-pong. The group acts on itself by left multiplication; a matrix g is
-- sorted by its first column (x, y), which is never (0, 0). The four sets are: the column lies in
-- the cone |x| >= |y| with xy > 0 or on the x-axis (XA); |x| > |y| with xy < 0 (YA); |y| > |x| with
-- xy > 0 or on the y-axis (XB); |y| >= |x| with xy < 0 (YB). A sends everything outside YA into XA,
-- its inverse sends everything outside XA into YA, and likewise for B.

namespace MO365760

open Matrix OMA.S_mo_365760

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

def XA (g : SL) : Prop :=
  g 1 0 = 0 ∨ (0 < g 1 0 ∧ g 1 0 ≤ g 0 0) ∨ (g 1 0 < 0 ∧ g 0 0 ≤ g 1 0)
def YA (g : SL) : Prop :=
  (0 < g 1 0 ∧ g 0 0 < -g 1 0) ∨ (g 1 0 < 0 ∧ -g 1 0 < g 0 0)
def XB (g : SL) : Prop :=
  g 0 0 = 0 ∨ (0 < g 0 0 ∧ g 0 0 < g 1 0) ∨ (g 0 0 < 0 ∧ g 1 0 < g 0 0)
def YB (g : SL) : Prop :=
  (0 < g 0 0 ∧ g 1 0 ≤ -g 0 0) ∨ (g 0 0 < 0 ∧ -g 0 0 ≤ g 1 0)

lemma nz (g : SL) : ¬ (g 0 0 = 0 ∧ g 1 0 = 0) := by
  rintro ⟨h1, h2⟩
  have h := g.det_coe
  rw [Matrix.det_fin_two, h1, h2] at h
  simp at h

lemma A_mul (g : SL) : (A * g) 0 0 = g 0 0 + 2 * g 1 0 ∧ (A * g) 1 0 = g 1 0 := by
  have h := Matrix.SpecialLinearGroup.coe_mul A g
  have h00 : (A * g) 0 0 = ((A : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 :=
    congrFun (congrFun h 0) 0
  have h10 : (A * g) 1 0 = ((A : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 :=
    congrFun (congrFun h 1) 0
  have a00 : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := rfl
  have a01 : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 2 := rfl
  have a10 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := rfl
  have a11 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := rfl
  rw [Matrix.mul_apply, Fin.sum_univ_two, a00, a01] at h00
  rw [Matrix.mul_apply, Fin.sum_univ_two, a10, a11] at h10
  constructor <;> omega

lemma Ainv_mul (g : SL) : (A⁻¹ * g) 0 0 = g 0 0 - 2 * g 1 0 ∧ (A⁻¹ * g) 1 0 = g 1 0 := by
  obtain ⟨e1, e2⟩ := A_mul (A⁻¹ * g)
  rw [mul_inv_cancel_left] at e1 e2
  constructor <;> omega

lemma B_mul (g : SL) : (B * g) 0 0 = g 0 0 ∧ (B * g) 1 0 = 2 * g 0 0 + g 1 0 := by
  have h := Matrix.SpecialLinearGroup.coe_mul B g
  have h00 : (B * g) 0 0 = ((B : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 :=
    congrFun (congrFun h 0) 0
  have h10 : (B * g) 1 0 = ((B : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 :=
    congrFun (congrFun h 1) 0
  have b00 : (B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := rfl
  have b01 : (B : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := rfl
  have b10 : (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 2 := rfl
  have b11 : (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := rfl
  rw [Matrix.mul_apply, Fin.sum_univ_two, b00, b01] at h00
  rw [Matrix.mul_apply, Fin.sum_univ_two, b10, b11] at h10
  constructor <;> omega

lemma Binv_mul (g : SL) : (B⁻¹ * g) 0 0 = g 0 0 ∧ (B⁻¹ * g) 1 0 = g 1 0 - 2 * g 0 0 := by
  obtain ⟨e1, e2⟩ := B_mul (B⁻¹ * g)
  rw [mul_inv_cancel_left] at e1 e2
  constructor <;> omega

lemma dXX (g : SL) : XA g → XB g → False := by
  intro h1 h2; have h := nz g; simp only [XA, XB] at h1 h2; omega
lemma dYY (g : SL) : YA g → YB g → False := by
  intro h1 h2; simp only [YA, YB] at h1 h2; omega
lemma dXAYA (g : SL) : XA g → YA g → False := by
  intro h1 h2; simp only [XA, YA] at h1 h2; omega
lemma dXAYB (g : SL) : XA g → YB g → False := by
  intro h1 h2; have h := nz g; simp only [XA, YB] at h1 h2; omega
lemma dXBYA (g : SL) : XB g → YA g → False := by
  intro h1 h2; have h := nz g; simp only [XB, YA] at h1 h2; omega
lemma dXBYB (g : SL) : XB g → YB g → False := by
  intro h1 h2; simp only [XB, YB] at h1 h2; omega

lemma stepA (g : SL) (h : ¬ YA g) : XA (A * g) := by
  have h0 := nz g
  obtain ⟨e1, e2⟩ := A_mul g
  simp only [YA] at h
  simp only [XA, e1, e2]
  omega
lemma stepA' (g : SL) (h : ¬ XA g) : YA (A⁻¹ * g) := by
  obtain ⟨e1, e2⟩ := Ainv_mul g
  simp only [XA] at h
  simp only [YA, e1, e2]
  omega
lemma stepB (g : SL) (h : ¬ YB g) : XB (B * g) := by
  have h0 := nz g
  obtain ⟨e1, e2⟩ := B_mul g
  simp only [YB] at h
  simp only [XB, e1, e2]
  omega
lemma stepB' (g : SL) (h : ¬ XB g) : YB (B⁻¹ * g) := by
  obtain ⟨e1, e2⟩ := Binv_mul g
  simp only [XB] at h
  simp only [YB, e1, e2]
  omega

end MO365760

open MO365760 OMA.S_mo_365760 Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  apply FreeGroup.injective_lift_of_ping_pong (α := SL) ![A, B]
    ![{g | XA g}, {g | XB g}] ![{g | YA g}, {g | YB g}]
  · intro i
    fin_cases i
    · exact ⟨1, Or.inl (by simp)⟩
    · exact ⟨⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, Or.inl (by simp)⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show Disjoint ({g | XA g} : Set SL) {g | XB g}
      exact Set.disjoint_left.mpr fun g h1 h2 => dXX g h1 h2
    · show Disjoint ({g | XB g} : Set SL) {g | XA g}
      exact Set.disjoint_left.mpr fun g h1 h2 => dXX g h2 h1
    · exact absurd rfl hij
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show Disjoint ({g | YA g} : Set SL) {g | YB g}
      exact Set.disjoint_left.mpr fun g h1 h2 => dYY g h1 h2
    · show Disjoint ({g | YB g} : Set SL) {g | YA g}
      exact Set.disjoint_left.mpr fun g h1 h2 => dYY g h2 h1
    · exact absurd rfl hij
  · intro i j
    fin_cases i <;> fin_cases j
    · show Disjoint ({g | XA g} : Set SL) {g | YA g}
      exact Set.disjoint_left.mpr fun g h1 h2 => dXAYA g h1 h2
    · show Disjoint ({g | XA g} : Set SL) {g | YB g}
      exact Set.disjoint_left.mpr fun g h1 h2 => dXAYB g h1 h2
    · show Disjoint ({g | XB g} : Set SL) {g | YA g}
      exact Set.disjoint_left.mpr fun g h1 h2 => dXBYA g h1 h2
    · show Disjoint ({g | XB g} : Set SL) {g | YB g}
      exact Set.disjoint_left.mpr fun g h1 h2 => dXBYB g h1 h2
  · intro i
    fin_cases i
    · show A • ({g | YA g} : Set SL)ᶜ ⊆ {g | XA g}
      rintro _ ⟨g, hg, rfl⟩
      exact stepA g hg
    · show B • ({g | YB g} : Set SL)ᶜ ⊆ {g | XB g}
      rintro _ ⟨g, hg, rfl⟩
      exact stepB g hg
  · intro i
    fin_cases i
    · show A⁻¹ • ({g | XA g} : Set SL)ᶜ ⊆ {g | YA g}
      rintro _ ⟨g, hg, rfl⟩
      exact stepA' g hg
    · show B⁻¹ • ({g | XB g} : Set SL)ᶜ ⊆ {g | YB g}
      rintro _ ⟨g, hg, rfl⟩
      exact stepB' g hg
