import OMAStatements.S_mo_479127
import Mathlib

/-!
The group has order 54: translations `V = F₃²` extended by the sign `±1` and a shear. Only the
first fifteen relations are used. Write `z = [r12, t22]⁻¹ = [r11, t21]⁻¹`. Three cases, according
to the signs of `r11` and `t11`; each case is a finite search that the kernel carries out, the
hypotheses being tested as soon as their elements are chosen.

* `r11` has sign `-1`: relations 1, 2, 3, 5, 6, 7, 8 already have no solution.
* `t11` has sign `-1`: relations 6, 8, 11, 13 force `t22` to have sign `-1` and `z` to lie in the
  line `Z` of translations fixed by the shear; then relations 3, 4, 13, 14, 15 have no solution.
* both signs are `+1`: relations 2, 4, 5, 12, 14, 15 show that `r11` and `t11` do not commute, so
  by relations 1, 3, 11, 13 both `r22` and `t22` lie in `Z`; an element commuting with `r22`
  (relation 6) then commutes with `t22`, which contradicts relation 8.
-/

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
open OMA.S_mo_479127 in
theorem OMA.solution : type_of% @OMA.S_mo_479127.main := by
  have caseA : ∀ (v1 : V) (c1 : C), c1.1 = -1 →
      ∀ (v2 : V) (c2 : C), (⟨v2, c2⟩ : G) ≠ 1 → comm (⟨v1, c1⟩ : G) ⟨v2, c2⟩ = 1 →
      ∀ (v3 : V) (c3 : C), (⟨v3, c3⟩ : G) ≠ 1 → comm (⟨v1, c1⟩ : G) ⟨v3, c3⟩ = 1 →
      ∀ (v4 : V) (c4 : C), comm (⟨v4, c4⟩ : G) ⟨v2, c2⟩ = 1 →
        comm (⟨v4, c4⟩ : G) ⟨v3, c3⟩ ≠ 1 →
      ∀ (v5 : V) (c5 : C), (⟨v5, c5⟩ : G) ≠ 1 → comm (⟨v1, c1⟩ : G) ⟨v5, c5⟩ = 1 →
        comm (⟨v1, c1⟩ : G) (comm (⟨v4, c4⟩ : G) ⟨v3, c3⟩)⁻¹ =
          comm (⟨v5, c5⟩ : G)⁻¹ (comm (⟨v4, c4⟩ : G) ⟨v3, c3⟩)⁻¹ →
        comm (⟨v4, c4⟩ : G) ⟨v5, c5⟩ =
          (comm (⟨v4, c4⟩ : G) ⟨v3, c3⟩)⁻¹⁻¹ * ⟨v5, c5⟩ * (⟨v2, c2⟩ : G)⁻¹ *
            (comm (⟨v4, c4⟩ : G) ⟨v3, c3⟩)⁻¹ * ⟨v2, c2⟩ * (⟨v5, c5⟩ : G)⁻¹ → False := by
    decide +kernel
  have caseB1 : ∀ (v1 : V) (c1 : C), c1.1 = -1 →
      ∀ (v2 : V) (c2 : C), (⟨v2, c2⟩ : G) ≠ 1 → comm (⟨v1, c1⟩ : G) ⟨v2, c2⟩ = 1 →
      ∀ (v3 : V) (c3 : C), (⟨v3, c3⟩ : G) ≠ 1 → comm (⟨v1, c1⟩ : G) ⟨v3, c3⟩ = 1 →
      ∀ (v4 : V) (c4 : C), comm (⟨v4, c4⟩ : G) ⟨v2, c2⟩ = 1 →
        comm (⟨v4, c4⟩ : G) ⟨v3, c3⟩ ≠ 1 →
        c3.1 = -1 ∧ (comm (⟨v4, c4⟩ : G) ⟨v3, c3⟩)⁻¹.right = 1 ∧
          (comm (⟨v4, c4⟩ : G) ⟨v3, c3⟩)⁻¹.left.toAdd.1 = 0 := by
    decide +kernel
  have caseB2 : ∀ (vz : V) (cz : C), cz = 1 → vz.toAdd.1 = 0 → (⟨vz, cz⟩ : G) ≠ 1 →
      ∀ (v3 : V) (c3 : C), c3.1 = -1 →
      ∀ (v1 : V) (c1 : C), c1.1 = -1 → comm (⟨v1, c1⟩ : G) ⟨v3, c3⟩ = 1 →
      ∀ (v5 : V) (c5 : C), (⟨v5, c5⟩ : G) ≠ 1 → comm (⟨v5, c5⟩ : G) ⟨v3, c3⟩ = 1 →
      ∀ (v6 : V) (c6 : C), comm (⟨v5, c5⟩ : G) ⟨v6, c6⟩ = (⟨vz, cz⟩ : G)⁻¹ →
        comm (⟨v1, c1⟩ : G) ⟨v6, c6⟩ = comm (⟨v6, c6⟩ : G)⁻¹ ⟨vz, cz⟩ →
        comm (⟨v1, c1⟩ : G) ⟨vz, cz⟩ = comm (⟨v6, c6⟩ : G)⁻¹ ⟨vz, cz⟩ → False := by
    decide +kernel
  have caseC1 : ∀ (v1 : V) (c1 : C), c1.1 = 1 →
      ∀ (v2 : V) (c2 : C), c2.1 = 1 → (⟨v2, c2⟩ : G) ≠ 1 →
        comm (⟨v1, c1⟩ : G) ⟨v2, c2⟩ = 1 →
      ∀ (v3 : V) (c3 : C), comm (⟨v1, c1⟩ : G) ⟨v3, c3⟩ ≠ 1 →
        comm (⟨v2, c2⟩ : G) ⟨v3, c3⟩ =
          comm (⟨v3, c3⟩ : G)⁻¹ (comm (⟨v1, c1⟩ : G) ⟨v3, c3⟩)⁻¹ →
        comm (⟨v2, c2⟩ : G) (comm (⟨v1, c1⟩ : G) ⟨v3, c3⟩)⁻¹ =
          comm (⟨v3, c3⟩ : G)⁻¹ (comm (⟨v1, c1⟩ : G) ⟨v3, c3⟩)⁻¹ →
      ∀ (v4 : V) (c4 : C), comm (⟨v1, c1⟩ : G) ⟨v4, c4⟩ = 1 →
        comm (⟨v1, c1⟩ : G) (comm (⟨v1, c1⟩ : G) ⟨v3, c3⟩)⁻¹ =
          comm (⟨v4, c4⟩ : G)⁻¹ (comm (⟨v1, c1⟩ : G) ⟨v3, c3⟩)⁻¹ →
        comm (⟨v2, c2⟩ : G) ⟨v4, c4⟩ =
          (⟨v3, c3⟩ : G)⁻¹ * (comm (⟨v1, c1⟩ : G) ⟨v3, c3⟩)⁻¹ * ⟨v3, c3⟩ → False := by
    decide +kernel
  have caseC2a : ∀ (v1 : V) (c1 : C), c1.1 = 1 →
      ∀ (v2 : V) (c2 : C), c2.1 = 1 → comm (⟨v1, c1⟩ : G) ⟨v2, c2⟩ ≠ 1 →
      ∀ (v3 : V) (c3 : C), comm (⟨v1, c1⟩ : G) ⟨v3, c3⟩ = 1 →
        comm (⟨v2, c2⟩ : G) ⟨v3, c3⟩ = 1 → c3 = 1 ∧ v3.toAdd.1 = 0 := by
    decide +kernel
  have caseC2b : ∀ (v1 : V) (c1 : C), c1 = 1 → v1.toAdd.1 = 0 → (⟨v1, c1⟩ : G) ≠ 1 →
      ∀ (v2 : V) (c2 : C), c2 = 1 → v2.toAdd.1 = 0 →
      ∀ (v3 : V) (c3 : C), comm (⟨v3, c3⟩ : G) ⟨v1, c1⟩ = 1 →
        comm (⟨v3, c3⟩ : G) ⟨v2, c2⟩ = 1 := by
    decide +kernel
  have hsgn : ∀ c : C, c.1 = 1 ∨ c.1 = -1 := by decide
  rintro ⟨v11, c11⟩ ⟨w11, d11⟩ ⟨v12, c12⟩ t12 ⟨v21, c21⟩ ⟨w21, d21⟩ ⟨v22, c22⟩ ⟨w22, d22⟩ ⟨vz, cz⟩
    h11 ht11 - - h21 - h22 ht22 hz hrel
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, -, -, e11, e12, e13, e14, e15, -⟩ := hrel
  have hz8 : (⟨vz, cz⟩ : G) = (comm (⟨v12, c12⟩ : G) ⟨w22, d22⟩)⁻¹ := by rw [e8, inv_inv]
  have hz4 : (⟨vz, cz⟩ : G) = (comm (⟨v11, c11⟩ : G) ⟨w21, d21⟩)⁻¹ := by rw [e4, inv_inv]
  have hc8 : comm (⟨v12, c12⟩ : G) ⟨w22, d22⟩ ≠ 1 := by
    intro h
    rw [h, inv_one] at hz8
    exact hz hz8
  have hc4 : comm (⟨v11, c11⟩ : G) ⟨w21, d21⟩ ≠ 1 := by
    intro h
    rw [h, inv_one] at hz4
    exact hz hz4
  rcases hsgn c11 with s1 | s1
  · rcases hsgn d11 with s2 | s2
    · have hnc : comm (⟨v11, c11⟩ : G) ⟨w11, d11⟩ ≠ 1 := by
        intro hcomm
        rw [hz4] at e5 e12 e14 e15
        exact caseC1 v11 c11 s1 w11 d11 s2 ht11 hcomm w21 d21 hc4 e14 e15 v21 c21 e2 e5 e12
      have hr := caseC2a v11 c11 s1 w11 d11 s2 hnc v22 c22 e1 e11
      have ht := caseC2a v11 c11 s1 w11 d11 s2 hnc w22 d22 e3 e13
      exact hc8 (caseC2b v22 c22 hr.1 hr.2 h22 w22 d22 ht.1 ht.2 v12 c12 e6)
    · have hB := caseB1 w11 d11 s2 v22 c22 h22 e11 w22 d22 ht22 e13 v12 c12 e6 hc8
      have hcz : cz = 1 := (congrArg SemidirectProduct.right hz8).trans hB.2.1
      have hvz : vz.toAdd.1 = 0 :=
        (congrArg (fun g : G => g.left.toAdd.1) hz8).trans hB.2.2
      exact caseB2 vz cz hcz hvz hz w22 d22 hB.1 w11 d11 s2 e13 v11 c11 h11 e3 w21 d21 e4 e14 e15
  · rw [hz8] at e5 e7
    exact caseA v11 c11 s1 v22 c22 h22 e1 w22 d22 ht22 e3 v12 c12 e6 hc8 v21 c21 h21 e2 e5 e7
