import OMAStatements.S_mo_365760
import Mathlib

namespace OMA.W203

def S : SubMulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) (Fin 2 → ℤ) where
  carrier := {v | v ≠ 0}
  smul_mem' := by
    intro g v hv h
    apply hv
    have := congrArg (fun w => g⁻¹ • w) h
    simpa [smul_smul] using this

lemma A_smul (w : Fin 2 → ℤ) :
    (OMA.S_mo_365760.A • w) 0 = w 0 + 2 * w 1 ∧ (OMA.S_mo_365760.A • w) 1 = w 1 := by
  change (Matrix.mulVec (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) w) 0 = _ ∧
    (Matrix.mulVec (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) w) 1 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma B_smul (w : Fin 2 → ℤ) :
    (OMA.S_mo_365760.B • w) 0 = w 0 ∧ (OMA.S_mo_365760.B • w) 1 = 2 * w 0 + w 1 := by
  change (Matrix.mulVec (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) w) 0 = _ ∧
    (Matrix.mulVec (!![1, 0; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ) w) 1 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end OMA.W203

theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  classical
  let X : Fin 2 → Set OMA.W203.S := ![{v | v.1 1 * v.1 1 ≤ v.1 0 * v.1 1},
    {v | v.1 0 * v.1 0 < v.1 0 * v.1 1 ∨ v.1 0 = 0}]
  let Y : Fin 2 → Set OMA.W203.S := ![{v | v.1 0 * v.1 1 + v.1 1 * v.1 1 < 0},
    {v | v.1 0 * v.1 1 + v.1 0 * v.1 0 ≤ 0 ∧ v.1 0 ≠ 0}]
  have hne : ∀ v : OMA.W203.S, v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 := by
    rintro ⟨v, hv⟩
    by_contra h
    simp only [not_or, not_not] at h
    apply hv
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hXY : ∀ i (v : OMA.W203.S), v ∉ Y i →
      ![OMA.S_mo_365760.A, OMA.S_mo_365760.B] i • v ∈ X i := by
    intro i v hv
    fin_cases i
    · obtain ⟨h0, h1⟩ := OMA.W203.A_smul v.1
      have hv' : ¬ (v.1 0 * v.1 1 + v.1 1 * v.1 1 < 0) := hv
      show (OMA.S_mo_365760.A • v.1) 1 * (OMA.S_mo_365760.A • v.1) 1 ≤
        (OMA.S_mo_365760.A • v.1) 0 * (OMA.S_mo_365760.A • v.1) 1
      rw [h0, h1]
      nlinarith
    · obtain ⟨h0, h1⟩ := OMA.W203.B_smul v.1
      have hv' : ¬ (v.1 0 * v.1 1 + v.1 0 * v.1 0 ≤ 0 ∧ v.1 0 ≠ 0) := hv
      show (OMA.S_mo_365760.B • v.1) 0 * (OMA.S_mo_365760.B • v.1) 0 <
        (OMA.S_mo_365760.B • v.1) 0 * (OMA.S_mo_365760.B • v.1) 1 ∨
        (OMA.S_mo_365760.B • v.1) 0 = 0
      rw [h0, h1]
      by_cases hz : v.1 0 = 0
      · right; exact hz
      · left
        have : ¬ (v.1 0 * v.1 1 + v.1 0 * v.1 0 ≤ 0) := fun h => hv' ⟨h, hz⟩
        nlinarith
  refine FreeGroup.injective_lift_of_ping_pong ![OMA.S_mo_365760.A, OMA.S_mo_365760.B] X Y
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · refine ⟨⟨![1, 0], fun h => by simpa using congrFun h 0⟩, ?_⟩
      show (![1, 0] : Fin 2 → ℤ) 1 * (![1, 0] : Fin 2 → ℤ) 1 ≤ (![1, 0] : Fin 2 → ℤ) 0 * (![1, 0] : Fin 2 → ℤ) 1
      simp
    · refine ⟨⟨![0, 1], fun h => by simpa using congrFun h 1⟩, ?_⟩
      show (![0, 1] : Fin 2 → ℤ) 0 * (![0, 1] : Fin 2 → ℤ) 0 < (![0, 1] : Fin 2 → ℤ) 0 * (![0, 1] : Fin 2 → ℤ) 1 ∨ (![0, 1] : Fin 2 → ℤ) 0 = 0
      simp
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro v h1 h2
    have hn := hne v
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have a1 : v.1 1 * v.1 1 ≤ v.1 0 * v.1 1 := h1
      have a2 : v.1 0 * v.1 0 < v.1 0 * v.1 1 ∨ v.1 0 = 0 := h2
      rcases a2 with a2 | a2
      · nlinarith
      · rcases hn with hn | hn
        · exact hn a2
        · rw [a2] at a1; exact hn (by nlinarith)
    · have a1 : v.1 1 * v.1 1 ≤ v.1 0 * v.1 1 := h2
      have a2 : v.1 0 * v.1 0 < v.1 0 * v.1 1 ∨ v.1 0 = 0 := h1
      rcases a2 with a2 | a2
      · nlinarith
      · rcases hn with hn | hn
        · exact hn a2
        · rw [a2] at a1; exact hn (by nlinarith)
    · exact hij rfl
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro v h1 h2
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have a1 : v.1 0 * v.1 1 + v.1 1 * v.1 1 < 0 := h1
      have a2 : v.1 0 * v.1 1 + v.1 0 * v.1 0 ≤ 0 ∧ v.1 0 ≠ 0 := h2
      nlinarith [sq_nonneg (v.1 0 + v.1 1)]
    · have a1 : v.1 0 * v.1 1 + v.1 1 * v.1 1 < 0 := h2
      have a2 : v.1 0 * v.1 1 + v.1 0 * v.1 0 ≤ 0 ∧ v.1 0 ≠ 0 := h1
      nlinarith [sq_nonneg (v.1 0 + v.1 1)]
    · exact hij rfl
  · intro i j
    rw [Set.disjoint_left]
    intro v h1 h2
    have hn := hne v
    fin_cases i <;> fin_cases j
    · have a1 : v.1 1 * v.1 1 ≤ v.1 0 * v.1 1 := h1
      have a2 : v.1 0 * v.1 1 + v.1 1 * v.1 1 < 0 := h2
      nlinarith [sq_nonneg (v.1 1)]
    · have a1 : v.1 1 * v.1 1 ≤ v.1 0 * v.1 1 := h1
      have a2 : v.1 0 * v.1 1 + v.1 0 * v.1 0 ≤ 0 ∧ v.1 0 ≠ 0 := h2
      have : 0 < v.1 0 * v.1 0 := mul_self_pos.mpr a2.2
      nlinarith [sq_nonneg (v.1 1)]
    · have a1 : v.1 0 * v.1 0 < v.1 0 * v.1 1 ∨ v.1 0 = 0 := h1
      have a2 : v.1 0 * v.1 1 + v.1 1 * v.1 1 < 0 := h2
      rcases a1 with a1 | a1
      · nlinarith [sq_nonneg (v.1 1), sq_nonneg (v.1 0)]
      · rw [a1] at a2; nlinarith [sq_nonneg (v.1 1)]
    · have a1 : v.1 0 * v.1 0 < v.1 0 * v.1 1 ∨ v.1 0 = 0 := h1
      have a2 : v.1 0 * v.1 1 + v.1 0 * v.1 0 ≤ 0 ∧ v.1 0 ≠ 0 := h2
      rcases a1 with a1 | a1
      · nlinarith [sq_nonneg (v.1 0)]
      · exact a2.2 a1
  · intro i
    rintro _ ⟨v, hv, rfl⟩
    exact hXY i v hv
  · intro i
    rintro _ ⟨u, hu, rfl⟩
    by_contra h
    apply hu
    have := hXY i _ h
    rwa [Pi.inv_apply, smul_inv_smul] at this
