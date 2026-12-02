import OMAStatements.S_mo_478653
import Mathlib

namespace OMA.S_mo_478653

lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  fin_cases a <;> fin_cases b <;> decide

lemma sign_sq (a : ZMod 2) : sign a * sign a = 1 := by
  fin_cases a <;> decide

lemma char_sum {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (φ : V →ₗ[ZMod 2] ZMod 2) (h : ∃ x0, φ x0 ≠ 0) : (∑ x : V, sign (φ x)) = 0 := by
  obtain ⟨x0, hx0⟩ := h
  have h1 : φ x0 = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hx0
  have e : (∑ x : V, sign (φ x)) = ∑ x : V, sign (φ (x + x0)) :=
    (Fintype.sum_equiv (Equiv.addRight x0) _ _ (fun x => rfl)).symm
  have e2 : (∑ x : V, sign (φ (x + x0))) = - ∑ x : V, sign (φ x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [map_add, h1, sign_add]
    have : sign 1 = -1 := by decide
    rw [this]; ring
  linarith

theorem key {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (Q : QuadraticForm (ZMod 2) V) :
    quadraticSum Q ^ 2 = (Nat.card V : ℤ) * radicalSum Q := by
  classical
  letI := Fintype.ofFinite V
  simp only [quadraticSum, radicalSum]
  rw [Nat.card_eq_fintype_card, sq, Finset.sum_mul_sum]
  have step1 : ∀ x : V, (∑ y : V, sign (Q x) * sign (Q y)) =
      ∑ z : V, sign (Q z) * sign (QuadraticMap.polar Q x z) := by
    intro x
    rw [← Fintype.sum_equiv (Equiv.addLeft x) (fun z => sign (Q x) * sign (Q (x + z))) _
      (fun z => rfl)]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hq : Q (x + z) = Q x + Q z + QuadraticMap.polar Q x z := by
      simp only [QuadraticMap.polar]; ring
    rw [hq, sign_add, sign_add]
    have := sign_sq (Q x)
    calc sign (Q x) * (sign (Q x) * sign (Q z) * sign (QuadraticMap.polar Q x z))
        = (sign (Q x) * sign (Q x)) * (sign (Q z) * sign (QuadraticMap.polar Q x z)) := by ring
      _ = _ := by rw [this, one_mul]
  rw [Finset.sum_congr rfl (fun x _ => step1 x), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Finset.mul_sum]
  let φ : V →ₗ[ZMod 2] ZMod 2 := (QuadraticMap.polarBilin Q).flip z
  have hφ : ∀ x, φ x = QuadraticMap.polar Q x z := fun x => rfl
  by_cases hz : ∀ y : V, (QuadraticMap.polarBilin Q) z y = 0
  · rw [if_pos hz]
    have : ∀ x, QuadraticMap.polar Q x z = 0 := by
      intro x
      rw [QuadraticMap.polar_comm]
      exact hz x
    simp only [this]
    have s0 : sign 0 = 1 := by decide
    rw [s0, Finset.sum_const, Finset.card_univ]
    simp; ring
  · rw [if_neg hz]
    push_neg at hz
    obtain ⟨y, hy⟩ := hz
    have : ∃ x0, φ x0 ≠ 0 := ⟨y, by rw [hφ, QuadraticMap.polar_comm]; exact hy⟩
    have hc := char_sum φ this
    simp only [hφ] at hc
    rw [hc, mul_zero, mul_zero]

theorem sol : type_of% @OMA.S_mo_478653.main := by
  intro n S q
  exact key (q.comp S.subtype)

end OMA.S_mo_478653

theorem OMA.solution : type_of% @OMA.S_mo_478653.main := OMA.S_mo_478653.sol
