import OMAStatements.S_mo_383627
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Logic.Equiv.Fintype

-- Problem: Relation between root subgroups and the root system in unitary groups
-- (MathOverflow 383627)
-- Credit: @yhay81
-- In a field of order 4, x * x^2 = x^3 is 1 for x ≠ 0 and 2 = 0, so h(v, v) is the parity of
-- the number of nonzero coordinates. Transport along a bijection F ≃ Fin 4 fixing 0 and count
-- by decide: C(4,2)·3^2 + C(4,4)·3^4 = 54 + 81 = 135.

namespace OMA.P383627

def cw (w : Fin 4 → Fin 4) : ℕ := (Finset.univ.filter fun i => w i ≠ 0).card

theorem count :
    Fintype.card {w : Fin 4 → Fin 4 // 0 < cw w ∧ cw w % 2 = 0} = 45 * 3 := by
  unfold cw
  decide +kernel

theorem sol :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 4 →
      Fintype.card {v : Fin 4 → F // v ≠ 0 ∧ ∑ i, v i * v i ^ 2 = 0} = 45 * 3 := by
  intro F _ _ _ hF
  have h4 : (4 : F) = 0 := by
    have := FiniteField.cast_card_eq_zero F
    rw [hF] at this; exact_mod_cast this
  have h2 : (2 : F) = 0 := by
    have : (2 : F) * 2 = 0 := by rw [← h4]; norm_num
    exact mul_self_eq_zero.1 this
  have hcube : ∀ x : F, x * x ^ 2 = if x ≠ 0 then 1 else 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [if_pos hx]
      have := FiniteField.pow_card_sub_one_eq_one x hx
      rw [hF] at this
      rw [← this]; ring
  have hpar : ∀ k : ℕ, ((k : F) = 0 ↔ k % 2 = 0) := by
    intro k
    have hk : (k : F) = ((k % 2 : ℕ) : F) := by
      conv_lhs => rw [← Nat.div_add_mod k 2]
      push_cast; rw [h2, zero_mul, zero_add]
    rw [hk]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [h]; simp
    · rw [h]; simp
  let e0 : F ≃ Fin 4 := Fintype.equivFinOfCardEq hF
  let e : F ≃ Fin 4 := e0.trans (Equiv.swap (e0 0) 0)
  have he : ∀ x : F, e x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h
      have h' : e x = e 0 := by
        rw [h]; simp [e, Equiv.swap_apply_left]
      exact e.injective h'
    · rintro rfl; simp [e, Equiv.swap_apply_left]
  let E : (Fin 4 → F) ≃ (Fin 4 → Fin 4) := Equiv.arrowCongr (Equiv.refl _) e
  have hc : ∀ v : Fin 4 → F, cw (E v) = (Finset.univ.filter fun i => v i ≠ 0).card := by
    intro v
    unfold cw
    congr 1
    ext i
    simp [E, he]
  rw [← count]
  refine Fintype.card_congr (Equiv.subtypeEquiv E fun v => ?_)
  rw [hc]
  have hsum : ∑ i, v i * v i ^ 2 = ((Finset.univ.filter fun i => v i ≠ 0).card : F) := by
    rw [Finset.sum_congr rfl (fun i _ => hcube (v i)), Finset.sum_boole]
  rw [hsum, hpar]
  have hne : v ≠ 0 ↔ 0 < (Finset.univ.filter fun i => v i ≠ 0).card := by
    rw [Finset.card_pos, Finset.filter_nonempty_iff]
    constructor
    · intro h
      by_contra hc'
      push Not at hc'
      exact h (funext fun i => by simpa using hc' i (Finset.mem_univ i))
    · rintro ⟨i, _, hi⟩ h
      exact hi (by rw [h]; rfl)
  rw [hne]

end OMA.P383627

theorem OMA.solution : type_of% @OMA.S_mo_383627.main := OMA.P383627.sol
