import OMAStatements.S_mo_402420
import Mathlib

open OMA.S_mo_402420

namespace OMA.P_mo_402420

theorem omitAbsent (a : Rat) (ps : List (Rat × Rat)) (z : Rat)
    (absent : ∀ p ∈ ps, p.1 ≠ a) : mlOmit a ps z = mlSum ps z := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨b, c⟩ := p
    have head := absent (b, c) (by simp)
    have tail : ∀ q ∈ ps, q.1 ≠ a := fun q hq => absent q (by simp [hq])
    simp [mlOmit, mlSum, head, ih tail]

theorem splitPole (ps : List (Rat × Rat)) (distinct : distinctPoles ps)
    (a c : Rat) (member : (a, c) ∈ ps) (z : Rat) :
    mlSum ps z = c / (z - a) + mlOmit a ps z := by
  induction ps with
  | nil => simp at member
  | cons p ps ih =>
    obtain ⟨b, d⟩ := p
    change (∀ q ∈ ps, q.1 ≠ b) ∧ distinctPoles ps at distinct
    rcases List.mem_cons.mp member with head | tail
    · cases head
      simp [mlSum, mlOmit, omitAbsent _ _ _ distinct.1]
    · have different : b ≠ a := Ne.symm (distinct.1 (a, c) tail)
      simp only [mlSum, mlOmit, if_neg different, ih distinct.2 tail]
      ac_rfl

theorem dotZero (g : Nat) (h w : Fin g → Int) (zero : ∀ i, h i = 0) :
    dotG g h w = 0 := by
  induction g with
  | zero => rfl
  | succ k ih =>
    rw [dotG, zero, zero_mul, zero_add]
    exact ih _ _ (fun i => zero _)

theorem dotNonneg (g : Nat) (h : Fin g → Int) : 0 ≤ dotG g h h := by
  induction g with
  | zero => exact le_rfl
  | succ k ih =>
    rw [dotG]
    exact add_nonneg (mul_self_nonneg _) (ih _)

theorem dotSelfZero (g : Nat) (h : Fin g → Int) (zero : dotG g h h = 0) :
    ∀ i, h i = 0 := by
  induction g with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let rest : Fin k → Int := fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    change h last * h last + dotG k rest rest = 0 at zero
    have headNonneg : 0 ≤ h last * h last := mul_self_nonneg _
    have tailNonneg := dotNonneg k rest
    have headZero : h last * h last = 0 := by omega
    have tailZero : dotG k rest rest = 0 := by omega
    intro i
    by_cases before : i.val < k
    · exact ih rest tailZero ⟨i.val, before⟩
    · have atEnd : i = last := Fin.ext (by
        change i.val = k
        have bound := i.isLt
        omega)
      rw [atEnd]
      exact (mul_eq_zero.mp headZero).elim id id

end OMA.P_mo_402420

open OMA.P_mo_402420

theorem OMA.solution : type_of% @OMA.S_mo_402420.main := by
  refine ⟨⟨splitPole, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨dotNonneg, ?_, ?_⟩⟩
  · intro ps distinct a c member p inList different
    exact sub_ne_zero.mpr different.symm
  · intro w1 w2 e1 e2 legendre cs
    constructor
    · rintro ⟨first, second⟩
      by_contra nonzero
      have he1 := (mul_eq_zero.mp first).resolve_left nonzero
      have he2 := (mul_eq_zero.mp second).resolve_left nonzero
      exact legendre (by simp [he1, he2])
    · intro total
      simp [total]
  · intro c nonzero
    simpa [sumInt] using nonzero
  · intro c
    simp [sumInt]
  · intro g h
    exact ⟨dotSelfZero g h, fun zero => dotZero g h h zero⟩
  · intro g h
    exact ⟨fun all => dotSelfZero g h (all h), fun zero w => dotZero g h w zero⟩
