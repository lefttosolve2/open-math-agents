import OMAStatements.S_mo_466115
import Mathlib

/-!
The face relabeling `σ` fixes the poles, swaps the two rings and multiplies the index by three
modulo five. Conjugation by `σ` sends the turn at `c` to the square of the turn at `τ c`, where
`τ` swaps the poles and multiplies ring indices by three; both facts are checked by `decide`.
Conjugation is a group automorphism, so it carries legal histories of one puzzle to legal
histories of the other and back.
-/

open OMA.S_mo_466115

namespace PF6_466115

def sf : Face → Face
  | (b, none) => (b, none)
  | (b, some i) => (!b, some (3 * i))

def sg : Face → Face
  | (b, none) => (b, none)
  | (b, some i) => (!b, some (2 * i))

def tf : Face → Face
  | (b, none) => (!b, none)
  | (b, some i) => (b, some (3 * i))

def σ : Position where
  toFun := sf
  invFun := sg
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide

theorem conj_turn : ∀ c : Face, σ * turn c * σ⁻¹ = turn (tf c) ^ 2 := by
  decide

theorem tf_surj : ∀ d : Face, ∃ c, tf c = d := by
  decide

def φ : Position ≃* Position := MulAut.conj σ

theorem φ_move (cw : Bool) (c : Face) : φ (move 1 cw c) = move 2 cw (tf c) := by
  have h := conj_turn c
  cases cw <;> simp [move, φ, MulAut.conj_apply, ← h, mul_assoc]

theorem follows_iff : ∀ (xs : List Position) (p : Position) (cw : Bool),
    follows 1 p cw xs ↔ follows 2 (φ p) cw (xs.map φ) := by
  intro xs
  induction xs with
  | nil => intro p cw; simp [follows]
  | cons q qs ih =>
    intro p cw
    simp only [follows, List.map_cons]
    rw [← ih q (!cw)]
    apply and_congr_left'
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨tf c, by rw [map_mul, φ_move]⟩
    · rintro ⟨d, hd⟩
      obtain ⟨c, rfl⟩ := tf_surj d
      refine ⟨c, φ.injective ?_⟩
      rw [hd, map_mul, φ_move]

theorem history_iff (ys : List Position) : history 1 ys ↔ history 2 (ys.map φ) := by
  unfold history
  have h1 : φ 1 = 1 := map_one φ
  constructor
  · rintro ⟨cw, h⟩
    exact ⟨cw, h1 ▸ (follows_iff ys 1 cw).1 h⟩
  · rintro ⟨cw, h⟩
    exact ⟨cw, (follows_iff ys 1 cw).2 (h1.symm ▸ h)⟩

theorem reachable_iff (p : Position) : reachable 1 p ↔ reachable 2 (φ p) := by
  unfold reachable
  constructor
  · rintro (rfl | ⟨xs, h⟩)
    · exact Or.inl (map_one φ)
    · refine Or.inr ⟨xs.map φ, ?_⟩
      have := (history_iff _).1 h
      simpa using this
  · rintro (h | ⟨ys, h⟩)
    · exact Or.inl (φ.injective (h.trans (map_one φ).symm))
    · refine Or.inr ⟨ys.map φ.symm, ?_⟩
      rw [history_iff]
      simpa [List.map_map, Function.comp_def] using h

end PF6_466115

open PF6_466115 in
theorem OMA.solution : type_of% @OMA.S_mo_466115.main := by
  refine ⟨Equiv.subtypeEquiv φ.toEquiv reachable_iff, ?_, ?_⟩
  · exact Subtype.ext (map_one φ)
  · intro xs
    rw [history_iff, List.map_map]
    rfl
