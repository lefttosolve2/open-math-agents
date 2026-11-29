import OMAStatements.S_mo_362406
import Mathlib

/-! Disproof. Right invariance `J(g, h) = J(gx, hx)` fails. Take the dihedral group of order `6`
numbered `r 0, r 1, r 2, sr 0, sr 1, sr 2`, and `g = 1 = r 0`, `h = sr 0`, `x = r 1`. Then
`|X(π_g) ∩ X(π_h)| = 6` and `|X(π_g) ∪ X(π_h)| = 24`, while for `gx = r 1`, `hx = sr 1` the counts are
`2` and `28`; so `J(g, h) = 1/4 ≠ 1/14 = J(gx, hx)`. (In general `J(π, π')` only depends on
`π'⁻¹ π`, which is `π_{h⁻¹ g}` for left translates but its conjugate by `x` for right ones.)
The statement numbers the group by `Fin (Nat.card G)`; we transport the explicit numbering along
`Nat.card (DihedralGroup 3) = 6` with `finCongr`, which does not change `J`. -/

namespace OMA.P_mo_362406
open OMA.S_mo_362406 DihedralGroup

/-- An explicit numbering of the dihedral group of order `6`. -/
def e0 : Fin 6 ≃ DihedralGroup 3 where
  toFun i := if i.val < 3 then r (i.val : ZMod 3) else sr ((i.val - 3 : ℕ) : ZMod 3)
  invFun g := match g with
    | r j => ⟨j.val, by have := ZMod.val_lt j; omega⟩
    | sr j => ⟨j.val + 3, by have := ZMod.val_lt j; omega⟩
  left_inv := by decide
  right_inv := by decide

lemma J_transport {G : Type} [Group G] {m k : ℕ} (hmk : m = k) (e : Fin k ≃ G) (g h : G) :
    J (cayleyPerm ((finCongr hmk).trans e) g) (cayleyPerm ((finCongr hmk).trans e) h) =
      J (cayleyPerm e g) (cayleyPerm e h) := by
  subst hmk; rfl

lemma c1 : (X (cayleyPerm e0 (r 0)) ∩ X (cayleyPerm e0 (sr 0))).card = 6 := by decide
lemma c2 : (X (cayleyPerm e0 (r 0)) ∪ X (cayleyPerm e0 (sr 0))).card = 24 := by decide
lemma c3 : (X (cayleyPerm e0 (r 1)) ∩ X (cayleyPerm e0 (sr 1))).card = 2 := by decide
lemma c4 : (X (cayleyPerm e0 (r 1)) ∪ X (cayleyPerm e0 (sr 1))).card = 28 := by decide

theorem result : ¬ (type_of% @OMA.S_mo_362406.main) := by
  intro hmain
  have h6 : Nat.card (DihedralGroup 3) = 6 := by rw [DihedralGroup.nat_card]
  have key := (hmain (DihedralGroup 3) ((finCongr h6).trans e0) (r 0) (sr 0) (r 1)).1
  rw [J_transport, J_transport] at key
  have hm1 : (r 0 : DihedralGroup 3) * r 1 = r 1 := by decide
  have hm2 : (sr 0 : DihedralGroup 3) * r 1 = sr 1 := by decide
  rw [hm1, hm2] at key
  unfold J at key
  rw [c1, c2, c3, c4] at key
  norm_num at key

end OMA.P_mo_362406

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362406.main) := OMA.P_mo_362406.result
