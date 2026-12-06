import OMAStatements.S_mo_272454
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_mo_272454

private def translate (n : ℕ) (a b : ℤ) (h : Grid) : Grid :=
  fun x y => if x ≤ y ∧ y ≤ n then h x y - b * x + (a + b) * y else h x y

private theorem translate_cell (n : ℕ) (a b : ℤ) (h : Grid) (x y : ℕ)
    (hx : x ≤ y) (hy : y ≤ n) :
    translate n a b h x y = h x y - b * x + (a + b) * y := by
  simp [translate, hx, hy]

private theorem translates {n : ℕ} {α β γ : Weight n} {h : Grid} (hh : IsHive α β γ h)
    (a b : ℤ) :
    IsHive (addWeight α a) (addWeight β b) (addWeight γ (a + b)) (translate n a b h) := by
  have ev := translate_cell n a b h
  constructor
  · rw [ev 0 0 (by omega) (by omega)]
    simp [hh.origin]
  · intro x y ho
    simpa [translate, ho] using hh.outside x y ho
  · intro x y hx hy
    rw [ev (x + 1) y hx (by omega), ev x (y+1) (by omega) hy,
      ev x y (by omega) (by omega), ev (x+1) (y+1) (by omega) hy]
    push_cast
    linarith only [hh.first x y hx hy]
  · intro x y hx hy
    rw [ev x y (by omega) (by omega), ev (x+2) (y+1) (by omega) hy,
      ev (x+1) y hx (by omega), ev (x+1) (y+1) (by omega) hy]
    push_cast
    linarith only [hh.second x y hx hy]
  · intro x y hx hy
    rw [ev x y hx (by omega), ev (x+1) (y+2) (by omega) hy,
      ev x (y+1) (by omega) (by omega), ev (x+1) (y+1) (by omega) (by omega)]
    push_cast
    linarith only [hh.third x y hx hy]
  · intro i
    have hi := i.isLt
    rw [ev (i.val+1) (i.val+1) (by omega) (by omega),
      ev i.val i.val (by omega) (by omega)]
    unfold addWeight
    push_cast
    linarith only [hh.edgeA i]
  · intro i
    have hi := i.isLt
    rw [ev (n-(i.val+1)) n (by omega) (by omega), ev (n-i.val) n (by omega) (by omega)]
    rw [Int.ofNat_sub (by omega : i.val+1 ≤ n), Int.ofNat_sub (by omega : i.val ≤ n)]
    unfold addWeight
    push_cast
    linarith only [hh.edgeB i, Int.ofNat_sub (by omega : i.val+1 ≤ n),
      Int.ofNat_sub (by omega : i.val ≤ n)]
  · intro i
    have hi := i.isLt
    rw [ev 0 (i.val+1) (by omega) (by omega), ev 0 i.val (by omega) (by omega)]
    unfold addWeight
    push_cast
    linarith only [hh.edgeC i]

private theorem translate_cancel (n : ℕ) (a b : ℤ) (h : Grid) :
    translate n (-a) (-b) (translate n a b h) = h := by
  funext x y
  by_cases hh : x ≤ y ∧ y ≤ n
  · simp only [translate, if_pos hh]
    ring
  · simp [translate, hh]

private def shiftEquiv {n : ℕ} (α β γ : Weight n) (a b : ℤ) :
    Hive α β γ ≃ Hive (addWeight α a) (addWeight β b) (addWeight γ (a + b)) where
  toFun h := ⟨translate n a b h.val, translates h.property a b⟩
  invFun h := ⟨translate n (-a) (-b) h.val, by
    have ht := translates h.property (-a) (-b)
    have hc (w : Weight n) (c : ℤ) : addWeight (addWeight w c) (-c) = w := by
      funext i
      simp [addWeight]
    rw [show -a + -b = -(a+b) by ring, hc, hc, hc] at ht
    exact ht⟩
  left_inv h := Subtype.ext (translate_cancel n a b h.val)
  right_inv h := Subtype.ext (by simpa only [neg_neg] using translate_cancel n (-a) (-b) h.val)

private theorem stretch_shift {n : ℕ} (w : Weight n) (k : ℕ) (c : ℤ) :
    scaleWeight (addWeight w c) k = addWeight (scaleWeight w k) ((k : ℤ) * c) := by
  funext i
  dsimp [scaleWeight, addWeight]
  ring

private theorem shift_dominant {n : ℕ} {w : Weight n} (h : dominant w) (c : ℤ) :
    dominant (addWeight w c) := by
  intro i j hij
  simpa [addWeight, add_comm] using add_le_add_right (h i j hij) c

private theorem saturation_transfer (n k : ℕ)
    (hpoly : ∀ α β γ : Weight n, dominant α → dominant β → dominant γ →
      (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ β i) → (∀ i, 0 ≤ γ i) → Saturates α β γ k)
    (α β γ : Weight n) (ha : dominant α) (hb : dominant β) (hc : dominant γ) :
    Saturates α β γ k := by
  let M := ∑ i : Fin n, (|α i| + |β i| + |γ i|)
  have hM (i : Fin n) : |α i| + |β i| + |γ i| ≤ M := by
    exact Finset.single_le_sum (f := fun j : Fin n => |α j| + |β j| + |γ j|)
      (fun j _ => by positivity) (Finset.mem_univ i)
  have ha0 (i : Fin n) : 0 ≤ addWeight α M i := by
    unfold addWeight
    linarith [hM i, neg_abs_le (α i), abs_nonneg (β i), abs_nonneg (γ i)]
  have hb0 (i : Fin n) : 0 ≤ addWeight β M i := by
    unfold addWeight
    linarith [hM i, neg_abs_le (β i), abs_nonneg (α i), abs_nonneg (γ i)]
  have hc0 (i : Fin n) : 0 ≤ addWeight γ (M + M) i := by
    unfold addWeight
    linarith [hM i, neg_abs_le (γ i), abs_nonneg (α i), abs_nonneg (β i), abs_nonneg (γ i)]
  have hn := hpoly _ _ _ (shift_dominant ha M) (shift_dominant hb M)
    (shift_dominant hc (M + M)) ha0 hb0 hc0
  unfold Saturates at hn ⊢
  rw [stretch_shift, stretch_shift, stretch_shift, mul_add] at hn
  exact ((shiftEquiv α β γ M M).nonempty_congr.trans hn).trans
    (shiftEquiv _ _ _ ((k : ℤ) * M) ((k : ℤ) * M)).nonempty_congr.symm

end OMA.S_mo_272454

open OMA.S_mo_272454

theorem OMA.solution : type_of% @OMA.S_mo_272454.main := by
  constructor
  · intro n α β γ a b
    exact ⟨shiftEquiv α β γ a b⟩
  · intro n k _ hpoly
    exact saturation_transfer n k hpoly
