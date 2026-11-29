import OMAStatements.S_oeis_a190803
import Mathlib

/-!
Proof of the four conjectured identities listed in OEIS A190803.

Each is an equality of sets, from which the equality of increasing enumerations follows.
* A190804 (2x-1, 3x) is exactly {2y-1 : y in A190803}: the map y ↦ 2y-1 sends 1 to 1 and
  intertwines 2y-1 with 2x-1 and 3y-1 with 3x. Hence its d is A190803.
* A190806 (2x-1, 3x+2) is exactly {2y-1 : y in A190804}, in the same way.
* A190805 (2x-1, 3x+1) is {1} together with {3v+1 : v in A190808}: 4 = 3*1+1, and the map
  v ↦ 3v+1 intertwines 2v with 2x-1 and 3v+1 with 3x+1. Hence its e is A190808.
* For A190812 (2x+1, 3x+2), 3c+2 is a term exactly when c is: one direction is the rule,
  and the other follows by induction, since 2w+1 = 3c+2 forces w = 3u+2 and c = 2u+1.
-/

namespace OMA.A190803Proof

open OMA.S_oeis_a190803

theorem pos {i k : ℤ} (hi : -1 ≤ i) (hk : -1 ≤ k) {x : ℤ} (h : Gen i k x) : 1 ≤ x := by
  induction h <;> omega

/-- A190804 is the image of A190803 under y ↦ 2y-1. -/
theorem fwd1 {y : ℤ} (h : Gen (-1) (-1) y) : Gen (-1) 0 (2 * y + -1) := by
  induction h with
  | one => exact Gen.one
  | two _ ih => exact Gen.two ih
  | @three x _ ih =>
    have := Gen.three (k := 0) ih
    rw [show 2 * (3 * x + -1) + -1 = 3 * (2 * x + -1) + 0 by ring]; exact this

theorem bwd1 {z : ℤ} (h : Gen (-1) 0 z) : ∃ y, Gen (-1) (-1) y ∧ z = 2 * y + -1 := by
  induction h with
  | one => exact ⟨1, Gen.one, by norm_num⟩
  | two _ ih =>
    obtain ⟨y, hy, rfl⟩ := ih
    exact ⟨2 * y + -1, Gen.two hy, by ring⟩
  | three _ ih =>
    obtain ⟨y, hy, rfl⟩ := ih
    exact ⟨3 * y + -1, Gen.three hy, by ring⟩

/-- A190806 is the image of A190804 under y ↦ 2y-1. -/
theorem fwd3 {y : ℤ} (h : Gen (-1) 0 y) : Gen (-1) 2 (2 * y + -1) := by
  induction h with
  | one => exact Gen.one
  | two _ ih => exact Gen.two ih
  | @three x _ ih =>
    have := Gen.three (k := 2) ih
    rw [show 2 * (3 * x + 0) + -1 = 3 * (2 * x + -1) + 2 by ring]; exact this

theorem bwd3 {z : ℤ} (h : Gen (-1) 2 z) : ∃ y, Gen (-1) 0 y ∧ z = 2 * y + -1 := by
  induction h with
  | one => exact ⟨1, Gen.one, by norm_num⟩
  | two _ ih =>
    obtain ⟨y, hy, rfl⟩ := ih
    exact ⟨2 * y + -1, Gen.two hy, by ring⟩
  | three _ ih =>
    obtain ⟨y, hy, rfl⟩ := ih
    exact ⟨3 * y + 0, Gen.three hy, by ring⟩

/-- A190805 contains 3v+1 for every v in A190808. -/
theorem fwd2 {v : ℤ} (h : Gen 0 1 v) : Gen (-1) 1 (3 * v + 1) := by
  induction h with
  | one => exact Gen.three Gen.one
  | @two x _ ih =>
    have := Gen.two (i := -1) ih
    rw [show 3 * (2 * x + 0) + 1 = 2 * (3 * x + 1) + -1 by ring]; exact this
  | three _ ih => exact Gen.three ih

theorem bwd2 {z : ℤ} (h : Gen (-1) 1 z) : z = 1 ∨ ∃ v, Gen 0 1 v ∧ z = 3 * v + 1 := by
  induction h with
  | one => left; rfl
  | two _ ih =>
    rcases ih with rfl | ⟨v, hv, rfl⟩
    · left; norm_num
    · right; exact ⟨2 * v + 0, Gen.two hv, by ring⟩
  | three _ ih =>
    right
    rcases ih with rfl | ⟨v, hv, rfl⟩
    · exact ⟨1, Gen.one, by norm_num⟩
    · exact ⟨3 * v + 1, Gen.three hv, by ring⟩

/-- In A190812, 3c+2 is a term only if c is. -/
theorem bwd4 {z : ℤ} (h : Gen 1 2 z) : ∀ c : ℤ, z = 3 * c + 2 → Gen 1 2 c := by
  induction h with
  | one => intro c hc; omega
  | @two w _ ih =>
    intro c hc
    have hw : w = 3 * ((w - 2) / 3) + 2 := by omega
    have hu := ih _ hw
    have hc' : c = 2 * ((w - 2) / 3) + 1 := by omega
    rw [hc']; exact Gen.two hu
  | @three w hw _ =>
    intro c hc
    have : c = w := by omega
    rw [this]; exact hw

theorem set1 : Dset (-1) 0 = fun x : ℕ => Gen (-1) (-1) (x : ℤ) := by
  funext b
  apply propext
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨y, hy, he⟩ := bwd1 h
    rwa [show (b : ℤ) = y by omega]
  · intro h
    exact ⟨by have := pos (by norm_num) (by norm_num) h; omega, fwd1 h⟩

theorem set3 : Dset (-1) 2 = fun x : ℕ => Gen (-1) 0 (x : ℤ) := by
  funext b
  apply propext
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨y, hy, he⟩ := bwd3 h
    rwa [show (b : ℤ) = y by omega]
  · intro h
    exact ⟨by have := pos (by norm_num) (by norm_num) h; omega, fwd3 h⟩

theorem set2 : Eset (-1) 1 = fun x : ℕ => Gen 0 1 (x : ℤ) := by
  funext c
  apply propext
  constructor
  · rintro ⟨hc, h⟩
    rcases bwd2 h with he | ⟨v, hv, he⟩
    · omega
    · rwa [show (c : ℤ) = v by omega]
  · intro h
    exact ⟨by have := pos (by norm_num) (by norm_num) h; omega, fwd2 h⟩

theorem set4 : Eset 1 2 = fun x : ℕ => Gen 1 2 (x : ℤ) := by
  funext c
  apply propext
  constructor
  · rintro ⟨_, h⟩
    exact bwd4 h _ rfl
  · intro h
    exact ⟨by have := pos (by norm_num) (by norm_num) h; omega, Gen.three h⟩

end OMA.A190803Proof

open OMA.A190803Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a190803.main := by
  intro n _
  simp only [OMA.S_oeis_a190803.d, OMA.S_oeis_a190803.e, OMA.S_oeis_a190803.A,
    set1, set2, set3, set4, and_self]
  all_goals trivial
