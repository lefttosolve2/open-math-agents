import OMAStatements.S_arxiv_2302_10162

open OMA.S_arxiv_2302_10162

namespace BKSExample

/-- Coefficients in the basis 1, t, t², with t³ = t - 1 over the field of order 3. -/
private structure F27 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq, Fintype

private instance : Zero F27 := ⟨⟨0, 0, 0⟩⟩
private instance : One F27 := ⟨⟨1, 0, 0⟩⟩
private instance : Neg F27 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
private instance : Add F27 := ⟨fun x y => ⟨x.a+y.a, x.b+y.b, x.c+y.c⟩⟩

private instance : Mul F27 := ⟨fun x y =>
  ⟨x.a*y.a - x.b*y.c - x.c*y.b,
   x.a*y.b + x.b*y.a + x.b*y.c + x.c*y.b - x.c*y.c,
   x.a*y.c + x.b*y.b + x.c*y.a + x.c*y.c⟩⟩

private def positivePower (x : F27) : ℕ → F27
  | 0 => 1
  | n+1 => x * positivePower x n

private instance : Inv F27 := ⟨fun x => positivePower x 25⟩

private theorem eq_of_coords {x y : F27}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  congr

private theorem add_a (u v : F27) : (u+v).a = u.a+v.a := rfl
private theorem add_b (u v : F27) : (u+v).b = u.b+v.b := rfl
private theorem add_c (u v : F27) : (u+v).c = u.c+v.c := rfl

private theorem mul_a (u v : F27) :
    (u*v).a = u.a*v.a - u.b*v.c - u.c*v.b := rfl
private theorem mul_b (u v : F27) :
    (u*v).b = u.a*v.b + u.b*v.a + u.b*v.c + u.c*v.b - u.c*v.c := rfl
private theorem mul_c (u v : F27) :
    (u*v).c = u.a*v.c + u.b*v.b + u.c*v.a + u.c*v.c := rfl

private theorem neg_a (u : F27) : (-u).a = -u.a := rfl
private theorem neg_b (u : F27) : (-u).b = -u.b := rfl
private theorem neg_c (u : F27) : (-u).c = -u.c := rfl

private theorem zero_coords : (0 : F27).a = 0 ∧ (0 : F27).b = 0 ∧ (0 : F27).c = 0 :=
  ⟨rfl, rfl, rfl⟩

private theorem one_coords : (1 : F27).a = 1 ∧ (1 : F27).b = 0 ∧ (1 : F27).c = 0 :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private noncomputable instance : Field F27 :=
  Field.ofMinimalAxioms F27
    (by intros; apply eq_of_coords <;> simp only [add_a, add_b, add_c, add_assoc])
    (by intros; apply eq_of_coords <;>
      simp only [add_a, add_b, add_c, zero_coords.1, zero_coords.2.1, zero_coords.2.2, zero_add])
    (by intros; apply eq_of_coords <;>
      simp only [add_a, add_b, add_c, neg_a, neg_b, neg_c, neg_add_cancel,
        zero_coords.1, zero_coords.2.1, zero_coords.2.2])
    (by intros; apply eq_of_coords <;> simp only [mul_a, mul_b, mul_c] <;> ring)
    (by intros; apply eq_of_coords <;> simp only [mul_a, mul_b, mul_c] <;> ring)
    (by intros; apply eq_of_coords <;>
      simp only [mul_a, mul_b, mul_c, one_coords.1, one_coords.2.1, one_coords.2.2] <;> ring)
    (by decide +kernel)
    (by decide +kernel)
    (by intros; apply eq_of_coords <;> simp only [mul_a, mul_b, mul_c, add_a, add_b, add_c] <;> ring)
    ⟨0, 1, by decide⟩

private def x : F27 := ⟨0, 1, 0⟩
private def y : F27 := ⟨0, 1, 1⟩

private noncomputable def augmented (P : Point F27) : Bool :=
  bks 3 P || inBase 3 P

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem no_sloped_secant :
    ∀ m : F27, intersection augmented (.slope m (y - m*x)) ≠ 4 := by decide +kernel

private theorem no_vertical_secant : intersection augmented (.vertical x) ≠ 4 := by
  decide +kernel

theorem refute : ¬ (type_of% @OMA.S_arxiv_2302_10162.main) := by
  intro h
  have h3 : IsPrimePow 3 := (by decide : Nat.Prime 3).isPrimePow
  have hOdd : Odd (3 : ℕ) := by decide
  have hCard : Fintype.card F27 = 3^3 := by decide
  have hArc := (h.2.1 3 h3 hOdd F27 hCard).2
  obtain ⟨l, hl, hIntersection⟩ := hArc.2.2 (.affine x y) (by decide +kernel)
  cases l with
  | slope m b =>
    change y = m*x+b at hl
    have hb : b = y - m*x := by rw [hl]; ring
    subst b
    exact no_sloped_secant m hIntersection
  | vertical a =>
    change x = a at hl
    subst a
    exact no_vertical_secant hIntersection
  | infinity => exact hl

end BKSExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_10162.main) := BKSExample.refute
