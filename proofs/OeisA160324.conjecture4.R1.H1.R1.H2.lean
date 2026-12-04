import OMAReductions.R_OeisA160324_conjecture4_R1_H1_R1

/-!
Explicit similitudes of the quadratic form with diagonal 24, 1, 3.
Cone coverage is certified by a sound integer elimination procedure.
License: Apache-2.0.
-/

namespace DilationFortyNine

private structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ

private def aval (m : Mat) (x u v : ℤ) : ℤ :=
  m.a * x + m.b * u + m.c * v

private def bval (m : Mat) (x u v : ℤ) : ℤ :=
  m.d * x + m.e * u + m.f * v

private def cval (m : Mat) (x u v : ℤ) : ℤ :=
  m.g * x + m.h * u + m.i * v

private def table (r s t : ℤ) : List Mat :=
  match r, s, t with
  | 0, 0, 0 => [
      ⟨30, 3, (-9), 72, 24, 54, (-72), 18, (-12)⟩,
      ⟨30, 6, 0, (-72), 15, 63, 72, (-15), 21⟩,
      ⟨34, (-5), (-1), 72, 24, (-54), (-56), (-14), (-28)⟩,
      ⟨34, (-2), 8, (-72), (-39), 9, 56, (-7), (-35)⟩,
      ⟨14, (-7), 7, 120, (-9), (-57), 88, 13, 17⟩,
      ⟨14, (-7), 7, (-168), 0, 42, (-56), (-14), (-28)⟩]
  | 0, 0, 1 => [
      ⟨42, 0, 0, 0, 6, (-72), 0, 24, 6⟩,
      ⟨42, 0, 0, 0, (-21), 63, 0, 21, 21⟩,
      ⟨14, 0, (-14), 72, (-39), 9, (-104), (-9), (-13)⟩,
      ⟨42, 0, 0, 0, (-39), (-27), 0, 9, (-39)⟩,
      ⟨14, 3, (-13), 0, (-39), (-27), 112, (-3), 13⟩,
      ⟨30, 6, 0, (-72), 15, 63, (-72), 15, (-21)⟩,
      ⟨14, 0, (-14), 0, 42, 0, 112, 0, 14⟩]
  | 0, 0, 2 => [
      ⟨14, 7, 7, 0, (-21), 63, (-112), 7, 7⟩,
      ⟨14, 7, 7, 168, 0, (-42), 56, (-14), 28⟩,
      ⟨30, 3, 9, 72, 24, (-54), (-72), 18, 12⟩,
      ⟨14, 5, 11, 168, (-24), 6, (-56), (-14), 28⟩,
      ⟨30, (-3), 9, 144, 15, (-45), 0, (-21), (-21)⟩,
      ⟨14, (-7), (-7), (-192), (-15), (-3), (-16), 11, (-37)⟩,
      ⟨10, (-2), (-14), (-48), 39, (-21), 112, 7, 7⟩]
  | 0, 0, 3 => [
      ⟨34, 5, 1, (-48), 9, 69, 64, (-19), 13⟩,
      ⟨30, 3, (-9), 72, 24, 54, (-72), 18, (-12)⟩,
      ⟨14, (-7), 7, 120, (-9), (-57), (-88), (-13), (-17)⟩,
      ⟨14, 7, (-7), 120, (-24), (-42), 88, 2, 28⟩,
      ⟨14, (-7), 7, (-120), (-24), (-42), (-88), 2, 28⟩,
      ⟨10, (-8), (-4), 144, 15, (-45), (-80), 1, (-31)⟩,
      ⟨14, (-8), 2, 0, 6, 72, 112, 8, (-2)⟩]
  | 0, 0, 4 => [
      ⟨14, 0, (-14), 0, 42, 0, 112, 0, 14⟩,
      ⟨14, (-3), (-13), (-168), 15, (-33), 56, 21, (-7)⟩,
      ⟨14, 0, 14, (-72), (-39), 9, (-104), 9, 13⟩,
      ⟨14, 0, 14, 192, 6, (-24), 16, (-24), (-2)⟩,
      ⟨30, (-6), 0, (-144), (-30), 0, 0, 0, (-42)⟩,
      ⟨30, 3, 9, 72, (-39), 9, (-72), (-3), 33⟩,
      ⟨14, 0, 14, (-192), 6, 24, 16, 24, (-2)⟩]
  | 0, 0, 5 => [
      ⟨34, 2, 8, (-120), 9, 57, (-8), 23, (-13)⟩,
      ⟨42, 0, 0, 0, 42, 0, 0, 0, (-42)⟩,
      ⟨14, (-7), (-7), 0, (-21), 63, (-112), (-7), (-7)⟩,
      ⟨10, 8, (-4), 192, (-6), 24, (-32), 8, 38⟩,
      ⟨14, 7, 7, 168, 0, (-42), 56, (-14), 28⟩,
      ⟨42, 0, 0, 0, (-39), (-27), 0, 9, (-39)⟩,
      ⟨14, (-7), (-7), (-192), (-15), (-3), 16, (-11), 37⟩]
  | 0, 1, 0 => [
      ⟨42, 0, 0, 0, (-39), 27, 0, (-9), (-39)⟩,
      ⟨42, 0, 0, 0, 6, (-72), 0, 24, 6⟩,
      ⟨42, 0, 0, 0, 6, 72, 0, (-24), 6⟩,
      ⟨30, (-3), (-9), (-72), 24, (-54), (-72), (-18), (-12)⟩,
      ⟨30, 3, 9, 72, 24, (-54), 72, (-18), (-12)⟩,
      ⟨14, 8, (-2), 0, 6, 72, (-112), 8, (-2)⟩,
      ⟨14, 7, (-7), (-72), 24, 54, 104, (-2), 20⟩]
  | 0, 1, 1 => [
      ⟨14, 0, 14, (-168), (-21), 21, 56, (-21), (-7)⟩,
      ⟨14, 0, (-14), 0, 42, 0, 112, 0, 14⟩,
      ⟨30, (-3), (-9), (-72), 24, (-54), (-72), (-18), (-12)⟩,
      ⟨14, 0, 14, 192, 6, (-24), 16, (-24), (-2)⟩,
      ⟨14, 0, (-14), 120, 33, 15, (-88), 15, (-11)⟩,
      ⟨34, 3, 7, (-120), 24, 42, (-8), (-18), 28⟩]
  | 0, 1, 2 => [
      ⟨30, 6, 0, (-72), 15, (-63), 72, (-15), (-21)⟩,
      ⟨34, 5, (-1), (-48), 9, (-69), (-64), 19, 13⟩,
      ⟨14, (-7), (-7), 168, 21, (-21), 56, (-7), 35⟩,
      ⟨14, 7, 7, 120, (-24), 42, (-88), (-2), 28⟩,
      ⟨14, 7, 7, (-168), 21, (-21), (-56), (-7), 35⟩,
      ⟨10, 2, 14, 144, (-30), 0, (-80), (-16), 14⟩,
      ⟨34, 5, (-1), (-72), 24, 54, (-56), 14, (-28)⟩]
  | 0, 1, 3 => [
      ⟨14, 7, (-7), 168, 0, 42, (-56), 14, 28⟩,
      ⟨14, (-7), 7, 0, (-21), (-63), (-112), (-7), 7⟩,
      ⟨30, (-6), 0, 72, 15, (-63), 72, 15, 21⟩,
      ⟨34, 5, 1, 120, (-33), (-15), 8, (-5), 41⟩,
      ⟨14, 7, (-7), (-192), 9, (-21), (-16), 13, 35⟩,
      ⟨14, (-7), 7, (-120), (-24), (-42), 88, (-2), (-28)⟩]
  | 0, 1, 4 => [
      ⟨14, 0, 14, (-192), 6, 24, 16, 24, (-2)⟩,
      ⟨42, 0, 0, 0, (-21), (-63), 0, (-21), 21⟩,
      ⟨10, (-6), (-10), 192, 15, (-3), (-32), 15, (-31)⟩,
      ⟨30, (-3), 9, (-72), 24, 54, (-72), (-18), 12⟩,
      ⟨14, 0, (-14), 168, (-21), 21, 56, 21, 7⟩,
      ⟨42, 0, 0, 0, 6, 72, 0, (-24), 6⟩,
      ⟨30, (-3), (-9), (-72), 24, (-54), (-72), (-18), (-12)⟩]
  | 0, 1, 5 => [
      ⟨14, (-7), (-7), (-168), 0, (-42), 56, 14, (-28)⟩,
      ⟨30, (-3), (-9), 144, 15, 45, 0, 21, (-21)⟩,
      ⟨10, 2, 14, 144, (-30), 0, (-80), (-16), 14⟩,
      ⟨30, (-3), 9, (-72), 24, 54, (-72), (-18), 12⟩,
      ⟨34, 2, 8, 72, (-39), (-9), 56, 7, (-35)⟩,
      ⟨30, 3, (-9), 72, 24, 54, 72, (-18), 12⟩,
      ⟨14, 8, 2, (-168), 9, 39, (-56), 7, (-35)⟩,
      ⟨14, 7, 7, 120, (-24), 42, (-88), (-2), 28⟩]
  | 1, 0, 0 => [
      ⟨10, (-6), 10, 192, 15, 3, (-32), 15, 31⟩,
      ⟨14, 7, 7, (-192), 9, 21, 16, (-13), 35⟩,
      ⟨14, (-8), (-2), 0, 6, (-72), (-112), (-8), (-2)⟩,
      ⟨14, 7, 7, 120, (-24), 42, 88, 2, (-28)⟩,
      ⟨14, (-3), (-13), (-168), 15, (-33), 56, 21, (-7)⟩,
      ⟨14, 7, 7, (-72), 24, (-54), (-104), 2, 20⟩,
      ⟨10, 2, 14, 144, (-30), 0, (-80), (-16), 14⟩,
      ⟨14, 7, 7, 192, (-15), (-3), 16, 11, (-37)⟩]
  | 1, 0, 1 => [
      ⟨14, 5, 11, (-168), (-9), 39, (-56), 19, (-17)⟩,
      ⟨14, (-7), (-7), 72, 24, (-54), 104, 2, 20⟩,
      ⟨10, (-8), (-4), 144, 15, (-45), (-80), 1, (-31)⟩,
      ⟨42, 0, 0, 0, 33, 45, 0, (-15), 33⟩,
      ⟨34, (-5), 1, (-120), (-33), 15, (-8), (-5), (-41)⟩,
      ⟨10, (-2), 14, 192, (-9), (-21), (-32), (-23), (-7)⟩,
      ⟨42, 0, 0, 0, 6, 72, 0, (-24), 6⟩]
  | 1, 0, 2 => [
      ⟨14, (-5), 11, 0, 33, 45, (-112), (-5), 11⟩,
      ⟨14, 3, 13, 168, 15, (-33), (-56), 21, (-7)⟩,
      ⟨14, (-8), 2, 0, 6, 72, 112, 8, (-2)⟩,
      ⟨42, 0, 0, 0, (-21), 63, 0, (-21), (-21)⟩,
      ⟨30, (-6), 0, (-144), (-30), 0, 0, 0, (-42)⟩,
      ⟨30, 6, 0, 144, (-30), 0, 0, 0, (-42)⟩]
  | 1, 0, 3 => [
      ⟨10, 2, 14, 48, 39, (-21), 112, (-7), (-7)⟩,
      ⟨14, 0, 14, 120, 33, (-15), (-88), 15, 11⟩,
      ⟨30, (-3), (-9), (-72), (-39), 9, (-72), 3, (-33)⟩,
      ⟨14, 7, 7, 0, (-21), 63, 112, (-7), (-7)⟩,
      ⟨10, 6, 10, 48, (-30), 48, (-112), 0, 14⟩,
      ⟨14, 0, 14, 0, 42, 0, (-112), 0, 14⟩,
      ⟨42, 0, 0, 0, (-39), (-27), 0, 9, (-39)⟩]
  | 1, 0, 4 => [
      ⟨14, 8, (-2), 0, 6, 72, (-112), 8, (-2)⟩,
      ⟨14, (-7), (-7), (-192), (-15), (-3), (-16), 11, (-37)⟩,
      ⟨14, 5, (-11), 0, 33, 45, 112, (-5), 11⟩,
      ⟨42, 0, 0, 0, 42, 0, 0, 0, (-42)⟩,
      ⟨42, 0, 0, 0, (-21), 63, 0, (-21), (-21)⟩,
      ⟨30, (-3), 9, 144, 15, (-45), 0, (-21), (-21)⟩]
  | 1, 0, 5 => [
      ⟨10, (-6), (-10), (-144), 15, (-45), (-80), (-15), 17⟩,
      ⟨14, 7, (-7), (-168), 21, 21, 56, 7, 35⟩,
      ⟨14, 7, (-7), (-120), (-9), (-57), 88, (-13), (-17)⟩,
      ⟨14, 7, (-7), 120, (-24), (-42), 88, 2, 28⟩,
      ⟨30, 3, 9, 72, 24, (-54), (-72), 18, 12⟩,
      ⟨34, 5, 1, (-48), 9, 69, 64, (-19), 13⟩]
  | 1, 1, 0 => [
      ⟨14, (-5), (-11), 0, 33, (-45), (-112), (-5), (-11)⟩,
      ⟨42, 0, 0, 0, (-21), (-63), 0, (-21), 21⟩,
      ⟨14, 3, (-13), 168, 15, 33, (-56), 21, 7⟩,
      ⟨34, 3, 7, (-120), 24, 42, (-8), (-18), 28⟩,
      ⟨14, (-3), (-13), 168, 24, 6, 56, (-18), 20⟩,
      ⟨14, 7, 7, (-72), 24, (-54), 104, (-2), (-20)⟩,
      ⟨10, 2, 14, 144, (-30), 0, (-80), (-16), 14⟩]
  | 1, 1, 1 => [
      ⟨14, (-7), 7, 0, (-21), (-63), (-112), (-7), 7⟩,
      ⟨10, (-2), (-14), 192, (-9), 21, (-32), (-23), 7⟩,
      ⟨14, 8, (-2), 0, 6, 72, (-112), 8, (-2)⟩,
      ⟨30, 3, 9, 72, 24, (-54), 72, (-18), (-12)⟩,
      ⟨14, (-7), 7, 192, 9, (-21), 16, 13, 35⟩,
      ⟨42, 0, 0, 0, 42, 0, 0, 0, (-42)⟩,
      ⟨10, (-8), 4, 144, 15, 45, (-80), 1, 31⟩]
  | 1, 1, 2 => [
      ⟨42, 0, 0, 0, 6, 72, 0, (-24), 6⟩,
      ⟨14, 3, 13, (-168), 24, 6, (-56), (-18), 20⟩,
      ⟨14, 0, (-14), 0, 42, 0, 112, 0, 14⟩,
      ⟨14, 7, (-7), 120, (-24), (-42), (-88), (-2), (-28)⟩,
      ⟨42, 0, 0, 0, 33, (-45), 0, 15, 33⟩,
      ⟨10, 6, (-10), 48, (-30), (-48), 112, 0, 14⟩,
      ⟨14, 7, (-7), 0, (-21), (-63), (-112), 7, (-7)⟩]
  | 1, 1, 3 => [
      ⟨10, 6, 10, (-192), 15, (-3), (-32), (-15), 31⟩,
      ⟨10, 2, 14, 144, (-30), 0, (-80), (-16), 14⟩,
      ⟨14, 0, 14, (-120), 33, 15, 88, 15, (-11)⟩,
      ⟨14, (-3), (-13), 168, 24, 6, 56, (-18), 20⟩,
      ⟨14, (-5), (-11), (-168), (-24), 6, (-56), 14, (-28)⟩,
      ⟨30, 3, 9, 72, 24, (-54), 72, (-18), (-12)⟩,
      ⟨10, 8, (-4), (-144), 15, 45, 80, 1, 31⟩]
  | 1, 1, 4 => [
      ⟨10, (-2), 14, (-144), (-30), 0, (-80), 16, 14⟩,
      ⟨14, (-7), (-7), (-168), 0, (-42), 56, 14, (-28)⟩,
      ⟨14, (-7), (-7), (-120), (-24), 42, 88, (-2), 28⟩,
      ⟨14, (-7), (-7), 120, (-9), 57, 88, 13, (-17)⟩,
      ⟨30, 3, (-9), 72, (-39), (-9), (-72), (-3), (-33)⟩,
      ⟨34, (-2), (-8), (-48), 30, (-48), 64, 16, 22⟩]
  | 1, 1, 5 => [
      ⟨10, 2, (-14), 144, (-30), 0, 80, 16, 14⟩,
      ⟨14, 0, (-14), 168, (-21), 21, (-56), (-21), (-7)⟩,
      ⟨14, 0, (-14), 120, 33, 15, (-88), 15, (-11)⟩,
      ⟨14, 3, 13, (-168), 24, 6, (-56), (-18), 20⟩,
      ⟨30, (-3), (-9), (-72), 24, (-54), (-72), (-18), (-12)⟩,
      ⟨14, 0, (-14), 0, 42, 0, 112, 0, 14⟩,
      ⟨14, 7, (-7), 120, (-24), (-42), (-88), (-2), (-28)⟩]
  | _, _, _ => []

private def rowGood
    (a b c q e r s t : ℤ) : Prop :=
  (q ∣ a*r + b*(6*s-1) + c*(4*t-1) + e) ∧
  (q ∣ 3*a) ∧
  (q ∣ 12*b+12*c) ∧
  (q ∣ 24*c)

private def normGood (m : Mat) : Prop :=
  24*m.a^2 + m.d^2 + 3*m.g^2 = 1764*24 ∧
  24*m.b^2 + m.e^2 + 3*m.h^2 = 1764 ∧
  24*m.c^2 + m.f^2 + 3*m.i^2 = 1764*3 ∧
  24*m.a*m.b + m.d*m.e + 3*m.g*m.h = 0 ∧
  24*m.a*m.c + m.d*m.f + 3*m.g*m.i = 0 ∧
  24*m.b*m.c + m.e*m.f + 3*m.h*m.i = 0

private def matrixGood
    (r s t : ℤ) (m : Mat) : Prop :=
  normGood m ∧
  rowGood m.a m.b m.c 6 0 r s t ∧
  rowGood m.d m.e m.f 36 6 r s t ∧
  rowGood m.g m.h m.i 24 6 r s t

private def allGood
    (r s t : ℤ) : List Mat → Prop
  | [] => True
  | m :: ms => matrixGood r s t m ∧ allGood r s t ms

private def covers
    (x u v : ℤ) : List Mat → Prop
  | [] => False
  | m :: ms =>
      (0 ≤ bval m x u v ∧ 0 ≤ cval m x u v) ∨
      covers x u v ms

private def target (x y z : ℤ) : Prop :=
  ∃ X Y Z : ℕ,
    24*(X : ℤ)^2 +
      (6*(Y : ℤ)-1)^2 +
      3*(4*(Z : ℤ)-1)^2 =
    49*(24*x^2+(6*y-1)^2+3*(4*z-1)^2)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem tableGood
    (r s t : ℤ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 5) :
    allGood r s t (table r s t) := by
  interval_cases r <;>
    interval_cases s <;>
    interval_cases t <;>
    simp only [table, allGood, matrixGood,
      normGood, rowGood] <;>
    (repeat' apply And.intro) <;>
    first
    | exact True.intro
    | decide

/-
A row represents a homogeneous linear form.
A list of rows is interpreted as simultaneous strict negativity.
Elimination retains zero-leading rows and takes positive linear
combinations of rows with opposite leading signs.
-/

private structure Row where
  a : ℤ
  b : ℤ
  c : ℤ

private def rowEval (r : Row) (x u v : ℤ) : ℤ :=
  r.a*x + r.b*u + r.c*v

private def rowB (m : Mat) : Row :=
  ⟨m.d, m.e, m.f⟩

private def rowC (m : Mat) : Row :=
  ⟨m.g, m.h, m.i⟩

private def rot (r : Row) : Row :=
  ⟨r.b, r.c, r.a⟩

private def combine (p q : Row) : Row :=
  ⟨p.a*q.b-q.a*p.b,
    p.a*q.c-q.a*p.c,
    0⟩

private def elim (rs : List Row) : List Row :=
  ((rs.filter fun r => decide (r.a = 0)).map rot) ++
    ((rs.filter fun r => decide (0 < r.a)).flatMap
      fun p =>
        (rs.filter fun r => decide (r.a < 0)).map
          (fun q => combine p q))

private theorem rotEval
    (r : Row) (x u v : ℤ) :
    rowEval (rot r) u v x = rowEval r x u v := by
  unfold rowEval rot
  ring

private theorem combineEval
    (p q : Row) (x u v : ℤ) :
    rowEval (combine p q) u v x =
      (-q.a) * rowEval p x u v +
        p.a * rowEval q x u v := by
  unfold rowEval combine
  ring

/--
Every generated inequality is a consequence of the original
strict inequalities. No completeness property is needed.
-/
private theorem elimNeg
    (rs : List Row) (x u v : ℤ)
    (hneg : ∀ r ∈ rs, rowEval r x u v < 0) :
    ∀ r ∈ elim rs, rowEval r u v x < 0 := by
  intro r hr
  unfold elim at hr
  rcases List.mem_append.mp hr with hz | hpq
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    have hp' : p ∈ rs := (List.mem_filter.mp hp).1
    rw [rotEval]
    exact hneg p hp'
  · obtain ⟨p, hp, hmap⟩ := List.mem_flatMap.mp hpq
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmap
    have hp' : p ∈ rs := (List.mem_filter.mp hp).1
    have hq' : q ∈ rs := (List.mem_filter.mp hq).1
    have hp0 : 0 < p.a :=
      of_decide_eq_true (List.mem_filter.mp hp).2
    have hq0 : q.a < 0 :=
      of_decide_eq_true (List.mem_filter.mp hq).2
    have hnq : 0 < -q.a := by omega
    have h1 : (-q.a) * rowEval p x u v < 0 :=
      mul_neg_of_pos_of_neg hnq (hneg p hp')
    have h2 : p.a * rowEval q x u v < 0 :=
      mul_neg_of_pos_of_neg hp0 (hneg q hq')
    rw [combineEval]
    exact add_neg h1 h2

private def posAxis (r : Row) : Bool :=
  decide (0 ≤ r.a ∧ r.b = 0 ∧ r.c = 0)

private def negAxis (r : Row) : Bool :=
  decide (r.a ≤ 0 ∧ r.b = 0 ∧ r.c = 0)

/--
After two eliminations, two axis rows with opposite weak signs
exclude every possible value of the remaining coordinate.
-/
private def badCert (rs : List Row) : Bool :=
  let qs := elim (elim rs)
  qs.any posAxis && qs.any negAxis

private theorem badCertSound
    (rs : List Row) (x u v : ℤ)
    (hneg : ∀ r ∈ rs, rowEval r x u v < 0)
    (hcheck : badCert rs = true) : False := by
  have h1 :
      ∀ r ∈ elim rs, rowEval r u v x < 0 :=
    elimNeg rs x u v hneg
  have h2 :
      ∀ r ∈ elim (elim rs), rowEval r v x u < 0 :=
    elimNeg (elim rs) u v x h1
  have hh :
      (elim (elim rs)).any posAxis = true ∧
      (elim (elim rs)).any negAxis = true := by
    simpa only [badCert, Bool.and_eq_true] using hcheck
  obtain ⟨p, hp, hpp⟩ := List.any_eq_true.mp hh.1
  obtain ⟨q, hq, hqq⟩ := List.any_eq_true.mp hh.2
  have hpp' : 0 ≤ p.a ∧ p.b = 0 ∧ p.c = 0 := by
    unfold posAxis at hpp
    exact of_decide_eq_true hpp
  have hqq' : q.a ≤ 0 ∧ q.b = 0 ∧ q.c = 0 := by
    unfold negAxis at hqq
    exact of_decide_eq_true hqq
  rcases hpp' with ⟨hpa, hpb, hpc⟩
  rcases hqq' with ⟨hqa, hqb, hqc⟩
  by_cases hv : 0 ≤ v
  · have hp0 : 0 ≤ rowEval p v x u := by
      simpa only [rowEval, hpb, hpc, zero_mul, add_zero]
        using (mul_nonneg hpa hv)
    exact (not_lt_of_ge hp0) (h2 p hp)
  · have hv' : v ≤ 0 := by omega
    have hq0 : 0 ≤ rowEval q v x u := by
      simpa only [rowEval, hqb, hqc, zero_mul, add_zero]
        using (mul_nonneg_of_nonpos_of_nonpos hqa hv')
    exact (not_lt_of_ge hq0) (h2 q hq)

/--
A failed cone contributes either its negative second row or its
negative third row. Recursion checks every such choice.
-/
private def coverCheck : List Mat → List Row → Bool
  | [], rs => badCert rs
  | m :: ms, rs =>
      coverCheck ms (rowB m :: rs) &&
      coverCheck ms (rowC m :: rs)

private theorem coverCheckSound
    (x u v : ℤ) (ms : List Mat) (rs : List Row)
    (hneg : ∀ r ∈ rs, rowEval r x u v < 0)
    (hcheck : coverCheck ms rs = true) :
    covers x u v ms := by
  induction ms generalizing rs with
  | nil =>
      change False
      change badCert rs = true at hcheck
      exact badCertSound rs x u v hneg hcheck
  | cons m ms ih =>
      have hh :
          coverCheck ms (rowB m :: rs) = true ∧
          coverCheck ms (rowC m :: rs) = true := by
        simpa only [coverCheck, Bool.and_eq_true] using hcheck
      change
        (0 ≤ bval m x u v ∧ 0 ≤ cval m x u v) ∨
          covers x u v ms
      by_cases hb : 0 ≤ bval m x u v
      · by_cases hc : 0 ≤ cval m x u v
        · exact Or.inl ⟨hb, hc⟩
        · refine Or.inr (ih (rowC m :: rs) ?_ hh.2)
          intro r hr
          rcases List.mem_cons.mp hr with he | he
          · subst r
            change cval m x u v < 0
            exact lt_of_not_ge hc
          · exact hneg r he
      · refine Or.inr (ih (rowB m :: rs) ?_ hh.1)
        intro r hr
        rcases List.mem_cons.mp hr with he | he
        · subst r
          change bval m x u v < 0
          exact lt_of_not_ge hb
        · exact hneg r he

/-
Only closed Boolean certificates are evaluated here.
There is no case split on the unbounded integer variables.
-/
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
private theorem tableCheck
    (r s t : ℤ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 5) :
    coverCheck (table r s t) [] = true := by
  interval_cases r <;>
    interval_cases s <;>
    interval_cases t <;>
    decide

private theorem tableCover
    (r s t x u v : ℤ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 5) :
    covers x u v (table r s t) := by
  refine coverCheckSound x u v (table r s t) [] ?_ ?_
  · intro r hr
    simp at hr
  · exact tableCheck r s t hr0 hr1 hs0 hs1 ht0 ht1

private theorem rowDiv
    (a b c q e r s t x y z k l n : ℤ)
    (hx : x = r+3*k)
    (hy : y = s+2*l)
    (hz : z = t+3*l+6*n)
    (hg : rowGood a b c q e r s t) :
    q ∣ a*x+b*(6*y-1)+c*(4*z-1)+e := by
  unfold rowGood at hg
  rcases hg with ⟨h0, h1, h2, h3⟩
  obtain ⟨p0, hp0⟩ := h0
  obtain ⟨p1, hp1⟩ := h1
  obtain ⟨p2, hp2⟩ := h2
  obtain ⟨p3, hp3⟩ := h3
  refine ⟨p0+p1*k+p2*l+p3*n, ?_⟩
  calc
    a*x+b*(6*y-1)+c*(4*z-1)+e =
        (a*r+b*(6*s-1)+c*(4*t-1)+e) +
        (3*a)*k + (12*b+12*c)*l + (24*c)*n := by
          rw [hx, hy, hz]
          ring
    _ = _ := by
      rw [hp0, hp1, hp2, hp3]
      ring

private theorem normEq
    (m : Mat) (x u v : ℤ)
    (hg : normGood m) :
    24*(aval m x u v)^2 +
      (bval m x u v)^2 +
      3*(cval m x u v)^2 =
    1764*(24*x^2+u^2+3*v^2) := by
  unfold normGood at hg
  rcases hg with ⟨h1, h2, h3, h4, h5, h6⟩
  unfold aval bval cval
  linear_combination
    x^2*h1 + u^2*h2 + v^2*h3 +
    2*x*u*h4 + 2*x*v*h5 + 2*u*v*h6

private theorem finish
    (x y z A B C : ℤ)
    (ha : 6 ∣ A)
    (hb : 36 ∣ B+6)
    (hc : 24 ∣ C+6)
    (hb0 : 0 ≤ B)
    (hc0 : 0 ≤ C)
    (hn : 24*A^2+B^2+3*C^2 =
      1764*(24*x^2+(6*y-1)^2+3*(4*z-1)^2)) :
    target x y z := by
  unfold target
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  have hbpos : 0 ≤ b := by omega
  have hcpos : 0 ≤ c := by omega
  have hB : B = 6*(6*b-1) := by omega
  have hC : C = 6*(4*c-1) := by omega
  have hX : (a.natAbs : ℤ)^2 = a^2 := by
    simpa only [pow_two] using Int.natAbs_mul_self' a
  refine ⟨a.natAbs, b.toNat, c.toNat, ?_⟩
  rw [hX, Int.toNat_of_nonneg hbpos,
    Int.toNat_of_nonneg hcpos]
  rw [ha, hB, hC] at hn
  nlinarith only [hn]

private theorem useMat
    (r s t x y z k l n : ℤ)
    (m : Mat)
    (hx : x = r+3*k)
    (hy : y = s+2*l)
    (hz : z = t+3*l+6*n)
    (hg : matrixGood r s t m)
    (hb : 0 ≤ bval m x (6*y-1) (4*z-1))
    (hc : 0 ≤ cval m x (6*y-1) (4*z-1)) :
    target x y z := by
  unfold matrixGood at hg
  rcases hg with ⟨hN, hA, hB, hC⟩
  refine finish x y z
    (aval m x (6*y-1) (4*z-1))
    (bval m x (6*y-1) (4*z-1))
    (cval m x (6*y-1) (4*z-1))
    ?_ ?_ ?_ hb hc ?_
  · simpa only [aval, add_zero] using
      rowDiv m.a m.b m.c 6 0 r s t
        x y z k l n hx hy hz hA
  · exact rowDiv m.d m.e m.f 36 6 r s t
      x y z k l n hx hy hz hB
  · exact rowDiv m.g m.h m.i 24 6 r s t
      x y z k l n hx hy hz hC
  · exact normEq m x (6*y-1) (4*z-1) hN

private theorem useList
    (r s t x y z k l n : ℤ)
    (hx : x = r+3*k)
    (hy : y = s+2*l)
    (hz : z = t+3*l+6*n)
    (ms : List Mat) :
    allGood r s t ms →
    covers x (6*y-1) (4*z-1) ms →
    target x y z := by
  induction ms with
  | nil =>
      intro hg hc
      change False at hc
      exact False.elim hc
  | cons m ms ih =>
      intro hg hc
      change matrixGood r s t m ∧
        allGood r s t ms at hg
      change
        (0 ≤ bval m x (6*y-1) (4*z-1) ∧
         0 ≤ cval m x (6*y-1) (4*z-1)) ∨
        covers x (6*y-1) (4*z-1) ms at hc
      rcases hc with h | h
      · exact useMat r s t x y z k l n
          m hx hy hz hg.1 h.1 h.2
      · exact ih hg.2 h

private theorem normalizedX
    (x y z : ℤ)
    (hr : x % 3 ≤ 1) :
    target x y z := by
  let r : ℤ := x % 3
  let s : ℤ := y % 2
  let t : ℤ := (z-3*(y/2)) % 6
  let k : ℤ := x / 3
  let l : ℤ := y / 2
  let n : ℤ := (z-3*l) / 6
  have hr0 : 0 ≤ r := by
    dsimp [r]
    omega
  have hr1 : r ≤ 1 := hr
  have hs0 : 0 ≤ s := by
    dsimp [s]
    omega
  have hs1 : s ≤ 1 := by
    dsimp [s]
    omega
  have ht0 : 0 ≤ t := by
    dsimp [t]
    omega
  have ht1 : t ≤ 5 := by
    dsimp [t]
    omega
  have hx : x = r+3*k := by
    dsimp [r, k]
    omega
  have hy : y = s+2*l := by
    dsimp [s, l]
    omega
  have hz : z = t+3*l+6*n := by
    dsimp [t, l, n]
    omega
  exact useList r s t x y z k l n
    hx hy hz (table r s t)
    (tableGood r s t hr0 hr1 hs0 hs1 ht0 ht1)
    (tableCover r s t x (6*y-1) (4*z-1)
      hr0 hr1 hs0 hs1 ht0 ht1)

theorem dilation :
    OMA.R_OeisA160324_conjecture4_R1_H1_R1.H2 := by
  intro x y z
  change target x y z
  by_cases hx : x % 3 ≤ 1
  · exact normalizedX x y z hx
  · have hn : (-x) % 3 ≤ 1 := by omega
    have h := normalizedX (-x) y z hn
    unfold target at h ⊢
    obtain ⟨X, Y, Z, h⟩ := h
    refine ⟨X, Y, Z, ?_⟩
    calc
      _ = 49*(24*(-x)^2+(6*y-1)^2+
        3*(4*z-1)^2) := h
      _ = _ := by ring

end DilationFortyNine

theorem OMA.solution : OMA.R_OeisA160324_conjecture4_R1_H1_R1.H2 := by
  exact DilationFortyNine.dilation
