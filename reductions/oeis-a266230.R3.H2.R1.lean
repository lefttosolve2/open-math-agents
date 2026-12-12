import OMAReductions.R_oeis_a266230_R3

-- Reduction oeis-a266230.R3.H2.R1 of step oeis-a266230.R3.H2
-- Credit: @vovakirdan

/-!
Twenty-five two-sided progressions for Sun's A266230, and an infinite
family of one-sided progressions. The starting point is the polynomial
approach in R3 and the proof by @MBimrose. Here the coefficients of two
quadratics and one cubic are searched by matching powers of the parameter
from degree six down to degree two, beginning with a³ + b³ = c².
After eliminating the cubic's lower coefficients, the degree-two constraint
is quadratic in the second constant term. All resulting identities and
the finite exceptions are certified below.

For instance the four residues 369, 999, 1179 and 1809 modulo 1890 work
for every integer of either sign. Every certificate checks positivity
on both tails after translating the origin. A separate finite calculation
covers the gap, including cases where a polynomial base could vanish.

For the remaining sixth-power-free inputs, s and v stand for the sum and
absolute difference of the two cube bases. We separate positive and negative
inputs in the resulting quadratic norm problem.
-/

namespace OMA.R_oeis_a266230_R3_H2_R1

lemma quad_pos (a b c R : ℤ)
    (coef : 0 < a ∧ 0 ≤ 2*a*R+b ∧ 0 < a*R^2+b*R+c)
    (t : ℤ) (ht : R ≤ t) : 0 < a*t^2+b*t+c := by
  obtain ⟨ha,hb,hc⟩ := coef
  have hn : 0 ≤ t-R := by omega
  have h := mul_nonneg hb hn
  have h' := mul_nonneg ha.le (sq_nonneg (t-R))
  linarith only [h,h',hc]

lemma cubic_pos (a b c d R : ℤ)
    (coef : 0 < a ∧ 0 ≤ 3*a*R+b ∧ 0 ≤ 3*a*R^2+2*b*R+c ∧ 0 < a*R^3+b*R^2+c*R+d)
    (t : ℤ) (ht : R ≤ t) : 0 < a*t^3+b*t^2+c*t+d := by
  obtain ⟨ha,hb,hc,hd⟩ := coef
  have hn : 0 ≤ t-R := by omega
  linarith only [hd, mul_nonneg hc hn, mul_nonneg hb (sq_nonneg (t-R)),
    mul_nonneg ha.le (pow_nonneg hn 3)]

lemma certificate (s r w R a d f b e g c h j k : ℤ)
    (coef : w % s = r ∧ 0 < R ∧
      c^2 = a^3+b^3 ∧ 2*c*h = 3*a^2*d+3*b^2*e ∧
      h^2+2*c*j = 3*(a^2*f+a*d^2+b^2*g+b*e^2) ∧
      2*c*k+2*h*j = d^3+e^3+6*(a*d*f+b*e*g) ∧
      j^2+2*h*k = 3*(a*f^2+b*g^2+d^2*f+e^2*g) ∧
      2*j*k+s = 3*(d*f^2+e*g^2) ∧ w+k^2 = f^3+g^3)
    (positive : (0 < a ∧ 0 ≤ 2*a*R+d ∧ 0 < a*R^2+d*R+f) ∧
      (0 < b ∧ 0 ≤ 2*b*R+e ∧ 0 < b*R^2+e*R+g) ∧
      (0 < c ∧ 0 ≤ 3*c*R+h ∧ 0 ≤ 3*c*R^2+2*h*R+j ∧ 0 < c*R^3+h*R^2+j*R+k))
    (negative : (0 < a ∧ 0 ≤ 2*a*R+ -d ∧ 0 < a*R^2+ -d*R+f) ∧
      (0 < b ∧ 0 ≤ 2*b*R+ -e ∧ 0 < b*R^2+ -e*R+g) ∧
      (0 < c ∧ 0 ≤ 3*c*R+ -h ∧ 0 ≤ 3*c*R^2+2*(-h)*R+j ∧
        0 < c*R^3+ -h*R^2+j*R+ -k))
    (small : ∀ t : ℤ, -R < t → t < R →
      ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (s*t+w)+x^2=y^3+z^3)
    (m : ℤ) (hm : m % s = r) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  obtain ⟨hw,hr,h6,h5,h4,h3,h2,h1,h0⟩ := coef
  let t := m/s - w/s
  have eq : m = s*t+w := by
    have e := Int.emod_add_mul_ediv m s
    have e' := Int.emod_add_mul_ediv w s
    rw [hm] at e
    rw [hw] at e'
    dsimp [t]
    linarith
  rw [eq]
  by_cases sm : -R < t ∧ t < R
  · exact small t sm.1 sm.2
  have pos : 0 < |c*t^3+h*t^2+j*t+k| ∧ 0 < a*t^2+d*t+f ∧ 0 < b*t^2+e*t+g := by
    by_cases hi : R ≤ t
    · exact ⟨(cubic_pos _ _ _ _ _ positive.2.2 t hi).trans_le (le_abs_self _),
        quad_pos _ _ _ _ positive.1 t hi, quad_pos _ _ _ _ positive.2.1 t hi⟩
    have lo : R ≤ -t := by omega
    have y := quad_pos _ _ _ _ negative.1 (-t) lo
    have z := quad_pos _ _ _ _ negative.2.1 (-t) lo
    have x := cubic_pos _ _ _ _ _ negative.2.2 (-t) lo
    exact ⟨lt_of_lt_of_le (by linarith only [x]) (neg_le_abs _),
      by linarith only [y], by linarith only [z]⟩
  refine ⟨_,_,_,pos.1,pos.2.1,pos.2.2,?_⟩
  rw [sq_abs]
  linear_combination t^6*h6 + t^5*h5 + t^4*h4 + t^3*h3 + t^2*h2 + t*h1 + h0

lemma line_1890_369 (m : ℤ) (hm : m % 1890 = 369) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 1890 369 369 2 84 62 9 105 46 9 1323 1071 369 33
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨588, 31, 68, by decide⟩
  · exact ⟨33, 9, 9, by decide⟩
  · exact ⟨2796, 155, 160, by decide⟩

lemma line_1890_999 (m : ℤ) (hm : m % 1890 = 999) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 1890 999 (-891) 2 84 (-50) 5 105 (-94) 25 1323 (-1575) 705 (-129)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨3732, 139, 224, by decide⟩
  · exact ⟨129, 5, 25, by decide⟩
  · exact ⟨324, 39, 36, by decide⟩

lemma line_1890_1179 (m : ℤ) (hm : m % 1890 = 1179) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 1890 1179 (-711) 2 84 (-34) 1 105 (-74) 17 1323 (-1197) 441 (-75)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨3036, 119, 196, by decide⟩
  · exact ⟨75, 1, 17, by decide⟩
  · exact ⟨492, 51, 48, by decide⟩

lemma line_1890_1809 (m : ℤ) (hm : m % 1890 = 1809) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 1890 1809 (-81) 2 84 22 (-1) 105 (-4) 4 1323 126 84 (-12)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨1293, 61, 113, by decide⟩
  · exact ⟨18, 6, 3, by decide⟩
  · exact ⟨1521, 105, 105, by decide⟩

lemma line_2520_416 (m : ℤ) (hm : m % 2520 = 416) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 2520 416 416 2 70 54 6 105 46 9 1225 945 315 23
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨572, 22, 68, by decide⟩
  · exact ⟨23, 6, 9, by decide⟩
  · exact ⟨2508, 130, 160, by decide⟩

lemma line_2520_992 (m : ℤ) (hm : m % 2520 = 992) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 2520 992 992 2 70 86 22 105 94 25 1225 1785 939 159
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨220, 6, 36, by decide⟩
  · exact ⟨159, 22, 25, by decide⟩
  · exact ⟨4108, 178, 224, by decide⟩

lemma line_2520_1496 (m : ℤ) (hm : m % 2520 = 1496) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 2520 1496 (-1024) 2 70 (-26) (-2) 105 (-74) 17 1225 (-1155) 435 (-77)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨2892, 94, 196, by decide⟩
  · exact ⟨33, 4, 1, by decide⟩
  · exact ⟨428, 42, 48, by decide⟩

lemma line_2520_2432 (m : ℤ) (hm : m % 2520 = 2432) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 2520 2432 (-88) 2 70 26 (-2) 105 4 4 1225 210 84 (-12)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨1111, 42, 105, by decide⟩
  · exact ⟨33, 10, 1, by decide⟩
  · exact ⟨1507, 94, 113, by decide⟩

lemma line_30576_18632 (m : ℤ) (hm : m % 30576 = 18632) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 30576 18632 (-11944) 2 84 (-180) 114 105 (-162) 81 1323 (-3465) 3597 (-1423)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨9808, 378, 348, by decide⟩
  · exact ⟨1423, 114, 81, by decide⟩
  · exact ⟨32, 18, 24, by decide⟩

lemma line_30576_23000 (m : ℤ) (hm : m % 30576 = 23000) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 30576 23000 (-7576) 2 84 (-156) 90 105 (-132) 60 1323 (-2898) 2688 (-976)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨7885, 330, 297, by decide⟩
  · exact ⟨976, 90, 60, by decide⟩
  · exact ⟨137, 18, 33, by decide⟩

lemma line_106704_44444 (m : ℤ) (hm : m % 106704 = 44444) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 106704 44444 44444 2 114 116 20 190 92 40 2888 2508 1428 166
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨1642, 18, 138, by decide⟩
  · exact ⟨166, 20, 40, by decide⟩
  · exact ⟨6990, 250, 322, by decide⟩

lemma line_106704_78140 (m : ℤ) (hm : m % 106704 = 78140) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 106704 78140 (-28564) 2 114 (-40) (-6) 190 (-168) 66 2888 (-3420) 2052 (-562)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨8922, 148, 424, by decide⟩
  · exact ⟨346, 45, 3, by decide⟩
  · exact ⟨958, 68, 88, by decide⟩

lemma line_284886_73001 (m : ℤ) (hm : m % 284886 = 73001) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 284886 73001 73001 2 84 170 49 105 118 41 1323 2835 2277 337
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨594, 52, 7, by decide⟩
  · exact ⟨337, 49, 41, by decide⟩
  · exact ⟨6772, 303, 264, by decide⟩

lemma line_284886_113699 (m : ℤ) (hm : m % 284886 = 113699) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 284886 113699 113699 2 84 194 75 105 148 60 1323 3402 3168 724
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨446, 30, 9, by decide⟩
  · exact ⟨724, 75, 60, by decide⟩
  · exact ⟨8617, 353, 313, by decide⟩

lemma line_284886_167963 (m : ℤ) (hm : m % 284886 = 167963) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 284886 167963 (-116923) 2 84 58 (-27) 105 (-22) 9 1323 189 261 (-313)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨655, 30, 6, by decide⟩
  · exact ⟨376, 29, 4, by decide⟩
  · exact ⟨1460, 115, 92, by decide⟩

lemma line_284886_208661 (m : ℤ) (hm : m % 284886 = 208661) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 284886 208661 (-76225) 2 84 82 (-17) 105 8 8 1323 756 396 (-268)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨605, 17, 1, by decide⟩
  · exact ⟨398, 35, 34, by decide⟩
  · exact ⟨2207, 149, 121, by decide⟩

lemma line_477750_414125 (m : ℤ) (hm : m % 477750 = 414125) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 477750 414125 (-63625) 2 84 18 (-41) 105 180 20 1323 2394 1644 (-52)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨788, 41, 22, by decide⟩
  · exact ⟨259, 12, 12, by decide⟩
  · exact ⟨5309, 61, 305, by decide⟩

lemma line_495360_233264 (m : ℤ) (hm : m % 495360 = 233264) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 495360 233264 233264 11 2 26 46 2 6 62 4 48 408 (-320)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -10 ≤ t := by omega
  have high : t ≤ 10 := by omega
  interval_cases t
  · exact ⟨2308, 84, 24, by decide⟩
  · exact ⟨2220, 88, 28, by decide⟩
  · exact ⟨1949, 41, 4, by decide⟩
  · exact ⟨1836, 46, 34, by decide⟩
  · exact ⟨1716, 58, 22, by decide⟩
  · exact ⟨1498, 7, 5, by decide⟩
  · exact ⟨1332, 28, 16, by decide⟩
  · exact ⟨1176, 43, 37, by decide⟩
  · exact ⟨976, 2, 58, by decide⟩
  · exact ⟨684, 22, 58, by decide⟩
  · exact ⟨320, 46, 62, by decide⟩
  · exact ⟨140, 74, 70, by decide⟩
  · exact ⟨720, 106, 82, by decide⟩
  · exact ⟨1444, 142, 98, by decide⟩
  · exact ⟨2336, 182, 118, by decide⟩
  · exact ⟨3420, 226, 142, by decide⟩
  · exact ⟨4720, 274, 170, by decide⟩
  · exact ⟨6260, 326, 202, by decide⟩
  · exact ⟨8064, 382, 238, by decide⟩
  · exact ⟨10156, 442, 278, by decide⟩
  · exact ⟨12560, 506, 322, by decide⟩

lemma line_574560_13284 (m : ℤ) (hm : m % 574560 = 13284) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 574560 13284 13284 2 114 (-34) 1 190 146 27 2888 2508 1596 (-80)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨2056, 149, 71, by decide⟩
  · exact ⟨80, 1, 27, by decide⟩
  · exact ⟨6912, 81, 363, by decide⟩

lemma line_1130880_423824 (m : ℤ) (hm : m % 1130880 = 423824) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 1130880 423824 423824 2 114 (-34) 31 190 146 77 2888 2508 2736 250
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨2866, 179, 121, by decide⟩
  · exact ⟨250, 31, 77, by decide⟩
  · exact ⟨8382, 111, 413, by decide⟩

lemma line_1365000_107000 (m : ℤ) (hm : m % 1365000 = 107000) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 1365000 107000 107000 2 70 (-10) 2 105 160 48 1225 2100 2160 (-60)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨1200, 55, 25, by decide⟩
  · exact ⟨60, 2, 48, by decide⟩
  · exact ⟨5425, 62, 313, by decide⟩

lemma line_1365000_302000 (m : ℤ) (hm : m % 1365000 = 302000) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 1365000 302000 302000 2 70 10 2 105 190 73 1225 2625 2835 295
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨1056, 35, 21, by decide⟩
  · exact ⟨295, 2, 73, by decide⟩
  · exact ⟨6980, 82, 368, by decide⟩

lemma line_2736000_182000 (m : ℤ) (hm : m % 2736000 = 182000) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 2736000 182000 182000 2 114 (-71) 36 190 135 60 2888 2052 2736 (-284)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨3856, 221, 115, by decide⟩
  · exact ⟨284, 36, 60, by decide⟩
  · exact ⟨7392, 79, 385, by decide⟩

lemma line_2736000_974000 (m : ℤ) (hm : m % 2736000 = 974000) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 2736000 974000 974000 2 114 (-5) 25 190 245 115 2888 4560 4650 750
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨2228, 144, 60, by decide⟩
  · exact ⟨750, 25, 115, by decide⟩
  · exact ⟨12848, 134, 550, by decide⟩

lemma line_2736000_1550000 (m : ℤ) (hm : m % 2736000 = 1550000) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  refine certificate 2736000 1550000 (-1186000) 2 114 (-185) 100 190 (-55) 40 2888 (-2280) 2850 (-1500)
    (by decide) (by decide) (by decide) ?_ m hm
  intro t lo hi
  have low : -1 ≤ t := by omega
  have high : t ≤ 1 := by omega
  interval_cases t
  · exact ⟨9518, 399, 285, by decide⟩
  · exact ⟨1500, 100, 40, by decide⟩
  · exact ⟨1958, 29, 175, by decide⟩

/-- The linear-quadratic construction, uniform in b and u. -/
theorem affine_family (b u t : ℤ) (hb : 0 < b) (ht : 0 < t)
    (hu : u^2 < 2*b*t) (hd : 0 ≤ t^2 + 6*b*u) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (6*b*u*(u^3-8*b^3)*t + 64*b^3*u^3 - u^6 - 16*b^6) + x^2 = y^3 + z^3 := by
  refine ⟨t^3+6*b*u*t+4*b^3, t^2+4*b*u, 2*b*t-u^2, ?_, ?_, by linarith, by ring⟩
  · have := mul_nonneg ht.le hd
    linarith [show 0 < b^3 by positivity]
  · nlinarith

/-- A positive norm solution with a size bound on the difference of the
two cube bases gives integral witnesses. Parity of the first coordinate
is forced, and does not have to be assumed. -/
lemma from_norm {m s v w : ℤ} (hw : 0 < w) (lo : 0 ≤ v) (hi : v < s)
    (parity : Even (s+v)) (eq : w^2-3*s*v^2 = s^3-4*m) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m+x^2=y^3+z^3 := by
  obtain ⟨y, hy⟩ := parity
  let z := s-y
  have se : s = y+z := by dsimp [z]; omega
  have ve : v = y-z := by omega
  rw [se,ve] at eq
  have ww : w*w = 4*(y^3+z^3-m) := by linarith only [eq]
  have even : Even (w*w) := ⟨2*(y^3+z^3-m), by linarith only [ww]⟩
  have ew : Even w := (Int.even_mul.mp even).elim id id
  obtain ⟨x, ex⟩ := ew
  rw [ex] at ww
  exact ⟨x,y,z, by omega, by omega, by omega, by linarith only [ww]⟩

/-- All twenty-five residue classes work without any sign or size restriction. -/
theorem progressions (m : ℤ) (covered :
    m % 1890 = 369 ∨ m % 1890 = 999 ∨ m % 1890 = 1179 ∨
    m % 1890 = 1809 ∨ m % 2520 = 416 ∨ m % 2520 = 992 ∨
    m % 2520 = 1496 ∨ m % 2520 = 2432 ∨ m % 30576 = 18632 ∨
    m % 30576 = 23000 ∨ m % 106704 = 44444 ∨ m % 106704 = 78140 ∨
    m % 284886 = 73001 ∨ m % 284886 = 113699 ∨ m % 284886 = 167963 ∨
    m % 284886 = 208661 ∨ m % 477750 = 414125 ∨ m % 495360 = 233264 ∨
    m % 574560 = 13284 ∨ m % 1130880 = 423824 ∨ m % 1365000 = 107000 ∨
    m % 1365000 = 302000 ∨ m % 2736000 = 182000 ∨ m % 2736000 = 974000 ∨
    m % 2736000 = 1550000) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ m+x^2=y^3+z^3 := by
  rcases covered with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact line_1890_369 m h
  · exact line_1890_999 m h
  · exact line_1890_1179 m h
  · exact line_1890_1809 m h
  · exact line_2520_416 m h
  · exact line_2520_992 m h
  · exact line_2520_1496 m h
  · exact line_2520_2432 m h
  · exact line_30576_18632 m h
  · exact line_30576_23000 m h
  · exact line_106704_44444 m h
  · exact line_106704_78140 m h
  · exact line_284886_73001 m h
  · exact line_284886_113699 m h
  · exact line_284886_167963 m h
  · exact line_284886_208661 m h
  · exact line_477750_414125 m h
  · exact line_495360_233264 m h
  · exact line_574560_13284 m h
  · exact line_1130880_423824 m h
  · exact line_1365000_107000 m h
  · exact line_1365000_302000 m h
  · exact line_2736000_182000 m h
  · exact line_2736000_974000 m h
  · exact line_2736000_1550000 m h

def H1 : Prop := ∀ m : ℤ, 0 < m →
  (∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) →
  ¬ (m % 42 = 5 ∧ m ≤ 5 ∨ m % 54 = 27 ∧ 81 ≤ m ∨ m % 72 = 0 ∨ m % 336 = 272 ∨
    m % 336 = 320 ∨ m % 192 = 112 ∨ m % 4032 = 3440 ∨ m % 6144 = 1024 ∨
    (m % 192 = 176 ∧ -16 ≤ m) ∨ (m % 342 = 299 ∧ 2693 ≤ m) ∨ (m % 630 = 47 ∧ 677 ≤ m) ∨
    (m % 756 = 243 ∧ m ≤ -1269) ∨ (m % 780 = 23 ∧ 803 ≤ m)) →
  ¬ (m % 1890 = 369 ∨ m % 1890 = 999 ∨ m % 1890 = 1179 ∨
    m % 1890 = 1809 ∨ m % 2520 = 416 ∨ m % 2520 = 992 ∨
    m % 2520 = 1496 ∨ m % 2520 = 2432 ∨ m % 30576 = 18632 ∨
    m % 30576 = 23000 ∨ m % 106704 = 44444 ∨ m % 106704 = 78140 ∨
    m % 284886 = 73001 ∨ m % 284886 = 113699 ∨ m % 284886 = 167963 ∨
    m % 284886 = 208661 ∨ m % 477750 = 414125 ∨ m % 495360 = 233264 ∨
    m % 574560 = 13284 ∨ m % 1130880 = 423824 ∨ m % 1365000 = 107000 ∨
    m % 1365000 = 302000 ∨ m % 2736000 = 182000 ∨ m % 2736000 = 974000 ∨
    m % 2736000 = 1550000) →
  ¬ (∃ b u t : ℤ, 0 < b ∧ 0 < t ∧ u^2 < 2*b*t ∧ 0 ≤ t^2+6*b*u ∧
    m = 6*b*u*(u^3-8*b^3)*t + 64*b^3*u^3 - u^6 - 16*b^6) →
  ∃ s v w : ℤ, 0 < w ∧ 0 ≤ v ∧ v < s ∧ Even (s+v) ∧ w^2-3*s*v^2 = s^3-4*m

def H2 : Prop := ∀ m : ℤ, m < 0 →
  (∀ d : ℕ, 2 ≤ d → ¬ (d:ℤ)^6 ∣ m) →
  ¬ (m % 42 = 5 ∧ m ≤ 5 ∨ m % 54 = 27 ∧ 81 ≤ m ∨ m % 72 = 0 ∨ m % 336 = 272 ∨
    m % 336 = 320 ∨ m % 192 = 112 ∨ m % 4032 = 3440 ∨ m % 6144 = 1024 ∨
    (m % 192 = 176 ∧ -16 ≤ m) ∨ (m % 342 = 299 ∧ 2693 ≤ m) ∨ (m % 630 = 47 ∧ 677 ≤ m) ∨
    (m % 756 = 243 ∧ m ≤ -1269) ∨ (m % 780 = 23 ∧ 803 ≤ m)) →
  ¬ (m % 1890 = 369 ∨ m % 1890 = 999 ∨ m % 1890 = 1179 ∨
    m % 1890 = 1809 ∨ m % 2520 = 416 ∨ m % 2520 = 992 ∨
    m % 2520 = 1496 ∨ m % 2520 = 2432 ∨ m % 30576 = 18632 ∨
    m % 30576 = 23000 ∨ m % 106704 = 44444 ∨ m % 106704 = 78140 ∨
    m % 284886 = 73001 ∨ m % 284886 = 113699 ∨ m % 284886 = 167963 ∨
    m % 284886 = 208661 ∨ m % 477750 = 414125 ∨ m % 495360 = 233264 ∨
    m % 574560 = 13284 ∨ m % 1130880 = 423824 ∨ m % 1365000 = 107000 ∨
    m % 1365000 = 302000 ∨ m % 2736000 = 182000 ∨ m % 2736000 = 974000 ∨
    m % 2736000 = 1550000) →
  ¬ (∃ b u t : ℤ, 0 < b ∧ 0 < t ∧ u^2 < 2*b*t ∧ 0 ≤ t^2+6*b*u ∧
    m = 6*b*u*(u^3-8*b^3)*t + 64*b^3*u^3 - u^6 - 16*b^6) →
  ∃ s v w : ℤ, 0 < w ∧ 0 ≤ v ∧ v < s ∧ Even (s+v) ∧ w^2-3*s*v^2 = s^3-4*m

theorem main : H1 → H2 → OMA.R_oeis_a266230_R3.H2 := by
  intro pos neg m nz prim old
  by_cases covered : m % 1890 = 369 ∨ m % 1890 = 999 ∨ m % 1890 = 1179 ∨
    m % 1890 = 1809 ∨ m % 2520 = 416 ∨ m % 2520 = 992 ∨
    m % 2520 = 1496 ∨ m % 2520 = 2432 ∨ m % 30576 = 18632 ∨
    m % 30576 = 23000 ∨ m % 106704 = 44444 ∨ m % 106704 = 78140 ∨
    m % 284886 = 73001 ∨ m % 284886 = 113699 ∨ m % 284886 = 167963 ∨
    m % 284886 = 208661 ∨ m % 477750 = 414125 ∨ m % 495360 = 233264 ∨
    m % 574560 = 13284 ∨ m % 1130880 = 423824 ∨ m % 1365000 = 107000 ∨
    m % 1365000 = 302000 ∨ m % 2736000 = 182000 ∨ m % 2736000 = 974000 ∨
    m % 2736000 = 1550000
  · exact progressions m covered
  by_cases family : (∃ b u t : ℤ, 0 < b ∧ 0 < t ∧ u^2 < 2*b*t ∧ 0 ≤ t^2+6*b*u ∧
    m = 6*b*u*(u^3-8*b^3)*t + 64*b^3*u^3 - u^6 - 16*b^6)
  · obtain ⟨b,u,t,hb,ht,hu,hd,rfl⟩ := family
    exact affine_family b u t hb ht hu hd
  rcases lt_or_gt_of_ne nz with below | above
  · obtain ⟨s,v,w,hw,lo,hi,par,eq⟩ := neg m below prim old covered family
    exact from_norm hw lo hi par eq
  · obtain ⟨s,v,w,hw,lo,hi,par,eq⟩ := pos m above prim old covered family
    exact from_norm hw lo hi par eq

end OMA.R_oeis_a266230_R3_H2_R1
