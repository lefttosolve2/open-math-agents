import OMAReductions.R_oeis_a375204_R2

-- Reduction oeis-a375204.R2.H1.R2 of step oeis-a375204.R2.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a375204_R2_H1_R2

open Finset OMA.S_oeis_a375204

/- The sums run over all ordered signed representations, including zero
coordinates. The polynomials 5 Σx⁴ − 3n² and 462 x²y²z² + 21n Σx⁴ − 17n³
are harmonic for n = x²+y²+z². Compare @KishanBagaria's orbit approach
(notes 1658390 and 1663765). Here the two coefficients are taken on the
whole shell. Exceptional indices below have explicit short coordinates. -/

/-- A lower bound on the degree-four harmonic coefficient. -/
def H1 : Prop := ∀ n : ℕ, 753 < n → ¬ 4 ∣ n →
    n ∈ ([805, 853, 862, 883, 946, 1027, 1213, 1365, 1411, 1483, 1507, 1510,
      1654, 1795, 1842, 1897, 1978, 2179, 2347, 2370, 2494, 2539, 2773, 2902,
      3019, 3117, 3403, 3433, 3565, 3667, 3910, 4222, 4690, 4915, 5014, 5230,
      5437, 5905, 5989, 6178, 6538, 6582, 7045, 7219, 7645, 7723, 8233, 8563,
      9067, 9307, 10297, 11242, 14107, 14851, 14953, 15733, 18082, 19699, 21307, 22603,
      23395, 23794, 31483, 33394, 40210, 44353, 48283, 57667, 65965, 70030, 77323, 95155] : List ℕ) ∨
    let N : ℤ := n
    let I := Icc (-N) N
    let S := (I ×ˢ I ×ˢ I).filter fun p => p.1^2 + p.2.1^2 + p.2.2^2 = N
    0 ≤ ∑ p ∈ S, (189 * (5 * (p.1^4 + p.2.1^4 + p.2.2^4) - 3*N^2) + 97*N^2)

/-- An upper bound on the degree-six harmonic coefficient. -/
def H2 : Prop := ∀ n : ℕ, 753 < n → ¬ 4 ∣ n →
    n ∈ ([757, 813, 858, 997, 1097, 1123, 1162, 1243, 1290, 1337, 1398, 1478,
      1497, 1507, 1605, 1642, 1842, 2017, 2027, 2037, 2243, 2262, 2283, 2347,
      2653, 2683, 2773, 2962, 3147, 3187, 3417, 3522, 3778, 3843, 3963, 4027,
      4075, 4497, 4587, 4677, 4963, 5237, 5437, 5478, 5923, 6238, 6742, 7027,
      7123, 7603, 8562, 8698, 9042, 10753, 11187, 14667, 14953, 15897, 17187, 17643,
      21403, 23587, 25347, 25617, 27658, 31467, 36283, 79123] : List ℕ) ∨
    let N : ℤ := n
    let I := Icc (-N) N
    let S := (I ×ˢ I ×ˢ I).filter fun p => p.1^2 + p.2.1^2 + p.2.2^2 = N
    (∑ p ∈ S, (462 * p.1^2 * p.2.1^2 * p.2.2^2 +
      21*N*(p.1^4 + p.2.1^4 + p.2.2^4) - 19*N^3)) ≤ 0

lemma coordinate {n : ℕ} {x y z : ℤ} (h : x^2 + y^2 + z^2 = n) :
    ((a n).toNat : ℤ)^2 ≤ x^2 := by
  classical
  have hex : ∃ t : ℕ, ∃ v w : ℤ, (n : ℤ) = (t : ℤ)^2 + v^2 + w^2 :=
    ⟨x.natAbs, y, z, by rw [Int.natAbs_sq, h]⟩
  rw [a, dif_pos hex, Int.toNat_natCast, ← Int.natAbs_sq x]
  have hm : Nat.find hex ≤ x.natAbs := Nat.find_min' hex ⟨y,z,by rw [Int.natAbs_sq,h]⟩
  exact_mod_cast Nat.pow_le_pow_left hm 2

lemma table (L : List (ℕ × ℕ × ℕ)) {R : List ℕ} {n : ℕ} (hn : n ∈ R)
    (cert : (L.map fun p => p.1^2 + p.2.1^2 + p.2.2^2) = R ∧
      L.all (fun p => decide (6*p.1^2 ≤ p.1^2 + p.2.1^2 + p.2.2^2)) = true) :
    6 * (a n).toNat ^ 2 ≤ n := by
  rw [← cert.1] at hn
  obtain ⟨⟨x,y,z⟩, hm, he⟩ := List.mem_map.mp hn
  have small := of_decide_eq_true (List.all_eq_true.mp cert.2 _ hm)
  change x^2 + y^2 + z^2 = n at he
  change 6*x^2 ≤ x^2 + y^2 + z^2 at small
  have hc := coordinate (n := n) (x := x) (y := y) (z := z) (by exact_mod_cast he)
  exact (Nat.mul_le_mul_left 6 (show (a n).toNat ^ 2 ≤ x^2 by exact_mod_cast hc)).trans
    (small.trans he.le)

/-- If the three squares all exceed N/6, write their excesses as X,Y,Z.
Then X+Y+Z=3N, so (N+X)(N+Y)(N+Z) strictly exceeds 4N³. -/
lemma obstruction {x y z N : ℤ} (hs : x^2+y^2+z^2 = N) (hN : 0 ≤ N)
    (hx : N < 6*x^2) (hy : N < 6*y^2) (hz : N < 6*z^2) :
    0 < 45 * (462*x^2*y^2*z^2 + 21*N*(x^4+y^4+z^4) - 19*N^3) -
      N * (189 * (5*(x^4+y^4+z^4) - 3*N^2) + 97*N^2) := by
  have bigger : 4*N^3 < 216*x^2*y^2*z^2 := by
    let X := 6*x^2-N
    let Y := 6*y^2-N
    let Z := 6*z^2-N
    have hX : 0 < X := sub_pos.mpr hx
    have hY : 0 < Y := sub_pos.mpr hy
    have hZ : 0 < Z := sub_pos.mpr hz
    have h : 0 < N*(X*Y+Y*Z+Z*X) + X*Y*Z := by positivity
    have e : 216*x^2*y^2*z^2 - 4*N^3 = N*(X*Y+Y*Z+Z*X) + X*Y*Z := by
      dsimp only [X,Y,Z]
      linear_combination 6*N^2 * hs
    exact sub_pos.mp (e.symm ▸ h)
  linarith only [bigger]

lemma on_shell {n : ℕ} (bad : n < 6 * (a n).toNat ^ 2) :
    let N : ℤ := n
    let I := Icc (-N) N
    let S := (I ×ˢ I ×ˢ I).filter fun p => p.1^2 + p.2.1^2 + p.2.2^2 = N
    S.Nonempty := by
  dsimp only
  by_cases h : ∃ t : ℕ, ∃ y z : ℤ, (n : ℤ) = (t : ℤ)^2 + y^2 + z^2
  · obtain ⟨t, y, z, he⟩ := h
    have inside (x : ℤ) (hx : x^2 ≤ n) : x ∈ Icc (-(n : ℤ)) n := by
      rw [mem_Icc]
      by_cases hp : 0 ≤ x
      · by_cases h1 : x = 0
        · subst x; simp
        · have : 1 ≤ x := by omega
          constructor <;> nlinarith
      · have : x ≤ -1 := by omega
        constructor <;> nlinarith
    refine ⟨(t,y,z), mem_filter.mpr ⟨mem_product.mpr ⟨inside _ ?_,
      mem_product.mpr ⟨inside _ ?_, inside _ ?_⟩⟩, he.symm⟩⟩ <;>
      dsimp only <;> nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg (t:ℤ)]
  · rw [a, dif_neg h] at bad
    simp at bad

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_oeis_a375204_R2.H1 := by
  intro quartic sextic n hn h4
  rcases quartic n hn h4 with ex|hQ
  · exact table [(2,15,24), (0,18,23), (3,18,23), (1,21,21), (3,19,24), (3,17,27),
      (0,22,27), (2,20,31), (3,21,31), (5,27,27), (7,27,27), (9,23,30),
      (5,27,30), (7,15,39), (11,11,40), (5,24,36), (4,21,39), (1,33,33),
      (13,33,33), (8,25,41), (1,27,42), (9,33,37), (9,24,46), (6,29,45),
      (9,27,47), (5,34,44), (3,37,45), (0,27,52), (6,35,48), (11,39,45),
      (6,25,57), (9,35,54), (1,33,60), (9,45,53), (1,42,57), (6,35,63),
      (0,26,69), (0,24,73), (0,33,70), (0,47,63), (3,48,65), (1,41,70),
      (0,22,81), (1,57,63), (12,45,74), (9,51,71), (0,48,77), (9,61,69),
      (9,65,69), (3,63,73), (9,46,90), (1,45,96), (9,65,99), (3,71,99),
      (18,65,102), (0,73,102), (0,91,99), (5,93,105), (7,87,117), (9,101,111),
      (7,105,111), (0,105,113), (3,105,143), (11,108,147), (0,67,189), (0,33,208),
      (3,105,193), (9,65,231), (6,120,227), (3,161,210), (7,135,243), (3,195,239)] ex (by decide +kernel)
  rcases sextic n hn h4 with ex|hS
  · exact table [(0,9,26), (2,5,28), (1,4,29), (0,6,31), (0,16,29), (3,5,33),
      (3,8,33), (3,3,35), (1,8,35), (4,5,36), (2,5,37), (3,5,38),
      (2,7,38), (7,27,27), (1,2,40), (0,11,39), (11,11,40), (0,9,44),
      (1,1,45), (1,10,44), (3,5,47), (2,7,47), (5,7,47), (13,33,33),
      (3,12,50), (1,9,51), (9,24,46), (0,19,51), (1,11,55), (9,9,55),
      (2,7,58), (4,5,59), (0,23,57), (1,11,61), (11,11,61), (3,7,63),
      (5,9,63), (1,20,64), (1,19,65), (2,7,68), (3,27,65), (0,14,71),
      (0,26,69), (1,1,74), (3,17,75), (3,30,73), (3,3,82), (3,33,77),
      (3,15,83), (3,5,87), (4,25,89), (0,7,93), (1,4,95), (0,12,103),
      (5,31,101), (1,5,121), (18,65,102), (4,16,125), (1,5,131), (1,59,119),
      (1,39,141), (3,13,153), (11,55,149), (1,4,160), (0,33,163), (1,29,175),
      (11,21,189), (9,9,281)] ex (by decide +kernel)
  by_contra! bad
  have hN : 0 ≤ (n : ℤ) := by positivity
  have le := sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by decide : (0:ℤ) ≤ 45) hS).trans
    (mul_nonneg hN hQ))
  rw [mul_sum, mul_sum, ← sum_sub_distrib] at le
  apply le.not_gt
  refine sum_pos ?_ (on_shell bad)
  rintro ⟨x,y,z⟩ hp
  have hs : x^2+y^2+z^2 = n := (mem_filter.mp hp).2
  have hb : (n : ℤ) < 6 * ((a n).toNat : ℤ)^2 := by exact_mod_cast bad
  apply obstruction hs hN
  · exact hb.trans_le (mul_le_mul_of_nonneg_left (coordinate hs) (by decide))
  · have hy : y^2+x^2+z^2 = n := by linarith only [hs]
    exact hb.trans_le (mul_le_mul_of_nonneg_left (coordinate hy) (by decide))
  · have hz : z^2+x^2+y^2 = n := by linarith only [hs]
    exact hb.trans_le (mul_le_mul_of_nonneg_left (coordinate hz) (by decide))

end OMA.R_oeis_a375204_R2_H1_R2
