import OMAStatements.S_mo_363008
import Mathlib

/-!
Proof of `mo-363008`.

Take `X = O₂`, `Y = O₁`, `R = 2 * a`. The point `A i` is equidistant with `O₁` from `C i` and
`C (i + 1)` and differs from `O₁`, so (in the plane) it is the mirror image of `O₁` in the side
line; every point of that line is equidistant from `A i` and `O₁`, and conversely every point
equidistant from them is on the line. On the line the function `g = dist · O₁ + dist · O₂` takes
the value `2 * a` exactly once. The triangle inequality at the tangency point gives
`dist (A i) O₂ ≤ 2 * a`. If the inequality were strict, a point of the line with `g < 2 * a` is found
on the segment from `O₁` or from `A i` to `O₂` (intermediate value theorem on the difference of the
distances to `O₁` and `A i`), and since `g` tends to infinity in both directions the value `2 * a`
would be taken on both sides of it, twice. The same argument with the foci exchanged handles `B i`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_363008.main := by
  intro O₁ O₂ a C A B hO hC hT hA hB
  have sq : ∀ x y : EuclideanSpace ℝ (Fin 2),
      dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have coord : ∀ (P Q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (i : Fin 2),
      (AffineMap.lineMap P Q s : EuclideanSpace ℝ (Fin 2)) i = s * (Q i - P i) + P i := by
    intro P Q s i
    simp [AffineMap.lineMap_apply]
  have deq : ∀ x y z : EuclideanSpace ℝ (Fin 2), dist x y = dist x z ↔
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 := by
    intro x y z
    rw [← sq, ← sq]
    constructor
    · intro h
      rw [h]
    · intro h
      have h' := congrArg Real.sqrt h
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h'
  have key : ∀ (P Q F G T : EuclideanSpace ℝ (Fin 2)), dist F G < 2 * a → P ≠ Q →
      (∃! p, p ∈ line[ℝ, P, Q] ∧ dist p F + dist p G = 2 * a) → T ≠ F →
      dist P T = dist P F → dist Q T = dist Q F → dist T G = 2 * a := by
    intro P Q F G T hFG hPQ hex hTF hPT hQT
    obtain ⟨p, ⟨hpL, hp⟩, huniq⟩ := hex
    have hline : ∀ s : ℝ,
        dist (AffineMap.lineMap P Q s) T = dist (AffineMap.lineMap P Q s) F := by
      intro s
      have e1 := (deq P T F).1 hPT
      have e2 := (deq Q T F).1 hQT
      rw [deq, coord, coord]
      linear_combination (1 - s) * e1 + s * e2
    obtain ⟨s₀, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hpL
    have hle : dist T G ≤ 2 * a := by
      have h1 := dist_triangle T (AffineMap.lineMap P Q s₀) G
      rw [dist_comm T (AffineMap.lineMap P Q s₀), hline s₀] at h1
      linarith
    by_contra hne
    have hlt : dist T G < 2 * a := lt_of_le_of_ne hle hne
    have cross : ∀ W W' : EuclideanSpace ℝ (Fin 2), dist G W' ≤ dist G W →
        ∃ q : EuclideanSpace ℝ (Fin 2), dist q W = dist q W' ∧ dist q W + dist q G = dist W G := by
      intro W W' hW
      have hl : Continuous (fun t : ℝ => (AffineMap.lineMap W G t : EuclideanSpace ℝ (Fin 2))) :=
        AffineMap.lineMap_continuous
      have hcont : Continuous (fun t : ℝ =>
          dist (AffineMap.lineMap W G t) W - dist (AffineMap.lineMap W G t) W') :=
        (hl.dist continuous_const).sub (hl.dist continuous_const)
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
        (Set.mem_Icc.2 ⟨by
          show dist (AffineMap.lineMap W G (0 : ℝ)) W - dist (AffineMap.lineMap W G (0 : ℝ)) W' ≤ 0
          rw [AffineMap.lineMap_apply_zero, dist_self]
          linarith [dist_nonneg (x := W) (y := W')], by
          show 0 ≤ dist (AffineMap.lineMap W G (1 : ℝ)) W - dist (AffineMap.lineMap W G (1 : ℝ)) W'
          rw [AffineMap.lineMap_apply_one]
          linarith⟩)
      have hft' : dist (AffineMap.lineMap W G t) W - dist (AffineMap.lineMap W G t) W' = 0 := hft
      refine ⟨AffineMap.lineMap W G t, by linarith, ?_⟩
      rw [dist_lineMap_left, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2)]
      ring
    obtain ⟨q, hq1, hq2⟩ : ∃ q : EuclideanSpace ℝ (Fin 2),
        dist q F = dist q T ∧ dist q F + dist q G < 2 * a := by
      rcases le_total (dist G T) (dist G F) with h | h
      · obtain ⟨q, h1, h2⟩ := cross F T h
        exact ⟨q, h1, by rw [h2]; exact hFG⟩
      · obtain ⟨q, h1, h2⟩ := cross T F h
        exact ⟨q, h1.symm, by rw [← h1, h2]; exact hlt⟩
    obtain ⟨s₁, hs₁⟩ : ∃ s : ℝ, AffineMap.lineMap P Q s = q := by
      have e1 := (deq P T F).1 hPT
      have e2 := (deq Q T F).1 hQT
      have e3 := (deq q F T).1 hq1
      have hd : (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 ≠ 0 := by
        rw [← sq]
        exact pow_ne_zero 2 (dist_ne_zero.2 hPQ.symm)
      have hw : (T 0 - F 0) ^ 2 + (T 1 - F 1) ^ 2 ≠ 0 := by
        rw [← sq]
        exact pow_ne_zero 2 (dist_ne_zero.2 hTF)
      have r1 : (Q 0 - P 0) * (T 0 - F 0) + (Q 1 - P 1) * (T 1 - F 1) = 0 := by
        linear_combination (1 / 2 : ℝ) * e1 - (1 / 2 : ℝ) * e2
      have r2 : (q 0 - P 0) * (T 0 - F 0) + (q 1 - P 1) * (T 1 - F 1) = 0 := by
        linear_combination (1 / 2 : ℝ) * e3 + (1 / 2 : ℝ) * e1
      have hc0 : (T 0 - F 0) * ((q 0 - P 0) * (Q 1 - P 1) - (q 1 - P 1) * (Q 0 - P 0)) = 0 := by
        linear_combination (Q 1 - P 1) * r2 - (q 1 - P 1) * r1
      have hc1 : (T 1 - F 1) * ((q 0 - P 0) * (Q 1 - P 1) - (q 1 - P 1) * (Q 0 - P 0)) = 0 := by
        linear_combination (q 0 - P 0) * r1 - (Q 0 - P 0) * r2
      have hc : (q 0 - P 0) * (Q 1 - P 1) - (q 1 - P 1) * (Q 0 - P 0) = 0 := by
        have h : ((q 0 - P 0) * (Q 1 - P 1) - (q 1 - P 1) * (Q 0 - P 0)) *
            ((T 0 - F 0) ^ 2 + (T 1 - F 1) ^ 2) = 0 := by
          linear_combination (T 0 - F 0) * hc0 + (T 1 - F 1) * hc1
        rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h hw
      have k0 : ((q 0 - P 0) * (Q 0 - P 0) + (q 1 - P 1) * (Q 1 - P 1)) /
          ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) * (Q 0 - P 0) + P 0 - q 0 = 0 := by
        rw [div_mul_eq_mul_div, sub_eq_zero, ← eq_sub_iff_add_eq, div_eq_iff hd]
        linear_combination (-(Q 1 - P 1)) * hc
      have k1 : ((q 0 - P 0) * (Q 0 - P 0) + (q 1 - P 1) * (Q 1 - P 1)) /
          ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) * (Q 1 - P 1) + P 1 - q 1 = 0 := by
        rw [div_mul_eq_mul_div, sub_eq_zero, ← eq_sub_iff_add_eq, div_eq_iff hd]
        linear_combination (Q 0 - P 0) * hc
      refine ⟨((q 0 - P 0) * (Q 0 - P 0) + (q 1 - P 1) * (Q 1 - P 1)) /
          ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2), ?_⟩
      have h0 : dist (AffineMap.lineMap P Q (((q 0 - P 0) * (Q 0 - P 0) + (q 1 - P 1) * (Q 1 - P 1)) /
          ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2))) q ^ 2 = 0 := by
        rw [sq, coord, coord, k0, k1]
        ring
      exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)
    have hl : Continuous (fun s : ℝ => (AffineMap.lineMap P Q s : EuclideanSpace ℝ (Fin 2))) :=
      AffineMap.lineMap_continuous
    have hg : Continuous (fun s : ℝ =>
        dist (AffineMap.lineMap P Q s) F + dist (AffineMap.lineMap P Q s) G) :=
      (hl.dist continuous_const).add (hl.dist continuous_const)
    have hgs : dist (AffineMap.lineMap P Q s₁) F + dist (AffineMap.lineMap P Q s₁) G < 2 * a := by
      rw [hs₁]
      exact hq2
    have hPQd : 0 < dist P Q := dist_pos.2 hPQ
    have hbig : ∀ s : ℝ, |s| * dist P Q - dist P F ≤
        dist (AffineMap.lineMap P Q s) F + dist (AffineMap.lineMap P Q s) G := by
      intro s
      have h1 := dist_triangle (AffineMap.lineMap P Q s) F P
      rw [dist_lineMap_left, Real.norm_eq_abs, dist_comm F P] at h1
      have h2 := dist_nonneg (x := AffineMap.lineMap P Q s) (y := G)
      linarith
    obtain ⟨S, hS1, hS2⟩ : ∃ S : ℝ, |s₁| < S ∧ 2 * a + dist P F < S * dist P Q := by
      have hX : |2 * a + dist P F| / dist P Q * dist P Q = |2 * a + dist P F| :=
        div_mul_cancel₀ _ hPQd.ne'
      have hX0 : 0 ≤ |2 * a + dist P F| / dist P Q := div_nonneg (abs_nonneg _) hPQd.le
      refine ⟨|s₁| + 1 + |2 * a + dist P F| / dist P Q, by linarith, ?_⟩
      rw [add_mul, add_mul, hX, one_mul]
      linarith [le_abs_self (2 * a + dist P F), mul_nonneg (abs_nonneg s₁) hPQd.le]
    have hSpos : 0 < S := lt_of_le_of_lt (abs_nonneg s₁) hS1
    have hs1S : s₁ < S := lt_of_le_of_lt (le_abs_self s₁) hS1
    have hs1S' : -S < s₁ := by linarith [neg_abs_le s₁]
    have gS : 2 * a < dist (AffineMap.lineMap P Q S) F + dist (AffineMap.lineMap P Q S) G := by
      have h := hbig S
      rw [abs_of_pos hSpos] at h
      linarith
    have gS' : 2 * a <
        dist (AffineMap.lineMap P Q (-S)) F + dist (AffineMap.lineMap P Q (-S)) G := by
      have h := hbig (-S)
      rw [abs_neg, abs_of_pos hSpos] at h
      linarith
    obtain ⟨c₂, hc₂, hc₂e⟩ := intermediate_value_Icc hs1S.le hg.continuousOn
      (Set.mem_Icc.2 ⟨hgs.le, gS.le⟩)
    obtain ⟨c₃, hc₃, hc₃e⟩ := intermediate_value_Icc' hs1S'.le hg.continuousOn
      (Set.mem_Icc.2 ⟨hgs.le, gS'.le⟩)
    have m₂ := huniq (AffineMap.lineMap P Q c₂)
      ⟨mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨c₂, rfl⟩, hc₂e⟩
    have m₃ := huniq (AffineMap.lineMap P Q c₃)
      ⟨mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨c₃, rfl⟩, hc₃e⟩
    have hcc : c₂ = c₃ := by
      rcases AffineMap.lineMap_eq_lineMap_iff.1 (m₂.trans m₃.symm) with h | h
      · exact absurd h hPQ
      · exact h
    have h2 : c₂ = s₁ := le_antisymm (by rw [hcc]; exact hc₃.2) hc₂.1
    have hfin : dist (AffineMap.lineMap P Q c₂) F + dist (AffineMap.lineMap P Q c₂) G = 2 * a :=
      hc₂e
    rw [h2] at hfin
    linarith
  refine ⟨O₂, O₁, 2 * a, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hA i
    exact key (C i) (C (i + 1)) O₁ O₂ (A i) hO (hC i) (hT i) h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := hB i
    refine key (C i) (C (i + 1)) O₂ O₁ (B i) (by rw [dist_comm]; exact hO) (hC i) ?_ h1 h2 h3
    obtain ⟨p, hp, hu⟩ := hT i
    exact ⟨p, ⟨hp.1, by rw [add_comm]; exact hp.2⟩,
      fun y hy => hu y ⟨hy.1, by rw [add_comm]; exact hy.2⟩⟩
