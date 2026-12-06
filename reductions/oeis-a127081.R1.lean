import OMAStatements.S_oeis_a127081

namespace OMA.R_oeis_a127081_R1

open OMA.S_oeis_a127081
open scoped BigOperators

/-- Exclude a 33-point code in the five-dimensional hemisphere. -/
def H1 : Prop :=
  ¬ ∃ x : Fin 33 → Fin 5 → ℝ,
    (∀ i, 0 ≤ x i 0 ∧ ∑ j, x i j ^ 2 = 1) ∧
    ∀ i j, i ≠ j → ∑ k, x i k * x j k ≤ 1 / 2

/-- Construct the integral Leech-shell witness with x₀ + x₁ ≥ 0. -/
def H2 : Prop :=
  ∃ x : Fin 144855 → Fin 24 → ℤ,
    (∀ i, 0 ≤ x i 0 + x i 1 ∧ ∑ j, x i j ^ 2 = 32) ∧
    ∀ i j, i ≠ j → 32 ≤ ∑ k, (x i k - x j k) ^ 2

/-- Exclude a 144856-point code in the twenty-four-dimensional hemisphere. -/
def H3 : Prop :=
  ¬ ∃ x : Fin 144856 → Fin 24 → ℝ,
    (∀ i, 0 ≤ x i 0 ∧ ∑ j, x i j ^ 2 = 1) ∧
    ∀ i j, i ≠ j → ∑ k, x i k * x j k ≤ 1 / 2

theorem config_bdd (n : ℕ) :
    BddAbove {k : ℕ | ∃ y : Fin k → EuclideanSpace ℝ (Fin (n + 1)), IsConfig n k y} := by
  classical
  have compact := isCompact_closedBall (c n) (2 : ℝ)
  obtain ⟨t, ht, hcover⟩ :=
    Metric.totallyBounded_iff.mp compact.totallyBounded 1 (by norm_num)
  let := ht.fintype
  refine ⟨Fintype.card t, ?_⟩
  rintro k ⟨y, hy⟩
  have assign (i : Fin k) : ∃ z : t, dist (y i) z < 1 := by
    have hi := hcover (Metric.mem_closedBall.mpr (le_of_eq (hy.1 i).2))
    simp only [Set.mem_iUnion, Metric.mem_ball] at hi
    obtain ⟨z, hz, hdist⟩ := hi
    exact ⟨⟨z, hz⟩, hdist⟩
  choose f hf using assign
  have injective : Function.Injective f := by
    intro i j heq
    by_contra hne
    have hi := hf i
    have hj := hf j
    rw [heq] at hi
    have htriangle := dist_triangle (y i) (f j : EuclideanSpace ℝ (Fin (n + 1))) (y j)
    rw [dist_comm (f j : EuclideanSpace ℝ (Fin (n + 1))) (y j)] at htriangle
    linarith [hy.2 i j hne]
  simpa using Fintype.card_le_of_injective f injective

theorem restrict_config {n k m : ℕ} {y : Fin k → EuclideanSpace ℝ (Fin (n + 1))}
    (hy : IsConfig n k y) (hm : m ≤ k) :
    IsConfig n m (fun i => y (Fin.castLE hm i)) := by
  exact ⟨fun i => hy.1 _, fun _ _ hne => hy.2 _ _ (fun h => hne (Fin.castLE_injective hm h))⟩

theorem config_upper {n m : ℕ}
    (h : ¬ ∃ y : Fin (m + 1) → EuclideanSpace ℝ (Fin (n + 1)), IsConfig n (m + 1) y) :
    B n ≤ m := by
  apply csSup_le
  · exact ⟨0, fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  · rintro k ⟨y, hy⟩
    by_contra! hlt
    exact h ⟨_, restrict_config hy hlt⟩

theorem normalized_config {n k : ℕ}
    {y : Fin k → EuclideanSpace ℝ (Fin (n + 1))} (hy : IsConfig n k y) :
    ∃ x : Fin k → Fin (n + 1) → ℝ,
      (∀ i, 0 ≤ x i 0 ∧ ∑ j, x i j ^ 2 = 1) ∧
      ∀ i j, i ≠ j → ∑ l, x i l * x j l ≤ 1 / 2 := by
  let x (i : Fin k) (j : Fin (n + 1)) := (y i j - c n j) / 2
  have c0 : c n 0 = 1 := by simp [c]
  have diffSquares (u v : EuclideanSpace ℝ (Fin (n + 1))) :
      dist u v ^ 2 = ∑ j, (u j - v j) ^ 2 := by
    simp [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]
  have scaled (i : Fin k) (v : EuclideanSpace ℝ (Fin (n + 1))) :
      ∑ l, ((y i l - v l) / 2) ^ 2 = dist (y i) v ^ 2 / 4 := by
    rw [diffSquares, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have normOne (i : Fin k) : ∑ j, x i j ^ 2 = 1 := by
    change ∑ j, ((y i j - c n j) / 2) ^ 2 = 1
    rw [scaled, (hy.1 i).2]
    norm_num
  refine ⟨x, fun i => ⟨?_, normOne i⟩, ?_⟩
  · dsimp [x]
    rw [c0]
    linarith [(hy.1 i).1]
  · intro i j hij
    have hsep : (1 : ℝ) ≤ ∑ l, (x i l - x j l) ^ 2 := by
      have heq : (∑ l, (x i l - x j l) ^ 2) = dist (y i) (y j) ^ 2 / 4 := by
        rw [← scaled]
        apply Finset.sum_congr rfl
        intro l _
        dsimp [x]
        ring
      rw [heq]
      nlinarith [hy.2 i j hij, sq_nonneg (dist (y i) (y j) - 2)]
    have hsum : (∑ l, (x i l - x j l) ^ 2) =
        (∑ l, x i l ^ 2) + (∑ l, x j l ^ 2) - 2 * ∑ l, x i l * x j l := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hsum, normOne, normOne] at hsep
    linarith

theorem config_of_scaled {n k : ℕ} {m : ℝ} (hm : 0 < m)
    (x : Fin k → Fin (n + 1) → ℝ)
    (hsize : ∀ i, 0 ≤ x i 0 ∧ ∑ j, x i j ^ 2 = m)
    (hsep : ∀ i j, i ≠ j → m ≤ ∑ l, (x i l - x j l) ^ 2) :
    ∃ y : Fin k → EuclideanSpace ℝ (Fin (n + 1)), IsConfig n k y := by
  let s := Real.sqrt (4 / m)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 4 / m := Real.sq_sqrt (by positivity)
  let y (i : Fin k) : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (fun j => c n j + s * x i j)
  have scaled_dist (u v : EuclideanSpace ℝ (Fin (n + 1))) (d : Fin (n + 1) → ℝ)
      (hd : ∀ j, u j - v j = s * d j) :
      dist u v ^ 2 = (4 / m) * ∑ j, d j ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Finset.mul_sum]
    simp only [Real.dist_eq, sq_abs, hd, mul_pow, hs2]
  refine ⟨y, ⟨?_, ?_⟩⟩
  · intro i
    constructor
    · change 1 ≤ c n 0 + s * x i 0
      have hc : c n 0 = 1 := by simp [c]
      rw [hc]
      linarith [mul_nonneg hs0 (hsize i).1]
    · have hd := scaled_dist (y i) (c n) (x i) (by
        intro j
        change c n j + s * x i j - c n j = _
        ring)
      rw [(hsize i).2, div_mul_cancel₀ _ hm.ne'] at hd
      nlinarith [dist_nonneg (x := y i) (y := c n)]
  · intro i j hij
    have hd := scaled_dist (y i) (y j) (fun l => x i l - x j l) (by
      intro l
      change c n l + s * x i l - (c n l + s * x j l) = _
      ring)
    have hsq : (4 : ℝ) ≤ dist (y i) (y j) ^ 2 := by
      rw [hd]
      calc
        (4 : ℝ) = (4 / m) * m := (div_mul_cancel₀ _ hm.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsep i j hij) (by positivity)
    by_contra! hlt
    nlinarith [dist_nonneg (x := y i) (y := y j)]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem five_lower : 32 ≤ a 5 := by
  -- The D₅ roots with nonnegative first coordinate.
  let roots (i : Fin 32) (j : Fin 5) : ℤ :=
    let supports : Fin 10 → Fin 5 × Fin 5 :=
      ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
    let index := if i.val < 8 then i.val / 2 else 4 + (i.val - 8) / 4
    let support := supports (Fin.ofNat 10 index)
    if j = support.1 then
      if i.val < 8 ∨ i.val % 4 < 2 then 1 else -1
    else if j = support.2 then
      if i.val % 2 = 0 then 1 else -1
    else 0
  have rootSize : ∀ i : Fin 32, 0 ≤ roots i 0 ∧ ∑ j : Fin 5, roots i j ^ 2 = 2 := by
    dsimp only [roots]
    decide
  have rootSeparation :
      ∀ i j : Fin 32, i ≠ j → 2 ≤ ∑ k : Fin 5, (roots i k - roots j k) ^ 2 := by
    dsimp only [roots]
    decide
  apply le_csSup (config_bdd 4)
  apply config_of_scaled (m := 2) (by norm_num) (fun i j => (roots i j : ℝ))
  · intro i
    constructor
    · exact_mod_cast (rootSize i).1
    · exact_mod_cast (rootSize i).2
  · intro i j hij
    exact_mod_cast rootSeparation i j hij

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a127081.main := by
  intro h1 h2 h3
  change B 4 = 32 ∧ B 23 = 144855
  constructor
  · refine le_antisymm (config_upper ?_) five_lower
    rintro ⟨y, hy⟩
    exact h1 (normalized_config hy)
  · refine le_antisymm (config_upper ?_) (le_csSup (config_bdd 23) ?_)
    · rintro ⟨y, hy⟩
      exact h3 (normalized_config hy)
    · obtain ⟨x, hsize, hsep⟩ := h2
      let v (i : Fin 144855) (j : Fin 24) : ℝ := x i j
      let orient (z : Fin 24 → ℝ) : Fin 24 → ℝ :=
        Fin.cases (z 0 + z 1) (Fin.cases (z 0 - z 1) (fun l => Real.sqrt 2 * z l.succ.succ))
      have orient_dist (u w : Fin 24 → ℝ) :
          ∑ l, (orient u l - orient w l) ^ 2 = 2 * ∑ l, (u l - w l) ^ 2 := by
        conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [orient, Fin.cases_zero, Fin.cases_succ]
        have hsucc : (0 : Fin 23).succ = 1 := rfl
        rw [hsucc]
        have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have htail (j : Fin 22) :
            (Real.sqrt 2 * u j.succ.succ - Real.sqrt 2 * w j.succ.succ) ^ 2 =
              2 * (u j.succ.succ - w j.succ.succ) ^ 2 := by
          rw [← mul_sub, mul_pow, hs]
        simp_rw [htail]
        rw [← Finset.mul_sum]
        ring
      have orient_norm (u : Fin 24 → ℝ) :
          ∑ l, orient u l ^ 2 = 2 * ∑ l, u l ^ 2 := by
        have hz (l : Fin 24) : orient (fun _ => 0) l = 0 := by
          refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) l <;>
            simp only [orient, Fin.cases_zero, Fin.cases_succ, add_zero, sub_zero, mul_zero]
        simpa only [hz, sub_zero] using orient_dist u (fun _ => 0)
      apply config_of_scaled (m := 64) (by norm_num) (fun i => orient (v i))
      · intro i
        have h0 : 0 ≤ v i 0 + v i 1 := by
          dsimp [v]
          exact_mod_cast (hsize i).1
        have hnorm : ∑ j, v i j ^ 2 = 32 := by
          dsimp [v]
          exact_mod_cast (hsize i).2
        refine ⟨h0, ?_⟩
        rw [orient_norm, hnorm]
        norm_num
      · intro i j hij
        have h : (32 : ℝ) ≤ ∑ l, (v i l - v j l) ^ 2 := by
          dsimp [v]
          exact_mod_cast hsep i j hij
        rw [orient_dist]
        linarith

end OMA.R_oeis_a127081_R1
