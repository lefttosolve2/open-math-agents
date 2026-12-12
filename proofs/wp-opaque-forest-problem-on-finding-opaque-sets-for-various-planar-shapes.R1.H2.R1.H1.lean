import OMAReductions.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1_H2_R1

open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal

namespace OpaqueSquare

private theorem finite_variations_le {α E F G : Type*} [LinearOrder α]
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] [PseudoEMetricSpace G]
    (γ : α → E) (f : α → F) (g : α → G) (K : ℝ≥0∞)
    (h : ∀ x y, edist (f x) (f y) + edist (g x) (g y) ≤ K * edist (γ x) (γ y))
    (s : Finset α) :
    eVariationOn f (s : Set α) + eVariationOn g (s : Set α) ≤ K * eVariationOn γ Set.univ := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  have hcard := Finset.card_pos.2 hs
  let u : ℕ → α := fun n => s.orderEmbOfFin rfl ⟨min n (s.card - 1), by omega⟩
  have hu : Monotone u := fun _ _ hij =>
    (s.orderEmbOfFin rfl).monotone (min_le_min hij le_rfl)
  have hs' : (s : Set α) = u '' Set.Iic (s.card - 1) := by
    ext
    simp only [← s.range_orderEmbOfFin rfl, Set.mem_image, Set.mem_Iic, Set.mem_range, u]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, by omega,
        congrArg (s.orderEmbOfFin rfl) (Fin.ext (min_eq_left (by omega)))⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by omega⟩, congrArg (s.orderEmbOfFin rfl) (Fin.ext (min_eq_left hi).symm)⟩
  rw [hs', eVariationOn.image_range_of_monotone f hu, eVariationOn.image_range_of_monotone g hu,
    ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range (s.card - 1), K * edist (γ (u i)) (γ (u (i + 1))) :=
      Finset.sum_le_sum fun i _ => h (u i) (u (i + 1))
    _ = K * ∑ i ∈ Finset.range (s.card - 1), edist (γ (u i)) (γ (u (i + 1))) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      have hsum := eVariationOn.sum_le (f := γ) (s := Set.univ) (n := s.card - 1)
        hu (fun _ => Set.mem_univ _)
      have hsum' : (∑ i ∈ Finset.range (s.card - 1), edist (γ (u i)) (γ (u (i + 1)))) ≤
          eVariationOn γ Set.univ := by
        simpa only [edist_comm] using hsum
      gcongr

private theorem two_edist_le_variation_add_edist {α E : Type*} [LinearOrder α]
    [PseudoEMetricSpace E] (f : α → E) {s : Set α} {l a b r : α}
    (hl : l ∈ s) (ha : a ∈ s) (hb : b ∈ s) (hr : r ∈ s)
    (hla : l ≤ a) (hlb : l ≤ b) (har : a ≤ r) (hbr : b ≤ r) :
    2 * edist (f a) (f b) ≤ eVariationOn f s + edist (f r) (f l) := by
  have ordered {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hlx : l ≤ x) (hxy : x ≤ y)
      (hyr : y ≤ r) : 2 * edist (f x) (f y) ≤ eVariationOn f s + edist (f r) (f l) := by
    have legs : edist (f l) (f x) + edist (f x) (f y) + edist (f y) (f r) ≤ eVariationOn f s := by
      calc
        _ ≤ eVariationOn f (s ∩ Set.Icc l x) + eVariationOn f (s ∩ Set.Icc x y) +
            eVariationOn f (s ∩ Set.Icc y r) := by
          exact add_le_add (add_le_add
            (eVariationOn.edist_le f ⟨hl, le_rfl, hlx⟩ ⟨hx, hlx, le_rfl⟩)
            (eVariationOn.edist_le f ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩))
            (eVariationOn.edist_le f ⟨hy, le_rfl, hyr⟩ ⟨hr, hyr, le_rfl⟩)
        _ = eVariationOn f (s ∩ Set.Icc l r) := by
          rw [eVariationOn.Icc_add_Icc f hlx hxy hx,
            eVariationOn.Icc_add_Icc f (hlx.trans hxy) hyr hy]
        _ ≤ _ := eVariationOn.mono f Set.inter_subset_left
    have around : edist (f x) (f y) ≤
        edist (f l) (f x) + (edist (f r) (f l) + edist (f y) (f r)) := by
      rw [edist_comm (f l) (f x), edist_comm (f r) (f l), edist_comm (f y) (f r)]
      exact (edist_triangle (f x) (f l) (f y)).trans
        (add_le_add le_rfl (edist_triangle (f l) (f r) (f y)))
    calc
      2 * edist (f x) (f y) = edist (f x) (f y) + edist (f x) (f y) := by rw [two_mul]
      _ ≤ (edist (f l) (f x) + (edist (f r) (f l) + edist (f y) (f r))) + edist (f x) (f y) :=
        add_le_add around le_rfl
      _ = (edist (f l) (f x) + edist (f x) (f y) + edist (f y) (f r)) + edist (f r) (f l) := by
        ac_rfl
      _ ≤ _ := add_le_add legs le_rfl
  rcases le_total a b with hab | hba
  · exact ordered ha hb hla hab hbr
  · simpa only [edist_comm (f b) (f a)] using ordered hb ha hlb hba har

private theorem abs_add_add_abs_sub_le {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |x + y| + |x - y| ≤ 2 * r := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  rcases le_total 0 (x + y) with h₁ | h₁ <;> rcases le_total 0 (x - y) with h₂ | h₂
  · rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
    linarith
  · rw [abs_of_nonneg h₁, abs_of_nonpos h₂]
    linarith
  · rw [abs_of_nonpos h₁, abs_of_nonneg h₂]
    linarith
  · rw [abs_of_nonpos h₁, abs_of_nonpos h₂]
    linarith

private theorem diagonal_edist_le (x y : Plane) :
    edist (x 0 + x 1) (y 0 + y 1) + edist (x 0 - x 1) (y 0 - y 1) ≤
      2 * edist x.ofLp y.ofLp := by
  simp only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (x 0 + x 1) - (y 0 + y 1) = (x 0 - y 0) + (x 1 - y 1) by ring,
    show (x 0 - x 1) - (y 0 - y 1) = (x 0 - y 0) - (x 1 - y 1) by ring]
  exact abs_add_add_abs_sub_le (dist_le_pi_dist x.ofLp y.ofLp 0) (dist_le_pi_dist x.ofLp y.ofLp 1)

private theorem sup_variation_le_variation (γ : Arc) :
    eVariationOn (fun t => (γ t).ofLp) Set.univ ≤ eVariationOn γ Set.univ := by
  have h : LipschitzOnWith 1 (fun p : Plane => p.ofLp) Set.univ :=
    (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin 2 => ℝ)).lipschitzOnWith
  simpa only [ENNReal.coe_one, one_mul, Function.comp_def] using
    h.comp_eVariationOn_le (Set.mapsTo_univ γ Set.univ)

/-- The combined diagonal oscillations are bounded by twice the variation in the sup metric. -/
theorem diagonal_oscillations_le_two_sup_variation (γ : Arc) (a b c d : Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (|(γ a 0 + γ a 1) - (γ b 0 + γ b 1)| +
      |(γ c 0 - γ c 1) - (γ d 0 - γ d 1)|) ≤
      2 * eVariationOn (fun t => (γ t).ofLp) Set.univ := by
  classical
  let f := fun t => γ t 0 + γ t 1
  let g := fun t => γ t 0 - γ t 1
  let s : Finset (Set.Icc (0 : ℝ) 1) := {a, b, c, d}
  have hs : edist (f a) (f b) + edist (g c) (g d) ≤
      eVariationOn f (s : Set _) + eVariationOn g (s : Set _) :=
    add_le_add (eVariationOn.edist_le f (by simp [s]) (by simp [s]))
      (eVariationOn.edist_le g (by simp [s]) (by simp [s]))
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  simpa only [edist_dist, Real.dist_eq, f, g] using
    hs.trans (finite_variations_le (fun t => (γ t).ofLp) f g 2
      (fun x y => diagonal_edist_le (γ x) (γ y)) s)

/-- The combined diagonal oscillations are bounded by twice the Euclidean variation. -/
theorem diagonal_oscillations_le_two_variation (γ : Arc) (a b c d : Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (|(γ a 0 + γ a 1) - (γ b 0 + γ b 1)| +
      |(γ c 0 - γ c 1) - (γ d 0 - γ d 1)|) ≤ 2 * eVariationOn γ Set.univ := by
  refine (diagonal_oscillations_le_two_sup_variation γ a b c d).trans ?_
  gcongr
  exact sup_variation_le_variation γ

/-- Closing the arc by its endpoint chord bounds each diagonal oscillation twice. -/
theorem two_diagonal_oscillations_le_two_sup_variation_add_endpoints
    (γ : Arc) (a b c d : Set.Icc (0 : ℝ) 1) :
    2 * ENNReal.ofReal (|(γ a 0 + γ a 1) - (γ b 0 + γ b 1)| +
      |(γ c 0 - γ c 1) - (γ d 0 - γ d 1)|) ≤
      2 * eVariationOn (fun t => (γ t).ofLp) Set.univ +
        ENNReal.ofReal (|(γ 1 0 + γ 1 1) - (γ 0 0 + γ 0 1)| +
          |(γ 1 0 - γ 1 1) - (γ 0 0 - γ 0 1)|) := by
  classical
  let f := fun t => γ t 0 + γ t 1
  let g := fun t => γ t 0 - γ t 1
  let s : Finset (Set.Icc (0 : ℝ) 1) := {0, a, b, c, d, 1}
  have hf := two_edist_le_variation_add_edist f (s := (s : Set _))
    (l := 0) (a := a) (b := b) (r := 1) (by simp [s]) (by simp [s]) (by simp [s]) (by simp [s])
    unitInterval.nonneg' unitInterval.nonneg' unitInterval.le_one' unitInterval.le_one'
  have hg := two_edist_le_variation_add_edist g (s := (s : Set _))
    (l := 0) (a := c) (b := d) (r := 1) (by simp [s]) (by simp [s]) (by simp [s]) (by simp [s])
    unitInterval.nonneg' unitInterval.nonneg' unitInterval.le_one' unitInterval.le_one'
  simp only [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  suffices h : 2 * (edist (f a) (f b) + edist (g c) (g d)) ≤
      2 * eVariationOn (fun t => (γ t).ofLp) Set.univ + (edist (f 1) (f 0) + edist (g 1) (g 0)) by
    simpa only [edist_dist, Real.dist_eq, f, g] using h
  rw [mul_add]
  calc
    _ ≤ (eVariationOn f (s : Set _) + edist (f 1) (f 0)) +
        (eVariationOn g (s : Set _) + edist (g 1) (g 0)) := add_le_add hf hg
    _ = (eVariationOn f (s : Set _) + eVariationOn g (s : Set _)) +
        (edist (f 1) (f 0) + edist (g 1) (g 0)) := by ac_rfl
    _ ≤ _ := add_le_add (finite_variations_le (fun t => (γ t).ofLp) f g 2
      (fun x y => diagonal_edist_le (γ x) (γ y)) s) le_rfl

/-- The endpoint chord bound for the combined diagonal oscillations in Euclidean variation. -/
theorem two_diagonal_oscillations_le_two_variation_add_endpoints
    (γ : Arc) (a b c d : Set.Icc (0 : ℝ) 1) :
    2 * ENNReal.ofReal (|(γ a 0 + γ a 1) - (γ b 0 + γ b 1)| +
      |(γ c 0 - γ c 1) - (γ d 0 - γ d 1)|) ≤
      2 * eVariationOn γ Set.univ +
        ENNReal.ofReal (|(γ 1 0 + γ 1 1) - (γ 0 0 + γ 0 1)| +
          |(γ 1 0 - γ 1 1) - (γ 0 0 - γ 0 1)|) := by
  refine (two_diagonal_oscillations_le_two_sup_variation_add_endpoints γ a b c d).trans ?_
  gcongr
  exact sup_variation_le_variation γ

end OpaqueSquare

open scoped ENNReal
open MeasureTheory
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes

namespace OpaqueSquare

private theorem projection_width
    (f : ℕ → Set.Icc (0 : ℝ) 1 → ℝ) (hf : ∀ i, Continuous (f i)) {l u : ℝ}
    (hcover : Set.Icc l u ⊆ ⋃ i, Set.range (f i)) :
    ∃ A B : ℕ → Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal (u - l) ≤ ∑' i, ENNReal.ofReal |f i (A i) - f i (B i)| := by
  have huniv : (Set.univ : Set (Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨⟨0, by simp⟩, Set.mem_univ _⟩
  have hextrema (i : ℕ) : ∃ a b : Set.Icc (0 : ℝ) 1,
      (∀ x, f i x ≤ f i a) ∧ (∀ x, f i b ≤ f i x) := by
    obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn huniv (hf i).continuousOn
    obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMinOn huniv (hf i).continuousOn
    exact ⟨a, b, fun x => ha (Set.mem_univ x), fun x => hb (Set.mem_univ x)⟩
  choose A B hA hB using hextrema
  refine ⟨A, B, ?_⟩
  have hsub : Set.Icc l u ⊆ ⋃ i, Set.Icc (f i (B i)) (f i (A i)) := by
    intro r hr
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp (hcover hr)
    exact Set.mem_iUnion.mpr ⟨i, hB i x, hA i x⟩
  calc
    ENNReal.ofReal (u - l) = volume (Set.Icc l u) := Real.volume_Icc.symm
    _ ≤ volume (⋃ i, Set.Icc (f i (B i)) (f i (A i))) := measure_mono hsub
    _ ≤ ∑' i, volume (Set.Icc (f i (B i)) (f i (A i))) := measure_iUnion_le _
    _ = ∑' i, ENNReal.ofReal |f i (A i) - f i (B i)| := by
      simp only [Real.volume_Icc, abs_of_nonneg (sub_nonneg.mpr (hA _ _))]

private theorem sum_projection_cover (c : ℕ → Arc)
    (ho : Opaque (⋃ i, Set.range (c i))) :
    Set.Icc (0 : ℝ) 2 ⊆ ⋃ i, Set.range (fun t => c i t 0 + c i t 1) := by
  intro r hr
  let base : Plane := !₂[r / 2, r / 2]
  let direction : Plane := !₂[1, -1]
  have hd : direction ≠ 0 := by
    intro h
    have hzero := congrArg (fun p : Plane => p 0) h
    norm_num [direction, PiLp.zero_apply] at hzero
  have hb : base ∈ square := by
    have hhalf : r / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    intro j
    fin_cases j <;> exact hhalf
  obtain ⟨t, ht⟩ := ho base direction hd ⟨0, by simpa using hb⟩
  obtain ⟨i, s, hs⟩ := Set.mem_iUnion.mp ht
  refine Set.mem_iUnion.mpr ⟨i, s, ?_⟩
  change c i s 0 + c i s 1 = r
  rw [hs]
  norm_num [base, direction, PiLp.add_apply, PiLp.smul_apply]
  ring

private theorem sub_projection_cover (c : ℕ → Arc)
    (ho : Opaque (⋃ i, Set.range (c i))) :
    Set.Icc (-1 : ℝ) 1 ⊆ ⋃ i, Set.range (fun t => c i t 0 - c i t 1) := by
  intro r hr
  let base : Plane := !₂[(1 + r) / 2, (1 - r) / 2]
  let direction : Plane := !₂[1, 1]
  have hd : direction ≠ 0 := by
    intro h
    have hzero := congrArg (fun p : Plane => p 0) h
    norm_num [direction, PiLp.zero_apply] at hzero
  have hb : base ∈ square := by
    intro j
    fin_cases j
    · change (1 + r) / 2 ∈ Set.Icc (0 : ℝ) 1
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · change (1 - r) / 2 ∈ Set.Icc (0 : ℝ) 1
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  obtain ⟨t, ht⟩ := ho base direction hd ⟨0, by simpa using hb⟩
  obtain ⟨i, s, hs⟩ := Set.mem_iUnion.mp ht
  refine Set.mem_iUnion.mpr ⟨i, s, ?_⟩
  change c i s 0 - c i s 1 = r
  rw [hs]
  norm_num [base, direction, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem exists_projection_widths (c : ℕ → Arc) (hc : ∀ i, Continuous (c i))
    (ho : Opaque (⋃ i, Set.range (c i))) :
    ∃ A B C D : ℕ → Set.Icc (0 : ℝ) 1,
      (4 : ℝ≥0∞) ≤ ∑' i, ENNReal.ofReal
        (|(c i (A i) 0 + c i (A i) 1) - (c i (B i) 0 + c i (B i) 1)| +
         |(c i (C i) 0 - c i (C i) 1) - (c i (D i) 0 - c i (D i) 1)|) := by
  have hcoord (i : ℕ) (j : Fin 2) : Continuous (fun t => c i t j) :=
    (EuclideanSpace.proj j).continuous.comp (hc i)
  obtain ⟨A, B, hsum⟩ := projection_width (fun i t => c i t 0 + c i t 1)
    (fun i => (hcoord i 0).add (hcoord i 1)) (sum_projection_cover c ho)
  obtain ⟨C, D, hsub⟩ := projection_width (fun i t => c i t 0 - c i t 1)
    (fun i => (hcoord i 0).sub (hcoord i 1)) (sub_projection_cover c ho)
  refine ⟨A, B, C, D, ?_⟩
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) - 0) + ENNReal.ofReal (1 - (-1)) by norm_num]
  simp only [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ENNReal.tsum_add]
  exact add_le_add hsum hsub

end OpaqueSquare

open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
namespace OpaqueSquare

private theorem endpoint_identity (p q : Plane) :
    |(p 0 + p 1) - (q 0 + q 1)| + |(p 0 - p 1) - (q 0 - q 1)| =
    2 * max |p 0 - q 0| |p 1 - q 1| := by
  simp only [abs_eq_max_neg, max_def] <;> split_ifs <;> linarith

theorem length_displacement (c : ℕ → Arc) (hc : ∀ i, Continuous (c i))
    (ho : Opaque (⋃ i, Set.range (c i))) :
    (4 : ℝ≥0∞) ≤ totalLength c + ∑' i, ENNReal.ofReal (max |c i 1 0 - c i 0 0| |c i 1 1 - c i 0 1|) := by
  obtain ⟨A,B,C,D,hw⟩ := exists_projection_widths c hc ho
  let w (i : ℕ) := ENNReal.ofReal (|(c i (A i) 0 + c i (A i) 1) - (c i (B i) 0 + c i (B i) 1)| +
    |(c i (C i) 0 - c i (C i) 1) - (c i (D i) 0 - c i (D i) 1)|)
  let d (i : ℕ) := ENNReal.ofReal (max |c i 1 0 - c i 0 0| |c i 1 1 - c i 0 1|)
  have hstep (i : ℕ) : 2 * w i ≤ 2 * (eVariationOn (c i) Set.univ + d i) := by
    have h := two_diagonal_oscillations_le_two_variation_add_endpoints (c i) (A i) (B i) (C i) (D i)
    simpa only [w,d,endpoint_identity,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_add] using h
  change (4:ℝ≥0∞) ≤ totalLength c + ∑' i, d i
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp
  calc
    2 * (4:ℝ≥0∞) ≤ 2 * ∑' i, w i := mul_le_mul_of_nonneg_left hw (by norm_num)
    _ = ∑' i, 2 * w i := ENNReal.tsum_mul_left.symm
    _ ≤ _ := ENNReal.tsum_le_tsum hstep
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]; rfl

end OpaqueSquare

theorem OMA.solution : OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1_H2_R1.H1 := OpaqueSquare.length_displacement
