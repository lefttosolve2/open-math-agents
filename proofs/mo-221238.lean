import OMAStatements.S_mo_221238

/-!
# Proof for MO #221238

Source: https://mathoverflow.net/questions/221238
-/

namespace MO221238Proof

open OMA.S_mo_221238

private lemma openBox_subset_closedBox (m : ℕ) : openBox m ⊆ closedBox m := by
  intro x hx j
  exact ⟨(hx j).1.le, (hx j).2.le⟩

private lemma closedBox_eq_pi (m : ℕ) :
    closedBox m = Set.univ.pi (fun _ : Fin m => Set.Icc (-2 : ℝ) 2) := by
  ext x
  exact ⟨fun h j _ => h j, fun h j => h j (Set.mem_univ j)⟩

private lemma closedBox_convex (m : ℕ) : Convex ℝ (closedBox m) := by
  rw [closedBox_eq_pi]
  exact convex_pi fun _ _ => convex_Icc (-2 : ℝ) 2

private lemma closedBox_compact (m : ℕ) : IsCompact (closedBox m) := by
  rw [closedBox_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma closedBox_nonempty (m : ℕ) : (closedBox m).Nonempty := by
  refine ⟨0, fun j => ?_⟩
  norm_num

private lemma continuous_sqDist {m : ℕ} (y : Fin m → ℝ) :
    Continuous (fun x : Fin m → ℝ => sqDist x y) := by
  unfold sqDist
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).sub continuous_const).pow 2

private lemma continuous_finset_inf' {ι : Type*} [DecidableEq ι] {X : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert a t).inf' hs (fun i => f i x)) =
          (fun x => min (f a x) (t.inf' ht (fun i => f i x))) := by
        ext x
        rw [Finset.inf'_insert ht]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_insert_self a ∅)

private lemma continuous_minSqDist {m : ℕ} (p : Fin (m + 1) → Fin m → ℝ) :
    Continuous (minSqDist p) :=
  continuous_finset_inf' Finset.univ Finset.univ_nonempty
    (fun i x => sqDist x (p i)) (fun i _ => continuous_sqDist (p i))

/-- Algebraic linearization of the power-cell inequality. -/
private lemma powerCell_ineq_iff {m : ℕ} (x a b : Fin m → ℝ) (ca cb : ℝ) :
    sqDist x a + ca ≤ sqDist x b + cb ↔
      2 * ∑ j : Fin m, (b j - a j) * x j ≤
        (∑ j : Fin m, b j ^ 2) - (∑ j : Fin m, a j ^ 2) + cb - ca := by
  unfold sqDist
  have hdiff :
      (∑ j : Fin m, (x j - b j) ^ 2) - (∑ j : Fin m, (x j - a j) ^ 2) =
        (∑ j : Fin m, b j ^ 2) - (∑ j : Fin m, a j ^ 2) -
          2 * ∑ j : Fin m, (b j - a j) * x j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  constructor <;> intro h <;> linarith

private lemma powerCell_eq_linear {m : ℕ} (p : Fin (m + 1) → Fin m → ℝ) (q : Fin (m + 1) → ℝ)
    (t : ℝ) (i : Fin (m + 1)) :
    powerCell p q t i =
      {x ∈ closedBox m | ∀ k : Fin (m + 1),
        2 * ∑ j : Fin m, (p k j - p i j) * x j ≤
          (∑ j : Fin m, p k j ^ 2) - (∑ j : Fin m, p i j ^ 2) +
            (t - q k) ^ 2 - (t - q i) ^ 2} := by
  ext x
  simp only [powerCell, Set.mem_ofPred_eq]
  exact and_congr_right fun _ => forall_congr' fun k =>
    powerCell_ineq_iff x (p i) (p k) ((t - q i) ^ 2) ((t - q k) ^ 2)

private lemma powerCell_convex {m : ℕ} (p : Fin (m + 1) → Fin m → ℝ) (q : Fin (m + 1) → ℝ)
    (t : ℝ) (i : Fin (m + 1)) : Convex ℝ (powerCell p q t i) := by
  rw [powerCell_eq_linear]
  intro x hx y hy a b ha hb hab
  refine ⟨closedBox_convex m hx.1 hy.1 ha hb hab, fun k => ?_⟩
  have hxk := hx.2 k
  have hyk := hy.2 k
  have hlin :
      2 * ∑ j : Fin m, (p k j - p i j) * (a • x + b • y) j =
        a * (2 * ∑ j : Fin m, (p k j - p i j) * x j) +
        b * (2 * ∑ j : Fin m, (p k j - p i j) * y j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hlin]
  have h1 := mul_le_mul_of_nonneg_left hxk ha
  have h2 := mul_le_mul_of_nonneg_left hyk hb
  set R := (∑ j : Fin m, p k j ^ 2) - (∑ j : Fin m, p i j ^ 2) +
    (t - q k) ^ 2 - (t - q i) ^ 2
  have hR : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
  linarith

private lemma powerCell_compact {m : ℕ} (p : Fin (m + 1) → Fin m → ℝ) (q : Fin (m + 1) → ℝ)
    (t : ℝ) (i : Fin (m + 1)) : IsCompact (powerCell p q t i) := by
  have hclosed : IsClosed
      {x : Fin m → ℝ | ∀ k : Fin (m + 1),
        sqDist x (p i) + (t - q i) ^ 2 ≤ sqDist x (p k) + (t - q k) ^ 2} := by
    have heq :
        {x : Fin m → ℝ | ∀ k : Fin (m + 1),
          sqDist x (p i) + (t - q i) ^ 2 ≤ sqDist x (p k) + (t - q k) ^ 2} =
        ⋂ k : Fin (m + 1),
          {x : Fin m → ℝ |
            sqDist x (p i) + (t - q i) ^ 2 ≤ sqDist x (p k) + (t - q k) ^ 2} := by
      ext x
      simp
    rw [heq]
    exact isClosed_iInter fun k =>
      isClosed_le ((continuous_sqDist (p i)).add continuous_const)
        ((continuous_sqDist (p k)).add continuous_const)
  exact (closedBox_compact m).inter_right hclosed

private lemma closedBox_eq_iUnion_powerCell {m : ℕ} (p : Fin (m + 1) → Fin m → ℝ)
    (q : Fin (m + 1) → ℝ) (t : ℝ) :
    closedBox m = ⋃ i : Fin (m + 1), powerCell p q t i := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_min_image Finset.univ
        (fun k : Fin (m + 1) => sqDist x (p k) + (t - q k) ^ 2) Finset.univ_nonempty
    exact Set.mem_iUnion.2 ⟨i, hx, fun k => hi k (Finset.mem_univ k)⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact hi.1

/-- Strict convexity of `x ↦ sqDist x y + c`: every global maximizer over any set `A` is an
extreme point of `A`. -/
private lemma isMaxOn_sqDist_mem_extremePoints {m : ℕ} {A : Set (Fin m → ℝ)}
    {x y : Fin m → ℝ} {c : ℝ} (hxA : x ∈ A)
    (hmax : IsMaxOn (fun z => sqDist z y + c) A x) :
    x ∈ A.extremePoints ℝ := by
  rw [mem_extremePoints_iff_forall_segment]
  refine ⟨hxA, fun x₁ hx₁ x₂ hx₂ hxseg => ?_⟩
  rcases hxseg with ⟨a, b, ha, hb, hab, hcomb⟩
  by_cases ha0 : a = 0
  · right
    have hb1 : b = 1 := by linarith
    simpa [ha0, hb1] using hcomb
  · by_cases hb0 : b = 0
    · left
      have ha1 : a = 1 := by linarith
      simpa [ha1, hb0] using hcomb
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have h1 : sqDist x₁ y ≤ sqDist x y := by
        have := isMaxOn_iff.1 hmax x₁ hx₁
        linarith
      have h2 : sqDist x₂ y ≤ sqDist x y := by
        have := isMaxOn_iff.1 hmax x₂ hx₂
        linarith
      have hident :
          a * sqDist x₁ y + b * sqDist x₂ y - sqDist x y =
            a * b * ∑ j : Fin m, (x₁ j - x₂ j) ^ 2 := by
        unfold sqDist
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : a * x₁ j + b * x₂ j = x j := by
          have := congrFun hcomb j
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
        have hsub : x j = a * x₁ j + b * x₂ j := hj.symm
        rw [hsub]
        have h1' : b = 1 - a := by linarith
        rw [h1']
        ring
      have hle : a * b * ∑ j : Fin m, (x₁ j - x₂ j) ^ 2 ≤ 0 := by
        rw [← hident]
        have h1a := mul_le_mul_of_nonneg_left h1 ha
        have h2b := mul_le_mul_of_nonneg_left h2 hb
        have h3 : a * sqDist x y + b * sqDist x y = sqDist x y := by
          rw [← add_mul, hab, one_mul]
        linarith
      have hsum_nonneg : 0 ≤ ∑ j : Fin m, (x₁ j - x₂ j) ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hsum_zero : ∑ j : Fin m, (x₁ j - x₂ j) ^ 2 = 0 := by
        nlinarith [mul_pos ha_pos hb_pos]
      have hcoords : ∀ j : Fin m, x₁ j = x₂ j := by
        intro j
        have hsq : (x₁ j - x₂ j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).1 hsum_zero j
            (Finset.mem_univ j)
        linarith [sq_eq_zero_iff.1 hsq]
      have h12 : x₁ = x₂ := funext hcoords
      left
      ext j
      have hj := congrFun hcomb j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
      rw [← h12] at hj
      have h1' : a * x₁ j + b * x₁ j = x₁ j := by rw [← add_mul, hab, one_mul]
      linarith

/-- Part 1: General power-diagram extreme-point equivalence on `closedBox m`. -/
private lemma general_powerCell_feasibility_iff {m : ℕ} (p : Fin (m + 1) → Fin m → ℝ)
    (q : Fin (m + 1) → ℝ) (t : ℝ) :
    (∃ x ∈ closedBox m, ∀ i : Fin (m + 1), 4 ≤ sqDist x (p i) + (t - q i) ^ 2) ↔
      ∃ i : Fin (m + 1), ∃ x ∈ (powerCell p q t i).extremePoints ℝ,
        4 ≤ sqDist x (p i) + (t - q i) ^ 2 := by
  constructor
  · rintro ⟨x, hxB, hxfeas⟩
    have hxU : x ∈ ⋃ i : Fin (m + 1), powerCell p q t i := by
      rw [← closedBox_eq_iUnion_powerCell p q t]
      exact hxB
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hxU
    have hcont : ContinuousOn (fun z => sqDist z (p i) + (t - q i) ^ 2) (powerCell p q t i) :=
      ((continuous_sqDist (p i)).add continuous_const).continuousOn
    obtain ⟨xstar, hxstar_mem, hxstar_max⟩ :=
      (powerCell_compact p q t i).exists_isMaxOn ⟨x, hxi⟩ hcont
    refine ⟨i, xstar, isMaxOn_sqDist_mem_extremePoints hxstar_mem hxstar_max, ?_⟩
    exact (hxfeas i).trans (hxstar_max hxi)
  · rintro ⟨i, x, hxext, hxi⟩
    have hxcell : x ∈ powerCell p q t i := (mem_extremePoints_iff_forall_segment.1 hxext).1
    refine ⟨x, hxcell.1, fun k => hxi.trans (hxcell.2 k)⟩

/-- For `1 ≤ m`, there exists a point in `openBox m` avoiding all `m + 1` sites, so
`minSqDist p x > 0`. -/
private lemma exists_pos_minSqDist_openBox {m : ℕ} (hm : 1 ≤ m)
    (p : Fin (m + 1) → Fin m → ℝ) :
    ∃ x ∈ openBox m, 0 < minSqDist p x := by
  let j0 : Fin m := ⟨0, hm⟩
  let f : Fin (m + 2) → ℝ := fun k => ((k : ℕ) + 1 : ℝ) / (m + 3 : ℝ)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hm3 : (0 : ℝ) < (m + 3 : ℝ) := by positivity
    have h1 : ((a : ℕ) + 1 : ℝ) = ((b : ℕ) + 1 : ℝ) := by
      have := congrArg (· * (m + 3 : ℝ)) hab
      simp only [f] at this
      rwa [div_mul_cancel₀ _ (ne_of_gt hm3), div_mul_cancel₀ _ (ne_of_gt hm3)] at this
    have h2 : (a : ℕ) = (b : ℕ) := by
      exact_mod_cast (by linarith : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ))
    exact Fin.ext h2
  let S : Finset ℝ := Finset.univ.image (fun i : Fin (m + 1) => p i j0)
  have hnot_sub : ¬ Finset.univ.image f ⊆ S := by
    intro hsub
    have hle := Finset.card_le_card hsub
    have hcard_f : (Finset.univ.image f).card = m + 2 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hcard_S : S.card ≤ m + 1 :=
      (Finset.card_image_le).trans (by simp)
    omega
  obtain ⟨v, hv_im, hv_notS⟩ := Finset.not_subset.1 hnot_sub
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv_im
  refine ⟨fun _ => f k, ?_, ?_⟩
  · intro j
    have hm3 : (0 : ℝ) < (m + 3 : ℝ) := by positivity
    have hk_lt : ((k : ℕ) + 1 : ℝ) < (m + 3 : ℝ) := by
      have : (k : ℕ) < m + 2 := k.isLt
      exact_mod_cast (by omega : (k : ℕ) + 1 < m + 3)
    have hfk_pos : 0 < f k := div_pos (by positivity) hm3
    have hfk_lt1 : f k < 1 := (div_lt_one hm3).2 hk_lt
    exact ⟨by linarith, by linarith⟩
  · unfold minSqDist
    rw [Finset.lt_inf'_iff]
    intro i _
    have hne : f k ≠ p i j0 := by
      intro heq
      apply hv_notS
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, heq.symm⟩
    have hpos : 0 < (f k - p i j0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
    have hle : (f k - p i j0) ^ 2 ≤ sqDist (fun _ => f k) (p i) := by
      unfold sqDist
      exact Finset.single_le_sum (f := fun j : Fin m => (f k - p i j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j0)
    exact lt_of_lt_of_le hpos hle

/-- Part 2: Exact lower-triangular (`q = 0`) Voronoi extreme-point attainment and optimal value. -/
private lemma lower_triangular_reduction {m : ℕ} (hm : 1 ≤ m)
    (p : Fin (m + 1) → Fin m → ℝ) :
    let M := sSup (minSqDist p '' closedBox m)
    (∃ i : Fin (m + 1), ∃ x ∈ (powerCell p 0 0 i).extremePoints ℝ, minSqDist p x = M) ∧
    0 < M ∧
    {t : ℝ | ∃ x, Feasible p 0 x t}.Nonempty ∧
    sInf {t : ℝ | ∃ x, Feasible p 0 x t} = Real.sqrt (max 0 (4 - M)) := by
  intro M
  obtain ⟨y₀, hy₀B, hy₀_max⟩ :=
    (closedBox_compact m).exists_isMaxOn (closedBox_nonempty m) (continuous_minSqDist p).continuousOn
  have hM_eq : M = minSqDist p y₀ := by
    apply le_antisymm
    · refine csSup_le ((closedBox_nonempty m).image (minSqDist p)) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hy₀_max hx
    · refine le_csSup ?_ ⟨y₀, hy₀B, rfl⟩
      exact ⟨minSqDist p y₀, fun _ ⟨x, hx, hfx⟩ => hfx ▸ hy₀_max hx⟩
  have hy₀U : y₀ ∈ ⋃ i : Fin (m + 1), powerCell p 0 0 i := by
    rw [← closedBox_eq_iUnion_powerCell p 0 0]
    exact hy₀B
  obtain ⟨i₀, hy₀_cell⟩ := Set.mem_iUnion.1 hy₀U
  have hmin_eq_on_cell : ∀ x ∈ powerCell p 0 0 i₀, minSqDist p x = sqDist x (p i₀) := by
    intro x hx
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ i₀)
    · refine Finset.le_inf' _ _ fun k _ => ?_
      have := hx.2 k
      simpa using this
  obtain ⟨xstar, hxstar_mem, hxstar_max⟩ :=
    (powerCell_compact p 0 0 i₀).exists_isMaxOn ⟨y₀, hy₀_cell⟩
      (show ContinuousOn (fun z => sqDist z (p i₀) + (0 : ℝ)) (powerCell p 0 0 i₀) from
        ((continuous_sqDist (p i₀)).add continuous_const).continuousOn)
  have hxstar_ext : xstar ∈ (powerCell p 0 0 i₀).extremePoints ℝ :=
    isMaxOn_sqDist_mem_extremePoints hxstar_mem hxstar_max
  have hxstar_val : minSqDist p xstar = M := by
    rw [hM_eq]
    apply le_antisymm
    · exact hy₀_max hxstar_mem.1
    · rw [hmin_eq_on_cell xstar hxstar_mem, hmin_eq_on_cell y₀ hy₀_cell]
      have := hxstar_max hy₀_cell
      simpa using this
  obtain ⟨x₀, hx₀_open, hx₀_pos⟩ := exists_pos_minSqDist_openBox hm p
  have hM_pos : 0 < M := by
    rw [hM_eq]
    exact lt_of_lt_of_le hx₀_pos (hy₀_max (openBox_subset_closedBox m hx₀_open))
  have happrox : ∀ c < M, ∃ x ∈ openBox m, c < minSqDist p x := by
    intro c hc
    let γ : ℝ → (Fin m → ℝ) := fun r j => (1 - r) * y₀ j
    have hγ_cont : Continuous γ :=
      continuous_pi fun j => (continuous_const.sub continuous_id).mul continuous_const
    have hh_cont : Continuous (fun r => minSqDist p (γ r)) :=
      (continuous_minSqDist p).comp hγ_cont
    have hh0 : minSqDist p (γ 0) = M := by
      have : γ 0 = y₀ := by ext j; simp [γ]
      rw [this, hM_eq]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hh_cont.continuousAt (M - c) (by linarith)
    let r : ℝ := min (1 / 2 : ℝ) (δ / 2)
    have hr_pos : 0 < r := lt_min (by norm_num) (by linarith)
    have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hr_ltδ : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hdist := hδ hr_ltδ
    rw [hh0, Real.dist_eq] at hdist
    refine ⟨γ r, ?_, ?_⟩
    · intro j
      have hyj := hy₀B j
      have h1r_pos : 0 < 1 - r := by linarith
      have h1r_lt1 : 1 - r < 1 := by linarith
      constructor <;> nlinarith
    · linarith [(abs_lt.1 hdist).1]
  set tstar : ℝ := Real.sqrt (max 0 (4 - M))
  have htstar_nonneg : 0 ≤ tstar := Real.sqrt_nonneg _
  have htstar_lt2 : tstar < 2 := by
    have hlt4 : max 0 (4 - M) < 4 := max_lt (by norm_num) (by linarith)
    have : Real.sqrt (max 0 (4 - M)) < Real.sqrt 4 :=
      Real.sqrt_lt_sqrt (le_max_left _ _) hlt4
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hlower : ∀ t ∈ {t : ℝ | ∃ x, Feasible p 0 x t}, tstar ≤ t := by
    rintro t ⟨x, hxopen, ht0, -, hfeas⟩
    have hgx_le_M : minSqDist p x ≤ M := by
      rw [hM_eq]
      exact hy₀_max (openBox_subset_closedBox m hxopen)
    have h4_le : 4 - minSqDist p x ≤ t ^ 2 := by
      have hle_inf : 4 - t ^ 2 ≤ minSqDist p x := by
        unfold minSqDist
        refine Finset.le_inf' _ _ fun i _ => ?_
        have := hfeas i
        simp only [Pi.zero_apply, sub_zero] at this
        linarith
      linarith
    have hmax_le : max 0 (4 - M) ≤ t ^ 2 :=
      max_le (sq_nonneg t) (by linarith)
    have := Real.sqrt_le_sqrt hmax_le
    rwa [Real.sqrt_sq ht0.le] at this
  have hupper : ∀ w, tstar < w → ∃ t ∈ {t : ℝ | ∃ x, Feasible p 0 x t}, t < w := by
    intro w hw
    let t : ℝ := (tstar + min 2 w) / 2
    have ht_def : t = (tstar + min 2 w) / 2 := rfl
    have hmin_gt : tstar < min 2 w := lt_min htstar_lt2 hw
    have ht_gt : tstar < t := by linarith
    have ht_lt_min : t < min 2 w := by linarith
    have ht_lt2 : t < 2 := lt_of_lt_of_le ht_lt_min (min_le_left _ _)
    have ht_ltw : t < w := lt_of_lt_of_le ht_lt_min (min_le_right _ _)
    have ht_pos : 0 < t := lt_of_le_of_lt htstar_nonneg ht_gt
    have htstar_sq : tstar ^ 2 = max 0 (4 - M) := Real.sq_sqrt (le_max_left _ _)
    have hsq_gt : 4 - M < t ^ 2 := by
      have h1 : tstar ^ 2 < t ^ 2 := by nlinarith
      have h2 : 4 - M ≤ max 0 (4 - M) := le_max_right _ _
      linarith
    obtain ⟨x, hxopen, hgx⟩ := happrox (4 - t ^ 2) (by linarith)
    refine ⟨t, ⟨x, hxopen, ht_pos, ht_lt2, fun i => ?_⟩, ht_ltw⟩
    have hi : minSqDist p x ≤ sqDist x (p i) := Finset.inf'_le _ (Finset.mem_univ i)
    simp only [Pi.zero_apply, sub_zero]
    linarith
  have hnonempty : {t : ℝ | ∃ x, Feasible p 0 x t}.Nonempty := by
    obtain ⟨t, ht, -⟩ := hupper 2 htstar_lt2
    exact ⟨t, ht⟩
  have hinf : sInf {t : ℝ | ∃ x, Feasible p 0 x t} = tstar := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨t, ht, hlt⟩ := hupper (tstar + ε) (by linarith)
      exact (csInf_le ⟨tstar, hlower⟩ ht).trans hlt.le
    · exact le_csInf hnonempty hlower
  exact ⟨⟨i₀, xstar, hxstar_ext, hxstar_val⟩, hM_pos, hnonempty, hinf⟩

/-- Part 3: Closed-form `d = 2` base case on the full open box `(-2, 2)`. -/
private lemma base_case_d2_open :
    sInf {t : ℝ | ∃ x, Feasible baseSites2 0 x t} = 0 := by
  have hlower : ∀ t ∈ {t : ℝ | ∃ x, Feasible baseSites2 0 x t}, (0 : ℝ) ≤ t := by
    rintro t ⟨x, -, ht0, -, -⟩
    exact ht0.le
  have hupper : ∀ ε > (0 : ℝ), ∃ t ∈ {t : ℝ | ∃ x, Feasible baseSites2 0 x t}, t < ε := by
    intro ε hε
    let t : ℝ := min (1 : ℝ) (ε / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have ht_lt2 : t < 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht_ltε : t < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let x₀ : ℝ := -(2 - t ^ 2 / 4)
    have hx₀_def : x₀ = -(2 - t ^ 2 / 4) := rfl
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have hx₀_gt : -2 < x₀ := by nlinarith
    have hx₀_lt : x₀ < 2 := by nlinarith
    refine ⟨t, ⟨fun _ => x₀, ?_, ht_pos, ht_lt2, fun i => ?_⟩, ht_ltε⟩
    · intro j
      exact ⟨hx₀_gt, hx₀_lt⟩
    · fin_cases i
      · simp [sqDist, baseSites2]
        nlinarith [sq_nonneg (t ^ 2)]
      · simp [sqDist, baseSites2]
        nlinarith [sq_nonneg (t ^ 2)]
  have hnonempty : {t : ℝ | ∃ x, Feasible baseSites2 0 x t}.Nonempty := by
    obtain ⟨t, ht, -⟩ := hupper 1 (by norm_num)
    exact ⟨t, ht⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨t, ht, hlt⟩ := hupper ε hε
    have := csInf_le ⟨0, hlower⟩ ht
    linarith
  · exact le_csInf hnonempty hlower

/-- Part 4: Closed-form `d = 2` base case under the positivity condition `x 0 > 0`. -/
private lemma base_case_d2_pos :
    (∀ x t, 0 < x 0 → Feasible baseSites2 0 x t → Real.sqrt 3 ≤ t) ∧
      Feasible baseSites2 0 (fun _ => 1) (Real.sqrt 3) := by
  constructor
  · intro x t hxpos ⟨hxopen, ht0, _, hfeas⟩
    have hxlt2 : x 0 < 2 := (hxopen 0).2
    have h0 := hfeas 0
    have h1 := hfeas 1
    simp [sqDist, baseSites2] at h0 h1
    have h3 : 3 ≤ t ^ 2 := by
      by_cases hx1 : x 0 ≤ 1
      · nlinarith
      · nlinarith
    have := Real.sqrt_le_sqrt h3
    rwa [Real.sqrt_sq ht0.le] at this
  · refine ⟨fun j => by norm_num, Real.sqrt_pos.2 (by norm_num), ?_, fun i => ?_⟩
    · have : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    · fin_cases i
      · simp [sqDist, baseSites2]
        norm_num
      · simp [sqDist, baseSites2]
        norm_num

end MO221238Proof

theorem OMA.solution : type_of% @OMA.S_mo_221238.main := by
  refine ⟨fun m p q t => ?_, fun m hm p => MO221238Proof.lower_triangular_reduction hm p,
    MO221238Proof.base_case_d2_open, MO221238Proof.base_case_d2_pos⟩
  exact ⟨MO221238Proof.powerCell_eq_linear p q t,
    fun i => ⟨MO221238Proof.powerCell_convex p q t i, MO221238Proof.powerCell_compact p q t i⟩,
    MO221238Proof.closedBox_eq_iUnion_powerCell p q t,
    MO221238Proof.general_powerCell_feasibility_iff p q t⟩
