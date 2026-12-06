import OMAStatements.S_mo_351318

namespace OMA.X_mo_351318

open OMA.S_mo_351318 Filter Topology

lemma obj_add {n : ℕ} (a b x v : Fin n → ℝ) (t : ℝ) :
    objective a b (x + t • v) = objective a b x + t * linearChange a b x v +
      t ^ 2 * ∑ i, a i * v i ^ 2 := by
  unfold objective linearChange
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma stationary {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) (a b x : Fin n → ℝ)
    (hx : Feasible E f x) (hmin : ∀ y, Feasible E f y → objective a b x ≤ objective a b y) :
    Candidate E f a b x := by
  refine ⟨hx, fun v hv hz => ?_⟩
  let g : ℝ → ℝ := fun t => objective a b x + t * linearChange a b x v +
      t ^ 2 * ∑ i, a i * v i ^ 2
  have hg : HasDerivAt g (linearChange a b x v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t * linearChange a b x v) (linearChange a b x v) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (linearChange a b x v)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * ∑ i, a i * v i ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∑ i, a i * v i ^ 2))
    have h3 := (h1.const_add (objective a b x)).add h2
    rw [← add_zero (linearChange a b x v)]
    exact h3
  have hloc : IsLocalMin g 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 ≤ x i + t * v i := by
      rw [Filter.eventually_all]
      intro i
      rcases (hx.2 i).eq_or_lt with h0 | hpos
      · exact Filter.Eventually.of_forall fun t => by rw [hz i h0.symm]; simp [← h0]
      · have hc : Continuous fun t : ℝ => x i + t * v i := by fun_prop
        have := hc.continuousAt (x := 0) |>.eventually (lt_mem_nhds (a := 0) (by simpa using hpos))
        exact this.mono fun t ht => le_of_lt ht
    filter_upwards [hev] with t ht
    have hfeas : Feasible E f (x + t • v) := by
      refine ⟨?_, fun i => by simpa using ht i⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv, smul_zero, add_zero, hx.1]
    have := hmin _ hfeas
    rw [obj_add] at this
    simpa [g] using this
  exact hloc.hasDerivAt_eq_zero hg

lemma coord_bound (a b y D : ℝ) (ha : 0 < a) (h : a * y ^ 2 - 2 * b * y ≤ D) :
    |y| ≤ max 1 ((|D| + 2 * |b|) / a) := by
  set M := max 1 ((|D| + 2 * |b|) / a)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : (|D| + 2 * |b|) / a ≤ M := le_max_right _ _
  have hM3 : |D| + 2 * |b| ≤ a * M := by
    rw [div_le_iff₀ ha] at hM2; linarith
  by_contra hcon
  push Not at hcon
  have hy1 : 1 < |y| := lt_of_le_of_lt hM1 hcon
  have hay : a * M < a * |y| := mul_lt_mul_of_pos_left hcon ha
  have hb : -(2 * b * y) ≥ -(2 * |b| * |y|) := by
    have : b * y ≤ |b| * |y| := by rw [← abs_mul]; exact le_abs_self _
    linarith
  have hy2 : y ^ 2 = |y| * |y| := by rw [← sq_abs, sq]
  have hD : D ≤ |D| := le_abs_self D
  have key : |y| * (a * |y| - 2 * |b|) > |D| := by
    have h3 : a * |y| - 2 * |b| > |D| := by linarith
    have h4 : |D| ≥ 0 := abs_nonneg _
    nlinarith
  nlinarith

lemma exists_min {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) (a b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (x0 : Fin n → ℝ) (hx0 : Feasible E f x0) :
    ∃ x, Feasible E f x ∧ ∀ y, Feasible E f y → objective a b x ≤ objective a b y := by
  set c := objective a b x0
  let K : Set (Fin n → ℝ) := {y | Feasible E f y ∧ objective a b y ≤ c}
  have hcont : Continuous (objective a b) := by unfold objective; fun_prop
  have hK : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : IsClosed {y : Fin n → ℝ | E.mulVec y = f} :=
        isClosed_eq (Continuous.matrix_mulVec continuous_const continuous_id) continuous_const
      have h2 : IsClosed {y : Fin n → ℝ | ∀ i, 0 ≤ y i} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h3 : IsClosed {y : Fin n → ℝ | objective a b y ≤ c} := isClosed_le hcont continuous_const
      exact (h1.inter h2).inter h3
    · set D := c + ∑ j, b j ^ 2 / a j
      refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨∑ i, max 1 ((|D| + 2 * |b i|) / a i), ?_⟩
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)).2 fun i => ?_
      have hlow : ∀ j, -(b j ^ 2 / a j) ≤ a j * y j ^ 2 - 2 * b j * y j := by
        intro j
        have := ha j
        rw [neg_le_iff_add_nonneg]
        have e : a j * y j ^ 2 - 2 * b j * y j + b j ^ 2 / a j = (a j * y j - b j) ^ 2 / a j := by
          field_simp; ring
        rw [e]; positivity
      have hi : a i * y i ^ 2 - 2 * b i * y i ≤ D := by
        have hs : ∑ j, (a j * y j ^ 2 - 2 * b j * y j) ≤ c := hy.2
        have : a i * y i ^ 2 - 2 * b i * y i + ∑ j ∈ Finset.univ.erase i, -(b j ^ 2 / a j) ≤
            ∑ j, (a j * y j ^ 2 - 2 * b j * y j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          gcongr with j
          exact hlow j
        have h2 : ∑ j ∈ Finset.univ.erase i, (b j ^ 2 / a j) ≤ ∑ j, b j ^ 2 / a j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun j _ _ => div_nonneg (sq_nonneg _) (ha j).le)
        rw [Finset.sum_neg_distrib] at this
        simp only [D]; linarith
      have := coord_bound (a i) (b i) (y i) D (ha i) hi
      rw [Real.norm_eq_abs]
      refine this.trans ?_
      exact Finset.single_le_sum (f := fun i => max 1 ((|D| + 2 * |b i|) / a i))
        (fun j _ => le_trans zero_le_one (le_max_left _ _)) (Finset.mem_univ i)
  obtain ⟨x, hxK, hxmin⟩ := hK.exists_isMinOn ⟨x0, hx0, le_rfl⟩ hcont.continuousOn
  refine ⟨x, hxK.1, fun y hy => ?_⟩
  by_cases hyc : objective a b y ≤ c
  · exact hxmin ⟨hy, hyc⟩
  · exact le_trans hxK.2 (le_of_lt (not_le.mp hyc))

lemma cand_unique {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) (a b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (x y : Fin n → ℝ) (hx : Candidate E f a b x) (hy : Candidate E f a b y)
    (hz : ∀ i, x i = 0 ↔ y i = 0) : x = y := by
  have hv1 : E.mulVec (y - x) = 0 := by rw [Matrix.mulVec_sub, hx.1.1, hy.1.1, sub_self]
  have hv2 : E.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hx.1.1, hy.1.1, sub_self]
  have e1 := hx.2 (y - x) hv1 (fun i h => by simp [h, (hz i).1 h])
  have e2 := hy.2 (x - y) hv2 (fun i h => by simp [h, (hz i).2 h])
  unfold linearChange at e1 e2
  have hsum : ∑ i, a i * (x i - y i) ^ 2 = 0 := by
    have : ∑ i, a i * (x i - y i) ^ 2 =
        -(1/2) * (∑ i, 2 * (a i * x i - b i) * (y - x) i + ∑ i, 2 * (a i * y i - b i) * (x - y) i) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply]; ring
    rw [this, e1, e2]; ring
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (ha i).le (sq_nonneg _))] at hsum
  funext i
  have := hsum i (Finset.mem_univ i)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (ha i).ne'
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    linarith

end OMA.X_mo_351318

open OMA.S_mo_351318 OMA.X_mo_351318 in
theorem OMA.solution : type_of% @OMA.S_mo_351318.main := by
  intro m n E f a b ha ⟨x0, hx0⟩
  classical
  obtain ⟨xs, hxs, hxsmin⟩ := exists_min E f a b ha x0 hx0
  have hcs := stationary E f a b xs hxs hxsmin
  refine ⟨⟨xs, hcs⟩, ?_, ?_⟩
  · let Z : (Fin n → ℝ) → Finset (Fin n) := fun x => Finset.univ.filter fun i => x i = 0
    apply Set.Finite.of_finite_image (f := Z) (Set.toFinite _)
    intro x hx y hy hxy
    apply cand_unique E f a b ha x y hx hy
    intro i
    have := congrArg (fun s => i ∈ s) hxy
    simpa [Z] using this
  · intro x
    constructor
    · rintro ⟨hx, hxmin⟩
      exact ⟨stationary E f a b x hx hxmin, fun y hy => hxmin y hy.1⟩
    · rintro ⟨hx, hxmin⟩
      exact ⟨hx.1, fun y hy => le_trans (hxmin xs hcs) (hxsmin y hy)⟩
