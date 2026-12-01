import OMAStatements.S_mo_389324

namespace NormalFan389324

open OMA.S_mo_389324
open Set Finset Filter Topology
open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma closed_span_of_positive {ι : Type*} [Fintype ι] (w : ι → E) (z : E)
    (hz : ∀ i, 0 < ⟪w i, z⟫) :
    IsClosed (Submodule.span ℝ≥0 (Set.range w) : Set E) := by
  classical
  let S := (Submodule.span ℝ≥0 (Set.range w) : Set E)
  rw [← closure_subset_iff_isClosed]
  intro y hy
  -- Near y, pairing with z bounds every nonnegative coefficient.
  let C := (‖y‖ + 1) * ‖z‖
  let upper : ι → ℝ := fun i => C / ⟪w i, z⟫
  let sumMap : (ι → ℝ) → E := fun c => ∑ i, c i • w i
  have hclosed : IsClosed (sumMap '' Set.Icc 0 upper) := by
    apply (isCompact_Icc.image ?_).isClosed
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  suffices hy' : y ∈ sumMap '' Set.Icc 0 upper by
    obtain ⟨c, hc, rfl⟩ := hy'
    exact (Submodule.mem_span_range_iff_exists_fun ℝ≥0).2
      ⟨fun i => ⟨c i, hc.1 i⟩, rfl⟩
  refine closure_minimal (s := S ∩ Metric.ball y 1) ?_ hclosed ?_
  · rintro v ⟨hv, hnear⟩
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ≥0).1 hv
    let c : ι → ℝ := fun i => d i
    change sumMap c ∈ sumMap '' Set.Icc 0 upper
    refine ⟨c, ⟨fun i => (d i).2, fun i => ?_⟩, rfl⟩
    apply (le_div_iff₀ (hz i)).2
    calc
      c i * ⟪w i, z⟫ ≤ ∑ j, c j * ⟪w j, z⟫ :=
        single_le_sum (fun j _ => mul_nonneg (d j).2 (hz j).le) (mem_univ i)
      _ = ⟪sumMap c, z⟫ := by simp [sumMap, sum_inner, real_inner_smul_left]
      _ ≤ ‖sumMap c‖ * ‖z‖ := real_inner_le_norm _ _
      _ ≤ C := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have h := norm_le_norm_add_norm_sub' (sumMap c) y
        have hd : ‖sumMap c - y‖ < 1 := by
          rw [← dist_eq_norm]
          exact Metric.mem_ball.mp hnear
        linarith
  · apply Metric.mem_closure_iff.2
    intro ε hε
    obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.1 hy (min ε 1) (lt_min hε zero_lt_one)
    exact ⟨v, ⟨hv, Metric.mem_ball.mpr (by rw [dist_comm]; exact hd.trans_le (min_le_right _ _))⟩,
      hd.trans_le (min_le_left _ _)⟩

lemma convex_polytope {n m : ℕ} (u : Fin m → Space n) (a : Fin m → ℝ) :
    Convex ℝ (polytope u a) := by
  intro x hx y hy r s hr hs hrs i
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hx' := mul_le_mul_of_nonneg_left (hx i) hr
  have hy' := mul_le_mul_of_nonneg_left (hy i) hs
  calc
    -a i = r * -a i + s * -a i := by rw [← add_mul, hrs, one_mul]
    _ ≤ _ := add_le_add hx' hy'

lemma face_subset {n : ℕ} {P Q : Set (Space n)} (h : IsFace P Q) : Q ⊆ P := by
  rcases h with rfl | ⟨v, b, hs, rfl⟩
  · exact empty_subset _
  · exact fun _ hx => hx.1

lemma convex_face {n : ℕ} {P Q : Set (Space n)} (hP : Convex ℝ P) (h : IsFace P Q) :
    Convex ℝ Q := by
  rcases h with rfl | ⟨v, b, hb, rfl⟩
  · exact convex_empty
  · intro x hx y hy r s hr hs hrs
    refine ⟨hP hx.1 hy.1 hr hs hrs, ?_⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx.2, hy.2, ← add_mul, hrs, one_mul]

lemma strict_at_interior {n m : ℕ} {u : Fin m → Space n} {a : Fin m → ℝ} {z : Space n}
    (hz : z ∈ interior (polytope u a)) {i : Fin m} (hi : u i ≠ 0) :
    -a i < ⟪z, u i⟫ := by
  have hle := (interior_subset hz) i
  by_contra! h
  have heq := le_antisymm h hle
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  let t : ℝ := r / (‖u i‖ + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t * ‖u i‖ < r := by
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  have hmem : z - t • u i ∈ polytope u a := hb (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    exact ht')
  have hvi := hmem i
  rw [inner_sub_left, real_inner_smul_left, heq, real_inner_self_eq_norm_sq] at hvi
  have hp : 0 < t * ‖u i‖ ^ 2 := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hi))
  linarith

lemma exists_exact_active_point {n m : ℕ} {u : Fin m → Space n} {a : Fin m → ℝ}
    {Q : Set (Space n)} (hQ : IsFace (polytope u a) Q) (hne : Q.Nonempty) :
    ∃ x ∈ Q, ∀ i, ¬ Q ⊆ facetSet u a i → -a i < ⟪x, u i⟫ := by
  classical
  have hconv := convex_face (convex_polytope u a) hQ
  have hs := face_subset hQ
  have exists_for (i : Fin m) (hi : ¬ Q ⊆ facetSet u a i) :
      ∃ x ∈ Q, -a i < ⟪x, u i⟫ := by
    obtain ⟨x, hx, hn⟩ := not_subset.mp hi
    refine ⟨x, hx, lt_of_le_of_ne (hs hx i) ?_⟩
    intro he
    exact hn ⟨hs hx, he.symm⟩
  have aux (s : Finset (Fin m)) :
      ∃ x ∈ Q, ∀ i ∈ s, ¬ Q ⊆ facetSet u a i → -a i < ⟪x, u i⟫ := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, by simp⟩
    | insert i s his ih =>
      obtain ⟨x, hx, hxs⟩ := ih
      by_cases hi : Q ⊆ facetSet u a i
      · exact ⟨x, hx, fun j hj hn => by
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact (hn hi).elim
          · exact hxs j hjs hn⟩
      · obtain ⟨y, hy, hyi⟩ := exists_for i hi
        refine ⟨(1/2 : ℝ) • x + (1/2 : ℝ) • y,
          hconv hx hy (by norm_num) (by norm_num) (by norm_num), ?_⟩
        intro j hj hn
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have hxj := hs hx j
        have hyj := hs hy j
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · linarith
        · linarith [hxs j hjs hn]
  obtain ⟨x, hx, hi⟩ := aux Finset.univ
  exact ⟨x, hx, fun i => hi i (Finset.mem_univ _)⟩

lemma feasible_step {n m : ℕ} {u : Fin m → Space n} {a : Fin m → ℝ}
    {x v : Space n} (hx : x ∈ polytope u a)
    (hv : ∀ i, ⟪x, u i⟫ = -a i → 0 ≤ ⟪v, u i⟫) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ polytope u a := by
  let I := {i : Fin m // -a i < ⟪x, u i⟫}
  let U := ⋂ i : I, {t : ℝ | -a (i : Fin m) < ⟪x + t • v, u (i : Fin m)⟫}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const ((continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const)
  have h0 : (0 : ℝ) ∈ U := by
    apply mem_iInter.mpr
    intro i
    simpa only [mem_ofPred_eq, zero_smul, add_zero] using i.property
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds h0)
  let t := r / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hu : t ∈ U := hh (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; dsimp [t]; linarith)
  refine ⟨t, ht, fun i => ?_⟩
  by_cases hi : -a i < ⟪x, u i⟫
  · exact ((mem_iInter.mp hu) ⟨i, hi⟩).le
  · have he : ⟪x, u i⟫ = -a i := le_antisymm (le_of_not_gt hi) (hx i)
    rw [inner_add_left, real_inner_smul_left, he]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (hv i he))

end NormalFan389324

open OMA.S_mo_389324 NormalFan389324
open Set
open scoped RealInnerProductSpace NNReal

theorem OMA.solution : type_of% @OMA.S_mo_389324.main := by
  classical
  intro n m u a hfull hb hu _hf Q hQ
  obtain ⟨z, hz⟩ := hfull
  let I := {i : Fin m // Q ⊆ facetSet u a i}
  let w : I → Space n := fun i => u i
  have hnormals : activeNormals u a Q = Set.range w := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
  rw [hnormals]
  let D : PointedCone ℝ (Space n) := Submodule.span ℝ≥0 (Set.range w)
  change (D : Set (Space n)) = _
  ext v
  constructor
  · intro hv x hx y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ≥0).1 hv
    simp only [inner_sum]
    apply Finset.sum_le_sum
    intro i _
    change ⟪x, ((c i : ℝ) • w i)⟫ ≤ ⟪y, ((c i : ℝ) • w i)⟫
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left ((i.property hx).2.le.trans (hy i)) (c i).2
  · intro hv
    by_cases hne : Q.Nonempty
    · obtain ⟨x, hx, hactive⟩ := exists_exact_active_point hQ hne
      have hpos (i : I) : 0 < ⟪w i, z - x⟫ := by
        rw [inner_sub_right, ← real_inner_comm (w i) z, ← real_inner_comm (w i) x]
        change 0 < ⟪z, u i⟫ - ⟪x, u i⟫
        rw [(i.property hx).2]
        exact sub_pos.2 (strict_at_interior hz (hu i))
      let C : ProperCone ℝ (Space n) := ⟨D, closed_span_of_positive w (z - x) hpos⟩
      by_contra hn
      obtain ⟨d, hd, hdv⟩ := C.hyperplane_separation' (show v ∉ C from hn)
      have hdir (i : Fin m) (hi : ⟪x, u i⟫ = -a i) : 0 ≤ ⟪d, u i⟫ := by
        have ha : Q ⊆ facetSet u a i := by
          by_contra hh
          have h := hactive i hh
          rw [hi] at h
          exact (lt_irrefl _ h)
        rw [real_inner_comm]
        exact hd (u i) (show u i ∈ D from Submodule.subset_span ⟨⟨i, ha⟩, rfl⟩)
      obtain ⟨t, ht, hxt⟩ := feasible_step (face_subset hQ hx) hdir
      have ht' := hv x hx (x + t • d) hxt
      rw [inner_add_left, real_inner_smul_left, ← real_inner_comm d v] at ht'
      linarith [mul_neg_of_pos_of_neg ht hdv]
    · -- Boundedness rules out a common nonzero recession direction.
      have hQ0 : Q = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      let C : ProperCone ℝ (Space n) := Submodule.closure D
      have hcone : (C : Set (Space n)) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro b
        by_contra hnon
        obtain ⟨d, hd, hdb⟩ := C.hyperplane_separation' hnon
        have hdn : d ≠ 0 := by
          intro h
          simp [h] at hdb
        have hd' (i : Fin m) : 0 ≤ ⟪d, u i⟫ := by
          have hi : Q ⊆ facetSet u a i := by simp [hQ0]
          have hin : u i ∈ D := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
          rw [real_inner_comm]
          exact hd _ (show u i ∈ closure (D : Set (Space n)) from subset_closure hin)
        obtain ⟨R, hR⟩ := hb.subset_closedBall z
        let t : ℝ := (|R| + 1) / ‖d‖
        have htn : 0 ≤ t := by dsimp [t]; positivity
        have hmem : z + t • d ∈ polytope u a := by
          intro i
          rw [inner_add_left, real_inner_smul_left]
          exact (interior_subset hz i).trans (le_add_of_nonneg_right (mul_nonneg htn (hd' i)))
        have hle := Metric.mem_closedBall.mp (hR hmem)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg htn] at hle
        dsimp [t] at hle
        rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hdn)] at hle
        linarith [le_abs_self R]
      have hcl : closure (D : Set (Space n)) = Set.univ := hcone
      have hspan : affineSpan ℝ (D : Set (Space n)) = ⊤ := by
        rw [← AffineSubspace.coe_eq_univ_iff]
        apply Set.eq_univ_of_univ_subset
        rw [← hcl]
        exact closure_minimal (subset_affineSpan _ _) (AffineSubspace.closed_of_finiteDimensional _)
      have hint := D.convex.interior_nonempty_iff_affineSpan_eq_top.2 hspan
      have hright := D.convex.interior_closure_eq_interior_of_nonempty_interior hint
      rw [hcl, interior_univ] at hright
      exact interior_subset (hright ▸ Set.mem_univ v)
