import OMAStatements.S_mo_439156

namespace OMA.X_mo_439156

open MeasureTheory MeasureTheory.Measure Set Filter Function OMA.S_mo_439156
open scoped Pointwise ENNReal

private abbrev Ind (n : ℕ) := Fin (n + 1)

variable {n : ℕ}

private theorem q1 (x : Vec n) :
    coordinateSum n x = ∑ i, x i := by
  simp [coordinateSum, LinearMap.sum_apply]

private theorem qC (x : ZeroSum n) : ∑ i, coordinate n x i = 1 := by
  have hx : coordinateSum n x.val = 0 := x.property
  rw [q1] at hx
  simp [coordinate, Finset.sum_add_distrib, hx, nsmul_eq_mul,
    mul_inv_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)]

private theorem q0 (i : Ind n) : Continuous (fun x : ZeroSum n => coordinate n x i) :=
  ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).add continuous_const

private theorem qe : IsOpen (positiveSimplex n) := by
  have heq : positiveSimplex n = ⋂ i : Ind n, {x | 0 < coordinate n x i} := by
    ext x
    simp [positiveSimplex]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (q0 i)

private theorem q9 : MeasurableSet (ranked n) := by
  apply qe.measurableSet.inter
  have heq : {x : ZeroSum n | Antitone (coordinate n x)} =
      ⋂ i : Ind n, ⋂ j : Ind n, ⋂ (_ : i ≤ j), {x | coordinate n x j ≤ coordinate n x i} := by
    ext x
    simp [Antitone]
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun (_ : i ≤ j) =>
      measurableSet_le (q0 j).measurable (q0 i).measurable

private theorem q2 : volume (positiveSimplex n) < ∞ := by
  apply lt_of_le_of_lt (measure_mono (t := Metric.closedBall 0 ((n : ℝ) + 1)) ?_) measure_closedBall_lt_top
  intro x hx
  have hxpos (i : Ind n) : 0 < coordinate n x i := hx i
  have hxle (i : Ind n) : coordinate n x i ≤ 1 := by
    rw [← qC x]
    exact Finset.single_le_sum (fun j _ => (hxpos j).le) (Finset.mem_univ i)
  have hc : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hb : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have hb' : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  have habs (i : Ind n) : |x.val i| ≤ 1 := by
    have hp := hxpos i
    have hl := hxle i
    simp only [coordinate] at hp hl
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [mem_closedBall_zero_iff]
  apply le_of_sq_le_sq _ (by positivity)
  change ‖x.val‖ ^ 2 ≤ _
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    ∑ i : Ind n, x.val i ^ 2 ≤ ∑ _i : Ind n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa using pow_le_pow_left₀ (abs_nonneg _) (habs i) 2
    _ = (n : ℝ) + 1 := by simp [nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith

private theorem qo : 0 < (volume : Measure (ZeroSum n)).real (positiveSimplex n) := by
  have hz : (0 : ZeroSum n) ∈ positiveSimplex n := by
    intro i
    simp [coordinate, (show 0 < (n : ℝ) + 1 by positivity)]
  exact ENNReal.toReal_pos (qe.measure_pos volume ⟨0, hz⟩).ne' q2.ne

private noncomputable def qc (σ : Equiv.Perm (Ind n)) : Vec n ≃ₗᵢ[ℝ] Vec n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm

private theorem qb (σ : Equiv.Perm (Ind n)) (x : Vec n) (i : Ind n) :
    qc σ x i = x (σ i) := by
  simp [qc]

private theorem qw (σ : Equiv.Perm (Ind n)) (x : ZeroSum n) :
    qc σ x.val ∈ (coordinateSum n).ker := by
  change coordinateSum n (qc σ x.val) = 0
  rw [q1]
  simp only [qb]
  calc
    ∑ i : Ind n, x.val (σ i) = ∑ i : Ind n, x.val i := Fintype.sum_equiv σ _ _ (fun _ => rfl)
    _ = 0 := by rw [← q1]; exact x.property

private noncomputable def qa (σ : Equiv.Perm (Ind n)) : ZeroSum n ≃ₗᵢ[ℝ] ZeroSum n where
  toFun x := ⟨qc σ x.val, qw σ x⟩
  invFun x := ⟨qc σ.symm x.val, qw σ.symm x⟩
  left_inv x := Subtype.ext (by ext i; simp [qb])
  right_inv x := Subtype.ext (by ext i; simp [qb])
  map_add' x y := Subtype.ext (map_add (qc σ) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (qc σ) c x.val)
  norm_map' x := (qc σ).norm_map x.val

private theorem q8 (σ : Equiv.Perm (Ind n)) (x : ZeroSum n) (i : Ind n) :
    coordinate n (qa σ x) i = coordinate n x (σ i) := by
  change qc σ x.val i + _ = x.val (σ i) + _
  rw [qb]

private theorem qq (σ : Equiv.Perm (Ind n)) (x : ZeroSum n) :
    qa σ x ∈ positiveSimplex n ↔ x ∈ positiveSimplex n := by
  change (∀ i, 0 < coordinate n (qa σ x) i) ↔ ∀ i, 0 < coordinate n x i
  simp only [q8]
  exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩

private noncomputable def q3 (σ : Equiv.Perm (Ind n)) : Set (ZeroSum n) :=
  qa σ ⁻¹' ranked n

private theorem qp (σ : Equiv.Perm (Ind n)) : MeasurableSet (q3 σ) :=
  (qa σ).continuous.measurable q9

private theorem qk (σ : Equiv.Perm (Ind n)) : q3 σ ⊆ positiveSimplex n := by
  intro x hx
  exact (qq σ x).mp hx.1

private theorem qA : (⋃ σ : Equiv.Perm (Ind n), q3 σ) = positiveSimplex n := by
  apply Subset.antisymm (iUnion_subset qk)
  intro x hx
  let σ := Tuple.sort (fun i => -coordinate n x i)
  refine mem_iUnion.mpr ⟨σ, (qq σ x).mpr hx, ?_⟩
  intro i j hij
  simpa only [q8, Function.comp_apply, neg_le_neg_iff] using
    (Tuple.monotone_sort (fun i => -coordinate n x i)) hij

private theorem qD {i j : Ind n} (hij : i ≠ j) :
    volume {x : ZeroSum n | coordinate n x i = coordinate n x j} = 0 := by
  let l : ZeroSum n →ₗ[ℝ] ℝ :=
    (EuclideanSpace.projₗ i - EuclideanSpace.projₗ j : Vec n →ₗ[ℝ] ℝ).comp (coordinateSum n).ker.subtype
  have heq : {x : ZeroSum n | coordinate n x i = coordinate n x j} = (l.ker : Set (ZeroSum n)) := by
    ext x
    change x.val i + _ = x.val j + _ ↔ x.val i - x.val j = 0
    simp [sub_eq_zero]
  rw [heq]
  apply addHaar_submodule volume
  intro htop
  have hsingle (k : Ind n) : coordinateSum n (EuclideanSpace.single k 1) = 1 := by
    rw [q1]
    simp [EuclideanSpace.single, PiLp.single_apply]
  let v : ZeroSum n := ⟨EuclideanSpace.single i 1 - EuclideanSpace.single j 1, by
    change coordinateSum n _ = 0
    rw [map_sub, hsingle, hsingle, sub_self]⟩
  have hv : v ∈ l.ker := by rw [htop]; trivial
  change v.val i - v.val j = 0 at hv
  simp [v, EuclideanSpace.single, PiLp.sub_apply, hij, Ne.symm hij] at hv

private theorem qs {σ τ : Equiv.Perm (Ind n)} (hst : σ ≠ τ) :
    AEDisjoint (volume : Measure (ZeroSum n)) (q3 σ) (q3 τ) := by
  have he : ∃ i, σ i ≠ τ i := by
    by_contra! h
    exact hst (Equiv.ext h)
  obtain ⟨i, hi⟩ := he
  apply measure_mono_null _ (qD hi)
  rintro x ⟨hx, hy⟩
  have hx₀ : Antitone (coordinate n (qa σ x)) := hx.2
  have hy₀ : Antitone (coordinate n (qa τ x)) := hy.2
  have hx' : Antitone (coordinate n x ∘ σ) := by simpa only [Antitone, q8, Function.comp_apply] using hx₀
  have hy' : Antitone (coordinate n x ∘ τ) := by simpa only [Antitone, q8, Function.comp_apply] using hy₀
  exact congrFun (Tuple.unique_antitone hx' hy') i

private theorem qg (E : Set (ZeroSum n)) (hE : MeasurableSet E) :
    (volume : Measure (ZeroSum n)).real (positiveSimplex n ∩ E) =
      ∑ σ : Equiv.Perm (Ind n), (volume : Measure (ZeroSum n)).real (q3 σ ∩ E) := by
  classical
  have hcover : positiveSimplex n ∩ E = ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Ind n))), q3 σ ∩ E := by
    rw [← qA, iUnion_inter]
    simp
  rw [hcover]
  refine measureReal_biUnion_finset₀ (fun σ _ τ _ hne => ?_)
    (fun σ _ => ((qp σ).inter hE).nullMeasurableSet) (fun σ _ => ?_)
  · exact (qs hne).mono inter_subset_left inter_subset_left
  · exact ((measure_mono (inter_subset_left.trans (qk σ))).trans_lt q2).ne

private theorem qi (σ : Equiv.Perm (Ind n)) (E : Set (ZeroSum n))
    (hE : MeasurableSet E) : (volume : Measure (ZeroSum n)).real (qa σ ⁻¹' E) = volume.real E := by
  exact congrArg ENNReal.toReal ((qa σ).measurePreserving.measure_preimage hE.nullMeasurableSet)

private theorem qm : (volume : Measure (ZeroSum n)).real (positiveSimplex n) =
    (Fintype.card (Equiv.Perm (Ind n)) : ℝ) * volume.real (ranked n) := by
  simpa only [inter_univ, q3, qi _ _ q9, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using qg (Set.univ : Set (ZeroSum n)) MeasurableSet.univ

private theorem qr : 0 < (volume : Measure (ZeroSum n)).real (ranked n) := by
  have hpos := qo (n := n)
  rw [qm] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

private noncomputable def qu (i : Ind n) : ZeroSum n :=
  ⟨EuclideanSpace.single i 1 - WithLp.toLp 2 (fun _ : Ind n => ((n : ℝ) + 1)⁻¹), by
    change coordinateSum n _ = 0
    rw [map_sub, q1, q1]
    simp [EuclideanSpace.single, PiLp.single_apply, nsmul_eq_mul,
      mul_inv_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)]⟩

private theorem qh (i j : Ind n) (t : ℝ) (x : ZeroSum n) :
    coordinate n (AffineMap.homothety (qu i) (1 - t) x) j =
      (1 - t) * coordinate n x j + if i = j then t else 0 := by
  have heq : AffineMap.homothety (qu i) (1 - t) x = (1 - t) • x + t • qu i := by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    module
  rw [heq]
  change (1 - t) * x.val j + t * ((EuclideanSpace.single i (1 : ℝ)) j - ((n : ℝ) + 1)⁻¹) +
      ((n : ℝ) + 1)⁻¹ = (1 - t) * (x.val j + ((n : ℝ) + 1)⁻¹) + _
  simp only [EuclideanSpace.single, PiLp.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm] <;> ring

private noncomputable def side (i j : Ind n) (r : ℝ) : Set (ZeroSum n) :=
  positiveSimplex n ∩ {x | r ≤ coordinate n x i - coordinate n x j}

private noncomputable def q5 (i j : Ind n) (r : ℝ) : Set (ZeroSum n) :=
  {x | |coordinate n x i - coordinate n x j| < r}

private theorem qx (i j : Ind n) (r : ℝ) : MeasurableSet (side i j r) :=
  qe.measurableSet.inter
    (measurableSet_le measurable_const ((q0 i).sub (q0 j)).measurable)

private theorem q7 (i j : Ind n) (r : ℝ) : MeasurableSet (q5 i j r) :=
  measurableSet_lt ((q0 i).sub (q0 j)).measurable.abs measurable_const

private theorem qd (i j : Ind n) (r : ℝ) : volume (side i j r) ≠ ∞ :=
  ((measure_mono inter_subset_left).trans_lt q2).ne

private theorem qy {i j : Ind n} (hij : i ≠ j) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (1 - r) ^ Module.finrank ℝ (ZeroSum n) * (volume : Measure (ZeroSum n)).real (side i j 0) ≤
      volume.real (side i j r) := by
  have hsub : AffineMap.homothety (qu i) (1 - r) '' side i j 0 ⊆ side i j r := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · intro k
      rw [qh]
      have hpos : 0 < (1 - r) * coordinate n x k := mul_pos (by linarith) (hx.1 k)
      exact add_pos_of_pos_of_nonneg hpos (by split <;> positivity)
    · change r ≤ coordinate n (AffineMap.homothety (qu i) (1 - r) x) i -
        coordinate n (AffineMap.homothety (qu i) (1 - r) x) j
      simp only [qh, eq_self, if_true, if_neg hij, add_zero]
      have hdiff : 0 ≤ coordinate n x i - coordinate n x j := hx.2
      nlinarith [mul_nonneg (show 0 ≤ 1 - r by linarith) hdiff]
  have hm := measureReal_mono hsub (qd i j r)
  rw [measureReal_def, addHaar_image_homothety, ENNReal.toReal_mul,
    abs_of_nonneg (pow_nonneg (by linarith) _), ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)] at hm
  exact hm

private theorem qB {i j : Ind n} (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε) :
    (volume : Measure (ZeroSum n)).real (positiveSimplex n ∩ q5 i j (ε / ((n : ℝ) + 1))) ≤
      ε * volume.real (positiveSimplex n) := by
  by_cases he : 1 ≤ ε
  · exact (measureReal_mono inter_subset_left q2.ne).trans
      (le_mul_of_one_le_left measureReal_nonneg he)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  let r := ε / ((n : ℝ) + 1)
  have hr₀ : 0 < r := div_pos hε hn
  have hr₁ : r < 1 := (div_lt_iff₀ hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let μ : Measure (ZeroSum n) := volume
  let S := positiveSimplex n
  let E := S ∩ q5 i j r
  have hEf : μ E ≠ ∞ := ((measure_mono (show E ⊆ S from inter_subset_left)).trans_lt q2).ne
  have hE : MeasurableSet E := qe.measurableSet.inter (q7 i j r)
  have hzero : side i j 0 ∪ side j i 0 = S := by
    ext x
    change (x ∈ S ∧ 0 ≤ coordinate n x i - coordinate n x j) ∨
      (x ∈ S ∧ 0 ≤ coordinate n x j - coordinate n x i) ↔ x ∈ S
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      rcases le_total (coordinate n x j) (coordinate n x i) with h | h
      · exact Or.inl ⟨hx, sub_nonneg.mpr h⟩
      · exact Or.inr ⟨hx, sub_nonneg.mpr h⟩
  have hsplit : side i j r ∪ side j i r ∪ E = S := by
    ext x
    change ((x ∈ S ∧ r ≤ coordinate n x i - coordinate n x j) ∨
      (x ∈ S ∧ r ≤ coordinate n x j - coordinate n x i)) ∨
      (x ∈ S ∧ |coordinate n x i - coordinate n x j| < r) ↔ x ∈ S
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hx
      by_cases h : |coordinate n x i - coordinate n x j| < r
      · exact Or.inr ⟨hx, h⟩
      · by_cases hp : r ≤ coordinate n x i - coordinate n x j
        · exact Or.inl (Or.inl ⟨hx, hp⟩)
        · refine Or.inl (Or.inr ⟨hx, ?_⟩)
          by_contra! hn
          exact h (abs_lt.mpr ⟨by linarith, lt_of_not_ge hp⟩)
  have hdis : Disjoint (side i j r) (side j i r) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hp : r ≤ coordinate n x i - coordinate n x j := hx.2
    have hn : r ≤ coordinate n x j - coordinate n x i := hy.2
    linarith
  have hdisE : Disjoint (side i j r ∪ side j i r) E := by
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) hy
    all_goals
      have ht : |coordinate n x i - coordinate n x j| < r := hy.2
      have hd := abs_lt.mp ht
    · have hp : r ≤ coordinate n x i - coordinate n x j := hx.2
      linarith
    · have hp : r ≤ coordinate n x j - coordinate n x i := hx.2
      linarith
  have hparts : μ.real S = μ.real (side i j r) + μ.real (side j i r) + μ.real E := by
    have hUf : μ (side i j r ∪ side j i r) ≠ ∞ :=
      (measure_union_lt_top (qd i j r).lt_top (qd j i r).lt_top).ne
    rw [← hsplit, measureReal_union hdisE hE hUf hEf,
      measureReal_union hdis (qx j i r) (qd i j r) (qd j i r)]
  let a := (1 - r) ^ Module.finrank ℝ (ZeroSum n)
  have ha₀ : 0 ≤ a := pow_nonneg (by linarith) _
  have htail : a * μ.real S ≤ μ.real (side i j r) + μ.real (side j i r) := calc
    _ = a * μ.real (side i j 0 ∪ side j i 0) := by rw [hzero]
    _ ≤ a * (μ.real (side i j 0) + μ.real (side j i 0)) :=
      mul_le_mul_of_nonneg_left (measureReal_union_le _ _) ha₀
    _ ≤ _ := by rw [mul_add]; exact add_le_add (qy hij hr₀.le hr₁) (qy hij.symm hr₀.le hr₁)
  have hdim : Module.finrank ℝ (ZeroSum n) ≤ n + 1 :=
    (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  have hdim' : (Module.finrank ℝ (ZeroSum n) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hdim
  have ha := one_add_mul_le_pow (a := -r) (by linarith : -2 ≤ -r) (Module.finrank ℝ (ZeroSum n))
  rw [← sub_eq_add_neg] at ha
  have hnε : ((n : ℝ) + 1) * r = ε := by dsimp [r]; field_simp
  have hb : 1 - a ≤ ε := by
    change 1 + (Module.finrank ℝ (ZeroSum n) : ℝ) * (-r) ≤ a at ha
    linarith [mul_le_mul_of_nonneg_right hdim' hr₀.le]
  change μ.real E ≤ ε * μ.real S
  calc
    _ ≤ (1 - a) * μ.real S := by rw [sub_mul]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hb measureReal_nonneg

private noncomputable def q6 (S : Set (ZeroSum n)) (r : ℝ) (p : Ind n × Ind n) : ℝ :=
  if p.1 = p.2 then 0 else (volume : Measure (ZeroSum n)).real (S ∩ q5 p.1 p.2 r)

private noncomputable def q4 (S : Set (ZeroSum n)) (r : ℝ) : ℝ :=
  ∑ p : Ind n × Ind n, q6 S r p

private theorem qv (σ : Equiv.Perm (Ind n)) (r : ℝ) (p : Ind n × Ind n) :
    q6 (q3 σ) r ((σ.prodCongr σ) p) = q6 (ranked n) r p := by
  change (if σ p.1 = σ p.2 then 0 else volume.real (q3 σ ∩ q5 (σ p.1) (σ p.2) r)) =
    (if p.1 = p.2 then 0 else volume.real (ranked n ∩ q5 p.1 p.2 r))
  simp only [Equiv.apply_eq_iff_eq]
  split
  · rfl
  · have heq : q3 σ ∩ q5 (σ p.1) (σ p.2) r =
          qa σ ⁻¹' (ranked n ∩ q5 p.1 p.2 r) := by
        ext x
        simp [q3, q5, q8]
    rw [heq, qi _ _ (q9.inter (q7 _ _ _))]

private theorem qt (σ : Equiv.Perm (Ind n)) (r : ℝ) :
    q4 (q3 σ) r = q4 (ranked n) r := by
  unfold q4
  calc
    _ = ∑ p : Ind n × Ind n, q6 (q3 σ) r ((σ.prodCongr σ) p) :=
      (Fintype.sum_equiv (σ.prodCongr σ) _ _ (fun _ => rfl)).symm
    _ = _ := Finset.sum_congr rfl (fun p _ => qv σ r p)

private theorem ql (r : ℝ) :
    q4 (positiveSimplex n) r = (Fintype.card (Equiv.Perm (Ind n)) : ℝ) * q4 (ranked n) r := by
  classical
  calc
    _ = ∑ p : Ind n × Ind n, ∑ σ : Equiv.Perm (Ind n), q6 (q3 σ) r p := by
      unfold q4
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : p.1 = p.2
      · simp [q6, h]
      · simpa only [q6, if_neg h] using qg (q5 p.1 p.2 r) (q7 p.1 p.2 r)
    _ = ∑ σ : Equiv.Perm (Ind n), q4 (q3 σ) r := Finset.sum_comm
    _ = _ := by simp [qt, nsmul_eq_mul]

private theorem qz {ε : ℝ} (hε : 0 < ε) :
    q4 (ranked n) (ε / ((n : ℝ) + 1)) ≤
      ((n : ℝ) + 1) ^ 2 * ε * (volume : Measure (ZeroSum n)).real (ranked n) := by
  have hb : q4 (positiveSimplex n) (ε / ((n : ℝ) + 1)) ≤
      ((n : ℝ) + 1) ^ 2 * ε * (volume : Measure (ZeroSum n)).real (positiveSimplex n) := calc
    _ ≤ ∑ _p : Ind n × Ind n, ε * volume.real (positiveSimplex n) := by
      apply Finset.sum_le_sum
      intro p _
      unfold q6
      split
      · exact mul_nonneg hε.le measureReal_nonneg
      · exact qB ‹p.1 ≠ p.2› hε
    _ = _ := by simp [nsmul_eq_mul, Fintype.card_prod, pow_two, mul_assoc]
  rw [ql, qm] at hb
  let K : ℝ := Fintype.card (Equiv.Perm (Ind n))
  have hK : 0 < K := by dsimp [K]; positivity
  apply le_of_mul_le_mul_left _ hK
  calc
    _ ≤ ((n : ℝ) + 1) ^ 2 * ε * (K * volume.real (ranked n)) := hb
    _ = _ := by ring

private theorem qj (E : Set (ZeroSum n)) (hE : MeasurableSet E) :
    (rankedDirichlet n (fun _ => 1)).real E =
      (volume : Measure (ZeroSum n)).real (ranked n ∩ E) / volume.real (ranked n) := by
  simp [rankedDirichlet, measureReal_def, Measure.smul_apply, Measure.restrict_apply hE,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, inter_comm, mul_comm]

private theorem qn {i j : Ind n} (hij : i < j) (r : ℝ) :
    ranked n ∩ {x | coordinate n x i - coordinate n x j < r} = ranked n ∩ q5 i j r := by
  ext x
  change (x ∈ ranked n ∧ coordinate n x i - coordinate n x j < r) ↔
    x ∈ ranked n ∧ |coordinate n x i - coordinate n x j| < r
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩
  · rwa [abs_of_nonneg (sub_nonneg.mpr (hx.2 hij.le))]
  · rwa [abs_of_nonneg (sub_nonneg.mpr (hx.2 hij.le))] at h

private theorem qf (ε : ℝ) (hε : 0 < ε) :
    (∑ i : Ind n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (rankedDirichlet n (fun _ => 1)).real
        {x | coordinate n x i - coordinate n x j < ε / ((n : ℝ) + 1)}) /
      ((n : ℝ) + 1) ^ 2 ≤ ε := by
  let r := ε / ((n : ℝ) + 1)
  let V := (volume : Measure (ZeroSum n)).real (ranked n)
  have hV : 0 < V := qr
  have hN : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ ∑ p : Ind n × Ind n, q6 (ranked n) r p / V := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i < j
      · simp only [if_pos hij, q6, if_neg hij.ne]
        have hm : MeasurableSet {x : ZeroSum n | coordinate n x i - coordinate n x j < r} :=
          measurableSet_lt ((q0 i).sub (q0 j)).measurable measurable_const
        change (rankedDirichlet n (fun _ => 1)).real {x | coordinate n x i - coordinate n x j < r} ≤ _
        rw [qj _ hm, qn hij r]
      · simp only [if_neg hij]
        apply div_nonneg _ hV.le
        unfold q6
        split <;> positivity
    _ = q4 (ranked n) r / V := by rw [q4, Finset.sum_div]
    _ ≤ ε * ((n : ℝ) + 1) ^ 2 := by
      apply (div_le_iff₀ hV).mpr
      rw [mul_comm ε _]
      exact qz hε

end OMA.X_mo_439156

open MeasureTheory Set Filter OMA.S_mo_439156 OMA.X_mo_439156 in
theorem OMA.solution : type_of% @OMA.S_mo_439156.main := by
  refine ⟨fun _ _ => 1, id, fun _ _ => zero_lt_one,
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
  intro n ε hε
  exact qf ε hε
