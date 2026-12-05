import OMAStatements.S_mo_131616

open OMA.S_mo_131616 Filter Set
open scoped Topology

private theorem diagonal_tends_atTop {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => a * Real.exp (t + t) - b * t) atTop atTop := by
  have ht : Tendsto (fun t : ℝ => a * (Real.exp (t + t) / (t + t))) atTop atTop :=
    ((Real.tendsto_exp_div_pow_atTop 1).comp (tendsto_id.atTop_add_atTop tendsto_id)
      |>.const_mul_atTop ha).congr fun t => by simp
  have hb' : Tendsto (fun t : ℝ => a * (Real.exp (t + t) / (t + t)) - b / 2)
      atTop atTop := by simpa only [sub_eq_add_neg] using ht.atTop_add (tendsto_const_nhds (x := -(b / 2)))
  have hm := hb'.atTop_mul_atTop₀ (tendsto_id.atTop_add_atTop (α := ℝ) tendsto_id)
  apply hm.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht'
  have hn : t + t ≠ 0 := by positivity
  simp only [id_eq]
  field_simp
  ring

private theorem diagonal_tends_atBot {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => a * Real.exp (t + t) - b * t) atBot atTop := by
  apply tendsto_atTop_mono (fun t => ?_)
    (by simpa only [mul_neg] using (tendsto_neg_atBot_atTop (G := ℝ)).const_mul_atTop hb :
      Tendsto (fun t : ℝ => -(b * t)) atBot atTop)
  exact le_sub_left_of_add_le (by linarith [mul_pos ha (Real.exp_pos (t + t))])

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  classical
  intro n A b hA hsym hb
  let D (i : Fin n) (t : ℝ) := A i i / 2 * Real.exp (t + t) - b i * t
  have htt i : Tendsto (D i) atTop atTop := diagonal_tends_atTop (div_pos (hA i i) (by norm_num))
  have hbt i : Tendsto (D i) atBot atTop := diagonal_tends_atBot (div_pos (hA i i) (by norm_num)) (hb i)
  have hcontD i : Continuous (D i) := by unfold D; fun_prop
  have hcont : Continuous (energy A b) := by unfold energy; fun_prop
  choose base hbase using fun i => (hcontD i).exists_forall_le'
    (x₀ := 0) (by
      rw [cocompact_eq_atBot_atTop, eventually_sup]
      exact ⟨(hbt i).eventually (eventually_ge_atTop _),
        (htt i).eventually (eventually_ge_atTop _)⟩)
  have hdiag (y : Fin n → ℝ) : ∑ i, D i (y i) ≤ energy A b y := by
    unfold D energy
    rw [Finset.sum_sub_distrib]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    gcongr with i _
    exact Finset.single_le_sum (f := fun j => A i j * Real.exp (y i + y j))
      (fun j _ => (mul_pos (hA i j) (Real.exp_pos _)).le)
      (Finset.mem_univ i)
  let C (i : Fin n) := energy A b 0 - ∑ j ∈ Finset.univ.erase i, D j (base j)
  have hcoord (y : Fin n → ℝ) (hy : energy A b y ≤ energy A b 0) (i : Fin n) :
      D i (y i) ≤ C i := by
    have h1 := (hdiag y).trans hy
    have h2 := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ => hbase j (y j)
    rw [← Finset.sum_erase_add _ (fun j => D j (y j)) (Finset.mem_univ i)] at h1
    dsimp [C]
    linarith
  choose lo hlo using fun i => eventually_atBot.mp ((hbt i).eventually (eventually_gt_atTop (C i)))
  choose hi hhi using fun i => eventually_atTop.mp ((htt i).eventually (eventually_gt_atTop (C i)))
  let K : Set (Fin n → ℝ) := Icc lo hi
  have hK : IsCompact K := isCompact_Icc
  have hmem (y : Fin n → ℝ) (hy : energy A b y ≤ energy A b 0) : y ∈ K := by
    exact ⟨fun i => le_of_not_ge fun h => (not_lt_of_ge (hcoord y hy i)) (hlo i _ h),
      fun i => le_of_not_ge fun h => (not_lt_of_ge (hcoord y hy i)) (hhi i _ h)⟩
  obtain ⟨y, hy, hymin⟩ := hK.exists_isMinOn ⟨0, hmem 0 le_rfl⟩ hcont.continuousOn
  have hmin (z : Fin n → ℝ) : energy A b y ≤ energy A b z := by
    by_cases hz : energy A b z ≤ energy A b 0
    · exact hymin (hmem z hz)
    · exact (hymin (hmem 0 le_rfl)).trans (le_of_not_ge hz)
  refine ⟨y, hmin, fun k => ?_⟩
  let δ (i : Fin n) : ℝ := if i = k then 1 else 0
  let path (t : ℝ) (i : Fin n) := y i + t * δ i
  have hpath : path 0 = y := by ext i; simp [path]
  have hder i : HasDerivAt (fun t => path t i) (δ i) 0 := by
    simpa [path] using ((hasDerivAt_id (0 : ℝ)).mul_const (δ i)).const_add (y i)
  have hfirst : HasDerivAt (fun t => energy A b (path t))
    ((∑ i, ∑ j, A i j * (Real.exp (y i + y j) * (δ i + δ j))) / 2 -
      ∑ i, b i * δ i) 0 := by
    unfold energy
    refine (HasDerivAt.div_const (HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ => ?_) 2).sub (HasDerivAt.fun_sum fun i _ =>
        (hder i).const_mul (b i))
    rw [← congrFun hpath i, ← congrFun hpath j]
    exact (((hder i).add (hder j)).exp).const_mul (A i j)
  have hloc : IsLocalMin (fun t => energy A b (path t)) 0 :=
    Filter.Eventually.of_forall fun t => by
      change energy A b (path 0) ≤ energy A b (path t)
      rw [hpath]
      exact hmin (path t)
  have hzero := hloc.hasDerivAt_eq_zero hfirst
  have hsplit : (∑ i, ∑ j, A i j * (Real.exp (y i + y j) * (δ i + δ j))) =
      (∑ i, ∑ j, (A i j * Real.exp (y i + y j)) * δ i) +
      ∑ j, ∑ i, (A i j * Real.exp (y i + y j)) * δ j := by
    simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => (A i j * Real.exp (y i + y j)) * δ j)]
  rw [hsplit] at hzero
  simp only [δ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at hzero
  have hsym_sum : (∑ i, A i k * Real.exp (y i + y k)) =
      ∑ j, A k j * Real.exp (y k + y j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hsym i k, add_comm]
  rw [hsym_sum] at hzero
  have he : (∑ j, A k j * Real.exp (y k + y j)) = b k := by linarith
  simpa only [Real.exp_add, mul_assoc] using he
