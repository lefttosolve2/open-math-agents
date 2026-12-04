import OMAStatements.S_mo_105395

open OMA.S_mo_105395
open scoped InnerProductSpace

lemma oma_diff_mem {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : I → H) {s : Set I} {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    v i - v j ∈ directions v s := by
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨i, hi, j, hj, rfl⟩

lemma oma_cos {I H : Type} [Infinite I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v n : I → H) (c : ℝ) (hv : FacetNormals v n)
    (hc : ∀ i j, i ≠ j → inner ℝ (n i) (n j) = c) : c = 0 := by
  classical
  let S : Set H := {x | ∃ i ∈ (Set.univ : Set I), ∃ j ∈ (Set.univ : Set I), x = v i - v j}
  have hfin : ∀ x ∈ Submodule.span ℝ S, ∃ t : Finset I, ∀ i ∉ t, inner ℝ (n i) x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, -, j, -, rfl⟩ := hx
      refine ⟨{i, j}, fun a ha => (hv.2.2.1 a _).mp (oma_diff_mem v ?_ ?_)⟩
      · simpa [eq_comm] using fun h : a = i => ha (by simp [h])
      · simpa [eq_comm] using fun h : a = j => ha (by simp [h])
    | zero => exact ⟨∅, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      refine ⟨s ∪ t, fun i hi => ?_⟩
      simp only [Finset.mem_union, not_or] at hi
      simp [inner_add_right, hs i hi.1, ht i hi.2]
    | smul a x _ hx =>
      obtain ⟨s, hs⟩ := hx
      exact ⟨s, fun i hi => by simp [inner_smul_right, hs i hi]⟩
  let a : I := Classical.choice (inferInstance : Nonempty I)
  by_contra hne
  have ha : n a ∈ closure (↑(Submodule.span ℝ S) : Set H) := by
    change n a ∈ directions v Set.univ
    rw [hv.1]
    trivial
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp ha |c| (abs_pos.mpr hne)
  obtain ⟨s, hs⟩ := hfin x hx
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (insert a s)
  simp only [Finset.mem_insert, not_or] at hi
  have h := abs_real_inner_le_norm (n i) (n a - x)
  rw [inner_sub_right, hc i a hi.1, hs i hi.2, sub_zero, hv.2.1 i, one_mul] at h
  rw [dist_eq_norm] at hdist
  exact (not_lt_of_ge h) hdist

def oma_basis (i : ℕ) : Model := lp.single 2 i (1 : ℝ)

lemma oma_coord (i : ℕ) (x : Model) : inner ℝ (oma_basis i) x = x i := by
  change (∑' j : ℕ, inner ℝ ((oma_basis i) j) (x j)) = x i
  rw [tsum_eq_single i]
  · simp [oma_basis, lp.single_apply]
  · intro j hj
    simp [oma_basis, lp.single_apply, hj]

lemma oma_probe (x : Model) : Summable (fun i : ℕ => ‖x i‖ ^ (2 : ℝ)) := by
  simpa using (lp.memℓp x).summable (by norm_num)

lemma oma_atTop (x : Model) : Filter.Tendsto (fun i : ℕ => ‖x i‖ ^ (2 : ℝ)) Filter.atTop (nhds 0) := by
  exact (oma_probe x).tendsto_atTop_zero

noncomputable def oma_vertex (k i : ℕ) : Model := ((k : ℝ) + 1) • oma_basis i

noncomputable def oma_span (k : ℕ) (s : Set ℕ) : Submodule ℝ Model :=
  Submodule.span ℝ {x | ∃ i ∈ s, ∃ j ∈ s, x = oma_vertex k i - oma_vertex k j}

lemma oma_inner_diff (k i j : ℕ) (x : Model) :
    inner ℝ (oma_vertex k i - oma_vertex k j) x = ((k : ℝ) + 1) * (x i - x j) := by
  simp [oma_vertex, inner_sub_left, inner_smul_left, oma_coord, mul_sub]

lemma oma_orthogonal_coords (k : ℕ) (s : Set ℕ)
    (hs : ∀ᶠ i in Filter.atTop, i ∈ s) (x : Model) :
    x ∈ (oma_span k s)ᗮ ↔ ∀ i ∈ s, x i = 0 := by
  constructor
  · intro hx i hi
    have hc : ∀ j ∈ s, x j = x i := by
      intro j hj
      have hw : oma_vertex k j - oma_vertex k i ∈ oma_span k s :=
        Submodule.subset_span ⟨j, hj, i, hi, rfl⟩
      have hh : inner ℝ (oma_vertex k j - oma_vertex k i) x = 0 := hx _ hw
      rw [oma_inner_diff] at hh
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hk)
    have ht : Filter.Tendsto (fun _ : ℕ => ‖x i‖ ^ (2 : ℝ)) Filter.atTop (nhds 0) := by
      apply (oma_atTop x).congr'
      filter_upwards [hs] with j hj
      rw [hc j hj]
    have hz : ‖x i‖ ^ (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    have hz' : ‖x i‖ ^ (2 : ℕ) = 0 := by
      simpa only [Real.rpow_natCast] using (show ‖x i‖ ^ ((2 : ℕ) : ℝ) = 0 by simpa using hz)
    simpa using hz'
  · intro hx w hw
    change w ∈ Submodule.span ℝ {y | ∃ i ∈ s, ∃ j ∈ s, y = oma_vertex k i - oma_vertex k j} at hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, j, hj, rfl⟩ := hy
      simp [oma_inner_diff, hx i hi, hx j hj]
    | zero => simp
    | add y z _ _ hy hz => simp [inner_add_left, hy, hz]
    | smul a y _ hy => simp [inner_smul_left, hy]

lemma oma_basis_apply (i j : ℕ) : oma_basis i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    simp [oma_basis, lp.single_apply]
  · simp [oma_basis, lp.single_apply, h]

lemma oma_normals (k : ℕ) : FacetNormals (oma_vertex k) oma_basis := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (oma_span k Set.univ).topologicalClosure = ⊤
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    apply le_antisymm ?_ bot_le
    intro x hx
    have h := (oma_orthogonal_coords k Set.univ (by simp) x).mp hx
    have hz : x = 0 := by
      ext i
      simpa using h i (Set.mem_univ i)
    simp [hz]
  · intro i
    have h := real_inner_self_eq_norm_sq (oma_basis i)
    rw [oma_coord, oma_basis_apply, if_pos rfl] at h
    nlinarith [norm_nonneg (oma_basis i)]
  · intro i x
    let s : Set ℕ := {i}ᶜ
    have hs : ∀ᶠ j in Filter.atTop, j ∈ s := by
      filter_upwards [Filter.eventually_gt_atTop i] with j hj
      simpa [s] using (ne_of_gt hj)
    change x ∈ (oma_span k s).topologicalClosure ↔ inner ℝ (oma_basis i) x = 0
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    constructor
    · intro hx
      have hb : oma_basis i ∈ (oma_span k s)ᗮ := by
        apply (oma_orthogonal_coords k s hs _).mpr
        intro j hj
        have hji : j ≠ i := by simpa [s] using hj
        simp [oma_basis_apply, hji]
      exact hx _ hb
    · intro hx y hy
      have hc := (oma_orthogonal_coords k s hs y).mp hy
      have hy' : y = y i • oma_basis i := by
        ext j
        by_cases hji : j = i
        · subst j
          simp [oma_basis_apply, lp.coeFn_smul]
        · have hj : j ∈ s := by simpa [s] using hji
          simp [oma_basis_apply, hji, hc j hj, lp.coeFn_smul]
      calc
        inner ℝ y x = inner ℝ (y i • oma_basis i) x := congrArg (fun z : Model => inner ℝ z x) hy'
        _ = 0 := by simp [inner_smul_left, hx]
  · intro i j hij
    rw [real_inner_comm, oma_inner_diff]
    have hji : j ≠ i := hij.symm
    rw [oma_basis_apply i i, if_pos rfl, oma_basis_apply i j, if_neg hji]
    positivity

lemma oma_dist_sq (k i j : ℕ) (hij : i ≠ j) :
    dist (oma_vertex k i) (oma_vertex k j) ^ 2 = 2 * ((k : ℝ) + 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, oma_vertex, inner_smul_left, inner_smul_right,
    oma_coord, oma_basis_apply]
  simp [hij, hij.symm] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_105395.main := by
  constructor
  · intro I H _ _ _ _ v n c hv hc
    exact oma_cos v n c hv hc
  · refine ⟨oma_vertex, fun _ => oma_basis, ?_, ?_⟩
    · intro k
      refine ⟨oma_normals k, fun i j hij => ?_⟩
      rw [oma_coord, oma_basis_apply, if_neg hij]
    · intro k l hkl
      rintro ⟨e, he⟩
      have h01 : (0 : ℕ) ≠ 1 := by decide
      have he01 : e 0 ≠ e 1 := e.injective.ne h01
      have h : dist (oma_vertex k 0) (oma_vertex k 1) ^ 2 =
          dist (oma_vertex l (e 0)) (oma_vertex l (e 1)) ^ 2 :=
        congrArg (fun a : ℝ => a ^ 2) (he 0 1)
      rw [oma_dist_sq k 0 1 h01, oma_dist_sq l _ _ he01] at h
      have hs : ((k : ℝ) + 1) ^ 2 = ((l : ℝ) + 1) ^ 2 := by linarith only [h]
      have hfactor : ((k : ℝ) - l) * ((k : ℝ) + l + 2) = 0 := by
        nlinarith only [hs]
      have hpos : (k : ℝ) + l + 2 ≠ 0 := by positivity
      have heq : (k : ℝ) = (l : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hpos)
      exact hkl (by exact_mod_cast heq)
