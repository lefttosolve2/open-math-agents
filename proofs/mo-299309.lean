import OMAStatements.S_mo_299309

open Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_299309.main := by
  intro X _ hLength S hS
  refine ⟨S + 1, by linarith, ?_⟩
  intro n v hv
  classical
  let I := Fin (n + 1)
  let Δ := ↥(stdSimplex ℝ I)
  choose γ hγ using fun i : I => hLength (v 0) (v i) 1 zero_lt_one
  let q (i : I) (x : Δ) : ℝ := x.val i
  have hq (i : I) : Continuous (q i) := (continuous_apply i).comp continuous_subtype_val
  have hcoord (i : I) (x : Δ) : q i x ∈ Set.Icc (0 : ℝ) 1 :=
    mem_Icc_of_mem_stdSimplex x.property i
  have hpair (x : Δ) (i j : I) (hne : i ≠ j) : q i x + q j x ≤ 1 := by
    have hsum : (∑ k : I, q k x) = 1 := x.property.2
    rw [← hsum]
    calc
      q i x + q j x = ∑ k ∈ ({i, j} : Finset I), q k x := by simp [hne]
      _ ≤ ∑ k : I, q k x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
          (hcoord k x).1
  let t (i : I) (x : Δ) : unitInterval :=
    ⟨max 0 (2 * q i x - 1), le_max_left _ _,
      max_le zero_le_one (by linarith [(hcoord i x).2])⟩
  have ht (i : I) : Continuous (t i) := by
    apply Continuous.subtype_mk
    exact continuous_const.max ((continuous_const.mul (hq i)).sub continuous_const)
  let g (i : I) (x : Δ) : X := γ i (t i x)
  have hg (i : I) : Continuous (g i) := (γ i).continuous.comp (ht i)
  have gzero (i : I) (x : Δ) (h : q i x ≤ 1 / 2) : g i x = v 0 := by
    have he : t i x = 0 := Subtype.ext (max_eq_left (by linarith))
    change γ i (t i x) = v 0
    rw [he, (γ i).source]
  let f (x : Δ) : X :=
    if h : ∃ i : I, 1 / 2 < q i x then g h.choose x else v 0
  have fcenter (x : Δ) (hx : ∀ i, q i x ≤ 1 / 2) : f x = v 0 := by
    exact dif_neg (by simpa [not_lt] using hx)
  have fsector (i : I) (x : Δ) (hx : 1 / 2 ≤ q i x) : f x = g i x := by
    dsimp only [f]
    split
    · rename_i h
      have he : h.choose = i := by
        by_contra hn
        linarith [hpair x h.choose i hn, h.choose_spec]
      rw [he]
    · rename_i h
      exact (gzero i x (le_of_not_gt fun hi => h ⟨i, hi⟩)).symm
  have hcont : Continuous f := by
    rw [continuous_iff_isClosed]
    intro A hA
    let center : Set Δ := {x | ∀ i, q i x ≤ 1 / 2}
    let sector (i : I) : Set Δ := {x | 1 / 2 ≤ q i x}
    have hc : IsClosed center := by
      have he : center = ⋂ i : I, {x : Δ | q i x ≤ 1 / 2} := by
        ext x
        simp [center]
      rw [he]
      exact isClosed_iInter (fun i => isClosed_le (hq i) continuous_const)
    have hs (i : I) : IsClosed (sector i) := isClosed_le continuous_const (hq i)
    have heq : f ⁻¹' A = (center ∩ (fun _ : Δ => v 0) ⁻¹' A) ∪
        ⋃ i, sector i ∩ g i ⁻¹' A := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
      constructor
      · intro hx
        by_cases h : ∃ i : I, 1 / 2 < q i x
        · obtain ⟨i, hi⟩ := h
          exact Or.inr ⟨i, hi.le, fsector i x hi.le ▸ hx⟩
        · have h' : x ∈ center := fun i => le_of_not_gt fun hi => h ⟨i, hi⟩
          exact Or.inl ⟨h', fcenter x h' ▸ hx⟩
      · rintro (⟨hc', ha⟩ | ⟨i, hs', ha⟩)
        · rwa [fcenter x hc']
        · rwa [fsector i x hs']
    rw [heq]
    exact (hc.inter (hA.preimage continuous_const)).union
      (isClosed_iUnion_of_finite fun i => (hs i).inter (hA.preimage (hg i)))
  refine ⟨⟨f, hcont⟩, ?_, ?_⟩
  · intro i
    let vertex : Δ := ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩
    have hqi : q i vertex = 1 := by simp [q, vertex]
    have hti : t i vertex = 1 := by
      apply Subtype.ext
      change max (0 : ℝ) (2 * q i vertex - 1) = 1
      rw [hqi]
      norm_num
    change f vertex = v i
    rw [fsector i vertex (by rw [hqi]; norm_num)]
    simp [g, hti]
  · intro x
    change dist (f x) (v 0) ≤ S + 1
    dsimp only [f]
    split
    · rename_i h
      let i := h.choose
      change dist (γ i (t i x)) (v 0) ≤ S + 1
      have he := (eVariationOn.edist_le (fun u : unitInterval => γ i u)
        (Set.mem_univ (t i x)) (Set.mem_univ (0 : unitInterval))).trans (hγ i)
      rw [(γ i).source, edist_dist] at he
      have hle : dist (γ i (t i x)) (v 0) ≤ dist (v 0) (v i) + 1 :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
      linarith [hv 0 i]
    · simpa using (show 0 ≤ S + 1 by linarith)
