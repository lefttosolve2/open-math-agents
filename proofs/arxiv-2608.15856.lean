import OMAStatements.S_arxiv_2608_15856

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856.main := by
  classical
  intro k A _ _ _ 𝒜 _ hNoeth hzero
  let S : Set A := {x | ∃ n : ℕ, 0 < n ∧ x ∈ 𝒜 n}
  obtain ⟨U, hU⟩ := isNoetherian_def.mp hNoeth (Submodule.span A S)
  obtain ⟨T, hT, hUT⟩ := Submodule.subset_span_finite_of_subset_span
    (R := A) (hU ▸ Submodule.subset_span (s := (U : Set A)))
  have hspan : Submodule.span A (T : Set A) = Submodule.span A S :=
    le_antisymm (Submodule.span_mono hT) (hU ▸ Submodule.span_le.mpr hUT)
  have hdegree : ∀ t ∈ T, ∃ d : ℕ, 0 < d ∧ t ∈ 𝒜 d := fun t ht => hT ht
  choose! degree hdpos hdmem using hdegree
  let D := Algebra.adjoin k (T : Set A)
  let proj (n : ℕ) : A →ₗ[k] A :=
    (𝒜 n).subtype.comp ((DirectSum.component k ℕ (fun n => 𝒜 n) n).comp
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap)
  have hp (n : ℕ) (x : A) : proj n x = (DirectSum.decompose 𝒜 x n : A) := rfl
  have components (n : ℕ) : (𝒜 n).FG ∧ 𝒜 n ≤ D.toSubmodule := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst n
        have hz : 𝒜 0 = Submodule.span k {1} := by
          ext x
          change x ∈ (𝒜 0 : Set A) ↔ x ∈ Submodule.span k {1}
          rw [hzero, Submodule.mem_span_singleton]
          simp [Algebra.smul_def]
        refine ⟨hz ▸ Submodule.fg_span_singleton _, ?_⟩
        intro x hx
        obtain ⟨c, rfl⟩ := hzero ▸ (show x ∈ (𝒜 0 : Set A) from hx)
        exact D.algebraMap_mem c
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      let W (t : A) : Submodule k A :=
        if degree t ≤ n then (𝒜 (n - degree t)).map (LinearMap.mulRight k t) else ⊥
      have hfg : (T.sup W).FG := by
        apply Submodule.fg_finset_sup
        intro t ht
        by_cases hle : degree t ≤ n
        · simp only [W, if_pos hle]
          exact (ih _ (by have := hdpos t ht; omega)).1.map _
        · simp [W, hle, Submodule.fg_bot]
      have hreverse : T.sup W ≤ 𝒜 n := by
        apply Finset.sup_le
        intro t ht
        by_cases hle : degree t ≤ n
        · simp only [W, if_pos hle]
          rintro _ ⟨a, ha, rfl⟩
          change a * t ∈ 𝒜 n
          simpa only [Nat.sub_add_cancel hle] using SetLike.mul_mem_graded ha (hdmem t ht)
        · simp [W, hle]
      have hforward : 𝒜 n ≤ T.sup W := by
        intro x hx
        obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp (hspan.symm ▸
          Submodule.subset_span (s := S) ⟨n, hnpos, hx⟩ : x ∈ Submodule.span A (T : Set A))
        have hpx : proj n x = x := by
          rw [hp, DirectSum.decompose_of_mem 𝒜 hx]
          simp
        rw [← hpx, ← hf, map_sum]
        apply Submodule.sum_mem
        intro t ht
        apply (Finset.le_sup (f := W) ht)
        rw [hp]
        change (DirectSum.decompose 𝒜 (f t * t) n : A) ∈ W t
        rw [DirectSum.coe_decompose_mul_of_right_mem 𝒜 n (hdmem t ht)]
        by_cases hle : degree t ≤ n
        · simp only [W, if_pos hle]
          exact Submodule.mem_map_of_mem (DirectSum.decompose 𝒜 (f t) _).property
        · simp [W, hle]
      refine ⟨le_antisymm hforward hreverse ▸ hfg, hforward.trans ?_⟩
      apply Finset.sup_le
      intro t ht
      by_cases hle : degree t ≤ n
      · simp only [W, if_pos hle]
        rintro _ ⟨a, ha, rfl⟩
        exact D.mul_mem ((ih _ (by have := hdpos t ht; omega)).2 ha)
          (Algebra.subset_adjoin ht)
      · simp [W, hle]
  refine ⟨⟨⟨T, ?_⟩⟩, fun n => Module.Finite.iff_fg.mpr (components n).1⟩
  apply top_unique
  intro x _
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  exact D.sum_mem fun n _ => (components n).2 (DirectSum.decompose 𝒜 x n).property
