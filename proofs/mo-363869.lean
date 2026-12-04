import OMAStatements.S_mo_363869

/-!
Construction of a `3 × 4` compressed-sensing matrix that partitions every
`2`-sparse signal in `ℝ^4` into `2` singletons via a two-coloring decoder,
together with a proof that no matrix with at most `3` rows can recover all
`2`-sparse signals.
-/

private lemma exactlySparse_iff_card {x : Fin 4 → ℝ} :
    OMA.S_mo_363869.ExactlySparse 2 x ↔
      (Finset.univ.filter (fun i : Fin 4 => x i ≠ 0)).card = 2 := by
  rw [OMA.S_mo_363869.ExactlySparse]
  have hset : (↑(Finset.univ.filter (fun i : Fin 4 => x i ≠ 0)) : Set (Fin 4)) =
      Function.support x := by
    ext i
    simp
  rw [← hset, Set.ncard_coe_finset]

private lemma exists_two_sparse_diff (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    ∃ x y : Fin 4 → ℝ, OMA.S_mo_363869.ExactlySparse 2 x ∧
      OMA.S_mo_363869.ExactlySparse 2 y ∧ x ≠ y ∧ x - y = v := by
  let S : Finset (Fin 4) := Finset.univ.filter (fun i => v i ≠ 0)
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hcard0 : S.card = 0 := by omega
    rw [Finset.card_eq_zero] at hcard0
    apply hv
    ext i
    simp only [Pi.zero_apply]
    by_contra hvi
    have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩
    rw [hcard0] at hi
    exact Finset.notMem_empty i hi
  have hS_le : S.card ≤ 4 := by simpa using S.card_le_univ
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hva : v a ≠ 0 := by
      have haS : a ∈ S := by rw [ha]; simp
      exact (Finset.mem_filter.mp haS).2
    have hother : ∀ i : Fin 4, i ≠ a → v i = 0 := by
      intro i hia
      by_contra hvi
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩
      rw [ha, Finset.mem_singleton] at hi
      exact hia hi
    fin_cases a <;> dsimp at ha hva hother
    · have hv2 : (2 : ℝ) * v 0 ≠ 0 := mul_ne_zero (by norm_num) hva
      refine ⟨![2 * v 0, 1, 0, 0], ![v 0, 1, 0, 0], ?_, ?_, ?_, ?_⟩
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hv2]
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hva]
      · intro hxy
        have := congrFun hxy 0
        simp only [Matrix.cons_val_zero] at this
        exact hva (by linarith)
      · ext i; fin_cases i <;> simp [hother 1 (by decide),
          hother 2 (by decide), hother 3 (by decide)] <;> ring
    · have hv2 : (2 : ℝ) * v 1 ≠ 0 := mul_ne_zero (by norm_num) hva
      refine ⟨![1, 2 * v 1, 0, 0], ![1, v 1, 0, 0], ?_, ?_, ?_, ?_⟩
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hv2]
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hva]
      · intro hxy
        have := congrFun hxy 1
        simp at this
        exact hva (by linarith)
      · ext i; fin_cases i <;> simp [hother 0 (by decide),
          hother 2 (by decide), hother 3 (by decide)] <;> ring
    · have hv2 : (2 : ℝ) * v 2 ≠ 0 := mul_ne_zero (by norm_num) hva
      refine ⟨![1, 0, 2 * v 2, 0], ![1, 0, v 2, 0], ?_, ?_, ?_, ?_⟩
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hv2]
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hva]
      · intro hxy
        have := congrFun hxy 2
        simp only [Matrix.cons_val] at this
        exact hva (by linarith)
      · ext i; fin_cases i <;> simp [hother 0 (by decide),
          hother 1 (by decide), hother 3 (by decide)] <;> ring
    · have hv2 : (2 : ℝ) * v 3 ≠ 0 := mul_ne_zero (by norm_num) hva
      refine ⟨![1, 0, 0, 2 * v 3], ![1, 0, 0, v 3], ?_, ?_, ?_, ?_⟩
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hv2]
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hva]
      · intro hxy
        have := congrFun hxy 3
        simp only [Matrix.cons_val] at this
        exact hva (by linarith)
      · ext i; fin_cases i <;> simp [hother 0 (by decide),
          hother 1 (by decide), hother 2 (by decide)] <;> ring
  · refine ⟨fun i => 2 * v i, v, ?_, ?_, ?_, ?_⟩
    · rw [exactlySparse_iff_card]
      have hfilt : Finset.univ.filter (fun i : Fin 4 => 2 * v i ≠ 0) = S := by
        ext i
        simp [S]
      rw [hfilt, h2]
    · rw [exactlySparse_iff_card]
      exact h2
    · intro hxy
      apply hv
      ext i
      have h := congrFun hxy i
      simp only [Pi.zero_apply]
      linarith
    · ext i; simp; ring
  · have hcomp : Sᶜ.card = 1 := by
      have hc := Finset.card_compl_add_card S
      simp only [Fintype.card_fin] at hc
      omega
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcomp
    have hvd : v d = 0 := by
      by_contra hne
      have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hdc : d ∈ Sᶜ := by rw [hd]; simp
      exact (Finset.mem_compl.mp hdc) hdS
    have hother : ∀ i : Fin 4, i ≠ d → v i ≠ 0 := by
      intro i hid
      by_contra hvi
      have hic : i ∈ Sᶜ := by simp [S, hvi]
      rw [hd, Finset.mem_singleton] at hic
      exact hid hic
    fin_cases d <;> dsimp at hd hvd hother
    · have hv1 := hother 1 (by decide)
      have hv2 := hother 2 (by decide)
      have hv3 := hother 3 (by decide)
      have hv12 : (2 : ℝ) * v 1 ≠ 0 := mul_ne_zero (by norm_num) hv1
      refine ⟨![0, 2 * v 1, v 2, 0], ![0, v 1, 0, -v 3], ?_, ?_, ?_, ?_⟩
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hv12, hv2]
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hv1, hv3]
      · intro hxy
        have := congrFun hxy 2
        simp only [Matrix.cons_val] at this
        exact hv2 this
      · ext i; fin_cases i <;> simp [hvd] <;> ring
    · have hv0 := hother 0 (by decide)
      have hv2 := hother 2 (by decide)
      have hv3 := hother 3 (by decide)
      have hv02 : (2 : ℝ) * v 0 ≠ 0 := mul_ne_zero (by norm_num) hv0
      refine ⟨![2 * v 0, 0, v 2, 0], ![v 0, 0, 0, -v 3], ?_, ?_, ?_, ?_⟩
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hv02, hv2]
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hv0, hv3]
      · intro hxy
        have := congrFun hxy 2
        simp only [Matrix.cons_val] at this
        exact hv2 this
      · ext i; fin_cases i <;> simp [hvd] <;> ring
    · have hv0 := hother 0 (by decide)
      have hv1 := hother 1 (by decide)
      have hv3 := hother 3 (by decide)
      have hv02 : (2 : ℝ) * v 0 ≠ 0 := mul_ne_zero (by norm_num) hv0
      refine ⟨![2 * v 0, v 1, 0, 0], ![v 0, 0, 0, -v 3], ?_, ?_, ?_, ?_⟩
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hv02, hv1]
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hv0, hv3]
      · intro hxy
        have := congrFun hxy 1
        simp only [Matrix.cons_val_one] at this
        exact hv1 this
      · ext i; fin_cases i <;> simp [hvd] <;> ring
    · have hv0 := hother 0 (by decide)
      have hv1 := hother 1 (by decide)
      have hv2 := hother 2 (by decide)
      have hv02 : (2 : ℝ) * v 0 ≠ 0 := mul_ne_zero (by norm_num) hv0
      refine ⟨![2 * v 0, v 1, 0, 0], ![v 0, 0, -v 2, 0], ?_, ?_, ?_, ?_⟩
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hv02, hv1]
      · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
        simp [hv0, hv2]
      · intro hxy
        have := congrFun hxy 1
        simp only [Matrix.cons_val_one] at this
        exact hv1 this
      · ext i; fin_cases i <;> simp [hvd] <;> ring
  · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h4)
    have hnz : ∀ i : Fin 4, v i ≠ 0 := by
      intro i
      have hi : i ∈ S := by rw [hSu]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    refine ⟨![v 0, v 1, 0, 0], ![0, 0, -v 2, -v 3], ?_, ?_, ?_, ?_⟩
    · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
      simp [hnz 0, hnz 1]
    · rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four]
      simp [hnz 2, hnz 3]
    · intro hxy
      have := congrFun hxy 0
      simp only [Matrix.cons_val_zero] at this
      exact hnz 0 this
    · ext i; fin_cases i <;> simp <;> ring

private noncomputable def twoColorDecode (y : Fin 3 → ℝ) : Fin 4 → Fin 2 := by
  classical
  exact if y 2 = 0 ∨ y 0 = y 1 then ![0, 1, 0, 1] else ![0, 0, 1, 1]

theorem OMA.solution : type_of% @OMA.S_mo_363869.main := by
  refine ⟨2, 4, 3, le_rfl, by norm_num, by norm_num, ?_, ?_⟩
  · let A : Matrix (Fin 3) (Fin 4) ℝ :=
      ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]
    refine ⟨A, twoColorDecode, ?_⟩
    intro x hx c
    rw [exactlySparse_iff_card, Finset.card_filter, Fin.sum_univ_four] at hx
    have hy0 : (A.mulVec x) 0 = x 0 + x 3 := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hy1 : (A.mulVec x) 1 = x 1 + x 3 := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hy2 : (A.mulVec x) 2 = x 2 + x 3 := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;>
      by_cases h2 : x 2 = 0 <;> by_cases h3 : x 3 = 0 <;>
      simp [h0, h1, h2, h3] at hx
    · -- {2, 3} active
      have hcond : (A.mulVec x) 2 = 0 ∨ (A.mulVec x) 0 = (A.mulVec x) 1 := by
        right; simp [hy0, hy1, h0, h1]
      have hdec : twoColorDecode (A.mulVec x) = ![0, 1, 0, 1] := by
        rw [twoColorDecode, if_pos hcond]
      fin_cases c
      · refine ⟨2, ⟨h2, by simp [hdec]⟩, ?_⟩
        intro j hj; fin_cases j <;> simp_all
      · refine ⟨3, ⟨h3, by simp [hdec]⟩, ?_⟩
        intro j hj; fin_cases j <;> simp_all
    · -- {1, 3} active
      have hcond : ¬ ((A.mulVec x) 2 = 0 ∨ (A.mulVec x) 0 = (A.mulVec x) 1) := by
        simp [hy0, hy1, hy2, h0, h1, h2, h3]
      have hdec : twoColorDecode (A.mulVec x) = ![0, 0, 1, 1] := by
        rw [twoColorDecode, if_neg hcond]
      fin_cases c
      · refine ⟨1, ⟨h1, by simp [hdec]⟩, ?_⟩
        intro j hj; fin_cases j <;> simp_all
      · refine ⟨3, ⟨h3, by simp [hdec]⟩, ?_⟩
        intro j hj; fin_cases j <;> simp_all
    · -- {1, 2} active
      have hcond : ¬ ((A.mulVec x) 2 = 0 ∨ (A.mulVec x) 0 = (A.mulVec x) 1) := by
        simp [hy0, hy1, hy2, h0, h2, h3]
        exact Ne.symm h1
      have hdec : twoColorDecode (A.mulVec x) = ![0, 0, 1, 1] := by
        rw [twoColorDecode, if_neg hcond]
      fin_cases c
      · refine ⟨1, ⟨h1, by simp [hdec]⟩, ?_⟩
        intro j hj; fin_cases j <;> simp_all
      · refine ⟨2, ⟨h2, by simp [hdec]⟩, ?_⟩
        intro j hj; fin_cases j <;> simp_all
    · -- {0, 3} active
      have hcond : ¬ ((A.mulVec x) 2 = 0 ∨ (A.mulVec x) 0 = (A.mulVec x) 1) := by
        simp [hy0, hy1, hy2, h0, h1, h2, h3]
      have hdec : twoColorDecode (A.mulVec x) = ![0, 0, 1, 1] := by
        rw [twoColorDecode, if_neg hcond]
      fin_cases c
      · refine ⟨0, ⟨h0, by simp [hdec]⟩, ?_⟩
        intro j hj; fin_cases j <;> simp_all
      · refine ⟨3, ⟨h3, by simp [hdec]⟩, ?_⟩
        intro j hj; fin_cases j <;> simp_all
    · -- {0, 2} active
      have hcond : ¬ ((A.mulVec x) 2 = 0 ∨ (A.mulVec x) 0 = (A.mulVec x) 1) := by
        simp [hy0, hy1, hy2, h0, h1, h2, h3]
      have hdec : twoColorDecode (A.mulVec x) = ![0, 0, 1, 1] := by
        rw [twoColorDecode, if_neg hcond]
      fin_cases c
      · refine ⟨0, ⟨h0, by simp [hdec]⟩, ?_⟩
        intro j hj; fin_cases j <;> simp_all
      · refine ⟨2, ⟨h2, by simp [hdec]⟩, ?_⟩
        intro j hj; fin_cases j <;> simp_all
    · -- {0, 1} active
      have hcond : (A.mulVec x) 2 = 0 ∨ (A.mulVec x) 0 = (A.mulVec x) 1 := by
        left; simp [hy2, h2, h3]
      have hdec : twoColorDecode (A.mulVec x) = ![0, 1, 0, 1] := by
        rw [twoColorDecode, if_pos hcond]
      fin_cases c
      · refine ⟨0, ⟨h0, by simp [hdec]⟩, ?_⟩
        intro j hj; fin_cases j <;> simp_all
      · refine ⟨1, ⟨h1, by simp [hdec]⟩, ?_⟩
        intro j hj; fin_cases j <;> simp_all
  · intro r hr B hrec
    have hfinrank : Module.finrank ℝ (Fin r → ℝ) < Module.finrank ℝ (Fin 4 → ℝ) := by
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
      omega
    have hker : LinearMap.ker (Matrix.mulVecLin B) ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt hfinrank
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hBv : B.mulVec v = 0 := by simpa using hv_ker
    obtain ⟨x, y, hx, hy, hxy, hsub⟩ := exists_two_sparse_diff v hv_ne
    have hBxy : B.mulVec x = B.mulVec y := by
      apply sub_eq_zero.mp
      rw [← Matrix.mulVec_sub, hsub, hBv]
    exact hxy (hrec hx hy hBxy)
