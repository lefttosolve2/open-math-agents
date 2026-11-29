import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R3
-- Credit: @heftystepon123-bit

open scoped Classical BigOperators in
open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3.H1 := by
  intro d F hF hd S hNC
  have hlines : ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, (∃ x y : ℝ², x ≠ y ∧ L = line[ℝ, x, y]) ∧
        ∀ p : ℝ², p ∈ L → MvPolynomial.eval (fun i => p i) F = 0) → A.card ≤ d := by
    intro A hA
    have hp0 : ∃ p₀ : ℝ², MvPolynomial.eval (fun i => p₀ i) F ≠ 0 := by
      by_contra h
      push Not at h
      exact hF (MvPolynomial.funext fun x => by simpa using h (WithLp.toLp 2 x))
    obtain ⟨p₀, hp₀⟩ := hp0
    let xL : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : L ∈ A then Classical.choose (hA L h).1 else 0
    let yL : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
      if h : L ∈ A then Classical.choose (Classical.choose_spec (hA L h).1) else 0
    have hxy : ∀ L ∈ A, xL L ≠ yL L ∧ L = line[ℝ, xL L, yL L] := fun L hL => by
      simp only [xL, yL, dif_pos hL]
      exact Classical.choose_spec (Classical.choose_spec (hA L hL).1)
    let pairs := (A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ ∃ q : ℝ², q ∈ p.1 ∧ q ∈ p.2
    let qP : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → ℝ² := fun p =>
      if h : ∃ q : ℝ², q ∈ p.1 ∧ q ∈ p.2 then Classical.choose h else 0
    let badVec : Finset ℝ² := A.image (fun L => yL L - xL L) ∪ pairs.image (fun p => qP p - p₀)
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (badVec.image fun w : ℝ² => w 1 / w 0)
    have hdet : ∀ w ∈ badVec, w ≠ 0 → w 1 - s * w 0 ≠ 0 := by
      intro w hw hw0 heq
      by_cases h0 : w 0 = 0
      · apply hw0; ext i; fin_cases i
        · exact h0
        · simpa [h0] using heq
      · apply hs; exact mem_image.mpr ⟨w, hw, by rw [div_eq_iff h0]; linarith⟩
    let v : ℝ² := WithLp.toLp 2 ![1, s]
    let tL : AffineSubspace ℝ ℝ² → ℝ := fun L =>
      ((xL L 0 - p₀ 0) * (yL L - xL L) 1 - (xL L 1 - p₀ 1) * (yL L - xL L) 0) /
        ((yL L - xL L) 1 - s * (yL L - xL L) 0)
    have hmemL : ∀ L ∈ A, p₀ + tL L • v ∈ L := by
      intro L hL
      obtain ⟨hne, hLeq⟩ := hxy L hL
      set x0 := xL L; set y0 := yL L; set dL := y0 - x0
      have hdetL : dL 1 - s * dL 0 ≠ 0 :=
        hdet dL (mem_union_left _ (mem_image.mpr ⟨L, hL, rfl⟩)) (sub_ne_zero.mpr hne.symm)
      let u := ((x0 0 - p₀ 0) * s - (x0 1 - p₀ 1)) / (dL 1 - s * dL 0)
      have hpt : p₀ + tL L • v = AffineMap.lineMap x0 y0 u := by
        have hy : y0 = x0 + dL := by simp [dL]
        rw [AffineMap.lineMap_apply_module, hy]
        ext i; fin_cases i
        · change p₀ 0 + (((x0 0 - p₀ 0) * dL 1 - (x0 1 - p₀ 1) * dL 0) / (dL 1 - s * dL 0)) * 1 =
            (1 - ((x0 0 - p₀ 0) * s - (x0 1 - p₀ 1)) / (dL 1 - s * dL 0)) * x0 0 +
            (((x0 0 - p₀ 0) * s - (x0 1 - p₀ 1)) / (dL 1 - s * dL 0)) * (x0 0 + dL 0)
          refine mul_right_cancel₀ hdetL ?_
          simp only [add_mul, sub_mul, one_mul, mul_one, mul_right_comm _ _ (dL 1 - s * dL 0),
            div_mul_cancel₀ _ hdetL]; ring
        · change p₀ 1 + (((x0 0 - p₀ 0) * dL 1 - (x0 1 - p₀ 1) * dL 0) / (dL 1 - s * dL 0)) * s =
            (1 - ((x0 0 - p₀ 0) * s - (x0 1 - p₀ 1)) / (dL 1 - s * dL 0)) * x0 1 +
            (((x0 0 - p₀ 0) * s - (x0 1 - p₀ 1)) / (dL 1 - s * dL 0)) * (x0 1 + dL 1)
          refine mul_right_cancel₀ hdetL ?_
          simp only [add_mul, sub_mul, one_mul, mul_right_comm _ _ (dL 1 - s * dL 0),
            div_mul_cancel₀ _ hdetL]; ring
      rw [hpt, hLeq]; exact AffineMap.lineMap_mem_affineSpan_pair u x0 y0
    have hinj : Set.InjOn tL A := by
      intro L₁ hL₁ L₂ hL₂ heq
      by_contra hne
      set q := p₀ + tL L₁ • v
      have hq1 : q ∈ L₁ := hmemL L₁ hL₁
      have hq2 : q ∈ L₂ := by dsimp only [q]; rw [heq]; exact hmemL L₂ hL₂
      have hp_mem : (L₁, L₂) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hL₁, hL₂⟩, hne, q, hq1, hq2⟩
      set q₀ := qP (L₁, L₂)
      have hqP : q₀ ∈ L₁ ∧ q₀ ∈ L₂ := by
        dsimp only [q₀, qP]
        rw [dif_pos (⟨q, hq1, hq2⟩ : ∃ q', q' ∈ L₁ ∧ q' ∈ L₂)]
        exact Classical.choose_spec (⟨q, hq1, hq2⟩ : ∃ q', q' ∈ L₁ ∧ q' ∈ L₂)
      have hqq : q = q₀ := by
        by_contra hqq'
        obtain ⟨_, e₁⟩ := hxy L₁ hL₁; obtain ⟨_, e₂⟩ := hxy L₂ hL₂
        rw [e₁] at hq1 hqP; rw [e₂] at hq2 hqP
        exact hne (e₁.trans ((affineSpan_pair_eq_of_mem_of_mem_of_ne hq1 hqP.1 hqq').symm.trans
          ((affineSpan_pair_eq_of_mem_of_mem_of_ne hq2 hqP.2 hqq').trans e₂.symm)))
      have hq0 : q - p₀ ≠ 0 := fun h => hp₀ ((sub_eq_zero.mp h) ▸ (hA L₁ hL₁).2 q hq1)
      have hbad : q - p₀ ∈ badVec := mem_union_right _ (mem_image.mpr ⟨(L₁, L₂), hp_mem, by change q₀ - p₀ = q - p₀; rw [hqq]⟩)
      apply hdet (q - p₀) hbad hq0; simp [q, v]; ring
    let Lp : Fin 2 → Polynomial ℝ := fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X
    let g : Polynomial ℝ := MvPolynomial.aeval Lp F
    have hgeval : ∀ t : ℝ, g.eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) F := fun t => by
      refine MvPolynomial.induction_on
        (motive := fun P => (MvPolynomial.aeval Lp P).eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) P) F ?_ ?_ ?_
      · intro a; simp
      · intro p q hp hq; simp [hp, hq]
      · intro p i hp
        rw [map_mul, Polynomial.eval_mul, map_mul, hp]
        simp only [Lp, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
    have hg0 : g ≠ 0 := fun h0 => hp₀ (by
      have := hgeval 0; rw [h0, Polynomial.eval_zero] at this; simpa using this.symm)
    have hdeg : g.natDegree ≤ F.totalDegree := by
      have hLdeg : ∀ i : Fin 2, (Lp i).natDegree ≤ 1 := fun i =>
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
      have hge : g = ∑ s ∈ F.support, Polynomial.C (F.coeff s) * ∏ i : Fin 2, (Lp i) ^ (s i) := by
        simp [g, Lp, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.algebraMap_eq]
      rw [hge]
      refine Polynomial.natDegree_sum_le_of_forall_le F.support _ fun s hs => ?_
      calc (Polynomial.C (F.coeff s) * ∏ i : Fin 2, (Lp i) ^ (s i)).natDegree
          ≤ (Polynomial.C (F.coeff s)).natDegree + (∏ i : Fin 2, (Lp i) ^ (s i)).natDegree := Polynomial.natDegree_mul_le
        _ = (∏ i : Fin 2, (Lp i) ^ (s i)).natDegree := by simp
        _ ≤ ∑ i : Fin 2, ((Lp i) ^ (s i)).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ i : Fin 2, s i * (Lp i).natDegree := sum_le_sum fun i _ => Polynomial.natDegree_pow_le
        _ ≤ ∑ i : Fin 2, s i * 1 := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hLdeg i)
        _ = s.sum (fun _ k => k) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
        _ ≤ F.totalDegree := le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hs
    have hsub : A.image tL ⊆ g.roots.toFinset := fun t ht => by
      obtain ⟨L, hLA, rfl⟩ := mem_image.mp ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0, Polynomial.IsRoot.def, hgeval]
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using (hA L hLA).2 (p₀ + tL L • v) (hmemL L hLA)
    calc A.card = (A.image tL).card := (card_image_of_injOn hinj).symm
      _ ≤ g.roots.toFinset.card := card_le_card hsub
      _ ≤ g.roots.card := Multiset.toFinset_card_le g.roots
      _ ≤ g.natDegree := Polynomial.card_roots' g
      _ ≤ F.totalDegree := hdeg
      _ ≤ d := hd
  set T := S.filter (fun p => ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
    ∀ q : ℝ², q ∈ line[ℝ, x, y] → MvPolynomial.eval (fun i => q i) F = 0)
  choose! X Y hXY hpL hvan using fun p (hp : p ∈ T) => (mem_filter.mp hp).2
  set M := T.image fun p => line[ℝ, X p, Y p]
  have hM : M.card ≤ d := hlines M fun L hL => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hL; exact ⟨⟨X p, Y p, hXY p hp, rfl⟩, hvan p hp⟩
  have hcover : T ⊆ M.biUnion fun L => S.filter (· ∈ L) := fun p hp =>
    mem_biUnion.mpr ⟨line[ℝ, X p, Y p], mem_image_of_mem _ hp, mem_filter.mpr ⟨(mem_filter.mp hp).1, hpL p hp⟩⟩
  have hfour : ∀ L ∈ M, (S.filter (· ∈ L)).card ≤ 4 := fun L hL => by
    obtain ⟨p, _, rfl⟩ := mem_image.mp hL
    by_contra h
    obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq (show 5 ≤ (S.filter (· ∈ line[ℝ, X p, Y p])).card by omega)
    refine hNC (U : Set ℝ²) (fun q hq => (mem_filter.mp (hU hq)).1) U.finite_toSet
      (by rw [Set.ncard_coe_finset]; exact hUc) ?_
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    exact ⟨X p, Y p -ᵥ X p, fun q hq => by
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hU hq)).2
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩⟩
  calc T.card ≤ (M.biUnion fun L => S.filter (· ∈ L)).card := card_le_card hcover
    _ ≤ ∑ L ∈ M, (S.filter (· ∈ L)).card := card_biUnion_le
    _ ≤ M.card • 4 := sum_le_card_nsmul _ _ _ hfour
    _ ≤ 4 * d := by rw [smul_eq_mul]; omega
