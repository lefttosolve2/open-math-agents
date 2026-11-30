import OMAStatements.S_arxiv_2102_06085

/-!
Proof (Doğa Özden and Claude) of Lemma 2.1 of arXiv:2102.06085 (De Rosa–Haffter).

The paper covers `B` by balls with `∑ rᵢ^θ < ε` and sums the Hölder increments. This proof uses
the same two ingredients in measure form instead of a covering: by the Hölder image estimate
`μH[1](e(B)) ≤ C · μH[θ](B) = 0`, the set `e(B)` is Lebesgue-null; on `[0, T] \ B`, which is
relatively open, `e` is locally constant (zero derivative on small convex pieces with rational
endpoints), so `e([0, T] \ B)` is countable. Hence `e([0, T])` is Lebesgue-null; being the
continuous image of an interval it contains `[e 0, e t]`, which forces `e t = e 0`.
-/

namespace OMA.P2102_06085

open MeasureTheory

theorem main_proof : type_of% @OMA.S_arxiv_2102_06085.main := by
  intro T θ e B hθ0 _ ⟨C, hC⟩ hBc hBsub hBnull hder t ht
  by_contra hne
  have hcont : ContinuousOn e (Set.Icc 0 T) := hC.continuousOn hθ0
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_refl _, ht.1.trans ht.2⟩
  have hpc : IsPreconnected (e '' Set.Icc 0 T) := isPreconnected_Icc.image e hcont
  have huIcc : Set.uIcc (e 0) (e t) ⊆ e '' Set.Icc 0 T :=
    (isPreconnected_iff_ordConnected.mp hpc).uIcc_subset (Set.mem_image_of_mem e h0mem) (Set.mem_image_of_mem e ht)
  -- the image of B is null
  have hnullB : volume (e '' B) = 0 := by
    have h1 := (hC.mono hBsub).hausdorffMeasure_image_le hθ0 (d := 1) zero_le_one
    rw [mul_one, hBnull, mul_zero, nonpos_iff_eq_zero, hausdorffMeasure_real] at h1
    exact h1
  -- the image of the complement is countable
  have hloc : ∀ (s : Set ℝ), Convex ℝ s → s ⊆ Set.Icc 0 T \ B → ∀ x ∈ s, ∀ y ∈ s, e y = e x := by
    intro s hs hsub x hx y hy
    have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := e) (f' := fun _ => (0 : ℝ)) (C := 0)
      (fun z hz => (hder z (hsub hz)).mono (fun w hw => (hsub hw).1)) (fun _ _ => by simp) hx hy
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  set I : ℚ × ℚ → Set ℝ := fun pq => Set.Ioo (pq.1 : ℝ) pq.2 ∩ Set.Icc 0 T with hI
  classical
  set g : ℚ × ℚ → ℝ := fun pq =>
    if h : (I pq).Nonempty ∧ I pq ⊆ Set.Icc 0 T \ B then e h.1.some else 0 with hg
  have hcountU : (e '' (Set.Icc 0 T \ B)).Countable := by
    apply (Set.countable_range g).mono
    rintro _ ⟨x, hx, rfl⟩
    have hxo : x ∈ Bᶜ := hx.2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hBc.isOpen_compl x hxo
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    have hxI : x ∈ I (p, q) := ⟨⟨hp2, hq1⟩, hx.1⟩
    have hsub : I (p, q) ⊆ Set.Icc 0 T \ B := by
      intro z hz
      refine ⟨hz.2, fun hzB => ?_⟩
      have : z ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.1.1, hz.1.2]
      exact hball this hzB
    have hconv : Convex ℝ (I (p, q)) := (convex_Ioo _ _).inter (convex_Icc _ _)
    refine ⟨(p, q), ?_⟩
    have hh : (I (p, q)).Nonempty ∧ I (p, q) ⊆ Set.Icc 0 T \ B := ⟨⟨x, hxI⟩, hsub⟩
    simp only [hg, dif_pos hh]
    exact hloc _ hconv hsub x hxI _ hh.1.some_mem
  have hnullAll : volume (e '' Set.Icc 0 T) = 0 := by
    have hsplit : e '' Set.Icc 0 T ⊆ e '' B ∪ e '' (Set.Icc 0 T \ B) := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxB : x ∈ B
      · exact Or.inl ⟨x, hxB, rfl⟩
      · exact Or.inr ⟨x, ⟨hx, hxB⟩, rfl⟩
    exact measure_mono_null hsplit (measure_union_null hnullB (hcountU.measure_zero _))
  have hpos : 0 < volume (Set.uIcc (e 0) (e t)) := by
    rw [Set.uIcc, Real.volume_Icc, ENNReal.ofReal_pos]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h.le, sup_eq_left.mpr h.le, inf_eq_right.mpr h.le]; linarith
    · simp [h.le, sup_eq_right.mpr h.le, inf_eq_left.mpr h.le]; linarith
  exact absurd (measure_mono_null huIcc hnullAll) (ne_of_gt hpos)

end OMA.P2102_06085

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06085.main := OMA.P2102_06085.main_proof
