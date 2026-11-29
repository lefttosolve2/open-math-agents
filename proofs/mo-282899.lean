import OMAStatements.S_mo_282899

open Metric Set OMA.S_mo_282899

private lemma radius_spec {n : ℕ} {S : Set (Space n)} (hS : IsCompact S)
    (hn : S.Nonempty) (c : Space n) :
    ∃ x ∈ S, radius S c = dist x c ∧
      ∀ R, S ⊆ closedBall c R ↔ radius S c ≤ R := by
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn hn (continuous_id.dist continuous_const).continuousOn
  have he : radius S c = dist x c :=
    IsGreatest.csSup_eq ⟨mem_image_of_mem _ hx,
      fun _ hy ↦ by obtain ⟨y, hy, rfl⟩ := hy; exact hmax hy⟩
  refine ⟨x, hx, he, fun R ↦ ⟨fun h ↦ he ▸ h hx, ?_⟩⟩
  intro h y hy
  exact (hmax hy).trans (he ▸ h)

theorem OMA.solution : type_of% @OMA.S_mo_282899.main := by
  classical
  intro n ι hι u r S hn
  let i : ι := Classical.choice hι
  have hS : IsCompact S := (isCompact_closedBall (u i) (r i)).of_isClosed_subset
    (isClosed_iInter fun _ ↦ isClosed_closedBall) (iInter_subset _ i)
  have hspec := radius_spec hS hn
  have hle (c : Space n) {x : Space n} (hx : x ∈ S) : dist x c ≤ radius S c := by
    obtain ⟨y, hy, he, h⟩ := hspec c
    exact (h _).2 le_rfl hx
  have hlip : LipschitzWith 1 (radius S) := by
    apply LipschitzWith.of_dist_le_mul
    intro c d
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have h (a b : Space n) : radius S a - radius S b ≤ dist a b := by
      obtain ⟨x, hx, he, _⟩ := hspec a
      linarith [dist_triangle x b a, hle b hx, dist_comm b a]
    exact abs_le.mpr ⟨by linarith [h d c, dist_comm d c], h c d⟩
  refine ⟨hspec, hlip, ?_⟩
  obtain ⟨x, hx⟩ := hn
  obtain ⟨c, hc, hmin⟩ := (isCompact_closedBall x (radius S x)).exists_isMinOn
    ⟨x, by simpa using hle x hx⟩ hlip.continuous.continuousOn
  have hglob (d : Space n) : radius S c ≤ radius S d := by
    by_cases hd : d ∈ closedBall x (radius S x)
    · exact hmin hd
    · have ht : radius S x < dist d x := lt_of_not_ge hd
      exact (hmin (show x ∈ closedBall x (radius S x) by simpa using hle x hx)).trans
        (ht.le.trans (dist_comm d x ▸ hle d hx))
  have hbest : radius S c = sInf (range (radius S)) :=
    (IsLeast.csInf_eq ⟨mem_range_self c, fun _ ⟨d, hd⟩ ↦ hd ▸ hglob d⟩).symm
  refine ⟨c, hbest, ?_⟩
  intro d hd
  have hsame : radius S d = radius S c := hd.trans hbest.symm
  let m : Space n := (1 / 2 : ℝ) • (c + d)
  obtain ⟨y, hy, hm, _⟩ := hspec m
  have hnorm (z : Space n) : ‖y - z‖ ≤ radius S z := by
    simpa [dist_eq_norm] using hle z hy
  have hcl : radius S c ≤ ‖y - m‖ := by simpa [hm, dist_eq_norm] using hglob m
  have hdl : ‖y - d‖ ≤ radius S c := hsame ▸ hnorm d
  have hsum : (y - c) + (y - d) = (2 : ℝ) • (y - m) := by dsimp [m]; module
  have hsub : (y - c) - (y - d) = d - c := by abel
  have hpara := parallelogram_law_with_norm ℝ (y - c) (y - d)
  rw [hsum, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hpara
  have hc0 : 0 ≤ radius S c := (norm_nonneg _).trans (hnorm c)
  have hsq (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ ha hab 2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [hsq _ _ (norm_nonneg _) (hnorm c), hsq _ _ (norm_nonneg _) hdl,
    hsq _ _ hc0 hcl, sq_nonneg ‖d - c‖, norm_nonneg (d - c)]
