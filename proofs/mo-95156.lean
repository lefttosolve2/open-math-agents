import OMAStatements.S_mo_95156

open Filter
open scoped Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_95156.main := by
  intro P Q f g F G a b hab hf hF hg hG htf htg hP hQ
  have hFG : ContractingWith (a * b) (F ∘ G) :=
    ⟨hab, hF.comp hG⟩
  have hfg : ∀ n, ContractingWith (a * b) (f n ∘ g n) := fun n =>
    ⟨hab, (hf n).comp (hg n)⟩
  let u1 : ℂ := hFG.fixedPoint (F ∘ G)
  let u : ℂ × ℂ := (u1, G u1)
  let z1 : ℕ → ℂ := fun n => (hfg n).fixedPoint (f n ∘ g n)
  let z : ℕ → ℂ × ℂ := fun n => (z1 n, g n (z1 n))
  have hu1_fix : F (G u1) = u1 := hFG.fixedPoint_isFixedPt
  have hz1_fix : ∀ n, f n (g n (z1 n)) = z1 n := fun n => (hfg n).fixedPoint_isFixedPt
  refine ⟨u, z, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨hv1, hv2⟩
      have hfix : (F ∘ G) v.1 = v.1 := by
        show F (G v.1) = v.1
        rw [← hv2, hv1]
      have hv1_eq : v.1 = u1 := hFG.fixedPoint_unique hfix
      ext
      · exact hv1_eq
      · rw [hv2, hv1_eq]
    · rintro rfl
      exact ⟨hu1_fix.symm, rfl⟩
  · intro n v
    rw [hP n v.1 v.2, hQ n v.1 v.2]
    constructor
    · rintro ⟨hv1, hv2⟩
      have hfix : (f n ∘ g n) v.1 = v.1 := by
        show f n (g n v.1) = v.1
        rw [← hv2, hv1]
      have hv1_eq : v.1 = z1 n := (hfg n).fixedPoint_unique hfix
      ext
      · exact hv1_eq
      · rw [hv2, hv1_eq]
    · rintro rfl
      exact ⟨(hz1_fix n).symm, rfl⟩
  · have hpos : (0 : ℝ) < 1 - ((a * b : ℝ≥0) : ℝ) := by
      have : ((a * b : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hab
      linarith
    have hbd : ∀ n, (1 - ((a * b : ℝ≥0) : ℝ)) * dist (z1 n) u1 ≤
        (a : ℝ) * dist (g n u1) (G u1) + dist (f n (G u1)) (F (G u1)) := by
      intro n
      have h1 : dist (z1 n) u1 = dist (f n (g n (z1 n))) (F (G u1)) := by
        rw [hz1_fix n, hu1_fix]
      have h2 : dist (f n (g n (z1 n))) (F (G u1)) ≤
          dist (f n (g n (z1 n))) (f n (g n u1)) +
          dist (f n (g n u1)) (f n (G u1)) +
          dist (f n (G u1)) (F (G u1)) := by
        calc
          dist (f n (g n (z1 n))) (F (G u1))
              ≤ dist (f n (g n (z1 n))) (f n (G u1)) + dist (f n (G u1)) (F (G u1)) :=
                dist_triangle _ _ _
          _ ≤ dist (f n (g n (z1 n))) (f n (g n u1)) + dist (f n (g n u1)) (f n (G u1)) +
                dist (f n (G u1)) (F (G u1)) := by
                gcongr
                exact dist_triangle _ _ _
      have h3 : dist (f n (g n (z1 n))) (f n (g n u1)) ≤
          ((a * b : ℝ≥0) : ℝ) * dist (z1 n) u1 := by
        simpa [Function.comp_apply] using ((hf n).comp (hg n)).dist_le_mul (z1 n) u1
      have h4 : dist (f n (g n u1)) (f n (G u1)) ≤ (a : ℝ) * dist (g n u1) (G u1) :=
        (hf n).dist_le_mul (g n u1) (G u1)
      linarith
    have ht1 : Tendsto (fun n => dist (g n u1) (G u1)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (htg.tendsto_at u1)
    have ht2 : Tendsto (fun n => dist (f n (G u1)) (F (G u1))) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (htf.tendsto_at (G u1))
    have htrhs : Tendsto (fun n =>
        ((a : ℝ) * dist (g n u1) (G u1) + dist (f n (G u1)) (F (G u1))) /
          (1 - ((a * b : ℝ≥0) : ℝ))) atTop (𝓝 0) := by
      have hnum : Tendsto (fun n =>
          (a : ℝ) * dist (g n u1) (G u1) + dist (f n (G u1)) (F (G u1))) atTop (𝓝 0) := by
        simpa using (ht1.const_mul (a : ℝ)).add ht2
      simpa using hnum.div_const (1 - ((a * b : ℝ≥0) : ℝ))
    have htz1_dist : Tendsto (fun n => dist (z1 n) u1) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) htrhs
      exact (le_div_iff₀ hpos).mpr (by linarith [hbd n])
    have htz1 : Tendsto z1 atTop (𝓝 u1) := tendsto_iff_dist_tendsto_zero.mpr htz1_dist
    have htz2_dist : Tendsto (fun n => dist (g n (z1 n)) (G u1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (by simpa using (htz1_dist.const_mul (b : ℝ)).add ht1)
      calc
        dist (g n (z1 n)) (G u1)
            ≤ dist (g n (z1 n)) (g n u1) + dist (g n u1) (G u1) := dist_triangle _ _ _
        _ ≤ (b : ℝ) * dist (z1 n) u1 + dist (g n u1) (G u1) := by
              gcongr
              exact (hg n).dist_le_mul (z1 n) u1
    have htz2 : Tendsto (fun n => g n (z1 n)) atTop (𝓝 (G u1)) :=
      tendsto_iff_dist_tendsto_zero.mpr htz2_dist
    exact htz1.prodMk_nhds htz2
