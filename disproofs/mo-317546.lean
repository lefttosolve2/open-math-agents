import OMAStatements.S_mo_317546

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_mo_317546

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_317546.main) := by
  intro hmain
  let a : ℤ × ℤ := (0, 0)
  let b : ℤ × ℤ := (3, 2)
  let c : ℤ × ℤ := (1, 3)
  let T : Set (ℝ × ℝ) := convexHull ℝ ({toR a, toR b, toR c} : Set (ℝ × ℝ))
  have hnc : ¬ Collinear ℝ ({toR a, toR b, toR c} : Set (ℝ × ℝ)) := by
    intro hcol
    rcases (collinear_iff_of_mem (by simp : toR a ∈ ({toR a, toR b, toR c} : Set (ℝ × ℝ)))).mp hcol
      with ⟨v, hv⟩
    obtain ⟨r₁, hr₁⟩ := hv (toR b) (by simp)
    obtain ⟨r₂, hr₂⟩ := hv (toR c) (by simp)
    have h11 : (3 : ℝ) = r₁ * v.1 := by simpa [a, b, toR] using congrArg Prod.fst hr₁
    have h12 : (2 : ℝ) = r₁ * v.2 := by simpa [a, b, toR] using congrArg Prod.snd hr₁
    have h21 : (1 : ℝ) = r₂ * v.1 := by simpa [a, c, toR] using congrArg Prod.fst hr₂
    have h22 : (3 : ℝ) = r₂ * v.2 := by simpa [a, c, toR] using congrArg Prod.snd hr₂
    have hdet : (r₁ * v.1) * (r₂ * v.2) = (r₁ * v.2) * (r₂ * v.1) := by ring
    rw [← h11, ← h12, ← h21, ← h22] at hdet
    norm_num at hdet
  have h11_int : toR (1, 1) ∈ interior T := by
    let U : Set (ℝ × ℝ) :=
      {z | 0 < 3 * z.1 - z.2} ∩ ({z | 0 < 3 * z.2 - 2 * z.1} ∩ {z | z.1 + 2 * z.2 < 7})
    refine mem_interior.mpr ⟨U, ?_, ?_, ?_⟩
    · intro z hz
      rcases hz with ⟨h1, h2, h3⟩
      change 0 < 3 * z.1 - z.2 at h1
      change 0 < 3 * z.2 - 2 * z.1 at h2
      change z.1 + 2 * z.2 < 7 at h3
      set w₀ : ℝ := (7 - z.1 - 2 * z.2) / 7
      set w₁ : ℝ := (3 * z.1 - z.2) / 7
      set w₂ : ℝ := (3 * z.2 - 2 * z.1) / 7
      set s : ℝ := w₁ + w₂
      have hs : 0 < s := by
        dsimp [s, w₁, w₂]
        linarith
      have hconv : Convex ℝ T := convex_convexHull ℝ _
      have haT : toR a ∈ T := subset_convexHull ℝ _ (by simp)
      have hbT : toR b ∈ T := subset_convexHull ℝ _ (by simp)
      have hcT : toR c ∈ T := subset_convexHull ℝ _ (by simp)
      have hbc : (w₁ / s) • toR b + (w₂ / s) • toR c ∈ T := by
        apply hconv hbT hcT
        · exact div_nonneg (by dsimp [w₁]; linarith) hs.le
        · exact div_nonneg (by dsimp [w₂]; linarith) hs.le
        · rw [← add_div, div_self hs.ne']
      have habc : w₀ • toR a + s • ((w₁ / s) • toR b + (w₂ / s) • toR c) ∈ T := by
        apply hconv haT hbc
        · dsimp [w₀]; linarith
        · exact hs.le
        · dsimp [s, w₀, w₁, w₂]; ring
      have heq : w₀ • toR a + s • ((w₁ / s) • toR b + (w₂ / s) • toR c) = z := by
        have hsne : s ≠ 0 := hs.ne'
        ext <;> simp [a, b, c, toR]
        · field_simp [hsne]
          dsimp [w₁, w₂]
          ring
        · field_simp [hsne]
          dsimp [w₁, w₂]
          ring
      rwa [heq] at habc
    · refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
      · exact isOpen_lt continuous_const (by fun_prop)
      · exact isOpen_lt continuous_const (by fun_prop)
      · exact isOpen_lt (by fun_prop) continuous_const
    · simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, toR]
      norm_num
  obtain ⟨⟨px, py⟩, hp_int, hp_seg⟩ := hmain a b c hnc ⟨(1, 1), h11_int⟩
  let C : Set (ℝ × ℝ) := {z | 0 ≤ 3 * z.1 - z.2 ∧ 0 ≤ 3 * z.2 - 2 * z.1 ∧ z.1 + 2 * z.2 ≤ 7}
  have hTC : T ⊆ C := by
    apply convexHull_min
    · intro z hz
      rcases hz with rfl | rfl | rfl <;> simp [C, a, b, c, toR] <;> norm_num
    · intro x hx y hy u v hu hv huv
      simp only [C, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at hx hy ⊢
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  rcases mem_interior.mp hp_int with ⟨V, hVT, hVopen, hpV⟩
  rcases Metric.isOpen_iff.mp hVopen (toR (px, py)) hpV with ⟨ε, hε, hball⟩
  have hballC : Metric.ball (toR (px, py)) ε ⊆ C := hball.trans (hVT.trans hTC)
  have hδ1 : ((px : ℝ) - ε / 2, (py : ℝ)) ∈ C := by
    apply hballC
    rw [Metric.mem_ball, Prod.dist_eq, toR, max_lt_iff]
    refine ⟨?_, by simpa using hε⟩
    simp [Real.dist_eq, abs_neg, abs_of_pos hε]
    linarith
  have hδ2 : ((px : ℝ), (py : ℝ) - ε / 2) ∈ C := by
    apply hballC
    rw [Metric.mem_ball, Prod.dist_eq, toR, max_lt_iff]
    refine ⟨by simpa using hε, ?_⟩
    simp [Real.dist_eq, abs_neg, abs_of_pos hε]
    linarith
  have hδ3 : ((px : ℝ) + ε / 2, (py : ℝ)) ∈ C := by
    apply hballC
    rw [Metric.mem_ball, Prod.dist_eq, toR, max_lt_iff]
    refine ⟨?_, by simpa using hε⟩
    simp [Real.dist_eq, abs_of_pos hε]
    linarith
  simp only [C, Set.mem_ofPred_eq] at hδ1 hδ2 hδ3
  have hi1 : (0 : ℝ) < 3 * (px : ℝ) - (py : ℝ) := by linarith
  have hi2 : (0 : ℝ) < 3 * (py : ℝ) - 2 * (px : ℝ) := by linarith
  have hi3 : (px : ℝ) + 2 * (py : ℝ) < 7 := by linarith
  have hz1 : 0 < 3 * px - py := by exact_mod_cast hi1
  have hz2 : 0 < 3 * py - 2 * px := by exact_mod_cast hi2
  have hz3 : px + 2 * py < 7 := by exact_mod_cast hi3
  have hcases : (px = 1 ∧ py = 1) ∨ (px = 1 ∧ py = 2) ∨ (px = 2 ∧ py = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hq := hp_seg c (by simp) (1, 2) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by ext <;> simp [c, toR] <;> norm_num⟩
    simp [c] at hq
  · have hq := hp_seg b (by simp) (2, 2) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by ext <;> simp [b, toR] <;> norm_num⟩
    simp [b] at hq
  · have hq := hp_seg a (by simp) (1, 1) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by ext <;> simp [a, toR] <;> norm_num⟩
    simp [a] at hq
