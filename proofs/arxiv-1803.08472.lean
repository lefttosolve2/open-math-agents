import OMAStatements.S_arxiv_1803_08472

open OMA.S_arxiv_1803_08472

private theorem barycentric (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) : (b + 2 * c, 3 * a + 4 * b) ∈ triangle := by
  let w : Fin 3 → ℝ := ![a, b, c]
  let v : Fin 3 → ℝ × ℝ := ![(0, 3), (1, 4), (2, 0)]
  refine mem_convexHull_of_exists_fintype w v ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> assumption
  · simpa [w, Fin.sum_univ_three] using hs
  · intro i
    fin_cases i <;> simp [v, vertices]
  · ext <;> simp [w, v, Fin.sum_univ_three, smul_eq_mul] <;> ring

private theorem bound (u v w : ℝ) (h : ∀ q ∈ vertices, u * q.1 + v * q.2 ≤ w)
    {q : ℝ × ℝ} (hq : q ∈ triangle) : u * q.1 + v * q.2 ≤ w := by
  apply convexHull_min (t := {z : ℝ × ℝ | u * z.1 + v * z.2 ≤ w}) h _ hq
  intro x hx y hy a b ha hb hab
  change u * x.1 + v * x.2 ≤ w at hx
  change u * y.1 + v * y.2 ≤ w at hy
  change u * (a * x.1 + b * y.1) + v * (a * x.2 + b * y.2) ≤ w
  calc
    _ = a * (u * x.1 + v * x.2) + b * (u * y.1 + v * y.2) := by ring
    _ ≤ a * w + b * w :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = w := by rw [← add_mul, hab, one_mul]

private theorem edges {q : ℝ × ℝ} (hq : q ∈ triangle) :
    6 ≤ 3 * q.1 + 2 * q.2 ∧ q.2 - q.1 ≤ 3 ∧ 4 * q.1 + q.2 ≤ 8 := by
  have proveBound (u v w : ℝ)
      (h₀ : u * 0 + v * 3 ≤ w) (h₁ : u * 1 + v * 4 ≤ w) (h₂ : u * 2 + v * 0 ≤ w) :=
    bound u v w (by
      intro z hz
      simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption) hq
  have h₀ := proveBound (-3) (-2) (-6) (by norm_num) (by norm_num) (by norm_num)
  have h₁ := proveBound (-1) 1 3 (by norm_num) (by norm_num) (by norm_num)
  have h₂ := proveBound 4 1 8 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith, by simpa using h₂⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472.main := by
  constructor
  · ext d
    constructor
    · rintro ⟨q, hq, hd⟩
      obtain ⟨h₀, h₁, h₂⟩ := edges hq
      have hlo : (-2 : ℝ) ≤ d := by linarith
      have hhi : (d : ℝ) ≤ 3 := by linarith
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    · rintro ⟨hl, hr⟩
      have hlo : (-2 : ℝ) ≤ d := by exact_mod_cast hl
      have hhi : (d : ℝ) ≤ 3 := by exact_mod_cast hr
      let a : ℝ := ((d : ℝ) + 2) / 5
      refine ⟨(0 + 2 * (1 - a), 3 * a + 4 * 0),
        barycentric a 0 (1 - a) (by dsimp [a]; linarith) (by norm_num)
          (by dsimp [a]; linarith) (by ring), ?_⟩
      dsimp [a]
      ring
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      obtain ⟨h₀, h₁, h₂⟩ := edges hxy
      dsimp at h₀ h₁ h₂
      have hx₀ : (0 : ℝ) ≤ x := by linarith
      have hx₂ : (x : ℝ) ≤ 2 := by linarith
      have hx₀' : 0 ≤ x := by exact_mod_cast hx₀
      have hx₂' : x ≤ 2 := by exact_mod_cast hx₂
      have hy₀ : 6 ≤ 3 * x + 2 * y := by exact_mod_cast h₀
      have hy₁ : y - x ≤ 3 := by exact_mod_cast h₁
      have hy₂ : 4 * x + y ≤ 8 := by exact_mod_cast h₂
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨2, 0, ?_, by norm_num⟩
        apply subset_convexHull
        norm_num [vertices]
      · refine ⟨1, 2, ?_, by norm_num⟩
        have h := barycentric (2/5) (1/5) (2/5) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        norm_num at h ⊢
        exact h
      · refine ⟨1, 3, ?_, by norm_num⟩
        have h := barycentric (1/5) (3/5) (1/5) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        norm_num at h ⊢
        exact h
      · refine ⟨0, 3, ?_, by norm_num⟩
        apply subset_convexHull
        norm_num [vertices]
