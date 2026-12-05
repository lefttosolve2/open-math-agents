import OMAStatements.S_mo_95156

open Filter OMA.S_mo_95156
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_95156.main := by
  intro P Q f g F G a b hab hf hF hg hG uf ug hp hq
  let C : ℕ → ℂ → ℂ := fun n => f n ∘ g n
  let D : ℂ → ℂ := F ∘ G
  have c (n : ℕ) : ContractingWith (a * b) (C n) := ⟨hab, (hf n).comp (hg n)⟩
  have d : ContractingWith (a * b) D := ⟨hab, hF.comp hG⟩
  let x := d.fixedPoint D
  let xn (n : ℕ) := (c n).fixedPoint (C n)
  have hx : F (G x) = x := d.fixedPoint_isFixedPt.eq
  have hxn (n : ℕ) : f n (g n (xn n)) = xn n := (c n).fixedPoint_isFixedPt.eq
  refine ⟨(x, G x), fun n => (xn n, g n (xn n)), ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨h₁, h₂⟩
      have e : v.1 = x := d.fixedPoint_unique (by
        change F (G v.1) = v.1
        rw [← h₂, ← h₁])
      exact Prod.ext e (h₂.trans (congrArg G e))
    · rintro rfl
      exact ⟨hx.symm, rfl⟩
  · intro n v
    rw [hp, hq]
    constructor
    · rintro ⟨h₁, h₂⟩
      have e : v.1 = xn n := (c n).fixedPoint_unique (by
        change f n (g n v.1) = v.1
        rw [← h₂, ← h₁])
      exact Prod.ext e (h₂.trans (congrArg (g n) e))
    · rintro rfl
      exact ⟨(hxn n).symm, rfl⟩
  · have uf' := Metric.tendstoUniformly_iff.mp uf
    have ug' := Metric.tendstoUniformly_iff.mp ug
    have cv : Tendsto (fun n => C n x) atTop (𝓝 x) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hδ : 0 < ε / (2 * ((a : ℝ) + 1)) := by positivity
      filter_upwards [uf' (ε / 2) (by positivity), ug' _ hδ] with n hn hm
      nth_rw 2 [← hx]
      calc
        dist (C n x) (F (G x)) ≤ dist (f n (g n x)) (f n (G x)) +
            dist (f n (G x)) (F (G x)) := dist_triangle _ _ _
        _ ≤ (a : ℝ) * dist (g n x) (G x) + dist (f n (G x)) (F (G x)) := by
          gcongr
          exact (hf n).dist_le_mul _ _
        _ < ε := by
          have h₁ := hn (G x)
          have h₂ := hm x
          rw [dist_comm] at h₁ h₂
          have hh := (lt_div_iff₀ (by positivity : 0 < 2 * ((a : ℝ) + 1))).mp h₂
          nlinarith [dist_nonneg (x := g n x) (y := G x)]
    have xd : Tendsto xn atTop (𝓝 x) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hh := d.one_sub_K_pos
      filter_upwards [Metric.tendsto_nhds.mp cv _ (mul_pos hε hh)] with n hn
      rw [dist_comm]
      refine ((c n).dist_fixedPoint_le x).trans_lt ?_
      exact (div_lt_iff₀ hh).mpr (by simpa [dist_comm] using hn)
    have yd : Tendsto (fun n => g n (xn n)) atTop (𝓝 (G x)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hδ : 0 < ε / (2 * ((b : ℝ) + 1)) := by positivity
      filter_upwards [ug' (ε / 2) (by positivity), Metric.tendsto_nhds.mp xd _ hδ]
        with n hn hm
      calc
        dist (g n (xn n)) (G x) ≤ dist (g n (xn n)) (G (xn n)) +
            dist (G (xn n)) (G x) := dist_triangle _ _ _
        _ ≤ dist (g n (xn n)) (G (xn n)) + (b : ℝ) * dist (xn n) x := by
          gcongr
          exact hG.dist_le_mul _ _
        _ < ε := by
          have h₁ := hn (xn n)
          rw [dist_comm] at h₁
          have hh := (lt_div_iff₀ (by positivity : 0 < 2 * ((b : ℝ) + 1))).mp hm
          nlinarith [dist_nonneg (x := xn n) (y := x)]
    exact xd.prodMk_nhds yd
