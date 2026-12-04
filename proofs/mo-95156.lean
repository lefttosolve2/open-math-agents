import OMAStatements.S_mo_95156

open OMA.S_mo_95156 Filter Function
open scoped Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_95156.main := by
  intro P Q f g F G a b hab hf hF hg hG hfu hgu hPf hQg
  have hc : ContractingWith (a * b) (F ∘ G) := ⟨hab, hF.comp hG⟩
  have hcn (n : ℕ) : ContractingWith (a * b) (f n ∘ g n) := ⟨hab, (hf n).comp (hg n)⟩
  let x := hc.fixedPoint (F ∘ G)
  let xn (n : ℕ) := (hcn n).fixedPoint (f n ∘ g n)
  have hx : F (G x) = x := hc.fixedPoint_isFixedPt
  have hxn (n : ℕ) : f n (g n (xn n)) = xn n := (hcn n).fixedPoint_isFixedPt
  refine ⟨(x, G x), fun n => (xn n, g n (xn n)), ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨h₁, h₂⟩
      have hv : IsFixedPt (F ∘ G) v.1 := by
        change F (G v.1) = v.1
        rw [← h₂, ← h₁]
      exact Prod.ext (hc.fixedPoint_unique hv) (h₂.trans (congrArg G (hc.fixedPoint_unique hv)))
    · rintro rfl
      exact ⟨hx.symm, rfl⟩
  · intro n v
    rw [hPf, hQg]
    constructor
    · rintro ⟨h₁, h₂⟩
      have hv : IsFixedPt (f n ∘ g n) v.1 := by
        change f n (g n v.1) = v.1
        rw [← h₂, ← h₁]
      have he : v.1 = xn n := (hcn n).fixedPoint_unique hv
      exact Prod.ext he (h₂.trans (congrArg (g n) he))
    · rintro rfl
      exact ⟨(hxn n).symm, rfl⟩
  · have ht : Tendsto (fun n => f n (g n x)) atTop (𝓝 x) := by
      simpa only [hx] using hfu.tendsto_comp hF.continuous.continuousAt (hgu.tendsto_at x)
    have he : Tendsto (fun n => dist x (f n (g n x)) / (1 - ((a * b : ℝ≥0) : ℝ)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := x)).dist ht).div_const (1 - ((a * b : ℝ≥0) : ℝ))
    have hdist : Tendsto (fun n => dist (xn n) x) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun n => by
        rw [dist_comm]
        exact (hcn n).dist_fixedPoint_le x) he
    have hxs : Tendsto xn atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr hdist
    exact hxs.prodMk_nhds (hgu.tendsto_comp hG.continuous.continuousAt hxs)
