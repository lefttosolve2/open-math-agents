import OMAStatements.S_mo_95156

namespace OMA.P_mo_95156

open OMA.S_mo_95156 Filter
open scoped Topology NNReal

theorem solution : type_of% @OMA.S_mo_95156.main := by
  intro P Q f g F G a b hab hf hF hg hG hf_unif hg_unif hP hQ
  have hFG : ContractingWith (a * b) (F ∘ G) := ⟨hab, hF.comp hG⟩
  have hfg : ∀ n, ContractingWith (a * b) (f n ∘ g n) := fun n => ⟨hab, (hf n).comp (hg n)⟩
  let x₀ : ℂ := hFG.fixedPoint (F ∘ G)
  have hx₀_fix : F (G x₀) = x₀ := hFG.fixedPoint_isFixedPt
  let u : ℂ × ℂ := (x₀, G x₀)
  let xn : ℕ → ℂ := fun n => (hfg n).fixedPoint (f n ∘ g n)
  have hxn_fix : ∀ n, f n (g n (xn n)) = xn n := fun n => (hfg n).fixedPoint_isFixedPt
  let z : ℕ → ℂ × ℂ := fun n => (xn n, g n (xn n))
  refine ⟨u, z, ?_, ?_, ?_⟩
  · -- Unique intersection of limit graphs
    intro ⟨x, y⟩
    constructor
    · rintro ⟨hx, hy⟩
      dsimp only at hx hy
      have hfix : (F ∘ G) x = x := by
        dsimp only [Function.comp_apply]
        rw [← hy, ← hx]
      have hx_eq : x = x₀ := hFG.fixedPoint_unique hfix
      ext
      · exact hx_eq
      · dsimp only [u]; rw [hy, hx_eq]
    · intro h
      rw [h]
      exact ⟨hx₀_fix.symm, rfl⟩
  · -- Unique intersection at each step n
    intro n ⟨x, y⟩
    rw [hP n x y, hQ n x y]
    constructor
    · rintro ⟨hx, hy⟩
      have hfix : (f n ∘ g n) x = x := by
        dsimp only [Function.comp_apply]
        rw [← hy, ← hx]
      have hx_eq : x = xn n := (hfg n).fixedPoint_unique hfix
      ext
      · exact hx_eq
      · dsimp only [z]; rw [hy, hx_eq]
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨(hxn_fix n).symm, rfl⟩
  · -- Convergence z n → u
    have h1ab : (0 : ℝ) < 1 - ((a * b : ℝ≥0) : ℝ) := by
      have : ((a * b : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hab
      linarith
    have hxn_dist : ∀ n, dist (xn n) x₀ ≤
        (dist (f n (g n x₀)) (F (g n x₀)) + (a : ℝ) * dist (g n x₀) (G x₀)) /
          (1 - ((a * b : ℝ≥0) : ℝ)) := by
      intro n
      have htri : dist (xn n) x₀ ≤
          dist (f n (g n (xn n))) (f n (g n x₀)) +
            dist (f n (g n x₀)) (F (g n x₀)) +
            dist (F (g n x₀)) (F (G x₀)) := by
        rw [hxn_fix n, hx₀_fix]
        calc dist (xn n) x₀
            ≤ dist (xn n) (f n (g n x₀)) + dist (f n (g n x₀)) x₀ := dist_triangle _ _ _
          _ ≤ dist (xn n) (f n (g n x₀)) +
                (dist (f n (g n x₀)) (F (g n x₀)) + dist (F (g n x₀)) x₀) := by
              gcongr; exact dist_triangle _ _ _
          _ = dist (xn n) (f n (g n x₀)) + dist (f n (g n x₀)) (F (g n x₀)) +
                dist (F (g n x₀)) x₀ := by ring
      have hlip1 : dist (f n (g n (xn n))) (f n (g n x₀)) ≤ ((a * b : ℝ≥0) : ℝ) * dist (xn n) x₀ :=
        (hfg n).2.dist_le_mul (xn n) x₀
      have hlip2 : dist (F (g n x₀)) (F (G x₀)) ≤ (a : ℝ) * dist (g n x₀) (G x₀) :=
        hF.dist_le_mul (g n x₀) (G x₀)
      rw [le_div_iff₀ h1ab]
      nlinarith
    have h_fn_tend : Tendsto (fun n => dist (f n (g n x₀)) (F (g n x₀))) atTop (𝓝 0) := by
      rw [Metric.tendstoUniformly_iff] at hf_unif
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hf_unif ε hε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
      exact hN n hn (g n x₀)
    have h_gn_tend : Tendsto (fun n => dist (g n x₀) (G x₀)) atTop (𝓝 0) := by
      rw [Metric.tendstoUniformly_iff] at hg_unif
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hg_unif ε hε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
      exact hN n hn x₀
    have hxn_tend : Tendsto xn atTop (𝓝 x₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hupper : Tendsto (fun n => (dist (f n (g n x₀)) (F (g n x₀)) +
          (a : ℝ) * dist (g n x₀) (G x₀)) / (1 - ((a * b : ℝ≥0) : ℝ))) atTop (𝓝 0) := by
        have h := (h_fn_tend.add ((tendsto_const_nhds (x := (a : ℝ))).mul h_gn_tend)).div_const
          (1 - ((a * b : ℝ≥0) : ℝ))
        simpa using h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun _ => dist_nonneg) hxn_dist
    have hyn_tend : Tendsto (fun n => g n (xn n)) atTop (𝓝 (G x₀)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hdist_le : ∀ n, dist (g n (xn n)) (G x₀) ≤
          (b : ℝ) * dist (xn n) x₀ + dist (g n x₀) (G x₀) := fun n => by
        calc dist (g n (xn n)) (G x₀)
            ≤ dist (g n (xn n)) (g n x₀) + dist (g n x₀) (G x₀) := dist_triangle _ _ _
          _ ≤ (b : ℝ) * dist (xn n) x₀ + dist (g n x₀) (G x₀) := by
              gcongr; exact (hg n).dist_le_mul (xn n) x₀
      have hupper : Tendsto (fun n => (b : ℝ) * dist (xn n) x₀ + dist (g n x₀) (G x₀))
          atTop (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := (b : ℝ))).mul
          (tendsto_iff_dist_tendsto_zero.mp hxn_tend)).add h_gn_tend
        simpa using h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun _ => dist_nonneg) hdist_le
    exact hxn_tend.prodMk_nhds hyn_tend

end OMA.P_mo_95156

theorem OMA.solution : type_of% @OMA.S_mo_95156.main :=
  OMA.P_mo_95156.solution
