import OMAStatements.S_mo_476235

/-!
# Proof of OMA.S_mo_476235.main

Let `T v = ∑' k, ⟪y k, v⟫ • x k` with `∑' k, ‖x k‖ * ‖y k‖ < ∞`.
First, Parseval's identity and `Cauchy-Schwarz` on `e` show `∑ₙ ∑ₖ |⟪y k, e n⟫ ⟪e n, x k⟫| < ∞`,
so Fubini (`Summable.tsum_comm'`) yields `hilbertTrace e T = ∑' k, ⟪y k, x k⟫`.
Second, for any Schauder or unconditional basis `b` with partial sum projections
`P_s v = ∑ n ∈ s, b.coord n v • b n`, uniform boundedness (`banach_steinhaus`) gives
`‖P_s‖ ≤ C`, so `∑ n ∈ s, b.coord n (T (b n)) = ∑' k, ⟪y k, P_s (x k)⟫` converges
to `∑' k, ⟪y k, x k⟫` by dominated convergence (`tendsto_tsum_of_dominated_convergence`).
-/

namespace OMA.P_mo_476235

open scoped InnerProductSpace
open Filter Topology

private noncomputable def partialProj {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b_vec : ℕ → H) (coord : ℕ → StrongDual ℂ H) (s : Finset ℕ) : H →L[ℂ] H :=
  ∑ n ∈ s, (coord n).smulRight (b_vec n)

private lemma partialProj_apply {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b_vec : ℕ → H) (coord : ℕ → StrongDual ℂ H) (s : Finset ℕ) (v : H) :
    partialProj b_vec coord s v = ∑ n ∈ s, coord n v • b_vec n := by
  simp [partialProj, ContinuousLinearMap.smulRight_apply]

private lemma summable_norm_inner_sq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (v : H) :
    Summable (fun n : ℕ => ‖⟪e n, v⟫_ℂ‖ ^ 2) ∧
      ∑' n : ℕ, ‖⟪e n, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 := by
  have hs := e.hasSum_inner_mul_inner v v
  have hterm : ∀ n : ℕ, ⟪v, e n⟫_ℂ * ⟪e n, v⟫_ℂ = ((‖⟪e n, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [← inner_conj_symm (e n) v, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_conj, norm_inner_symm]
  have hs_real : HasSum (fun n : ℕ => ‖⟪e n, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
    have h1 : HasSum (fun n : ℕ => Complex.reCLM (⟪v, e n⟫_ℂ * ⟪e n, v⟫_ℂ)) (Complex.reCLM ⟪v, v⟫_ℂ) :=
      hs.map (Complex.reCLM : ℂ →+ ℝ) Complex.reCLM.continuous
    have hlim : Complex.reCLM ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := by
      simp [Complex.reCLM_apply, ← Complex.ofReal_pow]
    rw [hlim] at h1
    refine h1.congr_fun fun n => ?_
    rw [Complex.reCLM_apply, hterm n, Complex.ofReal_re]
  exact ⟨hs_real.summable, hs_real.tsum_eq⟩

private lemma hilbertTrace_eq_tsum_inner {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] H) (x y : ℕ → H)
    (hxy_sum : Summable (fun k => ‖x k‖ * ‖y k‖))
    (hT : ∀ v : H, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v)) :
    OMA.S_mo_476235.hilbertTrace e T = ∑' k : ℕ, ⟪y k, x k⟫_ℂ := by
  let g : ℕ → ℕ → ℂ := fun n k => ⟪y k, e n⟫_ℂ * ⟪e n, x k⟫_ℂ
  have hcol : ∀ k : ℕ, Summable (fun n : ℕ => ‖g n k‖) ∧
      ∑' n : ℕ, ‖g n k‖ ≤ ‖x k‖ * ‖y k‖ := by
    intro k
    obtain ⟨hx_sum, hx_tsum⟩ := summable_norm_inner_sq e (x k)
    obtain ⟨hy_sum, hy_tsum⟩ := summable_norm_inner_sq e (y k)
    by_cases hx0 : ‖x k‖ = 0
    · have h0 : x k = 0 := norm_eq_zero.mp hx0
      have hgn : ∀ n : ℕ, ‖g n k‖ = 0 := fun n => by simp [g, h0]
      simp only [hgn, hx0, zero_mul]
      exact ⟨summable_zero, by simp⟩
    · by_cases hy0 : ‖y k‖ = 0
      · have h0 : y k = 0 := norm_eq_zero.mp hy0
        have hgn : ∀ n : ℕ, ‖g n k‖ = 0 := fun n => by simp [g, h0]
        simp only [hgn, hy0, mul_zero]
        exact ⟨summable_zero, by simp⟩
      · have hx_pos : 0 < ‖x k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        have hy_pos : 0 < ‖y k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
        have hy_sum' : Summable (fun n : ℕ => ‖⟪y k, e n⟫_ℂ‖ ^ 2) := by
          simpa only [norm_inner_symm] using hy_sum
        have hy_tsum' : ∑' n : ℕ, ‖⟪y k, e n⟫_ℂ‖ ^ 2 = ‖y k‖ ^ 2 := by
          simpa only [norm_inner_symm] using hy_tsum
        let α : ℝ := ‖x k‖ / ‖y k‖
        let β : ℝ := ‖y k‖ / ‖x k‖
        let maj : ℕ → ℝ := fun n => (1 / 2 : ℝ) * (α * ‖⟪y k, e n⟫_ℂ‖ ^ 2 + β * ‖⟪e n, x k⟫_ℂ‖ ^ 2)
        have hmaj_sum : Summable maj := by
          change Summable (fun n => (1 / 2 : ℝ) * (α * ‖⟪y k, e n⟫_ℂ‖ ^ 2 + β * ‖⟪e n, x k⟫_ℂ‖ ^ 2))
          exact ((hy_sum'.mul_left α).add (hx_sum.mul_left β)).mul_left (1 / 2)
        have hle : ∀ n : ℕ, ‖g n k‖ ≤ maj n := by
          intro n
          have h1 : ‖g n k‖ = ‖⟪y k, e n⟫_ℂ‖ * ‖⟪e n, x k⟫_ℂ‖ := by
            simp only [g, norm_mul]
          have hαβ : Real.sqrt α * Real.sqrt β = 1 := by
            rw [← Real.sqrt_mul (by positivity)]
            have hmul : α * β = 1 := by
              dsimp only [α, β]
              field_simp [hx_pos.ne', hy_pos.ne']
            rw [hmul, Real.sqrt_one]
          have hsq_exp : α * ‖⟪y k, e n⟫_ℂ‖ ^ 2 + β * ‖⟪e n, x k⟫_ℂ‖ ^ 2 -
              2 * (‖⟪y k, e n⟫_ℂ‖ * ‖⟪e n, x k⟫_ℂ‖) =
              (Real.sqrt α * ‖⟪y k, e n⟫_ℂ‖ - Real.sqrt β * ‖⟪e n, x k⟫_ℂ‖) ^ 2 := by
            calc
              α * ‖⟪y k, e n⟫_ℂ‖ ^ 2 + β * ‖⟪e n, x k⟫_ℂ‖ ^ 2 -
                  2 * (‖⟪y k, e n⟫_ℂ‖ * ‖⟪e n, x k⟫_ℂ‖)
                = (Real.sqrt α) ^ 2 * ‖⟪y k, e n⟫_ℂ‖ ^ 2 + (Real.sqrt β) ^ 2 * ‖⟪e n, x k⟫_ℂ‖ ^ 2 -
                    2 * (Real.sqrt α * Real.sqrt β) * (‖⟪y k, e n⟫_ℂ‖ * ‖⟪e n, x k⟫_ℂ‖) := by
                    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hαβ]; ring
              _ = (Real.sqrt α * ‖⟪y k, e n⟫_ℂ‖ - Real.sqrt β * ‖⟪e n, x k⟫_ℂ‖) ^ 2 := by ring
          have hcross : 2 * (‖⟪y k, e n⟫_ℂ‖ * ‖⟪e n, x k⟫_ℂ‖) ≤
              α * ‖⟪y k, e n⟫_ℂ‖ ^ 2 + β * ‖⟪e n, x k⟫_ℂ‖ ^ 2 := by
            linarith [hsq_exp, sq_nonneg (Real.sqrt α * ‖⟪y k, e n⟫_ℂ‖ - Real.sqrt β * ‖⟪e n, x k⟫_ℂ‖)]
          rw [h1]
          dsimp only [maj]
          linarith
        have hg_sum : Summable (fun n => ‖g n k‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hmaj_sum
        have hg_tsum : ∑' n, ‖g n k‖ ≤ ∑' n, maj n := hg_sum.tsum_le_tsum hle hmaj_sum
        have hmaj_tsum : ∑' n, maj n = ‖x k‖ * ‖y k‖ := by
          dsimp only [maj]
          rw [tsum_mul_left, Summable.tsum_add (hy_sum'.mul_left α) (hx_sum.mul_left β),
            tsum_mul_left, tsum_mul_left, hy_tsum', hx_tsum]
          dsimp only [α, β]
          field_simp [hx_pos.ne', hy_pos.ne']
          ring
        exact ⟨hg_sum, hg_tsum.trans_eq hmaj_tsum⟩
  have hnorm_sum_k : Summable (fun k => ∑' n, ‖g n k‖) :=
    Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _)
      (fun k => (hcol k).2) hxy_sum
  have hnorm_uncurry : Summable (Function.uncurry (fun k n => ‖g n k‖)) :=
    (summable_prod_of_nonneg fun p : ℕ × ℕ => norm_nonneg (g p.2 p.1)).mpr
      ⟨fun k => (hcol k).1, hnorm_sum_k⟩
  have hg_uncurry_swap : Summable (Function.uncurry (fun k n => g n k)) :=
    Summable.of_norm hnorm_uncurry
  have hg_uncurry : Summable (Function.uncurry g) := by
    have hswap : Function.uncurry g ∘ ⇑(Equiv.prodComm ℕ ℕ) = Function.uncurry (fun k n => g n k) := rfl
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mp (hswap ▸ hg_uncurry_swap)
  have hrow_sum : ∀ n : ℕ, HasSum (fun k => g n k) ⟪e n, T (e n)⟫_ℂ := by
    intro n
    have hL := (hT (e n)).map ((innerSL ℂ (e n) : H →+ ℂ)) (innerSL ℂ (e n)).continuous
    refine hL.congr_fun fun k => ?_
    have hval : ((innerSL ℂ (e n) : H →+ ℂ) ∘ fun k => ⟪y k, e n⟫_ℂ • x k) k =
        ⟪e n, ⟪y k, e n⟫_ℂ • x k⟫_ℂ := rfl
    rw [hval, inner_smul_right]
  have hcol_sum : ∀ k : ℕ, HasSum (fun n => g n k) ⟪y k, x k⟫_ℂ :=
    fun k => e.hasSum_inner_mul_inner (y k) (x k)
  calc
    OMA.S_mo_476235.hilbertTrace e T
      = ∑' n : ℕ, ⟪e n, T (e n)⟫_ℂ := rfl
    _ = ∑' n : ℕ, ∑' k : ℕ, g n k := by
          refine tsum_congr fun n => (hrow_sum n).tsum_eq.symm
    _ = ∑' k : ℕ, ∑' n : ℕ, g n k :=
          (Summable.tsum_comm' hg_uncurry (fun n => (hrow_sum n).summable)
            (fun k => (hcol_sum k).summable)).symm
    _ = ∑' k : ℕ, ⟪y k, x k⟫_ℂ := by
          refine tsum_congr fun k => (hcol_sum k).tsum_eq

private lemma trace_limit_of_partialProj
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b_vec : ℕ → H) (coord : ℕ → StrongDual ℂ H)
    (T : H →L[ℂ] H) (x y : ℕ → H)
    (hxy_sum : Summable (fun k => ‖x k‖ * ‖y k‖))
    (hT : ∀ v : H, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v))
    {ι : Type*} {𝓕 : Filter ι} (s : ι → Finset ℕ)
    (hlim : ∀ v : H, Tendsto (fun i => ∑ n ∈ s i, coord n v • b_vec n) 𝓕 (𝓝 v))
    (hbd : ∃ C : ℝ, ∀ i : ι, ‖partialProj b_vec coord (s i)‖ ≤ C) :
    Tendsto (fun i => ∑ n ∈ s i, coord n (T (b_vec n))) 𝓕 (𝓝 (∑' k : ℕ, ⟪y k, x k⟫_ℂ)) := by
  obtain ⟨C, hC⟩ := hbd
  have hrewrite : ∀ i : ι,
      ∑ n ∈ s i, coord n (T (b_vec n)) =
        ∑' k : ℕ, ⟪y k, partialProj b_vec coord (s i) (x k)⟫_ℂ := by
    intro i
    have hterm : ∀ n : ℕ, HasSum (fun k => ⟪y k, b_vec n⟫_ℂ * coord n (x k)) (coord n (T (b_vec n))) := by
      intro n
      have hc := (hT (b_vec n)).map (coord n : H →+ ℂ) (coord n).continuous
      refine hc.congr_fun fun k => ?_
      simp [map_smul, smul_eq_mul]
    have hsum : HasSum (fun k => ∑ n ∈ s i, ⟪y k, b_vec n⟫_ℂ * coord n (x k))
        (∑ n ∈ s i, coord n (T (b_vec n))) :=
      hasSum_sum fun n _ => hterm n
    rw [← hsum.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [partialProj_apply, inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_right, mul_comm]
  simp_rw [hrewrite]
  refine tendsto_tsum_of_dominated_convergence (hxy_sum.mul_left C) ?_ ?_
  · intro k
    have hcont : Continuous (fun v : H => ⟪y k, v⟫_ℂ) := (innerSL ℂ (y k)).continuous
    have hp := hlim (x k)
    simp_rw [← partialProj_apply] at hp
    exact hcont.continuousAt.tendsto.comp hp
  · refine Filter.Eventually.of_forall fun i k => ?_
    calc
      ‖⟪y k, partialProj b_vec coord (s i) (x k)⟫_ℂ‖
        ≤ ‖y k‖ * ‖partialProj b_vec coord (s i) (x k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖y k‖ * (‖partialProj b_vec coord (s i)‖ * ‖x k‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖y k‖ * (C * ‖x k‖) := by gcongr; exact hC i
      _ = C * (‖x k‖ * ‖y k‖) := by ring

private lemma tendsto_range_of_conditional {E : Type} [NormedAddCommGroup E]
    {f : ℕ → E} {l : E}
    (h : HasSum f l (SummationFilter.conditional ℕ)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) atTop (𝓝 l) := by
  rw [HasSum, SummationFilter.conditional] at h
  dsimp only at h
  rw [Filter.tendsto_map'_iff] at h
  rw [Metric.tendsto_atTop] at *
  intro ε hε
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp (h (Metric.ball_mem_nhds l hε))
  obtain ⟨a, ha⟩ := Filter.mem_atBot_sets.mp hu
  obtain ⟨b, hb⟩ := Filter.mem_atTop_sets.mp hv
  refine ⟨b + 1, fun N hN => ?_⟩
  have hle : (0 : ℕ) ≤ a := Nat.zero_le a
  have hmem : ((0 : ℕ), N - 1) ∈ u ×ˢ v := ⟨ha 0 (Nat.zero_le _), hb (N - 1) (by omega)⟩
  have hdist := huv hmem
  have hIcc : Finset.Icc 0 (N - 1) = Finset.range N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  simpa [Function.comp_apply, hIcc] using hdist

end OMA.P_mo_476235

theorem OMA.solution : type_of% @OMA.S_mo_476235.main := by
  intro H _ _ _ e T hT
  rcases hT with ⟨x, y, hxy_sum, hT_sum⟩
  have htrace := OMA.P_mo_476235.hilbertTrace_eq_tsum_inner e T x y hxy_sum hT_sum
  constructor
  · intro b
    rw [htrace]
    have hlim : ∀ v : H, Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, b.coord n v • b n)
        Filter.atTop (nhds v) :=
      fun v => OMA.P_mo_476235.tendsto_range_of_conditional (b.expansion v)
    have hbd_pt : ∀ v : H, ∃ C : ℝ, ∀ N : ℕ,
        ‖OMA.P_mo_476235.partialProj b.basis b.coord (Finset.range N) v‖ ≤ C := by
      intro v
      have hconv := Metric.tendsto_atTop.mp (hlim v) 1 zero_lt_one
      obtain ⟨N₀, hN₀⟩ := hconv
      let M0 : ℝ := ∑ k ∈ Finset.range N₀, ‖∑ n ∈ Finset.range k, b.coord n v • b n‖
      refine ⟨M0 + ‖v‖ + 1, fun N => ?_⟩
      rw [OMA.P_mo_476235.partialProj_apply]
      by_cases hlt : N < N₀
      · have hle : ‖∑ n ∈ Finset.range N, b.coord n v • b n‖ ≤ M0 :=
          Finset.single_le_sum (f := fun k => ‖∑ n ∈ Finset.range k, b.coord n v • b n‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hlt)
        linarith [norm_nonneg v]
      · have hge : N₀ ≤ N := Nat.le_of_not_lt hlt
        have h1 : ‖∑ n ∈ Finset.range N, b.coord n v • b n‖ ≤ ‖v‖ + 1 := by
          have := (hN₀ N hge).le
          rw [dist_eq_norm] at this
          calc
            ‖∑ n ∈ Finset.range N, b.coord n v • b n‖
              ≤ ‖(∑ n ∈ Finset.range N, b.coord n v • b n) - v‖ + ‖v‖ := by
                  simpa [sub_add_cancel] using norm_add_le
                    ((∑ n ∈ Finset.range N, b.coord n v • b n) - v) v
            _ ≤ 1 + ‖v‖ := by linarith
            _ = ‖v‖ + 1 := by ring
        have hM0 : 0 ≤ M0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
    exact OMA.P_mo_476235.trace_limit_of_partialProj b.basis b.coord T x y hxy_sum hT_sum
      Finset.range hlim (banach_steinhaus hbd_pt)
  · intro b
    rw [htrace]
    have hlim : ∀ v : H, Filter.Tendsto (fun s : Finset ℕ => ∑ n ∈ s, b.coord n v • b n)
        Filter.atTop (nhds v) :=
      fun v => b.expansion v
    have hbd_pt : ∀ v : H, ∃ C : ℝ, ∀ s : Finset ℕ,
        ‖OMA.P_mo_476235.partialProj b.basis b.coord s v‖ ≤ C := by
      intro v
      have hconv := Filter.eventually_atTop.mp
        ((hlim v).eventually (Metric.ball_mem_nhds v zero_lt_one))
      obtain ⟨s₀, hs₀⟩ := hconv
      let M0 : ℝ := ∑ t ∈ s₀.powerset, ‖∑ n ∈ t, b.coord n v • b n‖
      refine ⟨‖v‖ + 1 + M0, fun s => ?_⟩
      rw [OMA.P_mo_476235.partialProj_apply]
      have hdecomp : ∑ n ∈ s, b.coord n v • b n =
          (∑ n ∈ s ∪ s₀, b.coord n v • b n) - ∑ n ∈ s₀ \ s, b.coord n v • b n := by
        have hunion : s ∪ s₀ = s ∪ (s₀ \ s) := by simp
        rw [hunion, Finset.sum_union disjoint_sdiff_self_right, add_sub_cancel_right]
      have h1 : ‖∑ n ∈ s ∪ s₀, b.coord n v • b n‖ ≤ ‖v‖ + 1 := by
        have hdist : dist (∑ n ∈ s ∪ s₀, b.coord n v • b n) v < 1 :=
          hs₀ (s ∪ s₀) Finset.subset_union_right
        rw [dist_eq_norm] at hdist
        calc
          ‖∑ n ∈ s ∪ s₀, b.coord n v • b n‖
            ≤ ‖(∑ n ∈ s ∪ s₀, b.coord n v • b n) - v‖ + ‖v‖ := by
                simpa [sub_add_cancel] using norm_add_le
                  ((∑ n ∈ s ∪ s₀, b.coord n v • b n) - v) v
          _ ≤ 1 + ‖v‖ := by linarith
          _ = ‖v‖ + 1 := by ring
      have h2 : ‖∑ n ∈ s₀ \ s, b.coord n v • b n‖ ≤ M0 :=
        Finset.single_le_sum (f := fun t => ‖∑ n ∈ t, b.coord n v • b n‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_powerset.mpr Finset.sdiff_subset)
      calc
        ‖∑ n ∈ s, b.coord n v • b n‖
          = ‖(∑ n ∈ s ∪ s₀, b.coord n v • b n) - ∑ n ∈ s₀ \ s, b.coord n v • b n‖ := by
              rw [hdecomp]
        _ ≤ ‖∑ n ∈ s ∪ s₀, b.coord n v • b n‖ + ‖∑ n ∈ s₀ \ s, b.coord n v • b n‖ :=
              norm_sub_le _ _
        _ ≤ ‖v‖ + 1 + M0 := add_le_add h1 h2
    exact OMA.P_mo_476235.trace_limit_of_partialProj b.basis b.coord T x y hxy_sum hT_sum
      id hlim (banach_steinhaus hbd_pt)
