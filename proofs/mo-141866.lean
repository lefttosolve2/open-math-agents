import OMAStatements.S_mo_141866

open OMA.S_mo_141866
open MeasureTheory
open Filter
open scoped NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_141866.main := by
  intro E _ _ _ T L hsmall μ hInt hnon hLip
  classical
  let F : Path T E → Path T E → Path T E := fun b x =>
    { toFun := fun t => b t + ∫ s in (0 : ℝ)..(t : ℝ), μ x s
      continuous_toFun := by
        refine b.continuous.add ?_
        have hIcc : IntegrableOn (μ x) (Set.Icc (0 : ℝ) (T : ℝ)) volume := by
          rw [integrableOn_Icc_iff_integrableOn_Ioc]
          exact (hInt x).1
        have hcont0 : ContinuousOn
            (fun t : ℝ => ∫ s in Set.Ioc (0 : ℝ) t, μ x s)
            (Set.Icc 0 (T : ℝ)) :=
          intervalIntegral.continuousOn_primitive hIcc
        have hcont : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, μ x s)
            (Set.Icc 0 (T : ℝ)) := by
          refine hcont0.congr fun t ht => ?_
          rw [intervalIntegral.integral_of_le ht.1]
        exact continuousOn_iff_continuous_domRestrict.mp hcont }
  have hInt' (x : Path T E) (t : Time T) :
      IntervalIntegrable (μ x) volume 0 (t : ℝ) := by
    apply (hInt x).mono_set
    rw [Set.uIcc_of_le t.property.1,
      Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (T : ℝ))]
    exact Set.Icc_subset_Icc_right t.property.2
  have hstep_lip (b : Path T E) : LipschitzWith (L * T) (F b) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    apply (ContinuousMap.dist_le (by positivity)).2
    intro t
    change dist (b t + ∫ s in (0 : ℝ)..(t : ℝ), μ x s)
      (b t + ∫ s in (0 : ℝ)..(t : ℝ), μ y s) ≤
        ((L * T : ℝ≥0) : ℝ) * dist x y
    rw [dist_add_left, dist_eq_norm,
      ← intervalIntegral.integral_sub (hInt' x t) (hInt' y t)]
    calc
      ‖∫ s in (0 : ℝ)..(t : ℝ), (μ x s - μ y s)‖
          ≤ ((L : ℝ) * dist x y) * |(t : ℝ) - 0| := by
            apply intervalIntegral.norm_integral_le_of_norm_le_const
            intro s hs
            rw [Set.uIoc_of_le t.property.1] at hs
            rw [← dist_eq_norm]
            exact hLip x y ⟨s, hs.1.le, hs.2.trans t.property.2⟩
      _ = (t : ℝ) * ((L : ℝ) * dist x y) := by
            rw [sub_zero, abs_of_nonneg t.property.1]
            ring
      _ ≤ (T : ℝ) * ((L : ℝ) * dist x y) :=
            mul_le_mul_of_nonneg_right t.property.2 (by positivity)
      _ = ((L * T : ℝ≥0) : ℝ) * dist x y := by
            push_cast
            ring
  have hstep_cross (b c x : Path T E) : dist (F b x) (F c x) ≤ dist b c := by
    apply (ContinuousMap.dist_le dist_nonneg).2
    intro t
    change dist (b t + ∫ s in (0 : ℝ)..(t : ℝ), μ x s)
      (c t + ∫ s in (0 : ℝ)..(t : ℝ), μ x s) ≤ dist b c
    rw [dist_add_right]
    exact ContinuousMap.dist_apply_le_dist (f := b) (g := c) t
  have hcontract (b : Path T E) : ContractingWith (L * T) (F b) :=
    ⟨hsmall, hstep_lip b⟩
  let S : Path T E → Path T E := fun b => (hcontract b).fixedPoint
  have hfix (b : Path T E) : F b (S b) = S b :=
    (hcontract b).fixedPoint_isFixedPt
  have hunique (b x : Path T E) (hx : F b x = x) : x = S b := by
    by_contra hne
    have hd : 0 < dist x (S b) := dist_pos.mpr hne
    have hle := (hstep_lip b).dist_le_mul x (S b)
    rw [hx, hfix b] at hle
    have hq : ((L * T : ℝ≥0) : ℝ) < 1 := by
      exact_mod_cast hsmall
    have hlt := mul_lt_mul_of_pos_right hq hd
    nlinarith
  let q : ℝ := ((L * T : ℝ≥0) : ℝ)
  have hq : q < 1 := by
    dsimp [q]
    exact_mod_cast hsmall
  have hSdist (b c : Path T E) :
      dist (S b) (S c) ≤ dist b c + q * dist (S b) (S c) := by
    calc
      dist (S b) (S c) = dist (F b (S b)) (F c (S c)) := by
        rw [hfix b, hfix c]
      _ ≤ dist (F b (S b)) (F c (S b)) + dist (F c (S b)) (F c (S c)) :=
        dist_triangle _ _ _
      _ ≤ dist b c + q * dist (S b) (S c) := by
        apply add_le_add (hstep_cross b c (S b))
        simpa [q] using (hstep_lip c).dist_le_mul (S b) (S c)
  have hScont : Continuous S := by
    rw [Metric.continuous_iff]
    intro b ε hε
    have hqpos : 0 < 1 - q := sub_pos.mpr hq
    refine ⟨(1 - q) * ε, mul_pos hqpos hε, ?_⟩
    intro c hcb
    refine lt_of_not_ge fun hge => ?_
    have hmul : (1 - q) * ε ≤ (1 - q) * dist (S c) (S b) :=
      mul_le_mul_of_nonneg_left hge hqpos.le
    have hd := hSdist c b
    nlinarith
  have hSpast : ∀ b c : Path T E, ∀ t, Past t b c → Past t (S b) (S c) := by
    intro b c t hbc
    have hpast : ∀ n : ℕ, Past t ((F b)^[n] b) ((F c)^[n] c) := by
      intro n
      induction n with
      | zero => exact hbc
      | succ n ih =>
        intro s hst
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change b s + (∫ r in (0 : ℝ)..(s : ℝ), μ ((F b)^[n] b) r) =
          c s + ∫ r in (0 : ℝ)..(s : ℝ), μ ((F c)^[n] c) r
        rw [hbc s hst]
        congr 1
        apply intervalIntegral.integral_congr
        intro r hr
        rw [Set.uIcc_of_le s.property.1] at hr
        apply hnon _ _ ⟨r, hr.1, hr.2.trans s.property.2⟩
        intro u hu
        exact ih u ((hu.trans hr.2).trans hst)
    have heval (d : Path T E) (s : Time T) :
        Tendsto (fun n => ((F d)^[n] d) s) atTop (𝓝 (S d s)) := by
      have hd := (hcontract d).tendsto_iterate_fixedPoint d
      rw [Metric.tendsto_atTop] at hd ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hd ε hε
      refine ⟨N, fun n hn => ?_⟩
      exact lt_of_le_of_lt
        (ContinuousMap.dist_apply_le_dist (f := (F d)^[n] d) (g := S d) s) (hN n hn)
    intro s hst
    have hbs := heval b s
    have hcs := heval c s
    have hseq : (fun n => ((F b)^[n] b) s) = (fun n => ((F c)^[n] c) s) := by
      funext n
      exact hpast n s hst
    rw [hseq] at hbs
    exact tendsto_nhds_unique hbs hcs
  refine ⟨S, hScont, hSpast, ?_⟩
  intro b x
  constructor
  · intro hx
    apply hunique b x
    ext t
    exact (hx t).symm
  · intro hx
    subst x
    intro t
    have ht := congrArg (fun z : Path T E => z t) (hfix b)
    exact ht.symm
