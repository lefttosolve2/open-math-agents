import OMAStatements.S_mo_348543
import Mathlib

-- Problem: mo-348543
-- Upstream: https://mathoverflow.net/questions/348543
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_348543 BoundedContinuousFunction Filter Topology

theorem OMA.m348543_sh {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X)
    (lam : ℂ) (x : T.dom) : shiftOp T lam x = T.toFun x - lam • (x : X) := rfl

theorem OMA.m348543_sh0 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X)
    (x : T.dom) : shiftOp T 0 x = T.toFun x := by
  rw [OMA.m348543_sh, zero_smul, sub_zero]

theorem OMA.m348543_gr {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X)
    (a b : X) (h : a ∈ T.dom) (e : T.toFun ⟨a, h⟩ = b) : (a, b) ∈ opGraph T :=
  show ∃ h : a ∈ T.dom, T.toFun ⟨a, h⟩ = b from ⟨h, e⟩

theorem OMA.m348543_inj {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X)
    (lam : ℂ) (C : ℝ) (hC : ∀ x : T.dom, ‖(x : X)‖ ≤ C * ‖shiftOp T lam x‖) :
    Function.Injective (shiftOp T lam) := by
  intro a b hab
  have h := hC (a - b)
  rw [map_sub, hab, sub_self, norm_zero, mul_zero] at h
  have h2 : ((a - b : T.dom) : X) = 0 := norm_le_zero_iff.mp h
  have h3 : a - b = 0 := Subtype.ext h2
  exact sub_eq_zero.mp h3

theorem OMA.m348543_p1 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X)
    (lam : ℂ) (h : InResolventSet T lam) : InDResolventSet T lam :=
  ⟨h.1, by rw [h.2.1.range_eq]; exact dense_univ, h.2.2⟩

theorem OMA.m348543_p2 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X)
    (h : ∃ lam : ℂ, InResolventSet T lam) : IsClosedOp T := by
  obtain ⟨lam, -, hsurj, C, hC0, hC⟩ := h
  apply isClosed_of_closure_subset
  rintro ⟨a, b⟩ hp
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  have hu' : ∀ n, ∃ h : (u n).1 ∈ T.dom, T.toFun ⟨(u n).1, h⟩ = (u n).2 := hu
  choose hd hT using hu'
  obtain ⟨⟨zv, zh⟩, hz⟩ := hsurj (b - lam • a)
  have h1 : Tendsto (fun n => (u n).1) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have h2 : Tendsto (fun n => (u n).2) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
  have h3 : Tendsto (fun n => (u n).2 - lam • (u n).1) atTop (𝓝 (b - lam • a)) :=
    h2.sub (h1.const_smul lam)
  have h4 : Tendsto (fun n => (u n).1) atTop (𝓝 zv) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h5 : Tendsto (fun n => C * ‖((u n).2 - lam • (u n).1) - (b - lam • a)‖) atTop
        (𝓝 (C * 0)) := (tendsto_iff_norm_sub_tendsto_zero.mp h3).const_mul C
    rw [mul_zero] at h5
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h5
    have hh := hC (⟨(u n).1, hd n⟩ - ⟨zv, zh⟩)
    have e : shiftOp T lam ⟨(u n).1, hd n⟩ = (u n).2 - lam • (u n).1 := by
      rw [OMA.m348543_sh, hT n]
    rw [map_sub, hz, e] at hh
    exact hh
  have hpz : a = zv := tendsto_nhds_unique h1 h4
  subst hpz
  refine OMA.m348543_gr T a b zh ?_
  rw [OMA.m348543_sh] at hz
  exact sub_left_inj.mp hz

theorem OMA.m348543_bdd {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X)
    (hd : T.dom = ⊤) (hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : T.dom, ‖T.toFun x‖ ≤ M * ‖(x : X)‖) :
    IsClosedOp T := by
  obtain ⟨M, hM0, hM⟩ := hM
  apply isClosed_of_closure_subset
  rintro ⟨a, b⟩ hp
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  have hu' : ∀ n, ∃ h : (u n).1 ∈ T.dom, T.toFun ⟨(u n).1, h⟩ = (u n).2 := hu
  choose hdu hT using hu'
  have ha : a ∈ T.dom := by rw [hd]; exact Submodule.mem_top
  have h1 : Tendsto (fun n => (u n).1) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have h2 : Tendsto (fun n => (u n).2) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
  have h4 : Tendsto (fun n => (u n).2) atTop (𝓝 (T.toFun ⟨a, ha⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h5 : Tendsto (fun n => M * ‖(u n).1 - a‖) atTop (𝓝 (M * 0)) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp h1).const_mul M
    rw [mul_zero] at h5
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h5
    have hh := hM (⟨(u n).1, hdu n⟩ - ⟨a, ha⟩)
    rw [map_sub, hT n] at hh
    exact hh
  exact OMA.m348543_gr T a b ha (tendsto_nhds_unique h4 h2)

theorem OMA.m348543_p3 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : LinearOp X) (hT : IsClosedOp T) (lam : ℂ) :
    InResolventSet T lam ↔ InDResolventSet T lam := by
  refine ⟨OMA.m348543_p1 T lam, ?_⟩
  rintro ⟨hinj, hdense, C, hC0, hC⟩
  refine ⟨hinj, ?_, C, hC0, hC⟩
  intro y
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense y)
  have hv' : ∀ n, ∃ a, shiftOp T lam a = v n := hv
  choose x hx using hv'
  have hcx : CauchySeq (fun n => (x n : X)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / (C + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hN m hm n hn
    have h2 := hC (x m - x n)
    rw [map_sub, hx m, hx n] at h2
    rw [dist_eq_norm] at h1 ⊢
    have h3 : C * ‖v m - v n‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h1.le hC0
    have h4 : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    exact lt_of_le_of_lt (le_trans h2 h3) h4
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcx
  have hTx : Tendsto (fun n => T.toFun (x n)) atTop (𝓝 (y + lam • z)) := by
    have e : (fun n => T.toFun (x n)) = fun n => v n + lam • (x n : X) := by
      funext n; rw [← hx n, OMA.m348543_sh]; abel
    rw [e]; exact hlim.add (hz.const_smul lam)
  have hpair : Tendsto (fun n => ((x n : X), T.toFun (x n))) atTop (𝓝 (z, y + lam • z)) :=
    hz.prodMk_nhds hTx
  have hmem : (z, y + lam • z) ∈ opGraph T :=
    hT.mem_of_tendsto hpair (Eventually.of_forall fun n => OMA.m348543_gr T _ _ (x n).2 rfl)
  obtain ⟨hzd, hzT⟩ := hmem
  refine ⟨⟨z, hzd⟩, ?_⟩
  rw [OMA.m348543_sh]
  change T.toFun ⟨z, hzd⟩ = y + lam • z at hzT
  change T.toFun ⟨z, hzd⟩ - lam • z = y
  rw [hzT]; abel

theorem OMA.m348543_cl {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : LinearOp X)
    (h : IsClosedOp T) : IsClosableOp T := by
  intro y hy
  rw [h.closure_eq] at hy
  obtain ⟨h0, hT⟩ := hy
  change T.toFun ⟨0, h0⟩ = y at hT
  rw [← hT]
  exact map_zero T.toFun

theorem OMA.m348543_c0closed : IsClosed (c0Space : Set (ℕ →ᵇ ℂ)) := by
  apply isClosed_of_closure_subset
  intro f hf
  change Tendsto f atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  have hg' : Tendsto g atTop (𝓝 0) := hg
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg' (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 : dist (f n) (g n) ≤ dist f g := BoundedContinuousFunction.dist_coe_le_dist n
  calc dist (f n) 0 ≤ dist (f n) (g n) + dist (g n) 0 := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

theorem OMA.m348543_complete : CompleteSpace c0Space :=
  completeSpace_coe_iff_isComplete.mpr OMA.m348543_c0closed.isComplete

noncomputable def OMA.m348543_fin (u : ℕ → ℂ) (M : ℕ) : ℕ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun n => if n < M then u n else 0, continuous_of_discreteTopology⟩
    (2 * ∑ j ∈ Finset.range M, ‖u j‖)
    (fun m n => by
      have hb : ∀ k : ℕ, ‖(if k < M then u k else 0 : ℂ)‖ ≤ ∑ j ∈ Finset.range M, ‖u j‖ := by
        intro k
        split_ifs with h
        · exact Finset.single_le_sum (f := fun j => ‖u j‖) (fun j _ => norm_nonneg _)
            (Finset.mem_range.mpr h)
        · rw [norm_zero]; exact Finset.sum_nonneg (fun j _ => norm_nonneg _)
      calc dist _ _ ≤ ‖_‖ + ‖_‖ := dist_le_norm_add_norm _ _
        _ ≤ (∑ j ∈ Finset.range M, ‖u j‖) + ∑ j ∈ Finset.range M, ‖u j‖ :=
            add_le_add (hb m) (hb n)
        _ = 2 * ∑ j ∈ Finset.range M, ‖u j‖ := by ring)

theorem OMA.m348543_fin_apply (u : ℕ → ℂ) (M n : ℕ) :
    OMA.m348543_fin u M n = if n < M then u n else 0 := rfl

noncomputable def OMA.m348543_fc (u : ℕ → ℂ) (M : ℕ) : c0Space :=
  ⟨OMA.m348543_fin u M, tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => by
    rw [OMA.m348543_fin_apply, if_neg (not_lt.mpr hn)]⟩

theorem OMA.m348543_fc_mem (u : ℕ → ℂ) (M : ℕ) : OMA.m348543_fc u M ∈ c00Submodule :=
  ⟨M, fun n hn => by
    change OMA.m348543_fin u M n = 0
    rw [OMA.m348543_fin_apply, if_neg (not_lt.mpr hn)]⟩

theorem OMA.m348543_dense : Dense (c00Submodule : Set c0Space) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hf : Tendsto (f : ℕ →ᵇ ℂ) atTop (𝓝 0) := f.2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf (ε / 2) (half_pos hε)
  refine ⟨OMA.m348543_fc (f : ℕ →ᵇ ℂ) N, OMA.m348543_fc_mem _ N, ?_⟩
  rw [Subtype.dist_eq]
  calc dist (f : ℕ →ᵇ ℂ) (OMA.m348543_fin (f : ℕ →ᵇ ℂ) N) ≤ ε / 2 := by
        rw [BoundedContinuousFunction.dist_le (by linarith)]
        intro n
        rw [OMA.m348543_fin_apply]
        split_ifs with h
        · rw [dist_self]; linarith
        · have := hN n (not_lt.mp h)
          rw [dist_zero_right] at this
          rw [dist_zero_right]; linarith
    _ < ε := by linarith

theorem OMA.m348543_hval (n : ℕ) :
    (ex2Vec : ℕ →ᵇ ℂ) n = Complex.ofReal ((1 / 2 : ℝ) ^ n) := rfl

theorem OMA.m348543_hne (n : ℕ) : (ex2Vec : ℕ →ᵇ ℂ) n ≠ 0 := by
  rw [OMA.m348543_hval, ne_eq, Complex.ofReal_eq_zero]; positivity

theorem OMA.m348543_hnot : ex2Vec ∉ c00Submodule := by
  rintro ⟨N, hN⟩; exact OMA.m348543_hne N (hN N le_rfl)

theorem OMA.m348543_Rapply (g : c0Space) (n : ℕ) :
    ((ex2R g : c0Space) : ℕ →ᵇ ℂ) n =
      (g : ℕ →ᵇ ℂ) n - (g : ℕ →ᵇ ℂ) 0 * Complex.ofReal ((1 / 2 : ℝ) ^ n) := rfl

theorem OMA.m348543_Rker (g : c0Space) (hg : g ∈ c00Submodule) (h : ex2R g = 0) : g = 0 := by
  rcases hg with ⟨N, hN⟩
  have hg0 : (g : ℕ →ᵇ ℂ) 0 = 0 := by
    have hval := congrArg (fun f : c0Space => (f : ℕ →ᵇ ℂ) N) h
    change ((ex2R g : c0Space) : ℕ →ᵇ ℂ) N = 0 at hval
    rw [OMA.m348543_Rapply, hN N (le_refl N), zero_sub, neg_eq_zero] at hval
    have hpow : Complex.ofReal ((1 / 2 : ℝ) ^ N) ≠ 0 := by
      rw [ne_eq, Complex.ofReal_eq_zero]; positivity
    exact (mul_eq_zero.mp hval).resolve_right hpow
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro n
  have hval := congrArg (fun f : c0Space => (f : ℕ →ᵇ ℂ) n) h
  change ((ex2R g : c0Space) : ℕ →ᵇ ℂ) n = 0 at hval
  rw [OMA.m348543_Rapply, hg0, zero_mul, sub_zero] at hval
  exact hval

theorem OMA.m348543_Rinj (a b : c0Space) (ha : a ∈ c00Submodule) (hb : b ∈ c00Submodule)
    (h : ex2R a = ex2R b) : a = b := by
  have := OMA.m348543_Rker (a - b) (c00Submodule.sub_mem ha hb) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this

theorem OMA.m348543_A (x : ex2Op.dom) :
    ex2Op.toFun x ∈ c00Submodule ∧ ex2R (ex2Op.toFun x) = x :=
  Classical.choose_spec x.2

theorem OMA.m348543_Rnorm (g : c0Space) : ‖ex2R g‖ ≤ 2 * ‖g‖ := by
  change ‖((ex2R g : c0Space) : ℕ →ᵇ ℂ)‖ ≤ 2 * ‖(g : ℕ →ᵇ ℂ)‖
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro n
  rw [OMA.m348543_Rapply]
  have h1 := BoundedContinuousFunction.norm_coe_le_norm (g : ℕ →ᵇ ℂ) n
  have h2 := BoundedContinuousFunction.norm_coe_le_norm (g : ℕ →ᵇ ℂ) 0
  have h3 : ‖Complex.ofReal ((1 / 2 : ℝ) ^ n)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  calc ‖(g : ℕ →ᵇ ℂ) n - (g : ℕ →ᵇ ℂ) 0 * Complex.ofReal ((1 / 2 : ℝ) ^ n)‖
        ≤ ‖(g : ℕ →ᵇ ℂ) n‖ + ‖(g : ℕ →ᵇ ℂ) 0‖ * ‖Complex.ofReal ((1 / 2 : ℝ) ^ n)‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ ‖(g : ℕ →ᵇ ℂ)‖ + ‖(g : ℕ →ᵇ ℂ)‖ * 1 := by
          have := mul_le_mul h2 h3 (norm_nonneg _) (norm_nonneg _)
          linarith
    _ = 2 * ‖(g : ℕ →ᵇ ℂ)‖ := by ring

theorem OMA.m348543_tail (N n : ℕ) :
    dist ((ex2Vec : ℕ →ᵇ ℂ) n) (OMA.m348543_fin (ex2Vec : ℕ →ᵇ ℂ) N n) ≤ (1 / 2 : ℝ) ^ N := by
  rw [OMA.m348543_fin_apply]
  split_ifs with h
  · rw [dist_self]; positivity
  · rw [dist_zero_right, OMA.m348543_hval, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.mp h)

theorem OMA.m348543_Rg (N n : ℕ) :
    ‖((ex2R (OMA.m348543_fc (ex2Vec : ℕ →ᵇ ℂ) (N + 1)) : c0Space) : ℕ →ᵇ ℂ) n‖ ≤
      (1 / 2 : ℝ) ^ (N + 1) := by
  rw [OMA.m348543_Rapply]
  have h0 : ((OMA.m348543_fc (ex2Vec : ℕ →ᵇ ℂ) (N + 1) : c0Space) : ℕ →ᵇ ℂ) 0 = 1 := by
    change OMA.m348543_fin (ex2Vec : ℕ →ᵇ ℂ) (N + 1) 0 = 1
    rw [OMA.m348543_fin_apply, if_pos (Nat.succ_pos N), OMA.m348543_hval]; simp
  rw [h0, one_mul, ← OMA.m348543_hval, ← dist_eq_norm, dist_comm]
  exact OMA.m348543_tail (N + 1) n

theorem OMA.m348543_ex2closable : ¬ IsClosableOp ex2Op := by
  intro hcl
  have hmem : ((0 : c0Space), ex2Vec) ∈ closure (opGraph ex2Op) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hg : OMA.m348543_fc (ex2Vec : ℕ →ᵇ ℂ) (N + 1) ∈ c00Submodule := OMA.m348543_fc_mem _ _
    have hd : ex2R (OMA.m348543_fc (ex2Vec : ℕ →ᵇ ℂ) (N + 1)) ∈ ex2Op.dom := ⟨_, hg, rfl⟩
    refine ⟨_, OMA.m348543_gr ex2Op _ (OMA.m348543_fc (ex2Vec : ℕ →ᵇ ℂ) (N + 1)) hd
      (OMA.m348543_Rinj _ _ (OMA.m348543_A ⟨_, hd⟩).1 hg (OMA.m348543_A ⟨_, hd⟩).2), ?_⟩
    have hb : (1 / 2 : ℝ) ^ (N + 1) < ε :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)) hN
    rw [Prod.dist_eq, max_lt_iff]
    dsimp only
    constructor
    · rw [dist_zero_left]
      refine lt_of_le_of_lt ?_ hb
      change ‖((ex2R (OMA.m348543_fc (ex2Vec : ℕ →ᵇ ℂ) (N + 1)) : c0Space) : ℕ →ᵇ ℂ)‖ ≤ _
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      exact OMA.m348543_Rg N
    · rw [Subtype.dist_eq]
      exact lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).mpr
        fun n => OMA.m348543_tail (N + 1) n) hb
  exact OMA.m348543_hne 0 (by rw [hcl ex2Vec hmem]; rfl)

theorem OMA.m348543_ex2D : InDResolventSet ex2Op 0 := by
  have hb : ∀ x : ex2Op.dom, ‖(x : c0Space)‖ ≤ 2 * ‖shiftOp ex2Op 0 x‖ := by
    intro x
    rw [OMA.m348543_sh0, ← (OMA.m348543_A x).2]
    exact OMA.m348543_Rnorm _
  refine ⟨OMA.m348543_inj _ _ 2 hb, ?_, 2, by norm_num, hb⟩
  refine OMA.m348543_dense.mono ?_
  intro g hg
  have hd : ex2R g ∈ ex2Op.dom := ⟨g, hg, rfl⟩
  refine ⟨⟨ex2R g, hd⟩, ?_⟩
  rw [OMA.m348543_sh0]
  exact OMA.m348543_Rinj _ _ (OMA.m348543_A ⟨_, hd⟩).1 hg (OMA.m348543_A ⟨_, hd⟩).2

theorem OMA.m348543_ex1D : InDResolventSet ex1Op 0 := by
  have hb : ∀ x : ex1Op.dom, ‖(x : c0Space)‖ ≤ 1 * ‖shiftOp ex1Op 0 x‖ := by
    intro x
    rw [OMA.m348543_sh0, one_mul]
    exact le_rfl
  refine ⟨OMA.m348543_inj _ _ 1 hb, ?_, 1, by norm_num, hb⟩
  refine OMA.m348543_dense.mono ?_
  intro g hg
  refine ⟨⟨g, hg⟩, ?_⟩
  rw [OMA.m348543_sh0]
  rfl

theorem OMA.m348543_ex1R : ¬ InResolventSet ex1Op 0 := by
  rintro ⟨-, hs, -⟩
  obtain ⟨x, hx⟩ := hs ex2Vec
  apply OMA.m348543_hnot
  have e : (x : c0Space) = ex2Vec := by rw [← hx, OMA.m348543_sh0]; rfl
  rw [← e]
  exact x.2

theorem OMA.m348543_ex1closable : IsClosableOp ex1Op := by
  intro y hy
  have hsub : opGraph ex1Op ⊆ {p : c0Space × c0Space | p.1 = p.2} := by
    rintro ⟨a, b⟩ ⟨h, hab⟩
    exact hab
  have := closure_minimal hsub (isClosed_eq continuous_fst continuous_snd) hy
  exact this.symm

theorem OMA.m348543_T0 (x : ex3Op.dom) :
    (((ex3Op.toFun x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) 0 =
      (((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) 0 := rfl

theorem OMA.m348543_TS (x : ex3Op.dom) (k : ℕ) :
    (((ex3Op.toFun x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) (k + 1) =
      (((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) (k + 1) -
        (1 / 2 : ℂ) * (((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) k := rfl

theorem OMA.m348543_ex3M : ∃ M : ℝ, 0 ≤ M ∧
    ∀ x : ex3Op.dom, ‖ex3Op.toFun x‖ ≤ M * ‖(x : c00Submodule)‖ := by
  refine ⟨2, by norm_num, fun x => ?_⟩
  change ‖(((ex3Op.toFun x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ)‖ ≤
    2 * ‖(((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ)‖
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro n
  have hn := norm_nonneg (((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ)
  cases n with
  | zero =>
    rw [OMA.m348543_T0]
    have := BoundedContinuousFunction.norm_coe_le_norm
      (((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) 0
    linarith
  | succ k =>
    rw [OMA.m348543_TS]
    have h1 := BoundedContinuousFunction.norm_coe_le_norm
      (((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) (k + 1)
    have h2 := BoundedContinuousFunction.norm_coe_le_norm
      (((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) k
    have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    calc _ ≤ _ := norm_sub_le _ _
      _ = _ := by rw [norm_mul, hh]
      _ ≤ _ := by linarith

theorem OMA.m348543_ex3B (x : ex3Op.dom) :
    ‖(x : c00Submodule)‖ ≤ 2 * ‖shiftOp ex3Op 0 x‖ := by
  rw [OMA.m348543_sh0]
  change ‖(((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ)‖ ≤
    2 * ‖(((ex3Op.toFun x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ)‖
  have hy := norm_nonneg (((ex3Op.toFun x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ)
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro n
  induction n with
  | zero =>
    rw [← OMA.m348543_T0]
    have := BoundedContinuousFunction.norm_coe_le_norm
      (((ex3Op.toFun x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) 0
    linarith
  | succ k ih =>
    have e := OMA.m348543_TS x k
    have e2 : (((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) (k + 1) =
        (((ex3Op.toFun x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) (k + 1) +
          (1 / 2 : ℂ) * (((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) k := by
      rw [e]; ring
    rw [e2]
    have h1 := BoundedContinuousFunction.norm_coe_le_norm
      (((ex3Op.toFun x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) (k + 1)
    have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    calc _ ≤ _ := norm_add_le _ _
      _ = _ := by rw [norm_mul, hh]
      _ ≤ _ := by linarith

noncomputable def OMA.m348543_s (y : ℕ → ℂ) : ℕ → ℂ
  | 0 => y 0
  | k + 1 => y (k + 1) + (1 / 2 : ℂ) * OMA.m348543_s y k

theorem OMA.m348543_s_succ (y : ℕ → ℂ) (k : ℕ) :
    OMA.m348543_s y (k + 1) = y (k + 1) + (1 / 2 : ℂ) * OMA.m348543_s y k := rfl

theorem OMA.m348543_s_tail (y : ℕ → ℂ) (N : ℕ) (hN : ∀ n, N ≤ n → y n = 0) (k : ℕ) :
    OMA.m348543_s y (N + k) = (1 / 2 : ℂ) ^ k * OMA.m348543_s y N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, OMA.m348543_s_succ, hN _ (by omega), ih]; ring

noncomputable def OMA.m348543_fcc (u : ℕ → ℂ) (M : ℕ) : c00Submodule :=
  ⟨OMA.m348543_fc u M, OMA.m348543_fc_mem u M⟩

theorem OMA.m348543_finx (u : ℕ → ℂ) (M j : ℕ) (h : OMA.m348543_fcc u M ∈ ex3Op.dom) :
    ((((⟨OMA.m348543_fcc u M, h⟩ : ex3Op.dom) : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) j =
      if j < M then u j else 0 := rfl

theorem OMA.m348543_ex3dense : Dense (Set.range (shiftOp ex3Op 0)) := by
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((y : c0Space) : ℕ →ᵇ ℂ) n = 0 := y.2
  set u : ℕ → ℂ := fun n => ((y : c0Space) : ℕ →ᵇ ℂ) n with hu
  have hN' : ∀ n, N ≤ n → u n = 0 := hN
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / (‖OMA.m348543_s u N‖ + 1) by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  have hδ : (1 / 2 : ℝ) ^ k * ‖OMA.m348543_s u N‖ < ε := by
    have h1 : 0 < ‖OMA.m348543_s u N‖ + 1 := by positivity
    rw [lt_div_iff₀ h1] at hk
    have h2 : (1 / 2 : ℝ) ^ k * ‖OMA.m348543_s u N‖ ≤
        (1 / 2 : ℝ) ^ k * (‖OMA.m348543_s u N‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hd : OMA.m348543_fcc (OMA.m348543_s u) (N + k + 1) ∈ ex3Op.dom := Submodule.mem_top
  refine ⟨_, ⟨⟨_, hd⟩, rfl⟩, ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, OMA.m348543_sh0]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).mpr fun n => ?_) hδ
  change dist (u n) _ ≤ _
  cases n with
  | zero =>
    rw [OMA.m348543_T0, OMA.m348543_finx, if_pos (by omega)]
    change dist (u 0) (u 0) ≤ _
    rw [dist_self]; positivity
  | succ j =>
    rw [OMA.m348543_TS, OMA.m348543_finx, OMA.m348543_finx]
    by_cases h1 : j + 1 < N + k + 1
    · rw [if_pos h1, if_pos (by omega), OMA.m348543_s_succ]
      have : u (j + 1) + 1 / 2 * OMA.m348543_s u j - 1 / 2 * OMA.m348543_s u j = u (j + 1) := by
        ring
      rw [this, dist_self]; positivity
    · rw [if_neg h1]
      by_cases h2 : j < N + k + 1
      · have hj : j = N + k := by omega
        rw [if_pos h2, hN' (j + 1) (by omega), hj, OMA.m348543_s_tail u N hN' k, zero_sub,
          dist_zero_left, norm_neg, norm_mul, norm_mul, norm_pow]
        have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hh]
        have := norm_nonneg (OMA.m348543_s u N)
        have h3 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
        nlinarith
      · rw [if_neg h2, hN' (j + 1) (by omega), mul_zero, sub_zero, dist_self]; positivity

theorem OMA.m348543_ex3R : ¬ InResolventSet ex3Op 0 := by
  rintro ⟨-, hs, -⟩
  obtain ⟨x, hx⟩ := hs (OMA.m348543_fcc (fun _ => 1) 1)
  rw [OMA.m348543_sh0] at hx
  have hv : ∀ n, (((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) n = (1 / 2 : ℂ) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [← OMA.m348543_T0, hx]; rfl
    | succ k ih =>
      have e := OMA.m348543_TS x k
      rw [hx] at e
      change (if k + 1 < 1 then (1 : ℂ) else 0) = _ at e
      rw [if_neg (by omega), ih] at e
      rw [pow_succ]
      linear_combination -e
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (((x : c00Submodule) : c0Space) : ℕ →ᵇ ℂ) n = 0 :=
    (x : c00Submodule).2
  have := hN N le_rfl
  rw [hv] at this
  exact (pow_ne_zero N (by norm_num : (1 / 2 : ℂ) ≠ 0)) this

theorem OMA.solution : type_of% @OMA.S_mo_348543.main := by
  have hc : CompleteSpace c0Space := OMA.m348543_complete
  have h3 : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (T : LinearOp X), IsClosedOp T → ∀ lam : ℂ, InResolventSet T lam ↔ InDResolventSet T lam :=
    fun X _ _ _ T hT lam => OMA.m348543_p3 T hT lam
  have hex2c : ¬ IsClosedOp ex2Op := fun h => OMA.m348543_ex2closable (OMA.m348543_cl _ h)
  refine ⟨fun X _ _ T lam h => OMA.m348543_p1 T lam h, fun X _ _ T h => OMA.m348543_p2 T h, h3,
    fun X _ _ _ T hd hM => ⟨OMA.m348543_bdd T hd hM, h3 X T (OMA.m348543_bdd T hd hM)⟩,
    ⟨hc, ⟨OMA.m348543_ex1D, OMA.m348543_ex1R,
      fun h => OMA.m348543_ex1R ((h3 _ ex1Op h 0).mpr OMA.m348543_ex1D),
      OMA.m348543_ex1closable⟩,
     ⟨OMA.m348543_ex2D, fun lam h => hex2c (OMA.m348543_p2 _ ⟨lam, h⟩), hex2c,
      OMA.m348543_ex2closable⟩⟩,
    ⟨rfl, OMA.m348543_ex3M, OMA.m348543_bdd _ rfl OMA.m348543_ex3M,
     ⟨OMA.m348543_inj _ _ 2 OMA.m348543_ex3B, OMA.m348543_ex3dense, 2, by norm_num,
      OMA.m348543_ex3B⟩, OMA.m348543_ex3R⟩⟩
