import OMAStatements.S_mo_289548

open OMA.S_mo_289548

namespace mo289548

abbrev H : Type := lp (fun _ : ℕ => ℂ) 2

lemma single_mem_c00 (r : ℕ) : lp.single 2 r (1 : ℂ) ∈ c00 := by
  show (Function.support (fun i => (lp.single 2 r (1 : ℂ) : H) i)).Finite
  refine (Set.finite_singleton r).subset ?_
  intro i hi
  by_contra h
  have h0 : (lp.single 2 r (1 : ℂ) : H) i = 0 :=
    lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 r (1 : ℂ) h
  exact hi h0

lemma decomp (x : H) (S : Finset ℕ) (hS : ∀ i, i ∉ S → x i = 0) :
    x = ∑ r ∈ S, lp.single 2 r (x r) := by
  apply lp.ext
  funext i
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single]
  rw [Finset.sum_pi_single]
  split_ifs with h
  · rfl
  · exact hS i h

lemma sum_single_mem (S : Finset ℕ) (c : ℕ → ℂ) :
    (∑ r ∈ S, c r • lp.single 2 r (1 : ℂ)) ∈ c00 :=
  Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (single_mem_c00 r))

lemma normsq_of_support (y : H) (T : Finset ℕ) (hT : ∀ t, t ∉ T → y t = 0) :
    ‖y‖ ^ 2 = ∑ t ∈ T, ‖y t‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (E := fun _ : ℕ => ℂ) (by norm_num) y
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]
  exact tsum_eq_sum (fun t ht => by simp [hT t ht])

lemma norm_sum_ones (F : Finset ℕ) :
    ‖∑ a ∈ F, lp.single 2 a (1 : ℂ)‖ ^ 2 = F.card := by
  have h := lp.norm_sum_single (p := (2 : ENNReal)) (E := fun _ : ℕ => ℂ) (by norm_num)
    (fun _ => (1 : ℂ)) F
  simpa [Real.rpow_two] using h

section op

variable (m : ℕ → ℕ) (M : H →ₗ.[ℂ] H) (hdom : M.domain = c00)
  (hM : ∀ (r : ℕ) (h : lp.single 2 r (1 : ℂ) ∈ M.domain),
      M ⟨lp.single 2 r (1 : ℂ), h⟩ = lp.single 2 (m r) (1 : ℂ))

include hdom in
lemma single_mem_dom (r : ℕ) : lp.single 2 r (1 : ℂ) ∈ M.domain := by
  rw [hdom]; exact single_mem_c00 r

include hdom hM in
lemma Msum (S : Finset ℕ) (c : ℕ → ℂ) : ∀ x : M.domain,
    (x : H) = ∑ r ∈ S, c r • lp.single 2 r (1 : ℂ) →
    M x = ∑ r ∈ S, c r • lp.single 2 (m r) (1 : ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro x hx
    have : x = 0 := Subtype.ext (by simpa using hx)
    simp [this]
  | insert a S ha ih =>
    intro x hx
    rw [Finset.sum_insert ha] at hx
    set y : M.domain := x - c a • (⟨lp.single 2 a (1 : ℂ), single_mem_dom M hdom a⟩ : M.domain) with hy
    have hyv : (y : H) = ∑ r ∈ S, c r • lp.single 2 r (1 : ℂ) := by
      rw [hy, Submodule.coe_sub, Submodule.coe_smul, hx]
      abel
    have hxy : x = c a • (⟨lp.single 2 a (1 : ℂ), single_mem_dom M hdom a⟩ : M.domain) + y := by
      rw [hy]; abel
    rw [hxy, M.map_add, M.map_smul, hM a (single_mem_dom M hdom a), ih y hyv, Finset.sum_insert ha]

include hdom hM in
lemma Mx (x : M.domain) (S : Finset ℕ) (hS : ∀ i, i ∉ S → (x : H) i = 0) :
    M x = ∑ r ∈ S, (x : H) r • lp.single 2 (m r) (1 : ℂ) := by
  apply Msum m M hdom hM S (fun r => (x : H) r) x
  conv_lhs => rw [decomp (x : H) S hS]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← lp.single_smul]
  simp

include hdom hM in
lemma coord (x : M.domain) (S : Finset ℕ) (hS : ∀ i, i ∉ S → (x : H) i = 0) (t : ℕ) :
    (M x : H) t = ∑ r ∈ S, if m r = t then (x : H) r else 0 := by
  rw [Mx m M hdom hM x S hS, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp [lp.single_apply, Pi.single_apply, eq_comm]

include hdom hM in
lemma coord_fin (x : M.domain) (t : ℕ) (hfin : (m ⁻¹' {t}).Finite) :
    (M x : H) t = ∑ r ∈ hfin.toFinset, (x : H) r := by
  have hsupp : (Function.support (fun i => (x : H) i)).Finite := by
    have h2 : (x : H) ∈ c00 := hdom ▸ x.2
    exact h2
  classical
  set S : Finset ℕ := hsupp.toFinset ∪ hfin.toFinset with hSdef
  have hS : ∀ i, i ∉ S → (x : H) i = 0 := by
    intro i hi
    by_contra h
    exact hi (Finset.mem_union_left _ (by simpa using h))
  rw [coord m M hdom hM x S hS t]
  symm
  have hsub : hfin.toFinset ⊆ S := Finset.subset_union_right
  have h1 : ∑ r ∈ hfin.toFinset, (x : H) r = ∑ r ∈ hfin.toFinset, (if m r = t then (x : H) r else 0) := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have : m r = t := by simpa using hr
    simp [this]
  rw [h1]
  refine Finset.sum_subset hsub (fun r _ hr => ?_)
  have : ¬ m r = t := by
    intro h; exact hr (by simpa using h)
  simp [this]

include hdom hM in
lemma LS (F : Finset ℕ) (s : ℕ) (hF : ∀ a ∈ F, m a = s) (x : M.domain)
    (hx : (x : H) = ∑ a ∈ F, lp.single 2 a (1 : ℂ)) :
    M x = (F.card : ℂ) • lp.single 2 s (1 : ℂ) := by
  have h1 : (x : H) = ∑ a ∈ F, (fun _ => (1 : ℂ)) a • lp.single 2 a (1 : ℂ) := by
    rw [hx]; simp
  rw [Msum m M hdom hM F (fun _ => (1 : ℂ)) x h1]
  rw [Finset.sum_congr rfl (fun a ha => by rw [hF a ha])]
  simp only [one_smul, Finset.sum_const]
  exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm

lemma closable_of_zero (h : ∀ y : H, ((0 : H), y) ∈ M.graph.topologicalClosure → y = 0) :
    M.IsClosable := by
  refine ⟨M.graph.topologicalClosure.toLinearPMap, ?_⟩
  rw [Submodule.toLinearPMap_graph_eq]
  intro x hx hx'
  obtain ⟨a, b⟩ := x
  simp only at hx'
  subst hx'
  exact h b hx

lemma zero_of_closable (hc : M.IsClosable) (y : H)
    (hy : ((0 : H), y) ∈ M.graph.topologicalClosure) : y = 0 := by
  obtain ⟨f', hf'⟩ := hc
  rw [hf'] at hy
  exact f'.graph_fst_eq_zero_snd hy rfl

include hdom in
lemma ones_mem_dom (F : Finset ℕ) : (∑ a ∈ F, lp.single 2 a (1 : ℂ)) ∈ M.domain := by
  rw [hdom]
  simpa using sum_single_mem F (fun _ => (1 : ℂ))

include hdom hM in
lemma finite_of_closable (hc : M.IsClosable) : ∀ s : ℕ, (m ⁻¹' {s}).Finite := by
  intro s
  by_contra hs
  have hinf : (m ⁻¹' {s}).Infinite := hs
  choose F hF hcard using fun n : ℕ => hinf.exists_subset_card_eq (n + 1)
  set w : ℕ → H := fun n => (((n + 1 : ℕ) : ℂ)⁻¹) • ∑ a ∈ F n, lp.single 2 a (1 : ℂ) with hwdef
  have hw : ∀ n, w n ∈ M.domain := fun n =>
    Submodule.smul_mem M.domain _ (ones_mem_dom M hdom (F n))
  have hmem : ∀ n, (w n, lp.single 2 s (1 : ℂ)) ∈ M.graph := by
    intro n
    rw [LinearPMap.mem_graph_iff]
    refine ⟨⟨w n, hw n⟩, rfl, ?_⟩
    have hx0 := ones_mem_dom M hdom (F n)
    have hy : (⟨w n, hw n⟩ : M.domain) = (((n + 1 : ℕ) : ℂ)⁻¹) • (⟨∑ a ∈ F n, lp.single 2 a (1 : ℂ), hx0⟩ : M.domain) :=
      Subtype.ext rfl
    have hLS := LS m M hdom hM (F n) s (fun a ha => by simpa using hF n ha)
      ⟨∑ a ∈ F n, lp.single 2 a (1 : ℂ), hx0⟩ rfl
    rw [hy, M.map_smul, hLS, hcard n, smul_smul]
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [inv_mul_cancel₀ hne, one_smul]
  have hnorm : ∀ n, ‖w n‖ = Real.sqrt (1 / ((n : ℝ) + 1)) := by
    intro n
    have h1 : ‖w n‖ ^ 2 = 1 / ((n : ℝ) + 1) := by
      have h2 := norm_sum_ones (F n)
      rw [hcard n] at h2
      simp only [hwdef, norm_smul, norm_inv, Complex.norm_natCast]
      rw [mul_pow, h2]
      push_cast
      field_simp
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have ht : Filter.Tendsto (fun n : ℕ => ‖w n‖) Filter.atTop (nhds 0) := by
    have h3 := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [Real.sqrt_zero] at h3
    exact (Filter.tendsto_congr hnorm).2 h3
  have hw0 : Filter.Tendsto w Filter.atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.2 ht
  have hlim : Filter.Tendsto (fun n => (w n, (lp.single 2 s (1 : ℂ) : H))) Filter.atTop
      (nhds ((0 : H), (lp.single 2 s (1 : ℂ) : H))) := hw0.prodMk_nhds (tendsto_const_nhds (x := (lp.single 2 s (1 : ℂ) : H)))
  have hcl : ((0 : H), (lp.single 2 s (1 : ℂ) : H)) ∈ closure (M.graph : Set (H × H)) :=
    mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hmem)
  have hcl' : ((0 : H), (lp.single 2 s (1 : ℂ) : H)) ∈ M.graph.topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact hcl
  have h0 := zero_of_closable M hc _ hcl'
  have h5 := congrArg (fun z : H => (z : ℕ → ℂ) s) h0
  simp at h5

include hdom hM in
lemma closable_of_finite (hfin : ∀ r, (m ⁻¹' {r}).Finite) : M.IsClosable := by
  refine closable_of_zero M ?_
  intro y hy
  have hcl : ((0 : H), y) ∈ closure (M.graph : Set (H × H)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hy
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  have hzs : ∀ n, ∃ w : M.domain, (w : H) = (z n).1 ∧ M w = (z n).2 := fun n =>
    (LinearPMap.mem_graph_iff M).1 (hz n)
  choose w hw1 hw2 using hzs
  have h1 : Filter.Tendsto (fun n => (z n).1) Filter.atTop (nhds 0) :=
    (continuous_fst.tendsto ((0 : H), y)).comp hlim
  have h2 : Filter.Tendsto (fun n => (z n).2) Filter.atTop (nhds y) :=
    (continuous_snd.tendsto ((0 : H), y)).comp hlim
  apply lp.ext
  funext t
  have hc2 : Filter.Tendsto (fun n => (z n).2 t) Filter.atTop (nhds (y t)) :=
    ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 t).continuous.tendsto y).comp h2
  have hc1 : ∀ r, Filter.Tendsto (fun n => (z n).1 r) Filter.atTop (nhds 0) := fun r => by
    have h3 := ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 r).continuous.tendsto (0 : H)).comp h1
    rw [map_zero] at h3
    exact h3
  have hsum : Filter.Tendsto (fun n => ∑ r ∈ (hfin t).toFinset, (z n).1 r) Filter.atTop (nhds 0) := by
    have h3 := tendsto_finsetSum (hfin t).toFinset (fun r _ => hc1 r)
    simpa using h3
  have heq : ∀ n, (z n).2 t = ∑ r ∈ (hfin t).toFinset, (z n).1 r := fun n => by
    rw [← hw2 n, ← hw1 n]
    exact coord_fin m M hdom hM (w n) t (hfin t)
  have hc2' : Filter.Tendsto (fun n => ∑ r ∈ (hfin t).toFinset, (z n).1 r) Filter.atTop
      (nhds (y t)) := (Filter.tendsto_congr heq).1 hc2
  exact tendsto_nhds_unique hc2' hsum

include hdom hM in
lemma bounded_of_card (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ s : Finset ℕ, (∀ a ∈ s, ∀ b ∈ s, m a = m b) → (s.card : ℝ) ≤ C ^ 2)
    (x : M.domain) : ‖M x‖ ≤ C * ‖(x : H)‖ := by
  classical
  have hsupp : (Function.support (fun i => (x : H) i)).Finite := by
    have h2 : (x : H) ∈ c00 := hdom ▸ x.2
    exact h2
  set S : Finset ℕ := hsupp.toFinset with hSdef
  have hS : ∀ i, i ∉ S → (x : H) i = 0 := by
    intro i hi
    by_contra h
    exact hi (by simpa [hSdef] using h)
  set T : Finset ℕ := S.image m with hTdef
  have hco : ∀ t, (M x : H) t = ∑ r ∈ S.filter (fun r => m r = t), (x : H) r := fun t => by
    rw [coord m M hdom hM x S hS t, Finset.sum_filter]
  have hT : ∀ t, t ∉ T → (M x : H) t = 0 := by
    intro t ht
    rw [hco]
    apply Finset.sum_eq_zero
    intro r hr
    exfalso
    apply ht
    rw [Finset.mem_filter] at hr
    rw [hTdef, Finset.mem_image]
    exact ⟨r, hr.1, hr.2⟩
  have hN : ‖M x‖ ^ 2 = ∑ t ∈ T, ‖(M x : H) t‖ ^ 2 := normsq_of_support _ T hT
  have hx2 : ‖(x : H)‖ ^ 2 = ∑ t ∈ T, ∑ r ∈ S.filter (fun r => m r = t), ‖(x : H) r‖ ^ 2 := by
    rw [normsq_of_support (x : H) S hS]
    exact (Finset.sum_fiberwise_of_maps_to (fun r hr => Finset.mem_image_of_mem m hr) _).symm
  have hterm : ∀ t, ‖(M x : H) t‖ ^ 2 ≤ C ^ 2 * ∑ r ∈ S.filter (fun r => m r = t), ‖(x : H) r‖ ^ 2 := by
    intro t
    rw [hco t]
    have hcard : ((S.filter (fun r => m r = t)).card : ℝ) ≤ C ^ 2 := by
      apply hb
      intro a ha b hb'
      rw [Finset.mem_filter] at ha hb'
      rw [ha.2, hb'.2]
    calc ‖∑ r ∈ S.filter (fun r => m r = t), (x : H) r‖ ^ 2
        ≤ (∑ r ∈ S.filter (fun r => m r = t), ‖(x : H) r‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (S.filter (fun r => m r = t)).card * ∑ r ∈ S.filter (fun r => m r = t), ‖(x : H) r‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ C ^ 2 * ∑ r ∈ S.filter (fun r => m r = t), ‖(x : H) r‖ ^ 2 := by
          gcongr
  have hfinal : ‖M x‖ ^ 2 ≤ (C * ‖(x : H)‖) ^ 2 := by
    rw [hN, mul_pow, hx2, Finset.mul_sum]
    exact Finset.sum_le_sum (fun t _ => hterm t)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hfinal

include hdom hM in
lemma card_of_bounded (C : ℝ)
    (hb : ∀ x : M.domain, ‖M x‖ ≤ C * ‖(x : H)‖)
    (s : Finset ℕ) (hs : ∀ a ∈ s, ∀ b ∈ s, m a = m b) : (s.card : ℝ) ≤ C ^ 2 := by
  rcases s.eq_empty_or_nonempty with h | ⟨r0, hr0⟩
  · subst h
    simp
    positivity
  · have hx0 := ones_mem_dom M hdom s
    have hLS := LS m M hdom hM s (m r0) (fun a ha => hs a ha r0 hr0)
      ⟨∑ a ∈ s, lp.single 2 a (1 : ℂ), hx0⟩ rfl
    have h1 := hb ⟨∑ a ∈ s, lp.single 2 a (1 : ℂ), hx0⟩
    rw [hLS, norm_smul, lp.norm_single (by norm_num)] at h1
    simp only [Complex.norm_natCast, norm_one, mul_one] at h1
    have h2 := norm_sum_ones s
    have hpos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨r0, hr0⟩
    have h3 : (s.card : ℝ) ^ 2 ≤ (C * ‖∑ a ∈ s, lp.single 2 a (1 : ℂ)‖) ^ 2 := by
      have : (0:ℝ) ≤ s.card := hpos.le
      exact pow_le_pow_left₀ this h1 2
    rw [mul_pow, h2] at h3
    nlinarith

end op

end mo289548

open mo289548 in
theorem OMA.solution : type_of% @OMA.S_mo_289548.main := by
  intro m M hdom hM
  refine ⟨⟨fun hc => finite_of_closable m M hdom hM hc, fun hf => closable_of_finite m M hdom hM hf⟩, ?_⟩
  intro C hC
  exact ⟨fun hb => card_of_bounded m M hdom hM C hb,
    fun hb x => bounded_of_card m M hdom hM C hC hb x⟩


