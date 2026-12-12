import OMAStatements.S_mo_408770
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_408770

theorem x8_est {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (D : UnboundedOp H H) (M : H →L[ℂ] H) (V : Submodule ℂ H) (c b β : ℝ)
      (hc : 0 < c) (hbc : b + β < c)
      (hM_dom : ∀ u ∈ D.dom, M u ∈ D.dom)
      (hcoer : ∀ u : D.dom, c * ‖u.1 - M u.1‖ ≤
        ‖D.toLinearMap ⟨u.1 - M u.1, D.dom.sub_mem u.2 (hM_dom u.1 u.2)⟩‖)
      (hcomm : ∀ u : D.dom, ‖D.toLinearMap ⟨u.1 - M u.1, D.dom.sub_mem u.2 (hM_dom u.1 u.2)⟩ -
        (D.toLinearMap u - M (D.toLinearMap u))‖ ≤ β * ‖u.1‖)
      (hcon : ∀ v : H, ‖v - M v‖ ≤ ‖v‖)
      (hV_dom : V ≤ D.dom)
      (hVb : ∀ u : V, ‖D.toLinearMap ⟨u.1, hV_dom u.2⟩‖ ≤ b * ‖(u : H)‖) :
      ∀ u : V, ‖(u : H)‖ ≤ (c / (c - (b + β))) * ‖M u‖ := by
  intro u
  set ud : D.dom := ⟨u.1, hV_dom u.2⟩
  have h1 := hcoer ud
  have h2 := hcomm ud
  have h3 := hcon (D.toLinearMap ud)
  have h4 := hVb u
  set X := D.toLinearMap ⟨ud.1 - M ud.1, D.dom.sub_mem ud.2 (hM_dom ud.1 ud.2)⟩
  set Y := D.toLinearMap ud - M (D.toLinearMap ud)
  have h5 : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
    have := norm_sub_norm_le X Y; linarith
  have h6 : ‖(u : H)‖ ≤ ‖(u : H) - M u‖ + ‖M u‖ := by
    have := norm_sub_norm_le (u : H) (M u); linarith
  have hud : ud.1 = (u : H) := rfl
  rw [hud] at h1 h2
  have hcb : 0 < c - (b + β) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hcb]
  have h7 : c * ‖(u : H) - M u‖ ≤ (b + β) * ‖(u : H)‖ := by nlinarith
  nlinarith

theorem x8_part1 :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (D : UnboundedOp H H) (M : H →L[ℂ] H) (V : Submodule ℂ H) (c b β : ℝ),
      0 < c → 0 ≤ b → 0 ≤ β → b + β < c →
      (hM_dom : ∀ u ∈ D.dom, M u ∈ D.dom) →
      (∀ u : D.dom, c * ‖u.1 - M u.1‖ ≤
        ‖D.toLinearMap ⟨u.1 - M u.1, D.dom.sub_mem u.2 (hM_dom u.1 u.2)⟩‖) →
      (∀ u : D.dom, ‖D.toLinearMap ⟨u.1 - M u.1, D.dom.sub_mem u.2 (hM_dom u.1 u.2)⟩ -
        (D.toLinearMap u - M (D.toLinearMap u))‖ ≤ β * ‖u.1‖) →
      (∀ v : H, ‖v - M v‖ ≤ ‖v‖) →
      (hV_dom : V ≤ D.dom) →
      IsClosed (V : Set H) →
      (∀ u : V, ‖D.toLinearMap ⟨u.1, hV_dom u.2⟩‖ ≤ b * ‖(u : H)‖) →
      (∀ s : ℕ → V, (∃ R : ℝ, ∀ n, ‖(s n : H)‖ ≤ R) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => M (s (φ n)))) →
      (∀ u : V, ‖(u : H)‖ ≤ (c / (c - (b + β))) * ‖M u‖) ∧
      (∀ s : ℕ → V, (∃ R : ℝ, ∀ n, ‖(s n : H)‖ ≤ R) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (s ∘ φ)) ∧
      FiniteDimensional ℂ V) := by
  intro H _ _ _ D M V c b β hc hb hβ hbc hM_dom hcoer hcomm hcon hV_dom hVc hVb hcpt
  have hest := x8_est D M V c b β hc hbc hM_dom hcoer hcomm hcon hV_dom hVb
  set K := c / (c - (b + β)) with hK
  have hKpos : 0 < K := div_pos hc (by linarith)
  have hsub : ∀ s : ℕ → V, (∃ R : ℝ, ∀ n, ‖(s n : H)‖ ≤ R) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (s ∘ φ) := by
    intro s hs
    obtain ⟨φ, hφ, hC⟩ := hcpt s hs
    refine ⟨φ, hφ, ?_⟩
    rw [Metric.cauchySeq_iff] at hC ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hC (ε / K) (div_pos hε hKpos)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    have he := hest (s (φ m) - s (φ n))
    rw [Subtype.dist_eq, dist_eq_norm]
    rw [dist_eq_norm] at h
    simp only [Function.comp_apply, Submodule.coe_sub, map_sub] at he ⊢
    calc ‖(s (φ m) : H) - s (φ n)‖ ≤ K * ‖M (s (φ m)) - M (s (φ n))‖ := he
      _ < K * (ε / K) := by gcongr
      _ = ε := by field_simp
  refine ⟨hest, hsub, ?_⟩
  have : CompleteSpace V := hVc.completeSpace_coe
  apply FiniteDimensional.of_isCompact_closedBall₀ ℂ (r := 1) one_pos
  apply IsSeqCompact.isCompact
  intro x hx
  obtain ⟨φ, hφ, hC⟩ := hsub x ⟨1, fun n => by
    have := hx n
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨a, ?_, φ, hφ, ha⟩
  exact Metric.isClosed_closedBall.mem_of_tendsto ha (Filter.Eventually.of_forall fun n => hx _)

end OMA.S_mo_408770

namespace OMA.S_mo_408770

theorem x8_Dsub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : UnboundedOp H H) (x y : H) (hx : x ∈ D.dom) (hy : y ∈ D.dom) (h : x - y ∈ D.dom) :
    D.toLinearMap ⟨x - y, h⟩ = D.toLinearMap ⟨x, hx⟩ - D.toLinearMap ⟨y, hy⟩ := by
  rw [← map_sub]; rfl

theorem x8_Dadd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : UnboundedOp H H) (x y : H) (hx : x ∈ D.dom) (hy : y ∈ D.dom) (h : x + y ∈ D.dom) :
    D.toLinearMap ⟨x + y, h⟩ = D.toLinearMap ⟨x, hx⟩ + D.toLinearMap ⟨y, hy⟩ := by
  rw [← map_add]; rfl

theorem x8_Dsmul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : UnboundedOp H H) (a : ℂ) (x : H) (hx : x ∈ D.dom) (h : a • x ∈ D.dom) :
    D.toLinearMap ⟨a • x, h⟩ = a • D.toLinearMap ⟨x, hx⟩ := by
  rw [← map_smul]; rfl

theorem x8_part2 :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (D : UnboundedOp H H) (V : Submodule ℂ H) (b : ℝ),
      0 < b →
      (hV_dom : V ≤ D.dom) →
      FiniteDimensional ℂ V →
      (∀ u : V, D.toLinearMap ⟨u.1, hV_dom u.2⟩ ∈ V) →
      (∀ u : D.dom, u.1 ∈ Vᗮ → D.toLinearMap u ∈ Vᗮ) →
      (∀ u : D.dom, u.1 ∈ Vᗮ → b * ‖u.1‖ ≤ ‖D.toLinearMap u‖) →
      (∀ (u : ℕ → D.dom) (x y : H),
        Filter.Tendsto (fun n => (u n : H)) Filter.atTop (nhds x) →
        Filter.Tendsto (fun n => D.toLinearMap (u n)) Filter.atTop (nhds y) →
        ∃ hx : x ∈ D.dom, D.toLinearMap ⟨x, hx⟩ = y) →
      (rangeSubmodule D)ᗮ = kerSubmodule D →
      IsFredholm D ∧ fredholmIndex D = 0) := by
  intro H _ _ _ D V b hb hV_dom hVfd hDV hDVo hgap hclosed hrk
  have hP : ∀ x : H, V.starProjection x ∈ V := fun x => V.starProjection_apply_mem x
  have hPo : ∀ x : H, x - V.starProjection x ∈ Vᗮ := fun x => V.sub_starProjection_mem_orthogonal x
  have hker : kerSubmodule D ≤ V := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
    rw [LinearMap.mem_ker] at hu
    set v := V.starProjection u.1
    have hvd : v ∈ D.dom := hV_dom (hP u.1)
    have hwd : u.1 - v ∈ D.dom := D.dom.sub_mem u.2 hvd
    have hDw := x8_Dsub D u.1 v u.2 hvd hwd
    have hDvV : D.toLinearMap ⟨v, hvd⟩ ∈ V := hDV ⟨v, hP u.1⟩
    have hDwO := hDVo ⟨u.1 - v, hwd⟩ (hPo u.1)
    have hu' : D.toLinearMap ⟨u.1, u.2⟩ = 0 := hu
    have hDwV : D.toLinearMap ⟨u.1 - v, hwd⟩ ∈ V := by
      rw [hDw, hu', zero_sub]; exact V.neg_mem hDvV
    have h0 : D.toLinearMap ⟨u.1 - v, hwd⟩ = 0 := by
      have : D.toLinearMap ⟨u.1 - v, hwd⟩ ∈ V ⊓ Vᗮ := ⟨hDwV, hDwO⟩
      rw [Submodule.inf_orthogonal_eq_bot] at this
      exact (Submodule.mem_bot ℂ).mp this
    have hg := hgap ⟨u.1 - v, hwd⟩ (hPo u.1)
    rw [h0, norm_zero] at hg
    have hn : ‖u.1 - v‖ = 0 := le_antisymm (by
      by_contra hcon; push Not at hcon; nlinarith) (norm_nonneg _)
    rw [norm_eq_zero, sub_eq_zero] at hn
    show u.1 ∈ V
    rw [hn]; exact hP u.1
  have hfdker : FiniteDimensional ℂ (kerSubmodule D) := Submodule.finiteDimensional_of_le hker
  have hclosedR : IsClosed (rangeSubmodule D : Set H) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    rw [mem_closure_iff_seq_limit] at hy
    obtain ⟨x, hxS, hxy⟩ := hy
    have hxS' : ∀ n, ∃ u : D.dom, D.toLinearMap u = x n := fun n => LinearMap.mem_range.mp (hxS n)
    choose u hu using hxS'
    set P := V.starProjection
    let vd : ℕ → D.dom := fun n => ⟨P (u n).1, hV_dom (hP _)⟩
    let wd : ℕ → D.dom := fun n => ⟨(u n).1 - P (u n).1, D.dom.sub_mem (u n).2 (hV_dom (hP _))⟩
    have hDw : ∀ n, D.toLinearMap (wd n) = x n - D.toLinearMap (vd n) := by
      intro n
      rw [← hu n]
      exact x8_Dsub D _ _ (u n).2 _ _
    have hPx : ∀ n, P (x n) = D.toLinearMap (vd n) := by
      intro n
      have e1 : x n = D.toLinearMap (wd n) + D.toLinearMap (vd n) := by rw [hDw]; abel
      rw [e1, map_add, (Submodule.starProjection_apply_eq_zero_iff (K := V)).mpr (hDVo (wd n) (hPo _)),
        zero_add, Submodule.starProjection_eq_self_iff.mpr (hDV ⟨_, hP (u n).1⟩)]
    have hvlim : Filter.Tendsto (fun n => D.toLinearMap (vd n)) Filter.atTop (nhds (P y)) := by
      have := (P.continuous.tendsto y).comp hxy
      refine this.congr ?_
      intro n; exact hPx n
    have hwlim : Filter.Tendsto (fun n => D.toLinearMap (wd n)) Filter.atTop
        (nhds (y - P y)) := by
      have := hxy.sub hvlim
      refine this.congr ?_
      intro n; simp only [hDw]
    -- Cauchy for wd
    have hwC : CauchySeq (fun n => ((wd n : D.dom) : H)) := by
      have hc := hwlim.cauchySeq
      rw [Metric.cauchySeq_iff] at hc ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hc (b * ε) (mul_pos hb hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hN m hm n hn
      rw [dist_eq_norm] at h1 ⊢
      have hmem : (wd m).1 - (wd n).1 ∈ D.dom := D.dom.sub_mem (wd m).2 (wd n).2
      have hO : (wd m).1 - (wd n).1 ∈ Vᗮ := Vᗮ.sub_mem (hPo _) (hPo _)
      have hg := hgap ⟨_, hmem⟩ hO
      rw [x8_Dsub D _ _ (wd m).2 (wd n).2 hmem] at hg
      have : b * ‖(wd m).1 - (wd n).1‖ < b * ε := lt_of_le_of_lt hg h1
      exact lt_of_mul_lt_mul_left this hb.le
    obtain ⟨winf, hwinf⟩ := cauchySeq_tendsto_of_complete hwC
    obtain ⟨hwd, hDwinf⟩ := hclosed wd winf (y - P y) hwinf hwlim
    -- the V part
    let f : V →ₗ[ℂ] H := D.toLinearMap.comp (Submodule.inclusion hV_dom)
    have hDVc : IsClosed ((LinearMap.range f : Submodule ℂ H) : Set H) :=
      Submodule.closed_of_finiteDimensional _
    have hPy : P y ∈ LinearMap.range f := by
      refine hDVc.mem_of_tendsto hvlim (Filter.Eventually.of_forall fun n => ?_)
      exact ⟨⟨P (u n).1, hP _⟩, rfl⟩
    obtain ⟨v', hv'⟩ := LinearMap.mem_range.mp hPy
    show y ∈ LinearMap.range D.toLinearMap
    have hsum : v'.1 + winf ∈ D.dom := D.dom.add_mem (hV_dom v'.2) hwd
    refine ⟨⟨v'.1 + winf, hsum⟩, ?_⟩
    rw [x8_Dadd D _ _ (hV_dom v'.2) hwd hsum, hDwinf]
    have : D.toLinearMap ⟨v'.1, hV_dom v'.2⟩ = P y := hv'
    rw [this]; abel
  refine ⟨⟨hfdker, hclosedR, ?_⟩, ?_⟩
  · rw [hrk]; exact hfdker
  · unfold fredholmIndex; rw [hrk]; simp

end OMA.S_mo_408770

namespace OMA.S_mo_408770

theorem x8_fd_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {E : Submodule ℂ H} (N : Submodule ℂ E) (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (h : ∀ x ∈ N, (x : H) ∈ S) : FiniteDimensional ℂ N := by
  have hle : N.map E.subtype ≤ S := by
    rintro _ ⟨x, hx, rfl⟩; exact h x hx
  have := Submodule.finiteDimensional_of_le hle
  exact LinearEquiv.finiteDimensional
    (Submodule.equivMapOfInjective E.subtype Subtype.val_injective N).symm

theorem x8_memE {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : Grading H) (x : H) : x ∈ evenSubspace ι ↔ ι.toCLM x = x := by
  simp [evenSubspace, sub_eq_zero]

theorem x8_memO {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : Grading H) (x : H) : x ∈ oddSubspace ι ↔ ι.toCLM x = -x := by
  simp [oddSubspace, eq_neg_iff_add_eq_zero]

theorem x8_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : Grading H) (a z : H) (ha : ι.toCLM a = a) (hz : ι.toCLM z = -z) :
    inner ℂ a z = 0 := by
  have h := ι.isSymmetric a z
  rw [ha, hz, inner_neg_right] at h
  have : (2 : ℂ) * inner ℂ a z = 0 := by linear_combination h
  simpa using this

theorem x8_part3 :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (D : UnboundedOp H H) (ι : Grading H)
      (hι_dom : ∀ u ∈ D.dom, ι.toCLM u ∈ D.dom)
      (hanti : ∀ u : D.dom,
        D.toLinearMap ⟨ι.toCLM u.1, hι_dom u.1 u.2⟩ = -(ι.toCLM (D.toLinearMap u))),
      IsFredholm D →
      (rangeSubmodule D)ᗮ = kerSubmodule D →
      let Dp := chiralPlus D ι hι_dom hanti
      let Dm := chiralMinus D ι hι_dom hanti
      IsFredholm Dp ∧
      IsFredholm Dm ∧
      Module.finrank ℂ (rangeSubmodule Dp)ᗮ = Module.finrank ℂ (kerSubmodule Dm) ∧
      Module.finrank ℂ (rangeSubmodule Dm)ᗮ = Module.finrank ℂ (kerSubmodule Dp) ∧
      fredholmIndex Dm = -fredholmIndex Dp) := by
  intro H _ _ _ D ι hι_dom hanti hF hrk Dp Dm
  obtain ⟨hfk, hcl, _⟩ := hF
  have Danti : ∀ x (hx : x ∈ D.dom), D.toLinearMap ⟨ι.toCLM x, hι_dom x hx⟩ =
      -(ι.toCLM (D.toLinearMap ⟨x, hx⟩)) := fun x hx => hanti ⟨x, hx⟩
  have hιι : ∀ x, ι.toCLM (ι.toCLM x) = x := ι.sq_eq_id
  -- range descriptions
  have hranP : ∀ z : oddSubspace ι, z ∈ rangeSubmodule Dp ↔ (z : H) ∈ rangeSubmodule D := by
    intro z
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨⟨u.1.1, u.2⟩, rfl⟩
    · rintro ⟨u, hu⟩
      have hu' : D.toLinearMap ⟨u.1, u.2⟩ = z.1 := hu
      have hzO : ι.toCLM z.1 = -z.1 := (x8_memO ι z.1).mp z.2
      have h1 : u.1 + ι.toCLM u.1 ∈ D.dom := D.dom.add_mem u.2 (hι_dom _ u.2)
      have h2 : (1 / 2 : ℂ) • (u.1 + ι.toCLM u.1) ∈ D.dom := D.dom.smul_mem _ h1
      have hE : (1 / 2 : ℂ) • (u.1 + ι.toCLM u.1) ∈ evenSubspace ι := by
        rw [x8_memE, map_smul, map_add, hιι, add_comm]
      refine ⟨⟨⟨_, hE⟩, h2⟩, Subtype.ext ?_⟩
      show D.toLinearMap ⟨(1 / 2 : ℂ) • (u.1 + ι.toCLM u.1), h2⟩ = z.1
      rw [x8_Dsmul D _ _ h1 h2, x8_Dadd D _ _ u.2 (hι_dom _ u.2) h1, Danti u.1 u.2, hu', hzO]
      module
  have hranM : ∀ z : evenSubspace ι, z ∈ rangeSubmodule Dm ↔ (z : H) ∈ rangeSubmodule D := by
    intro z
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨⟨u.1.1, u.2⟩, rfl⟩
    · rintro ⟨u, hu⟩
      have hu' : D.toLinearMap ⟨u.1, u.2⟩ = z.1 := hu
      have hzE : ι.toCLM z.1 = z.1 := (x8_memE ι z.1).mp z.2
      have h1 : u.1 - ι.toCLM u.1 ∈ D.dom := D.dom.sub_mem u.2 (hι_dom _ u.2)
      have h2 : (1 / 2 : ℂ) • (u.1 - ι.toCLM u.1) ∈ D.dom := D.dom.smul_mem _ h1
      have hO : (1 / 2 : ℂ) • (u.1 - ι.toCLM u.1) ∈ oddSubspace ι := by
        rw [x8_memO, map_smul, map_sub, hιι]
        module
      refine ⟨⟨⟨_, hO⟩, h2⟩, Subtype.ext ?_⟩
      show D.toLinearMap ⟨(1 / 2 : ℂ) • (u.1 - ι.toCLM u.1), h2⟩ = z.1
      rw [x8_Dsmul D _ _ h1 h2, x8_Dsub D _ _ u.2 (hι_dom _ u.2) h1, Danti u.1 u.2, hu', hzE]
      module
  -- kernels inside ker D
  have hkP : ∀ x ∈ kerSubmodule Dp, ((x : evenSubspace ι) : H) ∈ kerSubmodule D := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    have hy' : D.toLinearMap ⟨y.1.1, y.2⟩ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hy)
    exact ⟨⟨y.1.1, y.2⟩, hy', rfl⟩
  have hkM : ∀ x ∈ kerSubmodule Dm, ((x : oddSubspace ι) : H) ∈ kerSubmodule D := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    have hy' : D.toLinearMap ⟨y.1.1, y.2⟩ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hy)
    exact ⟨⟨y.1.1, y.2⟩, hy', rfl⟩
  have hfkP : FiniteDimensional ℂ (kerSubmodule Dp) := x8_fd_sub _ _ hkP
  have hfkM : FiniteDimensional ℂ (kerSubmodule Dm) := x8_fd_sub _ _ hkM
  -- orthogonal complements
  have hperpP : (rangeSubmodule Dp)ᗮ = kerSubmodule Dm := by
    ext z
    constructor
    · intro hz
      have hzO : ι.toCLM z.1 = -z.1 := (x8_memO ι z.1).mp z.2
      have hzD : (z : H) ∈ (rangeSubmodule D)ᗮ := by
        rw [Submodule.mem_orthogonal]
        rintro _ ⟨u, rfl⟩
        set a := D.toLinearMap u
        have h1 : u.1 + ι.toCLM u.1 ∈ D.dom := D.dom.add_mem u.2 (hι_dom _ u.2)
        have h2 : (1 / 2 : ℂ) • (u.1 + ι.toCLM u.1) ∈ D.dom := D.dom.smul_mem _ h1
        have hE : (1 / 2 : ℂ) • (u.1 + ι.toCLM u.1) ∈ evenSubspace ι := by
          rw [x8_memE, map_smul, map_add, hιι, add_comm]
        have hmem : Dp.toLinearMap ⟨⟨_, hE⟩, h2⟩ ∈ rangeSubmodule Dp := ⟨_, rfl⟩
        have hin := hz _ hmem
        rw [Submodule.coe_inner] at hin
        have hval : ((Dp.toLinearMap ⟨⟨_, hE⟩, h2⟩ : oddSubspace ι) : H) =
            (1 / 2 : ℂ) • (a - ι.toCLM a) := by
          show D.toLinearMap ⟨(1 / 2 : ℂ) • (u.1 + ι.toCLM u.1), h2⟩ = _
          rw [x8_Dsmul D _ _ h1 h2, x8_Dadd D _ _ u.2 (hι_dom _ u.2) h1, Danti u.1 u.2, sub_eq_add_neg]
        rw [hval] at hin
        have he : ι.toCLM ((1 / 2 : ℂ) • (a + ι.toCLM a)) = (1 / 2 : ℂ) • (a + ι.toCLM a) := by
          rw [map_smul, map_add, hιι, add_comm]
        have ho := x8_orth ι _ _ he hzO
        have hsplit : a = (1 / 2 : ℂ) • (a - ι.toCLM a) + (1 / 2 : ℂ) • (a + ι.toCLM a) := by
          module
        rw [hsplit, inner_add_left, hin, ho, add_zero]
      rw [hrk] at hzD
      obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp hzD
      have hzdom : z.1 ∈ D.dom := by rw [← hwz]; exact w.2
      refine Submodule.mem_map.mpr ⟨⟨z, hzdom⟩, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      show D.toLinearMap ⟨z.1, hzdom⟩ = 0
      have : (⟨z.1, hzdom⟩ : D.dom) = w := Subtype.ext hwz.symm
      rw [this]; exact hw
    · intro hz
      have hzk := hkM z hz
      rw [← hrk] at hzk
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [Submodule.coe_inner]
      exact (Submodule.mem_orthogonal _ _).mp hzk _ ((hranP y).mp hy)
  have hperpM : (rangeSubmodule Dm)ᗮ = kerSubmodule Dp := by
    ext z
    constructor
    · intro hz
      have hzE : ι.toCLM z.1 = z.1 := (x8_memE ι z.1).mp z.2
      have hzD : (z : H) ∈ (rangeSubmodule D)ᗮ := by
        rw [Submodule.mem_orthogonal]
        rintro _ ⟨u, rfl⟩
        set a := D.toLinearMap u
        have h1 : u.1 - ι.toCLM u.1 ∈ D.dom := D.dom.sub_mem u.2 (hι_dom _ u.2)
        have h2 : (1 / 2 : ℂ) • (u.1 - ι.toCLM u.1) ∈ D.dom := D.dom.smul_mem _ h1
        have hO : (1 / 2 : ℂ) • (u.1 - ι.toCLM u.1) ∈ oddSubspace ι := by
          rw [x8_memO, map_smul, map_sub, hιι]
          module
        have hmem : Dm.toLinearMap ⟨⟨_, hO⟩, h2⟩ ∈ rangeSubmodule Dm := ⟨_, rfl⟩
        have hin := hz _ hmem
        rw [Submodule.coe_inner] at hin
        have hval : ((Dm.toLinearMap ⟨⟨_, hO⟩, h2⟩ : evenSubspace ι) : H) =
            (1 / 2 : ℂ) • (a + ι.toCLM a) := by
          show D.toLinearMap ⟨(1 / 2 : ℂ) • (u.1 - ι.toCLM u.1), h2⟩ = _
          rw [x8_Dsmul D _ _ h1 h2, x8_Dsub D _ _ u.2 (hι_dom _ u.2) h1, Danti u.1 u.2, sub_neg_eq_add]
        rw [hval] at hin
        have ho' : ι.toCLM ((1 / 2 : ℂ) • (a - ι.toCLM a)) = -((1 / 2 : ℂ) • (a - ι.toCLM a)) := by
          rw [map_smul, map_sub, hιι]
          module
        have ho2 : inner ℂ ((1 / 2 : ℂ) • (a - ι.toCLM a)) z.1 = 0 := by
          rw [← inner_conj_symm, x8_orth ι _ _ hzE ho', map_zero]
        have hsplit : a = (1 / 2 : ℂ) • (a + ι.toCLM a) + (1 / 2 : ℂ) • (a - ι.toCLM a) := by
          module
        rw [hsplit, inner_add_left, hin, ho2, add_zero]
      rw [hrk] at hzD
      obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp hzD
      have hzdom : z.1 ∈ D.dom := by rw [← hwz]; exact w.2
      refine Submodule.mem_map.mpr ⟨⟨z, hzdom⟩, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      show D.toLinearMap ⟨z.1, hzdom⟩ = 0
      have : (⟨z.1, hzdom⟩ : D.dom) = w := Subtype.ext hwz.symm
      rw [this]; exact hw
    · intro hz
      have hzk := hkP z hz
      rw [← hrk] at hzk
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [Submodule.coe_inner]
      exact (Submodule.mem_orthogonal _ _).mp hzk _ ((hranM y).mp hy)
  have hclP : IsClosed (rangeSubmodule Dp : Set (oddSubspace ι)) := by
    have : (rangeSubmodule Dp : Set (oddSubspace ι)) =
        Subtype.val ⁻¹' (rangeSubmodule D : Set H) := by
      ext z; exact hranP z
    rw [this]; exact hcl.preimage continuous_subtype_val
  have hclM : IsClosed (rangeSubmodule Dm : Set (evenSubspace ι)) := by
    have : (rangeSubmodule Dm : Set (evenSubspace ι)) =
        Subtype.val ⁻¹' (rangeSubmodule D : Set H) := by
      ext z; exact hranM z
    rw [this]; exact hcl.preimage continuous_subtype_val
  refine ⟨⟨hfkP, hclP, ?_⟩, ⟨hfkM, hclM, ?_⟩, by rw [hperpP], by rw [hperpM], ?_⟩
  · rw [hperpP]; exact hfkM
  · rw [hperpM]; exact hfkP
  · unfold fredholmIndex
    rw [hperpP, hperpM]
    ring

theorem x8_all : type_of% @OMA.S_mo_408770.main := ⟨x8_part1, x8_part2, x8_part3⟩

end OMA.S_mo_408770

theorem OMA.solution : type_of% @OMA.S_mo_408770.main := OMA.S_mo_408770.x8_all
