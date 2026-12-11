import OMAStatements.S_mo_433113
import Mathlib

-- Problem: mo-433113
-- Upstream: https://mathoverflow.net/questions/433113
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_433113

open Set Function Filter
open scoped Topology ContDiff Manifold

variable {E H P F N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

-- Approximate coordinates on a closed set subject to an open graph constraint.
lemma chart_approx {K : Set P} (hK : IsClosed K)
    {a : P → F} (ha : ∀ x ∈ K, ContinuousAt a x)
    {V : Set (P × F)} (hV : IsOpen V) (haV : ∀ x ∈ K, (x,a x) ∈ V) :
    ∃ g : C^∞⟮I, P; 𝓘(ℝ,F), F⟯,
      ∀ x ∈ K, ∃ r > 0, (∀ b ∈ Metric.ball (a x) r, (x,b) ∈ V) ∧
        g x ∈ Metric.ball (a x) r := by
  classical
  let T (x : P) : Set F :=
    {b | x ∈ K → ∃ r > 0, (∀ c ∈ Metric.ball (a x) r, (x,c) ∈ V) ∧
      b ∈ Metric.ball (a x) r}
  have hconv : ∀ x, Convex ℝ (T x) := by
    intro x b hb c hc s t hs ht hst hx

    obtain ⟨r, hr, hrV, hbr⟩ := hb hx
    obtain ⟨q, hq, hqV, hcq⟩ := hc hx
    by_cases h : r ≤ q
    · exact ⟨q,hq,hqV, convex_ball (a x) q (Metric.ball_subset_ball h hbr) hcq hs ht hst⟩
    · exact ⟨r,hr,hrV, convex_ball (a x) r hbr (Metric.ball_subset_ball (le_of_not_ge h) hcq) hs ht hst⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const I hconv (n := ⊤) (by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp (hV.mem_nhds (haV x hx))
      obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp hW
      have hnear : ∀ᶠ y in 𝓝 x, a y ∈ Metric.ball (a x) (r/2) :=
        (ha x hx) (Metric.ball_mem_nhds _ (by positivity))
      refine ⟨a x, ?_⟩
      filter_upwards [hU,hnear] with y hy hay
      intro _
      refine ⟨r/2, by positivity, ?_, ?_⟩
      · intro b hb
        apply hUW
        refine ⟨hy, hrW ?_⟩
        apply Metric.ball_subset_ball' (x := a y) (y := a x) _ hb
        have := Metric.mem_ball.mp hay
        linarith
      · simpa [Metric.mem_ball, dist_comm] using hay
    · refine ⟨0, ?_⟩
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      exact fun hyK => (hy hyK).elim)
  exact ⟨g, fun x hx => hg x hx⟩

-- A modification supported by one bump, preserving existing smoothness.
lemma modify {O : Set (P × N)} (hO : IsOpen O)
    (h : P → N) (hh : Continuous h) (hhO : ∀ x, (x,h x) ∈ O)
    (c : N) (b : P → ℝ) (hb : ContMDiff I 𝓘(ℝ,ℝ) ∞ b)
    (hb01 : ∀ x, b x ∈ Icc 0 1)
    (hchart : ∀ x ∈ tsupport b, h x ∈ (chartAt F c).source) :
    ∃ k : P → N, Continuous k ∧ (∀ x, (x,k x) ∈ O) ∧
      (∀ x ∉ tsupport b, k x = h x) ∧
      (∀ x, ContMDiffAt I 𝓘(ℝ,F) ∞ h x → ContMDiffAt I 𝓘(ℝ,F) ∞ k x) ∧
      (∀ x, b =ᶠ[𝓝 x] 1 → ContMDiffAt I 𝓘(ℝ,F) ∞ k x) := by
  classical
  let e := chartAt F c
  let K := tsupport b
  let a : P → F := fun x => e (h x)
  let V : Set (P × F) := {p | p.2 ∈ e.target ∧ (p.1,e.symm p.2) ∈ O}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hp' : p.2 ∈ e.target ∧ (p.1,e.symm p.2) ∈ O := hp
    have hcon : ContinuousAt (fun p : P × F => (p.1,e.symm p.2)) p :=
      continuous_fst.continuousAt.prodMk ((e.continuousAt_symm hp'.1).comp continuous_snd.continuousAt)
    exact inter_mem (continuous_snd.continuousAt (e.open_target.mem_nhds hp'.1))
      (hcon (hO.mem_nhds hp'.2))
  have ha : ∀ x ∈ K, ContinuousAt a x :=
    fun x hx => (e.continuousAt (hchart x hx)).comp hh.continuousAt
  have haV : ∀ x ∈ K, (x,a x) ∈ V := by
    intro x hx
    exact ⟨e.map_source (hchart x hx), by simpa [a, e.left_inv (hchart x hx)] using hhO x⟩
  obtain ⟨g,hg⟩ := chart_approx (I := I) isClosed_closure ha hV haV
  let v : P → F := fun x => (1 - b x) • a x + b x • g x
  have hv : ∀ x ∈ K, (x,v x) ∈ V := by
    intro x hx
    obtain ⟨r,hr,hrV,hgr⟩ := hg x hx
    apply hrV
    exact convex_ball (a x) r (Metric.mem_ball_self hr) hgr
      (sub_nonneg.mpr (hb01 x).2) (hb01 x).1 (sub_add_cancel _ _)
  let k : P → N := fun x => if x ∈ K then e.symm (v x) else h x
  have hkO : ∀ x, (x,k x) ∈ O := by
    intro x
    by_cases hx : x ∈ K
    · simpa only [k, if_pos hx] using (hv x hx).2
    · simpa only [k, if_neg hx] using hhO x
  have hkout : ∀ x ∉ K, k x = h x := fun x hx => if_neg hx
  have hbzero : ∀ x ∉ K, b x = 0 := by
    intro x hx
    by_contra hn
    exact hx (subset_closure (show x ∈ support b from hn))
  have hkout' : ∀ x ∉ K, k =ᶠ[𝓝 x] h := by
    intro x hx
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact hkout y hy
  have hkin : ∀ x ∈ K, k =ᶠ[𝓝 x] (fun y => e.symm (v y)) := by
    intro x hx
    have hsource : ∀ᶠ y in 𝓝 x, h y ∈ e.source :=
      hh.continuousAt (e.open_source.mem_nhds (hchart x hx))
    filter_upwards [hsource] with y hy
    by_cases hyK : y ∈ K
    · exact if_pos hyK
    · simp [k, hyK, v, hbzero y hyK, a, e.left_inv hy]
  have hvc : ∀ x ∈ K, ContinuousAt v x := by
    intro x hx
    exact ((continuous_const.sub hb.continuous).continuousAt.smul (ha x hx)).add
      (hb.continuous.continuousAt.smul g.contMDiff.continuous.continuousAt)
  have hkc : Continuous k := continuous_iff_continuousAt.mpr fun x => by
    by_cases hx : x ∈ K
    · exact ((e.continuousAt_symm (show v x ∈ e.target from (hv x hx).1)).comp (hvc x hx)).congr (hkin x hx).symm
    · exact hh.continuousAt.congr (hkout' x hx).symm
  have hesmooth : ∀ x ∈ K, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e (h x) :=
    fun x hx => contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (hchart x hx))
  have hessmooth : ∀ x ∈ K, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e.symm (v x) :=
    fun x hx => contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (hv x hx).1)
  refine ⟨k,hkc,hkO,hkout,?_,?_⟩
  · intro x hx
    by_cases hxK : x ∈ K
    · have hsa : ContMDiffAt I 𝓘(ℝ,F) ∞ a x := (hesmooth x hxK).comp x hx
      have hs1 : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun y => 1 - b y) x :=
        contMDiffAt_const.sub hb.contMDiffAt
      have hsv : ContMDiffAt I 𝓘(ℝ,F) ∞ v x :=
        (hs1.smul hsa).add (hb.contMDiffAt.smul g.contMDiff.contMDiffAt)
      exact ((hessmooth x hxK).comp x hsv).congr_of_eventuallyEq (hkin x hxK)
    · exact hx.congr_of_eventuallyEq (hkout' x hxK)
  · intro x hx
    have hxK : x ∈ K := subset_closure (show x ∈ support b from by
      have hx1 := hx.eq_of_nhds
      simp [hx1])
    have hvg : v =ᶠ[𝓝 x] g := by
      filter_upwards [hx] with y hy
      simp [v, show b y = 1 from hy]
    have hsv : ContMDiffAt I 𝓘(ℝ,F) ∞ v x :=
      g.contMDiff.contMDiffAt.congr_of_eventuallyEq hvg
    exact ((hessmooth x hxK).comp x hsv).congr_of_eventuallyEq (hkin x hxK)

end OMA.Aux_mo_433113

namespace OMA.Aux_mo_433113

open Set Function Filter
open scoped Topology ContDiff Manifold

variable {E H P F N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

-- Use the locally finite chart constraints at every stage, then take the
-- locally stationary limit of the successive modifications.
lemma smooth_on_closed (h : P → N) (hh : Continuous h)
    {S U : Set P} (hS : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ k : P → N, Continuous k ∧ (∀ x ∈ S, ContMDiffAt I 𝓘(ℝ,F) ∞ k x) ∧
      (∀ x ∉ U, k x = h x) := by
  classical
  let V (x : P) := U ∩ h ⁻¹' (chartAt F (h x)).source
  have hV : ∀ x ∈ S, V x ∈ 𝓝 x := fun x hx =>
    inter_mem (hU.mem_nhds (hSU hx))
      (hh.continuousAt ((chartAt F (h x)).open_source.mem_nhds (mem_chart_source F (h x))))
  obtain ⟨ι,B,hB⟩ := SmoothBumpCovering.exists_isSubordinate I hS hV
  let b (i : ι) : P → ℝ := B i
  let K (i : ι) := tsupport (b i)
  have hf : LocallyFinite K := B.locallyFinite.closure
  have hKn : ∀ i, (K i).Nonempty := by
    intro i
    refine ⟨B.c i, subset_closure ?_⟩
    change (B i) (B.c i) ≠ 0
    rw [(B i).eq_one]
    exact one_ne_zero
  let : Encodable ι := hf.encodable hKn
  have hsub : ∀ i, K i ⊆ V (B.c i) := hB
  let O : Set (P × N) := (⋃ i, K i ×ˢ (chartAt F (h (B.c i))).sourceᶜ)ᶜ
  have hO : IsOpen O := ( (hf.prod_right _).isClosed_iUnion fun i =>
    isClosed_closure.prod (chartAt F (h (B.c i))).open_source.isClosed_compl).isOpen_compl
  have hin : ∀ (p : P × N), p ∈ O ↔ ∀ i, p.1 ∈ K i → p.2 ∈ (chartAt F (h (B.c i))).source := by
    intro p
    simp only [O, mem_compl_iff, mem_iUnion, not_exists, mem_prod, not_and, not_not]
  have hhO : ∀ x, (x,h x) ∈ O := fun x => (hin (x,h x)).mpr fun i hi => (hsub i hi).2
  let X := {p : P → N // Continuous p ∧ ∀ x, (x,p x) ∈ O}
  have hstep (i : ι) (p : X) : ∃ q : X,
      (∀ x ∉ K i, q.val x = p.val x) ∧
      (∀ x, ContMDiffAt I 𝓘(ℝ,F) ∞ p.val x → ContMDiffAt I 𝓘(ℝ,F) ∞ q.val x) ∧
      (∀ x, b i =ᶠ[𝓝 x] 1 → ContMDiffAt I 𝓘(ℝ,F) ∞ q.val x) := by
    obtain ⟨q,hqc,hqO,hqout,hqsm,hqone⟩ :=
      modify (I := I) hO p.val p.property.1 p.property.2 (h (B.c i)) (b i)
        (B i).contMDiff (fun x => ⟨(B i).nonneg, (B i).le_one⟩)
        (fun x hx => (hin (x,p.val x)).mp (p.property.2 x) i hx)
    exact ⟨⟨q,hqc,hqO⟩,hqout,hqsm,hqone⟩
  choose upd hupd using hstep
  let seq : ℕ → X := Nat.rec ⟨h,hh,hhO⟩ (fun n p =>
    match Encodable.decode₂ ι n with
    | none => p
    | some i => upd i p)
  have hsuc (n : ℕ) : seq (n+1) =
      match Encodable.decode₂ ι n with
      | none => seq n
      | some i => upd i (seq n) := rfl
  let f : ℕ → P → N := fun n => (seq n).val
  have hchange : ∀ n x, f (n+1) x ≠ f n x →
      ∃ i, Encodable.encode i = n ∧ x ∈ K i := by
    intro n x hn
    unfold f at hn
    rw [hsuc] at hn
    cases hd : Encodable.decode₂ ι n with
    | none =>
      rw [hd] at hn
      exact (hn rfl).elim
    | some i =>
      rw [hd] at hn
      exact ⟨i, Encodable.decode₂_eq_some.mp hd, by_contra fun hx => hn ((hupd i (seq n)).1 x hx)⟩
  have hlf : LocallyFinite (fun n => {x | f (n+1) x ≠ f n x}) := by
    intro x
    obtain ⟨W,hW,hWfin⟩ := hf x
    refine ⟨W,hW,(hWfin.image Encodable.encode).subset ?_⟩
    rintro n ⟨y,hy,hyW⟩
    obtain ⟨i,hi,hiy⟩ := hchange n y hy
    exact ⟨i,⟨y,hiy,hyW⟩,hi⟩
  obtain ⟨k,hk⟩ := hlf.exists_forall_eventually_atTop_eventuallyEq
  have hsm (n : ℕ) (x : P) (hx : ContMDiffAt I 𝓘(ℝ,F) ∞ (f n) x) :
      ContMDiffAt I 𝓘(ℝ,F) ∞ (f (n+1)) x := by
    change ContMDiffAt I 𝓘(ℝ,F) ∞ (seq (n+1)).val x
    rw [hsuc]
    cases hd : Encodable.decode₂ ι n with
    | none => exact hx
    | some i => exact (hupd i (seq n)).2.1 x hx
  have hout : ∀ n x, x ∉ U → f n x = h x := by
    intro n
    induction n with
    | zero => exact fun x hx => rfl
    | succ n ih =>
      intro x hx
      by_contra hn
      have hne : f (n+1) x ≠ f n x := fun he => hn (he.trans (ih x hx))
      obtain ⟨i,_,hi⟩ := hchange n x hne
      exact hx (hsub i hi).1
  refine ⟨k,continuous_iff_continuousAt.mpr ?_,?_,?_⟩
  · intro x
    obtain ⟨n,hn⟩ := (hk x).exists
    exact (seq n).property.1.continuousAt.congr hn
  · intro x hx
    obtain ⟨i,hi⟩ := B.eventuallyEq_one' x hx
    let m := Encodable.encode i
    have hstart : ContMDiffAt I 𝓘(ℝ,F) ∞ (f (m+1)) x := by
      change ContMDiffAt I 𝓘(ℝ,F) ∞ (seq (m+1)).val x
      rw [hsuc, Encodable.decode₂_encode i]
      exact (hupd i (seq m)).2.2 x hi
    have hforall (n : ℕ) (hn : m+1 ≤ n) : ContMDiffAt I 𝓘(ℝ,F) ∞ (f n) x :=
      Nat.le_induction hstart (fun n _ hn => hsm n x hn) n hn
    have hev := (hk x).and (eventually_ge_atTop (m+1))
    obtain ⟨n,hn,hn'⟩ := hev.exists
    exact (hforall n hn').congr_of_eventuallyEq hn.symm
  · intro x hx
    obtain ⟨n,hn⟩ := (hk x).exists
    exact hn.eq_of_nhds.symm.trans (hout n x hx)

end OMA.Aux_mo_433113

open Set Function Filter
open scoped Topology ContDiff Manifold

theorem OMA.solution : type_of% @OMA.S_mo_433113.main := by
  intro E _ _ _ F _ _ _ M _ _ _ _ _ N _ _ _ _ _ f
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let J := (𝓘(ℝ,ℝ)).prod (𝓘(ℝ,E))
  let S : Set (ℝ × M) := {p | p.1 = 1}
  let U : Set (ℝ × M) := {p | p.1 ≠ 0}
  have hS : IsClosed S := isClosed_eq continuous_fst continuous_const
  have hU : IsOpen U := (isClosed_eq continuous_fst (continuous_const (y := (0 : ℝ)))).isOpen_compl
  have hSU : S ⊆ U := by
    intro p hp
    change p.1 = 1 at hp
    show p.1 ≠ 0
    rw [hp]
    exact one_ne_zero
  obtain ⟨k,hkc,hks,hk0⟩ :=
    OMA.Aux_mo_433113.smooth_on_closed (I := J) (F := F) (fun p : ℝ × M => f p.2)
      (f.continuous.comp continuous_snd) hS hU hSU
  have hslice : ContMDiff 𝓘(ℝ,E) J ∞ (fun x : M => ((1 : ℝ), x)) :=
    contMDiff_const.prodMk contMDiff_id
  have hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (fun x : M => k (1,x)) := by
    intro x
    exact (hks (1,x) rfl).comp x hslice.contMDiffAt
  let g : C(M,N) := ⟨fun x => k (1,x), hg.continuous⟩
  refine ⟨g,hg,⟨?_⟩⟩
  exact {
    toFun := fun p => k ((p.1 : ℝ),p.2)
    continuous_toFun := hkc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := fun x => hk0 (0,x) (by simp [U])
    map_one_left := fun x => rfl }
