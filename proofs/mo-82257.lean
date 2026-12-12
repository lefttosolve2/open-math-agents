import OMAStatements.S_mo_82257

open MeasureTheory OMA.S_mo_82257
open scoped InnerProductSpace NNReal

noncomputable section
namespace OMA.P_mo_82257

lemma uniquePos {x y z : H} (h : position x y) (k : position x z) : y = z := by
  apply Lp.ext
  filter_upwards [h, k] with t a b using a.trans b.symm

lemma symmetricPos {x y u v : H} (h : position x y) (k : position u v) :
    ⟪y, u⟫_ℂ = ⟪x, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h, k] with t a b
  simp only [RCLike.inner_apply, a, b, map_mul, Complex.conj_ofReal]
  ring

def graphM (E : Submodule ℂ H) : Submodule ℂ (H × H) where
  carrier := restriction E
  zero_mem' := by
    refine ⟨E.zero_mem, ?_⟩
    change position 0 0
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t a
    simp
  add_mem' := by
    rintro x y ⟨hx, a⟩ ⟨hy, b⟩
    refine ⟨E.add_mem hx hy, ?_⟩
    change position (x.1 + y.1) (x.2 + y.2)
    filter_upwards [a, b, Lp.coeFn_add x.1 y.1, Lp.coeFn_add x.2 y.2] with t c d e f
    simp only [e, f, Pi.add_apply, c, d, mul_add]
  smul_mem' := by
    rintro r x ⟨hx, a⟩
    refine ⟨E.smul_mem r hx, ?_⟩
    change position (r • x.1) (r • x.2)
    filter_upwards [a, Lp.coeFn_smul r x.1, Lp.coeFn_smul r x.2] with t c e f
    simp only [e, f, Pi.smul_apply, smul_eq_mul, c]
    ring

lemma invariantOrbit (D : Submodule ℂ H) (hD : ∀ f ∈ D, ∀ p, ∃ g, PolyImage p f g) :
    ∀ f ∈ orbit D, ∃ g ∈ orbit D, position f g := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, p, hp⟩ := hx
    obtain ⟨g, hg⟩ := hD u hu (Polynomial.X * p)
    refine ⟨g, Submodule.subset_span ⟨u, hu, _, hg⟩, ?_⟩
    filter_upwards [hp, hg] with t a b
    simp [b, a, mul_assoc]
  | zero => exact ⟨0, (orbit D).zero_mem, (graphM (orbit D)).zero_mem.2⟩
  | add x y hx hy a b =>
    obtain ⟨u, hu, pu⟩ := a
    obtain ⟨v, hv, pv⟩ := b
    exact ⟨_, (orbit D).add_mem hu hv,
      ((graphM (orbit D)).add_mem (show (x,u) ∈ graphM (orbit D) from ⟨hx,pu⟩)
        (show (y,v) ∈ graphM (orbit D) from ⟨hy,pv⟩)).2⟩
  | smul r x hx a =>
    obtain ⟨u, hu, pu⟩ := a
    exact ⟨_, (orbit D).smul_mem r hu,
      ((graphM (orbit D)).smul_mem r (show (x,u) ∈ graphM (orbit D) from ⟨hx,pu⟩)).2⟩

lemma adjClosed (E : Submodule ℂ H) : IsClosed (adjGraph E) := by
  have h := E.isClosed_topologicalClosure
  have he : adjGraph E =
      (Prod.fst ⁻¹' (E.topologicalClosure : Set H)) ∩
      ((Prod.snd ⁻¹' (E.topologicalClosure : Set H)) ∩
      ⋂ w ∈ restriction E, {z : H × H | ⟪w.2,z.1⟫_ℂ = ⟪w.1,z.2⟫_ℂ}) := by
    ext z
    simp only [adjGraph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, SetLike.mem_coe]
  rw [he]
  exact (h.preimage continuous_fst).inter ((h.preimage continuous_snd).inter
    (isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)))

variable (E : Submodule ℂ H) (hi : ∀ f ∈ E, ∃ g ∈ E, position f g)

include hi in
lemma closedSelf (hc : IsClosed (E : Set H)) : restriction E = adjGraph E := by
  have hl := E.topologicalClosure_minimal (le_refl E) hc
  ext z
  constructor
  · rintro ⟨hx, hp⟩
    obtain ⟨y, hy, py⟩ := hi _ hx
    rw [← uniquePos hp py] at hy
    exact ⟨E.le_topologicalClosure hx, E.le_topologicalClosure hy,
      fun _ hw => symmetricPos hw.2 hp⟩
  · rintro ⟨hx, hy, ha⟩
    obtain ⟨y, h, p⟩ := hi _ (hl hx)
    obtain ⟨v, _, pv⟩ := hi _ (E.sub_mem h (hl hy))
    have hh := ha (y - z.2,v) ⟨E.sub_mem h (hl hy),pv⟩
    have he : y = z.2 := by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [inner_sub_right, ← symmetricPos pv p]
      exact sub_eq_zero.mpr hh
    exact ⟨hl hx, he ▸ p⟩

/- On a closed invariant graph the shift (x,Mx) ↦ (Mx,M²x) has closed graph.
Symmetry then converts its graph norm estimate to an ordinary norm estimate. -/
include hi in
lemma domainClosed (hc : IsClosed (graphM E : Set (H × H))) : IsClosed (E : Set H) := by
  let G := graphM E
  let _ : IsClosed (G : Set (H × H)) := hc
  let _ : CompleteSpace G := IsClosed.completeSpace_coe
  have step : ∀ x : G, ∃ y : G, y.val.1 = x.val.2 := by
    intro x
    obtain ⟨u, hu, pu⟩ := hi _ x.property.1
    rw [← uniquePos x.property.2 pu] at hu
    obtain ⟨v, _, pv⟩ := hi _ hu
    exact ⟨⟨(_,v),hu,pv⟩,rfl⟩
  choose s hs using step
  have inj : ∀ a b : G, a.val.1 = b.val.1 → a = b := by
    intro a b hab
    have pa : position a.val.1 a.val.2 := a.property.2
    rw [hab] at pa
    exact Subtype.ext (Prod.ext hab (uniquePos pa b.property.2))
  let T : G →ₗ[ℂ] G := {
    toFun := s
    map_add' := by
      intro x y
      apply inj
      rw [hs]
      change x.val.2 + y.val.2 = (s x).val.1 + (s y).val.1
      rw [hs, hs]
    map_smul' := by
      intro r x
      apply inj
      rw [hs]
      change r • x.val.2 = r • (s x).val.1
      rw [hs] }
  have tc : IsClosed (T.graph : Set (G × G)) := by
    have he : (T.graph : Set (G × G)) = {z : G × G | z.2.val.1 = z.1.val.2} := by
      ext z
      change z ∈ T.graph ↔ z.2.val.1 = z.1.val.2
      rw [LinearMap.mem_graph_iff]
      exact ⟨fun e => e.symm ▸ hs z.1, fun e => inj _ _ (e.trans (hs z.1).symm)⟩
    rw [he]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  let A : G →L[ℂ] G := ⟨T, T.continuous_of_isClosed_graph tc⟩
  let P : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL
  have hb : AntilipschitzWith (‖A‖₊ + 1) P := by
    apply P.antilipschitz_of_bound
    intro x
    have py : position x.val.2 (A x).val.2 := by
      rw [← hs x]
      exact (s x).property.2
    have hy : ‖x.val.2‖ ^ 2 ≤ ‖x.val.1‖ * ‖(A x).val.2‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) x.val.1 (A x).val.2
      rw [← symmetricPos x.property.2 py, inner_self_eq_norm_sq_to_K, norm_pow,
        RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at h
      exact h
    have hz : ‖(A x).val.2‖ ≤ ‖A‖ * ‖x‖ :=
      le_trans (show ‖(A x).val.2‖ ≤ ‖A x‖ from le_max_right _ _) (A.le_opNorm x)
    have hh : ‖x‖ = max ‖x.val.1‖ ‖x.val.2‖ := rfl
    change ‖x‖ ≤ ((↑(‖A‖₊ + 1) : ℝ)) * ‖x.val.1‖
    simp only [NNReal.coe_add, NNReal.coe_one, coe_nnnorm]
    rcases le_total ‖x.val.2‖ ‖x.val.1‖ with h | h
    · rw [hh, max_eq_left h]
      nlinarith [mul_nonneg (norm_nonneg A) (norm_nonneg x.val.1)]
    · rw [hh, max_eq_right h] at hz ⊢
      by_contra! bad
      have hpos : 0 < ‖x.val.2‖ := lt_of_le_of_lt (by positivity) bad
      nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg x.val.1),
        mul_lt_mul_of_pos_right bad hpos, mul_nonneg (norm_nonneg x.val.1) (norm_nonneg x.val.2)]
  have he : Set.range P = (E : Set H) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property.1
    · intro hx
      obtain ⟨v, _, pv⟩ := hi _ hx
      exact ⟨⟨(x,v),hx,pv⟩,rfl⟩
  rw [← he]
  exact hb.isClosed_range P.uniformContinuous

lemma moment (u f g : H) (p : Polynomial ℂ) (hp : PolyImage p f g) :
    ⟪u,g⟫_ℂ = ∫ t : ℝ, (p.eval (t : ℂ) * f t) * star (u t) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp] with t h
  rw [RCLike.inner_apply, h]
  rfl

end OMA.P_mo_82257

open OMA.P_mo_82257

theorem OMA.solution : type_of% @OMA.S_mo_82257.main := by
  intro D hD
  have hi := invariantOrbit D hD
  refine ⟨hi, ?_, not_congr ⟨?_, closedSelf _ hi⟩⟩
  · let S := (orbit D).topologicalClosure
    let _ : IsClosed (S : Set H) := (orbit D).isClosed_topologicalClosure
    let _ : CompleteSpace S := IsClosed.completeSpace_coe
    constructor
    · intro h
      obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show Sᗮ ≠ ⊥ from fun e => h (Submodule.orthogonal_eq_bot_iff.mp e))
      refine ⟨u,hn,?_⟩
      intro f hf p
      obtain ⟨g,hg⟩ := hD f hf p
      rw [← moment u f g p hg]
      exact (S.mem_orthogonal' u).mp hu g ((orbit D).le_topologicalClosure
        (Submodule.subset_span ⟨f,hf,p,hg⟩))
    · rintro ⟨u,hn,hm⟩ ht
      have hh : (orbit D : Set H) ⊆ {v : H | ⟪u,v⟫_ℂ = 0} := by
        intro v hv
        change ⟪u,v⟫_ℂ = 0
        change v ∈ Submodule.span ℂ {g | ∃ f ∈ D, ∃ p, PolyImage p f g} at hv
        induction hv using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨f,hf,p,hp⟩ := hg
          exact (moment u f g p hp).trans (hm f hf p)
        | zero => exact inner_zero_right _
        | add x y _ _ a b => rw [inner_add_right, a, b, add_zero]
        | smul r x _ a => rw [inner_smul_right, a, mul_zero]
      have hu : u ∈ (orbit D).topologicalClosure := by rw [ht]; trivial
      exact hn ((inner_self_eq_zero (𝕜 := ℂ)).mp
        (closure_minimal hh (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hu))
  · intro he
    apply domainClosed _ hi
    change IsClosed (restriction (orbit D))
    rw [he]
    exact adjClosed _
