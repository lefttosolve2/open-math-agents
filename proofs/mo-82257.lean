import OMAStatements.S_mo_82257

open OMA.S_mo_82257 MeasureTheory
open scoped InnerProductSpace

namespace OMA.P_mo_82257

def graphSpace (E : Submodule ℂ H) : Submodule ℂ (H × H) where
  carrier := restriction E
  zero_mem' := by
    refine ⟨E.zero_mem, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht
    simp [ht]
  add_mem' := by
    rintro ⟨f, g⟩ ⟨u, v⟩ ⟨hf, hg⟩ ⟨hu, hv⟩
    refine ⟨E.add_mem hf hu, ?_⟩
    filter_upwards [hg, hv, Lp.coeFn_add f u, Lp.coeFn_add g v] with t ht hs ha hb
    change (g + v) t = (t : ℂ) * (f + u) t
    rw [hb, ha]
    simp only [Pi.add_apply, ht, hs, mul_add]
  smul_mem' := by
    rintro c ⟨f, g⟩ ⟨hf, hg⟩
    refine ⟨E.smul_mem c hf, ?_⟩
    filter_upwards [hg, Lp.coeFn_smul c f, Lp.coeFn_smul c g] with t ht ha hb
    change (c • g) t = (t : ℂ) * (c • f) t
    rw [hb, ha]
    simp only [Pi.smul_apply, smul_eq_mul, ht]
    ring

theorem uniquePosition {f g v : H} (hg : position f g) (hv : position f v) : g = v := by
  apply Lp.ext
  filter_upwards [hg, hv] with t ht hs
  exact ht.trans hs.symm

theorem invariant (D : Submodule ℂ H)
    (hD : ∀ f ∈ D, ∀ p, ∃ g, PolyImage p f g) :
    ∀ f ∈ orbit D, ∃ g ∈ orbit D, position f g := by
  intro f hf
  refine Submodule.span_induction (fun x hx => ?_) ?_ ?_ ?_ hf
  · obtain ⟨u, hu, p, hp⟩ := hx
    obtain ⟨y, hy⟩ := hD u hu (Polynomial.X * p)
    refine ⟨y, Submodule.subset_span ⟨u, hu, _, hy⟩, ?_⟩
    filter_upwards [hp, hy] with t ht hs
    rw [hs, ht, Polynomial.eval_mul, Polynomial.eval_X, mul_assoc]
  · exact ⟨0, (orbit D).zero_mem, ((graphSpace (orbit D)).zero_mem).2⟩
  · rintro x y hx hy ⟨u, hu, hxu⟩ ⟨v, hv, hyv⟩
    have h := (graphSpace (orbit D)).add_mem
      (show (x, u) ∈ graphSpace (orbit D) from ⟨hx, hxu⟩)
      (show (y, v) ∈ graphSpace (orbit D) from ⟨hy, hyv⟩)
    exact ⟨u + v, (orbit D).add_mem hu hv, h.2⟩
  · rintro c x hx ⟨y, hy, hxy⟩
    have h := (graphSpace (orbit D)).smul_mem c
      (show (x, y) ∈ graphSpace (orbit D) from ⟨hx, hxy⟩)
    exact ⟨c • y, (orbit D).smul_mem c hy, h.2⟩

theorem symmetric {f g u v : H} (hg : position f g) (hv : position u v) :
    ⟪g, u⟫_ℂ = ⟪f, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg, hv] with t ht hs
  rw [RCLike.inner_apply, RCLike.inner_apply, ht, hs, map_mul, Complex.conj_ofReal]
  ring

theorem proper (D : Submodule ℂ H)
    (hD : ∀ f ∈ D, ∀ p, ∃ g, PolyImage p f g) :
    (orbit D).topologicalClosure ≠ ⊤ ↔
      ∃ u : H, u ≠ 0 ∧ ∀ f ∈ D, ∀ p : Polynomial ℂ,
        (∫ t : ℝ, (p.eval (t : ℂ) * f t) * star (u t)) = 0 := by
  have convertInner (u f g : H) (p : Polynomial ℂ) (h : PolyImage p f g) :
      ⟪u, g⟫_ℂ = ∫ t : ℝ, (p.eval (t : ℂ) * f t) * star (u t) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h] with t ht
    rw [RCLike.inner_apply, ht]
    rfl
  have equiv :
      (orbit D).topologicalClosure = ⊤ ↔ (orbit D)ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure, Submodule.orthogonal_eq_bot_iff]
  rw [show ((orbit D).topologicalClosure ≠ ⊤) ↔ ((orbit D)ᗮ ≠ ⊥) from not_congr equiv]
  constructor
  · intro h
    obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    refine ⟨u, hne, fun f hf p => ?_⟩
    obtain ⟨g, hg⟩ := hD f hf p
    rw [← convertInner u f g p hg]
    exact (Submodule.mem_orthogonal' _ _).mp hu g (Submodule.subset_span ⟨f, hf, p, hg⟩)
  · rintro ⟨u, hne, hu⟩ he
    apply hne
    apply (Submodule.eq_bot_iff _).mp he
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hs : orbit D ≤ (ℂ ∙ u)ᗮ := by
      unfold orbit
      apply Submodule.span_le.mpr
      rintro y ⟨f, hf, p, hp⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        ((convertInner u f y p hp).trans (hu f hf p))
    exact fun g hg => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hs hg)

theorem closedDomain (E : Submodule ℂ H)
    (total : ∀ f ∈ E, ∃ g ∈ E, position f g)
    (hc : IsClosed (restriction E)) : IsClosed (E : Set H) := by
  classical
  let G := graphSpace E
  letI : CompleteSpace G := hc.completeSpace_coe
  have out (x : G) : x.val.2 ∈ E := by
    obtain ⟨y, hy, hp⟩ := total x.val.1 x.prop.1
    convert hy using 1
    exact uniquePosition x.prop.2 hp
  let T : G →ₗ[ℂ] H :=
    { toFun := fun x => (total x.val.2 (out x)).choose
      map_add' := fun x y => by
        have h := (graphSpace E).add_mem
          (show (x.val.2, (total x.val.2 (out x)).choose) ∈ graphSpace E from
            ⟨out x, (total x.val.2 (out x)).choose_spec.2⟩)
          (show (y.val.2, (total y.val.2 (out y)).choose) ∈ graphSpace E from
            ⟨out y, (total y.val.2 (out y)).choose_spec.2⟩)
        exact uniquePosition (total (x + y).val.2 (out (x + y))).choose_spec.2 h.2
      map_smul' := fun c x => by
        have h := (graphSpace E).smul_mem c
          (show (x.val.2, (total x.val.2 (out x)).choose) ∈ graphSpace E from
            ⟨out x, (total x.val.2 (out x)).choose_spec.2⟩)
        exact uniquePosition (total (c • x).val.2 (out (c • x))).choose_spec.2 h.2 }
  have posT (x : G) : position x.val.2 (T x) := (total _ (out x)).choose_spec.2
  have hcT : IsClosed (T.graph : Set (G × H)) := by
    convert hc.preimage ((continuous_subtype_val.comp continuous_fst).snd.prodMk continuous_snd) using 1
    ext z
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
    change z.2 = T z.1 ↔ z.1.val.2 ∈ E ∧ position z.1.val.2 z.2
    exact ⟨fun h => ⟨out z.1, h ▸ posT z.1⟩, fun h => uniquePosition h.2 (posT z.1)⟩
  let S : G →L[ℂ] H := ⟨T, T.continuous_of_isClosed_graph hcT⟩
  have bound (x : G) : ‖x‖ ≤ (↑(max 1 ‖S‖₊) : ℝ) * ‖x.val.1‖ := by
    have hb := S.le_opNorm x
    change ‖T x‖ ≤ ‖S‖ * max ‖x.val.1‖ ‖x.val.2‖ at hb
    have hi := norm_inner_le_norm (𝕜 := ℂ) x.val.1 (T x)
    rw [← symmetric x.prop.2 (posT x), inner_self_eq_norm_sq_to_K] at hi
    simp only [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hi
    push_cast
    change max ‖x.val.1‖ ‖x.val.2‖ ≤ max 1 ‖S‖ * ‖x.val.1‖
    by_cases h : ‖x.val.2‖ ≤ ‖x.val.1‖
    · rw [max_eq_left h]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..)
    · have hl := le_of_not_ge h
      rw [max_eq_right hl] at hb ⊢
      have hp : 0 < ‖x.val.2‖ := lt_of_le_of_lt (norm_nonneg _) (lt_of_not_ge h)
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 ‖S‖) (norm_nonneg _))
      refine le_of_mul_le_mul_right ?_ hp
      rw [pow_two] at hi
      calc
        ‖x.val.2‖ * ‖x.val.2‖ ≤ ‖x.val.1‖ * ‖T x‖ := hi
        _ ≤ (‖S‖ * ‖x.val.1‖) * ‖x.val.2‖ := by
          rw [mul_comm ‖S‖, mul_assoc]
          exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  let F : G → H := fun x => x.val.1
  have hF : AntilipschitzWith (max 1 ‖S‖₊) F := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    change ‖x - y‖ ≤ (↑(max 1 ‖S‖₊) : ℝ) * ‖x.val.1 - y.val.1‖
    exact bound (x - y)
  convert hF.isClosed_range (uniformContinuous_fst.comp uniformContinuous_subtype_val) using 1
  ext x
  exact ⟨fun hx => by
    obtain ⟨y, _, hy⟩ := total x hx
    exact ⟨⟨(x, y), hx, hy⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.prop.1⟩

theorem graphCriterion (E : Submodule ℂ H)
    (total : ∀ f ∈ E, ∃ g ∈ E, position f g) :
    restriction E ≠ adjGraph E ↔ ¬ IsClosed (E : Set H) := by
  have hc : IsClosed (adjGraph E) := by
    have hset : adjGraph E = ((Prod.fst ⁻¹' (E.topologicalClosure : Set H) ∩
        Prod.snd ⁻¹' (E.topologicalClosure : Set H)) ∩
        ⋂ w : restriction E, {z : H × H | ⟪w.val.2, z.1⟫_ℂ = ⟪w.val.1, z.2⟫_ℂ}) := by
      ext z
      simp only [adjGraph, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
      exact ⟨fun ⟨h₁, h₂, h⟩ => ⟨⟨h₁, h₂⟩, fun w => h w w.prop⟩,
        fun ⟨⟨h₁, h₂⟩, h⟩ => ⟨h₁, h₂, fun w hw => h ⟨w, hw⟩⟩⟩
    rw [hset]
    exact ((E.isClosed_topologicalClosure.preimage continuous_fst).inter
      (E.isClosed_topologicalClosure.preimage continuous_snd)).inter
      (isClosed_iInter fun w => isClosed_eq (continuous_const.inner continuous_fst)
        (continuous_const.inner continuous_snd))
  constructor
  · intro hn he
    apply hn
    ext z
    constructor
    · intro hz
      obtain ⟨v, hv, hp⟩ := total z.1 hz.1
      have heq := uniquePosition hz.2 hp
      exact ⟨E.le_topologicalClosure hz.1, E.le_topologicalClosure (heq.symm ▸ hv),
        fun w hw => symmetric hw.2 hz.2⟩
    · intro hz
      have hE := he.submodule_topologicalClosure_eq
      obtain ⟨v, hv, hp⟩ := total z.1 (hE ▸ hz.1)
      have hd : z.2 - v ∈ E := E.sub_mem (hE ▸ hz.2.1) hv
      obtain ⟨w, _, hw⟩ := total _ hd
      have ha := hz.2.2 (z.2 - v, w) ⟨hd, hw⟩
      have hs := symmetric hw hp
      change ⟪w, z.1⟫_ℂ = ⟪z.2 - v, z.2⟫_ℂ at ha
      have hnz : ⟪z.2 - v, z.2 - v⟫_ℂ = 0 := by
        rw [inner_sub_right, ← ha, hs, sub_self]
      have heq := sub_eq_zero.mp (inner_self_eq_zero.mp hnz)
      exact ⟨hE ▸ hz.1, heq.symm ▸ hp⟩
  · intro hn he
    exact hn (closedDomain E total (he.symm ▸ hc))

end OMA.P_mo_82257

theorem OMA.solution : type_of% @OMA.S_mo_82257.main := by
  intro D hD
  exact ⟨OMA.P_mo_82257.invariant D hD, OMA.P_mo_82257.proper D hD,
    OMA.P_mo_82257.graphCriterion _ (OMA.P_mo_82257.invariant D hD)⟩
