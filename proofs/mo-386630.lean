import OMAStatements.S_mo_386630

/-!
Lozio. In either half-plane the compact operator dominates the identity
in norm on the whole span of the modes. This both forces finite dimension
and makes every sufficiently accurate approximation injective on the span.
-/

open OMA.S_mo_386630 Set Module
open scoped ComplexConjugate ComplexInnerProductSpace

namespace Lozio

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D M : E →L[ℂ] E} {A : Set ℂ}

lemma mass_herm (h : Herm D) : Herm (mass D) := by
  intro x y
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪D x.fst,y.fst⟫ + ⟪-D x.snd,y.snd⟫ =
    ⟪x.fst,D y.fst⟫ + ⟪x.snd,-D y.snd⟫
  rw [inner_neg_left,inner_neg_right,h,h]

lemma mass_inj (h : Function.Injective D) : Function.Injective (mass D) := by
  intro x y he
  have h1 : D x.fst = D y.fst := congrArg WithLp.fst he
  have h2 : -D x.snd = -D y.snd := congrArg WithLp.snd he
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
    (Prod.ext (h h1) (h (neg_injective h2)))

lemma pot_herm (h : Herm M) : Herm (potential M) := by
  intro x y
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪M x.fst + M x.fst + M x.snd,y.fst⟫ +
      ⟪M x.fst + (M x.snd + M x.snd),y.snd⟫ =
    ⟪x.fst,M y.fst + M y.fst + M y.snd⟫ +
      ⟪x.snd,M y.fst + (M y.snd + M y.snd)⟫
  simp only [inner_add_left,inner_add_right,h _ _]
  ring

lemma pot_compact (h : IsCompactOperator M) : IsCompactOperator (potential M) := by
  let U := WithLp.fstL 2 ℂ E E
  let V := WithLp.sndL 2 ℂ E E
  have h1 := h.comp_clm U
  have h2 := h.comp_clm V
  have h3 := ((h1.add h1).add h2).clm_comp (ContinuousLinearMap.inl ℂ E E)
  have h4 := (h1.add (h2.add h2)).clm_comp (ContinuousLinearMap.inr ℂ E E)
  have h5 := (h3.add h4).clm_comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap
  convert h5 using 1 <;> try rfl
  funext x
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
  change (M (U x) + M (U x) + M (V x), M (U x) + (M (V x) + M (V x))) =
    (M (U x) + M (U x) + M (V x), (0:E)) + (0, M (U x) + (M (V x) + M (V x)))
  simp

def side (A : Set ℂ) := (∀ z ∈ A, 0 < z.im) ∨ (∀ z ∈ A, z.im < 0)

lemma cross (hd : Herm D) (hm : Herm M) (ha : side A)
    {z w : ℂ} {x y : Pair E} (hz : z ∈ A) (hw : w ∈ A)
    (hx : Mode D M z x) (hy : Mode D M w y) :
    ⟪x - potential M x,y⟫ = 0 := by
  have hn : conj z ≠ w := by
    intro e
    have hh := congrArg Complex.im e
    rw [Complex.conj_im] at hh
    rcases ha with h|h <;> linarith [h z hz,h w hw]
  have e : ⟪x - potential M x,y⟫ = ⟪x,y - potential M y⟫ := by
    rw [inner_sub_left,inner_sub_right,pot_herm hm]
  rw [hx.2,hy.2,inner_smul_left,inner_smul_right,mass_herm hd] at e
  have h0 := (mul_eq_zero.mp (show (conj z - w) * ⟪x,mass D y⟫ = 0 by
    rw [sub_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr hn)
  rw [hx.2,inner_smul_left,mass_herm hd,h0,mul_zero]

lemma neutral (hd : Herm D) (hm : Herm M) (ha : side A)
    (x : Pair E) (hx : x ∈ modes D M A) (y : Pair E) (hy : y ∈ modes D M A) :
    ⟪x - potential M x,y⟫ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,hz,hx⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w,hw,hy⟩ := hy
      exact cross hd hm ha hz hw hx hy
    | zero => simp
    | add a b _ _ h1 h2 => rw [inner_add_right,h1,h2,add_zero]
    | smul c a _ h => rw [inner_smul_right,h,mul_zero]
  | zero => simp
  | add a b _ _ h1 h2 =>
    rw [map_add,add_sub_add_comm,inner_add_left,h1,h2,add_zero]
  | smul c a _ h => rw [map_smul,← smul_sub,inner_smul_left,h,mul_zero]

lemma dominates (hd : Herm D) (hm : Herm M) (ha : side A)
    (x : Pair E) (hx : x ∈ modes D M A) : ‖x‖ ≤ ‖potential M x‖ := by
  have h := neutral hd hm ha x hx x hx
  rw [inner_sub_left] at h
  have hb := norm_inner_le_norm (𝕜 := ℂ) (potential M x) x
  rw [← sub_eq_zero.mp h,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hb
  nlinarith [norm_nonneg (potential M x)]

lemma finite_span (hd : Herm D) (hm : Herm M) (hc : IsCompactOperator M) (ha : side A) :
    FiniteDimensional ℂ ↥(modes D M A) := by
  by_contra hn
  obtain ⟨R,f,_,hf,hsep⟩ := exists_seq_norm_le_one_le_norm_sub hn
  obtain ⟨K,hK,hs⟩ := (pot_compact hc).image_closedBall_subset_compact R
  let g : ℕ → Pair E := fun n => potential M (f n)
  have hg (n : ℕ) : g n ∈ K :=
    hs ⟨f n,by rw [Metric.mem_closedBall,dist_zero_right];exact hf n,rfl⟩
  obtain ⟨a,_,s,hsm,hl⟩ := hK.tendsto_subseq hg
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq 1 one_pos
  have he := hN N le_rfl (N+1) (by omega)
  let x := f (s N)
  let y := f (s (N+1))
  have hxy := hsep (show s N ≠ s (N+1) from (hsm (by omega)).ne)
  have hb := dominates hd hm ha (x-y) (modes D M A |>.sub_mem x.property y.property)
  rw [map_sub] at hb
  rw [dist_eq_norm] at he
  exact he.not_ge (hxy.trans hb)

lemma estimate (hd : Herm D) (hm : Herm M) (ha : side A) (F : Pair E →L[ℂ] Pair E)
    (hf : FiniteDimensional ℂ ↥(LinearMap.range F.toLinearMap))
    (hF : ‖potential M - F‖ < 1) :
    finrank ℂ ↥(modes D M A) ≤ finrank ℂ ↥(LinearMap.range F.toLinearMap) := by
  let T := F.toLinearMap.rangeRestrict.comp (modes D M A).subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := T)
  intro x y he
  have he' : F x = F y := congrArg Subtype.val he
  let d : Pair E := x.val - y.val
  have hb := dominates hd hm ha d ((modes D M A).sub_mem x.property y.property)
  have h0 : F d = 0 := by unfold d;rw [map_sub,he',sub_self]
  by_contra hne
  have hp : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (Subtype.ext h)))
  have ht := (potential M - F).le_opNorm d
  rw [sub_apply,h0,sub_zero] at ht
  exact (mul_lt_mul_of_pos_right hF hp).not_ge (by simpa only [one_mul] using hb.trans ht)

lemma finite_side (hd : Herm D) (hm : Herm M) (inj : Function.Injective D)
    (hc : IsCompactOperator M) (ha : side A) :
    {z : ℂ | z ∈ A ∧ ∃ x, Mode D M z x}.Finite := by
  let Z := {z : ℂ | z ∈ A ∧ ∃ x, Mode D M z x}
  have hw (z : Z) := z.property.2
  choose x hx using hw
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective (mass D).toLinearMap
    (LinearMap.ker_eq_bot.mpr (mass_inj inj))
  let T : End ℂ (Pair E) := L.comp (LinearMap.id - (potential M).toLinearMap)
  have hs : LinearIndependent ℂ x := by
    apply T.eigenvectors_linearIndependent Z
    intro z
    refine ⟨End.mem_eigenspace_iff.mpr ?_,(hx z).1⟩
    change L (x z - potential M (x z)) = _
    rw [(hx z).2,map_smul]
    exact congrArg (fun v => (z:ℂ) • v) (DFunLike.congr_fun hL (x z))
  let y : Z → modes D M A := fun z =>
    ⟨x z,Submodule.subset_span ⟨z.val,z.property.1,hx z⟩⟩
  have hy : LinearIndependent ℂ y := LinearIndependent.of_comp (modes D M A).subtype hs
  have := finite_span hd hm hc ha
  exact hy.finite

end Lozio

open Lozio in
theorem OMA.solution : type_of% @OMA.S_mo_386630.main := by
  intro E _ _ _ D M hd hm inj hc
  have hp := finite_side hd hm inj hc (A := {z | 0 < z.im}) (Or.inl fun _ h => h)
  have hn := finite_side hd hm inj hc (A := {z | z.im < 0}) (Or.inr fun _ h => h)
  have h : {z : ℂ | z.im ≠ 0 ∧ ∃ x, Mode D M z x}.Finite := by
    apply (hp.union hn).subset
    rintro z ⟨hz,hx⟩
    rcases hz.lt_or_gt with he|he
    · exact Or.inr ⟨he,hx⟩
    · exact Or.inl ⟨he,hx⟩
  refine ⟨h,?_,fun A ha => ⟨finite_span hd hm hc ha,estimate hd hm ha⟩⟩
  let f : ℝ → ℂ := fun s => Complex.I * s
  have he (s : ℝ) : (f s).im = s := by simp [f]
  have hi : Function.Injective f := by
    intro s t e
    simpa only [he] using congrArg Complex.im e
  apply ((h.insert 0).preimage hi.injOn).subset
  intro s hs
  by_cases hz : s = 0
  · exact Or.inl (by simp [hz,f])
  · exact Or.inr ⟨by rw [he]; exact hz,hs⟩
