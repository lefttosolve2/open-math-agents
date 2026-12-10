/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @Aryan-Poonacha (upstream commit a13a578c996768836bf27621a20de0a851e68334).
Proof from @bufoproover (PR #196944, commit 5fb36c652214cc80a0743f437a601ca52ddb0055).
Source: https://github.com/bufoproover/open-math-agents/blob/5fb36c652214cc80a0743f437a601ca52ddb0055/proofs/mo-227490.lean
Changes: transported the counterexample to the weak operator type with the induced strong topology.
-/

import OMAStatements.S_mo_227490
import Mathlib.MeasureTheory.MeasurableSpace.Card

namespace OMA.Mo227490
open Set Cardinal TopologicalSpace Filter Function
open scoped ENNReal BigOperators Topology
universe u v

abbrev K := ULift.{u} ℝ

instance instStarK : Star K.{u} := ⟨id⟩
instance instStarRingK : StarRing K.{u} where
  star_involutive _ := rfl
  star_mul _ _ := mul_comm _ _
  star_add _ _ := rfl

noncomputable instance instNormedFieldK : NormedField K.{u} where
  dist_eq x y := NormedField.dist_eq x.down y.down
  norm_mul a b := NormedField.norm_mul a.down b.down

noncomputable instance instDenselyNormedFieldK : DenselyNormedField K.{u} where
  lt_norm_lt x y hx hy := by
    obtain ⟨z, hz⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) x y hx hy
    exact ⟨ULift.up z, hz⟩

noncomputable instance instRCLikeK : RCLike K.{u} where
  re := AddEquiv.ulift.toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax z := ULift.down_injective (by change z.down + 0 * 0 = z.down; ring)
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax z w := by change z.down * w.down = z.down * w.down - 0 * 0; ring
  mul_im_ax _ _ := by simp
  conj_re_ax _ := rfl
  conj_im_ax _ := by simp
  conj_I_ax := ULift.down_injective (neg_zero.symm)
  norm_sq_eq_def_ax z := by
    change ‖z.down‖ ^ 2 = z.down * z.down + 0 * 0
    rw [Real.norm_eq_abs, sq_abs]
    ring
  mul_im_I_ax _ := by simp
  le_iff_re_im {z w} := by change z.down ≤ w.down ↔ z.down ≤ w.down ∧ (0 : ℝ) = 0; simp
  toDecidableEq := Classical.decEq _

noncomputable instance instInnerK (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : InnerProductSpace K.{u} E where
  norm_smul_le c x := norm_smul_le c.down x
  inner x y := ULift.up (inner ℝ x y)
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) x
  conj_inner_symm x y := congrArg ULift.up (real_inner_comm x y)
  add_left x y z := congrArg ULift.up (inner_add_left x y z)
  smul_left x y c := congrArg ULift.up (by
    change inner ℝ (c.down • x) y = c.down * inner ℝ x y
    exact real_inner_smul_left _ _ _)

abbrev C := ℕ → Bool
abbrev J := ULift.{v} C × ℕ
abbrev H := lp (fun _ : J.{v} => ℝ) 2
abbrev S := PointwiseConvergenceCLM (RingHom.id K.{u}) H.{v} H.{v}
abbrev W := ContinuousLinearMapWOT (RingHom.id K.{u}) H.{v} H.{v}

lemma card_C : Cardinal.mk C = 𝔠 := by
  rw [show C = (ℕ → Bool) from rfl, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
  simp

lemma not_all_borel : ¬ ∀ s : Set C, @MeasurableSet C (borel C) s := by
  intro h
  let m : MeasurableSpace C := borel C
  let : MeasurableSpace C := m
  let : BorelSpace C := ⟨rfl⟩
  have hc : MeasurableSpace.CountablyGenerated C := inferInstance
  obtain ⟨b, hb, he⟩ := hc.isCountablyGenerated
  have h₁ : Cardinal.mk {t : Set C // @MeasurableSet C m t} ≤ 𝔠 := by
    rw [show m = MeasurableSpace.generateFrom b from he]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum (hb.le_aleph0.trans Cardinal.aleph0_le_continuum)
  have h₂ := Cardinal.mk_le_of_injective (f := fun s : Set C => (⟨s, h s⟩ : {t : Set C // @MeasurableSet C m t})) (fun _ _ hst => congrArg Subtype.val hst)
  have h₃ := h₂.trans h₁
  rw [Cardinal.mk_set, card_C] at h₃
  exact (Cardinal.cantor 𝔠).not_ge h₃

noncomputable def e (i : J.{v}) : H.{v} := by
  classical
  exact lp.single 2 i 1

lemma e_self (i : J.{v}) : e i i = 1 := by classical exact lp.single_apply_self ..

lemma e_ne {i j : J.{v}} (h : i ≠ j) : e i j = 0 := by
  classical
  simp [e, Ne.symm h]

lemma not_separable : ¬ TopologicalSpace.SeparableSpace H.{v} := by
  classical
  intro h
  let _ := h
  let B : C → Set H.{v} := fun a => Metric.ball (e (ULift.up a, 0)) (1/2)
  have hp : Pairwise (Disjoint on B) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    have ht := dist_triangle (e (ULift.up a, 0)) x (e (ULift.up b, 0))
    have hlow : 1 ≤ dist (e (ULift.up a, 0)) (e (ULift.up b, 0)) := by
      rw [dist_eq_norm]
      let i : J.{v} := (ULift.up a, 0)
      let j : J.{v} := (ULift.up b, 0)
      have hh : ‖e i i - e j i‖ ≤ ‖e i - e j‖ :=
        lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (e i - e j) i
      have hb : j ≠ i := fun hh => hab (congrArg (fun j : J.{v} => j.1.down) hh).symm
      rw [e_self, e_ne hb, sub_zero, norm_one] at hh
      exact hh
    have ha : dist x (e (ULift.up a, 0)) < 1/2 := hxa
    have hb : dist x (e (ULift.up b, 0)) < 1/2 := hxb
    rw [dist_comm (e (ULift.up a, 0)) x] at ht
    linarith
  have hc : Countable C := hp.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun a => ⟨e (ULift.up a,0), Metric.mem_ball_self (by norm_num)⟩)
  have hle := Cardinal.mk_le_aleph0_iff.mpr hc
  rw [card_C] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

-- Mark the first coordinate where the two binary sequences differ.
def mark (a : C) (i : J.{v}) : Prop := a i.2 ≠ i.1.down i.2 ∧ ∀ k < i.2, a k = i.1.down k

lemma mark_unique {a : C} {i j : J.{v}} (hi : mark a i) (hj : mark a j) (h : i.1 = j.1) : i = j := by
  have h' := congrArg ULift.down h
  have hle : i.2 ≤ j.2 := le_of_not_gt fun hk => hj.1 ((hi.2 j.2 hk).trans (congrFun h' _))
  have hge : j.2 ≤ i.2 := le_of_not_gt fun hk => hi.1 ((hj.2 i.2 hk).trans (congrFun h'.symm _))
  exact Prod.ext h (le_antisymm hle hge)

def src (i : J.{v}) : J.{v} := (i.1, 0)

noncomputable def coord (a : C) (x : H.{v}) (i : J.{v}) : ℝ := by
  classical
  exact if mark a i then x (src i) else 0

lemma ppos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

lemma coord_sum (a : C) (x : H.{v}) (s : Finset J.{v}) :
    ∑ i ∈ s, ‖coord a x i‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
  classical
  let t := s.filter (mark a)
  calc
    _ = ∑ i ∈ t, ‖x (src i)‖ ^ (2 : ℝ≥0∞).toReal := by
      dsimp [t]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : mark a i <;> simp [coord, h]
    _ = ∑ j ∈ t.image src, ‖x j‖ ^ (2 : ℝ≥0∞).toReal := by
      symm
      apply Finset.sum_image
      intro i hi j hj hij
      have hfst := congrArg (Prod.fst : J.{v} → ULift.{v} C) hij
      exact mark_unique (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hfst
    _ ≤ _ := lp.sum_rpow_le_norm_rpow ppos x _

noncomputable def vec (a : C) (x : H.{v}) : H.{v} :=
  ⟨coord a x, (memℓp_gen_iff ppos).2 (summable_of_sum_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (coord_sum a x))⟩

lemma vec_bound (a : C) (x : H.{v}) : ‖vec a x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_sum_le ppos (norm_nonneg x) (coord_sum a x)

noncomputable def family (a : C) : H.{v} →L[K.{u}] H.{v} := by
  classical
  let f : H.{v} →ₗ[K.{u}] H.{v} :=
    { toFun := vec a
      map_add' := by
        intro x y
        apply Subtype.ext
        funext i
        change coord a (x + y) i = coord a x i + coord a y i
        by_cases h : mark a i <;> simp [coord, h]
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext i
        change coord a (c.down • x) i = c.down • coord a x i
        by_cases h : mark a i <;> simp [coord, h] }
  exact f.mkContinuous 1 (fun x => by
    change ‖vec a x‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact vec_bound a x)

lemma family_apply (a : C) (x : H.{v}) (i : J.{v}) : family.{u,v} a x i = coord a x i := rfl

lemma continuous_coord (x : H.{v}) (i : J.{v}) : Continuous (fun a => coord a x i) := by
  classical
  rw [continuous_iff_continuousAt]
  intro a
  apply Filter.EventuallyEq.continuousAt (y := coord a x i)
  let I := Finset.range (i.2 + 1)
  have hn : (↑I : Set ℕ).pi (fun k => ({a k} : Set Bool)) ∈ 𝓝 a :=
    (set_pi_mem_nhds_iff I.finite_toSet a).2 (fun k _ => IsOpen.mem_nhds (isOpen_discrete _) rfl)
  filter_upwards [hn] with b hb
  have ha : ∀ k ≤ i.2, b k = a k := fun k hk => hb k (Finset.mem_range.mpr (by omega))
  have hm : mark b i ↔ mark a i := by
    unfold mark
    rw [ha _ le_rfl]
    exact and_congr_right fun _ => forall₂_congr fun k hk => by rw [ha k hk.le]
  simp [coord, hm]

-- Approximate the second test vector by finitely supported vectors uniformly in the parameter.
lemma continuous_weak : Continuous (fun a : C => (ContinuousLinearMapWOT.ofCLM (family a) : W.{u,v})) := by
  classical
  apply ContinuousLinearMapWOT.continuous
  intro x y
  change Continuous (fun a : C => (ULift.up (inner ℝ y (family.{u,v} a x)) : K.{u}))
  apply continuous_uliftUp.comp
  let Y : Finset J.{v} → H.{v} := fun t => ∑ i ∈ t, lp.single 2 i (y i)
  have hY : Tendsto Y atTop (𝓝 y) := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) y
  have hU : TendstoUniformly (fun t (a : C) => inner ℝ (Y t) (family.{u,v} a x))
      (fun a : C => inner ℝ y (family.{u,v} a x)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hpos : 0 < ‖x‖ + 1 := by positivity
    have hδ : 0 < ε / (‖x‖ + 1) := div_pos hε hpos
    filter_upwards [(Metric.tendsto_nhds.mp hY) _ hδ] with t ht a
    rw [dist_comm, dist_eq_norm, ← inner_sub_left]
    calc
      _ ≤ ‖Y t - y‖ * ‖family.{u,v} a x‖ := norm_inner_le_norm _ _
      _ ≤ ‖Y t - y‖ * (‖x‖ + 1) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (vec_bound a x).trans (by linarith)
      _ < ε := (lt_div_iff₀ hpos).mp (by simpa [dist_eq_norm] using ht)
  apply hU.continuous
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro t
  simp only [Y, sum_inner, lp.inner_single_left, family_apply]
  apply continuous_finsetSum
  intro i _
  first | exact continuous_const.mul (continuous_coord x i) | exact (continuous_coord x i).mul continuous_const

noncomputable def asS (T : H.{v} →L[K.{u}] H.{v}) : S.{u,v} :=
  ContinuousLinearMap.toPointwiseConvergenceCLM K.{u} (RingHom.id K.{u}) H.{v} H.{v} T

lemma zero_at_self (a : C) : family.{u,v} a (e (ULift.up a, 0)) = 0 := by
  classical
  apply Subtype.ext
  funext i
  change coord a (e (ULift.up a, 0)) i = 0
  by_cases h : i.1.down = a
  · have hn : ¬ mark a i := fun hm => hm.1 ((congrFun h i.2).symm)
    simp [coord, hn]
  · have hn : (ULift.up a, (0 : ℕ)) ≠ src i := by
      intro hh
      have hf := congrArg (fun j : J.{v} => j.1.down) hh
      exact h hf.symm
    by_cases hm : mark a i <;> simp [coord, hm, e_ne hn]

lemma large_at_other {a b : C} (h : b ≠ a) : 1 ≤ ‖family.{u,v} b (e (ULift.up a, 0))‖ := by
  classical
  have hex : ∃ n, b n ≠ a n := by
    by_contra! he
    exact h (funext he)
  let n := Nat.find hex
  have hm : mark b ((ULift.up a, n) : J.{v}) := ⟨Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  have hh := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (family.{u,v} b (e (ULift.up a, 0))) (ULift.up a, n)
  simpa [family_apply, coord, hm, src, e_self] using hh

-- The image of the family is discrete for the strong operator topology.
lemma realizes (s : Set C) : ∃ U : Set S.{u,v}, IsOpen U ∧ (asS ∘ family) ⁻¹' U = s := by
  let V : C → Set S.{u,v} := fun a => (fun T : S.{u,v} => T (e (ULift.up a, 0))) ⁻¹' Metric.ball 0 1
  refine ⟨⋃ a ∈ s, V a, isOpen_iUnion (fun a => isOpen_iUnion (fun _ => Metric.isOpen_ball.preimage (continuous_eval_const _))), ?_⟩
  ext b
  change (asS (family b) ∈ ⋃ a ∈ s, V a) ↔ b ∈ s
  simp only [mem_iUnion]
  constructor
  · rintro ⟨a, ha, hab⟩
    have ht : ‖family.{u,v} b (e (ULift.up a, 0))‖ < 1 := by
      have hh : dist (family.{u,v} b (e (ULift.up a, 0))) 0 < 1 := hab
      simpa using hh
    by_contra hb
    have hba : b ≠ a := by rintro rfl; exact hb ha
    exact (not_lt_of_ge (large_at_other.{u,v} hba)) ht
  · intro hb
    refine ⟨b, hb, ?_⟩
    change dist (family.{u,v} b (e (ULift.up b, 0))) 0 < 1
    rw [zero_at_self, dist_self]
    norm_num

lemma counterexample (he : MeasurableSpace.comap asS (borel S.{u,v}) =
    MeasurableSpace.comap (fun T : H.{v} →L[K.{u}] H.{v} => (ContinuousLinearMapWOT.ofCLM T : W.{u,v})) (borel W.{u,v})) : False := by
  apply not_all_borel
  intro s
  obtain ⟨U, hU, hs⟩ := realizes.{u,v} s
  let : MeasurableSpace S.{u,v} := borel S.{u,v}
  let : BorelSpace S.{u,v} := ⟨rfl⟩
  have hm : @MeasurableSet _ (MeasurableSpace.comap asS (borel S.{u,v})) (asS ⁻¹' U) :=
    ⟨U, hU.measurableSet, rfl⟩
  rw [he] at hm
  obtain ⟨V, hV, hUV⟩ := hm
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  let : MeasurableSpace W.{u,v} := borel W.{u,v}
  let : BorelSpace W.{u,v} := ⟨rfl⟩
  have hP := continuous_weak.{u,v}.measurable hV
  rw [← hs]
  change MeasurableSet (family ⁻¹' (asS ⁻¹' U))
  rw [← hUV]
  exact hP

end OMA.Mo227490

open OMA.Mo227490 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227490.main) := by
  intro h
  apply counterexample
  have he := h K H not_separable
  have hp : borel S = (borel (H → H)).comap (fun T : S => fun x => T x) := by
    rw [(PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id K) H H).eq_induced, borel_comap]
  rw [hp, MeasurableSpace.comap_comp, ← he, OMA.S_mo_227490.strong, borel_comap,
    MeasurableSpace.comap_comp]
  apply congrArg (fun f : (H →L[K] H) → H → H => (borel (H → H)).comap f)
  funext T x
  rfl
