import OMAStatements.S_mo_282226
import Mathlib

-- Problem: mo-282226
-- Upstream: https://mathoverflow.net/questions/282226
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_282226
open OMA.S_mo_282226
open scoped Manifold ContDiff
open TopologicalSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def punctured : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩

abbrev M := ↥punctured

noncomputable def L : Fin 4 → E →L[ℝ] ℝ :=
  ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, EuclideanSpace.proj 2,
    -(EuclideanSpace.proj 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2)]

lemma Lsum (x : E) : L 0 x + L 1 x + L 2 x + L 3 x = 0 := by
  simp [L]

lemma point_ne (x : M) : (x : E) ≠ 0 := by
  simpa [punctured] using x.property

lemma some_pos (x : M) : ∃ i : Fin 4, 0 < L i x := by
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have hs := Lsum (x : E)
  have e0 : L 0 x = 0 := by linarith
  have e1 : L 1 x = 0 := by linarith
  have e2 : L 2 x = 0 := by linarith
  apply point_ne x
  apply PiLp.ext
  intro i
  fin_cases i
  · simpa [L] using e0
  · simpa [L] using e1
  · simpa [L] using e2

def U (i : Fin 4) : Set M := {x | 0 < L i x}

lemma ctble (T : Set E) (hc : Convex ℝ T) (hn : T.Nonempty)
    (hz : ∀ x ∈ T, x ≠ 0) : ContractibleSpace {x : M // (x : E) ∈ T} := by
  let : ContractibleSpace T := hc.contractibleSpace hn
  let e : {x : M // (x : E) ∈ T} ≃ₜ T :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hz x.1 x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.contractibleSpace

lemma convex_L (i : Fin 4) : Convex ℝ {x : E | 0 < L i x} := by
  apply convex_halfSpace_gt
  exact (L i).toLinearMap.isLinear

noncomputable def cover : GoodCover M (Fin 4) where
  U := U
  isOpen_U := fun i => isOpen_lt continuous_const ((L i).continuous.comp continuous_subtype_val)
  covers := some_pos
  contractible_intersection := by
    intro s hs hn
    let T : Set E := {x | ∀ i ∈ s, 0 < L i x}
    have hc : Convex ℝ T := by
      have he : T = ⋂ i ∈ s, {x : E | 0 < L i x} := by
        ext y
        simp [T]
      rw [he]
      exact convex_iInter₂ fun i _ => convex_L i
    obtain ⟨x, hx⟩ := hn
    apply ctble T hc ⟨x, hx⟩
    intro y hy e
    obtain ⟨i, hi⟩ := hs
    have hp := hy i hi
    simp [e] at hp

lemma pair_ctble (i j : Fin 4) (x : ↥(U i ∩ U j)) :
    ContractibleSpace ↥(U i ∩ U j) := by
  let T : Set E := {y | 0 < L i y} ∩ {y | 0 < L j y}
  apply ctble T ((convex_L i).inter (convex_L j)) ⟨x.1, x.2⟩
  intro y hy e
  have hp := hy.1
  change 0 < L i y at hp
  simp [e] at hp

noncomputable def f (i : Fin 4) (x : M) := Real.smoothTransition (L i x)
noncomputable def D (x : M) := f 0 x + f 1 x + f 2 x + f 3 x
noncomputable def w (i : Fin 4) (x : M) := f i x / D x

lemma Dpos (x : M) : 0 < D x := by
  obtain ⟨i, hi⟩ := some_pos x
  have hp : 0 < f i x := Real.smoothTransition.pos_of_pos hi
  have hn (j : Fin 4) : 0 ≤ f j x := Real.smoothTransition.nonneg _
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  unfold D
  fin_cases i <;> simp only [Fin.reduceFinMk] at hp <;> linarith

lemma wsum (x : M) : w 0 x + w 1 x + w 2 x + w 3 x = 1 := by
  simp only [w, ← add_div]
  exact div_self (Dpos x).ne'

lemma wzero (i : Fin 4) (x : M) (h : L i x ≤ 0) : w i x = 0 := by
  simp [w, f, Real.smoothTransition.zero_of_nonpos h]

lemma wsmooth (i : Fin 4) :
    ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) ∞ (w i) := by
  have hf (j : Fin 4) : ContMDiff (modelWithCornersSelf ℝ E)
      (modelWithCornersSelf ℝ ℝ) ∞ (f j) :=
    Real.smoothTransition.contDiff.contMDiff.comp
      ((L j).contDiff.contMDiff.comp contMDiff_subtype_val)
  exact (hf i).div₀ (((hf 0).add (hf 1)).add (hf 2) |>.add (hf 3))
    (fun x => (Dpos x).ne')

noncomputable def b (i j : Fin 4) (x : M) : ℝ :=
  (![![0, w 2 x, -w 1 x, 0], ![-w 2 x, 0, w 0 x, 0],
      ![w 1 x, -w 0 x, 0, 0], ![0, 0, 0, 0]] : Fin 4 → Fin 4 → ℝ) i j

noncomputable def angle (i j : Fin 4) (x : M) := (2 * Real.pi) * b i j x

lemma angle_smooth (i j : Fin 4) :
    ContMDiffOn (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) ∞
      (angle i j) (cover.U i ∩ cover.U j) := by
  apply ContMDiff.contMDiffOn
  have hb : ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) ∞ (b i j) := by
    fin_cases i <;> fin_cases j
    all_goals first | exact contMDiff_const | exact wsmooth _ | exact (wsmooth _).neg
  exact contMDiff_const.mul hb

lemma bperiod (i j k : Fin 4) (x : M)
    (hi : 0 < L i x) (hj : 0 < L j x) (hk : 0 < L k x) :
    ∃ m : ℤ, b j k x - b i k x + b i j x = (m : ℝ) := by
  have hs := Lsum (x : E)
  have hw := wsum x
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals simp only [Fin.reduceFinMk] at hi hj hk
  all_goals simp [b]
  all_goals
    first
    | refine ⟨0, ?_⟩
      push_cast
      ring1
    | have hz : w 0 x = 0 := wzero 0 x (by linarith)
      refine ⟨0, ?_⟩
      rw [hz]
      push_cast
      ring1
    | have hz : w 1 x = 0 := wzero 1 x (by linarith)
      refine ⟨0, ?_⟩
      rw [hz]
      push_cast
      ring1
    | have hz : w 2 x = 0 := wzero 2 x (by linarith)
      refine ⟨0, ?_⟩
      rw [hz]
      push_cast
      ring1
    | have hz : w 3 x = 0 := wzero 3 x (by linarith)
      refine ⟨1, ?_⟩
      push_cast
      linarith
    | have hz : w 3 x = 0 := wzero 3 x (by linarith)
      refine ⟨-1, ?_⟩
      push_cast
      linarith

lemma period (i j k : Fin 4) (x : ↥((cover.U i ∩ cover.U j) ∩ cover.U k)) :
    ∃ m : ℤ, angle j k x - angle i k x + angle i j x = (2 * Real.pi) * (m : ℝ) := by
  obtain ⟨m, hm⟩ := bperiod i j k x x.2.1.1 x.2.1.2 x.2.2
  refine ⟨m, ?_⟩
  unfold angle
  rw [← hm]
  ring

def mkTriple (i j k : Fin 4) (v : E) (hi : 0 < L i v)
    (hj : 0 < L j v) (hk : 0 < L k v) :
    ↥((cover.U i ∩ cover.U j) ∩ cover.U k) :=
  ⟨⟨v, by
    change v ≠ 0
    intro h
    simp [h] at hi⟩, ⟨⟨hi, hj⟩, hk⟩⟩

noncomputable def p012 : ↥((cover.U 0 ∩ cover.U 1) ∩ cover.U 2) :=
  mkTriple 0 1 2 (WithLp.toLp 2 ![1, 1, 1])
    (by simp [L]) (by simp [L]) (by simp [L])

noncomputable def p013 : ↥((cover.U 0 ∩ cover.U 1) ∩ cover.U 3) :=
  mkTriple 0 1 3 (WithLp.toLp 2 ![1, 1, -3])
    (by simp [L]) (by simp [L]) (by simp [L]; norm_num)

noncomputable def p023 : ↥((cover.U 0 ∩ cover.U 2) ∩ cover.U 3) :=
  mkTriple 0 2 3 (WithLp.toLp 2 ![1, -3, 1])
    (by simp [L]) (by simp [L]) (by simp [L]; norm_num)

noncomputable def p123 : ↥((cover.U 1 ∩ cover.U 2) ∩ cover.U 3) :=
  mkTriple 1 2 3 (WithLp.toLp 2 ![-3, 1, 1])
    (by simp [L]) (by simp [L]) (by simp [L]; norm_num)

noncomputable def φ : PairCochain cover.U := fun i j x => angle i j x

lemma c012 (x : ↥((cover.U 0 ∩ cover.U 1) ∩ cover.U 2)) :
    cechCoboundary φ 0 1 2 x = 2 * Real.pi := by
  have h0 : 0 < L 0 (x.1 : M) := x.2.1.1
  have h1 : 0 < L 1 (x.1 : M) := x.2.1.2
  have h2 : 0 < L 2 (x.1 : M) := x.2.2
  have hsum := Lsum (x.1 : M)
  have hz := wzero 3 x.1 (by linarith)
  have hw := wsum x.1
  have he : w 0 x.1 + w 1 x.1 + w 2 x.1 = 1 := by linarith
  simp [cechCoboundary, φ, angle, b]
  linear_combination (2 * Real.pi) * he

lemma c013 (x : ↥((cover.U 0 ∩ cover.U 1) ∩ cover.U 3)) :
    cechCoboundary φ 0 1 3 x = 0 := by
  have h0 : 0 < L 0 (x.1 : M) := x.2.1.1
  have h1 : 0 < L 1 (x.1 : M) := x.2.1.2
  have h3 : 0 < L 3 (x.1 : M) := x.2.2
  have hsum := Lsum (x.1 : M)
  have hz := wzero 2 x.1 (by linarith)
  simp [cechCoboundary, φ, angle, b, hz]

lemma c023 (x : ↥((cover.U 0 ∩ cover.U 2) ∩ cover.U 3)) :
    cechCoboundary φ 0 2 3 x = 0 := by
  have h0 : 0 < L 0 (x.1 : M) := x.2.1.1
  have h2 : 0 < L 2 (x.1 : M) := x.2.1.2
  have h3 : 0 < L 3 (x.1 : M) := x.2.2
  have hsum := Lsum (x.1 : M)
  have hz := wzero 1 x.1 (by linarith)
  simp [cechCoboundary, φ, angle, b, hz]

lemma c123 (x : ↥((cover.U 1 ∩ cover.U 2) ∩ cover.U 3)) :
    cechCoboundary φ 1 2 3 x = 0 := by
  have h1 : 0 < L 1 (x.1 : M) := x.2.1.1
  have h2 : 0 < L 2 (x.1 : M) := x.2.1.2
  have h3 : 0 < L 3 (x.1 : M) := x.2.2
  have hsum := Lsum (x.1 : M)
  have hz := wzero 0 x.1 (by linarith)
  simp [cechCoboundary, φ, angle, b, hz]

lemma not_same : ¬ sameCechClass (connectingCocycle φ) (bottTuEulerCocycle φ) := by
  rintro ⟨a, ha, h⟩
  have same (i j : Fin 4) (x y : ↥(cover.U i ∩ cover.U j)) :
      a i j x = a i j y := by
    let : ContractibleSpace ↥(cover.U i ∩ cover.U j) := pair_ctble i j x
    exact (ha i j).apply_eq_of_preconnectedSpace x y
  have h012 := h 0 1 2 p012
  have h013 := h 0 1 3 p013
  have h023 := h 0 2 3 p023
  have h123 := h 1 2 3 p123
  simp only [connectingCocycle, bottTuEulerCocycle, c012, c013, c023, c123,
    zero_div, sub_zero, div_self (by positivity : (2 * Real.pi) ≠ 0)] at h012 h013 h023 h123
  simp only [cechCoboundary] at h012 h013 h023 h123
  have e01 := same 0 1 ⟨p012.1, p012.2.1⟩ ⟨p013.1, p013.2.1⟩
  have e02 := same 0 2 ⟨p012.1, p012.2.1.1, p012.2.2⟩ ⟨p023.1, p023.2.1⟩
  have e12 := same 1 2 ⟨p012.1, p012.2.1.2, p012.2.2⟩ ⟨p123.1, p123.2.1⟩
  have e03 := same 0 3 ⟨p013.1, p013.2.1.1, p013.2.2⟩ ⟨p023.1, p023.2.1.1, p023.2.2⟩
  have e13 := same 1 3 ⟨p013.1, p013.2.1.2, p013.2.2⟩ ⟨p123.1, p123.2.1.1, p123.2.2⟩
  have e23 := same 2 3 ⟨p023.1, p023.2.1.2, p023.2.2⟩ ⟨p123.1, p123.2.1.2, p123.2.2⟩
  linarith only [h012, h013, h023, h123, e01, e02, e12, e03, e13, e23, Real.pi_gt_three]

universe u v

noncomputable def liftCover : GoodCover (ULift.{u} M) (ULift.{v} (Fin 4)) where
  U i := ULift.down ⁻¹' cover.U i.down
  isOpen_U i := continuous_uliftDown.isOpen_preimage _ (cover.isOpen_U i.down)
  covers x := by
    obtain ⟨i, hi⟩ := cover.covers x.down
    exact ⟨ULift.up i, hi⟩
  contractible_intersection := by
    intro s hs hn
    let t : Finset (Fin 4) := s.image ULift.down
    have he (x : ULift.{u} M) :
        (∀ i ∈ s, x ∈ ULift.down ⁻¹' cover.U i.down) ↔
          (∀ j ∈ t, x.down ∈ cover.U j) := by
      constructor
      · intro h j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact h i hi
      · intro h i hi
        exact h i.down (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    obtain ⟨x, hx⟩ := hn
    let : ContractibleSpace {y : M // ∀ j ∈ t, y ∈ cover.U j} :=
      cover.contractible_intersection t (hs.image _) ⟨x.down, (he x).mp hx⟩
    exact (Homeomorph.ulift.subtype (q := fun y : M => ∀ j ∈ t, y ∈ cover.U j) he).contractibleSpace

lemma lifted_false (h : type_of% @OMA.S_mo_282226.main.{u,v}) : False := by
  let : Nonempty (ULift.{u} M) := ⟨ULift.up p012.1⟩
  let e : ULift.{u} M → E := fun x => (x.down : E)
  have he : Topology.IsOpenEmbedding e :=
    punctured.isOpen.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding
  let : T2Space (ULift.{u} M) := Homeomorph.ulift.symm.t2Space
  let : SecondCountableTopology (ULift.{u} M) := Homeomorph.ulift.secondCountableTopology
  let : ChartedSpace E (ULift.{u} M) := he.singletonChartedSpace
  let : IsManifold (modelWithCornersSelf ℝ E) ∞ (ULift.{u} M) := he.isManifold_singleton
  have hd : ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞
      (ULift.down : ULift.{u} M → M) :=
    (ContMDiff.subtypeVal_comp_iff punctured ULift.down).mp (contMDiff_isOpenEmbedding he)
  let an (i j : ULift.{v} (Fin 4)) (x : ULift.{u} M) : ℝ := angle i.down j.down x.down
  have sm (i j : ULift.{v} (Fin 4)) :
      ContMDiffOn (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) ∞
        (an i j) (liftCover.{u,v}.U i ∩ liftCover.{u,v}.U j) :=
    (angle_smooth i.down j.down).comp hd.contMDiffOn (fun _ hx => hx)
  have pe (i j k : ULift.{v} (Fin 4))
      (x : ↥((liftCover.{u,v}.U i ∩ liftCover.{u,v}.U j) ∩ liftCover.{u,v}.U k)) :
      ∃ m : ℤ, an j k x - an i k x + an i j x = (2 * Real.pi) * (m : ℝ) :=
    period i.down j.down k.down ⟨x.1.down, x.2⟩
  obtain ⟨a, ha, hh⟩ := h (n := 3) liftCover.{u,v} an sm pe
  apply not_same
  let a' : PairCochain cover.U := fun i j x => a (ULift.up i) (ULift.up j) ⟨ULift.up x.1, x.2⟩
  refine ⟨a', ?_, ?_⟩
  · intro i j
    exact (ha (ULift.up i) (ULift.up j)).comp_continuous
      ((continuous_uliftUp.comp continuous_subtype_val).subtype_mk _)
  · intro i j k x
    exact hh (ULift.up i) (ULift.up j) (ULift.up k) ⟨ULift.up x.1, x.2⟩

end OMA.Aux_mo_282226

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282226.main) := by
  exact OMA.Aux_mo_282226.lifted_false
