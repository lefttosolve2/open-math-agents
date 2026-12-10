import OMAStatements.S_mo_496618

open Set Filter Topology unitInterval
open scoped ContinuousMap

namespace IrregularCover

private inductive WithTips {A L : Type} (a b : L → A)
  | core (x : A)
  | tip (i : L) (r : ℝ)

section Topology

variable {A L : Type} {a b c : L → A}

private instance [TopologicalSpace A] : TopologicalSpace (WithTips a b) where
  IsOpen U := IsOpen (WithTips.core ⁻¹' U) ∧
    (∀ i, WithTips.core (a i) ∈ U → ∀ r, WithTips.tip i r ∈ U) ∧
    (∀ i, WithTips.core (b i) ∈ U → {r | WithTips.tip i r ∉ U}.Countable)
  isOpen_univ := ⟨isOpen_univ, fun _ _ _ => mem_univ _, fun _ _ => by simp⟩
  isOpen_inter U V hU hV := by
    refine ⟨hU.1.inter hV.1, fun i h r => ⟨hU.2.1 i h.1 r, hV.2.1 i h.2 r⟩, ?_⟩
    intro i hi
    refine ((hU.2.2 i hi.1).union (hV.2.2 i hi.2)).mono ?_
    classical
    intro r hr
    exact not_and_or.mp hr
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_iUnion fun U => isOpen_iUnion fun hU => (hS U hU).1
    · intro i hi r
      obtain ⟨U, hU, h⟩ := hi
      exact ⟨U, hU, (hS U hU).2.1 i h r⟩
    · intro i hi
      obtain ⟨U, hU, h⟩ := hi
      exact ((hS U hU).2.2 i h).mono fun r hr ht => hr ⟨U, hU, ht⟩

private def patch (S : Set A) (T : L → Set ℝ) : Set (WithTips a b)
  | .core x => x ∈ S
  | .tip i r => r ∈ T i

@[simp] private lemma qw (S : Set A) (T : L → Set ℝ) (x : A) :
    WithTips.core (a := a) (b := b) x ∈ patch S T ↔ x ∈ S := Iff.rfl

@[simp] private lemma qy (S : Set A) (T : L → Set ℝ) (i : L) (r : ℝ) :
    WithTips.tip (a := a) (b := b) i r ∈ patch S T ↔ r ∈ T i := Iff.rfl

private lemma q6 [TopologicalSpace A] {S : Set A} {T : L → Set ℝ} :
    IsOpen (patch (a := a) (b := b) S T) ↔ IsOpen S ∧
      (∀ i, a i ∈ S → T i = univ) ∧ (∀ i, b i ∈ S → (T i)ᶜ.Countable) := by
  change (IsOpen S ∧ (∀ i, a i ∈ S → ∀ r, r ∈ T i) ∧
    (∀ i, b i ∈ S → (T i)ᶜ.Countable)) ↔ _
  simp only [eq_univ_iff_forall]

private lemma qd [TopologicalSpace A] : IsInducing (WithTips.core (a := a) (b := b)) := by
  constructor
  apply TopologicalSpace.ext
  funext U
  apply propext
  rw [isOpen_induced_iff]
  exact ⟨fun h => ⟨patch U (fun _ => univ), q6.mpr ⟨h, by simp, by simp⟩, rfl⟩,
    fun ⟨V, hV, h⟩ => h ▸ hV.1⟩

private def q3 : WithTips a b → WithTips a c
  | .core x => .core x
  | .tip i r => .tip i r

@[simp] private lemma q7 (x : WithTips a b) :
    q3 (c := b) (q3 (c := c) x) = x := by
  cases x <;> rfl

variable [TopologicalSpace A]

private lemma qp : Continuous (q3 (a := a) (b := a) (c := b)) := by
  refine continuous_def.mpr fun U hU => ⟨hU.1, hU.2.1, ?_⟩
  intro i hi
  change {r | WithTips.tip (a := a) (b := b) i r ∉ U}.Countable
  have h : {r | WithTips.tip (a := a) (b := b) i r ∉ U} = ∅ :=
    eq_empty_of_forall_notMem fun r hr => hr (hU.2.1 i hi r)
  simpa only [h] using (countable_empty : (∅ : Set ℝ).Countable)

private lemma qg {Z : Type} [TopologicalSpace Z] [SequentialSpace Z]
    {f : Z → WithTips a b} (hf : Continuous f) : Continuous (q3 (c := a) ∘ f) := by
  apply SeqContinuous.continuous
  intro s z hs
  refine tendsto_nhds.mpr fun U hU hz => ?_
  let V : Set (WithTips a b) := {y | q3 (c := a) y ∈ U ∨
    (∃ i r, y = WithTips.tip i r) ∧ y ∉ range (f ∘ s)}
  have hV : IsOpen V := by
    refine ⟨?_, ?_, ?_⟩
    · have heq : WithTips.core (a := a) (b := b) ⁻¹' V =
          WithTips.core (a := a) (b := a) ⁻¹' U := by
        ext x
        simp [V, q3]
      rw [heq]
      exact hU.1
    · intro i hi r
      have h : WithTips.core (a := a) (b := a) (a i) ∈ U := by
        simpa [V, q3] using hi
      exact Or.inl (hU.2.1 i h r)
    · intro i _
      refine ((countable_range (f ∘ s)).preimage (f := WithTips.tip i) (by
        intro r r' h
        exact (WithTips.tip.inj h).2)).mono ?_
      intro r hr
      by_contra hn
      exact hr (Or.inr ⟨⟨i, r, rfl⟩, hn⟩)
  have h := tendsto_nhds.mp (hf.seqContinuous hs) V hV (Or.inl hz)
  filter_upwards [h] with n hn
  exact hn.resolve_right fun ht => ht.2 ⟨n, rfl⟩

private def qx : WithTips a a → A
  | .core x => x
  | .tip i _ => a i

private lemma qj [SimplyConnectedSpace A] (a : L → A) :
    SimplyConnectedSpace (WithTips a a) := by
  classical
  let R : C(WithTips a a, A) := ⟨qx, by
    refine continuous_def.mpr fun U hU => ⟨hU, fun _ hi _ => hi, ?_⟩
    intro i hi
    change {r : ℝ | a i ∉ U}.Countable
    simp [show a i ∈ U from hi]⟩
  let J : C(A, WithTips a a) := ⟨WithTips.core, qd.continuous⟩
  let e : WithTips a a ≃ₕ A :=
    { toFun := R
      invFun := J
      right_inv := by
        have he : R.comp J = ContinuousMap.id A := by ext x; rfl
        rw [he]
      left_inv := by
        refine ⟨{ toFun := fun p => if p.1 = 0 then J (R p.2) else p.2
                  continuous_toFun := ?_
                  map_zero_left := by simp
                  map_one_left := by simp }⟩
        refine continuous_def.mpr fun U hU => ?_
        have hsub : (J.comp R) ⁻¹' U ⊆ U := by
          intro x hx
          cases x with
          | core x => exact hx
          | tip i r => exact hU.2.1 i hx r
        have heq : (fun p : I × WithTips a a => if p.1 = 0 then J (R p.2) else p.2) ⁻¹' U =
            (univ ×ˢ ((J.comp R) ⁻¹' U)) ∪ ({0}ᶜ ×ˢ U) := by
          ext ⟨t, x⟩
          by_cases ht : t = 0
          · simp [ht]
          · simp only [mem_preimage, ht, if_false, mem_union, mem_prod, mem_univ,
              true_and, mem_compl_iff, mem_singleton_iff, not_false_eq_true]
            exact ⟨Or.inr, fun h => h.elim (fun h' => hsub h') id⟩
        rw [heq]
        exact (isOpen_univ.prod (hU.preimage (J.comp R).continuous)).union
          (isOpen_compl_singleton.prod hU) }
  exact e.simplyConnectedSpace

private lemma qs [SimplyConnectedSpace A] (a b : L → A) :
    SimplyConnectedSpace (WithTips a b) := by
  let : SimplyConnectedSpace (WithTips a a) := qj a
  let j : C(WithTips a a, WithTips a b) := ⟨q3, qp⟩
  refine simply_connected_iff_paths_homotopic'.mpr ⟨?_, ?_⟩
  · have hj : Function.Surjective j := fun x => ⟨q3 (c := a) x, q7 x⟩
    exact hj.pathConnectedSpace j.continuous
  · intro x y p q
    let liftPath (γ : Path x y) : Path (q3 (c := a) x) (q3 (c := a) y) :=
      { toFun := q3 ∘ γ
        continuous_toFun := qg γ.continuous
        source' := by simp
        target' := by simp }
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (liftPath p) (liftPath q)
    refine ⟨{ toFun := j ∘ H
              continuous_toFun := j.continuous.comp H.continuous
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro t
      exact (congrArg j (H.map_zero_left t)).trans (q7 _)
    · intro t
      exact (congrArg j (H.map_one_left t)).trans (q7 _)
    · intro t s hs
      exact (congrArg j (H.eq_fst t hs)).trans (q7 _)

end Topology

section Covering

variable {A B L : Type} {a b : L → A} {u v : B}

private def qv (q : A → B) :
    WithTips a b → WithTips (fun _ : Unit => u) (fun _ : Unit => v)
  | .core x => .core (q x)
  | .tip _ r => .tip () r

variable [TopologicalSpace A] [TopologicalSpace B]

private lemma qo [Nonempty L] [TopologicalSpace L] [DiscreteTopology L]
    (q : A → B) (hqc : Continuous q) (hqo : IsOpenMap q)
    (haq : ∀ i, q (a i) = u) (hbq : ∀ i, q (b i) = v)
    (V : Set B) (U : L → Set A) (hV : IsOpen V) (hU : ∀ i, IsOpen (U i))
    (hinj : ∀ i, (U i).InjOn q) (hsurj : ∀ i, (U i).SurjOn q V)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) (hexh : q ⁻¹' V ⊆ ⋃ i, U i)
    (ha : ∀ i j, a j ∈ U i ↔ u ∈ V ∧ j = i)
    (hb : ∀ i j, b j ∈ U i ↔ v ∈ V ∧ j = i) :
    IsCoveringMapOn (qv (a := a) (b := b) (u := u) (v := v) q)
      (patch V (fun _ => univ)) := by
  classical
  let p := qv (a := a) (b := b) (u := u) (v := v) q
  let V' : Set (WithTips (fun _ : Unit => u) (fun _ : Unit => v)) := patch V (fun _ => univ)
  let U' (i : L) : Set (WithTips a b) := patch (U i) (fun j => {r | j = i})
  have hV' : IsOpen V' := q6.mpr ⟨hV, by simp, by simp⟩
  have hChart (i : L) {W : Set _} (hW : W ⊆ V') :
      IsOpen W ↔ IsOpen (p ⁻¹' W ∩ U' i) := by
    let S : Set B := WithTips.core ⁻¹' W
    let T : Set ℝ := WithTips.tip () ⁻¹' W
    have hSV : S ⊆ V := fun x hx => hW hx
    have hW' : W = patch S (fun _ => T) := by
      ext x
      cases x with
      | core x => rfl
      | tip j r => cases j; rfl
    have hPre : p ⁻¹' W ∩ U' i =
        patch (q ⁻¹' S ∩ U i) (fun j => {r | r ∈ T ∧ j = i}) := by
      ext x
      cases x <;> rfl
    have hCore : IsOpen S ↔ IsOpen (q ⁻¹' S ∩ U i) := by
      refine ⟨fun h => (h.preimage hqc).inter (hU i), fun h => ?_⟩
      have he : q '' (q ⁻¹' S ∩ U i) = S := by
        apply subset_antisymm
        · rintro _ ⟨x, hx, rfl⟩
          exact hx.1
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := hsurj i (hSV hx)
          exact ⟨y, ⟨hx, hy⟩, rfl⟩
      rw [← he]
      exact hqo _ h
    have hA (j : L) : a j ∈ q ⁻¹' S ∩ U i ↔ u ∈ S ∧ j = i := by
      simp only [mem_inter_iff, mem_preimage, haq, ha]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hSV h.1, h.2⟩⟩
    have hB (j : L) : b j ∈ q ⁻¹' S ∩ U i ↔ v ∈ S ∧ j = i := by
      simp only [mem_inter_iff, mem_preimage, hbq, hb]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hSV h.1, h.2⟩⟩
    rw [hPre, hW', q6, q6, hCore]
    simp [hA, hB, and_imp]
  have hInj (i : L) : (U' i).InjOn p := by
    intro x hx y hy hxy
    cases x <;> cases y
    · exact congrArg WithTips.core (hinj i hx hy (WithTips.core.inj hxy))
    · cases hxy
    · cases hxy
    · rename_i j r k s
      have hj : j = i := hx
      have hk : k = i := hy
      subst j
      subst k
      exact congrArg (WithTips.tip i) (WithTips.tip.inj hxy).2
  have hSurj (i : L) : (U' i).SurjOn p V' := by
    intro x hx
    cases x with
    | core x =>
      obtain ⟨y, hy, rfl⟩ := hsurj i hx
      exact ⟨WithTips.core y, hy, rfl⟩
    | tip j r => cases j; exact ⟨WithTips.tip i r, rfl, rfl⟩
  have hDisj : Pairwise (fun i j => Disjoint (U' i) (U' j)) := by
    intro i j hij
    refine disjoint_left.mpr fun x hx hy => ?_
    cases x with
    | core x => exact disjoint_left.mp (hdisj hij) hx hy
    | tip k r => exact hij ((show k = i from hx).symm.trans (show k = j from hy))
  have hExh : p ⁻¹' V' ⊆ ⋃ i, U' i := by
    intro x hx
    cases x with
    | core x =>
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hexh (show x ∈ q ⁻¹' V from hx))
      exact mem_iUnion.mpr ⟨i, hi⟩
    | tip i r => exact mem_iUnion.mpr ⟨i, rfl⟩
  have : Nonempty (_ → WithTips a b) := ⟨fun _ : WithTips (fun _ : Unit => u)
    (fun _ : Unit => v) => WithTips.tip (Classical.arbitrary L) 0⟩
  let t := hV'.trivializationDiscrete U' V' hChart hInj hSurj hDisj hExh
  intro x hx
  exact (IsEvenlyCovered.of_trivialization (t := t) hx).to_isEvenlyCovered_preimage

end Covering

private abbrev qq := AddCircle (1 : ℝ)

private def q0 (x : ℝ) : qq := x

private lemma qk : IsCoveringMap q0 := AddCircle.isCoveringMap_coe 1

private lemma qn (x y : ℝ) : q0 x = q0 y ↔
    ∃ k : ℤ, x = (k : ℝ) + y := by
  change (x : qq) = (y : qq) ↔ _
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [zsmul_eq_mul, mul_one] at hk
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    linarith

private lemma q2 (k : ℤ) (x : ℝ) :
    q0 ((k : ℝ) + x) = q0 x :=
  (qn _ _).mpr ⟨k, rfl⟩

private def slit (c : ℝ) : Set qq := {q0 c}ᶜ

private def arc (c : ℝ) (i : ℤ) : Set ℝ := Ioo ((i : ℝ) + c) ((i : ℝ) + c + 1)

private lemma qm (c : ℝ) (i : ℤ) :
    (arc c i).InjOn q0 ∧ (arc c i).SurjOn q0 (slit c) ∧
      MapsTo q0 (arc c i) (slit c) := by
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) ((i : ℝ) + c)
  have ht : e.target = slit c := by
    change {q0 ((i : ℝ) + c)}ᶜ = {q0 c}ᶜ
    rw [q2]
  refine ⟨e.injOn, ?_, ?_⟩
  · intro y hy
    rw [← ht] at hy
    exact ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
  · rw [← ht]
    exact e.mapsTo

private lemma ql {c x : ℝ} {i : ℤ} (hx : x ∈ arc c i) : ⌊x - c⌋ = i := by
  apply Int.floor_eq_iff.mpr
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma qr {c t : ℝ} {i j : ℤ} (ht : t ∈ Ioo c (c + 1)) :
    (j : ℝ) + t ∈ arc c i ↔ j = i := by
  have h : (j : ℝ) + t ∈ arc c j := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨fun hx => (ql h).symm.trans (ql hx), fun he => he ▸ h⟩

private lemma qu {c x : ℝ} (hx : q0 x ∈ slit c) :
    ∃ i : ℤ, x ∈ arc c i := by
  let i := ⌊x - c⌋
  have hl := Int.floor_le (x - c)
  have hu := Int.lt_floor_add_one (x - c)
  have hne : (i : ℝ) + c ≠ x := fun he => hx (he ▸ q2 i c)
  exact ⟨i, lt_of_le_of_ne (by dsimp [i]; linarith) hne, by dsimp [i]; linarith⟩

private def q4 (i : ℤ) : ℝ := i

private def q5 : Equiv.Perm ℤ := Equiv.swap 0 1

private noncomputable def q1 (i : ℤ) : ℝ := (q5 i : ℝ) + 1 / 2

private def q8 : qq := q0 0

private noncomputable def qc : qq := q0 (1 / 2)

private abbrev Base := WithTips (fun _ : Unit => q8) (fun _ : Unit => qc)

private abbrev Total := WithTips q4 q1

private noncomputable def projection : Total → Base := qv q0

private lemma qi (i : ℤ) : q0 (q4 i) = q8 := by
  simpa [q4, q8] using q2 i 0

private lemma qe (i : ℤ) : q0 (q1 i) = qc :=
  q2 (q5 i) (1 / 2)

private lemma qa : q8 ≠ qc := by
  intro h
  obtain ⟨k, hk⟩ := (qn (1 / 2) 0).mp h.symm
  have h₀ : (0 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ (k : ℝ) by linarith)
  have h₁ : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have he : k = 0 := by omega
  norm_num [he] at hk

private lemma qt (c : ℝ) (e : Equiv.Perm ℤ)
    (ha : ∀ i j, q4 j ∈ arc c (e i) ↔ q8 ∈ slit c ∧ j = i)
    (hb : ∀ i j, q1 j ∈ arc c (e i) ↔ qc ∈ slit c ∧ j = i) :
    IsCoveringMapOn projection (patch (slit c) (fun _ => univ)) := by
  apply qo q0 qk.continuous qk.isOpenMap
    qi qe (slit c) (fun i => arc c (e i))
    isOpen_compl_singleton (fun _ => isOpen_Ioo)
    (fun i => (qm c (e i)).1) (fun i => (qm c (e i)).2.1) ?_ ?_ ha hb
  · intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij (e.injective ((ql hi).symm.trans (ql hj)))
  · intro x hx
    obtain ⟨i, hi⟩ := qu hx
    exact mem_iUnion.mpr ⟨e.symm i, by simpa using hi⟩

private lemma qf : IsCoveringMap projection := by
  have hhalf : qc = q0 (-(1 / 2)) := by
    have h : ((1 : ℤ) : ℝ) + (-(1 / 2)) = (1 / 2 : ℝ) := by norm_num
    simpa only [h, qc] using q2 1 (-(1 / 2))
  have hzero : q8 ∈ slit (-(1 / 2)) := by
    change q8 ≠ q0 (-(1 / 2))
    rw [← hhalf]
    exact qa
  have hnot_half : qc ∉ slit (-(1 / 2)) := fun h => h hhalf
  have not_zero : q8 ∉ slit 0 := fun h => h rfl
  have mem_half : qc ∈ slit 0 := qa.symm
  have hA := qt (-(1 / 2)) (Equiv.refl ℤ) (by
    intro i j
    have h : (0 : ℝ) ∈ Ioo (-(1 / 2)) (-(1 / 2) + 1) := by norm_num
    have he : q4 j ∈ arc (-(1 / 2)) i ↔ j = i := by
      simpa only [q4, add_zero] using (qr (i := i) (j := j) h)
    exact he.trans ⟨fun hj => ⟨hzero, hj⟩, And.right⟩) (by
    intro i j
    have hn : q1 j ∉ arc (-(1 / 2)) i := by
      intro hm
      exact hnot_half (qe j ▸ (qm _ i).2.2 hm)
    exact ⟨fun h => (hn h).elim, fun h => (hnot_half h.1).elim⟩)
  have hB := qt 0 q5 (by
    intro i j
    have hn : q4 j ∉ arc 0 (q5 i) := by
      intro hm
      exact not_zero (qi j ▸ (qm _ (q5 i)).2.2 hm)
    exact ⟨fun h => (hn h).elim, fun h => (not_zero h.1).elim⟩) (by
    intro i j
    have h : (1 / 2 : ℝ) ∈ Ioo 0 (0 + 1) := by norm_num
    simpa [q1, mem_half] using
      (qr (i := q5 i) (j := q5 j) h))
  intro x
  cases x with
  | core x =>
    by_cases h : x = q8
    · subst x
      exact hA _ hzero
    · exact hB _ h
  | tip i r => exact hA _ (mem_univ r)

private lemma q9 : Function.Surjective projection := by
  intro x
  cases x with
  | core x =>
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨WithTips.core y, rfl⟩
  | tip i r => cases i; exact ⟨WithTips.tip 0 r, rfl⟩

private lemma qb {A L : Type} [TopologicalSpace A] [T1Space A]
    {a b : L → A} (i : L) (r : ℝ) (x : A) :
    WithTips.tip (a := a) (b := b) i r ⤳ WithTips.core x ↔ x = a i := by
  classical
  constructor
  · intro h
    by_contra hn
    let U : Set (WithTips a b) :=
      patch {a i}ᶜ (fun j => if j = i then {r}ᶜ else univ)
    have hU : IsOpen U := by
      refine q6.mpr ⟨isOpen_compl_singleton, ?_, ?_⟩
      · intro j hj
        have hji : j ≠ i := fun hji => hj (mem_singleton_iff.mpr (congrArg a hji))
        simp [hji]
      · intro j _
        by_cases hji : j = i <;> simp [hji]
    have ht := h.mem_open hU (show WithTips.core x ∈ U from hn)
    simp [U] at ht
  · rintro rfl
    exact specializes_iff_forall_open.mpr fun U hU h => hU.2.1 i h r

private lemma qh : OMA.S_mo_496618.IsIrregular projection := by
  refine ⟨WithTips.core 0, WithTips.core 1, ?_, ?_⟩
  · exact congrArg WithTips.core (by simpa using (q2 1 0).symm)
  rintro ⟨d, hd, h01⟩
  have coreImage (x : ℝ) : ∃ t, d (WithTips.core x) = WithTips.core t := by
    cases h : d (WithTips.core x) with
    | core t => exact ⟨t, rfl⟩
    | tip i r =>
      have hp := hd (WithTips.core x)
      rw [h] at hp
      cases hp
  choose g hg using coreImage
  have hg_cont : Continuous g := by
    apply (qd (a := q4) (b := q1)).continuous_iff.mpr
    have he : WithTips.core ∘ g = d ∘ WithTips.core := funext fun x => (hg x).symm
    rw [he]
    exact d.continuous.comp qd.continuous
  have hf : q0 ∘ g = q0 ∘ fun x => x + 1 := by
    funext x
    have hp := hd (WithTips.core x)
    rw [hg] at hp
    have h : q0 (x + 1) = q0 x := by
      simpa [add_comm] using q2 1 x
    exact (WithTips.core.inj hp).trans h.symm
  have h0 : g 0 = (0 : ℝ) + 1 := by
    simpa using WithTips.core.inj ((hg 0).symm.trans h01)
  have hg_shift := qk.eq_of_comp_eq hg_cont (continuous_id.add continuous_const) hf 0 h0
  have hCore (x : ℝ) : d (WithTips.core x) = WithTips.core (x + 1) := by
    have h := congrFun hg_shift x
    change g x = x + 1 at h
    rw [hg, h]
  have hTip (r : ℝ) : d (WithTips.tip 1 r) = WithTips.tip 2 r := by
    cases h : d (WithTips.tip 1 r) with
    | core x =>
      have hp := hd (WithTips.tip 1 r)
      rw [h] at hp
      cases hp
    | tip i s =>
      have hp := hd (WithTips.tip 1 r)
      rw [h] at hp
      have hrs : s = r := (WithTips.tip.inj hp).2
      subst s
      have hspec : WithTips.tip (a := q4) (b := q1) 1 r ⤳ WithTips.core (q4 1) :=
        (qb 1 r (q4 1)).mpr rfl
      have him := hspec.map d.continuous
      rw [h, hCore] at him
      have hi := (qb i r (q4 1 + 1)).mp him
      have hi' : (i : ℝ) = 2 := by norm_num [q4] at hi ⊢; exact hi.symm
      have : i = 2 := by exact_mod_cast hi'
      subst i
      rfl
  
  let W : Set Total := patch ({q4 2}ᶜ ∩ {q1 2}ᶜ)
    (fun i => if i = 2 then ∅ else univ)
  have hW : IsOpen W := by
    refine q6.mpr ⟨isOpen_compl_singleton.inter isOpen_compl_singleton, ?_, ?_⟩
    · intro i hi
      by_cases he : i = 2
      · subst i
        exact (hi.1 rfl).elim
      · simp [he]
    · intro i hi
      by_cases he : i = 2
      · subst i
        exact (hi.2 rfl).elim
      · simp [he]
  have hmem : WithTips.core (q1 1) ∈ d ⁻¹' W := by
    rw [mem_preimage, hCore]
    change q1 1 + 1 ≠ q4 2 ∧ q1 1 + 1 ≠ q1 2
    norm_num [q4, q1, q5, Equiv.swap_apply_def]
  have hc : {r | WithTips.tip (a := q4) (b := q1) 1 r ∉ d ⁻¹' W}.Countable :=
    (hW.preimage d.continuous).2.2 1 hmem
  exact Set.not_countable_univ (α := ℝ) (hc.mono fun r _ => by simp [W, hTip])

end IrregularCover

open IrregularCover in
theorem OMA.solution : type_of% @OMA.S_mo_496618.main := by
  let hY : SimplyConnectedSpace Total := qs q4 q1
  have hX : PathConnectedSpace Base := q9.pathConnectedSpace qf.continuous
  exact ⟨Base, Total, inferInstance, inferInstance, hX, hY,
    projection, q9, qf, qh⟩
