import OMAStatements.S_mo_413215

open OMA.S_mo_413215

namespace OMA.P_mo_413215

lemma openM_u : IsOpen ({M.u} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl rfl)

lemma openM_v : IsOpen ({M.v} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (Or.inl rfl))

lemma openM_au : IsOpen ({M.a, M.u} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (Or.inr (Or.inl rfl)))

lemma openM_vb : IsOpen ({M.v, M.b} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

lemma openM_uxv : IsOpen ({M.u, M.x, M.v} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

lemma closed_a : IsClosed ({Lambda.a} : Set Lambda) := by
  have h : IsOpen ({Lambda.b, Lambda.center} : Set Lambda) :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (Or.inr rfl))
  have e : ({Lambda.a} : Set Lambda) = ({Lambda.b, Lambda.center} : Set Lambda)ᶜ := by
    ext z; cases z <;> simp
  rw [e]; exact h.isClosed_compl

lemma closed_b : IsClosed ({Lambda.b} : Set Lambda) := by
  have h : IsOpen ({Lambda.a, Lambda.center} : Set Lambda) :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (Or.inl rfl))
  have e : ({Lambda.b} : Set Lambda) = ({Lambda.a, Lambda.center} : Set Lambda)ᶜ := by
    ext z; cases z <;> simp
  rw [e]; exact h.isClosed_compl

lemma collapse_cont : Continuous collapse := by
  refine continuous_generateFrom_iff.2 ?_
  intro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl
  · convert openM_uxv using 1
    ext z; cases z <;> simp [collapse]
  · convert openM_au.union openM_uxv using 1
    ext z; cases z <;> simp [collapse]
  · convert openM_vb.union openM_uxv using 1
    ext z; cases z <;> simp [collapse]

lemma exists_top {A : Type} [TopologicalSpace A] (C : Set A) (hC : IsClosed C) :
    ∃ t : A → M, Continuous t ∧ (∀ p ∈ C, t p = M.x) ∧ (∀ p, p ∉ C → t p = M.u) := by
  classical
  refine ⟨fun p => if p ∈ C then M.x else M.u, continuous_generateFrom_iff.2 ?_,
    fun p hp => if_pos hp, fun p hp => if_neg hp⟩
  intro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · convert hC.isOpen_compl using 1
    ext p; by_cases hp : p ∈ C <;> simp [hp]
  · convert (isOpen_empty : IsOpen (∅ : Set A)) using 1
    ext p; by_cases hp : p ∈ C <;> simp [hp]
  · convert hC.isOpen_compl using 1
    ext p; by_cases hp : p ∈ C <;> simp [hp]
  · convert (isOpen_empty : IsOpen (∅ : Set A)) using 1
    ext p; by_cases hp : p ∈ C <;> simp [hp]
  · convert (isOpen_univ : IsOpen (Set.univ : Set A)) using 1
    ext p; by_cases hp : p ∈ C <;> simp [hp]

lemma closed_of_lift {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [T2Space B] (i : A → B) (hi : Continuous i)
    (hL : LiftProperty i collapse) : Topology.IsClosedEmbedding i := by
  classical
  have key1 : ∀ C : Set A, IsClosed C → ∃ l : B → M, Continuous l ∧
      (∀ p ∈ C, l (i p) = M.x) ∧ (∀ p, p ∉ C → l (i p) = M.u) := by
    intro C hC
    obtain ⟨t, ht, h1, h2⟩ := exists_top C hC
    have hcm : collapse ∘ t = (fun _ : B => Lambda.center) ∘ i := by
      funext p
      by_cases hp : p ∈ C
      · simp [Function.comp, h1 p hp, collapse]
      · simp [Function.comp, h2 p hp, collapse]
    obtain ⟨l, hl, hli, -⟩ := hL t (fun _ => Lambda.center) ht continuous_const hcm
    exact ⟨l, hl, fun p hp => (congrFun hli p).trans (h1 p hp),
      fun p hp => (congrFun hli p).trans (h2 p hp)⟩
  have hinj : Function.Injective i := by
    intro p q hpq
    by_contra hne
    obtain ⟨l, -, h1, h2⟩ := key1 {q} isClosed_singleton
    have e1 := h1 q (Set.mem_singleton q)
    have e2 := h2 p (by simpa using hne)
    rw [hpq, e1] at e2
    cases e2
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hi hinj ?_
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  by_cases hr : y ∈ Set.range i
  · obtain ⟨q, rfl⟩ := hr
    have hq : q ∉ C := fun hq => hy ⟨q, hq, rfl⟩
    obtain ⟨l, hl, h1, h2⟩ := key1 C hC
    refine ⟨l ⁻¹' {M.u}, ?_, openM_u.preimage hl, h2 q hq⟩
    rintro z hz ⟨p, hp, rfl⟩
    have e := h1 p hp
    simp [e] at hz
  · have hbc : Continuous (fun z : B => if z = y then Lambda.a else Lambda.center) := by
      refine continuous_generateFrom_iff.2 ?_
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl
      · convert (isOpen_compl_singleton : IsOpen ({y}ᶜ : Set B)) using 1
        ext z; by_cases hz : z = y <;> simp [hz]
      · convert (isOpen_univ : IsOpen (Set.univ : Set B)) using 1
        ext z; by_cases hz : z = y <;> simp [hz]
      · convert (isOpen_compl_singleton : IsOpen ({y}ᶜ : Set B)) using 1
        ext z; by_cases hz : z = y <;> simp [hz]
    have hcm : collapse ∘ (fun _ : A => M.x) =
        (fun z : B => if z = y then Lambda.a else Lambda.center) ∘ i := by
      funext p
      have hne : i p ≠ y := fun h => hr ⟨p, h⟩
      simp [Function.comp, collapse, hne]
    obtain ⟨l, hl, hli, hlb⟩ := hL _ _ continuous_const hbc hcm
    have hy' : collapse (l y) = Lambda.a := by simpa using congrFun hlb y
    have hla : l y = M.a := by
      cases h : l y <;> first | rfl | (rw [h] at hy'; simp [collapse] at hy')
    refine ⟨l ⁻¹' {M.a, M.u}, ?_, openM_au.preimage hl, by simp [hla]⟩
    rintro z hz ⟨p, hp, rfl⟩
    have e : l (i p) = M.x := congrFun hli p
    simp [e] at hz

lemma build {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (i : A → B) (top : A → M) (bottom : B → Lambda) (hb : Continuous bottom)
    (hc : ∀ p, bottom (i p) = collapse (top p)) (U V : Set B)
    (hU : IsOpen U) (hV : IsOpen V)
    (fa : ∀ y, bottom y = Lambda.a → y ∈ U)
    (fb : ∀ y, bottom y = Lambda.b → y ∈ V)
    (fc : ∀ y, y ∈ U → y ∈ V → False)
    (fU : ∀ p, top p = M.u → i p ∈ U)
    (fV : ∀ p, top p = M.v → i p ∈ V)
    (nU : ∀ p, i p ∈ U → (top p = M.a ∨ top p = M.u))
    (nV : ∀ p, i p ∈ V → (top p = M.v ∨ top p = M.b)) :
    ∃ lift : B → M, Continuous lift ∧ lift ∘ i = top ∧ collapse ∘ lift = bottom := by
  classical
  obtain ⟨l, hl⟩ : ∃ l : B → M, ∀ y, l y =
      if y ∈ U then (if bottom y = Lambda.a then M.a else M.u)
      else if y ∈ V then (if bottom y = Lambda.b then M.b else M.v) else M.x :=
    ⟨_, fun _ => rfl⟩
  have cA := (closed_a.preimage hb).isOpen_compl
  have cB := (closed_b.preimage hb).isOpen_compl
  refine ⟨l, continuous_generateFrom_iff.2 ?_, ?_, ?_⟩
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · convert hU.inter cA using 1
      ext y
      have h1 := fa y; have h2 := fb y; have h3 := fc y
      clear fa fb fc fU fV nU nV hc
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_insert_iff, hl]
      by_cases k1 : y ∈ U <;> by_cases k2 : y ∈ V <;> by_cases k3 : bottom y = Lambda.a <;>
        by_cases k4 : bottom y = Lambda.b <;> simp_all
    · convert hV.inter cB using 1
      ext y
      have h1 := fa y; have h2 := fb y; have h3 := fc y
      clear fa fb fc fU fV nU nV hc
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_insert_iff, hl]
      by_cases k1 : y ∈ U <;> by_cases k2 : y ∈ V <;> by_cases k3 : bottom y = Lambda.a <;>
        by_cases k4 : bottom y = Lambda.b <;> simp_all
    · convert hU using 1
      ext y
      have h1 := fa y; have h2 := fb y; have h3 := fc y
      clear fa fb fc fU fV nU nV hc
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_insert_iff, hl]
      by_cases k1 : y ∈ U <;> by_cases k2 : y ∈ V <;> by_cases k3 : bottom y = Lambda.a <;>
        by_cases k4 : bottom y = Lambda.b <;> simp_all
    · convert hV using 1
      ext y
      have h1 := fa y; have h2 := fb y; have h3 := fc y
      clear fa fb fc fU fV nU nV hc
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_insert_iff, hl]
      by_cases k1 : y ∈ U <;> by_cases k2 : y ∈ V <;> by_cases k3 : bottom y = Lambda.a <;>
        by_cases k4 : bottom y = Lambda.b <;> simp_all
    · convert cA.inter cB using 1
      ext y
      have h1 := fa y; have h2 := fb y; have h3 := fc y
      clear fa fb fc fU fV nU nV hc
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_insert_iff, hl]
      by_cases k1 : y ∈ U <;> by_cases k2 : y ∈ V <;> by_cases k3 : bottom y = Lambda.a <;>
        by_cases k4 : bottom y = Lambda.b <;> simp_all
  · funext p
    have h0 := hc p
    have h1 := fa (i p); have h2 := fb (i p); have h3 := fc (i p)
    have h4 := fU p; have h5 := fV p; have h6 := nU p; have h7 := nV p
    have h8 := hl (i p)
    clear fa fb fc fU fV nU nV hc hl
    simp only [Function.comp]
    cases k : top p <;> simp_all [collapse]
  · funext y
    have h1 := fa y; have h2 := fb y; have h3 := fc y
    have h8 := hl y
    clear fa fb fc fU fV nU nV hc hl
    simp only [Function.comp]
    cases k : bottom y <;> by_cases k1 : y ∈ U <;> by_cases k2 : y ∈ V <;>
      simp_all [collapse]

lemma lift_of_closed {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompletelyNormalSpace B] (i : A → B) (hi : Topology.IsClosedEmbedding i) :
    LiftProperty i collapse := by
  intro top bottom ht hb hcomm
  have hc : ∀ p, bottom (i p) = collapse (top p) := fun p => (congrFun hcomm p).symm
  have hinj := hi.injective
  obtain ⟨F1, cF1, mF1⟩ : ∃ F : Set B, IsClosed F ∧ ∀ y, y ∈ F ↔
      (bottom y = Lambda.a ∨ ∃ p, ¬ (top p = M.v ∨ top p = M.b) ∧ i p = y) :=
    ⟨bottom ⁻¹' {Lambda.a} ∪ i '' (top ⁻¹' {M.v, M.b})ᶜ,
      (closed_a.preimage hb).union (hi.isClosedMap _ (openM_vb.preimage ht).isClosed_compl),
      fun y => Iff.rfl⟩
  obtain ⟨F2, cF2, mF2⟩ : ∃ F : Set B, IsClosed F ∧ ∀ y, y ∈ F ↔
      (bottom y = Lambda.b ∨ ∃ p, ¬ (top p = M.a ∨ top p = M.u) ∧ i p = y) :=
    ⟨bottom ⁻¹' {Lambda.b} ∪ i '' (top ⁻¹' {M.a, M.u})ᶜ,
      (closed_b.preimage hb).union (hi.isClosedMap _ (openM_au.preimage ht).isClosed_compl),
      fun y => Iff.rfl⟩
  obtain ⟨S, mS⟩ : ∃ S : Set B, ∀ y, y ∈ S ↔
      (bottom y = Lambda.a ∨ ∃ p, top p = M.u ∧ i p = y) :=
    ⟨bottom ⁻¹' {Lambda.a} ∪ i '' (top ⁻¹' {M.u}), fun y => Iff.rfl⟩
  obtain ⟨T, mT⟩ : ∃ T : Set B, ∀ y, y ∈ T ↔
      (bottom y = Lambda.b ∨ ∃ p, top p = M.v ∧ i p = y) :=
    ⟨bottom ⁻¹' {Lambda.b} ∪ i '' (top ⁻¹' {M.v}), fun y => Iff.rfl⟩
  have SF1 : S ⊆ F1 := by
    intro y hy
    rw [mS] at hy
    rw [mF1]
    rcases hy with h | ⟨p, hp, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, by simp [hp], rfl⟩
  have TF2 : T ⊆ F2 := by
    intro y hy
    rw [mT] at hy
    rw [mF2]
    rcases hy with h | ⟨p, hp, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, by simp [hp], rfl⟩
  have d1 : ∀ y, y ∈ F1 → y ∈ T → False := by
    intro y h1 h2
    rw [mF1] at h1
    rw [mT] at h2
    rcases h1 with h1 | ⟨p, hp, rfl⟩ <;> rcases h2 with h2 | ⟨q, hq, hqp⟩
    · rw [h1] at h2; cases h2
    · subst hqp
      rw [hc, hq] at h1
      simp [collapse] at h1
    · rw [hc] at h2
      cases h : top p <;> simp_all [collapse]
    · have hqe := hinj hqp
      subst hqe
      exact hp (Or.inl hq)
  have d2 : ∀ y, y ∈ S → y ∈ F2 → False := by
    intro y h1 h2
    rw [mS] at h1
    rw [mF2] at h2
    rcases h1 with h1 | ⟨p, hp, rfl⟩ <;> rcases h2 with h2 | ⟨q, hq, hqp⟩
    · rw [h1] at h2; cases h2
    · subst hqp
      rw [hc] at h1
      cases h : top q <;> simp_all [collapse]
    · rw [hc, hp] at h2
      simp [collapse] at h2
    · have hqe := hinj hqp
      subst hqe
      exact hq (Or.inr hp)
  have hsep : SeparatedNhds S T :=
    separatedNhds_iff_disjoint.2 (CompletelyNormalSpace.completely_normal
      (Set.disjoint_left.2 fun y hy hT => d1 y (closure_minimal SF1 cF1 hy) hT)
      (Set.disjoint_left.2 fun y hS hy => d2 y hS (closure_minimal TF2 cF2 hy)))
  obtain ⟨U0, V0, hU0, hV0, SU0, TV0, dUV⟩ := hsep
  obtain ⟨U, hU, mU⟩ : ∃ U : Set B, IsOpen U ∧ ∀ y, y ∈ U ↔ (y ∈ U0 ∧ y ∉ F2) :=
    ⟨U0 ∩ F2ᶜ, hU0.inter cF2.isOpen_compl, fun y => Iff.rfl⟩
  obtain ⟨V, hV, mV⟩ : ∃ V : Set B, IsOpen V ∧ ∀ y, y ∈ V ↔ (y ∈ V0 ∧ y ∉ F1) :=
    ⟨V0 ∩ F1ᶜ, hV0.inter cF1.isOpen_compl, fun y => Iff.rfl⟩
  refine build i top bottom hb hc U V hU hV ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y h
    have hS : y ∈ S := (mS y).2 (Or.inl h)
    exact (mU y).2 ⟨SU0 hS, fun hF => d2 y hS hF⟩
  · intro y h
    have hT : y ∈ T := (mT y).2 (Or.inl h)
    exact (mV y).2 ⟨TV0 hT, fun hF => d1 y hF hT⟩
  · intro y h1 h2
    exact Set.disjoint_left.1 dUV ((mU y).1 h1).1 ((mV y).1 h2).1
  · intro p h
    have hS : i p ∈ S := (mS _).2 (Or.inr ⟨p, h, rfl⟩)
    exact (mU _).2 ⟨SU0 hS, fun hF => d2 _ hS hF⟩
  · intro p h
    have hT : i p ∈ T := (mT _).2 (Or.inr ⟨p, h, rfl⟩)
    exact (mV _).2 ⟨TV0 hT, fun hF => d1 _ hF hT⟩
  · intro p h
    by_contra hn
    exact ((mU _).1 h).2 ((mF2 _).2 (Or.inr ⟨p, hn, rfl⟩))
  · intro p h
    by_contra hn
    exact ((mV _).1 h).2 ((mF1 _).2 (Or.inr ⟨p, hn, rfl⟩))

lemma not_lift_proj : ¬ LiftProperty endInclusion projection := by
  classical
  intro h
  haveI : DiscreteTopology TwoPoint := ⟨rfl⟩
  obtain ⟨l, hl, hli, -⟩ := h
    (fun p => if p.1 = 0 then TwoPoint.zero else TwoPoint.one) (fun _ => ())
    continuous_of_discreteTopology continuous_const rfl
  have h0 := congrFun hli ⟨0, by simp⟩
  have h1 := congrFun hli ⟨1, by simp⟩
  have hconst : l 0 = l 1 := PreconnectedSpace.constant inferInstance hl
  simp [endInclusion] at h0 h1
  rw [h0, h1] at hconst
  cases hconst

lemma lift_end : LiftProperty endInclusion collapse :=
  lift_of_closed _ (IsClosed.isClosedEmbedding_subtypeVal
    (Set.toFinite ({0, 1} : Set ℝ)).isClosed)

end OMA.P_mo_413215

open OMA.P_mo_413215

theorem OMA.solution : type_of% @OMA.S_mo_413215.main := by
  refine ⟨collapse_cont, ?_, lift_end, not_lift_proj⟩
  intro A B _ _ _ _ _ i hi
  exact ⟨closed_of_lift i hi, lift_of_closed i⟩
