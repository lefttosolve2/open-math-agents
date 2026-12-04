import OMAStatements.S_mo_473053

open CategoryTheory ProfiniteGrp.ProfiniteCompletion
namespace OMA.S_mo_473053
abbrev F := FreeGroup (Fin 2)
abbrev G := GrpCat.of F
abbrev P := completion G
abbrev inc : F →* P := (eta G).hom
abbrev Word := List (Fin 2 × Bool)

noncomputable def extend {Q : ProfiniteGrp.{0}} (f : F →* Q) : P →ₜ* Q :=
  (lift (G := G) (P := Q) (GrpCat.ofHom f)).hom
@[simp] lemma extend_inc {Q : ProfiniteGrp.{0}} (f : F →* Q) (x : F) : extend f (inc x) = f x := by
  have h := lift_eta (G := G) (P := Q) (GrpCat.ofHom f)
  exact DFunLike.congr_fun (congrArg (fun k => GrpCat.Hom.hom k) h) x
noncomputable def disc (K : Type) [Group K] [Finite K] : ProfiniteGrp.{0} := by
  letI : TopologicalSpace K := ⊥
  letI : DiscreteTopology K := ⟨rfl⟩
  exact ProfiniteGrp.of K
noncomputable def ef {K : Type} [Group K] [Finite K] (f : F →* K) : P →* K := (extend (Q := disc K) f).toMonoidHom
@[simp] lemma ef_inc {K : Type} [Group K] [Finite K] (f : F →* K) (x : F) : ef f (inc x) = f x := extend_inc (Q := disc K) f x
lemma ef_cont {K : Type} [Group K] [Finite K] (f : F →* K) : @Continuous P K inferInstance ⊥ (ef f) := (extend (Q := disc K) f).continuous
lemma dense_closed (s : Set P) (hs : IsClosed s) (h : ∀ x : F, inc x ∈ s) (x : P) : x ∈ s :=
  closure_minimal (by rintro _ ⟨a, rfl⟩; exact h a) hs (denseRange G x)
lemma ef_unique {K : Type} [Group K] [Finite K] (f : P →* K) (hf : @Continuous P K inferInstance ⊥ f) : ef (f.comp inc) = f := by
  let : TopologicalSpace K := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  exact DFunLike.ext _ _ fun x => dense_closed _ (isClosed_eq (ef_cont _) hf) (by simp) x
lemma ef_post {K M : Type} [Group K] [Group M] [Finite K] [Finite M] (q : F →* K) (m : K →* M) : ef (m.comp q) = m.comp (ef q) := by
  let : TopologicalSpace K := ⊥
  let : TopologicalSpace M := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  have h : Continuous m := continuous_of_discreteTopology
  have he : (m.comp (ef q)).comp inc = m.comp q := DFunLike.ext _ _ fun x => by simp
  rw [← he, ef_unique _ (h.comp (ef_cont q))]
lemma finiteLaw {K : Type} [Group K] [Finite K] (q : F →* K) (p : K → Prop) (h : ∀ x : F, p (q x)) (z : P) : p (ef q z) := by
  let : TopologicalSpace K := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  exact dense_closed ((ef q) ⁻¹' {a | p a}) ((isClosed_discrete _).preimage (ef_cont q))
    (fun u => show p (ef q (inc u)) by rw [ef_inc]; exact h u) z
lemma sepPoint (x y : P) (h : x ≠ y) : ∃ (K : Type) (_ : Group K) (_ : Finite K) (q : F →* K), ef q x ≠ ef q y := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : FiniteIndexNormalSubgroup F, x.val i ≠ y.val i := by
    by_contra! hn
    exact h (Subtype.ext (funext hn))
  let q := (ProfiniteGrp.limitCone (diagram G)).π.app i
  let m : P →* F ⧸ i.toSubgroup := q.hom.toMonoidHom
  have hc : @Continuous P (F ⧸ i.toSubgroup) inferInstance ⊥ m := q.hom.continuous
  exact ⟨_, _, _, m.comp inc, by rw [ef_unique m hc]; exact hi⟩
lemma ef_comp {K : Type} [Group K] [Finite K] (k : F →* K) (r : P →ₜ* P) (x : P) :
    ef ((ef k).comp (r.toMonoidHom.comp inc)) x = ef k (r x) := by
  let : TopologicalSpace K := ⊥
  have hc : @Continuous P K inferInstance ⊥ ((ef k : P → K) ∘ (r : P → P)) := (ef_cont k).comp r.continuous
  exact DFunLike.congr_fun (ef_unique ((ef k).comp r.toMonoidHom) hc) x
set_option maxHeartbeats 1000000 in
lemma surj_inj (r : P →ₜ* P) (hr : Function.Surjective r) : Function.Injective r := by
  classical
  intro x y hxy
  by_contra hh
  obtain ⟨K, hK, hfin, q, hq⟩ := sepPoint x y hh
  let _ := hK
  let _ := hfin
  let : Finite (F →* K) := Finite.of_equiv (Fin 2 → K) FreeGroup.lift
  let T : (F →* K) → (F →* K) := fun k => (ef k).comp (r.toMonoidHom.comp inc)
  have ht (k : F →* K) (x : P) : ef (T k) x = ef k (r x) := ef_comp k r x
  have hinj : Function.Injective T := by
    intro a b hab
    apply DFunLike.ext
    intro u
    obtain ⟨z, hz⟩ := hr (inc u)
    have HH : ef (T a) z = ef (T b) z := congrArg (fun k : F →* K => ef k z) hab
    rwa [ht a z, ht b z, hz, ef_inc, ef_inc] at HH
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj q
  apply hq
  rw [← hk, ht, ht, hxy]
noncomputable abbrev extgen (s : Fin 2 → P) : P →ₜ* P := extend (FreeGroup.lift s)
lemma extgen_coe (r : P →ₜ* P) : extgen (fun a => r (inc (FreeGroup.of a))) = r := by
  refine DFunLike.ext _ _ fun x => dense_closed _ (isClosed_eq (extgen _).continuous r.continuous) ?_ x
  intro u
  change extend _ (inc u) = r (inc u)
  rw [extend_inc]
  exact DFunLike.congr_fun (FreeGroup.ext_hom _ (r.toMonoidHom.comp inc) (by simp)) u
set_option maxHeartbeats 1000000 in
lemma eval_cont (x : P) : Continuous fun s : Fin 2 → P => extgen s x := by
  classical
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  let q : P →* F ⧸ i.toSubgroup := ((ProfiniteGrp.limitCone (diagram G)).π.app i).hom.toMonoidHom
  have hq : @Continuous P (F ⧸ i.toSubgroup) inferInstance ⊥ q := ((ProfiniteGrp.limitCone (diagram G)).π.app i).hom.continuous
  let : TopologicalSpace (F ⧸ i.toSubgroup) := ⊥
  let : DiscreteTopology (F ⧸ i.toSubgroup) := ⟨rfl⟩
  change Continuous fun s : Fin 2 → P => q (extgen s x)
  let g : (Fin 2 → F ⧸ i.toSubgroup) → F ⧸ i.toSubgroup := fun t => ef (FreeGroup.lift t) x
  have hg : Continuous g := continuous_of_discreteTopology
  have hh : Continuous fun s : Fin 2 → P => fun a => q (s a) := continuous_pi fun a => hq.comp (continuous_apply a)
  have hEq (s : Fin 2 → P) : q (extgen s x) = g (fun a => q (s a)) := by
    have he : (q.comp (extgen s).toMonoidHom).comp inc = FreeGroup.lift (fun a => q (s a)) := by
      apply FreeGroup.ext_hom
      intro a
      change q (extend (FreeGroup.lift s) (inc (FreeGroup.of a))) = _
      simp
    have hc : @Continuous P (F ⧸ i.toSubgroup) inferInstance ⊥ ((q : P → F ⧸ i.toSubgroup) ∘ (extgen s : P → P)) := hq.comp (extgen s).continuous
    have h := ef_unique (q.comp (extgen s).toMonoidHom) hc
    rw [he] at h
    exact (DFunLike.congr_fun h x).symm
  rw [show (fun s : Fin 2 → P => q (extgen s x)) = g ∘ (fun s a => q (s a)) from funext hEq]
  exact hg.comp hh
set_option maxHeartbeats 4000000 in
lemma exists_retract (f : P →ₜ* P) (x : P) (hx : f x = x) :
    ∃ r : P →ₜ* P, (∀ y, r (r y) = r y) ∧ r x = x ∧ Set.range r ⊆ Set.range f := by
  let S : Set (Fin 2 → P) := {s | extgen s x = x ∧ ∀ a, s a ∈ Set.range f}
  have hR : IsClosed (Set.range f) := (isCompact_range f.continuous).isClosed
  have h1 : IsClosed {s : Fin 2 → P | ∀ a, s a ∈ Set.range f} := by
    rw [show {s : Fin 2 → P | ∀ a, s a ∈ Set.range f} = ⋂ a, (fun s => s a) ⁻¹' Set.range f by ext s; simp]
    exact isClosed_iInter fun a => hR.preimage (continuous_apply a)
  have hclosed : IsClosed S := (isClosed_eq (eval_cont x) continuous_const).inter h1
  have hrange (s : Fin 2 → P) (hs : s ∈ S) (y : P) : extgen s y ∈ Set.range f := by
    apply dense_closed _ (hR.preimage (extgen s).continuous)
    intro u
    change extend (FreeGroup.lift s) (inc u) ∈ Set.range f
    rw [extend_inc]
    change (FreeGroup.lift s) u ∈ f.toMonoidHom.range
    exact (FreeGroup.range_lift_le fun _ ⟨a, ha⟩ => ha ▸ hs.2 a) ⟨u, rfl⟩
  let : TopologicalSpace (Function.End P) := inferInstanceAs (TopologicalSpace (P → P))
  let : T2Space (Function.End P) := inferInstanceAs (T2Space (P → P))
  let C : Set (Function.End P) := (fun s => (extgen s : P → P)) '' S
  have hC : IsCompact C := hclosed.isCompact.image (continuous_pi eval_cont)
  have hm : C.Nonempty := by
    let s : Fin 2 → P := fun a => f (inc (FreeGroup.of a))
    have hs : extgen s = f := extgen_coe f
    exact ⟨(f : P → P), s, ⟨hs.symm ▸ hx, fun a => ⟨_, rfl⟩⟩, congrArg DFunLike.coe hs⟩
  have hmul : ∀ a ∈ C, ∀ b ∈ C, a * b ∈ C := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    let r := (extgen s).comp (extgen t)
    let u := fun a => r (inc (FreeGroup.of a))
    have hu : extgen u = r := extgen_coe r
    refine ⟨u, ⟨?_, fun a => hrange s hs _⟩, congrArg DFunLike.coe hu⟩
    show extgen u x = x
    rw [hu]
    change extgen s (extgen t x) = x
    rw [ht.1, hs.1]
  obtain ⟨_, ⟨s, hs, rfl⟩, hid⟩ := exists_idempotent_in_compact_subsemigroup
    (M := Function.End P) (fun r => continuous_pi fun y => continuous_apply (r y)) C hm hC hmul
  exact ⟨extgen s, fun y => congrFun hid y, hs.1, fun _ ⟨y, hy⟩ => hy ▸ hrange s hs y⟩

lemma word_pos (a : Fin 2) (l : Word) : FreeGroup.mk ((a, true) :: l) = FreeGroup.of a * FreeGroup.mk l := rfl
lemma word_neg (a : Fin 2) (l : Word) : FreeGroup.mk ((a, false) :: l) = (FreeGroup.of a)⁻¹ * FreeGroup.mk l := rfl
lemma finiteModel {Y : Type} (q : F →* Equiv.Perm Y) (b : Y) (W : Finset Word) :
    ∃ (X : Type) (_ : Finite X) (p : F →* Equiv.Perm X) (c : X) (i : X → Y),
      Function.Injective i ∧ i c = b ∧ ∀ l ∈ W, i (p (FreeGroup.mk l) c) = q (FreeGroup.mk l) b := by
  classical
  let S := insert b (W.biUnion fun l => (l.tails.toFinset).image fun t => q (FreeGroup.mk t) b)
  let X := {y : Y // y ∈ S}
  let c : X := ⟨b, Finset.mem_insert_self ..⟩
  have H (l : Word) (hl : l ∈ W) (t : Word) (ht : t <:+ l) : q (FreeGroup.mk t) b ∈ S := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image.mpr ⟨t, by simpa using ht, rfl⟩⟩
  have hp (a : Fin 2) : ∃ σ : Equiv.Perm X, ∀ x : X, ∀ hx : q (FreeGroup.of a) x.val ∈ S, σ x = ⟨q (FreeGroup.of a) x.val, hx⟩ := by
    let D := {x : X // q (FreeGroup.of a) x.val ∈ S}
    let f : D → X := Subtype.val
    let g : D → X := fun x => ⟨q (FreeGroup.of a) x.val.val, x.prop⟩
    let : Finite X := Finite.of_fintype X
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g Subtype.val_injective (by
      intro x y h
      exact Subtype.ext (Subtype.ext ((q (FreeGroup.of a)).injective (congrArg Subtype.val h))))
    exact ⟨σ, fun x hx => hσ ⟨x, hx⟩⟩
  choose σ hσ using hp
  let p : F →* Equiv.Perm X := FreeGroup.lift σ
  refine ⟨X, Finite.of_fintype X, p, c, Subtype.val, Subtype.val_injective, rfl, ?_⟩
  intro l hl
  suffices ∀ t : Word, ∀ ht : t <:+ l, p (FreeGroup.mk t) c = ⟨q (FreeGroup.mk t) b, H l hl t ht⟩ by
    exact congrArg Subtype.val (this l List.suffix_rfl)
  intro t
  induction t with
  | nil => intro; apply Subtype.ext; change (p 1 c).val = q 1 b; simp [c]
  | cons u t ih =>
    intro ht
    have htt : t <:+ l := (List.suffix_cons u t).trans ht
    have ht' := ih htt
    rcases u with ⟨a, s⟩
    cases s
    · apply (σ a).injective
      have he : q (FreeGroup.of a) (q (FreeGroup.mk ((a, false) :: t)) b) = q (FreeGroup.mk t) b := by simp [word_neg]
      rw [show p (FreeGroup.mk ((a, false) :: t)) c = (σ a)⁻¹ (p (FreeGroup.mk t) c) by simp [p, word_neg]]
      rw [show σ a ((σ a)⁻¹ (p (FreeGroup.mk t) c)) = p (FreeGroup.mk t) c from Equiv.apply_symm_apply _ _,
        ht', hσ a _ (he ▸ H l hl t htt)]
      exact Subtype.ext he.symm
    · rw [show p (FreeGroup.mk ((a, true) :: t)) c = σ a (p (FreeGroup.mk t) c) by simp [p, word_pos], ht']
      have he : q (FreeGroup.mk ((a, true) :: t)) b = q (FreeGroup.of a) (q (FreeGroup.mk t) b) := by simp [word_pos]
      rw [hσ a _ (he ▸ H l hl _ ht)]
      exact Subtype.ext he.symm
lemma separateSubgroup (f : F →* F) (g : F) (hg : g ∉ f.range) :
    ∃ (X : Type) (_ : Finite X) (p : F →* Equiv.Perm X) (c : X), (∀ x, p (f x) c = c) ∧ p g c ≠ c := by
  classical
  let Y := F ⧸ f.range
  let q : F →* Equiv.Perm Y := MulAction.toPermHom F Y
  let b : Y := QuotientGroup.mk 1
  have he (x : F) : q x b = b ↔ x ∈ f.range := by
    change (QuotientGroup.mk (x * 1) : Y) = QuotientGroup.mk 1 ↔ _
    rw [QuotientGroup.eq]
    simp
  obtain ⟨l, rfl⟩ : ∃ l : Word, FreeGroup.mk l = g := Quot.exists_rep g
  choose t ht using fun a : Fin 2 => Quot.exists_rep (f (FreeGroup.of a))
  let W : Finset Word := insert l (Finset.univ.image t)
  obtain ⟨X, hX, p, c, i, hI, hi, h⟩ := finiteModel q b W
  refine ⟨X, hX, p, c, ?_, ?_⟩
  · intro x
    refine FreeGroup.induction_on x (by simp) ?_ ?_ ?_
    · intro a
      apply hI
      have h' := h (t a) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ a)))
      rw [show FreeGroup.mk (t a) = f (FreeGroup.of a) from ht a, (he _).mpr ⟨_, rfl⟩, ← hi] at h'
      exact h'
    · intro a ha
      simp only [map_inv]
      exact (p (f (FreeGroup.of a))).injective (by simpa using ha.symm)
    · intro x y hx hy
      simp [hx, hy]
  · intro hh
    have h' := h l (Finset.mem_insert_self ..)
    exact hg ((he _).mp (by simpa [hh, hi] using h'.symm))
lemma inc_inj : Function.Injective inc := by
  refine (injective_iff_map_eq_one inc).2 fun g hg => ?_
  by_contra hn
  have hn' : g ∉ (1 : F →* F).range := by simpa using hn
  obtain ⟨X, hX, p, c, _, hp⟩ := separateSubgroup 1 g hn'
  let _ := hX
  apply hp
  rw [← ef_inc p g, hg, map_one]
  rfl
set_option maxHeartbeats 1000000 in
lemma fromProfinite (w : F) : IsProfiniteTestElement P (inc w) → IsTestElement w := by
  intro h f hf
  let r := extend (Q := P) (inc.comp f)
  have hr (x : F) : r (inc x) = inc (f x) := extend_inc (inc.comp f) x
  have hbij := h r ((hr w).trans (congrArg inc hf))
  constructor
  · intro x y he
    exact inc_inj (hbij.1 ((hr x).trans ((congrArg inc he).trans (hr y).symm)))
  · intro y
    by_contra hn
    obtain ⟨X, hX, p, c, hp, hpy⟩ := separateSubgroup f y hn
    let _ := hX
    let : TopologicalSpace (Equiv.Perm X) := ⊥
    let : DiscreteTopology (Equiv.Perm X) := ⟨rfl⟩
    have HC : IsClosed {u : P | ef p (r u) c = c} :=
      (isClosed_discrete {σ : Equiv.Perm X | σ c = c}).preimage ((ef_cont p).comp r.continuous)
    obtain ⟨u, hu⟩ := hbij.2 (inc y)
    have H := dense_closed _ HC (fun v => show ef p (r (inc v)) c = c by rw [hr, ef_inc]; exact hp v) u
    change ef p (r u) c = c at H
    rw [hu, ef_inc] at H
    exact hpy H

section
variable {X : Type} (q : F →* Equiv.Perm X) (b : X) (w : Word)
abbrev state (l : Word) := q (FreeGroup.mk l) b
def visited (v : X) : Prop := ∃ l : Word, l <:+ w ∧ state q b l = v
noncomputable def rep (v : X) : F := by
  classical
  exact if v = b then 1 else if h : visited q b w v then FreeGroup.mk h.choose else 1
lemma rep_base : rep q b w b = 1 := by simp [rep]
lemma rep_exists (v : X) (hv : visited q b w v) : ∃ l : Word, l <:+ w ∧ state q b l = v ∧ rep q b w v = FreeGroup.mk l := by
  classical
  by_cases he : v = b
  · subst v
    exact ⟨[], List.nil_suffix, by change q 1 b = b; simp, rep_base ..⟩
  · exact ⟨hv.choose, hv.choose_spec.1, hv.choose_spec.2, by simp [rep, he, hv]⟩
abbrev hop (a : Fin 2) (v : X) := q (FreeGroup.of a) v
noncomputable def edge (a : Fin 2) (v : X) : F := (rep q b w (hop q a v))⁻¹ * FreeGroup.of a * rep q b w v
def core : Subgroup F := Subgroup.closure {g | ∃ a v, visited q b w v ∧ visited q b w (hop q a v) ∧ g = edge q b w a v}
lemma edge_mem (a : Fin 2) (v : X) (hv : visited q b w v) (hu : visited q b w (hop q a v)) : edge q b w a v ∈ core q b w :=
  Subgroup.subset_closure ⟨a, v, hv, hu, rfl⟩
noncomputable def diff (l : Word) : F := (rep q b w (state q b l))⁻¹ * FreeGroup.mk l
lemma diff_pos (a : Fin 2) (l : Word) : diff q b w ((a, true) :: l) = edge q b w a (state q b l) * diff q b w l := by
  have hs : state q b ((a, true) :: l) = hop q a (state q b l) := by simp [state, word_pos, hop]
  unfold diff edge
  rw [hs, word_pos]
  group
lemma diff_neg (a : Fin 2) (l : Word) : diff q b w ((a, false) :: l) = (edge q b w a (state q b ((a, false) :: l)))⁻¹ * diff q b w l := by
  have hs : hop q a (state q b ((a, false) :: l)) = state q b l := by simp [state, word_neg, hop]
  unfold diff edge
  rw [hs, word_neg]
  group
lemma diff_mem (l : Word) (hl : l <:+ w) : diff q b w l ∈ core q b w := by
  induction l with
  | nil =>
    have he : state q b [] = b := by change q 1 b = b; simp
    simp [diff, he, rep_base, ← FreeGroup.one_eq_mk]
  | cons u l ih =>
    have htl := (List.suffix_cons u l).trans hl
    rcases u with ⟨a, s⟩
    cases s
    · rw [diff_neg]
      apply (core q b w).mul_mem _ (ih htl)
      apply (core q b w).inv_mem
      exact edge_mem q b w a _ ⟨_, hl, rfl⟩ (by refine ⟨l, htl, ?_⟩; simp [state, hop, word_neg])
    · rw [diff_pos]
      apply (core q b w).mul_mem _ (ih htl)
      exact edge_mem q b w a _ ⟨_, htl, rfl⟩ (by refine ⟨_, hl, ?_⟩; simp [state, hop, word_pos])
variable {K : Type} [Group K]
noncomputable def label (h : core q b w →* K) (a : Fin 2) (v : X) : K := by
  classical
  exact if he : edge q b w a v ∈ core q b w then h ⟨_, he⟩ else 1
noncomputable def skew (h : core q b w →* K) (a : Fin 2) : Equiv.Perm (X × K) where
  toFun z := (hop q a z.1, label q b w h a z.1 * z.2)
  invFun z := let v := (q (FreeGroup.of a))⁻¹ z.1; (v, (label q b w h a v)⁻¹ * z.2)
  left_inv z := by simp [hop]
  right_inv z := by simp [hop]
noncomputable def action (h : core q b w →* K) := FreeGroup.lift (skew q b w h)
lemma action_word (h : core q b w →* K) (l : Word) (hl : l <:+ w) (k : K) :
    action q b w h (FreeGroup.mk l) (b, k) = (state q b l, h ⟨_, diff_mem q b w l hl⟩ * k) := by
  induction l with
  | nil =>
    have he : state q b [] = b := by change q 1 b = b; simp
    have hd : (⟨diff q b w [], diff_mem q b w [] hl⟩ : core q b w) = 1 := by
      apply Subtype.ext
      simp [diff, he, rep_base, ← FreeGroup.one_eq_mk]
    rw [he, hd, map_one, one_mul]
    change action q b w h 1 (b, k) = (b, k)
    simp
  | cons u l ih =>
    have htl := (List.suffix_cons u l).trans hl
    rcases u with ⟨a, s⟩
    cases s
    · have hs : hop q a (state q b ((a, false) :: l)) = state q b l := by simp [state, hop, word_neg]
      have he := edge_mem q b w a _ ⟨_, hl, rfl⟩ (hs ▸ (show visited q b w (state q b l) from ⟨_, htl, rfl⟩))
      have hd : (⟨diff q b w ((a, false) :: l), diff_mem q b w _ hl⟩ : core q b w) =
          (⟨_, he⟩ : core q b w)⁻¹ * ⟨_, diff_mem q b w l htl⟩ := Subtype.ext (diff_neg ..)
      rw [word_neg, map_mul, map_inv, Equiv.Perm.mul_apply, ih htl, hd, map_mul, map_inv]
      rw [show action q b w h (FreeGroup.of a) = skew q b w h a from FreeGroup.lift_apply_of]
      have hv : (q (FreeGroup.of a))⁻¹ (state q b l) = state q b ((a, false) :: l) := by simp [state, word_neg]
      change (_, (label q b w h a ((q (FreeGroup.of a))⁻¹ (state q b l)))⁻¹ * _) = _
      simp [hv, label, he, mul_assoc]
    · have hs : state q b ((a, true) :: l) = hop q a (state q b l) := by simp [state, hop, word_pos]
      have he := edge_mem q b w a _ ⟨_, htl, rfl⟩ ⟨_, hl, hs⟩
      have hd : (⟨diff q b w ((a, true) :: l), diff_mem q b w _ hl⟩ : core q b w) =
          (⟨_, he⟩ : core q b w) * ⟨_, diff_mem q b w l htl⟩ := Subtype.ext (diff_pos ..)
      rw [word_pos, map_mul, Equiv.Perm.mul_apply, ih htl, hd, map_mul, hs]
      rw [show action q b w h (FreeGroup.of a) = skew q b w h a from FreeGroup.lift_apply_of]
      change (_, label q b w h a (state q b l) * _) = _
      simp [label, he, mul_assoc]
lemma action_shape (h : core q b w →* K) (g : F) (v : X) (k : K) :
    action q b w h g (v,k) = (q g v, (action q b w h g (v,1)).2 * k) := by
  revert v k
  refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
  · intro v k; simp
  · intro a v k; simp [action, skew]
  · intro a ih v k; simp [action, skew, Equiv.Perm.inv_def]
  · intro x y hx hy v k
    have H (t : K) : action q b w h (x*y) (v,t) =
        (q x (q y v), (action q b w h x (q y v, 1)).2 * ((action q b w h y (v,1)).2 * t)) := by
      rw [map_mul, Equiv.Perm.mul_apply, hy v t, hx]
    rw [H k, H 1]
    simp [mul_assoc]
lemma action_rep (h : core q b w →* K) (v : X) (hv : visited q b w v) (k : K) :
    action q b w h (rep q b w v) (b,k) = (v,k) := by
  obtain ⟨l, hl, hsv, hrv⟩ := rep_exists q b w v hv
  rw [hrv, action_word q b w h l hl, hsv]
  have he : (⟨diff q b w l, diff_mem q b w l hl⟩ : core q b w) = 1 := by
    apply Subtype.ext
    simp [diff, hsv, ← hrv]
  rw [he, map_one, one_mul]
lemma action_core (h : core q b w →* K) (z : core q b w) (k : K) : action q b w h z (b,k) = (b, h z * k) := by
  classical
  have H : ∀ g, ∀ hg : g ∈ core q b w, ∀ k, action q b w h g (b,k) = (b, h ⟨g,hg⟩ * k) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a,v,hv,hu,rfl⟩
      intro k
      simp only [edge, map_mul, map_inv, Equiv.Perm.mul_apply]
      rw [action_rep q b w h v hv]
      rw [show action q b w h (FreeGroup.of a) = skew q b w h a from FreeGroup.lift_apply_of]
      change (action q b w h (rep q b w (hop q a v)))⁻¹ (hop q a v, label q b w h a v * k) = _
      apply (action q b w h (rep q b w (hop q a v))).injective
      rw [show action q b w h (rep q b w (hop q a v))
        ((action q b w h (rep q b w (hop q a v)))⁻¹ (hop q a v, label q b w h a v * k)) = _ from Equiv.apply_symm_apply _ _, action_rep q b w h _ hu]
      simp [label, edge_mem q b w a v hv hu]
      rfl
    | one => intro k; change _ = (b, h 1 * k); simp
    | mul x y hx hy ihx ihy =>
      intro k
      have HH : (⟨x * y,(core q b w).mul_mem hx hy⟩ : core q b w) = (⟨x,hx⟩ : core q b w) * ⟨y,hy⟩ := rfl
      rw [map_mul, Equiv.Perm.mul_apply, ihy, ihx, HH, map_mul, mul_assoc]
    | inv x hx ih =>
      intro k
      have HH : (⟨x⁻¹,(core q b w).inv_mem hx⟩ : core q b w) = (⟨x,hx⟩ : core q b w)⁻¹ := rfl
      rw [map_inv, HH, map_inv]
      apply (action q b w h x).injective
      rw [show action q b w h x ((action q b w h x)⁻¹ (b,k)) = (b,k) from Equiv.apply_symm_apply _ _, ih]
      simp
  exact H z z.prop k
end

lemma finiteShape {X K : Type} [Finite X] [Group K] [Finite K]
    (q : F →* Equiv.Perm X) (p : F →* Equiv.Perm (X × K))
    (hs : ∀ (g : F) (v : X) (k : K), p g (v,k) = (q g v, (p g (v,1)).2 * k))
    (z : P) (v : X) (k : K) : ef p z (v,k) = (ef q z v, (ef p z (v,1)).2 * k) := by
  let t := q.prod p
  have H := finiteLaw t (fun m => m.2 (v,k) = (m.1 v, (m.2 (v,1)).2 * k)) (fun g => hs g v k) z
  have h1 : ef q = (MonoidHom.fst _ _).comp (ef t) := ef_post t (MonoidHom.fst _ _)
  have h2 : ef p = (MonoidHom.snd _ _).comp (ef t) := ef_post t (MonoidHom.snd _ _)
  rw [h1, h2]
  exact H
lemma finiteFiber {X K : Type} [Finite X] [Group K] [Finite K]
    (q : F →* Equiv.Perm X) (p : F →* Equiv.Perm (X × K))
    (hs : ∀ (g : F) (v : X) (k : K), p g (v,k) = (q g v, (p g (v,1)).2 * k))
    (r : P →ₜ* P) (b : X) (hr : ∀ z, ef q (r z) b = b)
    (L : Subgroup F) (h : L →* K) (hL : ∀ z : L, r (inc z) = inc z)
    (hp : ∀ z : L, p z (b,1) = (b,h z)) : ∃ f : F →* K, f.comp L.subtype = h := by
  let u : F →* Equiv.Perm (X × K) := (ef p).comp (r.toMonoidHom.comp inc)
  have H (g : F) (k : K) : u g (b,k) = (b,(u g (b,1)).2 * k) := by
    change ef p (r (inc g)) (b,k) = (b,(ef p (r (inc g)) (b,1)).2 * k)
    rw [finiteShape q p hs, hr]
  let f : F →* K := {
    toFun := fun g => (u g (b,1)).2
    map_one' := by simp
    map_mul' := by intro x y; change (u (x*y) (b,1)).2 = _; rw [map_mul, Equiv.Perm.mul_apply, H y 1, mul_one, H x] }
  refine ⟨f, DFunLike.ext _ _ fun g => ?_⟩
  change (ef p (r (inc g)) (b,1)).2 = h g
  rw [hL, ef_inc, hp]
def twist {A K : Type} [Group A] [Group K] (q q' : A →* K) : A →* Equiv.Perm K where
  toFun g := (Equiv.mulRight (q' g)⁻¹).trans (Equiv.mulLeft (q g))
  map_one' := by ext k; simp
  map_mul' := by intro x y; ext k; simp; group
lemma twist_one {A K : Type} [Group A] [Group K] (q q' : A →* K) (g : A) : twist q q' g 1 = 1 ↔ q g = q' g := by
  change q g * (1 * (q' g)⁻¹) = 1 ↔ _
  rw [one_mul]
  exact ⟨eq_of_mul_inv_eq_one, fun h => h ▸ mul_inv_cancel (q' g)⟩
set_option maxHeartbeats 1000000 in
lemma twist_cont {K : Type} [Group K] [Finite K] (p : F →* K) (r : P →ₜ* P) :
    @Continuous P (Equiv.Perm K) inferInstance ⊥ (twist (ef p) ((ef p).comp r.toMonoidHom)) := by
  let : TopologicalSpace K := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  let : TopologicalSpace (Equiv.Perm K) := ⊥
  let j : K × K → Equiv.Perm K := fun t => (Equiv.mulRight t.2⁻¹).trans (Equiv.mulLeft t.1)
  have hj : Continuous j := continuous_of_discreteTopology
  have hp : Continuous (ef p : P → K) := ef_cont p
  exact hj.comp (hp.prodMk (hp.comp r.continuous))
set_option maxHeartbeats 1000000 in
lemma separateFinite (r : P →ₜ* P) (y : P) (hy : y ≠ r y) (D : Finset F) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (q : F →* K), ef q y ≠ ef q (r y) ∧
      ∀ d ∈ D, ef q (inc d) = ef q (r (inc d)) → r (inc d) = inc d := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    obtain ⟨K,hK,hF,q,hq⟩ := sepPoint y (r y) hy
    exact ⟨K,hK,hF,q,hq,by simp⟩
  | insert a D ha ih =>
    obtain ⟨K,hK,hF,q,hq,hD⟩ := ih
    let _ := hK
    let _ := hF
    by_cases he : r (inc a) = inc a
    · exact ⟨K,hK,hF,q,hq,fun d hd h => (Finset.mem_insert.mp hd).elim (fun hda => hda.symm ▸ he) (fun ht => hD d ht h)⟩
    obtain ⟨M,hM,hMF,p,hp⟩ := sepPoint (inc a) (r (inc a)) (Ne.symm he)
    let _ := hM
    let _ := hMF
    let t := q.prod p
    have h1 : ef q = (MonoidHom.fst _ _).comp (ef t) := ef_post t (MonoidHom.fst _ _)
    have h2 : ef p = (MonoidHom.snd _ _).comp (ef t) := ef_post t (MonoidHom.snd _ _)
    refine ⟨K × M, inferInstance, inferInstance, t, ?_, ?_⟩
    · intro h
      apply hq
      rw [h1]
      exact congrArg Prod.fst h
    · intro d hd ht
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exfalso
        apply hp
        rw [h2]
        exact congrArg Prod.snd ht
      · apply hD d hd'
        rw [h1]
        exact congrArg Prod.fst ht

abbrev LiftAll (L : Subgroup F) := ∀ (K : Type) [Group K] [Finite K], Function.Surjective fun h : F →* K => h.comp L.subtype
lemma basisSmall (L : Subgroup F) (hL : LiftAll L) {K : Type} [Group K] [Finite K]
    (q q' : F →* K) (hne : q ≠ q') (hq : q.comp L.subtype = q'.comp L.subtype) : Subsingleton (IsFreeGroup.Generators L) := by
  classical
  constructor
  intro a b
  by_contra hab
  let g (i : IsFreeGroup.Generators L) : L := IsFreeGroup.of i
  let E (f : F →* K) : K × K := (f (g a), f (g b))
  have hE : Function.Surjective E := by
    intro t
    let v : IsFreeGroup.Generators L → K := fun i => if i = a then t.1 else t.2
    obtain ⟨f, hf⟩ := hL K (IsFreeGroup.lift v)
    refine ⟨f, Prod.ext ?_ ?_⟩
    · change f (g a) = t.1
      rw [show f (g a) = IsFreeGroup.lift v (g a) from DFunLike.congr_fun hf (g a)]
      simp [g, v]
    · change f (g b) = t.2
      rw [show f (g b) = IsFreeGroup.lift v (g b) from DFunLike.congr_fun hf (g b)]
      simp [g, v, Ne.symm hab]
  let e : (F →* K) ≃ K × K := FreeGroup.lift.symm.trans (finTwoArrowEquiv K)
  let : Finite (F →* K) := Finite.of_equiv (K × K) e.symm
  have hI := (hE.bijective_of_nat_card_le (Nat.card_congr e).le).injective
  exact hne (hI (Prod.ext (DFunLike.congr_fun hq (g a)) (DFunLike.congr_fun hq (g b))))
lemma liftFinite {A K : Type} [Group A] [Group K] (q : A →* K) (hq : Function.Surjective q) (f : F →* K) : ∃ g : F →* A, q.comp g = f := by
  choose v hv using fun i : Fin 2 => hq (f (FreeGroup.of i))
  exact ⟨FreeGroup.lift v, FreeGroup.ext_hom _ _ (by simpa using hv)⟩
lemma intSep (J : Subgroup (Multiplicative ℤ)) (hj : J ≠ ⊤) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (q : Multiplicative ℤ →* K),
      Function.Surjective q ∧ (∀ x ∈ J, q x = 1) ∧ q (Multiplicative.ofAdd 1) ≠ 1 := by
  classical
  obtain ⟨d, hd⟩ := IsCyclic.exists_generator (α := J)
  let c : ℤ := Multiplicative.toAdd (d : Multiplicative ℤ)
  have hn (hc : c = 1 ∨ c = -1) : False := by
    apply hj
    have hu : Multiplicative.ofAdd (1 : ℤ) ∈ J := by
      rcases hc with h | h
      · exact h ▸ d.prop
      · have h' := J.inv_mem d.prop
        change Multiplicative.ofAdd (-c) ∈ J at h'
        simpa [h] using h'
    apply top_unique
    intro x _
    have hx := J.zpow_mem hu (Multiplicative.toAdd x)
    convert hx using 1
    change Multiplicative.toAdd x = Multiplicative.toAdd x * 1
    simp
  let n : ℕ := if c = 0 then 2 else c.natAbs
  have hn2 : 2 ≤ n := by
    by_cases hz : c = 0
    · simp [n, hz]
    have h0 : c.natAbs ≠ 0 := by simpa using hz
    have h1 : c.natAbs ≠ 1 := fun h => hn (by simpa using (Int.natAbs_eq_iff.mp h))
    simp only [n, if_neg hz]
    omega
  let : NeZero n := ⟨by omega⟩
  let : Fact (1 < n) := ⟨hn2⟩
  let q : Multiplicative ℤ →* Multiplicative (ZMod n) := (Int.castAddHom (ZMod n)).toMultiplicative
  have he : q d = 1 := by
    change (c : ZMod n) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd c n).2
    by_cases hz : c = 0 <;> simp [n, hz]
  refine ⟨Multiplicative (ZMod n), inferInstance, Finite.of_fintype (ZMod n), q,
    fun z => ZMod.intCast_surjective (Multiplicative.toAdd z), ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := hd ⟨x, hx⟩
    have hk' : (d : Multiplicative ℤ) ^ k = x := congrArg Subtype.val hk
    rw [← hk', map_zpow, he, one_zpow]
  · intro hz
    have heq : ((1 : ℤ) : ZMod n) = 0 := hz
    exact (one_ne_zero : (1 : ZMod n) ≠ 0) (by simpa only [Int.cast_one] using heq)
lemma intRetract (L : Subgroup F) (hL : LiftAll L) (e : L ≃* Multiplicative ℤ) : ∃ f : F →* L, f.comp L.subtype = MonoidHom.id L := by
  let d := e.symm (Multiplicative.ofAdd 1)
  let ev : (F →* Multiplicative ℤ) →* Multiplicative ℤ := ⟨⟨fun h => h d, rfl⟩, fun _ _ => rfl⟩
  have hev : ev.range = ⊤ := by
    by_contra hn
    obtain ⟨K, hK, hF, q, hq, hq0, hq1⟩ := intSep ev.range hn
    let _ := hK
    let _ := hF
    obtain ⟨f, hf⟩ := hL K (q.comp e.toMonoidHom)
    obtain ⟨j, hj⟩ := liftFinite q hq f
    apply hq1
    have he : q (ev j) = q (Multiplicative.ofAdd 1) := by
      change (q.comp j) d = _
      rw [hj]
      simpa [d] using DFunLike.congr_fun hf d
    exact he.symm.trans (hq0 _ ⟨j, rfl⟩)
  obtain ⟨f, hf⟩ : Multiplicative.ofAdd (1 : ℤ) ∈ ev.range := by rw [hev]; trivial
  let m := e.symm.toMonoidHom.comp f
  refine ⟨m, DFunLike.ext _ _ fun x => ?_⟩
  have hx : ∃ n : ℤ, d ^ n = x := by
    refine ⟨Multiplicative.toAdd (e x), e.injective ?_⟩
    rw [map_zpow]
    change e (e.symm _) ^ _ = _
    rw [e.apply_symm_apply]
    change Multiplicative.toAdd (e x) * 1 = Multiplicative.toAdd (e x)
    simp
  have hd : (m.comp L.subtype) d = d := by
    change f (d : F) = _ at hf
    change e.symm (f (d : F)) = d
    rw [hf]
  obtain ⟨n, rfl⟩ := hx
  rw [map_zpow, hd, MonoidHom.id_apply]
lemma existenceRetraction (L : Subgroup F) (hL : LiftAll L)
    (hs : Subsingleton (IsFreeGroup.Generators L)) : ∃ f : F →* L, f.comp L.subtype = MonoidHom.id L := by
  classical
  let _ := hs
  by_cases h : Nonempty (IsFreeGroup.Generators L)
  · let : Unique (IsFreeGroup.Generators L) := ⟨⟨h.some⟩, fun _ => Subsingleton.elim _ _⟩
    exact intRetract L hL ((IsFreeGroup.toFreeGroup L).trans FreeGroup.mulEquivIntOfUnique)
  · let : IsEmpty (IsFreeGroup.Generators L) := not_nonempty_iff.mp h
    have hb : Subsingleton L := (IsFreeGroup.toFreeGroup L).injective.subsingleton
    exact ⟨1, DFunLike.ext _ _ fun _ => Subsingleton.elim _ _⟩

set_option maxHeartbeats 4000000 in
lemma fixedCore {K : Type} [Group K] [Finite K] (r : P →ₜ* P) (p : F →* K) (l : Word)
    (D : Finset F) (hD : ∀ d ∈ D, ef p (inc d) = ef p (r (inc d)) → r (inc d) = inc d)
    (hmem : ∀ u : Word, u <:+ l → ∀ v : Word, v <:+ l → ∀ a : Fin 2,
      (FreeGroup.mk u)⁻¹ * FreeGroup.of a * FreeGroup.mk v ∈ D) :
    let q := (twist (ef p) ((ef p).comp r.toMonoidHom)).comp inc
    ∀ g : core q (1 : K) l, r (inc g) = inc g := by
  dsimp only
  let q := (twist (ef p) ((ef p).comp r.toMonoidHom)).comp inc
  intro g
  have H : core q (1 : K) l ≤ (r.toMonoidHom.comp inc).eqLocus inc := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,v,hv,hu,rfl⟩
    obtain ⟨lv, hlv, hsv, hrv⟩ := rep_exists q (1 : K) l v hv
    obtain ⟨lu, hlu, hsu, hru⟩ := rep_exists q (1 : K) l (hop q a v) hu
    have hd : edge q (1 : K) l a v ∈ D := by rw [edge, hrv, hru]; exact hmem lu hlu lv hlv a
    have hEq : q (edge q (1 : K) l a v) 1 = 1 := by
      rw [edge, hrv, hru]
      simp only [map_mul, map_inv, Equiv.Perm.mul_apply]
      change (q (FreeGroup.mk lu))⁻¹ (hop q a (state q (1 : K) lv)) = 1
      rw [hsv, ← hsu]
      exact Equiv.symm_apply_apply _ _
    exact hD _ hd ((twist_one (ef p) ((ef p).comp r.toMonoidHom) _).1 hEq)
  exact H g.prop

set_option maxHeartbeats 4000000 in
lemma toProfinite (w : F) (hw : IsTestElement w) : IsProfiniteTestElement P (inc w) := by
  classical
  intro f hf
  have hsurj : Function.Surjective f := by
    by_contra hn
    obtain ⟨y, hy⟩ := not_forall.mp hn
    obtain ⟨r, hr, hrw, hsub⟩ := exists_retract f (inc w) hf
    have hy' : y ≠ r y := fun he => hy (hsub ⟨y, he.symm⟩)
    obtain ⟨l, rfl⟩ : ∃ l : Word, FreeGroup.mk l = w := Quot.exists_rep w
    let S : Finset F := l.tails.toFinset.image FreeGroup.mk
    let D : Finset F := S.biUnion fun u => (Finset.univ : Finset (Fin 2)).biUnion fun a => S.image fun v => u⁻¹ * FreeGroup.of a * v
    obtain ⟨K,hK,hFin,p,hp,hD⟩ := separateFinite r y hy' D
    let _ := hK
    let _ := hFin
    let p' : F →* K := (ef p).comp (r.toMonoidHom.comp inc)
    let Q : P →* Equiv.Perm K := twist (ef p) ((ef p).comp r.toMonoidHom)
    let q := Q.comp inc
    have hQ : ef q = Q := ef_unique Q (twist_cont p r)
    have fixq (z : P) (hz : r z = z) : Q z 1 = 1 := (twist_one (ef p) ((ef p).comp r.toMonoidHom) z).2 (by change ef p z = ef p (r z); rw [hz])
    let L := core q (1 : K) l
    have hwL : FreeGroup.mk l ∈ L := by
      have hh := diff_mem q (1 : K) l l List.suffix_rfl
      have he : state q (1 : K) l = 1 := fixq _ hrw
      simpa [diff, he, rep_base] using hh
    have hm (u : Word) (hu : u <:+ l) : FreeGroup.mk u ∈ S := Finset.mem_image.mpr ⟨u, by simpa using hu, rfl⟩
    have hfix : ∀ g : L, r (inc g) = inc g := fixedCore r p l D hD (fun u hu v hv a =>
      Finset.mem_biUnion.mpr ⟨_, hm u hu, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image.mpr ⟨_, hm v hv, rfl⟩⟩⟩)
    have hL : LiftAll L := by
      intro M hM hMF h
      let _ := hM
      let _ := hMF
      exact finiteFiber q (action q (1 : K) l h) (action_shape q (1 : K) l h) r 1
        (fun z => by rw [hQ]; exact fixq _ (hr z)) L h hfix
        (fun g => by simpa using action_core q (1 : K) l h g 1)
    have hne : p ≠ p' := by
      intro he
      have hpp : ef p' y = ef p (r y) := ef_comp p r y
      exact hp ((congrArg (fun m : F →* K => ef m y) he).trans hpp)
    have hrestr : p.comp L.subtype = p'.comp L.subtype := by
      apply DFunLike.ext
      intro g
      change p g = ef p (r (inc g))
      rw [hfix, ef_inc]
    obtain ⟨j,hj⟩ := existenceRetraction L hL (basisSmall L hL p p' hne hrestr)
    let k := L.subtype.comp j
    have hk : k (FreeGroup.mk l) = FreeGroup.mk l := congrArg Subtype.val (DFunLike.congr_fun hj (⟨_, hwL⟩ : L))
    apply hne
    apply DFunLike.ext
    intro z
    obtain ⟨u,hu⟩ := (hw k hk).2 z
    rw [← hu]
    exact DFunLike.congr_fun hrestr (j u)
  exact ⟨surj_inj f hsurj, hsurj⟩
end OMA.S_mo_473053
open OMA.S_mo_473053
theorem OMA.solution : type_of% @OMA.S_mo_473053.main := by
  intro w
  exact ⟨toProfinite w, fromProfinite w⟩
