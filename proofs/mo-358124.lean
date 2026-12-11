import OMAStatements.S_mo_358124
import Mathlib

-- Problem: mo-358124
-- Upstream: https://mathoverflow.net/questions/358124
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_358124
open OMA.S_mo_358124
open Filter
noncomputable section
open Classical
abbrev PG := OMA.S_mo_358124.ProfiniteGrp

instance grp (G : PG) : Group G.carrier :=
  @Group.ofLeftAxioms G.carrier ⟨G.mul⟩ ⟨G.inv⟩ ⟨G.one⟩ G.mul_assoc G.one_mul G.inv_mul_cancel

def sub (G : PG) (H : G.carrier → Prop) (h : IsSubgroup G H) : Subgroup G.carrier :=
  { carrier := H, mul_mem' := h.2.1 _ _, one_mem' := h.1, inv_mem' := h.2.2 _ }

def norm (G : PG) (N : G.carrier → Prop) (h : G.IsOpenNormal N) : Subgroup G.carrier :=
  sub G N ⟨G.openNormal_one h, fun _ _ => G.openNormal_mul h, fun _ => G.openNormal_inv h⟩

instance normNormal (G : PG) (N : G.carrier → Prop) (h : G.IsOpenNormal N) :
    (norm G N h).Normal :=
  ⟨fun _a ha g => G.openNormal_conj h g ha⟩

theorem eq_act_inv {G : PG} {Y : ProFinGSet G} (g : G.carrier) (y : Y.carrier) :
    Y.act g⁻¹ (Y.act g y) = y := by
  rw [← Y.act_mul]
  change Y.act (g⁻¹ * g) y = y
  rw [inv_mul_cancel]
  exact Y.act_one y

theorem act_one' {G : PG} (Y : ProFinGSet G) (y : Y.carrier) : Y.act 1 y = y :=
  Y.act_one y

theorem act_mul' {G : PG} (Y : ProFinGSet G) (a b : G.carrier) (y : Y.carrier) :
    Y.act (a * b) y = Y.act a (Y.act b y) := Y.act_mul a b y

theorem stab_sub (G : PG) (Y : ProFinGSet G) (y : Y.carrier) :
    IsSubgroup G (Stab G Y y) := by
  refine ⟨Y.act_one y, ?_, ?_⟩
  · intro a b ha hb
    change Y.act a y = y at ha
    change Y.act b y = y at hb
    change Y.act (a * b) y = y
    rw [act_mul', hb, ha]
  · intro a ha
    change Y.act a y = y at ha
    change Y.act a⁻¹ y = y
    -- avoid rewriting RHS simultaneously
    exact congrArg (Y.act a⁻¹) ha |>.symm.trans (eq_act_inv a y)

theorem discrete_open (G : PG) (D : DiscreteGSet G) (y : D.carrier) :
    IsOpenSubgroup G (fun g => D.act g y = y) := by
  refine ⟨⟨D.act_one y, ?_, ?_⟩, D.continuous y⟩
  · intro a b ha hb
    rw [D.act_mul, hb, ha]
  · intro a ha
    have h : D.act a⁻¹ (D.act a y) = y := by
      rw [← D.act_mul]
      change D.act (a⁻¹ * a) y = y
      rw [inv_mul_cancel]
      exact D.act_one y
    rw [ha] at h
    exact h

theorem ultraFinite {A B : Type} [Finite B] (u : Ultrafilter A) (f : A → B) :
    ∃ b, ∀ᶠ a in (u : Filter A), f a = b := by
  obtain ⟨b, hb⟩ := Ultrafilter.eq_pure_of_finite (u.map f)
  refine ⟨b, ?_⟩
  have h : {x : B | x = b} ∈ (u.map f : Ultrafilter B) := by
    rw [hb]
    simp
  change f ⁻¹' {x : B | x = b} ∈ (u : Filter A)
  apply Filter.mem_map.mp
  rw [← Ultrafilter.coe_map]
  exact h

theorem ultraClass {A : Type} (u : Ultrafilter A) (R : A → A → Prop)
    (h : ∃ n : Nat, ∃ q : A → Fin n, Function.Surjective q ∧ ∀ a b, q a = q b ↔ R a b) :
    ∃ a, ∀ᶠ b in (u : Filter A), R a b := by
  obtain ⟨n, q, hs, hq⟩ := h
  obtain ⟨i, hi⟩ := ultraFinite u q
  obtain ⟨a, ha⟩ := hs i
  refine ⟨a, hi.mono fun b hb => (hq a b).mp (ha.trans hb.symm)⟩

theorem gLimit (G : PG) (u : Ultrafilter G.carrier) :
    ∃ g, ∀ N, G.IsOpenNormal N → ∀ᶠ a in (u : Filter G.carrier), N (g⁻¹ * a) := by
  have hex : ∀ N, G.IsOpenNormal N → ∃ a, ∀ᶠ b in (u : Filter G.carrier), N (a⁻¹ * b) :=
    fun N h => ultraClass u _ (G.openNormal_finIndex h)
  choose f hf using hex
  have compat : ∀ N₁ (h₁ : G.IsOpenNormal N₁) N₂ (h₂ : G.IsOpenNormal N₂),
      (∀ x, N₁ x → N₂ x) → N₂ (G.mul (G.inv (f N₁ h₁)) (f N₂ h₂)) := by
    intro N₁ h₁ N₂ h₂ hle
    obtain ⟨b, hb₁, hb₂⟩ := ((hf N₁ h₁).and (hf N₂ h₂)).exists
    obtain ⟨n, q, _, hq⟩ := G.openNormal_finIndex h₂
    exact (hq _ _).mp (((hq _ _).mpr (hle _ hb₁)).trans ((hq _ _).mpr hb₂).symm)
  obtain ⟨g, hg⟩ := G.complete f compat
  refine ⟨g, fun N h => (hf N h).mono fun a ha => ?_⟩
  obtain ⟨n, q, _, hq⟩ := G.openNormal_finIndex h
  exact (hq _ _).mp (((hq _ _).mpr (hg N h)).trans ((hq _ _).mpr ha))

theorem yLimit {G : PG} (Y : ProFinGSet G) (u : Ultrafilter Y.carrier) :
    ∃ y, ∀ R, Y.IsOpenRel R → ∀ᶠ z in (u : Filter Y.carrier), R y z := by
  have hex : ∀ R, Y.IsOpenRel R → ∃ y, ∀ᶠ z in (u : Filter Y.carrier), R y z :=
    fun R h => ultraClass u R (Y.openRel_finQuot h)
  choose f hf using hex
  obtain ⟨y, hy⟩ := Y.complete f (by
    intro R₁ h₁ R₂ h₂ hle
    obtain ⟨z, hz₁, hz₂⟩ := ((hf R₁ h₁).and (hf R₂ h₂)).exists
    exact Y.openRel_trans h₂ (hle _ _ hz₁) (Y.openRel_symm h₂ hz₂))
  exact ⟨y, fun R h => (hf R h).mono fun z hz => Y.openRel_trans h (hy R h) hz⟩

theorem ultraOfFIP {A : Type} {S : Set (Set A)}
    (hf : ∀ t ⊆ S, t.Finite → (⋂₀ t).Nonempty) :
    ∃ u : Ultrafilter A, ∀ s ∈ S, s ∈ (u : Filter A) := by
  let : (Filter.generate S).NeBot := Filter.generate_neBot_iff.mpr hf
  exact ⟨Ultrafilter.of (Filter.generate S), fun s hs =>
    Ultrafilter.of_le _ (Filter.mem_generate_of_mem hs)⟩

theorem ultraDirected {A I : Type} (P : I → A → Prop) (h : ∀ i, ∃ a, P i a)
    (hi : Nonempty I) (hd : ∀ i j, ∃ k, ∀ a, P k a → P i a ∧ P j a) :
    ∃ u : Ultrafilter A, ∀ i, ∀ᶠ a in (u : Filter A), P i a := by
  let S : Set (Set A) := Set.range fun i => {a | P i a}
  obtain ⟨u, hu⟩ := ultraOfFIP (S := S) (by
    intro t hts hfin
    have aux : ∃ i, ∀ a, P i a → a ∈ ⋂₀ t := by
      induction t, hfin using Set.Finite.induction_on with
      | empty =>
        exact ⟨hi.some, by simp⟩
      | @insert s t hst hfin ih =>
        obtain ⟨i, rfl⟩ := hts (Set.mem_insert s t)
        obtain ⟨j, hj⟩ := ih (fun x hx => hts (Set.mem_insert_of_mem _ hx))
        obtain ⟨k, hk⟩ := hd i j
        exact ⟨k, fun a ha => Set.mem_sInter.mpr fun x hx =>
          (Set.mem_insert_iff.mp hx).elim (fun e => e ▸ (hk a ha).1)
            (fun hx' => Set.mem_sInter.mp (hj a (hk a ha).2) x hx')⟩
    obtain ⟨i, hi⟩ := aux
    obtain ⟨a, ha⟩ := h i
    exact ⟨a, hi a ha⟩)
  exact ⟨u, fun i => hu _ ⟨i, rfl⟩⟩


theorem gLimitAct {G : PG} (Y : ProFinGSet G) (u : Ultrafilter G.carrier)
    (g : G.carrier) (hg : ∀ N, G.IsOpenNormal N → ∀ᶠ a in (u : Filter G.carrier), N (g⁻¹ * a))
    (y : Y.carrier) (R : Y.carrier → Y.carrier → Prop) (hR : Y.IsOpenRel R) :
    ∀ᶠ a in (u : Filter G.carrier), R (Y.act g y) (Y.act a y) := by
  obtain ⟨N, hN, hact⟩ := Y.openRel_contAct hR
  apply (hg N hN).mono
  intro a ha
  have h := Y.openRel_equivariant hR g (hact _ y ha)
  rw [← act_mul', mul_inv_cancel_left] at h
  exact Y.openRel_symm hR h

theorem connected_iff {G : PG} (Y : ProFinGSet G) :
    IsConnected Y ↔ Nonempty Y.carrier ∧ ∀ y₁ y₂, ∃ g, Y.act g y₁ = y₂ := by
  constructor
  · rintro ⟨hne, hc⟩
    refine ⟨hne, fun y₁ y₂ => ?_⟩
    let I := {R : Y.carrier → Y.carrier → Prop // Y.IsOpenRel R}
    obtain ⟨u, hu⟩ := ultraDirected (I := I) (fun i g => i.1 (Y.act g y₁) y₂)
      (fun i => hc _ i.2 _ _) ⟨⟨_, Y.openRel_univ⟩⟩
      (fun i j => ⟨⟨_, Y.openRel_inter i.2 j.2⟩, fun _ h => h⟩)
    obtain ⟨g, hg⟩ := gLimit G u
    refine ⟨g, Y.separated _ _ fun R hR => ?_⟩
    obtain ⟨a, ha, hb⟩ := ((gLimitAct Y u g hg y₁ R hR).and (hu ⟨R,hR⟩)).exists
    exact Y.openRel_trans hR ha hb
  · rintro ⟨hne, hc⟩
    exact ⟨hne, fun R hR y z => by
      obtain ⟨g, hg⟩ := hc y z
      exact ⟨g, hg ▸ Y.openRel_refl hR _⟩⟩

theorem stab_closed {G : PG} (Y : ProFinGSet G) (y : Y.carrier) :
    IsClosedSubgroup G (Stab G Y y) := by
  refine ⟨stab_sub G Y y, ?_⟩
  intro g hg
  apply Y.separated
  intro R hR
  obtain ⟨N,hN,ha⟩ := Y.openRel_contAct hR
  obtain ⟨h,hh,hn⟩ := hg N hN
  change N (g⁻¹ * h) at hn
  have he := Y.openRel_equivariant hR g (ha _ y hn)
  rw [← act_mul', mul_inv_cancel_left] at he
  change Y.act h y = y at hh
  rw [hh] at he
  exact Y.openRel_symm hR he

theorem orbit_surj {G : PG} (Y : ProFinGSet G) (hc : IsConnected Y) (y : Y.carrier) :
    Function.Surjective (fun g => Y.act g y) := (connected_iff Y).mp hc |>.2 y

theorem orbit_eq {G : PG} (Y : ProFinGSet G) (y : Y.carrier) (a b : G.carrier) :
    Y.act a y = Y.act b y ↔ Stab G Y y (a⁻¹ * b) := by
  change _ ↔ Y.act (a⁻¹ * b) y = y
  rw [act_mul']
  constructor
  · intro h
    rw [← h, eq_act_inv]
  · intro h
    have h' := congrArg (Y.act a) h
    rw [← act_mul', mul_inv_cancel, act_one'] at h'
    exact h'.symm

theorem equiv_cont {G : PG} (Y₁ Y₂ : ProFinGSet G) (y : Y₁.carrier)
    (hs : Function.Surjective (fun g => Y₁.act g y)) (f : Y₁.carrier → Y₂.carrier)
    (hf : ∀ g z, f (Y₁.act g z) = Y₂.act g (f z)) :
    ∀ R, Y₂.IsOpenRel R → Y₁.IsOpenRel (fun a b => R (f a) (f b)) := by
  intro R hR
  have hex : ∃ S, Y₁.IsOpenRel S ∧ ∀ g, S (Y₁.act g y) y → R (Y₂.act g (f y)) (f y) := by
    by_contra h
    push Not at h
    let I := {S : Y₁.carrier → Y₁.carrier → Prop // Y₁.IsOpenRel S}
    obtain ⟨u, hu⟩ := ultraDirected (I := I)
      (fun i g => i.1 (Y₁.act g y) y ∧ ¬ R (Y₂.act g (f y)) (f y))
      (fun i => h _ i.2) ⟨⟨_, Y₁.openRel_univ⟩⟩
      (fun i j => ⟨⟨_, Y₁.openRel_inter i.2 j.2⟩, fun _ hh => ⟨⟨hh.1.1,hh.2⟩,⟨hh.1.2,hh.2⟩⟩⟩)
    obtain ⟨g,hg⟩ := gLimit G u
    have hfix : Y₁.act g y = y := Y₁.separated _ _ fun S hS => by
      obtain ⟨a,ha,hb⟩ := ((gLimitAct Y₁ u g hg y S hS).and (hu ⟨S,hS⟩)).exists
      exact Y₁.openRel_trans hS ha hb.1
    have hfix' : Y₂.act g (f y) = f y := (hf g y).symm.trans (congrArg f hfix)
    obtain ⟨a,ha,hb⟩ := ((gLimitAct Y₂ u g hg (f y) R hR).and (hu ⟨_,Y₁.openRel_univ⟩)).exists
    rw [hfix'] at ha
    exact hb.2 (Y₂.openRel_symm hR ha)
  obtain ⟨S,hS,himp⟩ := hex
  refine Y₁.openRel_superset hS ?_ (fun z => Y₂.openRel_refl hR _) (Y₂.openRel_symm hR)
    (Y₂.openRel_trans hR) ?_
  · intro a b hab
    obtain ⟨g,rfl⟩ := hs a
    obtain ⟨h,rfl⟩ := hs b
    have he := Y₁.openRel_equivariant hS h⁻¹ hab
    rw [← act_mul', eq_act_inv] at he
    have he' := Y₂.openRel_equivariant hR h (himp _ he)
    rw [← act_mul', mul_inv_cancel_left] at he'
    simpa only [hf] using he'
  · intro g a b hab
    rw [hf, hf]
    exact Y₂.openRel_equivariant hR g hab

theorem map_ext {G : PG} {Y₁ Y₂ : ProFinGSet G} (f h : ProFinGMap Y₁ Y₂)
    (he : f.toFun = h.toFun) : f = h := by
  cases f
  cases h
  cases he
  rfl

theorem map_unique {G : PG} {Y₁ Y₂ : ProFinGSet G} {y : Y₁.carrier}
    (hs : Function.Surjective (fun g => Y₁.act g y)) (f h : ProFinGMap Y₁ Y₂)
    (he : f.toFun y = h.toFun y) : f = h := by
  apply map_ext
  funext z
  obtain ⟨g,rfl⟩ := hs z
  rw [f.map_act, h.map_act, he]

def mkMap {G : PG} {Y₁ Y₂ : ProFinGSet G} (y : Y₁.carrier) (z : Y₂.carrier)
    (hs : Function.Surjective (fun g => Y₁.act g y))
    (hh : ∀ g, Stab G Y₁ y g → Stab G Y₂ z g) : ProFinGMap Y₁ Y₂ := by
  let f : Y₁.carrier → Y₂.carrier := fun a => Y₂.act (Classical.choose (hs a)) z
  have hf : ∀ g, f (Y₁.act g y) = Y₂.act g z := by
    intro g
    exact (orbit_eq Y₂ z _ _).mpr (hh _ ((orbit_eq Y₁ y _ _).mp (Classical.choose_spec (hs _))))
  have he : ∀ g a, f (Y₁.act g a) = Y₂.act g (f a) := by
    intro g a
    obtain ⟨h,rfl⟩ := hs a
    rw [← act_mul', hf, hf, act_mul']
  exact ⟨f, he, equiv_cont Y₁ Y₂ y hs f he⟩

theorem mkMap_point {G : PG} {Y₁ Y₂ : ProFinGSet G} (y : Y₁.carrier) (z : Y₂.carrier)
    (hs : Function.Surjective (fun g => Y₁.act g y))
    (hh : ∀ g, Stab G Y₁ y g → Stab G Y₂ z g) : (mkMap y z hs hh).toFun y = z := by
  change Y₂.act (Classical.choose (hs y)) z = z
  exact hh _ (Classical.choose_spec (hs y))

def idMap {G : PG} (Y : ProFinGSet G) : ProFinGMap Y Y :=
  ⟨id, fun _ _ => rfl, fun _ h => h⟩

def mkIso {G : PG} {Y₁ Y₂ : ProFinGSet G} (y : Y₁.carrier) (z : Y₂.carrier)
    (hs : Function.Surjective (fun g => Y₁.act g y)) (ht : Function.Surjective (fun g => Y₂.act g z))
    (hh : Stab G Y₁ y = Stab G Y₂ z) : ProFinGIso Y₁ Y₂ := by
  let f := mkMap y z hs (fun _g => hh ▸ id)
  let h := mkMap z y ht (fun g => hh.symm ▸ id)
  have hf : f.toFun y = z := mkMap_point _ _ _ _
  have hh' : h.toFun z = y := mkMap_point _ _ _ _
  have e₁ : proFinGMapComp h f = idMap Y₁ := map_unique hs _ _ (by change h.toFun (f.toFun y) = y; rw [hf,hh'])
  have e₂ : proFinGMapComp f h = idMap Y₂ := map_unique ht _ _ (by change f.toFun (h.toFun z) = z; rw [hh',hf])
  exact ⟨f,h,fun a => congrArg (fun m => m.toFun a) e₁,fun b => congrArg (fun m => m.toFun b) e₂⟩

theorem mkIso_point {G : PG} {Y₁ Y₂ : ProFinGSet G} (y : Y₁.carrier) (z : Y₂.carrier)
    (hs : Function.Surjective (fun g => Y₁.act g y)) (ht : Function.Surjective (fun g => Y₂.act g z))
    (hh : Stab G Y₁ y = Stab G Y₂ z) : (mkIso y z hs ht hh).toFun.toFun y = z :=
  mkMap_point _ _ _ (fun _g => hh ▸ id)

theorem map_stab {G : PG} {Y₁ Y₂ : ProFinGSet G} (f : ProFinGMap Y₁ Y₂) (y : Y₁.carrier) :
    ∀ g, Stab G Y₁ y g → Stab G Y₂ (f.toFun y) g := by
  intro g hg
  change Y₁.act g y = y at hg
  change Y₂.act g (f.toFun y) = f.toFun y
  rw [← f.map_act, hg]

def mapEquiv {G : PG} (Y₁ Y₂ : ProFinGSet G) (y : Y₁.carrier)
    (hs : Function.Surjective (fun g => Y₁.act g y)) :
    ProFinGMap Y₁ Y₂ ≃ {z : Y₂.carrier // ∀ h, Stab G Y₁ y h → Y₂.act h z = z} where
  toFun f := ⟨f.toFun y, map_stab f y⟩
  invFun z := mkMap y z.1 hs z.2
  left_inv _f := map_unique hs _ _ (mkMap_point _ _ _ _)
  right_inv z := Subtype.ext (mkMap_point _ _ _ z.2)


theorem finiteRel {A B : Type} (f : A → B) (hs : Function.Surjective f)
    (R : B → B → Prop) (hR : Equivalence R)
    {n : Nat} (q : A → Fin n) (hq : Function.Surjective q)
    (h : ∀ a b, q a = q b → R (f a) (f b)) :
    ∃ n : Nat, ∃ q : B → Fin n, Function.Surjective q ∧ ∀ a b, q a = q b ↔ R a b := by
  let S : Setoid B := ⟨R,hR⟩
  let pr : B → Quotient S := Quotient.mk S
  let v : Fin n → Quotient S := fun i => pr (f (Classical.choose (hq i)))
  have hv : Function.Surjective v := by
    intro b
    obtain ⟨z,rfl⟩ := Quotient.mk_surjective b
    obtain ⟨a,rfl⟩ := hs z
    refine ⟨q a, Quotient.sound ?_⟩
    exact h _ _ (Classical.choose_spec (hq (q a)))
  let := Finite.of_surjective v hv
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient S)
  exact ⟨m, e ∘ pr, e.surjective.comp Quotient.mk_surjective,
    fun a b => ⟨fun he => Quotient.exact (e.injective he), fun h => congrArg e (Quotient.sound h)⟩⟩

structure OpenActRel (G : PG) (A : Type) [MulAction G.carrier A] (R : A → A → Prop) : Prop where
  eqv : Equivalence R
  equiv : ∀ g : G.carrier, ∀ {a b}, R a b → R (g • a) (g • b)
  cont : ∃ N, G.IsOpenNormal N ∧ ∀ g : G.carrier, ∀ a : A, N g → R (g • a) a

theorem rel_act_finite (G : PG) (A : Type) [MulAction G.carrier A]
    (y : A) (hs : Function.Surjective (fun g : G.carrier => g • y))
    (R : A → A → Prop) (hR : OpenActRel G A R) :
    ∃ n : Nat, ∃ q : A → Fin n, Function.Surjective q ∧ ∀ a b, q a = q b ↔ R a b := by
  obtain ⟨N,hN,hc⟩ := hR.cont
  obtain ⟨n,q,hq,he⟩ := G.openNormal_finIndex hN
  apply finiteRel _ hs R hR.eqv q hq
  intro a b hab
  have hh := hR.equiv a (hc (a⁻¹ * b) y ((he a b).mp hab))
  rw [← mul_smul, mul_inv_cancel_left] at hh
  exact hR.eqv.symm hh

def nRel (G : PG) (A : Type) [MulAction G.carrier A] (N : G.carrier → Prop)
    (a b : A) : Prop :=
  ∃ n : G.carrier, N n ∧ n • a = b

theorem nRel_open (G : PG) (A : Type) [MulAction G.carrier A] (N : G.carrier → Prop)
    (hN : G.IsOpenNormal N) : OpenActRel G A (nRel G A N) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro a
    exact ⟨1,G.openNormal_one hN,one_smul _ _⟩
  · rintro a b ⟨n,hn,rfl⟩
    exact ⟨n⁻¹,G.openNormal_inv hN hn,inv_smul_smul _ _⟩
  · rintro a b c ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
    exact ⟨m * n,G.openNormal_mul hN hm hn,mul_smul _ _ _⟩
  · rintro g a b ⟨n,hn,rfl⟩
    refine ⟨g * n * g⁻¹,G.openNormal_conj hN g hn,?_⟩
    rw [mul_smul, inv_smul_smul, mul_smul]
  · exact ⟨N,hN,fun g a hg => ⟨g⁻¹,G.openNormal_inv hN hg,inv_smul_smul _ _⟩⟩

theorem rel_act_sep (G : PG) (A : Type) [MulAction G.carrier A]
    (y : A) (hs : Function.Surjective (fun g : G.carrier => g • y))
    (hc : IsClosedSubgroup G (fun g : G.carrier => g • y = y)) :
    ∀ a b, (∀ R, OpenActRel G A R → R a b) → a = b := by
  intro a b hab
  obtain ⟨g,rfl⟩ := hs a
  obtain ⟨h,rfl⟩ := hs b
  have hfix : (h⁻¹ * g) • y = y := hc.2 _ (by
    intro N hN
    obtain ⟨n,hn,he⟩ := hab _ (nRel_open G A N hN)
    refine ⟨h⁻¹ * n * g, ?_, ?_⟩
    · change (h⁻¹ * n * g) • y = y
      rw [mul_smul, mul_smul, he, inv_smul_smul]
    · change N ((h⁻¹ * g)⁻¹ * (h⁻¹ * n * g))
      have e : (h⁻¹ * g)⁻¹ * (h⁻¹ * n * g) = g⁻¹ * n * (g⁻¹)⁻¹ := by group
      rw [e]
      exact G.openNormal_conj hN _ hn)
  have h' := congrArg (fun a : A => h • a) hfix
  simpa only [mul_smul, smul_inv_smul] using h'

theorem rel_act_complete (G : PG) (A : Type) [MulAction G.carrier A]
    (y : A) (hs : Function.Surjective (fun g : G.carrier => g • y))
    (f : (R : A → A → Prop) → OpenActRel G A R → A)
    (hf : ∀ R₁ (h₁ : OpenActRel G A R₁) R₂ (h₂ : OpenActRel G A R₂),
      (∀ a b, R₁ a b → R₂ a b) → R₂ (f R₁ h₁) (f R₂ h₂)) :
    ∃ z : A, ∀ R (h : OpenActRel G A R), R z (f R h) := by
  let I := {R : A → A → Prop // OpenActRel G A R}
  have hu : OpenActRel G A (fun _ _ => True) :=
    ⟨⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ {_ _} _ => trivial,
      ⟨_,G.openNormal_univ,fun _ _ _ => trivial⟩⟩
  have hi : ∀ R S : I, OpenActRel G A (fun a b => R.1 a b ∧ S.1 a b) := by
    intro R S
    obtain ⟨N,hN,hc⟩ := R.2.cont
    obtain ⟨M,hM,hd⟩ := S.2.cont
    exact ⟨⟨fun a => ⟨R.2.eqv.refl a,S.2.eqv.refl a⟩,
      fun h => ⟨R.2.eqv.symm h.1,S.2.eqv.symm h.2⟩,
      fun h k => ⟨R.2.eqv.trans h.1 k.1,S.2.eqv.trans h.2 k.2⟩⟩,
      fun g {_ _} h => ⟨R.2.equiv g h.1,S.2.equiv g h.2⟩,
      ⟨_,G.openNormal_inter hN hM,fun g a hh => ⟨hc g a hh.1,hd g a hh.2⟩⟩⟩
  obtain ⟨u,hu'⟩ := ultraDirected (I := I) (fun i g => i.1 (g • y) (f i.1 i.2))
    (fun i => by obtain ⟨g,hg⟩ := hs (f i.1 i.2); exact ⟨g,by rw [show g • y = f i.1 i.2 from hg]; exact i.2.eqv.refl _⟩)
    ⟨⟨_,hu⟩⟩ (by
      intro i j
      refine ⟨⟨_,hi i j⟩,fun g hg => ?_⟩
      exact ⟨i.2.eqv.trans hg.1 (hf _ _ _ _ (fun _ _ hh => hh.1)),
        j.2.eqv.trans hg.2 (hf _ _ _ _ (fun _ _ hh => hh.2))⟩)
  obtain ⟨g,hg⟩ := gLimit G u
  refine ⟨g • y, fun R hR => ?_⟩
  obtain ⟨N,hN,hc⟩ := hR.cont
  obtain ⟨a,ha,hb⟩ := ((hg N hN).and (hu' ⟨R,hR⟩)).exists
  have he := hR.equiv g (hc (g⁻¹ * a) y ha)
  rw [← mul_smul, mul_inv_cancel_left] at he
  exact hR.eqv.trans (hR.eqv.symm he) hb

abbrev mkY (G : PG) (A : Type) [MulAction G.carrier A]
    (y : A) (hs : Function.Surjective (fun g : G.carrier => g • y))
    (hc : IsClosedSubgroup G (fun g : G.carrier => g • y = y)) : ProFinGSet G where
  carrier := A
  act := (· • ·)
  act_one := one_smul _
  act_mul := mul_smul
  IsOpenRel := OpenActRel G A
  openRel_refl h := h.eqv.refl
  openRel_symm h := h.eqv.symm
  openRel_trans h := h.eqv.trans
  openRel_equivariant h := h.equiv
  openRel_finQuot h := rel_act_finite G A y hs _ h
  openRel_contAct h := h.cont
  openRel_univ := ⟨⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ {_ _} _ => trivial,
      ⟨_,G.openNormal_univ,fun _ _ _ => trivial⟩⟩
  openRel_inter hR hS := by
    obtain ⟨N,hN,hc⟩ := hR.cont
    obtain ⟨M,hM,hd⟩ := hS.cont
    exact ⟨⟨fun a => ⟨hR.eqv.refl a,hS.eqv.refl a⟩,
      fun h => ⟨hR.eqv.symm h.1,hS.eqv.symm h.2⟩,
      fun h k => ⟨hR.eqv.trans h.1 k.1,hS.eqv.trans h.2 k.2⟩⟩,
      fun g {_ _} h => ⟨hR.equiv g h.1,hS.equiv g h.2⟩,
      ⟨_,G.openNormal_inter hN hM,fun g a hh => ⟨hc g a hh.1,hd g a hh.2⟩⟩⟩
  openRel_superset hR hle hre hsy htr heq := by
    obtain ⟨N,hN,hc⟩ := hR.cont
    exact ⟨⟨hre,hsy,htr⟩,heq,⟨N,hN,fun g a h => hle _ _ (hc g a h)⟩⟩
  separated := rel_act_sep G A y hs hc
  complete := rel_act_complete G A y hs

theorem mkY_connected (G : PG) (A : Type) [MulAction G.carrier A]
    (y : A) (hs : Function.Surjective (fun g : G.carrier => g • y))
    (hc : IsClosedSubgroup G (fun g : G.carrier => g • y = y)) :
    IsConnected (mkY G A y hs hc) := by
  apply (connected_iff _).mpr
  refine ⟨⟨y⟩,?_⟩
  intro a b
  change A at a b
  change ∃ g : G.carrier, g • a = b
  obtain ⟨g,rfl⟩ := hs a
  obtain ⟨h,rfl⟩ := hs b
  exact ⟨h * g⁻¹,by rw [mul_smul,inv_smul_smul]⟩

theorem closed_realized (G : PG) (H : G.carrier → Prop) (h : IsClosedSubgroup G H) :
    ∃ (Y : ProFinGSet G) (y : Y.carrier), IsConnected Y ∧ Stab G Y y = H := by
  let K := sub G H h.1
  let A := G.carrier ⧸ K
  let y : A := QuotientGroup.mk 1
  have he : ∀ g : G.carrier, g • y = (QuotientGroup.mk g : A) := by
    intro g
    change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
    rw [mul_one]
  have hs : Function.Surjective (fun g : G.carrier => g • y) := by
    intro a
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective a
    exact ⟨g,(he g).trans hg⟩
  have hstab : (fun g : G.carrier => g • y = y) = H := by
    funext g
    apply propext
    rw [he]
    change (QuotientGroup.mk g : A) = QuotientGroup.mk 1 ↔ H g
    rw [QuotientGroup.eq]
    change H (g⁻¹ * 1) ↔ H g
    rw [mul_one]
    exact ⟨fun hg => by have hh := h.1.2.2 _ hg; change H (g⁻¹)⁻¹ at hh; rwa [inv_inv] at hh,fun hg => h.1.2.2 _ hg⟩
  have hc : IsClosedSubgroup G (fun g : G.carrier => g • y = y) := hstab ▸ h
  exact ⟨mkY G A y hs hc,y,mkY_connected G A y hs hc,hstab⟩


theorem finite_open {G : PG} (Y : ProFinGSet G) (y : Y.carrier) (hc : IsConnected Y) :
    (∃ n : Nat, Nonempty (Y.carrier ≃ Fin n)) ↔ IsOpenSubgroup G (Stab G Y y) := by
  constructor
  · rintro ⟨n,⟨e⟩⟩
    let : Finite Y.carrier := Finite.of_injective e e.injective
    have he : Y.IsOpenRel Eq := by
      by_contra h
      have hex : ∀ R, Y.IsOpenRel R → ∃ a b, R a b ∧ a ≠ b := by
        intro R hR
        by_contra he
        push Not at he
        exact h (Y.openRel_superset hR he (fun _ => rfl) Eq.symm Eq.trans (fun _ => congrArg _))
      let I := {R : Y.carrier → Y.carrier → Prop // Y.IsOpenRel R}
      obtain ⟨u,hu⟩ := ultraDirected (I := I) (A := Y.carrier × Y.carrier)
        (fun i p => i.1 p.1 p.2 ∧ p.1 ≠ p.2)
        (fun i => by obtain ⟨a,b,h⟩ := hex _ i.2; exact ⟨(a,b),h⟩)
        ⟨⟨_,Y.openRel_univ⟩⟩ (fun i j => ⟨⟨_,Y.openRel_inter i.2 j.2⟩,fun _ hp => ⟨⟨hp.1.1,hp.2⟩,⟨hp.1.2,hp.2⟩⟩⟩)
      obtain ⟨p,hp⟩ := ultraFinite u id
      have hh : ∀ R, Y.IsOpenRel R → R p.1 p.2 ∧ p.1 ≠ p.2 := by
        intro R hR
        obtain ⟨q,hq,hqr⟩ := (hp.and (hu ⟨R,hR⟩)).exists
        change q = p at hq
        rwa [hq] at hqr
      exact (hh _ Y.openRel_univ).2 (Y.separated _ _ fun R hR => (hh R hR).1)
    obtain ⟨N,hN,ha⟩ := Y.openRel_contAct he
    exact ⟨stab_sub G Y y,N,hN,fun g hg => ha g y hg⟩
  · rintro ⟨_,N,hN,hh⟩
    obtain ⟨n,q,hq,he⟩ := G.openNormal_finIndex hN
    obtain ⟨m,f,hf,he'⟩ := finiteRel _ (orbit_surj Y hc y) Eq
      ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ q hq
      (fun a b hab => (orbit_eq Y y a b).mpr (hh _ ((he a b).mp hab)))
    exact ⟨m,⟨Equiv.ofBijective f ⟨fun a b h => (he' a b).mp h,hf⟩⟩⟩

theorem iso_ext {G : PG} {Y₁ Y₂ : ProFinGSet G} (f h : ProFinGIso Y₁ Y₂)
    (he : f.toFun = h.toFun) : f = h := by
  have hi : f.invFun = h.invFun := by
    apply map_ext
    funext z
    have hh := h.left_inv (f.invFun.toFun z)
    rw [← he, f.right_inv] at hh
    exact hh.symm
  cases f
  cases h
  cases he
  cases hi
  rfl

theorem iso_stab {G : PG} {Y₁ Y₂ : ProFinGSet G} (f : ProFinGIso Y₁ Y₂) (y : Y₁.carrier) :
    Stab G Y₁ y = Stab G Y₂ (f.toFun.toFun y) := by
  funext g
  apply propext
  refine ⟨map_stab f.toFun y g,fun hg => ?_⟩
  have h := map_stab f.invFun (f.toFun.toFun y) g hg
  rwa [f.left_inv] at h

theorem stab_conj {G : PG} (Y : ProFinGSet G) (y : Y.carrier) (g a : G.carrier) :
    Stab G Y (Y.act g⁻¹ y) a ↔ Stab G Y y (g * a * g⁻¹) := by
  change Y.act a (Y.act g⁻¹ y) = Y.act g⁻¹ y ↔ Y.act (g * a * g⁻¹) y = y
  rw [act_mul',act_mul']
  constructor
  · intro h
    rw [h,← act_mul',mul_inv_cancel,act_one']
  · intro h
    have he := congrArg (Y.act g⁻¹) h
    rw [eq_act_inv] at he
    exact he

theorem norm_iff {G : PG} (Y : ProFinGSet G) (y : Y.carrier) (g : G.carrier) :
    Normalizer G (Stab G Y y) g ↔ Stab G Y y = Stab G Y (Y.act g⁻¹ y) := by
  constructor
  · intro h
    funext a
    exact propext ((h a).trans (stab_conj Y y g a).symm)
  · intro h a
    exact (Iff.of_eq (congrFun h a)).trans (stab_conj Y y g a)

def autoOf {G : PG} (Y : ProFinGSet G) (y : Y.carrier) (hc : IsConnected Y)
    (g : {g : G.carrier // Normalizer G (Stab G Y y) g}) : ProFinGAut G Y :=
  mkIso y (Y.act g.1⁻¹ y) (orbit_surj Y hc y) (orbit_surj Y hc _) ((norm_iff Y y g.1).mp g.2)

theorem autoOf_eval {G : PG} (Y : ProFinGSet G) (y : Y.carrier) (hc : IsConnected Y)
    (g : {g : G.carrier // Normalizer G (Stab G Y y) g}) :
    (autoOf Y y hc g).toFun.toFun y = Y.act g.1⁻¹ y := mkIso_point _ _ _ _ _

theorem autoOf_surj {G : PG} (Y : ProFinGSet G) (y : Y.carrier) (hc : IsConnected Y) :
    Function.Surjective (autoOf Y y hc) := by
  intro f
  obtain ⟨g,hg⟩ := orbit_surj Y hc y (f.toFun.toFun y)
  change Y.act g y = f.toFun.toFun y at hg
  have hn : Normalizer G (Stab G Y y) g⁻¹ := (norm_iff Y y _).mpr (by
    rw [inv_inv,hg]
    exact iso_stab f y)
  refine ⟨⟨g⁻¹,hn⟩,iso_ext _ _ (map_unique (orbit_surj Y hc y) _ _ ?_)⟩
  rw [autoOf_eval]
  change Y.act (g⁻¹)⁻¹ y = _
  rw [inv_inv,hg]

theorem normalizer_mul {G : PG} {H : G.carrier → Prop} {a b : G.carrier}
    (ha : Normalizer G H a) (hb : Normalizer G H b) :
    Normalizer G H (a * b) := by
  intro g
  change H g ↔ H ((a * b) * g * (a * b)⁻¹)
  have he : (a * b) * g * (a * b)⁻¹ = a * (b * g * b⁻¹) * a⁻¹ := by group
  rw [he]
  exact (hb g).trans (ha _)

theorem autoOf_mul {G : PG} (Y : ProFinGSet G) (y : Y.carrier) (hc : IsConnected Y)
    (g h : {g : G.carrier // Normalizer G (Stab G Y y) g}) :
    autoOf Y y hc ⟨g.1 * h.1,normalizer_mul g.2 h.2⟩ = autComp (autoOf Y y hc g) (autoOf Y y hc h) := by
  apply iso_ext
  apply map_unique (orbit_surj Y hc y)
  change (autoOf Y y hc _).toFun.toFun y = (autoOf Y y hc g).toFun.toFun ((autoOf Y y hc h).toFun.toFun y)
  rw [autoOf_eval, autoOf_eval, ProFinGMap.map_act, autoOf_eval]
  change Y.act (g.1 * h.1)⁻¹ y = Y.act h.1⁻¹ (Y.act g.1⁻¹ y)
  rw [mul_inv_rev,act_mul']

theorem autoOf_eq {G : PG} (Y : ProFinGSet G) (y : Y.carrier) (hc : IsConnected Y)
    (g h : {g : G.carrier // Normalizer G (Stab G Y y) g}) :
    autoOf Y y hc g = autoOf Y y hc h ↔ Stab G Y y (g.1⁻¹ * h.1) := by
  have he : autoOf Y y hc g = autoOf Y y hc h ↔ Y.act g.1⁻¹ y = Y.act h.1⁻¹ y := by
    constructor
    · intro hh
      rw [← autoOf_eval Y y hc g, ← autoOf_eval Y y hc h, hh]
    · intro hh
      apply iso_ext
      apply map_unique (orbit_surj Y hc y)
      rw [autoOf_eval,autoOf_eval,hh]
  rw [he,orbit_eq,inv_inv]
  have h₁ : Stab G Y y (g.1⁻¹ * h.1) ↔ Stab G Y y (h.1 * g.1⁻¹) := by
    have hh := g.2 (g.1⁻¹ * h.1)
    change _ ↔ Stab G Y y (g.1 * (g.1⁻¹ * h.1) * g.1⁻¹) at hh
    simpa only [mul_inv_cancel_left] using hh
  have h₂ : (h.1 * g.1⁻¹)⁻¹ = g.1 * h.1⁻¹ := by group
  have hs := (stab_sub G Y y).2.2
  exact ⟨fun ha => h₁.mpr (by
    have hb := hs _ ha
    change Stab G Y y (g.1 * h.1⁻¹)⁻¹ at hb
    simpa only [mul_inv_rev,inv_inv] using hb),
    fun ha => by
      have hb := hs _ (h₁.mp ha)
      change Stab G Y y (h.1 * g.1⁻¹)⁻¹ at hb
      rwa [h₂] at hb⟩

theorem normal_norm {G : PG} {H : G.carrier → Prop} (h : IsClosedNormalSubgroup G H)
    (g : G.carrier) : Normalizer G H g := by
  intro a
  constructor
  · exact h.2 g a
  · intro ha
    have hh := h.2 (G.inv g) _ ha
    change H (g⁻¹ * (g * a * g⁻¹) * (g⁻¹)⁻¹) at hh
    have he : g⁻¹ * (g * a * g⁻¹) * (g⁻¹)⁻¹ = a := by group
    rwa [he] at hh

theorem galois_iff {G : PG} (Y : ProFinGSet G) (y : Y.carrier) (hc : IsConnected Y) :
    IsGaloisCovering G Y ↔ IsClosedNormalSubgroup G (Stab G Y y) := by
  constructor
  · rintro ⟨_,ha⟩
    refine ⟨stab_closed Y y,?_⟩
    intro g a hh
    obtain ⟨f,hf⟩ := ha y (Y.act g⁻¹ y)
    have he := iso_stab f y
    rw [hf] at he
    exact ((norm_iff Y y g).mpr he a).mp hh
  · intro hn
    refine ⟨hc,fun a b => ?_⟩
    obtain ⟨g,rfl⟩ := orbit_surj Y hc y a
    obtain ⟨h,rfl⟩ := orbit_surj Y hc y b
    refine ⟨autoOf Y y hc ⟨h⁻¹ * g,normal_norm hn _⟩,?_⟩
    rw [ProFinGMap.map_act,autoOf_eval]
    change Y.act g (Y.act (h⁻¹ * g)⁻¹ y) = Y.act h y
    rw [← act_mul',mul_inv_rev,inv_inv,mul_inv_cancel_left]

theorem trivial_closed (G : PG) : IsClosedNormalSubgroup G (fun g => g = G.one) := by
  refine ⟨⟨⟨rfl,?_,?_⟩,?_⟩,?_⟩
  · intro a b ha hb
    rw [ha,hb,G.mul_one]
  · intro a ha
    change a = 1 at ha
    change a⁻¹ = 1
    rw [ha,inv_one]
  · intro g hg
    have hh : ∀ N, G.IsOpenNormal N → N g := by
      intro N hN
      obtain ⟨h,hh,hn⟩ := hg N hN
      change h = 1 at hh
      change N (g⁻¹ * h) at hn
      rw [hh,mul_one] at hn
      have hi := G.openNormal_inv hN hn
      change N (g⁻¹)⁻¹ at hi
      rwa [inv_inv] at hi
    exact G.separated _ hh
  · intro g a ha
    change a = 1 at ha
    change g * a * g⁻¹ = 1
    rw [ha,mul_one,mul_inv_cancel]


def toMH {G K : PG} (p : ProfiniteGrpHom G K) : G.carrier →* K.carrier :=
  MonoidHom.mk' p.toFun p.map_mul

theorem hom_kernel_closed {G K : PG} (p : ProfiniteGrpHom G K) :
    IsClosedNormalSubgroup G (fun g => p.toFun g = K.one) := by
  let f := toMH p
  change IsClosedNormalSubgroup G (fun g => f g = 1)
  refine ⟨⟨⟨map_one f,?_,?_⟩,?_⟩,?_⟩
  · intro a b ha hb
    change f (a * b) = 1
    simp only [map_mul,ha,hb,mul_one]
  · intro a ha
    change f a⁻¹ = 1
    rw [map_inv,ha,inv_one]
  · intro g hg
    apply K.separated
    intro N hN
    obtain ⟨h,hh,hn⟩ := hg _ (p.continuous N hN)
    change N (f (g⁻¹ * h)) at hn
    change f h = 1 at hh
    rw [map_mul,map_inv,hh,mul_one] at hn
    have he := K.openNormal_inv hN hn
    change N (f g)⁻¹⁻¹ at he
    rwa [inv_inv] at he
  · intro g a ha
    change f (g * a * g⁻¹) = 1
    rw [map_mul,map_mul,map_inv,ha,mul_one,mul_inv_cancel]

theorem preimage_open_image (G : PG) {B : Type} [Group B] (q : G.carrier →* B)
    (N : G.carrier → Prop) (hN : G.IsOpenNormal N) :
    G.IsOpenNormal (fun g => ∃ a, N a ∧ q a = q g) := by
  refine G.openNormal_superset hN (fun g hg => ⟨g,hg,rfl⟩) ?_ ?_ ?_ ?_
  · exact ⟨1,G.openNormal_one hN,rfl⟩
  · intro a b ha hb
    obtain ⟨c,hc,hca⟩ := ha
    obtain ⟨d,hd,hdb⟩ := hb
    refine ⟨c*d,G.openNormal_mul hN hc hd,?_⟩
    change q (c*d) = q (a*b)
    rw [map_mul,map_mul,hca,hdb]
  · intro a ha
    obtain ⟨b,hb,hba⟩ := ha
    refine ⟨b⁻¹,G.openNormal_inv hN hb,?_⟩
    change q b⁻¹ = q a⁻¹
    rw [map_inv,map_inv,hba]
  · intro g a ha
    obtain ⟨b,hb,hba⟩ := ha
    refine ⟨g*b*g⁻¹,G.openNormal_conj hN g hb,?_⟩
    change q (g*b*g⁻¹) = q (g*a*g⁻¹)
    simp only [map_mul,map_inv,hba]

theorem quotient_separated (G : PG) {B : Type} [Group B] (q : G.carrier →* B)
    (hs : Function.Surjective q) (hc : IsClosedSubgroup G (fun g => q g = 1))
    (b : B) (hb : ∀ N : B → Prop, G.IsOpenNormal (fun g => N (q g)) → N b) : b = 1 := by
  obtain ⟨g,rfl⟩ := hs b
  apply hc.2 g
  intro N hN
  obtain ⟨a,ha,he⟩ := hb (fun b => ∃ a, N a ∧ q a = b) (preimage_open_image G q N hN)
  refine ⟨g*a⁻¹,?_,?_⟩
  · change q (g*a⁻¹) = 1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  · change N (g⁻¹ * (g*a⁻¹))
    rw [inv_mul_cancel_left]
    exact G.openNormal_inv hN ha

theorem quotient_complete (G : PG) {B : Type} [Group B] (q : G.carrier →* B)
    (hs : Function.Surjective q)
    (f : (N : B → Prop) → G.IsOpenNormal (fun g => N (q g)) → B)
    (hf : ∀ (N₁ : B → Prop) (h₁ : G.IsOpenNormal (fun g => N₁ (q g))) (N₂ : B → Prop) (h₂ : G.IsOpenNormal (fun g => N₂ (q g))),
      (∀ x, N₁ x → N₂ x) → N₂ ((f N₁ h₁)⁻¹ * f N₂ h₂)) :
    ∃ b : B, ∀ (N : B → Prop) (h : G.IsOpenNormal (fun g => N (q g))), N (b⁻¹ * f N h) := by
  let I := {N : B → Prop // G.IsOpenNormal (fun g => N (q g))}
  have htrans : ∀ N : I, ∀ a b c : B, N.1 (a⁻¹*b) → N.1 (b⁻¹*c) → N.1 (a⁻¹*c) := by
    intro N a b c hab hbc
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨y,rfl⟩ := hs b
    obtain ⟨z,rfl⟩ := hs c
    have hh : N.1 (q (x⁻¹*y)) := by rwa [map_mul,map_inv]
    have hk : N.1 (q (y⁻¹*z)) := by rwa [map_mul,map_inv]
    have he := G.openNormal_mul N.2 hh hk
    change N.1 (q ((x⁻¹*y)*(y⁻¹*z))) at he
    have e : (x⁻¹*y)*(y⁻¹*z) = x⁻¹*z := by group
    rwa [e,map_mul,map_inv] at he
  obtain ⟨u,hu⟩ := ultraDirected (I := I) (fun i g => i.1 ((q g)⁻¹ * f i.1 i.2))
    (fun i => by
      obtain ⟨g,hg⟩ := hs (f i.1 i.2)
      refine ⟨g,?_⟩
      rw [hg,inv_mul_cancel]
      have h := G.openNormal_one i.2
      change i.1 (q 1) at h
      rwa [map_one] at h)
    ⟨⟨fun _ => True,G.openNormal_univ⟩⟩ (by
      intro i j
      let k : I := ⟨fun b => i.1 b ∧ j.1 b,G.openNormal_inter i.2 j.2⟩
      refine ⟨k,fun g hg => ?_⟩
      exact ⟨htrans i _ _ _ hg.1 (hf _ _ _ _ (fun _ hh => hh.1)),
        htrans j _ _ _ hg.2 (hf _ _ _ _ (fun _ hh => hh.2))⟩)
  obtain ⟨g,hg⟩ := gLimit G u
  refine ⟨q g,fun N hN => ?_⟩
  obtain ⟨a,ha,hb⟩ := ((hg _ hN).and (hu ⟨N,hN⟩)).exists
  change N (q (g⁻¹*a)) at ha
  rw [map_mul,map_inv] at ha
  exact htrans ⟨N,hN⟩ _ _ _ ha hb

def quotientPG (G : PG) (B : Type) [Group B] (q : G.carrier →* B)
    (hs : Function.Surjective q) (hc : IsClosedSubgroup G (fun g => q g = 1)) : PG where
  carrier := B
  one := 1
  mul := (· * ·)
  inv := Inv.inv
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul_cancel := inv_mul_cancel
  IsOpenNormal N := G.IsOpenNormal (fun g => N (q g))
  openNormal_one {N} h := by
    have hh := G.openNormal_one h
    change N (q 1) at hh
    rwa [map_one] at hh
  openNormal_mul {N} h := by
    intro a b ha hb
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨y,rfl⟩ := hs b
    have he := G.openNormal_mul h ha hb
    change N (q (x*y)) at he
    rwa [map_mul] at he
  openNormal_inv {N} h := by
    intro a ha
    obtain ⟨x,rfl⟩ := hs a
    have he := G.openNormal_inv h ha
    change N (q x⁻¹) at he
    rwa [map_inv] at he
  openNormal_conj {N} h := by
    intro g a ha
    obtain ⟨x,rfl⟩ := hs g
    obtain ⟨y,rfl⟩ := hs a
    have he := G.openNormal_conj h x ha
    change N (q (x*y*x⁻¹)) at he
    rwa [map_mul,map_mul,map_inv] at he
  openNormal_finIndex := by
    intro N hN
    obtain ⟨n,f,hf,he⟩ := G.openNormal_finIndex hN
    refine finiteRel q hs (fun a b => N (a⁻¹*b)) ?_ f hf ?_
    · refine ⟨?_,?_,?_⟩
      · intro a
        obtain ⟨x,rfl⟩ := hs a
        exact (by
          have hh := (he x x).mp rfl
          change N (q (x⁻¹*x)) at hh
          rwa [map_mul,map_inv] at hh)
      · intro a b hab
        obtain ⟨x,rfl⟩ := hs a
        obtain ⟨y,rfl⟩ := hs b
        have hh : f x = f y := (he x y).mpr (by change N (q (x⁻¹*y)); rwa [map_mul,map_inv])
        have he' := (he y x).mp hh.symm
        change N (q (y⁻¹*x)) at he'
        rwa [map_mul,map_inv] at he'
      · intro a b c hab hbc
        obtain ⟨x,rfl⟩ := hs a
        obtain ⟨y,rfl⟩ := hs b
        obtain ⟨z,rfl⟩ := hs c
        have hh : f x = f y := (he x y).mpr (by change N (q (x⁻¹*y)); rwa [map_mul,map_inv])
        have hk : f y = f z := (he y z).mpr (by change N (q (y⁻¹*z)); rwa [map_mul,map_inv])
        have he' := (he x z).mp (hh.trans hk)
        change N (q (x⁻¹*z)) at he'
        rwa [map_mul,map_inv] at he'
    · intro a b hab
      have hh := (he a b).mp hab
      change N (q (a⁻¹*b)) at hh
      rwa [map_mul,map_inv] at hh
  openNormal_univ := G.openNormal_univ
  openNormal_inter := G.openNormal_inter
  openNormal_superset := by
    intro N M hN hle hone hmul hinv hconj
    refine G.openNormal_superset hN (fun x => hle (q x)) ?_ ?_ ?_ ?_
    · change M (q 1)
      rwa [map_one]
    · intro a b ha hb
      change M (q (a*b))
      rw [map_mul]
      exact hmul ha hb
    · intro a ha
      change M (q a⁻¹)
      rw [map_inv]
      exact hinv ha
    · intro g a ha
      change M (q (g*a*g⁻¹))
      rw [map_mul,map_mul,map_inv]
      exact hconj _ ha
  separated := quotient_separated G q hs hc
  complete := quotient_complete G q hs

theorem galois_quotient {G : PG} (Y : ProFinGSet G) (y : Y.carrier) (hg : IsGaloisCovering G Y) :
    ∃ (Q : PG) (q : ProfiniteGrpHom G Q) (e : Q.carrier ≃ ProFinGAut G Y),
      Function.Surjective q.toFun ∧
      (∀ g, q.toFun g = Q.one ↔ Stab G Y y g) ∧
      (∀ a b, e (Q.mul a b) = autComp (e a) (e b)) := by
  have hn := (galois_iff Y y hg.1).mp hg
  let H := sub G (Stab G Y y) hn.1.1
  let : H.Normal := ⟨fun a ha g => hn.2 g a ha⟩
  let B := G.carrier ⧸ H
  let q : G.carrier →* B := QuotientGroup.mk' H
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective H
  have hq : ∀ g : G.carrier, q g = 1 ↔ Stab G Y y g := QuotientGroup.eq_one_iff
  have hc : IsClosedSubgroup G (fun g => q g = 1) := by
    have e : (fun g => q g = 1) = Stab G Y y := funext fun g => propext (hq g)
    rw [e]
    exact hn.1
  let Q := quotientPG G B q hs hc
  let p : ProfiniteGrpHom G Q := ⟨q, q.map_mul, fun _ h => h⟩
  let ψ : G.carrier → ProFinGAut G Y := fun g => autoOf Y y hg.1 ⟨g,normal_norm hn g⟩
  have hψ : ∀ a b, ψ a = ψ b ↔ Stab G Y y (a⁻¹*b) := fun a b => autoOf_eq Y y hg.1 _ _
  let e : B → ProFinGAut G Y := Quotient.lift ψ (fun a b hab => (hψ a b).mpr (QuotientGroup.leftRel_apply.mp hab))
  have he : ∀ g : G.carrier, e (q g) = ψ g := fun _ => rfl
  have hbij : Function.Bijective e := by
    constructor
    · intro a b hab
      obtain ⟨x,rfl⟩ := hs a
      obtain ⟨z,rfl⟩ := hs b
      rw [he,he] at hab
      exact QuotientGroup.eq.mpr ((hψ x z).mp hab)
    · intro f
      obtain ⟨g,hg'⟩ := autoOf_surj Y y hg.1 f
      exact ⟨q g.1,he g.1 |>.trans hg'⟩
  refine ⟨Q,p,Equiv.ofBijective e hbij,hs,hq,?_⟩
  intro a b
  change B at a b
  change e (a*b) = autComp (e a) (e b)
  obtain ⟨x,rfl⟩ := hs a
  obtain ⟨z,rfl⟩ := hs b
  rw [← map_mul,he,he,he]
  exact autoOf_mul Y y hg.1 ⟨x,normal_norm hn x⟩ ⟨z,normal_norm hn z⟩


theorem regular_cover (G : PG) (B : Type) [Group B] (q : G.carrier →* B)
    (hs : Function.Surjective q) (hc : IsClosedNormalSubgroup G (fun g => q g = 1)) :
    ∃ (Y : ProFinGSet G) (e : Y.carrier ≃ B) (e_aut : B ≃ ProFinGAut G Y),
      (∀ g z, e (Y.act g z) = q g * e z) ∧
      IsGaloisCovering G Y ∧
      Stab G Y (e.symm 1) = (fun g => q g = 1) ∧
      (∀ a b, e_aut (a*b) = autComp (e_aut a) (e_aut b)) := by
  let : MulAction G.carrier B := MulAction.compHom B q
  have hact (g : G.carrier) (b : B) : g • b = q g * b := rfl
  have ht : Function.Surjective (fun g : G.carrier => g • (1 : B)) := by
    intro b
    obtain ⟨g,hg⟩ := hs b
    exact ⟨g,by change g • (1 : B) = b; rw [hact,mul_one,hg]⟩
  have hstab : (fun g : G.carrier => g • (1 : B) = 1) = (fun g => q g = 1) := by
    funext g
    rw [hact,mul_one]
  have hh : IsClosedSubgroup G (fun g : G.carrier => g • (1 : B) = 1) := hstab ▸ hc.1
  let Y := mkY G B 1 ht hh
  have hY : IsConnected Y := mkY_connected G B 1 ht hh
  have ha (g : G.carrier) (b : B) : Y.act g b = q g * b := rfl
  have hn (b : B) : Stab G Y (1 : B) = Stab G Y b := by
    change (fun g : G.carrier => q g * 1 = 1) = (fun g => q g * b = b)
    funext g
    apply propext
    rw [mul_one]
    exact ⟨fun h => by rw [h,one_mul],fun h => by
      apply mul_right_cancel (b := b)
      rwa [one_mul]⟩
  let φ : B → ProFinGAut G Y := fun b =>
    mkIso (Y₁ := Y) (Y₂ := Y) (1 : B) (b⁻¹ : B) (orbit_surj Y hY (1 : B)) (orbit_surj Y hY (b⁻¹ : B)) (hn (b⁻¹ : B))
  have hφ (b : B) : (φ b).toFun.toFun (1 : B) = b⁻¹ :=
    mkIso_point (Y₁ := Y) (Y₂ := Y) (1 : B) (b⁻¹ : B) (orbit_surj Y hY (1 : B)) (orbit_surj Y hY (b⁻¹ : B)) (hn (b⁻¹ : B))
  have he (b a : B) : (φ b).toFun.toFun a = a*b⁻¹ := by
    obtain ⟨g,hg⟩ := hs a
    have h : Y.act g (1 : B) = a := by rw [ha,mul_one,hg]
    calc
      (φ b).toFun.toFun a = (φ b).toFun.toFun (Y.act g (1 : B)) := congrArg (φ b).toFun.toFun h.symm
      _ = Y.act g ((φ b).toFun.toFun (1 : B)) := (φ b).toFun.map_act g (1 : B)
      _ = q g * b⁻¹ := (ha g _).trans (congrArg (fun x : B => q g * x) (hφ b))
      _ = a * b⁻¹ := congrArg (fun x : B => x * b⁻¹) hg
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have h := congrArg (fun f : ProFinGAut G Y => f.toFun.toFun (1 : B)) hab
      rw [hφ,hφ] at h
      exact inv_injective h
    · intro f
      let b : B := f.toFun.toFun (1 : B)
      refine ⟨b⁻¹,iso_ext _ _ (map_unique (orbit_surj Y hY (1 : B)) _ _ ?_)⟩
      rw [hφ,inv_inv]
  have hh' : IsClosedNormalSubgroup G (Stab G Y (1 : B)) := by
    change IsClosedNormalSubgroup G (fun g : G.carrier => g • (1 : B) = 1)
    rw [hstab]
    exact hc
  refine ⟨Y,Equiv.refl B,Equiv.ofBijective φ hbij,ha,
    (galois_iff Y (1 : B) hY).mpr hh',hstab,?_⟩
  intro a b
  change φ (a*b) = autComp (φ a) (φ b)
  apply iso_ext
  apply map_unique (orbit_surj Y hY (1 : B))
  change (φ (a*b)).toFun.toFun (1 : B) = (φ a).toFun.toFun ((φ b).toFun.toFun (1 : B))
  rw [hφ,hφ,he,mul_inv_rev]

theorem universal (G : PG) :
    ∃ (Y : ProFinGSet G) (y : Y.carrier) (e : G.carrier ≃ ProFinGAut G Y),
      IsGaloisCovering G Y ∧ Stab G Y y = (fun g => g = G.one) ∧
      (∀ a b, e (G.mul a b) = autComp (e a) (e b)) := by
  obtain ⟨Y,e,ea,_,hg,hh,hm⟩ := regular_cover G G.carrier (MonoidHom.id G.carrier)
    Function.surjective_id (trivial_closed G)
  exact ⟨Y,e.symm 1,ea,hg,hh,hm⟩

theorem pullback_cover (G K : PG) (p : ProfiniteGrpHom G K)
    (hs : Function.Surjective p.toFun) :
    IsClosedNormalSubgroup G (fun g => p.toFun g = K.one) ∧
      ∃ (Y : ProFinGSet G) (e : Y.carrier ≃ K.carrier) (ea : K.carrier ≃ ProFinGAut G Y),
        (∀ g z, e (Y.act g z) = K.mul (p.toFun g) (e z)) ∧
        IsGaloisCovering G Y ∧
        Stab G Y (e.symm K.one) = (fun g => p.toFun g = K.one) ∧
        (∀ a b, ea (K.mul a b) = autComp (ea a) (ea b)) :=
  ⟨hom_kernel_closed p,regular_cover G K.carrier (toMH p) hs (hom_kernel_closed p)⟩

def bitZero : Nat → Bool := fun _ => false

def bitMul (a b : Nat → Bool) : Nat → Bool := fun n => xor (a n) (b n)

theorem bitAssoc (a b c : Nat → Bool) : bitMul (bitMul a b) c = bitMul a (bitMul b c) := by
  funext n
  change xor (xor (a n) (b n)) (c n) = xor (a n) (xor (b n) (c n))
  cases a n <;> cases b n <;> cases c n <;> rfl

theorem bitOneMul (a : Nat → Bool) : bitMul bitZero a = a := by
  funext n
  change xor false (a n) = a n
  cases a n <;> rfl

theorem bitMulOne (a : Nat → Bool) : bitMul a bitZero = a := by
  funext n
  change xor (a n) false = a n
  cases a n <;> rfl

theorem bitSelf (a : Nat → Bool) : bitMul a a = bitZero := by
  funext n
  change xor (a n) (a n) = false
  cases a n <;> rfl

theorem bitComm (a b : Nat → Bool) : bitMul a b = bitMul b a := by
  funext n
  change xor (a n) (b n) = xor (b n) (a n)
  cases a n <;> cases b n <;> rfl

theorem bitCancel (a b c : Nat → Bool) : bitMul (bitMul a b) (bitMul b c) = bitMul a c := by
  rw [bitAssoc,← bitAssoc b b c,bitSelf,bitOneMul]

theorem bitConj (a b : Nat → Bool) : bitMul (bitMul a b) a = b := by
  rw [bitComm a b,bitAssoc,bitSelf,bitMulOne]

theorem xor_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

def bitK (k : Nat) (a : Nat → Bool) : Prop := ∀ n < k, a n = false

def bitOpen (N : (Nat → Bool) → Prop) : Prop :=
  (∃ k : Nat, ∀ a, bitK k a → N a) ∧ (∀ a b, N a → N b → N (bitMul a b))

theorem bitK_open (k : Nat) : bitOpen (bitK k) := by
  refine ⟨⟨k,fun _ h => h⟩,?_⟩
  intro a b ha hb n hn
  change xor (a n) (b n) = false
  rw [ha n hn,hb n hn]
  rfl

theorem bitOpen_one {N : (Nat → Bool) → Prop} (h : bitOpen N) : N bitZero := by
  obtain ⟨k,hk⟩ := h.1
  exact hk _ (fun _ _ => rfl)

theorem bitOpen_fin {N : (Nat → Bool) → Prop} (hN : bitOpen N) :
    ∃ n : Nat, ∃ q : (Nat → Bool) → Fin n,
      Function.Surjective q ∧ ∀ a b, q a = q b ↔ N (bitMul a b) := by
  obtain ⟨k,hk⟩ := hN.1
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (Fin k → Bool)
  let q : (Nat → Bool) → Fin n := fun a => e (fun i => a i)
  have hs : Function.Surjective q := by
    intro i
    refine ⟨fun j => if hj : j < k then e.symm i ⟨j,hj⟩ else false,?_⟩
    change e (fun j : Fin k => if hj : (j : Nat) < k then e.symm i ⟨j,hj⟩ else false) = i
    apply e.symm.injective
    rw [e.symm_apply_apply]
    funext j
    rw [dif_pos j.isLt]
  refine finiteRel id Function.surjective_id (fun a b => N (bitMul a b)) ?_ q hs ?_
  · refine ⟨?_,?_,?_⟩
    · intro a
      rw [bitSelf]
      exact bitOpen_one hN
    · intro a b hab
      rw [bitComm]
      exact hab
    · intro a b c hab hbc
      have h := hN.2 _ _ hab hbc
      rwa [bitCancel] at h
  · intro a b hab
    apply hk
    intro j hj
    have he := e.injective hab
    change xor (a j) (b j) = false
    exact (xor_false_iff _ _).mpr (congrFun he ⟨j,hj⟩)

theorem bitComplete (f : (N : (Nat → Bool) → Prop) → bitOpen N → Nat → Bool)
    (hf : ∀ N₁ (h₁ : bitOpen N₁) N₂ (h₂ : bitOpen N₂),
      (∀ x, N₁ x → N₂ x) → N₂ (bitMul (f N₁ h₁) (f N₂ h₂))) :
    ∃ g : Nat → Bool, ∀ N (h : bitOpen N), N (bitMul g (f N h)) := by
  let g : Nat → Bool := fun n => f (bitK (n+1)) (bitK_open (n+1)) n
  refine ⟨g,fun N hN => ?_⟩
  obtain ⟨k,hk⟩ := hN.1
  have h₁ : N (bitMul g (f (bitK k) (bitK_open k))) := by
    apply hk
    intro n hn
    have h := hf (bitK k) (bitK_open k) (bitK (n+1)) (bitK_open (n+1))
      (fun a ha m hm => ha m (by omega))
    have he := (xor_false_iff _ _).mp (h n (by omega))
    change xor (g n) (f (bitK k) (bitK_open k) n) = false
    exact (xor_false_iff _ _).mpr he.symm
  have h₂ : N (bitMul (f (bitK k) (bitK_open k)) (f N hN)) :=
    hf _ _ _ _ hk
  have he := hN.2 _ _ h₁ h₂
  rwa [bitCancel] at he

def bitPG : PG where
  carrier := Nat → Bool
  one := bitZero
  mul := bitMul
  inv := id
  mul_assoc := bitAssoc
  one_mul := bitOneMul
  mul_one := bitMulOne
  inv_mul_cancel := bitSelf
  IsOpenNormal := bitOpen
  openNormal_one := bitOpen_one
  openNormal_mul h := h.2 _ _
  openNormal_inv {N} _ {a} ha := ha
  openNormal_conj {N} _ g {a} h := by
    change N (bitMul (bitMul g a) g)
    rwa [bitConj]
  openNormal_finIndex := bitOpen_fin
  openNormal_univ := ⟨⟨0,fun _ _ => trivial⟩,fun _ _ _ _ => trivial⟩
  openNormal_inter h₁ h₂ := by
    obtain ⟨k,hk⟩ := h₁.1
    obtain ⟨l,hl⟩ := h₂.1
    refine ⟨⟨max k l,fun a ha => ⟨hk a (fun n hn => ha n (by omega)),hl a (fun n hn => ha n (by omega))⟩⟩,?_⟩
    intro a b ha hb
    exact ⟨h₁.2 _ _ ha.1 hb.1,h₂.2 _ _ ha.2 hb.2⟩
  openNormal_superset hN hle _ hmul _ _ := by
    obtain ⟨k,hk⟩ := hN.1
    exact ⟨⟨k,fun a ha => hle a (hk a ha)⟩,fun _ _ => hmul⟩
  separated := by
    intro g hg
    funext n
    exact hg (bitK (n+1)) (bitK_open (n+1)) n (by omega)
  complete := bitComplete

theorem bit_example :
    ∃ (G : PG) (e : G.carrier ≃ (Nat → Bool)),
      e G.one = (fun _ => false) ∧
      (∀ a b n, e (G.mul a b) n = xor (e a n) (e b n)) ∧
      IsClosedNormalSubgroup G (fun g => g = G.one) ∧
      ¬ IsOpenSubgroup G (fun g => g = G.one) ∧
      (∀ (D : DiscreteGSet G) (y : D.carrier),
        (fun g => D.act g y = y) ≠ (fun g => g = G.one)) := by
  have hnot : ¬ IsOpenSubgroup bitPG (fun g => g = bitPG.one) := by
    rintro ⟨_,N,hN,hle⟩
    obtain ⟨k,hk⟩ := hN.1
    let a : Nat → Bool := fun n => decide (n = k)
    have ha : bitK k a := by
      intro n hn
      change decide (n = k) = false
      exact decide_eq_false (by omega)
    have he := hle a (hk a ha)
    have h := congrFun he k
    change decide (k = k) = false at h
    simp at h
  refine ⟨bitPG,Equiv.refl _,rfl,fun _ _ _ => rfl,trivial_closed _,hnot,?_⟩
  intro D y h
  exact hnot (h ▸ discrete_open bitPG D y)

end
end OMA.Aux_mo_358124

theorem OMA.solution : type_of% @OMA.S_mo_358124.main := by
  classical
  refine ⟨OMA.Aux_mo_358124.discrete_open,OMA.Aux_mo_358124.bit_example,?_,?_,OMA.Aux_mo_358124.pullback_cover⟩
  · intro G
    refine ⟨OMA.Aux_mo_358124.connected_iff,OMA.Aux_mo_358124.closed_realized G,
      fun Y y _ => OMA.Aux_mo_358124.stab_closed Y y,?_,?_,OMA.Aux_mo_358124.finite_open⟩
    · intro Y₁ Y₂ y₁ y₂ hc₁ hc₂
      have hs := OMA.Aux_mo_358124.orbit_surj Y₁ hc₁ y₁
      have ht := OMA.Aux_mo_358124.orbit_surj Y₂ hc₂ y₂
      refine ⟨⟨?_,?_⟩,?_,?_⟩
      · rintro ⟨f,hf⟩ g hg
        rw [← hf]
        exact OMA.Aux_mo_358124.map_stab f y₁ g hg
      · intro hh
        exact ⟨OMA.Aux_mo_358124.mkMap y₁ y₂ hs hh,OMA.Aux_mo_358124.mkMap_point y₁ y₂ hs hh⟩
      · intro f₁ f₂ h₁ h₂
        exact congrArg _ (OMA.Aux_mo_358124.map_unique hs f₁ f₂ (h₁.trans h₂.symm))
      · intro hh
        exact ⟨OMA.Aux_mo_358124.mkIso y₁ y₂ hs ht hh,OMA.Aux_mo_358124.mkIso_point y₁ y₂ hs ht hh⟩
    · intro Y₁ Y₂ y₁ hc
      exact ⟨OMA.Aux_mo_358124.mapEquiv Y₁ Y₂ y₁ (OMA.Aux_mo_358124.orbit_surj Y₁ hc y₁),fun _ => rfl⟩
  · intro G
    refine ⟨?_,OMA.Aux_mo_358124.galois_iff,OMA.Aux_mo_358124.galois_quotient,OMA.Aux_mo_358124.universal G⟩
    intro Y y hc
    refine ⟨OMA.Aux_mo_358124.autoOf Y y hc,OMA.Aux_mo_358124.autoOf_surj Y y hc,?_,OMA.Aux_mo_358124.autoOf_eq Y y hc⟩
    intro g h
    exact ⟨OMA.Aux_mo_358124.normalizer_mul g.2 h.2,OMA.Aux_mo_358124.autoOf_mul Y y hc g h⟩
