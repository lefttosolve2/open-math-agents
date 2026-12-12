import OMAStatements.S_mo_510658

/-!
The obstruction uses the tree of all cylinders along an increasing
cofinal sequence of radii. If there are few long branches, enumerate
them and keep each node where the least branch through it occurs for
the first time. These nodes are dense and have no uncountable chain.
Specializing them contradicts Baire category and the P-space property.

In the other direction use countable supports with an eventually
constant trace on one distinguished countably infinite block.
-/

noncomputable section

open OMA.S_mo_510658 Set Cardinal
open scoped Classical

namespace OMA.BaireRing

abbrev W := (ℵ_ (1 : Ordinal.{0})).ord.ToType

theorem sizeW : #W = ℵ_ 1 := mk_ord_toType _

theorem small (x : W) : (Iio x).Countable := by
  have h := (Ordinal.typein_lt_type (α := W) (· < ·) x).trans_eq
    ((Ordinal.type_toType _).trans (ord_aleph _))
  have h' := Cardinal.lt_omega_iff_card_lt.mp h
  rw [Ordinal.card_typein] at h'
  exact le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp h')

theorem small' (x : W) : (Iic x).Countable := by
  rw [← Iio_insert]
  exact (small x).insert x

theorem least {s : Set W} (h : s.Nonempty) : ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  have wf : WellFounded ((· < ·) : W → W → Prop) := IsWellFounded.wf
  exact ⟨wf.min s h, wf.min_mem s h, fun _ hy => le_of_not_gt (wf.not_lt_min s hy)⟩

section
variable {R : Type} [NonUnitalCommRing R]

theorem own (a i : R) : a ∈ ball R a i := rfl

theorem refineBall {a b i j : R} (h : b ∈ ball R a i) (hij : i * j = i) :
    ball R b j ⊆ ball R a i := by
  intro c hc
  change c * j = b * j at hc
  change c * i = a * i
  calc
    _ = c * j * i := by rw [mul_assoc, mul_comm j, hij]
    _ = b * j * i := by rw [hc]
    _ = b * i := by rw [mul_assoc, mul_comm j, hij]
    _ = a * i := h

theorem openBall (a i : R) : @IsOpen R (tau R) (ball R a i) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a,i,rfl⟩

def Bounded (R : Type) [NonUnitalCommRing R] :=
  ∀ C : Set R, C.Countable → ∃ i : R, ∀ a ∈ C, a * i = a

theorem both (hb : Bounded R) (i j : R) : ∃ k, i * k = i ∧ j * k = j := by
  obtain ⟨k,hk⟩ := hb {i,j} ((countable_singleton _).insert _)
  exact ⟨k,hk i (by simp),hk j (by simp)⟩

theorem basis (hi : ∀ a : R, a*a = a) (hb : Bounded R)
    {s : Set R} (hs : @IsOpen R (tau R) s) {a : R} (ha : a ∈ s) :
    ∃ i, ball R a i ⊆ s := by
  change TopologicalSpace.GenerateOpen {s | ∃ a i : R, s = ball R a i} s at hs
  induction hs with
  | basic s h =>
    obtain ⟨b,i,rfl⟩ := h
    exact ⟨i, refineBall ha (hi i)⟩
  | univ => exact ⟨0,subset_univ _⟩
  | inter u v _ _ hu hv =>
    obtain ⟨i, hi⟩ := hu ha.1
    obtain ⟨j, hj⟩ := hv ha.2
    obtain ⟨k,hik,hjk⟩ := both hb i j
    exact ⟨k,subset_inter ((refineBall (own a i) hik).trans hi)
      ((refineBall (own a j) hjk).trans hj)⟩
  | sUnion s _ ih =>
    obtain ⟨u,hu,hau⟩ := mem_sUnion.mp ha
    obtain ⟨i,h⟩ := ih u hu hau
    exact ⟨i,h.trans (subset_sUnion_of_mem hu)⟩

theorem pSpace (hi : ∀ a : R, a*a = a) (hb : Bounded R)
    {F : Set (Set R)} (hc : F.Countable) (ho : ∀ U ∈ F, @IsOpen R (tau R) U)
    {x : R} (hx : ∀ U ∈ F, x ∈ U) : ∃ i, ∀ U ∈ F, ball R x i ⊆ U := by
  choose r hr using fun U : F => basis hi hb (ho U.1 U.2) (hx U.1 U.2)
  have : Countable F := hc
  obtain ⟨i,he⟩ := hb (range r) (countable_range _)
  refine ⟨i, fun U hU => ?_⟩
  let V : F := ⟨U,hU⟩
  exact (refineBall (own x (r V)) (he _ (mem_range_self V))).trans (hr V)

end

section
variable {R : Type} [NonUnitalCommRing R]

theorem cofinal (hs : #R = ℵ_ 1) (hb : Bounded R) :
    ∃ f : W → R, (∀ i : R, ∃ α, i * f α = i) ∧ ∀ α β, α < β → f α * f β = f α := by
  obtain ⟨e⟩ := Cardinal.eq.mp (sizeW.trans hs.symm)
  let wf : WellFounded ((· < ·) : W → W → Prop) := IsWellFounded.wf
  have step (α : W) (g : (β : W) → β < α → R) :
      ∃ i, e α * i = e α ∧ ∀ β (h : β < α), g β h * i = g β h := by
    let d := fun b : Iio α => g b.1 b.2
    have : Countable (Iio α) := small α
    obtain ⟨i,hi⟩ := hb (insert (e α) (range d)) ((countable_range _).insert _)
    refine ⟨i, hi _ (mem_insert _ _),fun β h => hi _ (mem_insert_of_mem _ ?_)⟩
    exact ⟨⟨β,h⟩,rfl⟩
  let F := fun α g => (step α g).choose
  let f : W → R := wf.fix F
  have recEq (α) : f α = F α (fun β _ => f β) := WellFounded.fix_eq ..
  refine ⟨f, fun i => ?_,fun α β h => ?_⟩
  · obtain ⟨α,rfl⟩ := e.surjective i
    exact ⟨α, by rw [recEq α]; exact (step α (fun β _ => f β)).choose_spec.1⟩
  · rw [recEq β]
    exact (step β (fun δ _ => f δ)).choose_spec.2 α h

theorem cylinders (good : Good R) :
    ∃ T : Set (Set R), S_mo_510658.Tree T ∧
      (∀ U ∈ T, U.Nonempty ∧ @IsOpen R (tau R) U) ∧
      (∀ V, @IsOpen R (tau R) V → ∀ x ∈ V, ∃ U ∈ T, x ∈ U ∧ U ⊆ V) ∧
      (∀ U ∈ T, ∃ V ∈ T, ∃ Z ∈ T, V ⊆ U ∧ Z ⊆ U ∧ Disjoint V Z) := by
  obtain ⟨hi,hs,hn,hb,_⟩ := good
  obtain ⟨f,hf,hm⟩ := cofinal hs hb
  let T := range (fun p : R × W => ball R p.1 (f p.2))
  have find {V} (hv : @IsOpen R (tau R) V) {x} (hx : x ∈ V) :
      ∃ U ∈ T, x ∈ U ∧ U ⊆ V := by
    obtain ⟨i,h⟩ := basis hi hb hv hx
    obtain ⟨α,hα⟩ := hf i
    exact ⟨_,⟨(x,α),rfl⟩,own x (f α),(refineBall (own x i) hα).trans h⟩
  have ne : ∀ U ∈ T, Set.Nonempty U ∧ @IsOpen R (tau R) U := by
    rintro _ ⟨⟨a,α⟩,rfl⟩
    exact ⟨⟨_,own a _⟩,openBall _ _⟩
  refine ⟨T,⟨?_,?_⟩,ne,fun _ hv _ hx => find hv hx,?_⟩
  · apply mk_range_le.trans
    rw [mk_prod, lift_id, lift_id, sizeW, hs, mul_eq_self (aleph0_lt_aleph_one.le)]
  · intro U hu
    let p := {V ∈ T | U ⊆ V}
    obtain ⟨x,hx⟩ := (ne U hu).1
    have rep : ∀ V ∈ p, ∃ α, V = ball R x (f α) := by
      rintro _ ⟨⟨⟨a,α⟩,rfl⟩,h⟩
      have he : x * f α = a * f α := h hx
      refine ⟨α, ?_⟩
      change ball R a (f α) = ball R x (f α)
      unfold ball
      rw [he]
    have : Nonempty W := (rep U ⟨hu,subset_rfl⟩).nonempty
    choose! rank hr using rep
    have rev {V Z} (hv : V ∈ p) (hz : Z ∈ p) (le : rank V ≤ rank Z) : Z ⊆ V := by
      have l : f (rank V) * f (rank Z) = f (rank V) := by
        rcases le.eq_or_lt with h|h
        · rw [h,hi]
        exact hm _ _ h
      rw [hr V hv,hr Z hz]
      exact refineBall (own x _) l
    have hp : U ∈ p := ⟨hu,subset_rfl⟩
    refine ⟨?_,?_,?_⟩
    · have mip : MapsTo rank p (Iic (rank U)) := by
        intro V hv
        change rank V ≤ rank U
        apply le_of_not_gt
        intro h
        have he := Set.Subset.antisymm hv.2 (rev hp hv h.le)
        exact h.ne (congrArg rank he)
      exact mip.countable_of_injOn (fun _ hv _ hz he =>
        Set.Subset.antisymm (rev hz hv he.ge) (rev hv hz he.le)) (small' _)
    · intro V hv Z hz _
      exact (le_total (rank V) (rank Z)).symm.imp (rev hz hv) (rev hv hz)
    · intro s hsp hne
      obtain ⟨_,⟨V,hv,rfl⟩,hle⟩ := least (hne.image rank)
      exact ⟨V,hv,fun Z hz => rev (hsp hv) (hsp hz) (hle _ (mem_image_of_mem _ hz))⟩
  · rintro _ ⟨⟨a,α⟩,rfl⟩
    let i := f α
    obtain ⟨b,hb'⟩ := hn i
    let y := a + (b - b*i)
    have hy : y ∈ ball R a i := by
      change (a + (b - b*i)) * i = a*i
      rw [add_mul,sub_mul,mul_assoc b,hi,sub_self,add_zero]
    have diff : y ≠ a := by
      intro h
      exact hb' (sub_eq_zero.mp (add_left_cancel (h.trans (add_zero a).symm))).symm
    obtain ⟨j,haj,hyj⟩ := both hb a y
    let _ := tau R
    obtain ⟨V,hv,_,hV⟩ := find ((openBall a i).inter (openBall a j)) ⟨own _ _,own _ _⟩
    obtain ⟨Z,hz,_,hZ⟩ := find ((openBall a i).inter (openBall y j)) ⟨hy,own _ _⟩
    refine ⟨V,hv,Z,hz,(hV.trans inter_subset_left),(hZ.trans inter_subset_left),
      disjoint_left.mpr ?_⟩
    intro u uv uz
    exact diff (hyj.symm.trans ((hZ uz).2.symm.trans ((hV uv).2.trans haj)))

end

section
variable {X : Type} {T : Set (Set X)}

theorem hull (ht : S_mo_510658.Tree T) {C : Set (Set X)} (hc : C ⊆ T)
    (hl : IsChain (· ⊆ ·) C) (hn : ¬C.Countable) :
    ∃ b, Long T b ∧ C ⊆ b := by
  let b := {V ∈ T | ∃ U ∈ C, U ⊆ V}
  have hcb : C ⊆ b := fun U hu => ⟨hc hu,U,hu,subset_rfl⟩
  refine ⟨b,⟨fun _ h => h.1,fun hh => hn (hh.mono hcb),?_,?_⟩,hcb⟩
  · rintro V ⟨hv,U,hu,huv⟩ Z ⟨hz,W',hw,hwz⟩ _
    rcases hl.total hu hw with h|h
    · exact (ht.2 U (hc hu)).2.1.total ⟨hv,huv⟩ ⟨hz,h.trans hwz⟩
    · exact (ht.2 W' (hc hw)).2.1.total ⟨hv,h.trans huv⟩ ⟨hz,hwz⟩
  · rintro V ⟨_,U,hu,huv⟩ Z hz hvz
    exact ⟨hz,U,hu,huv.trans hvz⟩

theorem changes (ht : S_mo_510658.Tree T) (hsp : Specialization)
    (hlong : ∀ U ∈ T, ∃ b, Long T b ∧ U ∈ b)
    (split : ∀ U ∈ T, ∃ V ∈ T, ∃ Z ∈ T, V ⊆ U ∧ Z ⊆ U ∧
      ¬V ⊆ Z ∧ ¬Z ⊆ V)
    (few : #{b | Long T b} ≤ ℵ_ 1) :
    ∃ D ⊆ T, (∀ U ∈ T, ∃ V ∈ D, V ⊆ U) ∧
      ∃ c : Set X → ℕ, ∀ U ∈ D, ∀ V ∈ D, U ⊆ V → c U = c V → U = V := by
  let B := {b | Long T b}
  obtain ⟨j⟩ := (le_def B W).mp (few.trans_eq sizeW.symm)
  have : Nonempty W := by
    by_contra! h
    exact aleph0_lt_aleph_one.not_ge (sizeW.ge.trans (mk_le_aleph0 (α := W)))
  have lab (U) (hu : U ∈ T) : ∃ w : W, (∃ b : B, U ∈ b.val ∧ j b = w) ∧
      ∀ b : B, U ∈ b.val → w ≤ j b := by
    let s := {w | ∃ b : B, U ∈ b.val ∧ j b = w}
    obtain ⟨b,hb,hbu⟩ := hlong U hu
    obtain ⟨w,hw,hm⟩ := least (s := s) ⟨_,⟨b,hb⟩,hbu,rfl⟩
    exact ⟨w,hw,fun d hd => hm _ ⟨d,hd,rfl⟩⟩
  choose! f hf hm using lab
  have mono {U V} (hu : U ∈ T) (hv : V ∈ T) (h : V ⊆ U) : f U ≤ f V := by
    obtain ⟨b,hb,he⟩ := hf V hv
    exact (hm U hu b (b.property.2.2.2 V hb U hu h)).trans_eq he
  let D := {U ∈ T | ∀ V ∈ T, U ⊆ V → f V = f U → U = V}
  have hd : D ⊆ T := fun _ h => h.1
  refine ⟨D,hd,?_,hsp X D ?_ ?_⟩
  · intro U hu
    obtain ⟨V,hv,Z,hz,hvu,hzu,hvz,hzv⟩ := split U hu
    have step : ∃ Y ∈ T, Y ⊆ U ∧ f Y ≠ f U := by
      by_cases h : f V = f U
      · refine ⟨Z,hz,hzu,fun hh => ?_⟩
        obtain ⟨b,hb,he⟩ := hf V hv
        obtain ⟨d,hz',he'⟩ := hf Z hz
        have e : b = d := j.injective (he.trans (h.trans (hh.symm.trans he'.symm)))
        subst d
        exact (b.property.2.2.1.total hb hz').elim hvz hzv
      exact ⟨V,hv,hvu,h⟩
    obtain ⟨Y,hy,hyu,hne⟩ := step
    let s := {A ∈ T | Y ⊆ A ∧ f A = f Y}
    obtain ⟨A,⟨ha,hya,he⟩,hmax⟩ := (ht.2 Y hy).2.2 s (fun _ h => ⟨h.1,h.2.1⟩)
      ⟨Y,hy,subset_rfl,rfl⟩
    refine ⟨A,⟨ha,?_⟩,?_⟩
    · intro Q hq haq hq'
      exact Set.Subset.antisymm haq (hmax Q ⟨hq,hya.trans haq,hq'.trans he⟩)
    · rcases (ht.2 Y hy).2.1.total ⟨ha,hya⟩ ⟨hu,hyu⟩ with h|h
      · exact h
      · exact False.elim (hne (le_antisymm (he.ge.trans (mono ha hu h)) (mono hu hy hyu)))
  · refine ⟨(mk_le_mk_of_subset hd).trans ht.1,fun U hu => ?_⟩
    have sub : {V ∈ D | U ⊆ V} ⊆ {V ∈ T | U ⊆ V} := fun _ h => ⟨hd h.1,h.2⟩
    obtain ⟨hc,hl,hw⟩ := ht.2 U (hd hu)
    exact ⟨hc.mono sub,hl.mono sub,fun s hs => hw s (hs.trans sub)⟩
  · intro C hc hl
    by_contra hn
    obtain ⟨b,hb,hcb⟩ := hull ht (hc.trans hd) hl hn
    have mp : MapsTo f C (Iic (j ⟨b,hb⟩)) := fun U hu => hm U (hd (hc hu)) _ (hcb hu)
    refine hn (mp.countable_of_injOn ?_ (small' _))
    intro U hu V hv he
    rcases hl.total hu hv with h|h
    · exact (hc hu).2 V (hd (hc hv)) h he.symm
    · exact ((hc hv).2 U (hd (hc hu)) h he).symm

end

theorem negative (hsp : Specialization) (R : Type) [NonUnitalCommRing R] (hg : Good R) :
    WeakKurepa := by
  obtain ⟨T,ht,hne,hfind,hsplit⟩ := cylinders hg
  let _ := tau R
  have hb : BaireSpace R := hg.2.2.2.2
  have split : ∀ U ∈ T, ∃ V ∈ T, ∃ Z ∈ T, V ⊆ U ∧ Z ⊆ U ∧ ¬V ⊆ Z ∧ ¬Z ⊆ V := by
    intro U hu
    obtain ⟨V,hv,Z,hz,hvu,hzu,hd⟩ := hsplit U hu
    obtain ⟨v,hv'⟩ := (hne V hv).1
    obtain ⟨z,hz'⟩ := (hne Z hz).1
    exact ⟨V,hv,Z,hz,hvu,hzu,fun h => disjoint_left.mp hd hv' (h hv'),
      fun h => disjoint_left.mp hd (h hz') hz'⟩
  have shrink (F : Set (Set R)) (hc : F.Countable) (ho : ∀ U ∈ F, IsOpen U)
      (x : R) (hx : ∀ U ∈ F, x ∈ U) : ∃ V ∈ T, x ∈ V ∧ ∀ U ∈ F, V ⊆ U := by
    obtain ⟨i,h⟩ := pSpace hg.1 hg.2.2.2.1 hc ho hx
    obtain ⟨V,hv,hxv,hv'⟩ := hfind _ (openBall x i) x (own x i)
    exact ⟨V,hv,hxv,fun U hu => hv'.trans (h U hu)⟩
  have long : ∀ U ∈ T, ∃ b, Long T b ∧ U ∈ b := by
    intro U hu
    obtain ⟨x,hx⟩ := (hne U hu).1
    let C := {V ∈ T | x ∈ V}
    have sub : C ⊆ T := fun _ h => h.1
    have chain : IsChain (· ⊆ ·) C := by
      intro V hv Z hz _
      obtain ⟨Y,hy,_,hy'⟩ := hfind _ ((hne _ hv.1).2.inter (hne _ hz.1).2) x ⟨hv.2,hz.2⟩
      exact (ht.2 Y hy).2.1.total ⟨hv.1,hy'.trans inter_subset_left⟩
        ⟨hz.1,hy'.trans inter_subset_right⟩
    have large : ¬C.Countable := by
      intro hc
      obtain ⟨V,hv,hxv,hsub⟩ := shrink C hc (fun _ h => (hne _ h.1).2) x (fun _ h => h.2)
      obtain ⟨Y,hy,Z,hz,hyv,hzv,hyz⟩ := hsplit V hv
      obtain ⟨y,hy'⟩ := (hne _ hy).1
      obtain ⟨z,hz'⟩ := (hne _ hz).1
      have eq (t : R) (htv : t ∈ V) : t = x := by
        obtain ⟨k,htk,hxk⟩ := both hg.2.2.2.1 t x
        obtain ⟨B,hb',hxb,hb''⟩ := hfind _ (openBall x k) x (own x k)
        have e : t * k = x * k := hb'' (hsub B ⟨hb',hxb⟩ htv)
        exact htk.symm.trans (e.trans hxk)
      exact disjoint_left.mp hyz ((eq y (hyv hy')) ▸ hy' : x ∈ Y)
        ((eq z (hzv hz')) ▸ hz' : x ∈ Z)
    obtain ⟨b,hb',h⟩ := hull ht sub chain large
    exact ⟨b,hb',h ⟨hu,hx⟩⟩
  refine ⟨R,T,ht,?_⟩
  by_contra! few
  obtain ⟨D,hd,hco,c,hc⟩ := changes ht hsp long split few
  let safe := fun n U => ∀ V ∈ D, V ⊆ U → c V ≠ n
  let G := fun n => ⋃ U ∈ {V ∈ T | safe n V}, U
  have op (n) : IsOpen (G n) := isOpen_biUnion (fun U h => (hne U h.1).2)
  have dense (n) : Dense (G n) := by
    apply dense_iff_inter_open.mpr
    rintro V hv ⟨x,hx⟩
    obtain ⟨U,hu,hxu,huv⟩ := hfind _ hv x hx
    by_cases h : safe n U
    · exact ⟨x,hx,mem_biUnion ⟨hu,h⟩ hxu⟩
    unfold safe at h
    push Not at h
    obtain ⟨Z,hz,hzu,he⟩ := h
    obtain ⟨Y,hy,Q,_,hyz,hqz,_,hq⟩ := split Z (hd hz)
    obtain ⟨y,hy'⟩ := (hne Y hy).1
    refine ⟨y,huv (hzu (hyz hy')),mem_biUnion ⟨hy,?_⟩ hy'⟩
    intro B hb' hby hbe
    have e := hc B hb' Z hz (hby.trans hyz) (hbe.trans he.symm)
    exact hq (show Q ⊆ Y from by subst B; exact hqz.trans hby)
  obtain ⟨x,hx⟩ := (BaireSpace.baire_property G op dense).nonempty
  have aux (n) : ∃ U, U ∈ T ∧ (safe n U ∧ x ∈ U) := by
    obtain ⟨U,⟨hu,hs⟩,hxu⟩ := mem_iUnion₂.mp (mem_iInter.mp hx n)
    exact ⟨U,hu,hs,hxu⟩
  choose F hf hx' using aux
  obtain ⟨V,hv,_,hsub⟩ := shrink (range F) (countable_range _)
    (by rintro _ ⟨n,rfl⟩; exact (hne _ (hf n)).2) x (by rintro _ ⟨n,rfl⟩; exact (hx' n).2)
  obtain ⟨Y,hy,hyv⟩ := hco V hv
  exact (hx' (c Y)).1 Y hy (hyv.trans (hsub _ (mem_range_self _))) rfl

abbrev I := W ⊕ ℕ
abbrev F := ZMod 2

theorem sizeI : #I = ℵ_ 1 := by
  rw [show I = (W ⊕ ℕ) from rfl, mk_sum, lift_id, lift_id, mk_nat, sizeW,
    Cardinal.add_eq_left aleph0_lt_aleph_one.le aleph0_lt_aleph_one.le]

def fam : NonUnitalSubring (I → F) where
  carrier := {a | {x | a x ≠ 0}.Countable ∧ ∃ k : F, ∃ n : ℕ, ∀ m ≥ n, a (.inr m) = k}
  zero_mem' := ⟨by simp, 0,0,fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha,k,n,he⟩ ⟨hb,l,m,hf⟩
    refine ⟨(ha.union hb).mono ?_,k+l,max n m,fun i hi => ?_⟩
    · intro x hx
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
      exact hx (by simp [h.1,h.2])
    · exact congrArg₂ (· + ·) (he i (le_trans (le_max_left _ _) hi))
        (hf i (le_trans (le_max_right _ _) hi))
  neg_mem' := by
    rintro a ⟨ha,k,n,he⟩
    exact ⟨ha.mono (fun x hx (h : a x = 0) => hx (by simp [h])), -k,n,fun i hi => congrArg Neg.neg (he i hi)⟩
  mul_mem' := by
    rintro a b ⟨ha,k,n,he⟩ ⟨_,l,m,hf⟩
    refine ⟨ha.mono (fun x hx (h : a x = 0) => hx (by simp [h])),k*l,max n m,fun i hi => ?_⟩
    exact congrArg₂ (· * ·) (he i (le_trans (le_max_left _ _) hi))
      (hf i (le_trans (le_max_right _ _) hi))

abbrev R := ↥fam

theorem eqOne (x : F) (h : x ≠ 0) : x = 1 := by
  have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact this _ h

theorem idem (a : R) : a * a = a := by
  apply Subtype.ext
  funext x
  change a.val x * a.val x = a.val x
  by_cases h : a.val x = 0
  · rw [h,zero_mul]
  rw [eqOne _ h,mul_one]

def atom (i : I) : R := by
  refine ⟨fun x => if x = i then 1 else 0, ?_⟩
  refine ⟨(countable_singleton i).mono ?_,0,?_⟩
  · intro x h
    by_contra e
    exact h (if_neg e)
  · cases i with
    | inl a => exact ⟨0,by simp⟩
    | inr n =>
      refine ⟨n+1,fun m h => if_neg ?_⟩
      intro e
      have := Sum.inr.inj e
      omega

theorem atSelf (i : I) : (atom i).val i = 1 := if_pos rfl

theorem atOther {i j : I} (h : i ≠ j) : (atom i).val j = 0 := if_neg (Ne.symm h)

theorem atom_test {a : R} {i : I} : atom i * a = atom i ↔ a.val i = 1 := by
  constructor
  · intro h
    have e : (atom i).val i * a.val i = (atom i).val i :=
      congrArg (fun b : R => b.val i) h
    simpa only [atSelf,one_mul] using e
  · intro h
    apply Subtype.ext
    funext j
    change (atom i).val j * a.val j = (atom i).val j
    by_cases he : i = j
    · subst j
      rw [h,mul_one]
    rw [atOther he,zero_mul]

theorem noMax (i : R) : ∃ a : R, a * i ≠ a := by
  by_contra! h
  have c : (univ : Set I).Countable := i.property.1.mono (by
    intro x _
    exact ne_of_eq_of_ne (atom_test.mp (h (atom x))) one_ne_zero)
  have e := le_aleph0_iff_set_countable.mpr c
  rw [mk_univ,sizeI] at e
  exact aleph0_lt_aleph_one.not_ge e

theorem sizeR (ch : 𝔠 = ℵ_ (1 : Ordinal.{0})) : #R = ℵ_ 1 := by
  apply le_antisymm
  · let code (a : R) := insert (none : Option I) (some '' {x | a.val x ≠ 0})
    have enc (a : R) : ∃ f : ℕ → Option I, range f = code a := by
      have hc : (code a).Countable := (a.property.1.image some).insert _
      exact (hc.exists_eq_range ⟨none,mem_insert _ _⟩).imp (fun _ h => h.symm)
    choose f hf using enc
    have inj : Function.Injective f := by
      intro a b h
      have e := (hf a).symm.trans ((congrArg range h).trans (hf b))
      apply Subtype.ext
      funext x
      have ex : some x ∈ code a ↔ some x ∈ code b := by rw [e]
      simp [code] at ex
      by_cases ha : a.val x = 0
      · simp [ha] at ex
        exact ha.trans ex.symm
      exact (eqOne _ ha).trans (eqOne _ (ex.mp ha)).symm
    apply (mk_le_of_injective inj).trans
    rw [mk_arrow,lift_id,lift_id,mk_nat,mk_option,sizeI,← ch,
      Cardinal.add_eq_left aleph0_lt_continuum.le (one_le_aleph0.trans aleph0_lt_continuum.le),
      continuum_power_aleph0]
  · rw [← sizeI]
    apply mk_le_of_injective (f := atom)
    intro i j h
    by_contra e
    have q := atSelf i
    rw [h,atOther (Ne.symm e)] at q
    exact zero_ne_one q

def full (a : R) := ∀ n : ℕ, a.val (.inr n) = 1

theorem boundFull (C : Set R) (hc : C.Countable) :
    ∃ i : R, full i ∧ ∀ a ∈ C, a * i = a := by
  let s := (range (Sum.inr : ℕ → I)) ∪ ⋃ a ∈ C, {x | a.val x ≠ 0}
  have hs : s.Countable := (countable_range _).union (hc.biUnion fun a _ => a.property.1)
  let f := fun x => if x ∈ s then (1 : F) else 0
  have h (n : ℕ) : f (.inr n) = 1 := if_pos (Or.inl (mem_range_self _))
  have hmem : f ∈ fam := by
    refine ⟨hs.mono ?_,1,0,fun m _ => h m⟩
    exact fun x hx => Classical.byContradiction fun e => hx (if_neg e)
  refine ⟨⟨f,hmem⟩,h,fun a ha => ?_⟩
  apply Subtype.ext
  funext x
  change a.val x * f x = a.val x
  by_cases e : a.val x = 0
  · rw [e,zero_mul]
  have he : x ∈ s := Or.inr (mem_biUnion ha e)
  simp [f,he]

theorem bounded : Bounded R := fun C hc => (boundFull C hc).imp (fun _ h => h.2)

theorem noSCP : ¬ SCP R := by
  intro h
  let g := fun n : ℕ => (Sum.inr (2*n) : I)
  have ne (n) : atom (g n) ≠ 0 := by
    intro e
    have q := atSelf (g n)
    rw [e] at q
    exact zero_ne_one (α := F) q
  have disj (m n) (he : m ≠ n) : atom (g m) * atom (g n) = 0 := by
    apply Subtype.ext
    funext x
    change (atom (g m)).val x * (atom (g n)).val x = 0
    by_cases e : g m = x
    · subst x
      have d : g n ≠ g m := by
        intro eq
        have hy : 2*n = 2*m := Sum.inr.inj eq
        omega
      rw [atOther d,mul_zero]
    rw [atOther e,zero_mul]
  obtain ⟨M,hinf,b,hb,leastB⟩ := h (fun n => atom (g n)) ne disj
  obtain ⟨k,n,hk⟩ := b.property.2
  obtain ⟨m,hm,hm'⟩ := hinf.exists_gt n
  have hk1 := (hk (2*m) (by omega)).symm.trans (atom_test.mp (hb m hm))
  let j : I := .inr (2*n+1)
  have hy : b.val j = 1 := (hk (2*n+1) (by omega)).trans hk1
  have hmin := leastB (b - atom j) (by
    intro t ht
    apply atom_test.mpr
    change b.val (g t) - (atom j).val (g t) = 1
    have d : j ≠ g t := by
      intro e
      have : 2*n+1 = 2*t := Sum.inr.inj e
      omega
    rw [atOther d,sub_zero,atom_test.mp (hb t ht)])
  have e : b.val j * (b.val j - (atom j).val j) = b.val j :=
    congrArg (fun a : R => a.val j) hmin
  rw [hy,atSelf,sub_self,mul_zero] at e
  exact zero_ne_one e

abbrev Cell := {p : R × R // full p.2}
def core (u : Cell) := ball R u.val.1 u.val.2

theorem fusion (u : ℕ → Cell) (hu : Antitone fun n => core (u n)) :
    ∃ z, ∀ n, z ∈ core (u n) := by
  let a (n : ℕ) := (u n).val.1
  let r (n : ℕ) := (u n).val.2
  have compatible (m n : ℕ) (mle : n ≤ m) (x : I) (hx : (r n).val x ≠ 0) :
      (a m).val x = (a n).val x := by
    have h : a m * r n = a n * r n := hu mle (own (a m) (r m))
    have e : (a m).val x * (r n).val x = (a n).val x * (r n).val x :=
      congrArg (fun t : R => t.val x) h
    simpa only [eqOne _ hx,mul_one] using e
  let z := fun x : I => if h : ∃ n, (r n).val x ≠ 0 then (a h.choose).val x else 0
  have val (n : ℕ) (x : I) (hx : (r n).val x ≠ 0) : z x = (a n).val x := by
    have h : ∃ i, (r i).val x ≠ 0 := ⟨n,hx⟩
    dsimp [z]
    rw [dif_pos h]
    rcases le_total n h.choose with le|le
    · exact compatible _ _ le _ hx
    exact (compatible _ _ le _ h.choose_spec).symm
  have mem : z ∈ fam := by
    obtain ⟨k,n,hk⟩ := (a 0).property.2
    have hc : (⋃ i, {x | (r i).val x ≠ 0}).Countable :=
      countable_iUnion fun i => (r i).property.1
    refine ⟨hc.mono ?_,k,n,fun m hm => ?_⟩
    · intro x hx
      by_contra e
      have : ¬∃ i, (r i).val x ≠ 0 := fun ⟨i,h⟩ => e (mem_iUnion.mpr ⟨i,h⟩)
      exact hx (dif_neg this)
    · exact (val 0 (.inr m) (ne_of_eq_of_ne ((u 0).property m) one_ne_zero)).trans (hk _ hm)
  refine ⟨⟨z,mem⟩,fun n => ?_⟩
  change (⟨z,mem⟩ : R) * r n = a n * r n
  apply Subtype.ext
  funext x
  change z x * (r n).val x = (a n).val x * (r n).val x
  by_cases e : (r n).val x = 0
  · rw [e,mul_zero,mul_zero]
  rw [val n x e]

theorem baire : @BaireSpace R (tau R) := by
  let _ := tau R
  have pick (V : Set R) (ho : IsOpen V) (hne : V.Nonempty) : ∃ u, core u ⊆ V := by
    obtain ⟨a,ha⟩ := hne
    obtain ⟨i,hi⟩ := basis idem bounded ho ha
    obtain ⟨j,hj,hij⟩ := boundFull {i} (countable_singleton _)
    exact ⟨⟨(a,j),hj⟩,(refineBall (own a i) (hij i rfl)).trans hi⟩
  constructor
  intro G op den
  apply dense_iff_inter_open.mpr
  intro V hv hne
  obtain ⟨u,hu⟩ := pick V hv hne
  have step (n : ℕ) (v : Cell) : ∃ w, core w ⊆ core v ∩ G n := by
    have hv' : IsOpen (core v) := openBall _ _
    exact pick _ (hv'.inter (op n))
      ((den n).inter_open_nonempty _ hv' ⟨v.val.1,own _ _⟩)
  choose next hn using step
  let seq : ℕ → Cell := Nat.rec u next
  have inc (n) : core (seq (n+1)) ⊆ core (seq n) ∩ G n := hn n (seq n)
  obtain ⟨z,hz⟩ := fusion seq (antitone_nat_of_succ_le fun n => (inc n).trans inter_subset_left)
  exact ⟨z,hu (hz 0),mem_iInter.mpr fun n => (inc n (hz (n+1))).2⟩

end OMA.BaireRing

open OMA.BaireRing

theorem OMA.solution : type_of% @OMA.S_mo_510658.main := by
  constructor
  · intro ch
    exact ⟨R,inferInstance,⟨idem,sizeR ch,noMax,bounded,baire⟩,noSCP⟩
  · rintro hsp ⟨A,inst,h⟩
    exact negative hsp A h

end
