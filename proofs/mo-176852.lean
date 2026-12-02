import OMAStatements.S_mo_176852

open OMA.S_mo_176852

namespace Colorful
open Finset
variable {R G P K : Type*} [Fintype R] [Fintype G] [Fintype P] [Fintype K]
variable [DecidableEq R] [DecidableEq G] [DecidableEq P] [DecidableEq K]

def eligible (a : R → G) (f : R → P) (c : G) := univ \ (fiber a c).image f

def valid (a : R → G) (L : G → Finset P) (z : R → P) :=
  localInj a z ∧ ∀ i, z i ∈ L (a i)

def clear (k : R → K) (z : R → P) (t : P) :=
  ∀ i j, k i = k j → z i = t → z j = t → i = j

theorem initial (a : R → G) (L : G → Finset P) (sz : ∀ c, (fiber a c).card ≤ (L c).card) :
    ∃ z, valid a L z := by
  classical
  have emb (c : G) : Nonempty (↥(fiber a c) ↪ ↥(L c)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using sz c
  let z (i : R) : P := (emb (a i)).some ⟨i,by simp [fiber]⟩
  refine ⟨z,?_,fun i => ((emb (a i)).some ⟨i,by simp [fiber]⟩).property⟩
  have eval (c : G) (i : R) (hi : a i=c) :
      z i = ((emb c).some ⟨i,by simp [fiber,hi]⟩).val := by subst c; rfl
  intro i j h e
  rw [eval (a j) i h,eval (a j) j rfl] at e
  exact congrArg Subtype.val ((emb (a j)).some.injective (Subtype.ext e))

theorem safety (a : R → G) (k : R → K) (two : ∀ b, (fiber k b).card ≤ 2) :
    ∃ S : Finset R, (∀ i ∈ S, ∀ j ∈ S, k i = k j → i=j) ∧
      ∀ c, 2 ≤ (fiber a c).card → ∃ i ∈ S, a i = c := by
  classical
  let D := {c : G // 2 ≤ (fiber a c).card}
  let opts (c : D) := (fiber a c.val).image k
  have hall (T : Finset D) : T.card ≤ (T.biUnion opts).card := by
    let U := T.biUnion (fun c => fiber a c.val)
    have dis : (T : Set D).PairwiseDisjoint (fun c => fiber a c.val) := by
      intro i _ j _ ne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      apply ne
      apply Subtype.ext
      simpa [fiber] using ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have low : T.card*2 ≤ U.card := by
      dsimp [U]
      rw [card_biUnion dis]
      simpa using sum_le_sum (s:=T) (f:=fun _ => 2) (fun c _ => c.property)
    have maps : ∀ i ∈ U, k i ∈ T.biUnion opts := by
      intro i hi
      obtain ⟨c,hc,he⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨c,hc,mem_image_of_mem _ he⟩
    have high : U.card ≤ (T.biUnion opts).card*2 := by
      rw [card_eq_sum_card_fiberwise maps]
      have h (b : K) : (U.filter (fun i => k i = b)).card ≤ 2 :=
        (card_le_card (filter_subset_filter _ (subset_univ U))).trans (two b)
      simpa using sum_le_sum (s:=T.biUnion opts) (fun b _ => h b)
    omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective opts).mp hall
  choose rep mem eqk using fun c => mem_image.mp (hf c)
  refine ⟨univ.image rep,?_,?_⟩
  · rintro _ hi _ hj e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    exact congrArg rep (inj ((eqk i).symm.trans (e.trans (eqk j))))
  · intro c hc
    exact ⟨rep ⟨c,hc⟩,mem_image_of_mem _ (mem_univ _),(mem_filter.mp (mem ⟨c,hc⟩)).2⟩

theorem third (k : R → K) (two : ∀ b, (fiber k b).card ≤ 2)
    {i j u : R} (ne : i≠j) (e : k i=k j) (hu : k u=k i) :
    u=i ∨ u=j := by
  by_contra! hn
  have sub : {i,j,u} ⊆ fiber k (k i) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp_all [fiber]
  have h := (card_le_card sub).trans (two _)
  simp [ne,Ne.symm hn.1,Ne.symm hn.2] at h

theorem preserve (k : R → K) (two : ∀ b, (fiber k b).card ≤ 2)
    (z z' : R → P) (t : P) {i j : R} (ne : i≠j) (ij : k i=k j) (hj : z' j=t)
    (keep : ∀ u, u≠i → z' u≠t → z' u=z u) :
    ∀ b, b≠t → clear k z b → clear k z' b := by
  intro b bt old u v e hu hv
  have unique (v : R) (ev : k v=k i) (eb : z' v=b) : v=i := by
    rcases third k two ne ij ev with h | h
    · exact h
    · subst v
      exact False.elim (bt (eb.symm.trans hj))
  by_cases ui : u=i
  · subst u
    exact (unique v e.symm hv).symm
  by_cases vi : v=i
  · subst v
    exact unique u e hu
  apply old u v e
  · exact (keep u ui (hu ▸ bt)).symm.trans hu
  · exact (keep v vi (hv ▸ bt)).symm.trans hv

def unsettled (S : Finset R) (z : R → P) (t : P) :=
  univ.filter (fun i => i ∉ S ∧ z i=t)

theorem decrease (S : Finset R) (z z' : R → P) (t : P) (i : R) (hi : i∉S)
    (was : z i=t) (now : z' i≠t) (keep : ∀ u, u∉S → u≠i → z' u=z u) :
    (unsettled S z' t).card < (unsettled S z t).card := by
  have hsub : unsettled S z' t ⊆ unsettled S z t := by
    intro u hu
    obtain ⟨hs,h⟩ := (mem_filter.mp hu).2
    have ne : u≠i := fun e => now (e ▸ h)
    exact mem_filter.mpr ⟨mem_univ _,hs,(keep u hs ne).symm.trans h⟩
  apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩)
  intro eq
  have inold : i∈unsettled S z t := by simp [unsettled,hi,was]
  rw [← eq] at inold
  exact now (mem_filter.mp inold).2.2

theorem progress (a : R → G) (k : R → K) (L : G → Finset P)
    (two : ∀ b, (fiber k b).card ≤ 2) (room : ∀ c, 2 ≤ (L c).card)
    (S : Finset R) (protect : ∀ c, 2 ≤ (fiber a c).card → ∃ u∈S,a u=c)
    (z : R → P) (hz : valid a L z) (t : P)
    {i j : R} (ne : i≠j) (ij : k i=k j) (zi : z i=t) (zj : z j=t) (hi : i∉S) :
    ∃ z', valid a L z' ∧ (∀ b, b≠t → clear k z b → clear k z' b) ∧
      (unsettled S z' t).card < (unsettled S z t).card := by
  classical
  have sep : a i ≠ a j := fun eq => ne (hz.1 i j eq (zi.trans zj.symm))
  by_cases big : 2 ≤ (fiber a (a i)).card
  · obtain ⟨u,safe,au⟩ := protect _ big
    have ui : u≠i := fun e => hi (e ▸ safe)
    have uj : u≠j := fun e => sep ((e ▸ au).symm)
    have zu : z u≠t := fun h => ui (hz.1 u i au (h.trans zi.symm))
    let p := Equiv.swap i u
    have grp (x : R) : a (p x)=a x := by
      by_cases h : x=i
      · subst x
        simpa [p] using au
      by_cases g : x=u
      · subst x
        simpa [p] using au.symm
      simp [p,Equiv.swap_apply_of_ne_of_ne h g]
    let z' := z ∘ p
    have fixed (x : R) (xi : x≠i) (xu : x≠u) : z' x=z x := by
      simp [z',p,Equiv.swap_apply_of_ne_of_ne xi xu]
    have atU : z' u=t := by simpa [z',p] using zi
    have atI : z' i≠t := by simpa [z',p] using zu
    refine ⟨z',⟨?_,?_⟩,?_,?_⟩
    · intro v w eq ev
      exact p.injective (hz.1 _ _ ((grp v).trans (eq.trans (grp w).symm)) ev)
    · intro x
      simpa [z',grp] using hz.2 (p x)
    · apply preserve k two z z' t ne ij ((fixed j ne.symm uj.symm).trans zj)
      intro v vi vt
      exact fixed v vi (fun e => vt (e ▸ atU))
    · exact decrease S z z' t i hi zi atI (fun v hs vi => fixed v vi (fun e => hs (e ▸ safe)))
  · have uniq (u : R) (h : a u=a i) : u=i := by
      by_contra ne'
      have sub : {u,i} ⊆ fiber a (a i) := by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [fiber,h]
      exact big (by simpa [ne'] using card_le_card sub)
    obtain ⟨v,hv,vt⟩ : ∃ v∈L (a i), v ≠ t := by
      by_contra! fail
      have ss : L (a i) ⊆ {t} := fun x hx => by simp [fail x hx]
      have h := card_le_card ss
      simp at h
      have := room (a i)
      omega
    let z' := Function.update z i v
    have fixed (x : R) (xi : x≠i) : z' x=z x := Function.update_of_ne xi _ _
    refine ⟨z',⟨?_,?_⟩,?_,?_⟩
    · intro x y e eq
      by_cases hx : x=i
      · subst x
        exact (uniq y e.symm).symm
      by_cases hy : y=i
      · subst y
        exact uniq x e
      exact hz.1 x y e ((fixed x hx).symm.trans (eq.trans (fixed y hy)))
    · intro x
      by_cases ex : x=i
      · subst x
        simpa [z'] using hv
      · rw [fixed x ex]
        exact hz.2 x
    · exact preserve k two z z' t ne ij ((fixed j ne.symm).trans zj) (fun x ne' _ => fixed x ne')
    · exact decrease S z z' t i hi zi (by simpa [z'] using vt) (fun x _ ne' => fixed x ne')

theorem schedule (a : R → G) (k : R → K) (L : G → Finset P)
    (two : ∀ b, (fiber k b).card ≤ 2) (room : ∀ c, 2 ≤ (L c).card)
    (sz : ∀ c, (fiber a c).card ≤ (L c).card) :
    ∃ z, valid a L z ∧ ∀ t, clear k z t := by
  classical
  obtain ⟨S,dis,protect⟩ := safety a k two
  have forSet (T : Finset P) : ∃ z, valid a L z ∧ ∀ b∈T, clear k z b := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨z,h⟩ := initial a L sz
      exact ⟨z,h,by simp⟩
    | @insert t T ht ih =>
      obtain ⟨z,hz,old⟩ := ih
      let feasible (n : ℕ) := ∃ f, valid a L f ∧ (∀ b∈T, clear k f b) ∧ (unsettled S f t).card=n
      have ex : ∃ n, feasible n := ⟨_,z,hz,old,rfl⟩
      obtain ⟨f,hf,prev,count⟩ := Nat.find_spec ex
      have good : clear k f t := by
        intro i j ij fi fj
        by_contra ne
        have rule (u v : R) (neq : u≠v) (e : k u=k v) (fu : f u=t) (fv : f v=t) (hs : u∉S) :
            False := by
          obtain ⟨g,hg,keep,lt⟩ := progress a k L two room S protect f hf t neq e fu fv hs
          exact Nat.find_min ex (lt.trans_eq count) ⟨g,hg,fun b hb => keep b (fun h => ht (h ▸ hb)) (prev b hb),rfl⟩
        by_cases hs : i∈S
        · exact rule j i (Ne.symm ne) ij.symm fj fi (fun hj => ne (dis i hs j hj ij))
        · exact rule i j ne ij fi fj hs
      exact ⟨f,hf,fun b hb => (mem_insert.mp hb).elim (fun e => e ▸ good) (prev b)⟩
  simpa using forSet univ

def repeated (f : R → P) (c : P) := ∃ i j, i≠j ∧ f i=c ∧ f j=c

theorem sphere_of_valid {a : R → G} {f g : R → P} (hf : localInj a f)
    (hg : valid a (eligible a f) g) : sphere a f g := by
  have diff (i j : R) (h : a i=a j) : g i≠f j := by
    intro e
    have hh := (mem_sdiff.mp (hg.2 i)).2
    exact hh (mem_image.mpr ⟨j,by simp [fiber,h],e.symm⟩)
  refine ⟨fun i => (diff i i rfl).symm,?_⟩
  intro pick i j eq v
  cases hi : pick i <;> cases hj : pick j <;> simp [hi,hj] at v
  · exact hf i j eq v
  · exact False.elim (diff j i eq.symm v.symm)
  · exact False.elim (diff i j eq v)
  · exact hg.1 i j eq v

theorem choose_second (a : R → G) (f : R → P) (hf : localInj a f)
    (n : 3 ≤ Fintype.card P) (small : ∀ c, 2*(fiber a c).card ≤ Fintype.card P)
    (except : P) (rep : ∀ c, c≠except → repeated f c) :
    ∃ g, sphere a f g ∧ isolates f g := by
  classical
  let D := {c : P // c≠except}
  choose x y apart hx hy using fun c : D => rep c.val c.property
  let token (i : R) : P ⊕ R := if h : f i=except then .inr i else
    if i=x ⟨f i,h⟩ ∨ i=y ⟨f i,h⟩ then .inl (f i) else .inr i
  have tokenLeft (i : R) (c : P) : token i = .inl c →
      ∃ h : c≠except, i=x ⟨c,h⟩ ∨ i=y ⟨c,h⟩ := by
    intro hit
    dsimp [token] at hit
    split at hit
    · contradiction
    · rename_i h
      split at hit
      · rename_i row
        cases hit
        exact ⟨h,row⟩
      · contradiction
  have tokenRight (i j : R) (h : token i = .inr j) : i=j := by
    dsimp [token] at h
    split at h
    · simpa using h
    · split at h <;> simp_all
  have bound (b : P ⊕ R) : (fiber token b).card ≤ 2 := by
    cases b with
    | inr j =>
      have sub : fiber token (.inr j) ⊆ {j} := fun i hi =>
        mem_singleton.mpr (tokenRight i j (mem_filter.mp hi).2)
      exact (card_le_card sub).trans (by simp)
    | inl c =>
      by_cases h : c=except
      · have empty : fiber token (.inl c) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨ne,_⟩ := tokenLeft i c (mem_filter.mp hi).2
          exact ne h
        simp [empty]
      · have sub : fiber token (.inl c) ⊆ {x ⟨c,h⟩,y ⟨c,h⟩} := by
          intro i hi
          obtain ⟨_,row⟩ := tokenLeft i c (mem_filter.mp hi).2
          simpa using row
        exact (card_le_card sub).trans card_le_two
  have budget (c : G) : (fiber a c).card ≤ (eligible a f c).card ∧ 2 ≤ (eligible a f c).card := by
    have h := card_image_le (s:=fiber a c) (f:=f)
    have := small c
    simp only [eligible,card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨g,hg,agreement⟩ := schedule a token (eligible a f) bound (fun c => (budget c).2) (fun c => (budget c).1)
  refine ⟨g,sphere_of_valid hf hg,?_⟩
  intro σ h
  have fixed (c : D) : σ c.val=c.val := by
    have xx := hx c
    have yy := hy c
    by_contra bad
    have gx := (h (x c)).resolve_left (by simpa [xx] using bad)
    have gy := (h (y c)).resolve_left (by simpa [yy] using bad)
    have tx : token (x c)=Sum.inl c.val := by simp [token,xx,c.property]
    have ty : token (y c)=Sum.inl c.val := by simp [token,yy,c.property]
    exact apart c (agreement (σ c.val) _ _ (tx.trans ty.symm)
      (by simpa [xx] using gx.symm) (by simpa [yy] using gy.symm))
  intro c
  by_cases e : c=except
  · subst c
    by_contra b
    exact b (σ.injective (fixed ⟨σ except,b⟩))
  · exact fixed ⟨c,e⟩

theorem two_obstruction {a : R → G} (f g : R → Bool) (h : sphere a f g) :
    ¬isolates f g := by
  intro iso
  let swap := Equiv.swap false true
  have ok (i : R) : swap (f i)=f i ∨ swap (f i)=g i := by
    have neq := h.1 i
    right
    cases e : f i <;> cases d : g i <;> simp_all [swap]
  have := iso swap ok false
  simp [swap] at this

theorem distinct_geometry {d : ℕ} (p : R → (Fin d → ℝ)) (pinj : Function.Injective p)
    (f : R → P) [Nonempty P] (x : Fin d → ℝ)
    (common : ∀ c, x ∈ convexHull ℝ (p '' {i | f i=c})) :
    ∃ e : P, ∀ c, c≠e → repeated f c := by
  classical
  have lone (c : P) (bad : ¬repeated f c) : ∃ i, f i=c ∧ p i=x := by
    have inhabited : ∃ i, f i=c := by
      by_contra! none
      have empty : {i | f i=c} = (∅ : Set R) := Set.eq_empty_iff_forall_notMem.mpr none
      simpa [empty] using common c
    obtain ⟨i,hi⟩ := inhabited
    have single : {j | f j=c} = ({i} : Set R) := by
      ext j
      constructor
      · intro hj
        by_contra ne
        exact bad ⟨j,i,by simpa using ne,hj,hi⟩
      · rintro rfl
        exact hi
    have e := common c
    simp [single] at e
    exact ⟨i,hi,e.symm⟩
  by_cases h : ∃ c, ¬repeated f c
  · obtain ⟨e,he⟩ := h
    refine ⟨e,fun c ce => ?_⟩
    by_contra fail
    obtain ⟨i,hi,pi⟩ := lone c fail
    obtain ⟨j,hj,pj⟩ := lone e he
    exact ce (hi.symm.trans ((congrArg f (pinj (pi.trans pj.symm))).trans hj))
  · exact ⟨Classical.arbitrary _,fun c _ => by_contra fun b => h ⟨c,b⟩⟩

theorem mixed {a : R → G} {f g : R → P} (s : sphere a f g) {i j : R}
    (grp : a i=a j) : g i ≠ f j := by
  classical
  intro e
  by_cases h : i=j
  · subst j
    exact s.1 i e.symm
  · let take (v : R) := decide (v=i)
    have hh := s.2 take i j grp
    exact h (hh (by simpa [take,Ne.symm h] using e))

theorem necessary {a : R → G} {f g : R → P} (s : sphere a f g) (c : G) :
    2*(fiber a c).card ≤ Fintype.card P := by
  classical
  let I := fiber a c
  have h (i : R) (hi : i ∈ I) : a i=c := (mem_filter.mp hi).2
  have injF : Set.InjOn f (I : Set R) := fun i hi j hj e =>
    s.2 (fun _ => false) i j ((h i hi).trans (h j hj).symm) (by simpa using e)
  have injG : Set.InjOn g (I : Set R) := fun i hi j hj e =>
    s.2 (fun _ => true) i j ((h i hi).trans (h j hj).symm) (by simpa using e)
  have dis : Disjoint (I.image g) (I.image f) := by
    rw [disjoint_left]
    rintro _ hg hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    obtain ⟨j,hj,e⟩ := mem_image.mp hf
    exact mixed s ((h i hi).trans (h j hj).symm) e.symm
  have hc := card_le_univ (I.image g ∪ I.image f)
  rw [card_union_of_disjoint dis,card_image_of_injOn injF,card_image_of_injOn injG] at hc
  simpa only [two_mul] using hc

theorem star_local {V : Type*} : localInj (@starColor V) starFace := by
  rintro (i|i) (j|j) e h <;> simp_all [starColor,starFace]

theorem star_half {V : Type*} [Fintype V] [DecidableEq V] (n : 3 ≤ Fintype.card V)
    (c : Option V) : 2*(fiber starColor c).card ≤ Fintype.card (Option V) := by
  have hc : (fiber starColor c).card ≤ 2 := by
    cases c with
    | none =>
      have sub : fiber (@starColor V) none ⊆ {Sum.inr none} := by
        rintro (i|i) h <;> simpa [starColor] using (mem_filter.mp h).2
      exact (card_le_card sub).trans (by simp)
    | some c =>
      have sub : fiber (@starColor V) (some c) ⊆ {Sum.inl c,Sum.inr (some c)} := by
        rintro (i|i) h <;> simpa [starColor] using (mem_filter.mp h).2
      exact (card_le_card sub).trans card_le_two
  simp only [Fintype.card_option]
  omega

theorem permutation_cycle {V : Type*} [Finite V] [Nonempty V] (h : V → V) (no : ∀ v,h v≠v) :
    ∃ π : Equiv.Perm V, (∀ v, π v=v ∨ π v=h v) ∧ ∃ v, π v≠v := by
  classical
  let T := Function.periodicPts h
  let u : Equiv.Perm T := (Function.bijOn_periodicPts h).equiv h
  let π := Equiv.Perm.ofSubtype u
  have on (v : V) (ok : v∈T) : π v=h v := by
    exact Equiv.Perm.ofSubtype_apply_of_mem u ok
  refine ⟨π,fun v => ?_,?_⟩
  · by_cases ok : v∈T
    · exact Or.inr (on v ok)
    · exact Or.inl (Equiv.Perm.ofSubtype_apply_of_not_mem u ok)
  · let start : V := Classical.arbitrary _
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => h^[n] start)
    have hit (i j : ℕ) (lt : i<j) (eq : h^[i] start=h^[j] start) : ∃ v, v∈T := by
      refine ⟨h^[i] start, j-i,by omega,?_⟩
      change h^[j-i] (h^[i] start) = h^[i] start
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le,← eq]
    have ex : ∃ v, v∈T := (lt_or_gt_of_ne ne).elim (fun lt => hit _ _ lt e) (fun lt => hit _ _ lt e.symm)
    obtain ⟨v,ok⟩ := ex
    exact ⟨v,fun eq => no v ((on v ok).symm.trans eq)⟩

theorem star_impossible {V : Type*} [Fintype V] [Nonempty V] (g : V ⊕ Option V → Option V)
    (s : sphere starColor starFace g) : ¬isolates starFace g := by
  classical
  have someVal (v : V) : ∃ j, g (.inl v)=some j := by
    have ne : g (.inl v) ≠ none := mixed s (i:=.inl v) (j:=.inr (some v)) rfl
    cases e : g (.inl v) with
    | none => contradiction
    | some j => exact ⟨_,rfl⟩
  choose h hh using someVal
  have no (v : V) : h v≠v := fun e => s.1 (.inl v) (by simpa [starFace,hh,e])
  obtain ⟨π,perm,v,ne⟩ := permutation_cycle h no
  intro iso
  have chosen (i : V ⊕ Option V) :
      π.optionCongr (starFace i)=starFace i ∨ π.optionCongr (starFace i)=g i := by
    cases i with
    | inr i => simp [starFace]
    | inl i =>
      rcases perm i with eq | eq
      · left; simp [starFace,eq]
      · right; simp [starFace,eq,hh]
  have fixed := iso π.optionCongr chosen (some v)
  exact ne (by simpa using fixed)

end Colorful

open Colorful

theorem OMA.solution : type_of% @OMA.S_mo_176852.main := by
  refine ⟨?_,fun _ _ _ f g h => two_obstruction f g h,?_⟩
  · intro rows colors r d a f p x hr hf hp common
    haveI : NeZero r := ⟨by omega⟩
    constructor
    · rintro ⟨g,hg,_⟩ c
      simpa using necessary hg c
    · intro sizes
      obtain ⟨e,he⟩ := distinct_geometry p hp f x common
      exact choose_second a f hf (by simpa using hr) (by simpa using sizes) e he
  · intro n hn
    haveI : NeZero n := ⟨by omega⟩
    refine ⟨star_local,fun c => ?_,?_⟩
    · simpa using star_half (V:=Fin n) (by simpa using hn) c
    · rintro ⟨g,s,i⟩
      exact star_impossible g s i
