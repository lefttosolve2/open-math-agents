import OMAStatements.S_mo_241776

namespace OMA.X_mo_241776
open OMA.S_mo_241776

variable {G X I J : Type} [Group G]

theorem edge_mul (gens : J → G) (words : G → List J) (hw : ∀ g, wordValue gens (words g) = g)
    (t : Table G X) (ht : edgeTest gens t) : ∀ g h, t (g * h) = t g * t h := by
  have key : ∀ (w : List J) (g : G),
      t (g * (w.map gens).prod) = t g * (w.map (fun j => t (gens j))).prod := by
    intro w
    induction w with
    | nil => intro g; simp
    | cons j w ih =>
      intro g
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, ih, ht.2, mul_assoc]
  intro g h
  have hh : h = ((words h).map gens).prod := (hw h).symm
  have e1 := key (words h) g
  have e2 := key (words h) 1
  rw [← hh] at e1 e2
  rw [one_mul, ht.1, one_mul] at e2
  rw [e1, e2]

def orb (a : Table G X) (x : X) : Set X := Set.range (fun g => a g x)

def desc (c : X → I) (t : Table G X) (x : X) : Set G × (G → I) :=
  (({g | t g x = x} : Set G), fun g => c (t g x))

theorem mem_orb (a : Table G X) (k : G) (x : X) : a k x ∈ orb a x := ⟨k, rfl⟩

theorem act_mul {a : Table G X} (ha : ∀ g h, a (g * h) = a g * a h) (g h : G) (x : X) :
    a (g * h) x = a g (a h x) := by rw [ha]; rfl

theorem act_one' {a : Table G X} (ha1 : a 1 = 1) (x : X) : a 1 x = x := by rw [ha1]; rfl

theorem mem_orb_self {a : Table G X} (ha1 : a 1 = 1) (x : X) : x ∈ orb a x :=
  ⟨1, act_one' ha1 x⟩

theorem orb_eq_of_mem {a : Table G X} (ha : ∀ g h, a (g * h) = a g * a h) {x y : X}
    (h : y ∈ orb a x) : orb a y = orb a x := by
  obtain ⟨k, rfl⟩ := h
  ext z; constructor
  · rintro ⟨g, rfl⟩; exact ⟨g * k, act_mul ha g k x⟩
  · rintro ⟨g, rfl⟩
    refine ⟨g * k⁻¹, ?_⟩
    show a (g * k⁻¹) (a k x) = a g x
    rw [← act_mul ha, mul_assoc, inv_mul_cancel, mul_one]

theorem act_eq_iff {a : Table G X} (ha : ∀ g h, a (g * h) = a g * a h) (ha1 : a 1 = 1)
    (g h : G) (x : X) : a g x = a h x ↔ a (h⁻¹ * g) x = x := by
  rw [act_mul ha]
  constructor
  · intro e; rw [e, ← act_mul ha, inv_mul_cancel, act_one' ha1]
  · intro e
    have := congrArg (a h) e
    rwa [← act_mul ha, mul_inv_cancel, act_one' ha1] at this

theorem transfer {a b : Table G X} (ha : ∀ g h, a (g * h) = a g * a h) (ha1 : a 1 = 1)
    (hb : ∀ g h, b (g * h) = b g * b h) (hb1 : b 1 = 1) {c : X → I} {r y : X}
    (hd : desc c b y = desc c a r) (g h : G) : b g y = b h y ↔ a g r = a h r := by
  rw [act_eq_iff hb hb1, act_eq_iff ha ha1]
  have := congrArg Prod.fst hd
  exact Set.ext_iff.mp this (h⁻¹ * g)

theorem match_lemma {α β γ : Type} [Inhabited β] (f : α → γ) (g : β → γ) (s : Finset α) :
    ∀ (t : Finset β), s.val.map f = t.val.map g →
      ∃ E : α → β, (∀ x ∈ s, E x ∈ t ∧ g (E x) = f x) ∧
        ∀ x ∈ s, ∀ x' ∈ s, E x = E x' → x = x' := by
  classical
  induction s using Finset.cons_induction with
  | empty => intro t _; exact ⟨fun _ => default, by simp, by simp⟩
  | cons x s hx ih =>
    intro t h
    rw [Finset.cons_val, Multiset.map_cons] at h
    have hmem : f x ∈ t.val.map g := by rw [← h]; exact Multiset.mem_cons_self _ _
    obtain ⟨y, hy, hgy⟩ := Multiset.mem_map.mp hmem
    have ht : y ::ₘ (t.erase y).val = t.val := by
      rw [Finset.erase_val]; exact Multiset.cons_erase hy
    rw [← ht, Multiset.map_cons, hgy] at h
    obtain ⟨E, hE1, hE2⟩ := ih (t.erase y) ((Multiset.cons_inj_right _).mp h)
    refine ⟨fun z => if z = x then y else E z, ?_, ?_⟩
    · intro z hz
      dsimp only
      rcases Finset.mem_cons.mp hz with hz | hz
      · rw [if_pos hz, hz]; exact ⟨hy, hgy⟩
      · have hzx : z ≠ x := fun e => hx (e ▸ hz)
        rw [if_neg hzx]
        exact ⟨Finset.mem_of_mem_erase (hE1 z hz).1, (hE1 z hz).2⟩
    · intro z hz z' hz' hzz
      dsimp only at hzz
      rcases Finset.mem_cons.mp hz with hz | hz <;> rcases Finset.mem_cons.mp hz' with hz' | hz'
      · exact hz.trans hz'.symm
      · have hne : z' ≠ x := fun e => hx (e ▸ hz')
        rw [if_pos hz, if_neg hne] at hzz
        exact absurd hzz.symm (Finset.ne_of_mem_erase (hE1 z' hz').1)
      · have hne : z ≠ x := fun e => hx (e ▸ hz)
        rw [if_neg hne, if_pos hz'] at hzz
        exact absurd hzz (Finset.ne_of_mem_erase (hE1 z hz).1)
      · have h1 : z ≠ x := fun e => hx (e ▸ hz)
        have h2 : z' ≠ x := fun e => hx (e ▸ hz')
        rw [if_neg h1, if_neg h2] at hzz
        exact hE2 z hz z' hz' hzz

theorem mem_parts [Fintype X] (t : Table G X) (O : Set X) : O ∈ parts t ↔ ∃ x, orb t x = O := by
  unfold parts orb; simp

theorem same_profile [Fintype X] (c : X → I) {a b : Table G X} (h : same c a b) :
    profile c a = profile c b := by
  classical
  obtain ⟨π, hc, hπ⟩ := h
  have himg : ∀ x, π '' Set.range (fun g => a g x) = Set.range (fun g => b g (π x)) := by
    intro x; rw [← Set.range_comp]; congr 1; funext g; exact hπ g x
  have hparts : parts b = (parts a).image (fun O => π '' O) := by
    ext O
    simp only [parts, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨π.symm x, rfl⟩, by rw [himg, Equiv.apply_symm_apply]⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨π x, (himg x).symm⟩
  have hdesc : ∀ x, desc c b (π x) = desc c a x := by
    intro x
    refine Prod.ext ?_ ?_
    · ext g
      show b g (π x) = π x ↔ a g x = x
      rw [← hπ]; exact π.injective.eq_iff
    · funext g
      show c (b g (π x)) = c (a g x)
      rw [← hπ, hc]
  unfold profile
  rw [hparts, Finset.image_val_of_injOn (Set.injOn_of_injective (Set.image_injective.mpr π.injective)),
    Multiset.map_map]
  apply Multiset.map_congr rfl
  intro O _
  show partName c a O = partName c b (π '' O)
  unfold partName
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨π x, ⟨x, hx, rfl⟩, hdesc x⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (hdesc x).symm⟩

theorem profile_same [Fintype X] {a b : Table G X} (ha : ∀ g h, a (g * h) = a g * a h)
    (ha1 : a 1 = 1) (hb : ∀ g h, b (g * h) = b g * b h) (hb1 : b 1 = 1) (c : X → I)
    (hp : profile c a = profile c b) : same c a b := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, fun x => isEmptyElim x, fun g x => isEmptyElim x⟩
  have hm : (parts a).val.map (partName c a) = (parts b).val.map (partName c b) := hp
  obtain ⟨E, hE1, hE2⟩ := match_lemma (partName c a) (partName c b) (parts a) (parts b) hm
  have hroot : ∀ O, O ∈ parts a → ∃ r y, r ∈ O ∧ y ∈ E O ∧ desc c b y = desc c a r := by
    intro O hO
    obtain ⟨x, rfl⟩ := (mem_parts a O).mp hO
    have hx : desc c a x ∈ partName c a (orb a x) := ⟨x, mem_orb_self ha1 x, rfl⟩
    rw [← (hE1 _ hO).2] at hx
    obtain ⟨y, hy, hyd⟩ := hx
    exact ⟨x, y, mem_orb_self ha1 x, hy, hyd⟩
  choose! Ra Rb hR using hroot
  have hmem : ∀ x, orb a x ∈ parts a := fun x => (mem_parts a _).mpr ⟨x, rfl⟩
  have hG : ∀ x, ∃ g, a g (Ra (orb a x)) = x := by
    intro x
    have h1 := (hR _ (hmem x)).1
    have h2 : x ∈ orb a (Ra (orb a x)) := by
      rw [orb_eq_of_mem ha h1]; exact mem_orb_self ha1 x
    exact h2
  choose Gx hGx using hG
  have hEorb : ∀ x, orb b (Rb (orb a x)) = E (orb a x) := by
    intro x
    obtain ⟨z, hz⟩ := (mem_parts b _).mp (hE1 _ (hmem x)).1
    have hy := (hR _ (hmem x)).2.1
    rw [← hz] at hy ⊢
    exact orb_eq_of_mem hb hy
  let f : X → X := fun x => b (Gx x) (Rb (orb a x))
  have hinj : Function.Injective f := by
    intro x1 x2 h12
    change b (Gx x1) (Rb (orb a x1)) = b (Gx x2) (Rb (orb a x2)) at h12
    have ho : orb a x1 = orb a x2 := by
      apply hE2 _ (hmem x1) _ (hmem x2)
      rw [← hEorb x1, ← hEorb x2]
      have m1 := orb_eq_of_mem hb (mem_orb b (Gx x1) (Rb (orb a x1)))
      have m2 := orb_eq_of_mem hb (mem_orb b (Gx x2) (Rb (orb a x2)))
      rw [h12] at m1
      exact m1.symm.trans m2
    have e1 := hGx x1
    have e2 := hGx x2
    rw [ho] at e1 h12
    calc x1 = a (Gx x1) (Ra (orb a x2)) := e1.symm
      _ = a (Gx x2) (Ra (orb a x2)) := (transfer ha ha1 hb hb1 (hR _ (hmem x2)).2.2 _ _).mp h12
      _ = x2 := e2
  have hequi : ∀ k x, f (a k x) = b k (f x) := by
    intro k x
    have ho : orb a (a k x) = orb a x := orb_eq_of_mem ha (mem_orb a k x)
    have e1 := hGx (a k x)
    have e2 := hGx x
    rw [ho] at e1
    show b (Gx (a k x)) (Rb (orb a (a k x))) = b k (b (Gx x) (Rb (orb a x)))
    rw [ho, ← act_mul hb]
    apply (transfer ha ha1 hb hb1 (hR _ (hmem x)).2.2 _ _).mpr
    rw [e1, act_mul ha, e2]
  have hcol : ∀ x, c (f x) = c x := by
    intro x
    have h3 : c (b (Gx x) (Rb (orb a x))) = c (a (Gx x) (Ra (orb a x))) :=
      congrFun (congrArg Prod.snd (hR _ (hmem x)).2.2) (Gx x)
    exact h3.trans (congrArg c (hGx x))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun x => hcol x,
    fun g x => hequi g x⟩

theorem select_sub (rel : Table G X → Table G X → Prop) {inst : DecidableRel rel}
    (L : List (Table G X)) : ∀ t ∈ select rel L, t ∈ L := by
  induction L with
  | nil => intro t ht; simp [select] at ht
  | cons u us ih =>
    intro t ht
    simp only [select] at ht
    split_ifs at ht with h
    · exact List.mem_cons_of_mem _ (ih t ht)
    · rcases List.mem_cons.mp ht with h' | h'
      · simp [h']
      · exact List.mem_cons_of_mem _ (ih t h')

theorem select_pairwise (rel : Table G X → Table G X → Prop) {inst : DecidableRel rel}
    (L : List (Table G X)) : (select rel L).Pairwise (fun t u => ¬ rel t u) := by
  induction L with
  | nil => simp [select]
  | cons u us ih =>
    simp only [select]
    split_ifs with h
    · exact ih
    · refine List.Pairwise.cons ?_ ih
      intro v hv hr
      apply h
      exact List.any_eq_true.mpr ⟨v, hv, decide_eq_true hr⟩

theorem select_cover (rel : Table G X → Table G X → Prop) {inst : DecidableRel rel}
    (hrefl : ∀ t, rel t t) (L : List (Table G X)) :
    ∀ s ∈ L, ∃ t ∈ select rel L, rel s t := by
  induction L with
  | nil => intro s hs; simp at hs
  | cons u us ih =>
    intro s hs
    simp only [select]
    split_ifs with h
    · obtain ⟨v, hv, hv'⟩ := List.any_eq_true.mp h
      rcases List.mem_cons.mp hs with hs | hs
      · subst hs; exact ⟨v, hv, of_decide_eq_true hv'⟩
      · exact ih s hs
    · rcases List.mem_cons.mp hs with hs | hs
      · subst hs; exact ⟨s, by simp, hrefl s⟩
      · obtain ⟨t, ht, hst⟩ := ih s hs
        exact ⟨t, List.mem_cons_of_mem _ ht, hst⟩

theorem select_filter_cover (rel : Table G X → Table G X → Prop) {inst : DecidableRel rel}
    (p : Table G X → Bool) (L : List (Table G X)) (s : Table G X) (hs : s ∈ L) (hp : p s = true)
    (hrefl : ∀ t, rel t t) : ∃ t ∈ select rel (L.filter p), rel s t :=
  select_cover rel hrefl _ s (List.mem_filter.mpr ⟨hs, hp⟩)

theorem select_filter_sub (rel : Table G X → Table G X → Prop) {inst : DecidableRel rel}
    (p : Table G X → Bool) (L : List (Table G X)) (t : Table G X)
    (ht : t ∈ select rel (L.filter p)) : p t = true :=
  (List.mem_filter.mp (select_sub rel _ t ht)).2

theorem rep_filter [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
    (gens : J → G) (words : G → List J) (color : X → I) (allowed : G → I → I → Prop)
    (t : Table G X) (ht : t ∈ representatives gens words color allowed) :
    edgeTest gens t ∧ permitted color allowed t := by
  unfold representatives at ht
  have := select_filter_sub _ _ _ t ht
  simpa only [decide_eq_true_eq] using this

theorem rep_pairwise [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
    (gens : J → G) (words : G → List J) (color : X → I) (allowed : G → I → I → Prop) :
    (representatives gens words color allowed).Pairwise (fun t u => ¬ same color t u) := by
  unfold representatives
  refine List.Pairwise.imp ?_ (select_pairwise _ _)
  intro a b h hs
  exact h (same_profile color hs)

theorem rep_cover [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
    (gens : J → G) (words : G → List J) (hw : ∀ g, wordValue gens (words g) = g)
    (color : X → I) (allowed : G → I → I → Prop)
    (ρ : G →* Equiv.Perm X) (hρ : permitted color allowed ρ) :
    ∃ t ∈ representatives gens words color allowed, same color ρ t := by
  have hbuild : (⇑ρ : Table G X) = build words (fun j => ρ (gens j)) := by
    funext g
    show ρ g = ((words g).map (fun j => ρ (gens j))).prod
    have := map_list_prod ρ ((words g).map gens)
    rw [List.map_map] at this
    have hw' : ((words g).map gens).prod = g := hw g
    rw [hw'] at this
    exact this
  have hmem : (⇑ρ : Table G X) ∈
      (Finset.univ : Finset (J → Equiv.Perm X)).toList.map (build words) :=
    List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_univ _), hbuild.symm⟩
  have key : ∃ t ∈ representatives gens words color allowed, profile color ρ = profile color t := by
    unfold representatives
    exact select_filter_cover _ _ _ _ hmem
      (by simp only [decide_eq_true_eq]; exact ⟨⟨map_one ρ, fun g j => map_mul ρ g (gens j)⟩, hρ⟩)
      (by intro t; rfl)
  obtain ⟨t, ht, hp⟩ := key
  have hte := (rep_filter gens words color allowed t ht).1
  exact ⟨t, ht, profile_same (fun g h => map_mul ρ g h) (map_one ρ)
    (edge_mul gens words hw t hte) hte.1 color hp⟩

end OMA.X_mo_241776

theorem OMA.solution : type_of% @OMA.S_mo_241776.main := by
  intro G X I J _ _ _ _ _ _ gens words hw color allowed out
  refine ⟨fun t ht => ?_, OMA.X_mo_241776.rep_pairwise gens words color allowed,
    fun ρ hρ => OMA.X_mo_241776.rep_cover gens words hw color allowed ρ hρ⟩
  obtain ⟨hedge, hperm⟩ := OMA.X_mo_241776.rep_filter gens words color allowed t ht
  exact ⟨MonoidHom.mk ⟨t, hedge.1⟩ (OMA.X_mo_241776.edge_mul gens words hw t hedge), rfl, hperm⟩
