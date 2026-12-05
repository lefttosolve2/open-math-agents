import OMAStatements.S_mo_241776
import Mathlib

open OMA.S_mo_241776

theorem Sol241776.select_sub {G X : Type} (rel : Table G X → Table G X → Prop)
    (inst : DecidableRel rel) : ∀ l : List (Table G X), ∀ t ∈ @select G X rel inst l, t ∈ l := by
  intro l
  induction l with
  | nil => intro t ht; simp [select] at ht
  | cons a l ih =>
    intro t ht
    simp only [select] at ht
    split_ifs at ht with h
    · exact List.mem_cons_of_mem _ (ih t ht)
    · rcases List.mem_cons.1 ht with rfl | ht'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih t ht')

theorem Sol241776.select_pairwise {G X : Type} (rel : Table G X → Table G X → Prop)
    (inst : DecidableRel rel) :
    ∀ l : List (Table G X), (@select G X rel inst l).Pairwise (fun t u => ¬ rel t u) := by
  intro l
  induction l with
  | nil => simp [select]
  | cons a l ih =>
    simp only [select]
    split_ifs with h
    · exact ih
    · refine List.Pairwise.cons ?_ ih
      intro u hu hr
      apply h
      rw [List.any_eq_true]
      exact ⟨u, hu, by simpa using hr⟩

theorem Sol241776.select_cover {G X : Type} (rel : Table G X → Table G X → Prop)
    (inst : DecidableRel rel) (hrefl : ∀ t, rel t t) :
    ∀ l : List (Table G X), ∀ t ∈ l, ∃ u ∈ @select G X rel inst l, rel t u := by
  intro l
  induction l with
  | nil => intro t ht; simp at ht
  | cons a l ih =>
    intro t ht
    simp only [select]
    split_ifs with h
    · rcases List.mem_cons.1 ht with rfl | ht'
      · rw [List.any_eq_true] at h
        obtain ⟨u, hu, hr⟩ := h
        exact ⟨u, hu, by simpa using hr⟩
      · exact ih t ht'
    · rcases List.mem_cons.1 ht with rfl | ht'
      · exact ⟨t, List.mem_cons_self, hrefl t⟩
      · obtain ⟨u, hu, hr⟩ := ih t ht'
        exact ⟨u, List.mem_cons_of_mem _ hu, hr⟩

theorem Sol241776.mul_of_edgeTest {G X J : Type} [Group G] (gens : J → G) (words : G → List J)
    (hw : ∀ g, wordValue gens (words g) = g) (t : Table G X) (ht : edgeTest gens t) :
    ∀ g h, t (g * h) = t g * t h := by
  have key : ∀ w : List J, ∀ g, t (g * (w.map gens).prod) = t g * t ((w.map gens).prod) := by
    intro w
    induction w with
    | nil => intro g; simp [ht.1]
    | cons j w ih =>
      intro g
      rw [List.map_cons, List.prod_cons, ← mul_assoc, ih (g * gens j), ht.2 g j, ih (gens j),
        mul_assoc]
  intro g h
  have h1 := key (words h) g
  have h2 : ((words h).map gens).prod = h := hw h
  rw [h2] at h1
  exact h1

theorem Sol241776.mem_parts {G X : Type} [Group G] [Fintype X] (t : Table G X) (O : Set X) :
    O ∈ parts t ↔ ∃ x, Set.range (fun g => t g x) = O := by
  unfold parts
  simp

theorem Sol241776.profile_eq_of_same {G X I : Type} [Group G] [Fintype X] (c : X → I)
    (a b : Table G X) (h : same c a b) : profile c a = profile c b := by
  obtain ⟨π, hc, hπ⟩ := h
  unfold profile
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (parts a).nodup (parts b).nodup
    (fun O _ => π '' O) ?_ ?_ ?_ ?_
  · intro O hO
    obtain ⟨x, rfl⟩ := (Sol241776.mem_parts a O).1 hO
    refine (Sol241776.mem_parts b _).2 ⟨π x, ?_⟩
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, hπ g x⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (hπ g x).symm⟩
  · intro O1 _ O2 _ h12
    exact (Set.image_injective.2 π.injective) h12
  · intro O hO
    obtain ⟨y, rfl⟩ := (Sol241776.mem_parts b O).1 hO
    refine ⟨Set.range (fun g => a g (π.symm y)), (Sol241776.mem_parts a _).2 ⟨_, rfl⟩, ?_⟩
    have hy : ∀ g, π (a g (π.symm y)) = b g y := by
      intro g
      rw [hπ, Equiv.apply_symm_apply]
    ext z
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (hy g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, hy g⟩
  · intro O _
    have key : ∀ x, (({g | b g (π x) = π x} : Set G), fun g => c (b g (π x)))
        = (({g | a g x = x} : Set G), fun g => c (a g x)) := by
      intro x
      simp [← hπ, hc]
    ext z
    unfold partName
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨π x, Set.mem_image_of_mem _ hx, key x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (key x).symm⟩

theorem Sol241776.exists_matching {α β γ : Type} [Nonempty β] (f : α → γ) (g : β → γ) :
    ∀ (s : Finset α) (t : Finset β), s.val.map f = t.val.map g →
      ∃ e : α → β, (∀ x ∈ s, e x ∈ t ∧ g (e x) = f x) ∧ Set.InjOn e s := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro t _
    exact ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
  | insert x s hx ih =>
    intro t h
    have hmem : f x ∈ t.val.map g := by
      rw [← h]; simp
    obtain ⟨y, hy, hyx⟩ := Multiset.mem_map.1 hmem
    have hy' : y ∈ t := hy
    have h2 : s.val.map f = (t.erase y).val.map g := by
      have h3 : (insert x s).val = x ::ₘ s.val := Finset.insert_val_of_notMem hx
      have h4 : t.val = y ::ₘ (t.erase y).val := by
        rw [Finset.erase_val, Multiset.cons_erase hy]
      rw [h3, h4, Multiset.map_cons, Multiset.map_cons, hyx] at h
      exact (Multiset.cons_inj_right _).1 h
    obtain ⟨e, he, hinj⟩ := ih (t.erase y) h2
    refine ⟨Function.update e x y, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · simp [hy', hyx]
      · have hne : z ≠ x := fun h => hx (h ▸ hz)
        rw [Function.update_of_ne hne]
        exact ⟨Finset.mem_of_mem_erase (he z hz).1, (he z hz).2⟩
    · have hne : ∀ z ∈ s, z ≠ x := fun z hz h => hx (h ▸ hz)
      have hey : ∀ z ∈ s, e z ≠ y := fun z hz => Finset.ne_of_mem_erase (he z hz).1
      intro z1 hz1 z2 hz2 heq
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz1) with h1 | h1 <;>
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz2) with h2 | h2
      · rw [h1, h2]
      · subst h1
        rw [Function.update_self, Function.update_of_ne (hne z2 h2)] at heq
        exact absurd heq.symm (hey z2 h2)
      · subst h2
        rw [Function.update_self, Function.update_of_ne (hne z1 h1)] at heq
        exact absurd heq (hey z1 h1)
      · rw [Function.update_of_ne (hne z1 h1), Function.update_of_ne (hne z2 h2)] at heq
        exact hinj (Finset.mem_coe.2 h1) (Finset.mem_coe.2 h2) heq

theorem Sol241776.orb_smul {G X : Type} [Group G] (a : G →* Equiv.Perm X) (g : G) (x : X) :
    Set.range (fun k => a k (a g x)) = Set.range (fun k => a k x) := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k * g, by simp⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k * g⁻¹, by simp⟩

theorem Sol241776.stab_iff {G X : Type} [Group G] (a : G →* Equiv.Perm X) (g h : G) (x : X) :
    a (h⁻¹ * g) x = x ↔ a g x = a h x := by
  rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]

theorem Sol241776.same_of_profile_eq {G X I : Type} [Group G] [Fintype X] (c : X → I)
    (a b : G →* Equiv.Perm X) (h : profile c (⇑a) = profile c (⇑b)) : same c (⇑a) (⇑b) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨Equiv.refl X, fun x => isEmptyElim x, fun g x => isEmptyElim x⟩
  obtain ⟨e, he, hinj⟩ := Sol241776.exists_matching (partName c ⇑a) (partName c ⇑b) (parts ⇑a) (parts ⇑b) h
  have hroot : ∀ O : Set X, ∃ r s : X, O ∈ parts (⇑a) →
      (r ∈ O ∧ s ∈ e O ∧ ({g | b g s = s} : Set G) = {g | a g r = r} ∧
        ∀ g, c (b g s) = c (a g r)) := by
    intro O
    by_cases hO : O ∈ parts (⇑a)
    · obtain ⟨x, rfl⟩ := (Sol241776.mem_parts _ _).1 hO
      have hx : x ∈ Set.range (fun g => a g x) := ⟨1, by simp⟩
      have hz : (({g | a g x = x} : Set G), fun g => c (a g x)) ∈
          partName c (⇑a) (Set.range (fun g => a g x)) := ⟨x, hx, rfl⟩
      rw [← (he _ hO).2] at hz
      obtain ⟨s, hs, hs2⟩ := hz
      rw [Prod.mk.injEq] at hs2
      exact ⟨x, s, fun _ => ⟨hx, hs, hs2.1, fun g => congrFun hs2.2 g⟩⟩
    · obtain ⟨x⟩ := hX
      exact ⟨x, x, fun h => absurd h hO⟩
  choose r s hrs using hroot
  -- orbit of a point
  have horb : ∀ x : X, Set.range (fun g => a g x) ∈ parts (⇑a) := fun x => (Sol241776.mem_parts _ _).2 ⟨x, rfl⟩
  have hγ : ∀ x : X, ∃ g : G, a g (r (Set.range (fun g => a g x))) = x := by
    intro x
    obtain ⟨g, hg⟩ := (hrs _ (horb x)).1
    refine ⟨g⁻¹, ?_⟩
    rw [← hg]
    simp
  choose γ hγ using hγ
  -- the stabiliser transfer
  have hstab : ∀ x : X, ∀ g h : G,
      a g (r (Set.range (fun g => a g x))) = a h (r (Set.range (fun g => a g x))) ↔
      b g (s (Set.range (fun g => a g x))) = b h (s (Set.range (fun g => a g x))) := by
    intro x g h
    have h1 : b (h⁻¹ * g) (s (Set.range (fun g => a g x))) = s (Set.range (fun g => a g x)) ↔
        a (h⁻¹ * g) (r (Set.range (fun g => a g x))) = r (Set.range (fun g => a g x)) :=
      Set.ext_iff.1 (hrs _ (horb x)).2.2.1 (h⁻¹ * g)
    rw [← Sol241776.stab_iff a, ← Sol241776.stab_iff b]
    exact h1.symm
  -- e O is the b-orbit of s O
  have heorb : ∀ x : X, e (Set.range (fun g => a g x)) =
      Set.range (fun g => b g (s (Set.range (fun g => a g x)))) := by
    intro x
    obtain ⟨u, hu⟩ := (Sol241776.mem_parts _ _).1 (he _ (horb x)).1
    have h1 := (hrs _ (horb x)).2.1
    rw [← hu] at h1
    obtain ⟨k, hk⟩ := h1
    rw [← hu, ← hk]
    exact (Sol241776.orb_smul b k u).symm
  let π : X → X := fun x => b (γ x) (s (Set.range (fun g => a g x)))
  have hπeq : ∀ (h : G) (x : X), π (a h x) = b h (π x) := by
    intro h x
    have h1 := hγ (a h x)
    rw [Sol241776.orb_smul a h x] at h1
    have h2 : a (γ (a h x)) (r (Set.range (fun g => a g x))) =
        a (h * γ x) (r (Set.range (fun g => a g x))) := by
      rw [h1, map_mul, Equiv.Perm.mul_apply, hγ x]
    have h3 := (hstab x _ _).1 h2
    show b (γ (a h x)) (s (Set.range (fun g => a g (a h x)))) = b h (b (γ x) (s (Set.range (fun g => a g x))))
    rw [Sol241776.orb_smul a h x, h3, map_mul, Equiv.Perm.mul_apply]
  have hπc : ∀ x : X, c (π x) = c x := by
    intro x
    show c (b (γ x) (s (Set.range (fun g => a g x)))) = c x
    rw [(hrs _ (horb x)).2.2.2 (γ x), hγ x]
  have hπinj : Function.Injective π := by
    intro x y hxy
    have h1 : ∀ z : X, Set.range (fun g => b g (π z)) = e (Set.range (fun g => a g z)) := by
      intro z
      rw [heorb z]
      exact Sol241776.orb_smul b (γ z) _
    have h2 : Set.range (fun g => a g x) = Set.range (fun g => a g y) := by
      apply hinj (Finset.mem_coe.2 (horb x)) (Finset.mem_coe.2 (horb y))
      rw [← h1 x, ← h1 y, hxy]
    have h3 : b (γ x) (s (Set.range (fun g => a g x))) = b (γ y) (s (Set.range (fun g => a g y))) := hxy
    rw [← h2] at h3
    have h4 := (hstab x _ _).2 h3
    have h5 := hγ y
    rw [← h2] at h5
    rw [hγ x, h5] at h4
    exact h4
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπinj), ?_, ?_⟩
  · intro x
    simpa using hπc x
  · intro g x
    simpa using hπeq g x

theorem Sol241776.prod_map_hom {G X J : Type} [Group G] (ρ : G →* Equiv.Perm X) (gens : J → G)
    (w : List J) : (w.map (fun j => ρ (gens j))).prod = ρ ((w.map gens).prod) := by
  induction w with
  | nil => simp
  | cons j w ih => simp [ih]

theorem OMA.solution : type_of% @OMA.S_mo_241776.main := by
  intro G X I J _ _ _ _ _ _ gens words hw color allowed out
  have hout_sub : ∀ t ∈ out, edgeTest gens t ∧ permitted color allowed t := by
    intro t ht
    have h1 := Sol241776.select_sub _ _ _ t ht
    rw [List.mem_filter] at h1
    simpa using h1.2
  have hhom : ∀ t ∈ out, ∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t := by
    intro t ht
    have h1 := hout_sub t ht
    exact ⟨⟨⟨t, h1.1.1⟩, Sol241776.mul_of_edgeTest gens words hw t h1.1⟩, rfl⟩
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨ρ, hρ⟩ := hhom t ht
    exact ⟨ρ, hρ, (hout_sub t ht).2⟩
  · have h1 : out.Pairwise (fun t u => ¬ (profile color t = profile color u)) :=
      Sol241776.select_pairwise (fun a b : Table G X => profile color a = profile color b) _ _
    exact h1.imp (fun h hs => h (Sol241776.profile_eq_of_same color _ _ hs))
  · intro ρ hρ
    have hb : build words (fun j => ρ (gens j)) = (⇑ρ : Table G X) := by
      funext g
      have h2 : ((words g).map gens).prod = g := hw g
      show ((words g).map (fun j => ρ (gens j))).prod = ρ g
      rw [Sol241776.prod_map_hom, h2]
    obtain ⟨u, hu, hr⟩ : ∃ u ∈ out, profile color (⇑ρ) = profile color u := by
      refine Sol241776.select_cover (fun a b : Table G X => profile color a = profile color b) _
        (fun _ => rfl) _ _ ?_
      rw [List.mem_filter]
      refine ⟨List.mem_map.2 ⟨fun j => ρ (gens j), by simp, hb⟩, ?_⟩
      have h3 : edgeTest gens (⇑ρ : Table G X) := ⟨map_one ρ, fun g j => map_mul ρ g (gens j)⟩
      simpa using ⟨h3, hρ⟩
    obtain ⟨ρ', hρ'⟩ := hhom u hu
    refine ⟨u, hu, ?_⟩
    subst hρ'
    exact Sol241776.same_of_profile_eq color ρ ρ' hr
