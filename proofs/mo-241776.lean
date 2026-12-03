import OMAStatements.S_mo_241776
import Mathlib

open OMA.S_mo_241776

private theorem mulT {G X J : Type} [Group G] (gens : J → G) (words : G → List J)
    (hw : ∀ g, wordValue gens (words g) = g) (t : Table G X) (ht : edgeTest gens t)
    (g h : G) : t (g * h) = t g * t h := by
  have key : ∀ (w : List J) (g : G),
      t (g * wordValue gens w) = t g * (w.map (fun j => t (gens j))).prod := by
    intro w
    induction w with
    | nil => intro g; simp [wordValue]
    | cons j w ih =>
      intro g
      have e : wordValue gens (j :: w) = gens j * wordValue gens w := by simp [wordValue]
      rw [e, ← mul_assoc, ih, ht.2, List.map_cons, List.prod_cons, mul_assoc]
  have h1 := key (words h) 1
  rw [one_mul, hw, ht.1, one_mul] at h1
  have h2 := key (words h) g
  rw [hw, ← h1] at h2
  exact h2

private theorem sel {G X : Type} [Group G] (rel : Table G X → Table G X → Prop) [DecidableRel rel]
    (l : List (Table G X)) :
    (∀ t ∈ select rel l, t ∈ l) ∧ (select rel l).Pairwise (fun a b => ¬ rel a b) ∧
      ((∀ a, rel a a) → ∀ t ∈ l, ∃ u ∈ select rel l, rel t u) := by
  induction l with
  | nil => simp [select]
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    by_cases h : ∃ u ∈ select rel l, rel a u
    · have e : select rel (a :: l) = select rel l := by
        have hb : (select rel l).any (fun u => decide (rel a u)) = true := by simpa using h
        simp only [select, if_pos hb]
      rw [e]
      refine ⟨fun t ht => List.mem_cons_of_mem _ (h1 t ht), h2, fun hr t ht => ?_⟩
      rcases List.mem_cons.1 ht with e' | ht
      · rw [e']; exact h
      · exact h3 hr t ht
    · have e : select rel (a :: l) = a :: select rel l := by
        have hb : ¬ (select rel l).any (fun u => decide (rel a u)) = true := by simpa using h
        simp only [select, if_neg hb]
      rw [e]
      refine ⟨fun t ht => ?_, List.pairwise_cons.2 ⟨fun u hu hau => h ⟨u, hu, hau⟩, h2⟩,
        fun hr t ht => ?_⟩
      · rcases List.mem_cons.1 ht with e' | ht
        · rw [e']; simp
        · exact List.mem_cons_of_mem _ (h1 t ht)
      · rcases List.mem_cons.1 ht with e' | ht
        · rw [e']; exact ⟨a, by simp, hr a⟩
        · obtain ⟨u, hu, htu⟩ := h3 hr t ht
          exact ⟨u, List.mem_cons_of_mem _ hu, htu⟩

private theorem same_profile {G X I : Type} [Group G] [Fintype X] (c : X → I) (a b : Table G X)
    (h : same c a b) : profile c a = profile c b := by
  classical
  obtain ⟨π, hc, hπ⟩ := h
  have hd : ∀ x, ((({g | b g (π x) = π x} : Set G), fun g => c (b g (π x))) :
      Set G × (G → I)) = (({g | a g x = x} : Set G), fun g => c (a g x)) := by
    intro x
    simp only [← hπ, hc, π.injective.eq_iff]
  have hn : ∀ O, partName c b (π '' O) = partName c a O := by
    intro O
    ext z
    simp only [partName, Set.mem_setOf_eq, Set.exists_mem_image, hd]
  have ho : ∀ x, π '' Set.range (fun g => a g x) = Set.range (fun g => b g (π x)) := by
    intro x
    rw [← Set.range_comp]
    simp only [Function.comp_def, hπ]
  have hp : parts b = (parts a).image (fun O => π '' O) := by
    ext O
    simp only [parts, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨π.symm y, rfl⟩, by rw [ho, π.apply_symm_apply]⟩
    · rintro ⟨P, ⟨x, rfl⟩, rfl⟩
      exact ⟨π x, (ho x).symm⟩
  unfold profile
  rw [hp, Finset.image_val_of_injOn π.injective.image_injective.injOn, Multiset.map_map]
  exact Multiset.map_congr rfl (fun O _ => (hn O).symm)

private theorem profile_same {G X I : Type} [Group G] [Fintype X] (c : X → I)
    (a b : G →* Equiv.Perm X) (h : profile c ⇑a = profile c ⇑b) : same c ⇑a ⇑b := by
  classical
  have key : ∀ (s : Finset (Set X)) (f : Set X → Set (Set G × (G → I))) (d),
      Fintype.card {O : s // f O.1 = d} = Multiset.count d (s.val.map f) := by
    intro s f d
    rw [Fintype.card_subtype, ← Multiset.attach_map_val' s.val f, Multiset.count_map]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)
  have hc : ∀ d, Fintype.card {O : parts ⇑a // partName c ⇑a O.1 = d} =
      Fintype.card {O : parts ⇑b // partName c ⇑b O.1 = d} := fun d =>
    (key _ (partName c ⇑a) d).trans
      ((congrArg (Multiset.count d) h).trans (key _ (partName c ⇑b) d).symm)
  obtain ⟨e, he⟩ : ∃ e : parts ⇑a ≃ parts ⇑b,
      ∀ O, partName c ⇑b (e O).1 = partName c ⇑a O.1 :=
    ⟨Equiv.ofFiberEquiv (f := fun O : parts ⇑a => partName c ⇑a O.1)
      (g := fun O : parts ⇑b => partName c ⇑b O.1) (fun d => Fintype.equivOfCardEq (hc d)),
      fun O => Equiv.ofFiberEquiv_map (f := fun O : parts ⇑a => partName c ⇑a O.1)
        (g := fun O : parts ⇑b => partName c ⇑b O.1)
        (fun d => Fintype.equivOfCardEq (hc d)) O⟩
  have ha1 : ∀ (t : G →* Equiv.Perm X) x, t 1 x = x := by intros; simp
  have st : ∀ (t : G →* Equiv.Perm X) (h k : G) (z : X),
      t h z = t k z ↔ t (k⁻¹ * h) z = z := by
    intro t h k z
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  have orb : ∀ (t : G →* Equiv.Perm X) (h : G) (z : X),
      Set.range (fun g => t g (t h z)) = Set.range (fun g => t g z) := by
    intro t h z
    ext w
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨g * h, ?_⟩
      show t (g * h) z = t g (t h z)
      rw [map_mul, Equiv.Perm.mul_apply]
    · rintro ⟨g, rfl⟩
      refine ⟨g * h⁻¹, ?_⟩
      show t (g * h⁻¹) (t h z) = t g z
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right]
  have horb : ∀ (t : G →* Equiv.Perm X) (P : parts ⇑t) (h : G) (z : X), z ∈ P.1 →
      Set.range (fun g => t g (t h z)) = P.1 := by
    intro t P h z hz
    obtain ⟨w, -, hP⟩ := Finset.mem_image.1 P.2
    rw [← hP] at hz ⊢
    obtain ⟨k, rfl⟩ := hz
    exact (orb t h _).trans (orb t k w)
  choose r _ hr using fun O : parts ⇑a => Finset.mem_image.1 O.2
  choose y hy hd using fun O : parts ⇑a => show ∃ z ∈ (e O).1,
      ((({g | b g z = z} : Set G), fun g => c (b g z)) : Set G × (G → I)) =
        (({g | a g (r O) = r O} : Set G), fun g => c (a g (r O))) from by
    have : ((({g | a g (r O) = r O} : Set G), fun g => c (a g (r O))) : Set G × (G → I))
        ∈ partName c ⇑a O.1 := ⟨r O, by rw [← hr O]; exact ⟨1, ha1 a _⟩, rfl⟩
    rw [← he O] at this
    exact this
  let Ox : X → parts ⇑a := fun x => ⟨Set.range (fun k => a k x), by
    unfold parts
    exact Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩⟩
  choose g hg using fun x => show ∃ k, a k (r (Ox x)) = x from by
    have : x ∈ (Ox x).1 := show x ∈ Set.range (fun k => a k x) from ⟨1, ha1 a x⟩
    rw [← hr (Ox x)] at this
    exact this
  have hF : ∀ (O : parts ⇑a) (h k : G),
      b h (y O) = b k (y O) ↔ a h (r O) = a k (r O) := by
    intro O h k
    rw [st b, st a]
    exact Set.ext_iff.1 (congrArg Prod.fst (hd O)) (k⁻¹ * h)
  let π : X → X := fun x => b (g x) (y (Ox x))
  have hinj : Function.Injective π := by
    intro x x' hx
    have h1 : (e (Ox x)).1 = (e (Ox x')).1 :=
      (horb b _ (g x) _ (hy (Ox x))).symm.trans
        ((congrArg (fun w => Set.range (fun k => b k w)) hx).trans
          (horb b _ (g x') _ (hy (Ox x'))))
    have h2 : Ox x = Ox x' := e.injective (Subtype.ext h1)
    change b (g x) (y (Ox x)) = b (g x') (y (Ox x')) at hx
    rw [← h2, hF] at hx
    rw [hg x, h2, hg x'] at hx
    exact hx
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun x => ?_, fun h x => ?_⟩
  · have := congrFun (congrArg Prod.snd (hd (Ox x))) (g x)
    exact this.trans (congrArg c (hg x))
  · have h3 : Ox (a h x) = Ox x := Subtype.ext (orb a h x)
    show b (g (a h x)) (y (Ox (a h x))) = b h (b (g x) (y (Ox x)))
    rw [h3, ← Equiv.Perm.mul_apply, ← map_mul, hF, map_mul a, Equiv.Perm.mul_apply, hg x, ← h3]
    exact hg _

private theorem fin {G X I J : Type} [Group G] [Fintype X] (gens : J → G) (words : G → List J)
    (hw : ∀ g, wordValue gens (words g) = g) (color : X → I) (allowed : G → I → I → Prop)
    (R : Table G X → Table G X → Prop) {d : DecidableRel R} (l : List (Table G X))
    (hR : ∀ a b, R a b ↔ profile color a = profile color b)
    (hl : ∀ t ∈ l, edgeTest gens t ∧ permitted color allowed t)
    (hl' : ∀ ρ : G →* Equiv.Perm X, permitted color allowed ρ → (⇑ρ : Table G X) ∈ l) :
    (∀ t ∈ select R l, ∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t ∧
      permitted color allowed t) ∧
    (select R l).Pairwise (fun t u => ¬ same color t u) ∧
    ∀ ρ : G →* Equiv.Perm X, permitted color allowed ρ →
      ∃ t ∈ select R l, same color ρ t := by
  have hom : ∀ t ∈ l, ∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t := fun t ht =>
    ⟨MonoidHom.mk' t (mulT gens words hw t (hl t ht).1), rfl⟩
  obtain ⟨h1, h2, h3⟩ := sel R l
  refine ⟨fun t ht => ?_, ?_, fun ρ hρ => ?_⟩
  · obtain ⟨ρ, hρ⟩ := hom t (h1 t ht)
    exact ⟨ρ, hρ, (hl t (h1 t ht)).2⟩
  · exact h2.imp fun h hs => h ((hR _ _).2 (same_profile color _ _ hs))
  · obtain ⟨u, hu, hρu⟩ := h3 (fun a => (hR a a).2 rfl) _ (hl' ρ hρ)
    obtain ⟨σ, rfl⟩ := hom u (h1 u hu)
    exact ⟨σ, hu, profile_same color ρ σ ((hR _ _).1 hρu)⟩

theorem OMA.solution : type_of% @OMA.S_mo_241776.main := by
  intro G X I J _ _ _ _ _ _ gens words hw color allowed
  dsimp only [representatives]
  refine fin gens words hw color allowed _ _ (fun _ _ => Iff.rfl) (fun t ht => ?_)
    (fun ρ hρ => ?_)
  · simpa only [decide_eq_true_eq] using (List.mem_filter.1 ht).2
  · refine List.mem_filter.2 ⟨List.mem_map.2 ⟨fun j => ρ (gens j), by simp, ?_⟩, ?_⟩
    · funext g
      have := congrArg ρ (hw g)
      unfold wordValue at this
      rw [map_list_prod, List.map_map] at this
      exact this
    · simp only [decide_eq_true_eq]
      exact ⟨⟨map_one ρ, fun g j => map_mul ρ _ _⟩, hρ⟩
