import OMAStatements.S_mo_488289

open OMA.S_mo_488289

universe u

lemma OMA.mo488289_child_exists {T : ℕ → Type u}
    {parent : ∀ n, T (n + 1) → T n} (hp : Pruned parent) (x : Sigma T) :
    ∃ y : Sigma T, Child parent y x := by
  rcases x with ⟨n, t⟩
  obtain ⟨z, hz⟩ := hp n t
  exact ⟨⟨n + 1, z⟩, n, z, rfl, by rw [hz]⟩

lemma OMA.mo488289_sigma_rebuild {T : ℕ → Type u} (s : Sigma T)
    (n : ℕ) (h : s.1 = n) : s = ⟨n, cast (congrArg T h) s.2⟩ := by
  rcases s with ⟨k, z⟩
  change k = n at h
  subst n
  rfl

structure OMA.Mo488289Level (α : Type u) where
  nodes : Type u
  last : nodes → α

abbrev OMA.mo488289Level {α : Type u} (r : α → α → Prop) (a : α) :
    ℕ → OMA.Mo488289Level α :=
  Nat.rec (motive := fun _ => OMA.Mo488289Level α)
    ⟨{x : α // x = a}, fun x => x.val⟩
    (fun _ prev =>
      ⟨{p : prev.nodes × α // r (prev.last p.1) p.2}, fun p => p.val.2⟩)

abbrev OMA.mo488289Nodes {α : Type u} (r : α → α → Prop) (a : α)
    (n : ℕ) : Type u :=
  (OMA.mo488289Level r a n).nodes

abbrev OMA.mo488289Last {α : Type u} (r : α → α → Prop) (a : α)
    (n : ℕ) (t : OMA.mo488289Nodes r a n) : α :=
  (OMA.mo488289Level r a n).last t

abbrev OMA.mo488289Parent {α : Type u} (r : α → α → Prop) (a : α)
    (n : ℕ) (t : OMA.mo488289Nodes r a (n + 1)) : OMA.mo488289Nodes r a n :=
  t.val.1

theorem OMA.solution : type_of% @OMA.S_mo_488289.main := by
  constructor
  · intro T parent hp x hx
    induction hx with
    | intro x _ ih =>
      obtain ⟨y, hy⟩ := OMA.mo488289_child_exists hp x
      exact ih y hy
  · constructor
    · intro dc T parent root _ hp
      obtain ⟨f, h0, hf⟩ :=
        dc (Sigma T) (fun x y => Child parent y x)
          (OMA.mo488289_child_exists hp) ⟨0, root⟩
      have hindex : ∀ n, (f n).1 = n := by
        intro n
        induction n with
        | zero => exact congrArg Sigma.fst h0
        | succ n ih =>
          obtain ⟨k, z, hy, hx⟩ := hf n
          have hprev : (f n).1 = k := congrArg Sigma.fst hx
          have hnext : (f (n + 1)).1 = k + 1 := congrArg Sigma.fst hy
          exact hnext.trans (congrArg Nat.succ (hprev.symm.trans ih))
      let b (n : ℕ) : T n := cast (congrArg T (hindex n)) (f n).2
      have hb (n : ℕ) : f n = (⟨n, b n⟩ : Sigma T) :=
        OMA.mo488289_sigma_rebuild (f n) n (hindex n)
      refine ⟨b, ?_, ?_⟩
      · exact eq_of_heq (Sigma.mk.inj ((hb 0).symm.trans h0)).2
      · intro n
        obtain ⟨k, z, hy, hx⟩ := hf n
        have hk : k = n := (congrArg Sigma.fst hx).symm.trans (hindex n)
        subst k
        have hz : b (n + 1) = z :=
          eq_of_heq (Sigma.mk.inj ((hb (n + 1)).symm.trans hy)).2
        have ht : b n = parent n z :=
          eq_of_heq (Sigma.mk.inj ((hb n).symm.trans hx)).2
        exact (congrArg (parent n) hz).trans ht.symm
    · intro branches α r hr a
      let root : OMA.mo488289Nodes r a 0 := ⟨a, rfl⟩
      have hroot (t : OMA.mo488289Nodes r a 0) : t = root :=
        Subtype.ext t.property
      have hp : Pruned (T := OMA.mo488289Nodes r a) (OMA.mo488289Parent r a) := by
        intro n t
        obtain ⟨y, hy⟩ := hr (OMA.mo488289Last r a n t)
        exact ⟨⟨(t, y), hy⟩, rfl⟩
      obtain ⟨b, hb0, hb⟩ :=
        branches (OMA.mo488289Nodes r a) (OMA.mo488289Parent r a) root hroot hp
      refine ⟨fun n => OMA.mo488289Last r a n (b n), ?_, ?_⟩
      · exact congrArg (OMA.mo488289Last r a 0) hb0
      · intro n
        change r (OMA.mo488289Last r a n (b n))
          (OMA.mo488289Last r a (n + 1) (b (n + 1)))
        rw [← hb n]
        exact (b (n + 1)).property
