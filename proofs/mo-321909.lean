import OMAStatements.S_mo_321909

open OMA.S_mo_321909
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_321909

structure A where
  i : Fin 7

def f : Fin 7 → Finset (Fin 4) :=
  ![{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {1, 2, 3}]

def t : Fin 7 → Fin 7 := ![4, 1, 2, 3, 4, 6, 6]

instance : Preorder A := Preorder.lift (fun a => f a.i)

def j : A ⥤ Set (Fin 4) :=
  Monotone.functor (f := fun a => (↑(f a.i) : Set (Fin 4))) (by
    intro a b h
    exact Finset.coe_subset.mpr h)

def atom (i : Fin 4) : A := ⟨Fin.castLE (by decide) i⟩

lemma atom_eq (i : Fin 4) : f (atom i).i = {i} := by
  have h : ∀ k : Fin 4, f (Fin.castLE (by decide) k) = {k} := by decide
  exact h i

lemma t_mono : ∀ a b : Fin 7, f a ⊆ f b → f (t a) ⊆ f (t b) := by decide

lemma t_ext : ∀ a : Fin 7, f a ⊆ f (t a) := by decide

lemma t_idem : ∀ a : Fin 7, t (t a) = t a := by decide

def tf : A ⥤ A :=
  Monotone.functor (f := fun a => ⟨t a.i⟩) (by
    intro a b h
    exact t_mono a.i b.i h)

def tm : Monad A where
  toFunctor := tf
  η := { app := fun a => homOfLE (t_ext a.i), naturality := by intros; apply Subsingleton.elim }
  μ := { app := fun a => homOfLE (by change f (t (t a.i)) ⊆ f (t a.i); rw [t_idem]),
         naturality := by intros; apply Subsingleton.elim }
  assoc := by intros; apply Subsingleton.elim
  left_unit := by intros; apply Subsingleton.elim
  right_unit := by intros; apply Subsingleton.elim

def ls (X : Set (Fin 4)) : Set (Fin 4) :=
  {i | ∃ a : A, j.obj a ⊆ X ∧ i ∈ j.obj (tf.obj a)}

def l : Set (Fin 4) ⥤ Set (Fin 4) :=
  Monotone.functor (f := ls) (by
    intro X Y h i hi
    obtain ⟨a, ha, hi⟩ := hi
    exact ⟨a, ha.trans h, hi⟩)

def al : tm.toFunctor ⋙ j ⟶ j ⋙ l where
  app a := homOfLE (by intro i hi; exact ⟨a, Set.Subset.rfl, hi⟩)
  naturality := by intros; apply Subsingleton.elim

lemma dense : j.IsDense := by
  constructor
  intro Y
  change Nonempty (IsColimit ((Functor.LeftExtension.mk (𝟭 _) j.rightUnitor.inv).coconeAt Y))
  refine ⟨{ desc := ?_, fac := by intros; apply Subsingleton.elim, uniq := by intros; apply Subsingleton.elim }⟩
  intro s
  apply homOfLE
  change Y ⊆ s.pt
  intro i hi
  have h : j.obj (atom i) ⊆ Y := by
    change (↑(f (atom i).i) : Set (Fin 4)) ⊆ Y
    rw [atom_eq, Finset.coe_singleton, Set.singleton_subset_iff]
    exact hi
  let a : CostructuredArrow j Y := CostructuredArrow.mk (Y := atom i) (homOfLE h)
  have hs : j.obj (atom i) ⊆ s.pt := leOfHom (s.ι.app a)
  apply hs
  change i ∈ f (atom i).i
  rw [atom_eq]
  exact Finset.mem_singleton_self i

lemma kan : l.IsLeftKanExtension al := by
  have h : (Functor.LeftExtension.mk l al).IsPointwiseLeftKanExtension := by
    intro Y
    change IsColimit ((Functor.LeftExtension.mk l al).coconeAt Y)
    refine { desc := ?_, fac := by intros; apply Subsingleton.elim, uniq := by intros; apply Subsingleton.elim }
    intro s
    apply homOfLE
    change ls Y ⊆ s.pt
    intro i hi
    obtain ⟨a, ha, hi⟩ := hi
    let g : CostructuredArrow j Y := CostructuredArrow.mk (Y := a) (homOfLE ha)
    exact (leOfHom (s.ι.app g)) hi
  exact h.isLeftKanExtension

def x : Set (Fin 4) := ↑({0, 2} : Finset (Fin 4))

lemma not_closed : ¬ l.obj (l.obj x) ⊆ l.obj x := by
  intro h
  have h1 : (1 : Fin 4) ∈ l.obj x := by
    refine ⟨⟨0⟩, ?_, ?_⟩
    · change (↑(f 0) : Set (Fin 4)) ⊆ x
      exact Finset.coe_subset.mpr (by decide : f 0 ⊆ {0, 2})
    · change (1 : Fin 4) ∈ f (t 0)
      decide
  have h2 : (2 : Fin 4) ∈ l.obj x := by
    refine ⟨⟨2⟩, ?_, ?_⟩
    · change (↑(f 2) : Set (Fin 4)) ⊆ x
      exact Finset.coe_subset.mpr (by decide : f 2 ⊆ {0, 2})
    · change (2 : Fin 4) ∈ f (t 2)
      decide
  have h3 : (3 : Fin 4) ∈ l.obj (l.obj x) := by
    refine ⟨⟨5⟩, ?_, ?_⟩
    · change (↑(f 5) : Set (Fin 4)) ⊆ l.obj x
      have he : f 5 = {1, 2} := by decide
      rw [he]
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨h1, h2⟩
    · change (3 : Fin 4) ∈ f (t 5)
      decide
  obtain ⟨a, ha, hm⟩ := h h3
  have hn : ∀ b : Fin 7, f b ⊆ {0, 2} → (3 : Fin 4) ∉ f (t b) := by decide
  exact hn a.i (Finset.coe_subset.mp ha) hm

end OMA.P_mo_321909

open OMA.P_mo_321909

theorem OMA.solution : type_of% @OMA.S_mo_321909.main := by
  refine ⟨A, inferInstance, inferInstance, j, tm, l, al, ?_, dense, kan, ?_⟩
  · exact ⟨{ preimage := fun g => homOfLE (Finset.coe_subset.mp (leOfHom g)),
             map_preimage := by intros; apply Subsingleton.elim,
             preimage_map := by intros; apply Subsingleton.elim }⟩
  · rintro ⟨S, ⟨e⟩⟩
    apply not_closed
    exact leOfHom (e.inv.app (l.obj x) ≫ S.toFunctor.map (e.inv.app x) ≫ S.μ.app x ≫ e.hom.app x)
