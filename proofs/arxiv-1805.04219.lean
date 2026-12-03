import OMAStatements.S_arxiv_1805_04219

namespace OMAAux1805

open OMA.S_arxiv_1805_04219

universe u

variable {L : Type*} [Lattice L] [BoundedOrder L] {X : Type u}

theorem mono (F : EqFamily L X) {a b : L} {x y : X} (hab : a ≤ b)
    (h : F.rel a x y) : F.rel b x y := by
  have := F.meet_rel a b
  rw [inf_eq_left.2 hab] at this
  rw [this, Setoid.inf_iff_and] at h
  exact h.2

theorem relinf (F : EqFamily L X) (s : Finset L) (x y : X) :
    F.rel (s.inf id) x y ↔ ∀ a ∈ s, F.rel a x y := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.inf_empty, F.top_rel, Setoid.top_def]; simp
  · intro a s _ ih
    rw [Finset.inf_insert, F.meet_rel, Setoid.inf_iff_and, ih]
    simp

noncomputable def D [Fintype L] (F : EqFamily L X) (x y : X) : L := by
  classical
  exact (Finset.univ.filter (fun a => F.rel a x y)).inf id

theorem D_le [Fintype L] (F : EqFamily L X) (x y : X) (a : L) :
    D F x y ≤ a ↔ F.rel a x y := by
  classical
  unfold D
  constructor
  · intro h
    refine mono F h ((relinf F _ x y).2 (fun b hb => ?_))
    convert (Finset.mem_filter.1 hb).2
  · intro h
    exact Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, by convert h⟩)

theorem rel_bot (F : EqFamily L X) (x y : X) : F.rel ⊥ x y ↔ x = y := by
  rw [F.bot_rel, Setoid.bot_def]

noncomputable def toUltra [Fintype L] (F : EqFamily L X) : Ultra L X where
  dist := D F
  zero_iff x y := by
    rw [← le_bot_iff, D_le, rel_bot]
  symm x y := le_antisymm ((D_le F x y _).2 (F.rel _ |>.symm' ((D_le F y x _).1 le_rfl)))
    ((D_le F y x _).2 (F.rel _ |>.symm' ((D_le F x y _).1 le_rfl)))
  triangle x y z := by
    rw [D_le]
    exact (F.rel _).trans' (mono F le_sup_left ((D_le F x y _).1 le_rfl))
      (mono F le_sup_right ((D_le F y z _).1 le_rfl))

def relOf (d : Ultra L X) (a : L) : Setoid X where
  r x y := d.dist x y ≤ a
  iseqv := ⟨fun x => by rw [(d.zero_iff x x).2 rfl]; exact bot_le,
    fun {x y} h => by rw [d.symm]; exact h,
    fun {x y z} h1 h2 => (d.triangle x y z).trans (sup_le h1 h2)⟩

theorem relOf_iff (d : Ultra L X) (a : L) (x y : X) : relOf d a x y ↔ d.dist x y ≤ a :=
  Iff.rfl

def toFam (d : Ultra L X) : EqFamily L X where
  rel := relOf d
  meet_rel a b := Setoid.ext fun x y => by
    rw [Setoid.inf_iff_and, relOf_iff, relOf_iff, relOf_iff, le_inf_iff]
  bot_rel := Setoid.ext fun x y => by
    rw [relOf_iff, le_bot_iff, d.zero_iff, Setoid.bot_def]
  top_rel := Setoid.ext fun x y => by
    rw [relOf_iff, Setoid.top_def]
    simp

noncomputable def equiv [Fintype L] (X : Type u) : Ultra L X ≃ EqFamily L X where
  toFun := toFam
  invFun := toUltra
  left_inv d := by
    obtain ⟨dist, h1, h2, h3⟩ := d
    simp only [toUltra, toFam, Ultra.mk.injEq]
    funext x y
    apply le_antisymm
    · rw [D_le]; exact (relOf_iff _ _ _ _).2 le_rfl
    · have := (D_le (toFam ⟨dist, h1, h2, h3⟩) x y (D (toFam ⟨dist, h1, h2, h3⟩) x y)).1 le_rfl
      exact this
  right_inv F := by
    obtain ⟨rel, h1, h2, h3⟩ := F
    simp only [toUltra, toFam, EqFamily.mk.injEq]
    funext a
    apply Setoid.ext
    intro x y
    rw [relOf_iff]
    exact D_le ⟨rel, h1, h2, h3⟩ x y a

end OMAAux1805

open OMA.S_arxiv_1805_04219 OMAAux1805 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  haveI := Fintype.ofFinite L
  refine ⟨fun X => OMAAux1805.equiv X, fun X d a x y => Iff.rfl, ?_⟩
  intro X Y d d' S f
  show _ ↔ Function.Injective f ∧ ∀ (a : L) (x y : S),
    d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a
  constructor
  · intro h
    refine ⟨fun x y hxy => ?_, fun a x y => by rw [h]⟩
    have := h x y
    rw [hxy, (d'.zero_iff _ _).2 rfl, eq_comm, d.zero_iff] at this
    exact Subtype.ext this
  · rintro ⟨_, h⟩ x y
    exact le_antisymm ((h _ x y).1 le_rfl) ((h _ x y).2 le_rfl)
