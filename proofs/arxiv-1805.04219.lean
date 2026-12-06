import OMAStatements.S_arxiv_1805_04219

namespace OMA.Proof_arxiv_1805_04219

open OMA.S_arxiv_1805_04219

private lemma rel_mono {L : Type*} {X : Type*} [Lattice L] [BoundedOrder L]
    (F : EqFamily L X) {a b : L} (hab : a ≤ b) {x y : X} (h : F.rel a x y) :
    F.rel b x y := by
  have h1 : F.rel (a ⊓ b) = F.rel a ⊓ F.rel b := F.meet_rel a b
  rw [inf_eq_left.mpr hab] at h1
  have h2 : (F.rel a ⊓ F.rel b) x y := by rw [← h1]; exact h
  exact h2.2

private noncomputable def toEqFamily {L : Type*} {X : Type*} [Lattice L] [BoundedOrder L]
    (d : Ultra L X) : EqFamily L X where
  rel a :=
    { r := fun x y => d.dist x y ≤ a
      iseqv :=
        { refl := fun x => by
            have : d.dist x x = ⊥ := (d.zero_iff x x).mpr rfl
            rw [this]
            exact bot_le
          symm := fun {x y} h => by
            rw [d.symm]
            exact h
          trans := fun {x y z} hxy hyz =>
            le_trans (d.triangle x y z) (sup_le hxy hyz) } }
  meet_rel a b := by
    ext x y
    exact le_inf_iff
  bot_rel := by
    ext x y
    change d.dist x y ≤ ⊥ ↔ x = y
    rw [le_bot_iff]
    exact d.zero_iff x y
  top_rel := by
    ext x y
    change d.dist x y ≤ ⊤ ↔ (⊤ : Setoid X) x y
    simp

private noncomputable def eqDist {L : Type*} {X : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] (F : EqFamily L X) (x y : X) : L :=
  letI := Classical.decPred (fun a : L => F.rel a x y)
  (Finset.univ.filter (fun a => F.rel a x y)).inf'
    ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ ⊤, by rw [F.top_rel]; trivial⟩⟩ id

private lemma rel_eqDist {L : Type*} {X : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] (F : EqFamily L X) (x y : X) :
    F.rel (eqDist F x y) x y := by
  classical
  unfold eqDist
  refine Finset.inf'_induction (p := fun a => F.rel a x y) _ id ?_ ?_
  · intro a ha b hb
    rw [F.meet_rel]
    exact ⟨ha, hb⟩
  · intro a ha
    exact (Finset.mem_filter.mp ha).2

private lemma eqDist_le_iff {L : Type*} {X : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] (F : EqFamily L X) (a : L) (x y : X) :
    eqDist F x y ≤ a ↔ F.rel a x y := by
  classical
  constructor
  · intro h
    exact rel_mono F h (rel_eqDist F x y)
  · intro h
    unfold eqDist
    exact Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)

private noncomputable def toUltra {L : Type*} {X : Type*} [Lattice L] [BoundedOrder L]
    [Fintype L] (F : EqFamily L X) : Ultra L X where
  dist := eqDist F
  zero_iff x y := by
    rw [← le_bot_iff, eqDist_le_iff, F.bot_rel]
    rfl
  symm x y := by
    apply le_antisymm
    · rw [eqDist_le_iff]
      exact (F.rel _).symm (rel_eqDist F y x)
    · rw [eqDist_le_iff]
      exact (F.rel _).symm (rel_eqDist F x y)
  triangle x y z := by
    rw [eqDist_le_iff]
    have hxy : F.rel (eqDist F x y ⊔ eqDist F y z) x y :=
      rel_mono F le_sup_left (rel_eqDist F x y)
    have hyz : F.rel (eqDist F x y ⊔ eqDist F y z) y z :=
      rel_mono F le_sup_right (rel_eqDist F y z)
    exact (F.rel _).trans hxy hyz

private lemma ultra_ext {L : Type*} {X : Type*} [Lattice L] [OrderBot L]
    {d₁ d₂ : Ultra L X} (h : ∀ x y, d₁.dist x y = d₂.dist x y) : d₁ = d₂ := by
  cases d₁
  cases d₂
  simp only [Ultra.mk.injEq]
  funext x y
  exact h x y

private lemma eqFamily_ext {L : Type*} {X : Type*} [Lattice L] [BoundedOrder L]
    {F₁ F₂ : EqFamily L X} (h : ∀ a x y, F₁.rel a x y ↔ F₂.rel a x y) : F₁ = F₂ := by
  cases F₁
  cases F₂
  simp only [EqFamily.mk.injEq]
  funext a
  ext x y
  exact h a x y

end OMA.Proof_arxiv_1805_04219

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  letI : Fintype L := Fintype.ofFinite L
  refine ⟨fun X =>
    { toFun := OMA.Proof_arxiv_1805_04219.toEqFamily
      invFun := OMA.Proof_arxiv_1805_04219.toUltra
      left_inv := fun d => OMA.Proof_arxiv_1805_04219.ultra_ext fun x y => by
        apply le_antisymm
        · change OMA.Proof_arxiv_1805_04219.eqDist
            (OMA.Proof_arxiv_1805_04219.toEqFamily d) x y ≤ d.dist x y
          rw [OMA.Proof_arxiv_1805_04219.eqDist_le_iff]
          exact le_rfl
        · exact (OMA.Proof_arxiv_1805_04219.eqDist_le_iff
            (OMA.Proof_arxiv_1805_04219.toEqFamily d)
            (OMA.Proof_arxiv_1805_04219.eqDist
              (OMA.Proof_arxiv_1805_04219.toEqFamily d) x y) x y).mp le_rfl
      right_inv := fun F => OMA.Proof_arxiv_1805_04219.eqFamily_ext fun a x y =>
        OMA.Proof_arxiv_1805_04219.eqDist_le_iff F a x y },
    ?_, ?_⟩
  · intro X d a x y
    rfl
  · intro X Y d d' S f
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro x y hxy
        have hd : d.dist x y = ⊥ := by
          rw [← h x y, hxy]
          exact (d'.zero_iff (f y) (f y)).mpr rfl
        exact Subtype.ext ((d.zero_iff x y).mp hd)
      · intro a x y
        change d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a
        rw [h x y]
    · rintro ⟨_, hrel⟩ x y
      apply le_antisymm
      · exact (hrel (d.dist x y) x y).mp le_rfl
      · exact (hrel (d'.dist (f x) (f y)) x y).mpr le_rfl
