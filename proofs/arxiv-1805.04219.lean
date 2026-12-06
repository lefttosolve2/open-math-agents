import OMAStatements.S_arxiv_1805_04219

open OMA.S_arxiv_1805_04219

private def toEqFamily {L X : Type*} [Lattice L] [BoundedOrder L] (d : Ultra L X) :
    EqFamily L X where
  rel a :=
    { r := fun x y => d.dist x y ≤ a
      iseqv := ⟨
        fun x => by simp [(d.zero_iff x x).mpr rfl],
        fun h => by rw [d.symm]; exact h,
        fun hxy hyz => le_trans (d.triangle _ _ _) (sup_le hxy hyz)
      ⟩ }
  meet_rel a b := by
    ext x y
    exact le_inf_iff
  bot_rel := by
    ext x y
    change d.dist x y ≤ ⊥ ↔ x = y
    rw [le_bot_iff, d.zero_iff]
  top_rel := by
    ext x y
    change d.dist x y ≤ ⊤ ↔ True
    simp

private lemma rel_mono {L X : Type*} [Lattice L] [BoundedOrder L]
    (e : EqFamily L X) {a b : L} (hab : a ≤ b) : e.rel a ≤ e.rel b := by
  have heq : a = a ⊓ b := (inf_eq_left.mpr hab).symm
  rw [heq, e.meet_rel]
  exact inf_le_right

private lemma rel_inf' {L X : Type*} [Lattice L] [BoundedOrder L] [DecidableEq L]
    (e : EqFamily L X) {x y : X} :
    ∀ (s : Finset L) (hs : s.Nonempty), (∀ b ∈ s, (e.rel b) x y) → (e.rel (s.inf' hs id)) x y := by
  intro s hs hmem
  induction s using Finset.induction with
  | empty =>
    exfalso
    rcases hs with ⟨_, h⟩
    exact Finset.notMem_empty _ h
  | insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · rw [Finset.inf'_insert hs']
      change (e.rel (a ⊓ s.inf' hs' id)) x y
      rw [e.meet_rel]
      exact ⟨hmem a (Finset.mem_insert_self a s),
        ih hs' fun b hb => hmem b (Finset.mem_insert_of_mem hb)⟩
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs'
      have hsingleton : Finset.inf' (insert a (∅ : Finset L)) hs id = a := by
        rw [Finset.inf'_congr hs (show insert a (∅ : Finset L) = {a} by ext; simp) fun _ _ => rfl]
        simp
      rw [hsingleton]
      exact hmem a (Finset.mem_insert_self a ∅)

private noncomputable def toUltra {L X : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (e : EqFamily L X) : Ultra L X := by
  classical
  let A (x y : X) : Finset L := Finset.univ.filter fun a => (e.rel a) x y
  have hmem_top : ∀ x y : X, (⊤ : L) ∈ A x y := fun x y => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e.top_rel]
    trivial
  let dist (x y : X) : L := (A x y).inf' ⟨⊤, hmem_top x y⟩ id
  have hdist_iff : ∀ a x y, dist x y ≤ a ↔ (e.rel a) x y := fun a x y => by
    constructor
    · intro hle
      have hself : (e.rel (dist x y)) x y :=
        rel_inf' e (A x y) ⟨⊤, hmem_top x y⟩ fun b hb => (Finset.mem_filter.mp hb).2
      exact rel_mono e hle hself
    · intro hxy
      exact Finset.inf'_le id (by simp [A, hxy])
  exact
    { dist := dist
      zero_iff := fun x y => by
        rw [← le_bot_iff, hdist_iff ⊥ x y, e.bot_rel]
        rfl
      symm := fun x y => by
        apply le_antisymm
        · exact (hdist_iff (dist y x) x y).mpr
            ((e.rel (dist y x)).symm ((hdist_iff (dist y x) y x).mp le_rfl))
        · exact (hdist_iff (dist x y) y x).mpr
            ((e.rel (dist x y)).symm ((hdist_iff (dist x y) x y).mp le_rfl))
      triangle := fun x y z => by
        rw [hdist_iff]
        have hxy : (e.rel (dist x y ⊔ dist y z)) x y :=
          rel_mono e le_sup_left ((hdist_iff (dist x y) x y).mp le_rfl)
        have hyz : (e.rel (dist x y ⊔ dist y z)) y z :=
          rel_mono e le_sup_right ((hdist_iff (dist y z) y z).mp le_rfl)
        exact (e.rel _).trans hxy hyz }

private lemma toUltra_dist_le {L X : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (e : EqFamily L X) (a : L) (x y : X) : (toUltra e).dist x y ≤ a ↔ (e.rel a) x y := by
  classical
  let A : Finset L := Finset.univ.filter fun b => (e.rel b) x y
  have htop : (⊤ : L) ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e.top_rel]
    trivial
  constructor
  · intro hle
    have hself : (e.rel (A.inf' ⟨⊤, htop⟩ id)) x y :=
      rel_inf' e A ⟨⊤, htop⟩ fun b hb => (Finset.mem_filter.mp hb).2
    exact rel_mono e hle hself
  · intro hxy
    exact Finset.inf'_le id (by simp [hxy])

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  classical
  have : Fintype L := Fintype.ofFinite L
  refine ⟨fun X =>
    { toFun := toEqFamily
      invFun := toUltra
      left_inv := fun d => ?_
      right_inv := fun e => ?_ }, ?_, ?_⟩
  · cases d with | mk dist zero_iff symm triangle =>
    dsimp [toUltra, toEqFamily]
    congr 1
    ext x y
    apply le_antisymm
    · exact Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    · refine Finset.le_inf' _ _ fun a ha => ?_
      exact (Finset.mem_filter.mp ha).2
  · cases e with | mk rel meet_rel bot_rel top_rel =>
    dsimp [toEqFamily]
    congr 1
    ext a x y
    exact toUltra_dist_le ⟨rel, meet_rel, bot_rel, top_rel⟩ a x y
  · intro X d a x y
    rfl
  · intro X Y d d' S f
    constructor
    · intro hdist
      refine ⟨fun x y hxy => ?_, fun a x y => ?_⟩
      · have h0 : d.dist x.1 y.1 = ⊥ := by
          rw [← hdist x y, d'.zero_iff, hxy]
        exact Subtype.ext ((d.zero_iff x.1 y.1).mp h0)
      · change d.dist x.1 y.1 ≤ a ↔ d'.dist (f x) (f y) ≤ a
        rw [hdist x y]
    · rintro ⟨hinj, hrel⟩ x y
      apply le_antisymm
      · exact (hrel (d.dist x.1 y.1) x y).mp le_rfl
      · exact (hrel (d'.dist (f x) (f y)) x y).mpr le_rfl
