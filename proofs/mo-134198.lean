import OMAStatements.S_mo_134198

namespace OMA.P_mo_134198

open OMA.S_mo_134198

/-! ### Part 1: Undirected Simple Graphs -/

private lemma undir_off_diag (G : SimpleGraph) (v w : G.V) (hne : v ≠ w) :
    G.adj v w ↔ Intersects (incEdges G v) (incEdges G w) := by
  constructor
  · intro h
    exact ⟨(v, w), ⟨h, Or.inl rfl⟩, ⟨h, Or.inr rfl⟩⟩
  · intro ⟨e, ⟨hadj, hv⟩, ⟨_, hw⟩⟩
    cases hv with
    | inl hv1 =>
      cases hw with
      | inl hw1 => exact absurd (hv1.symm.trans hw1) hne
      | inr hw2 =>
        rw [← hv1, ← hw2]
        exact hadj
    | inr hv2 =>
      cases hw with
      | inl hw1 =>
        rw [← hv2, ← hw1]
        exact G.symm hadj
      | inr hw2 => exact absurd (hv2.symm.trans hw2) hne

private lemma undir_diag (G : SimpleGraph) (v : G.V) :
    Intersects (incEdges G v) (incEdges G v) ↔ ∃ u : G.V, G.adj v u := by
  constructor
  · intro ⟨e, ⟨hadj, hv⟩, _⟩
    cases hv with
    | inl hv1 =>
      rw [hv1] at hadj
      exact ⟨e.2, hadj⟩
    | inr hv2 =>
      rw [hv2] at hadj
      exact ⟨e.1, G.symm hadj⟩
  · intro ⟨u, hadj⟩
    exact ⟨(v, u), ⟨hadj, Or.inl rfl⟩, ⟨hadj, Or.inl rfl⟩⟩

private lemma undir_universal (G : SimpleGraph) (v w : G.V) :
    G.adj v w ↔ relUndir (F_undir G v) (F_undir G w) := by
  constructor
  · intro h
    refine ⟨?_, (v, w), ⟨h, Or.inl rfl⟩, ⟨h, Or.inr rfl⟩⟩
    intro u huv huw
    have hvw : v = w := huv.symm.trans huw
    rw [hvw] at h
    exact G.irrefl w h
  · intro ⟨hdisj, e, ⟨hadj, hv⟩, ⟨_, hw⟩⟩
    have hne : v ≠ w := fun hvw => hdisj v rfl hvw
    exact (undir_off_diag G v w hne).mpr ⟨e, ⟨hadj, hv⟩, ⟨hadj, hw⟩⟩

/-! ### Part 2: Exact Preorder Characterization of `(**)` for Digraphs -/

private lemma inNbr_char (D : Digraph) :
    (∀ v w : D.V, D.arc v w ↔ Subset (inNbr D v) (inNbr D w)) ↔
    (IsReflRel D.arc ∧ IsTransRel D.arc) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro v
      exact (h v v).mpr (fun _ hz => hz)
    · intro u v w huv hvw
      exact (h v w).mp hvw u huv
  · intro ⟨hrefl, htrans⟩ v w
    constructor
    · intro hvw u huv
      exact htrans huv hvw
    · intro hsub
      exact hsub v (hrefl v)

private lemma outNbr_char (D : Digraph) :
    (∀ v w : D.V, D.arc v w ↔ Subset (outNbr D w) (outNbr D v)) ↔
    (IsReflRel D.arc ∧ IsTransRel D.arc) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro v
      exact (h v v).mpr (fun _ hz => hz)
    · intro u v w huv hvw
      exact (h u v).mp huv w hvw
  · intro ⟨hrefl, htrans⟩ v w
    constructor
    · intro hvw u hwu
      exact htrans hvw hwu
    · intro hsub
      exact hsub w (hrefl w)

/-! ### Part 3: Universal Self-Modelling for Arbitrary Digraphs -/

private lemma dir_arrow_inter (D : Digraph) (v w : D.V) :
    D.arc v w ↔ Intersects (outArrows D v) (inArrows D w) := by
  constructor
  · intro h
    exact ⟨(v, w), ⟨h, rfl⟩, ⟨h, rfl⟩⟩
  · intro ⟨e, ⟨harc, h1⟩, ⟨_, h2⟩⟩
    rw [← h1, ← h2]
    exact harc

private lemma dir_universal (D : Digraph) (v w : D.V) :
    D.arc v w ↔ relDir (F_dir D v) (F_dir D w) :=
  dir_arrow_inter D v w

/-! ### Part 4: Concrete Positive & Negative Witnesses -/

private def preorderBool : Digraph where
  V := Bool
  arc x y := x = false ∨ y = true

private lemma witness_4a :
    ∃ D : Digraph,
      (∃ v w : D.V, D.arc v w ∧ ¬ D.arc w v) ∧
      (∀ v w : D.V, D.arc v w ↔ Subset (inNbr D v) (inNbr D w)) := by
  refine ⟨preorderBool, ⟨false, true, Or.inl rfl, ?_⟩, ?_⟩
  · intro h
    cases h with
    | inl h1 => exact Bool.false_ne_true h1.symm
    | inr h2 => exact Bool.false_ne_true h2
  · refine (inNbr_char preorderBool).mpr ⟨?_, ?_⟩
    · intro x
      cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro x y z hxy hyz
      cases hxy with
      | inl hx => exact Or.inl hx
      | inr hy =>
        cases hyz with
        | inl hyf => exact absurd (hy.symm.trans hyf) Bool.false_ne_true.symm
        | inr hz => exact Or.inr hz

private def transIrreflBool : Digraph where
  V := Bool
  arc x y := x = false ∧ y = true

private lemma witness_4b :
    ∃ D : Digraph,
      (∃ v w : D.V, D.arc v w) ∧
      IsTransRel D.arc ∧
      ¬ (∀ v w : D.V, D.arc v w ↔ Subset (inNbr D v) (inNbr D w)) ∧
      (∀ v w : D.V, D.arc v w ↔ relDir (F_dir D v) (F_dir D w)) := by
  refine ⟨transIrreflBool, ⟨false, true, rfl, rfl⟩, ?_, ?_, dir_universal transIrreflBool⟩
  · intro x y z hxy hyz
    exact absurd (hxy.2.symm.trans hyz.1) Bool.false_ne_true.symm
  · intro h
    have hRefl : IsReflRel transIrreflBool.arc := ((inNbr_char transIrreflBool).mp h).1
    exact Bool.false_ne_true (hRefl false).2

private def k2Graph : SimpleGraph where
  V := Bool
  adj x y := x ≠ y
  irrefl _ h := h rfl
  symm h := h.symm

private lemma witness_4c :
    ∃ (G : SimpleGraph) (v : G.V),
      Intersects (incEdges G v) (incEdges G v) ∧
      ¬ G.adj v v ∧
      (∀ x y : G.V, G.adj x y ↔ relUndir (F_undir G x) (F_undir G y)) :=
  ⟨k2Graph, false,
    (undir_diag k2Graph false).mpr ⟨true, Bool.false_ne_true⟩,
    k2Graph.irrefl false,
    undir_universal k2Graph⟩

end OMA.P_mo_134198

theorem OMA.solution : type_of% @OMA.S_mo_134198.main :=
  ⟨OMA.P_mo_134198.undir_off_diag,
   OMA.P_mo_134198.undir_diag,
   OMA.P_mo_134198.undir_universal,
   OMA.P_mo_134198.inNbr_char,
   OMA.P_mo_134198.outNbr_char,
   OMA.P_mo_134198.dir_arrow_inter,
   OMA.P_mo_134198.dir_universal,
   OMA.P_mo_134198.witness_4a,
   OMA.P_mo_134198.witness_4b,
   OMA.P_mo_134198.witness_4c⟩
