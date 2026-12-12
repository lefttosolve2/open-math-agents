import OMAStatements.S_mo_349706

namespace OMA.P_mo_349706

open Finset OMA.S_mo_349706

variable {n : ℕ} {G : SimpleGraph (Fin n)}

def q4 (a b : Fin n) (h : a ≠ b) : Pair n := ⟨{a, b}, card_pair h⟩

theorem qc (a b : Fin n) (h : a ≠ b) :
    marked G (q4 a b h) ↔ G.Adj a b := by
  constructor
  · intro hm
    exact hm (by simp [q4]) (by simp [q4]) h
  · intro hab x y hx hy hxy
    simp [q4] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hab
    · exact hab.symm
    · exact False.elim (hxy rfl)

noncomputable def q2 (e : Fin n ≃ Fin n) : Pair n ≃ Pair n :=
  e.finsetCongr.subtypeEquiv fun _ => by simp

theorem q9 (e : Fin n ≃ Fin n) (s : Pair n) (a : Fin n) :
    e a ∈ (q2 e s).val ↔ a ∈ s.val := by
  simp [q2]

theorem qd (h : G ≃g G) (s : Pair n) :
    marked G (q2 h.toEquiv s) ↔ marked G s := by
  constructor
  · intro hb a b ha hbb hne
    exact h.map_adj_iff.mp (hb ((q9 h.toEquiv s a).2 ha)
      ((q9 h.toEquiv s b).2 hbb) (h.injective.ne hne))
  · intro hb a b ha hbb hne
    obtain ⟨a, rfl⟩ := h.toEquiv.surjective a
    obtain ⟨b, rfl⟩ := h.toEquiv.surjective b
    exact h.map_adj_iff.mpr (hb ((q9 h.toEquiv s a).1 ha)
      ((q9 h.toEquiv s b).1 hbb) (fun h => hne (congrArg _ h)))

noncomputable def extend (h : G ≃g G) : transform G ≃g transform G := by
  let pe := q2 h.toEquiv
  let le := pe.subtypeEquiv fun s => (qd h s).symm
  let f : Vertex G → Vertex G
    | .original a => .original (h a)
    | .middle s => .middle (pe s)
    | .leaf s => .leaf (le s)
  let fi : Vertex G → Vertex G
    | .original a => .original (h.toEquiv.symm a)
    | .middle s => .middle (pe.symm s)
    | .leaf s => .leaf (le.symm s)
  refine ⟨⟨f, fi, ?_, ?_⟩, ?_⟩
  · intro a
    cases a <;> simp [f, fi]
    exact h.toEquiv.symm_apply_apply _
  · intro a
    cases a <;> simp [f, fi]
    exact h.toEquiv.apply_symm_apply _
  · intro a b
    cases a <;> cases b <;> simp [transform, f, connects, le, pe, q9,
      Equiv.apply_eq_iff_eq]
    all_goals exact q9 h.toEquiv _ _

def q0 (v : Vertex G) : Prop := ∃ a, v = .original a

def qe (v : Vertex G) : Prop :=
  ∃ f : Fin 4 → Vertex G, Function.Injective f ∧ ∀ i, (transform G).Adj v (f i)

theorem q8 (hn : 5 ≤ n) (v : Vertex G) :
    qe v ↔ q0 v := by
  classical
  cases v with
  | original a =>
    refine ⟨fun _ => ⟨a, rfl⟩, fun _ => ?_⟩
    have hc : 4 ≤ Fintype.card {b : Fin n // b ≠ a} := by
      rw [Fintype.card_subtype_compl]
      simp
      omega
    obtain ⟨g₀⟩ := Fin.nonempty_embedding_iff.mpr hc
    let g := g₀.trans (Fintype.equivFin {b : Fin n // b ≠ a}).symm.toEmbedding
    let f (i : Fin 4) : Vertex G := .middle (q4 a (g i).val (g i).property.symm)
    refine ⟨f, ?_, fun i => by simp [f, transform, connects, q4]⟩
    intro i j h
    have he : (q4 a (g i).val (g i).property.symm).val =
        (q4 a (g j).val (g j).property.symm).val :=
      congrArg Subtype.val (Vertex.middle.inj h)
    have hi : (g i).val ∈ (q4 a (g j).val (g j).property.symm).val := by
      rw [← he]
      simp [q4]
    simp [q4, (g i).property] at hi
    exact g.injective (Subtype.ext hi)
  | middle s =>
    refine ⟨?_, by simp [q0]⟩
    rintro ⟨f, hf, hAdj⟩
    exfalso
    let encode : {v : Vertex G // (transform G).Adj (.middle s) v} →
        Option {a : Fin n // a ∈ s.val}
      | ⟨.original a, ha⟩ => some ⟨a, ha⟩
      | ⟨.middle _, _⟩ => none
      | ⟨.leaf _, _⟩ => none
    have hencode : Function.Injective encode := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ he
      apply Subtype.ext
      cases a <;> cases b <;> simp [encode, transform, connects] at ha hb he ⊢
      · exact congrArg Subtype.val he
      · exact Subtype.ext (ha.symm.trans hb)
    let g (i : Fin 4) := encode ⟨f i, hAdj i⟩
    have hg : Function.Injective g :=
      fun _ _ h => hf (congrArg Subtype.val (hencode h))
    have hcard := Fintype.card_le_of_injective g hg
    simp [Fintype.card_coe, s.property] at hcard
  | leaf s =>
    refine ⟨?_, by simp [q0]⟩
    rintro ⟨f, hf, hAdj⟩
    have is_middle (i : Fin 4) : f i = .middle s.val := by
      have hi := hAdj i
      cases he : f i <;> simpa [he, transform, connects] using hi
    have he : (0 : Fin 4) = 1 := hf ((is_middle 0).trans (is_middle 1).symm)
    exact False.elim ((by decide : (0 : Fin 4) ≠ 1) he)

theorem q7 (hn : 5 ≤ n) (f : transform G ≃g transform G) (v : Vertex G) :
    q0 (f v) ↔ q0 v := by
  rw [← q8 hn, ← q8 hn]
  constructor
  · rintro ⟨g, hg, ha⟩
    refine ⟨fun i => f.symm (g i), f.symm.injective.comp hg, fun i => ?_⟩
    rw [← f.map_adj_iff]
    simpa using ha i
  · rintro ⟨g, hg, ha⟩
    exact ⟨fun i => f (g i), f.injective.comp hg, fun i => f.map_adj_iff.mpr (ha i)⟩

noncomputable def q1 (hn : 5 ≤ n) (f : transform G ≃g transform G) :
    Fin n ≃ Fin n := by
  let v (a : Fin n) := Classical.choose ((q7 hn f (.original a)).mpr ⟨a, rfl⟩)
  have hv (a : Fin n) : f (.original a) = .original (v a) :=
    Classical.choose_spec ((q7 hn f (.original a)).mpr ⟨a, rfl⟩)
  have hi : Function.Injective v := by
    intro a b h
    exact Vertex.original.inj (f.injective (by rw [hv, hv, h]))
  exact Equiv.ofBijective v (Finite.injective_iff_bijective.mp hi)

theorem q3 (hn : 5 ≤ n) (f : transform G ≃g transform G) (a : Fin n) :
    f (.original a) = .original (q1 hn f a) :=
  Classical.choose_spec ((q7 hn f (.original a)).mpr ⟨a, rfl⟩)

theorem q5 (hn : 5 ≤ n) (f : transform G ≃g transform G) (s : Pair n) :
    f (.middle s) = .middle (q2 (q1 hn f) s) := by
  let e := q1 hn f
  obtain ⟨a, ha⟩ := card_pos.mp (by rw [s.property]; decide : 0 < s.val.card)
  have hadj : (transform G).Adj (.original (e a)) (f (.middle s)) := by
    rw [← q3 hn f]
    exact f.map_adj_iff.mpr ha
  cases hm : f (.middle s) with
  | original b =>
    rw [hm] at hadj
    exact False.elim hadj
  | leaf b =>
    rw [hm] at hadj
    exact False.elim hadj
  | middle t =>
    congr
    apply Subtype.ext
    symm
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a, rfl⟩ := e.surjective b
      have hi : a ∈ s.val := (q9 e s a).mp hb
      have hj : (transform G).Adj (f (.original a)) (f (.middle s)) := f.map_adj_iff.mpr hi
      rw [q3 hn f, hm] at hj
      exact hj
    · rw [t.property, (q2 e s).property]

theorem q6 (s : Pair n) :
    marked G s ↔ ∃ v, ¬ q0 v ∧ (transform G).Adj (.middle s) v := by
  constructor
  · intro h
    exact ⟨.leaf ⟨s, h⟩, by simp [q0], rfl⟩
  · rintro ⟨v, hn, hv⟩
    cases v with
    | original a => exact False.elim (hn ⟨a, rfl⟩)
    | middle t => exact False.elim hv
    | leaf t =>
      change s = t.val at hv
      exact hv ▸ t.property

theorem qb (hn : 5 ≤ n) (f : transform G ≃g transform G) (s : Pair n) :
    marked G (q2 (q1 hn f) s) ↔ marked G s := by
  rw [q6, q6, ← q5 hn f]
  constructor
  · rintro ⟨v, hv, ha⟩
    obtain ⟨w, rfl⟩ := f.surjective v
    exact ⟨w, fun h => hv ((q7 hn f w).2 h), f.map_adj_iff.mp ha⟩
  · rintro ⟨v, hv, ha⟩
    exact ⟨f v, fun h => hv ((q7 hn f v).1 h), f.map_adj_iff.mpr ha⟩

noncomputable def qf (hn : 5 ≤ n) (f : transform G ≃g transform G) : G ≃g G := by
  let e := q1 hn f
  refine ⟨e, ?_⟩
  intro a b
  by_cases he : a = b
  · subst b
    simp
  have hpair : q2 e (q4 a b he) = q4 (e a) (e b) (e.injective.ne he) := by
    apply Subtype.ext
    simp [q2, q4]
  rw [← qc a b he, ← qc (e a) (e b) (e.injective.ne he), ← hpair]
  exact qb hn f _

theorem qa (hn : 5 ≤ n) {f g : transform G ≃g transform G}
    (h : ∀ a, f (.original a) = g (.original a)) : f = g := by
  have he : q1 hn f = q1 hn g := by
    ext a : 1
    exact Vertex.original.inj ((q3 hn f a).symm.trans
      ((h a).trans (q3 hn g a)))
  have hm (s : Pair n) : f (.middle s) = g (.middle s) := by
    rw [q5 hn f, q5 hn g, he]
  ext v
  cases v with
  | original a => exact h a
  | middle s => exact hm s
  | leaf s =>
    have hf : ¬ q0 (f (.leaf s)) := by
      rw [q7 hn f]
      simp [q0]
    have hg : ¬ q0 (g (.leaf s)) := by
      rw [q7 hn g]
      simp [q0]
    have hfa : (transform G).Adj (f (.middle s.val)) (f (.leaf s)) := f.map_adj_iff.mpr rfl
    have hga : (transform G).Adj (g (.middle s.val)) (g (.leaf s)) := g.map_adj_iff.mpr rfl
    rw [q5 hn f] at hfa
    rw [q5 hn g, ← he] at hga
    cases hfe : f (.leaf s) with
    | original a => exact False.elim (hf ⟨a, hfe⟩)
    | middle t =>
      rw [hfe] at hfa
      exact False.elim hfa
    | leaf t =>
      cases hge : g (.leaf s) with
      | original a => exact False.elim (hg ⟨a, hge⟩)
      | middle u =>
        rw [hge] at hga
        exact False.elim hga
      | leaf u =>
        rw [hfe] at hfa
        rw [hge] at hga
        change q2 (q1 hn f) s.val = t.val at hfa
        change q2 (q1 hn f) s.val = u.val at hga
        exact congrArg Vertex.leaf (Subtype.ext (hfa.symm.trans hga))

end OMA.P_mo_349706

open OMA.S_mo_349706 OMA.P_mo_349706

theorem OMA.solution : type_of% @OMA.S_mo_349706.main := by
  intro n G hn
  constructor
  · intro f
    refine ⟨qf hn f, q3 hn f, ?_⟩
    intro h hh
    ext a : 1
    exact Vertex.original.inj ((hh a).symm.trans (q3 hn f a))
  · intro h
    refine ⟨extend h, fun _ => rfl, ?_⟩
    intro f hf
    exact qa hn (fun a => hf a)
