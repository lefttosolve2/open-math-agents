import OMAStatements.S_arxiv_1807_02627

namespace OMAAux1807

open OMA.S_arxiv_1807_02627

variable {A : Type*} [AddCommGroup A]

def comp (G : Globular A) : Composition G := fun i p => p.1.1 + p.1.2 - G.boundary true i p.1.1

theorem comp_iff (G : Globular A) {i : ℕ} {x y z : A} :
    Composes G (comp G) i x y z ↔ Matching G i x y ∧ z = x + y - G.boundary true i x :=
  ⟨fun ⟨h, hz⟩ => ⟨h, hz.symm⟩, fun ⟨h, hz⟩ => ⟨h, hz.symm⟩⟩

theorem idem (G : Globular A) (ε δ : Bool) (i : ℕ) (x : A) :
    G.boundary ε i (G.boundary δ i x) = G.boundary δ i x := G.above ε δ le_rfl x

theorem det (G : Globular A) (c : Composition G) {i : ℕ} {x y z z' : A}
    (h1 : Composes G c i x y z) (h2 : Composes G c i x y z') : z = z' := by
  obtain ⟨_, rfl⟩ := h1
  obtain ⟨_, rfl⟩ := h2
  rfl

theorem strict (G : Globular A) : Strict G (comp G) where
  leftUnit i x := (comp_iff G).2 ⟨by unfold Matching; rw [idem], by rw [idem]; abel⟩
  rightUnit i x := (comp_iff G).2 ⟨by unfold Matching; rw [idem], by abel⟩
  source i x y z h := by
    obtain ⟨hm, rfl⟩ := (comp_iff G).1 h
    unfold Matching at hm
    rw [map_sub, map_add, idem, ← hm]
    abel
  target i x y z h := by
    obtain ⟨hm, rfl⟩ := (comp_iff G).1 h
    rw [map_sub, map_add, idem]
    abel
  higher ε i j x y z hij h := by
    obtain ⟨hm, rfl⟩ := (comp_iff G).1 h
    unfold Matching at hm
    have B : ∀ ε δ x, G.boundary ε i (G.boundary δ j x) = G.boundary ε i x :=
      fun ε δ x => G.below ε δ hij x
    have Ab : ∀ ε δ x, G.boundary ε j (G.boundary δ i x) = G.boundary δ i x :=
      fun ε δ x => G.above ε δ hij.le x
    refine (comp_iff G).2 ⟨?_, ?_⟩
    · unfold Matching
      rw [B, B]
      exact hm
    · simp only [map_add, map_sub, Ab, B]
  assoc i x y z u v h1 h2 := by
    obtain ⟨m1, rfl⟩ := (comp_iff G).1 h1
    obtain ⟨m2, rfl⟩ := (comp_iff G).1 h2
    unfold Matching at m1 m2
    have mxy : G.boundary true i x = G.boundary false i y := by
      rw [m2, map_sub, map_add, idem, ← m1]
      abel
    refine ⟨x + y - G.boundary true i x, (comp_iff G).2 ⟨mxy, rfl⟩, (comp_iff G).2 ⟨?_, ?_⟩⟩
    · unfold Matching
      rw [map_sub, map_add, idem, m1]
      abel
    · rw [map_sub, map_add, idem]
      abel
  interchange i j x y z w a b d hij h1 h2 h3 := by
    obtain ⟨m1, rfl⟩ := (comp_iff G).1 h1
    obtain ⟨m2, rfl⟩ := (comp_iff G).1 h2
    obtain ⟨m3, rfl⟩ := (comp_iff G).1 h3
    unfold Matching at m1 m2 m3
    have B : ∀ ε δ x, G.boundary ε i (G.boundary δ j x) = G.boundary ε i x :=
      fun ε δ x => G.below ε δ hij x
    have Ab : ∀ ε δ x, G.boundary ε j (G.boundary δ i x) = G.boundary δ i x :=
      fun ε δ x => G.above ε δ hij.le x
    have hy : G.boundary true i y = G.boundary true i x := by
      rw [← B true false y, ← m1, B]
    have hw : G.boundary false i w = G.boundary false i z := by
      rw [← B false false w, ← m2, B]
    have m3' : G.boundary true i x = G.boundary false i z := by
      have := m3
      simp only [map_add, map_sub, B, hy, hw, add_sub_cancel_right] at this
      exact this
    refine ⟨x + z - G.boundary true i x, y + w - G.boundary true i y,
      (comp_iff G).2 ⟨m3', rfl⟩, (comp_iff G).2 ⟨?_, rfl⟩, (comp_iff G).2 ⟨?_, ?_⟩⟩
    · unfold Matching
      rw [hy, hw]
      exact m3'
    · unfold Matching
      simp only [map_add, map_sub, Ab]
      rw [m1, m2, hy]
    · simp only [map_add, map_sub, B, Ab, hy]
      abel
  add i x y z x' y' z' h1 h2 := by
    obtain ⟨m1, rfl⟩ := (comp_iff G).1 h1
    obtain ⟨m2, rfl⟩ := (comp_iff G).1 h2
    unfold Matching at m1 m2
    refine (comp_iff G).2 ⟨?_, ?_⟩
    · unfold Matching
      rw [map_add, map_add, m1, m2]
    · rw [map_add]
      abel

theorem uniq (G : Globular A) (c : Composition G) (hc : Strict G c) {i : ℕ} {x y z : A}
    (h : Composes G c i x y z) : z = x + y - G.boundary true i x := by
  have hm : Matching G i x y := h.1
  unfold Matching at hm
  have h1 := hc.add _ _ _ _ _ _ _ h (hc.leftUnit i (G.boundary true i x))
  have h2 := hc.add _ _ _ _ _ _ _ (hc.rightUnit i x) (hc.leftUnit i y)
  rw [idem] at h1
  rw [← hm, add_comm (G.boundary true i x) y] at h2
  have := det G c h1 h2
  rw [← this]
  abel

end OMAAux1807

open OMA.S_arxiv_1807_02627 OMAAux1807 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627.main := by
  intro A B _ _ G H
  refine ⟨⟨comp G, strict G, fun c hc => funext fun i => funext fun p => ?_⟩,
    fun c hc i p => ?_, ?_⟩
  · exact uniq G c hc (⟨p.2, rfl⟩ : Composes G c i p.1.1 p.1.2 (c i p))
  · exact uniq G c hc (⟨p.2, rfl⟩ : Composes G c i p.1.1 p.1.2 (c i p))
  · intro c d hc hd f hf i x y z h
    have hz := uniq G c hc h
    have m : Matching G i x y := h.1
    unfold Matching at m
    have hmatch : Matching H i (f x) (f y) := by
      unfold Matching
      rw [← hf, ← hf, m]
    refine ⟨hmatch, ?_⟩
    have := uniq H d hd (⟨hmatch, rfl⟩ :
      Composes H d i (f x) (f y) (d i ⟨(f x, f y), hmatch⟩))
    rw [this, hz, map_sub, map_add, hf]
