import OMAStatements.S_arxiv_1807_02627
import Mathlib

namespace OMA.P_arxiv_1807_02627

open OMA.S_arxiv_1807_02627

variable {A : Type*} [AddCommGroup A]

theorem composes_congr (G : Globular A) (c : Composition G) (i : ℕ) {x y z x' y' z' : A}
    (hx : x = x') (hy : y = y') (hz : z = z') (h : Composes G c i x y z) :
    Composes G c i x' y' z' := by
  subst hx
  subst hy
  subst hz
  exact h

theorem formula (G : Globular A) (c : Composition G) (hc : Strict G c) (i : ℕ)
    (p : {p : A × A // Matching G i p.1 p.2}) :
    c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1 := by
  obtain ⟨⟨x, y⟩, h⟩ := p
  have h' : G.boundary true i x = G.boundary false i y := h
  have hu : G.boundary false i (y - G.boundary true i x) = 0 := by
    rw [map_sub, G.above false true (le_refl i) x, h']
    exact sub_self _
  have h1 := hc.leftUnit i (y - G.boundary true i x)
  have h2 := hc.rightUnit i x
  have h3 := hc.add i _ _ _ _ _ _ h2 h1
  have h4 : Composes G c i x y (x + y - G.boundary true i x) := by
    refine composes_congr G c i ?_ ?_ ?_ h3
    · rw [hu, add_zero]
    · abel
    · abel
  obtain ⟨h5, h6⟩ := h4
  exact h6

def c0 (G : Globular A) : Composition G :=
  fun i p => p.1.1 + p.1.2 - G.boundary true i p.1.1

theorem composes_c0_iff (G : Globular A) (i : ℕ) (x y z : A) :
    Composes G (c0 G) i x y z ↔ Matching G i x y ∧ z = x + y - G.boundary true i x := by
  constructor
  · rintro ⟨h, hz⟩
    exact ⟨h, hz.symm⟩
  · rintro ⟨h, hz⟩
    exact Exists.intro h hz.symm

theorem strict_c0 (G : Globular A) : Strict G (c0 G) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    rw [composes_c0_iff]
    refine ⟨?_, ?_⟩
    · show G.boundary true i (G.boundary false i x) = G.boundary false i x
      exact G.above true false (le_refl i) x
    · rw [G.above true false (le_refl i) x]
      abel
  · intro i x
    rw [composes_c0_iff]
    refine ⟨?_, ?_⟩
    · show G.boundary true i x = G.boundary false i (G.boundary true i x)
      exact (G.above false true (le_refl i) x).symm
    · abel
  · intro i x y z h
    rw [composes_c0_iff] at h
    obtain ⟨hm, rfl⟩ := h
    have hm' : G.boundary true i x = G.boundary false i y := hm
    rw [map_sub, map_add, G.above false true (le_refl i) x, hm']
    abel
  · intro i x y z h
    rw [composes_c0_iff] at h
    obtain ⟨hm, rfl⟩ := h
    rw [map_sub, map_add, G.above true true (le_refl i) x]
    abel
  · intro ε i j x y z hij h
    rw [composes_c0_iff] at h ⊢
    obtain ⟨hm, rfl⟩ := h
    have hm' : G.boundary true i x = G.boundary false i y := hm
    refine ⟨?_, ?_⟩
    · show G.boundary true i (G.boundary ε j x) = G.boundary false i (G.boundary ε j y)
      rw [G.below true ε hij x, G.below false ε hij y]
      exact hm'
    · rw [map_sub, map_add, G.below true ε hij x, G.above ε true hij.le x]
  · intro i x y z u v h1 h2
    rw [composes_c0_iff] at h1 h2
    obtain ⟨hm1, rfl⟩ := h1
    obtain ⟨hm2, rfl⟩ := h2
    have hm1' : G.boundary true i y = G.boundary false i z := hm1
    have hm2' : G.boundary true i x = G.boundary false i (y + z - G.boundary true i y) := hm2
    have hxy : G.boundary true i x = G.boundary false i y := by
      rw [hm2', map_sub, map_add, G.above false true (le_refl i) y, hm1']
      abel
    have ht : G.boundary true i (x + y - G.boundary true i x) = G.boundary true i y := by
      rw [map_sub, map_add, G.above true true (le_refl i) x]
      abel
    refine ⟨x + y - G.boundary true i x, ?_, ?_⟩
    · rw [composes_c0_iff]
      exact ⟨hxy, rfl⟩
    · rw [composes_c0_iff]
      refine ⟨?_, ?_⟩
      · show G.boundary true i (x + y - G.boundary true i x) = G.boundary false i z
        rw [ht]
        exact hm1'
      · rw [ht]
        abel
  · intro i j x y z w a b d hij h1 h2 h3
    rw [composes_c0_iff] at h1 h2 h3
    obtain ⟨hm1, rfl⟩ := h1
    obtain ⟨hm2, rfl⟩ := h2
    obtain ⟨hm3, rfl⟩ := h3
    have hm1' : G.boundary true j x = G.boundary false j y := hm1
    have hm2' : G.boundary true j z = G.boundary false j w := hm2
    have hm3' : G.boundary true i (x + y - G.boundary true j x)
        = G.boundary false i (z + w - G.boundary true j z) := hm3
    have e1 : G.boundary true i x = G.boundary true i y := by
      rw [← G.below true true hij x, hm1', G.below true false hij y]
    have e2 : G.boundary false i z = G.boundary false i w := by
      rw [← G.below false true hij z, hm2', G.below false false hij w]
    have e3 : G.boundary true i y = G.boundary false i w := by
      have key := hm3'
      simp only [map_sub, map_add] at key
      rw [G.below true true hij x, G.below false true hij z] at key
      calc G.boundary true i y
          = G.boundary true i x + G.boundary true i y - G.boundary true i x := by abel
        _ = G.boundary false i z + G.boundary false i w - G.boundary false i z := key
        _ = G.boundary false i w := by abel
    refine ⟨x + z - G.boundary true i x, y + w - G.boundary true i y, ?_, ?_, ?_⟩
    · rw [composes_c0_iff]
      exact ⟨e1.trans (e3.trans e2.symm), rfl⟩
    · rw [composes_c0_iff]
      exact ⟨e3, rfl⟩
    · rw [composes_c0_iff]
      refine ⟨?_, ?_⟩
      · show G.boundary true j (x + z - G.boundary true i x)
          = G.boundary false j (y + w - G.boundary true i y)
        simp only [map_sub, map_add]
        rw [G.above true true hij.le x, G.above false true hij.le y, hm1', hm2', e1]
      · simp only [map_sub, map_add]
        rw [G.below true true hij x, G.above true true hij.le x]
        abel
  · intro i x y z x' y' z' h1 h2
    rw [composes_c0_iff] at h1 h2 ⊢
    obtain ⟨hm1, rfl⟩ := h1
    obtain ⟨hm2, rfl⟩ := h2
    have hm1' : G.boundary true i x = G.boundary false i y := hm1
    have hm2' : G.boundary true i x' = G.boundary false i y' := hm2
    refine ⟨?_, ?_⟩
    · show G.boundary true i (x + x') = G.boundary false i (y + y')
      rw [map_add, map_add, hm1', hm2']
    · rw [map_add]
      abel

end OMA.P_arxiv_1807_02627

open OMA.S_arxiv_1807_02627 OMA.P_arxiv_1807_02627 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627.main := by
  intro A B _ _ G H
  refine ⟨⟨c0 G, strict_c0 G, ?_⟩, ?_, ?_⟩
  · intro c hc
    funext i p
    exact formula G c hc i p
  · intro c hc i p
    exact formula G c hc i p
  · intro c d hc hd f hf i x y z h
    obtain ⟨hm, hz⟩ := h
    have hm' : G.boundary true i x = G.boundary false i y := hm
    have hmH : Matching H i (f x) (f y) := by
      show H.boundary true i (f x) = H.boundary false i (f y)
      rw [← hf, ← hf, hm']
    have e1 : c i ⟨(x, y), hm⟩ = x + y - G.boundary true i x :=
      formula G c hc i ⟨(x, y), hm⟩
    have e2 : d i ⟨(f x, f y), hmH⟩ = f x + f y - H.boundary true i (f x) :=
      formula H d hd i ⟨(f x, f y), hmH⟩
    refine Exists.intro hmH ?_
    rw [e2, ← hz, e1, map_sub, map_add, hf]
