import OMAStatements.S_arxiv_1807_02627
import Mathlib

namespace OMA.S_arxiv_1807_02627

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma comp_eq (G : Globular A) (c : Composition G) (hc : Strict G c) (i : ℕ)
    (p : {p : A × A // Matching G i p.1 p.2}) : c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1 := by
  obtain ⟨⟨x, y⟩, h⟩ := p
  simp only
  -- functionality of Composes
  have func : ∀ x y z z', Composes G c i x y z → Composes G c i x y z' → z = z' := by
    rintro x y z z' ⟨h1, rfl⟩ ⟨h2, rfl⟩; rfl
  have e1 : Composes G c i x (G.boundary true i x) x := hc.rightUnit i x
  have e2 : Composes G c i (G.boundary false i y) y y := hc.leftUnit i y
  rw [show G.boundary false i y = G.boundary true i x from h.symm] at e2
  have e3 : Composes G c i (G.boundary true i x) (G.boundary true i x) (G.boundary true i x) := by
    have := hc.leftUnit i (G.boundary true i x)
    rwa [G.above false true (le_refl i)] at this
  -- negation of e3
  have hm3 : Matching G i (-(G.boundary true i x)) (-(G.boundary true i x)) := by
    unfold Matching; simp only [map_neg]
    rw [G.above true true (le_refl i), G.above false true (le_refl i)]
  set n := c i ⟨(-(G.boundary true i x), -(G.boundary true i x)), hm3⟩
  have e4 : Composes G c i (-(G.boundary true i x)) (-(G.boundary true i x)) n := ⟨hm3, rfl⟩
  have e0 : Composes G c i 0 0 0 := by
    have := hc.leftUnit i 0; simpa using this
  have e34 := hc.add _ _ _ _ _ _ _ e3 e4
  simp only [add_neg_cancel] at e34
  have hn : G.boundary true i x + n = 0 := (func _ _ _ _ e0 e34).symm
  have e12 := hc.add _ _ _ _ _ _ _ e1 e2
  have e124 := hc.add _ _ _ _ _ _ _ e12 e4
  have hxy : Composes G c i x y (x + y + n) := by
    have : x + G.boundary true i x + -G.boundary true i x = x := by abel
    have h2 : G.boundary true i x + y + -G.boundary true i x = y := by abel
    rw [this, h2] at e124; exact e124
  have := func _ _ _ _ ⟨h, rfl⟩ hxy
  rw [this]
  have : n = -G.boundary true i x := eq_neg_of_add_eq_zero_right hn
  rw [this]; abel

def c0 (G : Globular A) : Composition G := fun i p => p.1.1 + p.1.2 - G.boundary true i p.1.1

lemma comp0 (G : Globular A) (i : ℕ) (x y z : A) :
    Composes G (c0 G) i x y z ↔ Matching G i x y ∧ z = x + y - G.boundary true i x := by
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩

lemma strict0 (G : Globular A) : Strict G (c0 G) := by
  have aa : ∀ ε δ i x, G.boundary ε i (G.boundary δ i x) = G.boundary δ i x :=
    fun ε δ i x => G.above ε δ (le_refl i) x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x; rw [comp0]; refine ⟨by unfold Matching; rw [aa], ?_⟩; rw [aa]; abel
  · intro i x; rw [comp0]; refine ⟨by unfold Matching; rw [aa], ?_⟩; abel
  · intro i x y z h; rw [comp0] at h; obtain ⟨hm, rfl⟩ := h
    unfold Matching at hm
    simp only [map_add, map_sub, aa]; rw [hm]; abel
  · intro i x y z h; rw [comp0] at h; obtain ⟨hm, rfl⟩ := h
    simp only [map_add, map_sub, aa]; abel
  · intro ε i j x y z hij h; rw [comp0] at h ⊢; obtain ⟨hm, rfl⟩ := h
    unfold Matching at hm ⊢
    refine ⟨by rw [G.below _ _ hij, G.below _ _ hij, hm], ?_⟩
    simp only [map_add, map_sub]
    rw [G.above _ _ hij.le, G.below _ _ hij]
  · intro i x y z u v h1 h2
    rw [comp0] at h1 h2; obtain ⟨hm1, rfl⟩ := h1; obtain ⟨hm2, rfl⟩ := h2
    unfold Matching at hm1 hm2
    simp only [map_add, map_sub, aa] at hm2
    have hxy : G.boundary true i x = G.boundary false i y := by rw [hm2, hm1]; abel
    refine ⟨x + y - G.boundary true i x, ?_, ?_⟩
    · rw [comp0]; exact ⟨hxy, rfl⟩
    · rw [comp0]; refine ⟨?_, ?_⟩
      · unfold Matching; simp only [map_add, map_sub, aa]; rw [← hm1]; abel
      · simp only [map_add, map_sub, aa]; abel
  · intro i j x y z w a b d hij h1 h2 h3
    rw [comp0] at h1 h2 h3; obtain ⟨hm1, rfl⟩ := h1; obtain ⟨hm2, rfl⟩ := h2; obtain ⟨hm3, rfl⟩ := h3
    unfold Matching at hm1 hm2 hm3
    simp only [map_add, map_sub, G.below _ _ hij] at hm3
    have hb1 : ∀ ε, G.boundary ε i x = G.boundary ε i y := by
      intro ε; rw [← G.below ε true hij x, hm1, G.below ε false hij y]
    have hb2 : ∀ ε, G.boundary ε i z = G.boundary ε i w := by
      intro ε; rw [← G.below ε true hij z, hm2, G.below ε false hij w]
    have hyw : G.boundary true i y = G.boundary false i w := by
      rw [← sub_eq_zero] at hm3 ⊢; rw [← hm3]; abel
    have hxz : G.boundary true i x = G.boundary false i z := by
      rw [hb1, hb2, hyw]
    refine ⟨x + z - G.boundary true i x, y + w - G.boundary true i y, ?_, ?_, ?_⟩
    · rw [comp0]; exact ⟨hxz, rfl⟩
    · rw [comp0]; exact ⟨hyw, rfl⟩
    · rw [comp0]; refine ⟨?_, ?_⟩
      · unfold Matching
        simp only [map_add, map_sub, G.above _ _ hij.le]
        rw [hm1, hm2, hb1 true]
      · simp only [map_add, map_sub, G.above _ _ hij.le, G.below _ _ hij]
        abel
  · intro i x y z x' y' z' h1 h2
    rw [comp0] at h1 h2 ⊢; obtain ⟨hm1, rfl⟩ := h1; obtain ⟨hm2, rfl⟩ := h2
    unfold Matching at hm1 hm2 ⊢
    refine ⟨by simp only [map_add]; rw [hm1, hm2], ?_⟩
    simp only [map_add]; abel

theorem X_main : ∀ (G : Globular A) (H : Globular B),
    (∃! c : Composition G, Strict G c) ∧
    (∀ c : Composition G, Strict G c → ∀ i p, c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1) ∧
    (∀ c d, Strict G c → Strict H d → ∀ f : A →+ B,
      (∀ ε i x, f (G.boundary ε i x) = H.boundary ε i (f x)) →
      ∀ i x y z, Composes G c i x y z → Composes H d i (f x) (f y) (f z)) := by
  intro G H
  have form := comp_eq G
  refine ⟨⟨c0 G, strict0 G, fun c hc => ?_⟩, fun c hc i p => comp_eq G c hc i p, ?_⟩
  · funext i p; rw [comp_eq G c hc]; rfl
  · intro c d hc hd f hf i x y z ⟨hm, hz⟩
    rw [comp_eq G c hc] at hz
    have hm' : Matching H i (f x) (f y) := by unfold Matching at hm ⊢; rw [← hf, ← hf, hm]
    refine ⟨hm', ?_⟩
    rw [comp_eq H d hd]
    simp only
    rw [← hz, map_sub, map_add, hf]

end OMA.S_arxiv_1807_02627

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627.main := OMA.S_arxiv_1807_02627.X_main
