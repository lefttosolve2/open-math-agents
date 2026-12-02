import OMAStatements.S_mo_81919
import Mathlib

namespace OMA.P81919

open OMA.S_mo_81919

def d1 (u w : ℤ × ℤ) : ℕ := (u.1 - w.1).natAbs + (u.2 - w.2).natAbs

lemma adj_iff (u v : ℤ × ℤ) : grid.Adj u v ↔ d1 u v = 1 := by
  unfold grid d1
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩ <;> omega
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro e
    subst e
    simp at h

lemma lower (u w : ℤ × ℤ) (p : grid.Walk u w) : d1 u w ≤ p.length := by
  induction p with
  | nil => simp [d1]
  | cons h p ih =>
    rw [adj_iff] at h
    simp only [SimpleGraph.Walk.length_cons]
    unfold d1 at *
    omega

lemma upper : ∀ (n : ℕ) (u w : ℤ × ℤ), d1 u w = n → ∃ p : grid.Walk u w, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro u w h
    have : u = w := by
      unfold d1 at h
      ext <;> omega
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro u w h
    have key : ∃ x : ℤ × ℤ, d1 u x = 1 ∧ d1 x w = n := by
      unfold d1 at h ⊢
      by_cases h1 : u.1 < w.1
      · exact ⟨(u.1 + 1, u.2), by simp, by simp; omega⟩
      by_cases h2 : w.1 < u.1
      · exact ⟨(u.1 - 1, u.2), by simp, by simp; omega⟩
      by_cases h3 : u.2 < w.2
      · exact ⟨(u.1, u.2 + 1), by simp, by simp; omega⟩
      · exact ⟨(u.1, u.2 - 1), by simp, by simp; omega⟩
    obtain ⟨x, hx1, hx2⟩ := key
    obtain ⟨p, hp⟩ := ih x w hx2
    exact ⟨SimpleGraph.Walk.cons ((adj_iff u x).2 hx1) p, by simp [hp]⟩

lemma reach (u w : ℤ × ℤ) : grid.Reachable u w := by
  obtain ⟨p, _⟩ := upper _ u w rfl
  exact ⟨p⟩

lemma dist_eq (u w : ℤ × ℤ) : grid.dist u w = d1 u w := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := upper _ u w rfl
    rw [← hp]
    exact SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := (reach u w).exists_walk_length_eq_dist
    rw [← hp]
    exact lower u w p

def T (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range n).image (fun t : ℕ => ((t : ℤ), (n : ℤ) - t)) ∪
  (Finset.range n).image (fun t : ℕ => ((n : ℤ) - t, -(t : ℤ))) ∪
  (Finset.range n).image (fun t : ℕ => (-(t : ℤ), -((n : ℤ) - t))) ∪
  (Finset.range n).image (fun t : ℕ => (-((n : ℤ) - t), (t : ℤ)))

lemma mem_T (n : ℕ) (hn : 1 ≤ n) (p : ℤ × ℤ) : p ∈ T n ↔ p.1.natAbs + p.2.natAbs = n := by
  unfold T
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) <;> simp <;> omega
  · intro h
    obtain ⟨a, b⟩ := p
    simp only at h
    by_cases h1 : 0 ≤ a ∧ 0 < b
    · left; left; left; exact ⟨a.toNat, by omega, by ext <;> simp <;> omega⟩
    by_cases h2 : 0 < a ∧ b ≤ 0
    · left; left; right; exact ⟨(-b).toNat, by omega, by ext <;> simp <;> omega⟩
    by_cases h3 : a ≤ 0 ∧ b < 0
    · left; right; exact ⟨(-a).toNat, by omega, by ext <;> simp <;> omega⟩
    · right; exact ⟨b.toNat, by omega, by ext <;> simp <;> omega⟩

lemma disj_gen (n : ℕ) (f g : ℕ → ℤ × ℤ) (h : ∀ t s, t < n → s < n → f t ≠ g s) :
    Disjoint ((Finset.range n).image f) ((Finset.range n).image g) := by
  rw [Finset.disjoint_left]
  simp only [Finset.mem_image, Finset.mem_range]
  rintro p ⟨t, ht, rfl⟩ ⟨s, hs, hts⟩
  exact h t s ht hs hts.symm

lemma card_T (n : ℕ) : (T n).card = 4 * n := by
  unfold T
  have hAB := disj_gen n (fun t : ℕ => ((t : ℤ), (n : ℤ) - t)) (fun t : ℕ => ((n : ℤ) - t, -(t : ℤ))) (by
    intro t s ht hs h
    simp only [Prod.mk.injEq] at h
    omega)
  have hAC := disj_gen n (fun t : ℕ => ((t : ℤ), (n : ℤ) - t)) (fun t : ℕ => (-(t : ℤ), -((n : ℤ) - t))) (by
    intro t s ht hs h
    simp only [Prod.mk.injEq] at h
    omega)
  have hBC := disj_gen n (fun t : ℕ => ((n : ℤ) - t, -(t : ℤ))) (fun t : ℕ => (-(t : ℤ), -((n : ℤ) - t))) (by
    intro t s ht hs h
    simp only [Prod.mk.injEq] at h
    omega)
  have hAD := disj_gen n (fun t : ℕ => ((t : ℤ), (n : ℤ) - t)) (fun t : ℕ => (-((n : ℤ) - t), (t : ℤ))) (by
    intro t s ht hs h
    simp only [Prod.mk.injEq] at h
    omega)
  have hBD := disj_gen n (fun t : ℕ => ((n : ℤ) - t, -(t : ℤ))) (fun t : ℕ => (-((n : ℤ) - t), (t : ℤ))) (by
    intro t s ht hs h
    simp only [Prod.mk.injEq] at h
    omega)
  have hCD := disj_gen n (fun t : ℕ => (-(t : ℤ), -((n : ℤ) - t))) (fun t : ℕ => (-((n : ℤ) - t), (t : ℤ))) (by
    intro t s ht hs h
    simp only [Prod.mk.injEq] at h
    omega)
  have iA : Function.Injective (fun t : ℕ => ((t : ℤ), (n : ℤ) - t)) := by
    intro t s h
    simp only [Prod.mk.injEq] at h
    omega
  have iB : Function.Injective (fun t : ℕ => ((n : ℤ) - t, -(t : ℤ))) := by
    intro t s h
    simp only [Prod.mk.injEq] at h
    omega
  have iC : Function.Injective (fun t : ℕ => (-(t : ℤ), -((n : ℤ) - t))) := by
    intro t s h
    simp only [Prod.mk.injEq] at h
    omega
  have iD : Function.Injective (fun t : ℕ => (-((n : ℤ) - t), (t : ℤ))) := by
    intro t s h
    simp only [Prod.mk.injEq] at h
    omega
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨hAD, hBD⟩, hCD⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hAC, hBC⟩),
    Finset.card_union_of_disjoint hAB, Finset.card_image_of_injective _ iA,
    Finset.card_image_of_injective _ iB, Finset.card_image_of_injective _ iC,
    Finset.card_image_of_injective _ iD]
  simp
  ring

end OMA.P81919

theorem OMA.solution : type_of% @OMA.S_mo_81919.main := by
  refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun u w => OMA.P81919.reach u w, ⟨(0, 0)⟩⟩, ?_⟩
  intro v n hn
  have hset : {w : ℤ × ℤ | OMA.S_mo_81919.grid.dist v w = n} =
      (fun p : ℤ × ℤ => (p.1 + v.1, p.2 + v.2)) '' (↑(OMA.P81919.T n) : Set (ℤ × ℤ)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, OMA.P81919.dist_eq,
      OMA.P81919.mem_T n hn]
    constructor
    · intro h
      refine ⟨(w.1 - v.1, w.2 - v.2), ?_, ?_⟩
      · unfold OMA.P81919.d1 at h
        simp only
        omega
      · ext <;> simp
    · rintro ⟨p, hp, rfl⟩
      unfold OMA.P81919.d1
      simp only
      omega
  rw [hset, Set.ncard_image_of_injective, Set.ncard_coe_finset, OMA.P81919.card_T]
  intro p q h
  simp only [Prod.mk.injEq] at h
  ext <;> omega
