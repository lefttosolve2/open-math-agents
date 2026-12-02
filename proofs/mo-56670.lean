import OMAStatements.S_mo_56670
import Mathlib

-- Problem: the local complementation group of a simple graph (MathOverflow 56670)
-- Counterexample: g = two disjoint triangles on Fin 6. Local complementation never creates an
-- edge between the two blocks, and on such graphs the first block of word l H depends only on
-- the first block of H. The 3-cycle g → lc_0 g → lc_3 g → g is even but sends g and lc_3 g
-- (same first block) to graphs with different first blocks, so no word realizes it.

namespace OMA.P56670

open OMA.S_mo_56670

def B (x : Fin 6) : Prop := x.val < 3

instance : DecidablePred B := fun x => inferInstanceAs (Decidable (x.val < 3))

def g : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun x y => (B x ↔ B y)

def NoCross (H : SimpleGraph (Fin 6)) : Prop := ∀ x y, H.Adj x y → (B x ↔ B y)

def Agree (H₁ H₂ : SimpleGraph (Fin 6)) : Prop :=
  ∀ x y, B x → B y → (H₁.Adj x y ↔ H₂.Adj x y)

theorem lc_adj {v : ℕ} (u : Fin v) (G : SimpleGraph (Fin v)) (x y : Fin v) :
    (lc u G).Adj x y ↔ x ≠ y ∧ Xor (G.Adj x y) (G.Adj u x ∧ G.Adj u y) := by
  unfold lc
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · refine ⟨hne, ?_⟩
      rw [G.adj_comm x y, and_comm]
      exact h
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

theorem lc_noCross (u : Fin 6) (H : SimpleGraph (Fin 6)) (hH : NoCross H) :
    NoCross (lc u H) := by
  intro x y h
  rw [lc_adj] at h
  obtain ⟨_, h⟩ := h
  rcases h with ⟨h1, _⟩ | ⟨⟨h1, h2⟩, _⟩
  · exact hH x y h1
  · exact (hH u x h1).symm.trans (hH u y h2)

theorem lc_agree (u : Fin 6) (H₁ H₂ : SimpleGraph (Fin 6)) (h₁ : NoCross H₁) (h₂ : NoCross H₂)
    (h : Agree H₁ H₂) : Agree (lc u H₁) (lc u H₂) := by
  intro x y hx hy
  rw [lc_adj, lc_adj]
  have e1 := h x y hx hy
  have e2 : (H₁.Adj u x ∧ H₁.Adj u y) ↔ (H₂.Adj u x ∧ H₂.Adj u y) := by
    by_cases hu : B u
    · rw [h u x hu hx, h u y hu hy]
    · constructor
      · rintro ⟨a, _⟩
        exact absurd ((h₁ u x a).2 hx) hu
      · rintro ⟨a, _⟩
        exact absurd ((h₂ u x a).2 hx) hu
  unfold Xor
  rw [e1, e2]

theorem word_inv (l : List (Fin 6)) (H₁ H₂ : SimpleGraph (Fin 6)) (h₁ : NoCross H₁)
    (h₂ : NoCross H₂) (h : Agree H₁ H₂) :
    NoCross (word l H₁) ∧ NoCross (word l H₂) ∧ Agree (word l H₁) (word l H₂) := by
  induction l with
  | nil => exact ⟨h₁, h₂, h⟩
  | cons u l ih =>
    obtain ⟨a, b, c⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · exact lc_noCross u _ a
    · exact lc_noCross u _ b
    · exact lc_agree u _ _ a b c

theorem g_adj (x y : Fin 6) : g.Adj x y ↔ x ≠ y ∧ (B x ↔ B y) := by
  unfold g
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, h.symm⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

theorem g_noCross : NoCross g := fun x y h => ((g_adj x y).1 h).2

def X : Orbit g := ⟨g, [], rfl⟩
def Y : Orbit g := ⟨lc 0 g, [0], rfl⟩
def Z : Orbit g := ⟨lc 3 g, [3], rfl⟩

theorem adjX12 : g.Adj 1 2 := by rw [g_adj]; unfold B; decide
theorem adjX45 : g.Adj 4 5 := by rw [g_adj]; unfold B; decide
theorem nadjY12 : ¬ (lc 0 g).Adj 1 2 := by
  rw [lc_adj, g_adj, g_adj, g_adj]; unfold B Xor; decide
theorem adjZ12 : (lc 3 g).Adj 1 2 := by
  rw [lc_adj, g_adj, g_adj, g_adj]; unfold B Xor; decide
theorem nadjZ45 : ¬ (lc 3 g).Adj 4 5 := by
  rw [lc_adj, g_adj, g_adj, g_adj]; unfold B Xor; decide

theorem XY : X ≠ Y := by
  intro h
  have := congrArg (fun H : Orbit g => H.1.Adj 1 2) h
  simp only [X, Y] at this
  exact nadjY12 (this ▸ adjX12)

theorem YZ : Y ≠ Z := by
  intro h
  have := congrArg (fun H : Orbit g => H.1.Adj 1 2) h
  simp only [Y, Z] at this
  exact nadjY12 (this ▸ adjZ12)

theorem XZ : X ≠ Z := by
  intro h
  have := congrArg (fun H : Orbit g => H.1.Adj 4 5) h
  simp only [X, Z] at this
  exact nadjZ45 (this ▸ adjX45)

theorem agree_gZ : Agree g (lc 3 g) := by
  intro x y hx hy
  rw [lc_adj, g_adj, g_adj, g_adj]
  unfold B at hx hy
  unfold B Xor
  revert x y
  decide

end OMA.P56670

open Classical in
open OMA.S_mo_56670 OMA.P56670 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56670.main) := by
  intro hmain
  have hsign : Equiv.Perm.sign (Equiv.swap X Y * Equiv.swap Y Z) = 1 := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap XY, Equiv.Perm.sign_swap YZ]
    decide
  obtain ⟨l, hl⟩ := hmain 6 g _ hsign
  have hX := hl X
  have hZ := hl Z
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne XY XZ, Equiv.swap_apply_left] at hX
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right] at hZ
  have inv := (word_inv l g (lc 3 g) g_noCross (lc_noCross 3 g g_noCross) agree_gZ).2.2
  have e := inv 1 2 (by unfold B; decide) (by unfold B; decide)
  simp only [X, Y, Z] at hX hZ
  rw [hX, hZ] at e
  exact nadjY12 (e.2 adjX12)
