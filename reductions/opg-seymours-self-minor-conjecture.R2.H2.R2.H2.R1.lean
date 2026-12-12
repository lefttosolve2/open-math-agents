import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R2

/-!
A counterexample has an infinite bad sequence of rooted pieces in each bridge-ray
partition. An eventual shift otherwise gives a proper minor by interval contraction.
-/
-- Credit: @magnusbjorklof

namespace OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R1

open OMA.S_opg_seymours_self_minor_conjecture

private theorem shift_or_bad (R : ℕ → ℕ → Prop) (refl : ∀ i, R i i) :
    (∃ b : ℕ → ℕ, StrictMono b ∧ ∀ m n, m < n → ¬ R (b m) (b n)) ∨
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, R i (f i)) ∧ ∃ k, f k + 1 < f (k+1) := by
  classical
  by_cases pers : ∃ K : ℕ, ∀ i ≥ K, ∀ N, ∃ j ≥ N, R i j
  · right
    obtain ⟨K,tail⟩ := pers
    let next (i N : ℕ) := if h : K ≤ i then (tail i h N).choose else i
    have n_ge (i N : ℕ) (h : K ≤ i) : N ≤ next i N := by
      simpa [next,h] using (tail i h N).choose_spec.1
    have n_good (i N : ℕ) : R i (next i N) := by
      by_cases h : K ≤ i
      · simpa [next,h] using (tail i h N).choose_spec.2
      · simp [next,h,refl]
    let f : ℕ → ℕ := Nat.rec 0 (fun i prev => next (i+1) (prev+2))
    have fs (i : ℕ) : f (i+1) = next (i+1) (f i+2) := rfl
    have fixed (i : ℕ) (before : i < K) : f i = i := by
      cases i with
      | zero => rfl
      | succ i => rw [fs]; simp [next,show ¬ K ≤ i+1 by omega]
    refine ⟨f,strictMono_nat_of_lt_succ (fun i => ?_),?_,K,?_⟩
    · rw [fs]
      by_cases h : K ≤ i+1
      · have := n_ge (i+1) (f i+2) h; omega
      · rw [fixed i (by omega)]; simp [next,h,refl]
    · intro i
      cases i with
      | zero => exact refl 0
      | succ i => exact n_good _ _
    · rw [fs]
      have := n_ge (K+1) (f K+2) (by omega)
      omega
  · left
    push_neg at pers
    choose g ge cut bad using pers
    let pos : ℕ → ℕ := Nat.rec 0 (fun _ m => max (g m + 1) (cut m))
    have step (i : ℕ) : pos (i+1) = max (g (pos i)+1) (cut (pos i)) := rfl
    have grow (i : ℕ) : g (pos i) < pos (i+1) := by rw [step]; omega
    have mono : StrictMono pos := strictMono_nat_of_lt_succ fun i => (ge _).trans_lt (grow i)
    refine ⟨fun i => g (pos i),strictMono_nat_of_lt_succ (fun i => (grow i).trans_le (ge _)),?_⟩
    intro m n mn
    have h := mono.monotone (show m+1 ≤ n by omega)
    have hcut : cut (pos m) ≤ pos (m+1) := by rw [step]; exact le_max_right _ _
    exact bad (pos m) _ (hcut.trans (h.trans (ge _)))

def H1 : Prop := ∀ (V : Type) (G : SimpleGraph V), ∀ (lev : V → ℕ) (r : ℕ ↪ V), (∀ i, lev (r i) = i) →
    (∀ i, G.Adj (r i) (r (i+1))) →
    (∀ x y, G.Adj x y → lev x ≠ lev y →
      ∃ i, (x = r i ∧ y = r (i+1)) ∨ (y = r i ∧ x = r (i+1))) →
    ∀ f : ℕ → ℕ, StrictMono f → (∃ i, f i+1 < f (i+1)) →
    (∀ i, ∃ M : V → Set V, r (f i) ∈ M (r i) ∧
      (∀ x, lev x = i → ∀ y ∈ M x, lev y = (f i)) ∧
      (∀ x, lev x = i → (G.induce (M x)).Connected) ∧
      (∀ x y, lev x = i → lev y = i → x ≠ y → Disjoint (M x) (M y)) ∧
      ∀ x y, lev x = i → lev y = i → G.Adj x y → ∃ u ∈ M x, ∃ v ∈ M y, G.Adj u v) →
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    G.Connected → (∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) →
    (∀ (F : Finset V) (k : ℕ),
      {C : (G.induce ((F : Set V)ᶜ)).ConnectedComponent |
        Nonempty (Fin (k+1) ≃ C.supp)}.Finite) →
    (¬ ∃ (k : ℕ) (p : ℕ × Fin (k+1) ↪ V) (F : Finset V),
      (∀ n a, G.Adj (p (n,a)) (p (n+1,a))) ∧
      (∀ i j a d, G.Adj (p (i,a)) (p (j,d)) → j ≤ i+1) ∧
      (∀ i a y, y ∉ Set.range p → G.Adj (p (i+1,a)) y → y ∈ F)) →
    (∀ (lev : V → ℕ) (r : ℕ ↪ V), (∀ i, lev (r i) = i) →
    (∀ i, G.Adj (r i) (r (i+1))) →
    (∀ x y, G.Adj x y → lev x ≠ lev y →
      ∃ i, (x = r i ∧ y = r (i+1)) ∨ (y = r i ∧ x = r (i+1))) →
      ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ m n, m < n → ¬ ∃ M : V → Set V, r (b n) ∈ M (r (b m)) ∧
      (∀ x, lev x = (b m) → ∀ y ∈ M x, lev y = (b n)) ∧
      (∀ x, lev x = (b m) → (G.induce (M x)).Connected) ∧
      (∀ x y, lev x = (b m) → lev y = (b m) → x ≠ y → Disjoint (M x) (M y)) ∧
      ∀ x y, lev x = (b m) → lev y = (b m) → G.Adj x y → ∃ u ∈ M x, ∃ v ∈ M y, G.Adj u v) →
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2.H2 := by
  intro assemble rest V _ _ G conn hasRay pieces strip
  classical
  by_contra no
  apply no
  apply rest V G conn hasRay pieces strip
  intro lev r level ray cross
  let R (i j : ℕ) : Prop := ∃ M : V → Set V, r j ∈ M (r i) ∧
      (∀ x, lev x = i → ∀ y ∈ M x, lev y = j) ∧
      (∀ x, lev x = i → (G.induce (M x)).Connected) ∧
      (∀ x y, lev x = i → lev y = i → x ≠ y → Disjoint (M x) (M y)) ∧
      ∀ x y, lev x = i → lev y = i → G.Adj x y → ∃ u ∈ M x, ∃ v ∈ M y, G.Adj u v
  have refl (i : ℕ) : R i i := by
    refine ⟨fun x => {x},rfl,?_,?_,?_,?_⟩
    · intro x hx y hy; exact (Set.mem_singleton_iff.mp hy) ▸ hx
    · intro x _; exact SimpleGraph.Connected.of_subsingleton
    · intro x y _ _ ne; exact Set.disjoint_singleton.mpr ne
    · intro x y _ _ edge; exact ⟨x,rfl,y,rfl,edge⟩
  rcases shift_or_bad R refl with obstruction | ⟨f,mono,fits,gap⟩
  · exact obstruction
  · exact (no (assemble V G lev r level ray cross f mono gap fits)).elim

end OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R1
