import OMAStatements.S_arxiv_2012_01516
import Mathlib

/-!
Collapsing a floor point `y` of a monotone `f` agrees with collapsing `y` with coordinate `i` raised
to `1`, which lies above `y`. The map `η` is monotone because `f ≤ g` pointwise, and `h` determines
`(f, g)` as its restrictions to the floor and ceiling in the last direction.
-/

open OMA.S_arxiv_2012_01516

private lemma up {n : ℕ} (i : Fin (n + 1)) (f : (Fin (n + 1) → Bool) → Bool) (hf : Monotone f)
    (y : Fin (n + 1) → Bool) (hy : f y = true) : f (Function.update y i true) = true := by
  have : y ≤ Function.update y i true := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  have := hf this
  rw [hy] at this
  revert this; cases f (Function.update y i true) <;> simp

private lemma item1 (n : ℕ) (i : Fin (n + 1)) (f g : (Fin (n + 1) → Bool) → Bool) (hg : Monotone g)
    (hfg : truthSet f ⊆ truthSet g) :
    col i (truthSet f ∩ floor i) ⊆ col i (truthSet g ∩ ceiling i) := by
  rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
  refine ⟨Function.update y i true, ⟨up i g hg y (hfg hy), by simp [ceiling]⟩, ?_⟩
  simp [Fin.removeNth_update]

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01516.main := by
  refine ⟨fun n i f hf => item1 n i f f hf subset_rfl, fun n i f g _ _ hfg => ⟨?_, ?_⟩,
    fun n i f g _ hg hfg => item1 n i f g hg hfg, fun n f g hf hg hfg => ?_, fun n h hh => ?_⟩
  · rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩; exact ⟨y, ⟨hfg hy, hy'⟩, rfl⟩
  · rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩; exact ⟨y, ⟨hfg hy, hy'⟩, rfl⟩
  · intro y z hyz
    have hi : Fin.init y ≤ Fin.init z := fun j => hyz _
    have hl := hyz (Fin.last n)
    unfold eta
    cases hy : y (Fin.last n) <;> cases hz : z (Fin.last n) <;> rw [hy, hz] at hl
    · simpa using hf hi
    · simp only [Bool.false_eq_true, if_false, if_true]
      have h1 := hf hi
      cases hfy : f (Fin.init y)
      · simp
      · have : f (Fin.init z) = true := by
          rw [hfy] at h1; revert h1; cases f (Fin.init z) <;> simp
        have := hfg this
        simp only [truthSet, Set.mem_setOf_eq] at this
        simp [this]
    · exact absurd hl (by simp)
    · simpa using hg hi
  · refine ⟨(fun x => h (Fin.snoc x false), fun x => h (Fin.snoc x true)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x x' hx; apply hh; intro j
      exact Fin.lastCases (by simp) (fun k => by simpa using hx k) j
    · intro x x' hx; apply hh; intro j
      exact Fin.lastCases (by simp) (fun k => by simpa using hx k) j
    · intro x hx
      simp only [truthSet, Set.mem_setOf_eq] at hx ⊢
      have : (Fin.snoc x false : Fin (n + 1) → Bool) ≤ Fin.snoc x true := by
        intro j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
      have := hh this
      rw [hx] at this; revert this; cases h (Fin.snoc x true) <;> simp
    · funext y
      unfold eta
      conv_rhs => rw [← Fin.snoc_init_self y]
      cases y (Fin.last n) <;> simp
    · rintro ⟨p1, p2⟩ ⟨_, _, _, he⟩
      subst he
      ext x <;> simp [eta]
