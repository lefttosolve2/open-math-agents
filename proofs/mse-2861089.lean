import OMAStatements.S_mse_2861089

/-!
# mse-2861089: the Erdős–Szekeres bound `R(a+1, b+1) ≤ C(a+b, a)`

Induction on `a + b`. If `a = 0` or `b = 0`, a single vertex suffices. Otherwise pick `x ∈ s` and split
`s \ {x}` into the vertices joined to `x` by `true` (`R`) and by `false` (`B`). Since
`|R| + |B| = |s| - 1` and `C(a+b, a) = C(a+b-1, a-1) + C(a+b-1, a)`, either
`|R| ≥ C((a-1)+b, a-1)` or `|B| ≥ C(a+(b-1), a)`. Apply induction there; a `true`-clique of size `a`
in `R` (or a `false`-clique of size `b` in `B`) extends by `x`. The second part is the case `a = b = n`,
using `C(2n, n) ≤ 2^{2n} = 4ⁿ`.
-/

-- Problem: Math.SE 2861089 (the Erdős–Szekeres Ramsey bound)
-- Credit: @SulkBash

open OMA.S_mse_2861089 Finset

namespace MSE2861089

variable {V : Type} [DecidableEq V]

lemma mono_insert (colour : V → V → Bool) (hsym : ∀ x y, colour x y = colour y x) (c : Bool)
    (x : V) (t : Finset V) (ht : monochromatic colour c t) (hx : ∀ y ∈ t, colour x y = c) :
    monochromatic colour c (insert x t) := by
  intro u hu v hv huv
  rw [mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact absurd rfl huv
  · exact hx v hv
  · rw [hsym]; exact hx u hu
  · exact ht u hu v hv huv

lemma mono_single (colour : V → V → Bool) (c : Bool) (x : V) :
    monochromatic colour c {x} := by
  intro u hu v hv huv
  rw [mem_singleton] at hu hv
  exact absurd (hu.trans hv.symm) huv

lemma ramsey (colour : V → V → Bool) (hsym : ∀ x y, colour x y = colour y x) :
    ∀ n a b : ℕ, a + b = n → ∀ s : Finset V, (a + b).choose a ≤ s.card →
      (∃ t ⊆ s, a + 1 ≤ t.card ∧ monochromatic colour true t) ∨
      (∃ t ⊆ s, b + 1 ≤ t.card ∧ monochromatic colour false t) := by
  intro n
  induction n with
  | zero =>
    intro a b hab s hs
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp only [Nat.choose_self] at hs
    obtain ⟨x, hx⟩ := (card_pos (s := s)).mp (by omega)
    exact Or.inl ⟨{x}, singleton_subset_iff.mpr hx, by simp, mono_single colour true x⟩
  | succ n ih =>
    intro a b hab s hs
    have hpos : 0 < s.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hs
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      exact Or.inl ⟨{x}, singleton_subset_iff.mpr hx, by simp, mono_single colour true x⟩
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      exact Or.inr ⟨{x}, singleton_subset_iff.mpr hx, by simp, mono_single colour false x⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    set R := (s.erase x).filter (fun y => colour x y = true) with hR
    set B := (s.erase x).filter (fun y => ¬ colour x y = true) with hB
    have hRB : R.card + B.card = s.card - 1 := by
      rw [hR, hB, card_filter_add_card_filter_not, card_erase_of_mem hx]
    have hchoose : (a' + 1 + (b' + 1)).choose (a' + 1) =
        (a' + (b' + 1)).choose a' + (a' + (b' + 1)).choose (a' + 1) := by
      rw [show a' + 1 + (b' + 1) = a' + (b' + 1) + 1 by ring, Nat.choose_succ_succ]
    rw [hchoose] at hs
    by_cases hRc : (a' + (b' + 1)).choose a' ≤ R.card
    · rcases ih a' (b' + 1) (by omega) R hRc with ⟨t, htR, htc, htm⟩ | ⟨t, htR, htc, htm⟩
      · have hxt : x ∉ t := fun h => by
          have := htR h
          simp [hR] at this
        refine Or.inl ⟨insert x t, ?_, ?_, ?_⟩
        · intro y hy
          rw [mem_insert] at hy
          rcases hy with rfl | hy
          · exact hx
          · exact mem_of_mem_erase (mem_of_mem_filter _ (htR hy))
        · rw [card_insert_of_notMem hxt]; omega
        · apply mono_insert colour hsym true x t htm
          intro y hy
          exact (mem_filter.mp (htR hy)).2
      · exact Or.inr ⟨t, fun y hy => mem_of_mem_erase (mem_of_mem_filter _ (htR hy)), htc, htm⟩
    · have hBc : (a' + 1 + b').choose (a' + 1) ≤ B.card := by
        rw [show a' + 1 + b' = a' + (b' + 1) by ring]
        omega
      rcases ih (a' + 1) b' (by omega) B hBc with ⟨t, htB, htc, htm⟩ | ⟨t, htB, htc, htm⟩
      · exact Or.inl ⟨t, fun y hy => mem_of_mem_erase (mem_of_mem_filter _ (htB hy)), htc, htm⟩
      · have hxt : x ∉ t := fun h => by
          have := htB h
          simp [hB] at this
        refine Or.inr ⟨insert x t, ?_, ?_, ?_⟩
        · intro y hy
          rw [mem_insert] at hy
          rcases hy with rfl | hy
          · exact hx
          · exact mem_of_mem_erase (mem_of_mem_filter _ (htB hy))
        · rw [card_insert_of_notMem hxt]; omega
        · apply mono_insert colour hsym false x t htm
          intro y hy
          have := (mem_filter.mp (htB hy)).2
          simpa using this

end MSE2861089

open MSE2861089 in
theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ colour hsym
  have part1 := fun a b => ramsey colour hsym (a + b) a b rfl
  refine ⟨part1, fun n s hs => ?_⟩
  have hc : (n + n).choose n ≤ s.card := by
    calc (n + n).choose n ≤ 2 ^ (n + n) := Nat.choose_le_two_pow _ _
      _ = 4 ^ n := by rw [← two_mul, pow_mul]; norm_num
      _ ≤ s.card := hs
  rcases part1 n n s hc with ⟨t, hts, htc, htm⟩ | ⟨t, hts, htc, htm⟩
  · exact ⟨true, t, hts, htc, htm⟩
  · exact ⟨false, t, hts, htc, htm⟩
