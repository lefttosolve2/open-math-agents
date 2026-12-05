import OMAStatements.S_oeis_a086140

open OMA.S_oeis_a086140 Finset

private lemma mod6 {q : ℕ} (hq : q.Prime) (h : 3 < q) : q % 6 = 1 ∨ q % 6 = 5 := by
  by_contra!
  have : 2 ∣ q ∨ 3 ∣ q := by omega
  rcases this with d | d <;> have := hq.eq_one_or_self_of_dvd _ d <;> omega

private lemma card3 {p a c : ℕ} (h1 : p < a) (h2 : a < p + 6) (h3 : p + 6 < c) (h4 : c < p + 12)
    (U : ∀ q, p < q → q < p + 12 → q.Prime → q = a ∨ q = p + 6 ∨ q = c) :
    ((Ioo p (p + 12)).filter Nat.Prime).card = 3 ↔ a.Prime ∧ (p + 6).Prime ∧ c.Prime := by
  have E : (Ioo p (p + 12)).filter Nat.Prime = ({a, p + 6, c} : Finset ℕ).filter Nat.Prime := by
    ext q; simp only [mem_filter, mem_Ioo, mem_insert, mem_singleton]
    exact ⟨fun ⟨⟨l, r⟩, hq⟩ => ⟨U q l r hq, hq⟩, by rintro ⟨rfl | rfl | rfl, hq⟩ <;> exact ⟨by omega, hq⟩⟩
  have C : ({a, p + 6, c} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
  rw [E, ← C, card_filter_eq_iff]
  simp

theorem OMA.solution : type_of% @OMA.S_oeis_a086140.main := by
  ext p; simp only [a086140, a022006, a022007, Set.mem_union, Set.mem_ofPred]
  by_cases s : p ≤ 3
  · interval_cases p <;> decide
  by_cases hp : p.Prime
  · rcases mod6 hp (by omega) with hr | hr
    · rw [card3 (a := p + 4) (c := p + 10) (by omega) (by omega) (by omega) (by omega)
        fun q l r hq => by have := mod6 hq (by omega); omega]
      have : ¬ (p + 2).Prime := fun h => by have := mod6 h (by omega); omega
      tauto
    · rw [card3 (a := p + 2) (c := p + 8) (by omega) (by omega) (by omega) (by omega)
        fun q l r hq => by have := mod6 hq (by omega); omega]
      have : ¬ (p + 4).Prime := fun h => by have := mod6 h (by omega); omega
      tauto
  · tauto
