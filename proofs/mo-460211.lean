import OMAStatements.S_mo_460211
import Mathlib

theorem pick24 (r : Fin 10 → ℕ) (a b c : Fin 10) :
    ∃ j, (j = a ∨ j = b ∨ j = c) ∧ r a + r b + r c ≤ 3 * r j := by
  by_cases h1 : r b ≤ r a ∧ r c ≤ r a
  · exact ⟨a, Or.inl rfl, by omega⟩
  · by_cases h2 : r c ≤ r b
    · exact ⟨b, Or.inr (Or.inl rfl), by omega⟩
    · exact ⟨c, Or.inr (Or.inr rfl), by omega⟩

theorem sum10_24 (r : Fin 10 → ℕ) :
    ∑ i, r i = r 0 + r 1 + r 2 + r 3 + r 4 + r 5 + r 6 + r 7 + r 8 + r 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [add_assoc, add_zero]
  rfl

theorem four24 (r : Fin 10 → ℕ) (j1 j2 j3 : Fin 10) (a1 : j1.val ≤ 2)
    (a2 : 3 ≤ j2.val ∧ j2.val ≤ 5) (a3 : 6 ≤ j3.val ∧ j3.val ≤ 8) :
    ({j1, j2, j3, 9} : Finset (Fin 10)).card = 4 ∧
      ∑ i ∈ ({j1, j2, j3, 9} : Finset (Fin 10)), r i = r j1 + r j2 + r j3 + r 9 := by
  have n12 : j1 ≠ j2 := fun h => by rw [h] at a1; omega
  have n13 : j1 ≠ j3 := fun h => by rw [h] at a1; omega
  have n23 : j2 ≠ j3 := fun h => by rw [h] at a2; omega
  have n19 : j1 ≠ 9 := fun h => by rw [h] at a1; simp at a1
  have n29 : j2 ≠ 9 := fun h => by rw [h] at a2; simp at a2
  have n39 : j3 ≠ 9 := fun h => by rw [h] at a3; simp at a3
  constructor
  · rw [Finset.card_insert_of_notMem (by simp [n12, n13, n19]),
      Finset.card_insert_of_notMem (by simp [n23, n29]),
      Finset.card_insert_of_notMem (by simp [n39])]
    simp
  · rw [Finset.sum_insert (by simp [n12, n13, n19]), Finset.sum_insert (by simp [n23, n29]),
      Finset.sum_insert (by simp [n39])]
    simp [add_assoc]

theorem mono24 (r b : Fin 10 → ℕ) (hb : Monotone b) : ∃ S : Finset (Fin 10), S.card = 4 ∧
    ∑ i, r i ≤ 3 * ∑ i ∈ S, r i ∧ ∑ i, b i ≤ 3 * ∑ i ∈ S, b i := by
  have m : ∀ i j : Fin 10, i ≤ j → b i ≤ b j := fun i j h => hb h
  have h01 := m 0 1 (by decide)
  have h12 := m 1 2 (by decide)
  have h23 := m 2 3 (by decide)
  have h34 := m 3 4 (by decide)
  have h45 := m 4 5 (by decide)
  have h56 := m 5 6 (by decide)
  have h67 := m 6 7 (by decide)
  have h78 := m 7 8 (by decide)
  have h89 := m 8 9 (by decide)
  obtain ⟨j1, hj1, e1⟩ := pick24 r 0 1 2
  obtain ⟨j2, hj2, e2⟩ := pick24 r 3 4 5
  obtain ⟨j3, hj3, e3⟩ := pick24 r 6 7 8
  have a1 : j1.val ≤ 2 ∧ b 0 ≤ b j1 := by
    rcases hj1 with rfl | rfl | rfl <;> refine ⟨by decide, by omega⟩
  have a2 : (3 ≤ j2.val ∧ j2.val ≤ 5) ∧ b 3 ≤ b j2 := by
    rcases hj2 with rfl | rfl | rfl <;> refine ⟨by decide, by omega⟩
  have a3 : (6 ≤ j3.val ∧ j3.val ≤ 8) ∧ b 6 ≤ b j3 := by
    rcases hj3 with rfl | rfl | rfl <;> refine ⟨by decide, by omega⟩
  obtain ⟨c1, s1⟩ := four24 r j1 j2 j3 a1.1 a2.1 a3.1
  obtain ⟨_, s2⟩ := four24 b j1 j2 j3 a1.1 a2.1 a3.1
  refine ⟨_, c1, ?_, ?_⟩
  · rw [s1, sum10_24]; omega
  · rw [s2, sum10_24]; omega

theorem OMA.solution : type_of% @OMA.S_mo_460211.main := by
  intro red blue
  let σ := Tuple.sort blue
  obtain ⟨S, hS, h1, h2⟩ := mono24 (red ∘ σ) (blue ∘ σ) (Tuple.monotone_sort blue)
  refine ⟨S.map σ.toEmbedding, by simp [hS], ?_, ?_⟩
  · rw [Finset.sum_map]
    have := Equiv.sum_comp σ red
    simp only [Function.comp] at h1 this
    simpa [this] using h1
  · rw [Finset.sum_map]
    have := Equiv.sum_comp σ blue
    simp only [Function.comp] at h2 this
    simpa [this] using h2
