import OMAReductions.R_arxiv_2205_12017_R1
import Mathlib

-- Step: arxiv-2205.12017.R1.H1
-- Credit: @flash631

private lemma triple_partial_sums {G : Type} [AddCommGroup G] (x y z : G)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x + y ≠ 0) (hyz : y + z ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ ([x, y, z] : List G).length →
      (([x, y, z] : List G).take i).sum = (([x, y, z] : List G).take j).sum →
      i = 0 ∧ j = ([x, y, z] : List G).length := by
  intro i j hij hj hs
  simp only [List.length_cons, List.length_nil] at hj ⊢
  interval_cases j <;> interval_cases i
  · change (0 : G) = x + 0 at hs
    rw [add_zero] at hs
    exact absurd hs.symm hx
  · change (0 : G) = x + (y + 0) at hs
    rw [add_zero] at hs
    exact absurd hs.symm hxy
  · change x + 0 = x + (y + 0) at hs
    rw [add_zero, add_zero] at hs
    exact absurd (add_left_cancel (hs.symm.trans (add_zero x).symm)) hy
  · simp
  · change x + 0 = x + (y + (z + 0)) at hs
    rw [add_zero, add_zero] at hs
    exact absurd (add_left_cancel (hs.symm.trans (add_zero x).symm)) hyz
  · change x + (y + 0) = x + (y + (z + 0)) at hs
    rw [add_zero, add_zero] at hs
    have h1 : y = y + z := add_left_cancel hs
    exact absurd (add_left_cancel (h1.symm.trans (add_zero y).symm)) hz

theorem OMA.solution : OMA.R_arxiv_2205_12017_R1.H1 := by
  classical
  intro G _ _ A h0 hcard
  obtain ⟨a, b, c, hab, hac, hbc, hA⟩ := Finset.card_eq_three.mp hcard
  have ha : a ≠ 0 := fun h => h0 (by rw [hA, ← h]; simp)
  have hb : b ≠ 0 := fun h => h0 (by rw [hA, ← h]; simp)
  have hc : c ≠ 0 := fun h => h0 (by rw [hA, ← h]; simp)
  by_cases h1 : a + b = 0
  · have hac0 : a + c ≠ 0 := fun h => hbc (add_left_cancel (h1.trans h.symm))
    have hcb0 : c + b ≠ 0 := fun h => hac (add_right_cancel (h1.trans h.symm))
    refine ⟨[a, c, b], ?_, ?_, triple_partial_sums a c b ha hc hb hac0 hcb0⟩
    · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or, not_false_eq_true, and_true]
      exact ⟨⟨hac, hab⟩, hbc.symm⟩
    · ext w
      rw [hA]
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
  · by_cases h2 : b + c = 0
    · have hba0 : b + a ≠ 0 := fun h => h1 (by rw [add_comm]; exact h)
      have hac0 : a + c ≠ 0 := fun h => hab (add_right_cancel (h.trans h2.symm))
      refine ⟨[b, a, c], ?_, ?_, triple_partial_sums b a c hb ha hc hba0 hac0⟩
      · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, and_true]
        exact ⟨⟨hab.symm, hbc⟩, hac⟩
      · ext w
        rw [hA]
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
    · refine ⟨[a, b, c], ?_, ?_, triple_partial_sums a b c ha hb hc h1 h2⟩
      · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, and_true]
        exact ⟨⟨hab, hac⟩, hbc⟩
      · ext w
        rw [hA]
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
