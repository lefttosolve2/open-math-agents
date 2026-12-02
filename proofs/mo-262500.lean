import OMAStatements.S_mo_262500
import Mathlib
namespace OMA.W274

lemma two_mul_choose (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

lemma choose_add_le (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x.choose 2 + y.choose 2 ≤ (x + y - 1).choose 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
  have e : a + 1 + (b + 1) - 1 = (a + b) + 1 := by omega
  rw [e]
  have h1 := two_mul_choose a
  have h2 := two_mul_choose b
  have h3 := two_mul_choose (a + b)
  nlinarith

lemma key {ι : Type*} (i : ι → ℕ) (hi : ∀ j, 1 ≤ i j) (s : Finset ι) (hs : s.Nonempty) :
    ∑ j ∈ s, (i j).choose 2 ≤ (∑ j ∈ s, i j - s.card + 1).choose 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    rcases s.eq_empty_or_nonempty with h | h
    · subst h
      have := hi a
      simp only [Finset.sum_empty, Finset.card_empty, add_zero]
      rw [Nat.sub_add_cancel this]
    · have hc : s.card ≤ ∑ j ∈ s, i j := by
        calc s.card = ∑ j ∈ s, 1 := by simp
          _ ≤ ∑ j ∈ s, i j := Finset.sum_le_sum (fun j _ => hi j)
      have := ih h
      have h2 := choose_add_le (i a) (∑ j ∈ s, i j - s.card + 1) (hi a) (by omega)
      have e : i a + (∑ j ∈ s, i j - s.card + 1) - 1 = i a + ∑ j ∈ s, i j - (s.card + 1) + 1 := by
        have := hi a
        omega
      rw [e] at h2
      omega

end OMA.W274

theorem OMA.solution : type_of% @OMA.S_mo_262500.main := by
  intro n q i hq hi hsum
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩
  have := OMA.W274.key i hi Finset.univ hne
  simpa [hsum] using this
