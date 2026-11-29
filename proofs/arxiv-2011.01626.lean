import OMAStatements.S_arxiv_2011_01626
import Mathlib

-- Proposition 5.6 of arXiv:2011.01626. For a ≥ 1 every natural w satisfies
-- w * a^w * (a+1)^a ≤ a^(a+1) * (a+1)^w (the chord of the logarithm through a and a+1);
-- multiplying over all entries and cancelling gives part (i). Part (ii) is part (i) applied to
-- the remaining n - 1 entries.

namespace OMA.Proof_arxiv_2011_01626

open Finset

lemma up (a : ℕ) (k : ℕ) : (a + k) * a ^ k ≤ a * (a + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : a ^ k ≤ (a + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ a) k
    calc (a + (k + 1)) * a ^ (k + 1) = a * ((a + k) * a ^ k) + a * a ^ k := by ring
      _ ≤ a * (a * (a + 1) ^ k) + a * (a + 1) ^ k :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ h1)
      _ = a * (a + 1) ^ (k + 1) := by ring

lemma down (a : ℕ) (k : ℕ) : ∀ c : ℕ, c + k = a → c * (a + 1) ^ k ≤ a ^ (k + 1) := by
  induction k with
  | zero => intro c hc; simp at hc; simp [hc]
  | succ k ih =>
    intro c hc
    have h := ih (c + 1) (by omega)
    have h1 : a ^ (k + 1) ≤ (a + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ a) _
    have h2 : (c + 1) * (a + 1) ^ k * (a + 1) ≤ a ^ (k + 1) * (a + 1) :=
      Nat.mul_le_mul_right _ h
    have e1 : (c + 1) * (a + 1) ^ k * (a + 1) = c * (a + 1) ^ (k + 1) + (a + 1) ^ (k + 1) := by
      ring
    have e2 : a ^ (k + 1) * (a + 1) = a ^ (k + 1 + 1) + a ^ (k + 1) := by ring
    omega

lemma key (a : ℕ) (w : ℕ) : w * a ^ w * (a + 1) ^ a ≤ a ^ (a + 1) * (a + 1) ^ w := by
  rcases le_total a w with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    calc (a + k) * a ^ (a + k) * (a + 1) ^ a
        = ((a + k) * a ^ k) * (a ^ a * (a + 1) ^ a) := by ring
      _ ≤ (a * (a + 1) ^ k) * (a ^ a * (a + 1) ^ a) := Nat.mul_le_mul_right _ (up a k)
      _ = a ^ (a + 1) * (a + 1) ^ (a + k) := by ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    calc w * (w + k) ^ w * (w + k + 1) ^ (w + k)
        = (w * (w + k + 1) ^ k) * ((w + k) ^ w * (w + k + 1) ^ w) := by ring
      _ ≤ (w + k) ^ (k + 1) * ((w + k) ^ w * (w + k + 1) ^ w) :=
          Nat.mul_le_mul_right _ (down (w + k) k w rfl)
      _ = (w + k) ^ (w + k + 1) * (w + k + 1) ^ w := by ring

lemma partI {ι : Type*} (s : Finset ι) (w : ι → ℕ) (a t : ℕ) (ht : t ≤ s.card)
    (hw : ∑ i ∈ s, w i = a * s.card + t) :
    ∏ i ∈ s, w i ≤ a ^ (s.card - t) * (a + 1) ^ t := by
  have pos : ∀ (a t : ℕ), 0 < a → t ≤ s.card → ∑ i ∈ s, w i = a * s.card + t →
      ∏ i ∈ s, w i ≤ a ^ (s.card - t) * (a + 1) ^ t := by
    intro a t ha ht hw
    have h := Finset.prod_le_prod' (s := s) (fun i _ => key a (w i))
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_const, smul_eq_mul, hw] at h
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ht
    have hm' : s.card - t = m := by omega
    rw [hm']
    rw [hm] at h
    have hc : 0 < a ^ (a * (t + m) + t) * (a + 1) ^ ((t + m) * a) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hc
    calc (∏ i ∈ s, w i) * (a ^ (a * (t + m) + t) * (a + 1) ^ ((t + m) * a))
        = (∏ i ∈ s, w i) * a ^ (a * (t + m) + t) * (a + 1) ^ ((t + m) * a) := by ring
      _ ≤ a ^ ((t + m) * (a + 1)) * (a + 1) ^ (a * (t + m) + t) := h
      _ = a ^ m * (a + 1) ^ t * (a ^ (a * (t + m) + t) * (a + 1) ^ ((t + m) * a)) := by ring
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.lt_or_ge t s.card with h | h
    · have : ∃ i ∈ s, w i = 0 := by
        by_contra hcon
        push Not at hcon
        have := Finset.card_nsmul_le_sum s w 1 (fun i hi => Nat.one_le_iff_ne_zero.mpr (hcon i hi))
        simp at this
        have h2 : s.sum w = 0 * s.card + t := hw
        omega
      obtain ⟨i, hi, h0⟩ := this
      rw [Finset.prod_eq_zero hi h0]
      exact Nat.zero_le _
    · have := pos 1 0 one_pos (Nat.zero_le _) (by omega)
      simpa [Nat.sub_eq_zero_of_le h] using this
  · exact pos a t ha ht hw

theorem main_proof (a n t : ℕ) (ht : t ≤ n) (w : Fin n → ℕ) (hw : ∑ i, w i = a * n + t) :
    (∏ i, w i ≤ a ^ (n - t) * (a + 1) ^ t) ∧
    (t + 2 ≤ n → ∀ i, w i + 1 = a →
      ∏ j, w j ≤ (a - 1) * a ^ (n - t - 2) * (a + 1) ^ (t + 1)) := by
  constructor
  · have := partI Finset.univ w a t (by simpa using ht) (by simpa using hw)
    simpa using this
  · intro htn i hi
    have hcard : (Finset.univ.erase i).card = n - 1 := by simp
    have hsum : w i + ∑ j ∈ Finset.univ.erase i, w j = a * n + t := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]; exact hw
    have hn : a * n = a * (n - 1) + a := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [Nat.mul_succ]
    have h := partI (Finset.univ.erase i) w a (t + 1) (by rw [hcard]; omega)
      (by rw [hcard]; omega)
    rw [hcard] at h
    have e : n - 1 - (t + 1) = n - t - 2 := by omega
    rw [e] at h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hwi : w i = a - 1 := by omega
    rw [hwi, mul_assoc]
    exact Nat.mul_le_mul_left _ h

end OMA.Proof_arxiv_2011_01626

open OMA.Proof_arxiv_2011_01626 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_01626.main := main_proof
