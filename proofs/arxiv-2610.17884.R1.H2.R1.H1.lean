import OMAReductions.R_arxiv_2610_17884_R1_H2_R1

/-!
# Conditional hitting with adaptive witnesses

Credit: @tyagishubham177

Inspect a witness one unexposed element at a time. A negative answer
reduces the number of trials remaining in the current round. A positive
answer uses up one round. The witness may change between rounds.
-/

open Finset

namespace StableWitness

private lemma nonneg (p : ℝ) (hp : 0 ≤ p) (hle : p ≤ 1) (k : ℕ) :
    0 ≤ 1 - (1-p)^k := by
  have bound : (1-p)^k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hle)).trans (by linarith)
  exact sub_nonneg.mpr bound

private lemma oneRound {m : ℕ} (p b : ℝ) (hp : 0 ≤ p) (hle : p ≤ 1) (hb : 0 ≤ b)
    (w : Finset (Fin m) → Finset (Fin m) → ℝ)
    (law : ∀ (S T : Finset (Fin m)) (x : Fin m), x ∉ S → x ∉ T →
      w S T = p * w (insert x S) T + (1-p) * w S (insert x T))
    (S E : Finset (Fin m)) (disj : Disjoint E S)
    (miss : ∀ T : Finset (Fin m), E ⊆ T → w S T = 0)
    (hit : ∀ x ∈ E, ∀ T, w (insert x S) T ≤ b)
    (k : ℕ) (T : Finset (Fin m)) (size : (E \ T).card ≤ k) :
    w S T ≤ (1 - (1-p)^k)*b := by
  induction k generalizing T with
  | zero =>
    have empty : E \ T = ∅ := card_eq_zero.mp (by omega)
    rw [miss T (sdiff_eq_empty_iff_subset.mp empty)]
    simp
  | succ k ih =>
    by_cases sub : E ⊆ T
    · rw [miss T sub]
      exact mul_nonneg (nonneg p hp hle _) hb
    obtain ⟨x, hx⟩ := sdiff_nonempty.mpr sub
    obtain ⟨he, ht⟩ := mem_sdiff.mp hx
    have hs : x ∉ S := disjoint_left.mp disj he
    have diff : E \ insert x T = (E \ T).erase x := by
      ext y
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    have small : (E \ insert x T).card ≤ k := by
      rw [diff]
      have eraseCount := card_erase_add_one hx
      omega
    rw [law S T x hs ht, pow_succ]
    have pos := mul_le_mul_of_nonneg_left (hit x he T) hp
    have neg := mul_le_mul_of_nonneg_left (ih (insert x T) small) (sub_nonneg.mpr hle)
    linarith only [pos, neg]

end StableWitness

theorem OMA.solution : OMA.R_arxiv_2610_17884_R1_H2_R1.H1 := by
  intro m k r p hp hle w x cert
  obtain ⟨bounds, law, witness⟩ := cert
  have rounds : ∀ j : ℕ, ∀ S T : Finset (Fin m), S.card + j ≤ r + 1 →
      w S T ≤ (1 - (1-p)^k)^j := by
    intro j
    induction j with
    | zero =>
      intro S T _
      rw [pow_zero]
      exact (bounds S T).2
    | succ j ih =>
      intro S T h
      obtain ⟨E, size, disj, miss⟩ := witness S (by omega)
      have hit : ∀ y ∈ E, ∀ U, w (insert y S) U ≤ (1 - (1-p)^k)^j := by
        intro y hy U
        apply ih
        rw [card_insert_of_notMem (disjoint_left.mp disj hy)]
        omega
      rw [pow_succ']
      exact StableWitness.oneRound p _ hp hle
        (pow_nonneg (StableWitness.nonneg p hp hle k) j)
        w law S E disj miss hit k T (le_trans (card_le_card Finset.sdiff_subset) size)
  apply rounds
  rw [card_singleton]
  omega
