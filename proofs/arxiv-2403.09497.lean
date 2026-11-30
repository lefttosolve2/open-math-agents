import OMAStatements.S_arxiv_2403_09497
import Mathlib

namespace OMA.P_arxiv_2403_09497

theorem hockey (s j : ℕ) : ∀ i, j ≤ i →
    ∑ k ∈ Finset.Icc j i, (s + (k - j)).choose s = (s + 1 + (i - j)).choose (s + 1) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hji ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have e1 : i + 1 - j = (i - j) + 1 := by omega
    have e2 : s + 1 + (i - j + 1) = (s + (i - j) + 1) + 1 := by omega
    have e3 : s + (i - j + 1) = s + (i - j) + 1 := by omega
    have e4 : s + 1 + (i - j) = s + (i - j) + 1 := by omega
    rw [e1, e2, e3, e4, Nat.choose_succ_succ (s + (i - j) + 1) s]
    ring

theorem fin_hockey {n : ℕ} (s : ℕ) (j i : Fin n) (h : j ≤ i) :
    ∑ k ∈ Finset.Icc j i, (s + ((k : ℕ) - j)).choose s =
      (s + 1 + ((i : ℕ) - j)).choose (s + 1) := by
  rw [← hockey s j i (Fin.le_iff_val_le_val.mp h), ← Fin.map_valEmbedding_Icc, Finset.sum_map]
  rfl

end OMA.P_arxiv_2403_09497

open OMA.S_arxiv_2403_09497 OMA.P_arxiv_2403_09497 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_09497.main := by
  intro n a t ht i
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction s generalizing i with
  | zero => simp [sigma]
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    show ∑ k ∈ Finset.Iic i, ((sigma n)^[s + 1] a) k = _
    rw [Finset.sum_congr rfl (fun k _ => ih k (by omega))]
    rw [Finset.sum_comm' (t' := Finset.Iic i) (s' := fun j => Finset.Icc j i)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.mul_sum, fin_hockey s j i (Finset.mem_Iic.mp hj)]
    · intro k j
      simp only [Finset.mem_Iic, Finset.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1⟩, h2.trans h1⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h2, h1⟩
