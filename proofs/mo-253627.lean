import OMAStatements.S_mo_253627
import Mathlib

-- Problem: submatrix with small sum in a Latin square (MathOverflow 253627)
-- Construction: let R be the m rows where column 0 holds the symbols 1..m; among the other
-- n - 1 columns take the m - 1 with the smallest sums over R (averaging), plus column 0.

namespace OMA.P253627

open scoped BigOperators

/-- Averaging: a k-subset of S whose sum is at most k / |S| times the total. -/
theorem avg_subset {ι : Type*} [DecidableEq ι] (t : ι → ℝ) :
    ∀ d : ℕ, ∀ S : Finset ι, ∀ k : ℕ, S.card = k + d →
      ∃ T ⊆ S, T.card = k ∧ (S.card : ℝ) * (∑ j ∈ T, t j) ≤ (k : ℝ) * (∑ j ∈ S, t j) := by
  intro d
  induction d with
  | zero =>
    intro S k hS
    refine ⟨S, subset_rfl, by simpa using hS, ?_⟩
    rw [hS]; simp
  | succ d ih =>
    intro S k hS
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S t hne
    have hcard : (S.erase x).card = k + d := by
      rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨T, hT, hTc, hTs⟩ := ih (S.erase x) k hcard
    refine ⟨T, hT.trans (Finset.erase_subset x S), hTc, ?_⟩
    have hsum : ∑ j ∈ S, t j = t x + ∑ j ∈ S.erase x, t j :=
      (Finset.add_sum_erase S t hx).symm
    have hTle : ∑ j ∈ T, t j ≤ (k : ℝ) * t x := by
      have := Finset.sum_le_card_nsmul T t (t x) (fun j hj => hmax j (Finset.mem_of_mem_erase (hT hj)))
      rw [nsmul_eq_mul, hTc] at this
      exact this
    rw [hcard] at hTs
    rw [hS, hsum]
    push_cast at hTs ⊢
    nlinarith

theorem sum_range_succ_id (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_fin_lt (n m : ℕ) (hm : m ≤ n) :
    ∑ s : Fin n, (if s.val < m then ((s.val : ℝ) + 1) else 0) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then ((k : ℝ) + 1) else 0) n,
    ← Finset.sum_filter]
  have : (Finset.range n).filter (fun k => k < m) = Finset.range m := by
    ext k; simp; omega
  rw [this, sum_range_succ_id]

theorem card_fin_lt (n m : ℕ) (hm : m ≤ n) :
    ∑ s : Fin n, (if s.val < m then (1 : ℕ) else 0) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then (1 : ℕ) else 0) n,
    ← Finset.sum_filter]
  have : (Finset.range n).filter (fun k => k < m) = Finset.range m := by
    ext k; simp; omega
  rw [this]; simp

end OMA.P253627

open OMA.P253627 in
theorem OMA.solution : type_of% @OMA.S_mo_253627.main := by
  intro n m hm1 hmn A hrow hcol
  have hn : 0 < n := by omega
  let c0 : Fin n := ⟨0, hn⟩
  let e : Fin n ≃ Fin n := Equiv.ofBijective (fun i => A i c0) (hcol c0)
  let R : Finset (Fin n) := Finset.univ.filter (fun i => (A i c0).val < m)
  have hRcard : R.card = m := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have := Equiv.sum_comp e (fun s : Fin n => if s.val < m then (1 : ℕ) else 0)
    simp only [e, Equiv.ofBijective_apply] at this
    rw [this, card_fin_lt n m hmn.le]
  have hRc0 : ∑ i ∈ R, (((A i c0).val : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    rw [Finset.sum_filter]
    have := Equiv.sum_comp e (fun s : Fin n => if s.val < m then ((s.val : ℝ) + 1) else 0)
    simp only [e, Equiv.ofBijective_apply] at this
    rw [this, sum_fin_lt n m hmn.le]
  have hrowsum : ∀ i, ∑ j, (((A i j).val : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    intro i
    have := Equiv.sum_comp (Equiv.ofBijective (A i) (hrow i)) (fun s : Fin n => ((s.val : ℝ) + 1))
    simp only [Equiv.ofBijective_apply] at this
    rw [this, Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) + 1)) n, sum_range_succ_id]
  let t : Fin n → ℝ := fun j => ∑ i ∈ R, (((A i j).val : ℝ) + 1)
  have htot : ∑ j, t j = (m : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
    simp only [t]
    rw [Finset.sum_comm]
    simp only [hrowsum, Finset.sum_const, hRcard, nsmul_eq_mul]
  let S : Finset (Fin n) := Finset.univ.erase c0
  have hScard : S.card = (m - 1) + (n - m) := by
    simp only [S, Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]
    omega
  have hSsum : ∑ j ∈ S, t j = (m : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / 2) - (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    have := Finset.add_sum_erase Finset.univ t (Finset.mem_univ c0)
    rw [← htot, ← this]
    simp only [t, S]
    rw [hRc0]; ring
  obtain ⟨T, hTS, hTc, hTs⟩ := avg_subset t (n - m) S (m - 1) hScard
  have hc0T : c0 ∉ T := fun h => by
    have := hTS h
    simp [S] at this
  refine ⟨R, insert c0 T, hRcard, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hc0T, hTc]; omega
  · rw [Finset.sum_comm, Finset.sum_insert hc0T]
    change t c0 + ∑ j ∈ T, t j ≤ _
    have ht0 : t c0 = (m : ℝ) * ((m : ℝ) + 1) / 2 := hRc0
    rw [ht0]
    have hSr : (S.card : ℝ) = (n : ℝ) - 1 := by
      rw [hScard]; push_cast [Nat.cast_sub hm1, Nat.cast_sub hmn.le]; ring
    have hm1r : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by push_cast [Nat.cast_sub hm1]; ring
    rw [hSr, hm1r, hSsum] at hTs
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
    have key : ∑ j ∈ T, t j ≤ ((m : ℝ) - 1) *
        ((m : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / 2) - (m : ℝ) * ((m : ℝ) + 1) / 2) / ((n : ℝ) - 1) := by
      rw [le_div_iff₀ hpos]; linarith
    have heq : (m : ℝ) ^ 2 * ((n : ℝ) + 1) / 2 - (m : ℝ) * ((n : ℝ) - (m : ℝ)) ^ 2 / (2 * ((n : ℝ) - 1))
        = (m : ℝ) * ((m : ℝ) + 1) / 2 + ((m : ℝ) - 1) *
        ((m : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / 2) - (m : ℝ) * ((m : ℝ) + 1) / 2) / ((n : ℝ) - 1) := by
      field_simp
      ring
    rw [heq]; linarith
