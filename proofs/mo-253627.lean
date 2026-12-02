import OMAStatements.S_mo_253627
import Mathlib

namespace OMA.Aux253627

open scoped BigOperators

lemma avg {ι : Type} [DecidableEq ι] (S : Finset ι) (r : ι → ℝ) :
    ∀ d k : ℕ, k + d = S.card →
      ∃ R ⊆ S, R.card = k ∧ (S.card : ℝ) * ∑ i ∈ R, r i ≤ (k : ℝ) * ∑ i ∈ S, r i := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hkS : k = S.card := by omega
    refine ⟨S, Finset.Subset.refl S, hkS.symm, ?_⟩
    rw [hkS]
  | succ d ih =>
    intro k hk
    obtain ⟨R, hRS, hRc, hR⟩ := ih (k + 1) (by omega)
    have hne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxR, hmax⟩ := Finset.exists_max_image R r hne
    have hcard : (R.erase x).card = k := by
      have h := Finset.card_erase_of_mem hxR
      omega
    refine ⟨R.erase x, (Finset.erase_subset x R).trans hRS, hcard, ?_⟩
    rw [Finset.sum_erase_eq_sub hxR]
    have h2 : ∑ i ∈ R, r i ≤ ((k : ℝ) + 1) * r x := by
      have h := Finset.sum_le_card_nsmul R r (r x) hmax
      rw [hRc, nsmul_eq_mul] at h
      push_cast at h
      exact h
    have hN : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hK : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    push_cast at hR
    have h3 : ((k : ℝ) + 1) *
        ((S.card : ℝ) * (∑ i ∈ R, r i - r x) - (k : ℝ) * ∑ i ∈ S, r i) ≤ 0 := by
      nlinarith [mul_nonneg hN (sub_nonneg.mpr h2), mul_nonneg hK (sub_nonneg.mpr hR)]
    by_contra hcon
    push_neg at hcon
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h4 := mul_pos hpos (sub_pos.mpr hcon)
    linarith

lemma sum_range_succ_id (k : ℕ) :
    ∑ i ∈ Finset.range k, ((i : ℝ) + 1) = (k : ℝ) * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_fin_all (n : ℕ) : ∑ x : Fin n, ((x.val : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 :=
  (Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1)) n).trans (sum_range_succ_id n)

lemma filter_range (n m : ℕ) (hmn : m ≤ n) :
    (Finset.range n).filter (fun i => i < m) = Finset.range m := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma sum_fin_lt (n m : ℕ) (hmn : m ≤ n) :
    ∑ x : Fin n, (if x.val < m then ((x.val : ℝ) + 1) else 0) = (m : ℝ) * (m + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then ((i : ℝ) + 1) else 0) n,
    ← Finset.sum_filter, filter_range n m hmn]
  exact sum_range_succ_id m

lemma card_fin_lt (n m : ℕ) (hmn : m ≤ n) :
    ∑ x : Fin n, (if x.val < m then 1 else 0) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then 1 else 0) n,
    ← Finset.card_filter, filter_range n m hmn, Finset.card_range]

end OMA.Aux253627

theorem OMA.solution : type_of% @OMA.S_mo_253627.main := by
  intro n m hm hmn A hrow hcol
  classical
  have hn : 0 < n := by omega
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin n),
      C = Finset.univ.filter (fun j => (A i0 j).val < m) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℝ, ∀ i, r i = ∑ j ∈ C, (((A i j).val : ℝ) + 1) :=
    ⟨_, fun _ => rfl⟩
  have hCcard : C.card = m := by
    rw [hC, Finset.card_filter]
    exact (Equiv.sum_comp (Equiv.ofBijective (A i0) (hrow i0))
      (fun x : Fin n => if x.val < m then 1 else 0)).trans
      (OMA.Aux253627.card_fin_lt n m hmn.le)
  have hr0 : r i0 = (m : ℝ) * (m + 1) / 2 := by
    rw [hr, hC, Finset.sum_filter]
    exact (Equiv.sum_comp (Equiv.ofBijective (A i0) (hrow i0))
      (fun x : Fin n => if x.val < m then ((x.val : ℝ) + 1) else 0)).trans
      (OMA.Aux253627.sum_fin_lt n m hmn.le)
  have hcolsum : ∀ j, ∑ i, (((A i j).val : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 := by
    intro j
    exact (Equiv.sum_comp (Equiv.ofBijective (fun i => A i j) (hcol j))
      (fun x : Fin n => ((x.val : ℝ) + 1))).trans (OMA.Aux253627.sum_fin_all n)
  have htot : ∑ i, r i = (m : ℝ) * ((n : ℝ) * (n + 1) / 2) := by
    simp only [hr]
    rw [Finset.sum_comm]
    simp only [hcolsum]
    rw [Finset.sum_const, hCcard, nsmul_eq_mul]
  have hScard : (Finset.univ.erase i0).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨R', hR'S, hR'c, hR'⟩ := OMA.Aux253627.avg (Finset.univ.erase i0) r (n - m) (m - 1)
    (by rw [hScard]; omega)
  have hi0 : i0 ∉ R' := fun h => (Finset.mem_erase.mp (hR'S h)).1 rfl
  refine ⟨insert i0 R', C, ?_, hCcard, ?_⟩
  · rw [Finset.card_insert_of_notMem hi0, hR'c]
    omega
  · have hgoal : ∑ i ∈ insert i0 R', ∑ j ∈ C, (((A i j).val : ℝ) + 1)
        = r i0 + ∑ i ∈ R', r i := by
      rw [Finset.sum_insert hi0]
      simp only [hr]
    rw [hgoal, hr0]
    have hsumS : ∑ i ∈ Finset.univ.erase i0, r i
        = (m : ℝ) * ((n : ℝ) * (n + 1) / 2) - (m : ℝ) * (m + 1) / 2 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), htot, hr0]
    rw [hScard, hsumS] at hR'
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm]
      simp
    rw [hn1, hm1] at hR'
    have hnpos : (0 : ℝ) < (n : ℝ) - 1 := by
      have h1n : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    have hX : ∑ i ∈ R', r i ≤ ((m : ℝ) - 1) *
        ((m : ℝ) * ((n : ℝ) * (n + 1) / 2) - (m : ℝ) * (m + 1) / 2) / ((n : ℝ) - 1) := by
      rw [le_div_iff₀ hnpos]
      linarith
    have hbound : (m : ℝ) ^ 2 * ((n : ℝ) + 1) / 2
          - (m : ℝ) * ((n : ℝ) - (m : ℝ)) ^ 2 / (2 * ((n : ℝ) - 1))
        = (m : ℝ) * (m + 1) / 2 + ((m : ℝ) - 1) *
          ((m : ℝ) * ((n : ℝ) * (n + 1) / 2) - (m : ℝ) * (m + 1) / 2) / ((n : ℝ) - 1) := by
      have hne : (n : ℝ) - 1 ≠ 0 := hnpos.ne'
      field_simp
      ring
    linarith [hbound, hX]
