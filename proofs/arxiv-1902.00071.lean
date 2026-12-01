import OMAStatements.S_arxiv_1902_00071
import Mathlib

open Finset OMA.S_arxiv_1902_00071

private lemma stripBatch {α : Type*} [DecidableEq α] (s : Finset α) (i : α) (hi : i ∈ s) (k : ℕ) (f : Finset α → ℝ) :
    ∑ B ∈ (s.powersetCard (k+1)).filter (i ∈ ·), f B = ∑ T ∈ (s.erase i).powersetCard k, f (insert i T) := by
  refine Finset.sum_bij' (fun B _ => B.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hB, hiB⟩ := mem_filter.mp hB
    obtain ⟨hBs,hc⟩ := mem_powersetCard.mp hB
    apply mem_powersetCard.mpr
    exact ⟨erase_subset_erase i hBs, by simp [card_erase_of_mem hiB,hc]⟩
  · intro T hT
    obtain ⟨hTs,hc⟩ := mem_powersetCard.mp hT
    have hn : i ∉ T := fun h => (notMem_erase i s) (hTs h)
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ?_, mem_insert_self ..⟩
    exact ⟨insert_subset hi (hTs.trans (erase_subset ..)), by simp [hn,hc]⟩
  · intro B hB
    exact insert_erase (mem_filter.mp hB).2
  · intro T hT
    exact erase_insert (fun h => (notMem_erase i s) ((mem_powersetCard.mp hT).1 h))
  · intro B hB
    rw [insert_erase (mem_filter.mp hB).2]

private lemma batchLinear {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) : ∃ c : ℝ, ∀ L : α → ℝ,
    ∑ B ∈ s.powersetCard k, ∑ j ∈ B, L j = c * ∑ j ∈ s, L j := by
  cases k with
  | zero => exact ⟨0, by simp⟩
  | succ k =>
    refine ⟨((s.card-1).choose k : ℕ), fun L => ?_⟩
    calc
      _ = ∑ B ∈ s.powersetCard (k+1), ∑ j ∈ s, if j ∈ B then L j else 0 := by
        apply sum_congr rfl
        intro B hB
        rw [← sum_filter]
        congr 1
        ext x
        simp only [mem_filter]
        exact ⟨fun h => ⟨(mem_powersetCard.mp hB).1 h,h⟩, And.right⟩
      _ = _ := by
        rw [sum_comm, mul_sum]
        apply sum_congr rfl
        intro j hj
        rw [← sum_filter, stripBatch s j hj]
        simp [card_powersetCard,card_erase_of_mem hj]

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_00071.main := by
  classical
  intro n b hn hb hbn L LB hLB
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let D : ℝ := ((n-1).choose k : ℕ)
  have hd : 0 < D := by dsimp [D]; exact_mod_cast Nat.choose_pos (by omega : k ≤ n-1)
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0:ℝ) < n-1 := by linarith [(show (2:ℝ) ≤ n by exact_mod_cast hn)]
  have hk : (0:ℝ) < k+1 := by positivity
  have hkn : (k:ℝ)+1 ≤ n := by exact_mod_cast hbn
  unfold expectedSmoothness
  simp only [Nat.succ_sub_one]
  change 1 / D * _ ≤ _
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hd]
  apply ciSup_le
  intro i
  let s := (univ : Finset (Fin n)).erase i
  have hs : s.card = n-1 := by simp [s,card_erase_of_mem]
  have hsc : (s.card : ℝ) = n-1 := by rw [hs,Nat.cast_sub (by omega : 1 ≤ n)]; simp
  obtain ⟨c,hc⟩ := batchLinear s k
  have hrel := hc (fun _ => 1)
  have hconst : ∑ B ∈ s.powersetCard k, ∑ _j ∈ B, (1:ℝ) = D * k := by
    calc
      _ = ∑ _B ∈ s.powersetCard k, (k:ℝ) := sum_congr rfl fun B hB => by simp [(mem_powersetCard.mp hB).2]
      _ = _ := by simp [card_powersetCard,hs,D]
  rw [hconst] at hrel
  simp only [sum_const, nsmul_eq_mul,mul_one,hsc] at hrel
  have hc' : c = D * k / (n-1) := (eq_div_iff (ne_of_gt hn1)).mpr hrel.symm
  have hsum := sum_erase_add (univ : Finset (Fin n)) L (mem_univ i)
  change (∑ j ∈ s, L j) + L i = _ at hsum
  have hmax : L i ≤ ⨆ j, L j := le_ciSup (Finite.bddAbove_range L) i
  calc
    _ ≤ ∑ B ∈ (univ.powersetCard (k+1)).filter (i ∈ ·), (1 / ((k+1:ℕ):ℝ)) * ∑ j ∈ B, L j := sum_le_sum fun B hB => hLB B (mem_powersetCard.mp (mem_filter.mp hB).1).2
    _ = (1 / ((k:ℝ)+1)) * (D * L i + c * ∑ j ∈ s, L j) := by
      rw [← mul_sum,stripBatch univ i (mem_univ i)]
      push_cast
      congr 1
      change (∑ T ∈ s.powersetCard k, ∑ j ∈ insert i T, L j) = _
      calc
        _ = ∑ T ∈ s.powersetCard k, (L i + ∑ j ∈ T, L j) := sum_congr rfl fun T hT => sum_insert (fun h => (notMem_erase i univ) ((mem_powersetCard.mp hT).1 h))
        _ = _ := by rw [sum_add_distrib,hc]; simp [card_powersetCard,hs,D]
    _ ≤ _ := by
      unfold simpleBound
      rw [hc', ← hsum]
      push_cast
      have h := mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hkn)) (sub_nonneg.mpr hmax)
      field_simp [ne_of_gt hn',ne_of_gt hk,ne_of_gt hn1]
      nlinarith [mul_nonneg hn'.le h]
