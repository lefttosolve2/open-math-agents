import OMAStatements.S_mo_242765
import Mathlib
open Finset Polynomial OMA.S_mo_242765
private def e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
private noncomputable def W (s : Finset ℕ) (k : ℕ) : ℤ[X] := ∑ t ∈ s.powersetCard k, X ^ (∑ i ∈ t, i)
private theorem shift (s : Finset ℕ) (k : ℕ) : W (s.map e) k = X^k * W s k := by
  unfold W
  rw [powersetCard_map, sum_map, mul_sum]
  apply sum_congr rfl
  intro t ht
  change X ^ (∑ i ∈ t.map e, i) = _
  rw [sum_map]
  change X ^ (∑ i ∈ t, (i+1)) = _
  rw [sum_add_distrib]
  simp [(mem_powersetCard.mp ht).2, pow_add, mul_comm]
private theorem splitW {s : Finset ℕ} (h : 0 ∉ s) (k : ℕ) : W (insert 0 s) (k+1) = W s (k+1) + W s k := by
  have hn {t : Finset ℕ} {j : ℕ} (ht : t ∈ s.powersetCard j) : 0 ∉ t := fun hh => h ((mem_powersetCard.mp ht).1 hh)
  unfold W
  rw [powersetCard_succ_insert h, sum_union, sum_image]
  · congr 1
    apply sum_congr rfl
    intro t ht
    simp [sum_insert (hn ht)]
  · intro a ha b hb hab
    simpa [hn ha, hn hb] using congrArg (fun t : Finset ℕ => t.erase 0) hab
  · apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨t, _, rfl⟩ := mem_image.mp hb
    exact hn ha (mem_insert_self ..)
theorem OMA.solution : type_of% @OMA.S_mo_242765.main := by
  change ∀ n k, W (range n) k = X ^ (k.choose 2) * gauss n k
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp [W, gauss]
    | succ k =>
      have h : (∅ : Finset ℕ).powersetCard (k+1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
        have : t = ∅ := by simpa using hs
        simp [this] at hc
      simp [W, h, gauss]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [W, gauss]
    | succ k =>
      have hr : range (n+1) = insert 0 ((range n).map e) := by
        ext i
        cases i <;> simp [e, mem_map] <;> omega
      have h : 0 ∉ (range n).map e := by simp [mem_map, e]
      rw [hr, splitW h, shift, shift, ih, ih, gauss]
      have hc : (k+1).choose 2 = k + k.choose 2 := Nat.choose_succ_succ k 1 |>.trans (by simp)
      rw [hc, pow_add]
      ring