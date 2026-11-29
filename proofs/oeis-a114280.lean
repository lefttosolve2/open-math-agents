import OMAStatements.S_oeis_a114280

namespace OMA.S_oeis_a114280

open Finset Matrix

theorem entry_self (i : ℕ) : entry i i = 1 := by
  unfold entry
  rw [Finset.sum_eq_single 0]
  · rw [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self]
  · intro b hb hb0
    rw [Finset.mem_range] at hb
    rw [Nat.choose_eq_zero_of_lt (by omega : i - b < i), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega : 0 < i + 1)) h

lemma gould_pos (j : ℕ) : 0 < gould j := by
  unfold gould
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨0, by simp, by simp⟩

lemma alt_eq (g : ℕ → ℤ) (j : ℕ) :
    ∑ i ∈ range (j + 1), (-1 : ℤ) ^ (j - i) * (Nat.choose j i : ℤ) * g i
      = (fwdDiff (1 : ℕ))^[j] g 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro i _
  simp

lemma choose_iter (k : ℕ) :
    (fwdDiff (1 : ℕ))^[k] (fun x : ℕ => (x.choose k : ℤ)) = fun _ => 1 := by
  have h := fwdDiff_iter_choose 0 k
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one] at h
  exact h

lemma diff_eq (k m : ℕ) :
    (fwdDiff (1 : ℕ))^[k] (fun x : ℕ => ((x + m).choose k : ℤ)) 0 = 1 := by
  refine (fwdDiff_iter_comp_add (1 : ℕ) (fun x : ℕ => (x.choose k : ℤ)) m k 0).trans ?_
  rw [choose_iter]

lemma diff_gt (k j m : ℕ) (h : k < j) :
    (fwdDiff (1 : ℕ))^[j] (fun x : ℕ => ((x + m).choose k : ℤ)) 0 = 0 := by
  refine (fwdDiff_iter_comp_add (1 : ℕ) (fun x : ℕ => (x.choose k : ℤ)) m j 0).trans ?_
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 + k := ⟨j - k - 1, by omega⟩
  rw [Function.iterate_add_apply, choose_iter, Function.iterate_succ_apply, fwdDiff_const,
    fwdDiff_iter_eq_sum_shift]
  simp

lemma altchoose_eq (k m : ℕ) :
    ∑ i ∈ range (k + 1), (-1 : ℤ) ^ (k - i) * (Nat.choose k i : ℤ) * ((i + m).choose k : ℤ) = 1 :=
  (alt_eq (fun x : ℕ => ((x + m).choose k : ℤ)) k).trans (diff_eq k m)

lemma altchoose_gt (k j m : ℕ) (h : k < j) :
    ∑ i ∈ range (j + 1), (-1 : ℤ) ^ (j - i) * (Nat.choose j i : ℤ) * ((i + m).choose k : ℤ) = 0 :=
  (alt_eq (fun x : ℕ => ((x + m).choose k : ℤ)) j).trans (diff_gt k j m h)

/-- The numerator of `T k j`. -/
def inner (k j : ℕ) : ℤ :=
  ∑ i ∈ range (j + 1), (-1 : ℤ) ^ (j - i) * (Nat.choose j i : ℤ) * (entry (i + k) k : ℤ)

lemma inner_expand (k j : ℕ) :
    inner k j = ∑ l ∈ range (k + 1), ((Nat.choose k l % 2 : ℕ) : ℤ) *
      ∑ i ∈ range (j + 1), (-1 : ℤ) ^ (j - i) * (Nat.choose j i : ℤ) *
        ((i + (k - l)).choose k : ℤ) := by
  unfold inner entry
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro i _
  have : i + k - l = i + (k - l) := by have := mem_range.mp hl; omega
  rw [this]
  ring

lemma inner_self (k : ℕ) : inner k k = (gould k : ℤ) := by
  rw [inner_expand]
  unfold gould
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro l _
  rw [altchoose_eq, mul_one]

lemma inner_gt (k j : ℕ) (h : k < j) : inner k j = 0 := by
  rw [inner_expand]
  apply sum_eq_zero
  intro l _
  rw [altchoose_gt k j _ h, mul_zero]

lemma T_eq (k j : ℕ) : T k j = (inner k j : ℚ) / (gould j : ℚ) := by
  unfold T inner
  push_cast
  rfl

theorem T_self (i : ℕ) : T i i = 1 := by
  rw [T_eq, inner_self]
  have : (gould i : ℚ) ≠ 0 := by exact_mod_cast (gould_pos i).ne'
  rw [Int.cast_natCast, div_self this]

theorem T_lt (i k : ℕ) (h : i < k) : T i k = 0 := by
  rw [T_eq, inner_gt i k h]
  simp

theorem T_zero (i : ℕ) : T i 0 = 1 := by
  unfold T gould
  simp [entry_self]

def ev (n : ℕ) : Fin (n + 1) → ℚ := fun j => if j.val = 0 then 1 else 0

theorem corner_apply {n : ℕ} (i j : Fin (n + 1)) : corner n i j = T i.val j.val := rfl

theorem ev_zero (n : ℕ) (h : 0 < n + 1) : ev n ⟨0, h⟩ = 1 := by
  show (if (0 : ℕ) = 0 then (1 : ℚ) else 0) = 1
  exact if_pos rfl

theorem ev_ne (n : ℕ) (j : Fin (n + 1)) (hj : j.val ≠ 0) : ev n j = 0 := by
  show (if j.val = 0 then (1 : ℚ) else 0) = 0
  exact if_neg hj

theorem mulVec_ev (n : ℕ) : corner n *ᵥ ev n = fun _ => 1 := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [corner_apply, ev_zero, mul_one]
    exact T_zero i.val
  · intro j _ hj
    have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [ev_ne n j hj', mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem corner_det (n : ℕ) : (corner n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (corner n)]
  · apply Finset.prod_eq_one
    intro i _
    rw [corner_apply, T_self]
  · intro i j hij
    have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
    have hlt' : i.val < j.val := hlt
    rw [corner_apply, T_lt i.val j.val hlt']

theorem main_proof : ∀ n : ℕ, ∑ j : Fin (n + 1), (corner n)⁻¹ (Fin.last n) j = (0 : ℚ) ^ n := by
  intro n
  have hdet : IsUnit (corner n).det := by
    rw [corner_det]
    exact isUnit_one
  have hinv : (corner n)⁻¹ * corner n = 1 := Matrix.nonsing_inv_mul _ hdet
  have key : (corner n)⁻¹ *ᵥ (fun _ => (1 : ℚ)) = ev n := by
    rw [← mulVec_ev n, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have h := congrFun key (Fin.last n)
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  rw [h]
  rcases n with _ | m
  · show (if (0 : ℕ) = 0 then (1 : ℚ) else 0) = 0 ^ 0
    rw [if_pos rfl, pow_zero]
  · rw [ev_ne (m + 1) (Fin.last (m + 1)) (by rw [Fin.val_last]; omega), pow_succ, mul_zero]

end OMA.S_oeis_a114280

theorem OMA.solution : type_of% @OMA.S_oeis_a114280.main := OMA.S_oeis_a114280.main_proof

