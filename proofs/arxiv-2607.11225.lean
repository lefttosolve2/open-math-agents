import OMAStatements.S_arxiv_2607_11225

namespace FenceCore

open Finset

-- `d i = true` means the element with zero-indexed position `i` (i ≥ 1) is a descent element
-- (lower than its left neighbour); `false` means ascent. Position 0 is never looked at.
variable (t : ℕ) (d : ℕ → Bool)

/-- `Wdp t d m w`: number of weakly order-preserving maps `f` from the first `m+1` fence elements to `[1,t]`
with `f(last) = w` (zero if `w ∉ [1,t]`). -/
def Wdp : ℕ → ℕ → ℕ
  | 0, w => if 1 ≤ w ∧ w ≤ t then 1 else 0
  | m+1, w =>
    if 1 ≤ w ∧ w ≤ t then
      (if d (m+1) then ∑ v ∈ Icc w t, Wdp m v else ∑ v ∈ Icc 1 w, Wdp m v)
    else 0

/-- `adp t d m k`: refined permutation weight for the first `m+1` fence elements, `k` = rank of the current
block root among the `m+1` labels. -/
def adp : ℕ → ℕ → ℕ
  | 0, k => if k = 1 then t else 0
  | m+1, j =>
    if d (m+1) then
      (if 1 ≤ j ∧ j ≤ m+1 then t * ∑ k ∈ Icc j (m+1), adp m k else 0) +
      (if 1 ≤ j ∧ j ≤ m+1 then adp m j * (m+2-j) else 0)
    else
      (if 2 ≤ j ∧ j ≤ m+2 then (j-1) * adp m (j-1) else 0) +
      (if 1 ≤ j ∧ j ≤ m+2 then t * ∑ k ∈ Icc 1 (j-1), adp m k else 0)

/-- hypergeometric kernel -/
def hk (t m w k : ℕ) : ℕ := Nat.choose (w+k-2) (k-1) * Nat.choose (t-w+m+1-k) (m+1-k)

/-! ### Helper lemmas (pure arithmetic) -/

theorem sum_Icc_bot (f : ℕ → ℕ) (a b : ℕ) (h : a ≤ b) :
    ∑ x ∈ Icc a b, f x = f a + ∑ x ∈ Icc (a+1) b, f x := by
  have e : Icc a b = insert a (Icc (a+1) b) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [e, sum_insert (by simp)]

theorem hk_eq (t m w k a b i j : ℕ) (h1 : w = a+1) (h2 : t = a+b+1) (h3 : k = i+1)
    (h4 : m = i+j) : hk t m w k = Nat.choose (a+i) i * Nat.choose (b+j) j := by
  have e1 : w + k - 2 = a + i := by omega
  have e2 : k - 1 = i := by omega
  have e3 : t - w + m + 1 - k = b + j := by omega
  have e4 : m + 1 - k = j := by omega
  unfold hk
  rw [e1, e2, e3, e4]

theorem S_eq (t m w k b i j : ℕ) (h2 : t = w+b) (h3 : k = i+1) (h4 : m = i+1+j) :
    Nat.choose (w+k-1) k * Nat.choose (t-w+m-k) (m+1-k)
      = Nat.choose (w+i) (i+1) * Nat.choose (b+j) (j+1) := by
  rw [show w+k-1 = w+i by omega, show t-w+m-k = b+j by omega, show m+1-k = j+1 by omega, h3]

theorem hk_top (t m v : ℕ) : hk t m v (m+1) = Nat.choose (v+m-1) m := by
  unfold hk
  rw [show v+(m+1)-2 = v+m-1 by omega, show m+1-1 = m by omega, show m+1-(m+1) = 0 by omega,
    Nat.choose_zero_right, mul_one]

theorem hockey (t m w : ℕ) : ∑ v ∈ Icc 1 w, hk t m v (m+1) = Nat.choose (w+m) (m+1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ w + 1), ih, hk_top, show w+1+m-1 = w+m by omega,
      show w+1+m = w+m+1 by ring, Nat.choose_succ_succ' (w+m) m]
    ring

theorem Slem (t m k w : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hwt : w ≤ t) :
    ∑ v ∈ Icc 1 w, hk t m v k
      = ∑ v ∈ Icc 1 w, hk t m v (k+1) + Nat.choose (w+k-1) k * Nat.choose (t-w+m-k) (m+1-k) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = i+1+j := ⟨m-i-1, by omega⟩
  induction w with
  | zero => simp
  | succ w ih =>
    obtain ⟨b, rfl⟩ : ∃ b, t = w+1+b := ⟨t-w-1, by omega⟩
    rw [sum_Icc_succ_top (by omega : 1 ≤ w + 1), sum_Icc_succ_top (by omega : 1 ≤ w + 1),
      ih (by omega),
      S_eq (w+1+b) (i+1+j) w (i+1) (b+1) i j (by ring) rfl rfl,
      S_eq (w+1+b) (i+1+j) (w+1) (i+1) b i j (by ring) rfl rfl,
      hk_eq (w+1+b) (i+1+j) (w+1) (i+1) w b i (j+1) rfl (by ring) rfl (by ring),
      hk_eq (w+1+b) (i+1+j) (w+1) (i+1+1) w b (i+1) j rfl (by ring) rfl rfl]
    rw [show b+1+j = b+j+1 by ring, show b+(j+1) = b+j+1 by ring, show w+(i+1) = w+i+1 by ring,
      show w+1+i = w+i+1 by ring, Nat.choose_succ_succ' (w+i) i, Nat.choose_succ_succ' (b+j) j]
    ring

/-- Identity (A). -/
theorem A_id (t m k w : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m+1) (hw1 : 1 ≤ w) (hwt : w ≤ t) :
    (t+m+1) * ∑ v ∈ Icc 1 w, hk t m v k
      = k * hk t (m+1) w (k+1) + t * ∑ j ∈ Icc (k+1) (m+2), hk t (m+1) w j := by
  obtain ⟨a, rfl⟩ : ∃ a, w = a+1 := ⟨w-1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, t = a+b+1 := ⟨t-a-1, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, k + r = m+1 := ⟨m+1-k, by omega⟩
  clear hkm
  induction r generalizing k with
  | zero =>
    obtain rfl : k = m+1 := by omega
    rw [hockey, show m+1+1 = m+2 from rfl, Finset.Icc_self, Finset.sum_singleton,
      hk_eq (a+b+1) (m+1) (a+1) (m+2) a b (m+1) 0 rfl rfl (by ring) (by ring),
      Nat.choose_zero_right, show a+(m+1) = a+1+m by ring]
    ring
  | succ r ih =>
    obtain ⟨i, rfl⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
    have ih' := ih (i+1+1) (by omega) (by omega)
    rw [Slem (a+b+1) m (i+1) (a+1) (by omega) (by omega) (by omega),
      S_eq (a+b+1) m (a+1) (i+1) b i r (by ring) rfl (by omega),
      sum_Icc_bot _ _ _ (by omega : i+1+1 ≤ m+2),
      hk_eq (a+b+1) (m+1) (a+1) (i+1+1) a b (i+1) (r+1) rfl rfl rfl (by omega)]
    rw [hk_eq (a+b+1) (m+1) (a+1) (i+1+1+1) a b (i+1+1) r rfl rfl rfl (by omega)] at ih'
    rw [show a+1+i = a+i+1 by ring, show a+(i+1) = a+i+1 by ring, show b+(r+1) = b+r+1 by ring,
      Nat.choose_succ_succ' (b+r) r]
    rw [show a+(i+1+1) = a+i+1+1 by ring] at ih'
    have e1 := Nat.add_one_mul_choose_eq (a+i+1) (i+1)
    have e2 := Nat.choose_succ_right_eq (b+r) r
    rw [Nat.add_sub_cancel] at e2
    have f1 : (a+i+1+1) * Nat.choose (a+i+1) (i+1) * Nat.choose (b+r) r
        = Nat.choose (a+i+1+1) (i+1+1) * (i+1+1) * Nat.choose (b+r) r := by rw [e1]
    have f2 : Nat.choose (b+r) (r+1) * (r+1) * Nat.choose (a+i+1) (i+1)
        = Nat.choose (b+r) r * b * Nat.choose (a+i+1) (i+1) := by rw [e2]
    obtain rfl : m = i+1+r := by omega
    linarith [ih', f1, f2]

theorem hk_symm (t m w k : ℕ) (hw1 : 1 ≤ w) (hwt : w ≤ t) (hk1 : 1 ≤ k) (hkm : k ≤ m+1) :
    hk t m w k = hk t m (t+1-w) (m+2-k) := by
  rw [hk_eq t m w k (w-1) (t-w) (k-1) (m+1-k) (by omega) (by omega) (by omega) (by omega),
    hk_eq t m (t+1-w) (m+2-k) (t-w) (w-1) (m+1-k) (k-1) (by omega) (by omega) (by omega)
      (by omega), mul_comm]

/-- Identity (D), from (A) by the reflection symmetry of `hk`. -/
theorem D_id (t m k w : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m+1) (hw1 : 1 ≤ w) (hwt : w ≤ t) :
    (t+m+1) * ∑ v ∈ Icc w t, hk t m v k
      = (m+2-k) * hk t (m+1) w k + t * ∑ j ∈ Icc 1 k, hk t (m+1) w j := by
  have e1 : ∑ v ∈ Icc w t, hk t m v k = ∑ v ∈ Icc 1 (t+1-w), hk t m v (m+2-k) := by
    refine Finset.sum_nbij' (fun v => t+1-v) (fun v => t+1-v) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx
      exact hk_symm t m x k (by omega) (by omega) hk1 hkm
  have e2 : ∑ j ∈ Icc 1 k, hk t (m+1) w j
      = ∑ j ∈ Icc (m+2-k+1) (m+2), hk t (m+1) (t+1-w) j := by
    refine Finset.sum_nbij' (fun j => m+3-j) (fun j => m+3-j) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx
      rw [hk_symm t (m+1) w x hw1 hwt hx.1 (by omega), show m+1+2-x = m+3-x by omega]
  have e3 : hk t (m+1) w k = hk t (m+1) (t+1-w) (m+2-k+1) := by
    rw [hk_symm t (m+1) w k hw1 hwt hk1 (by omega), show m+1+2-k = m+2-k+1 by omega]
  rw [e1, e2, e3, A_id t m (m+2-k) (t+1-w) (by omega) (by omega) (by omega) (by omega)]

theorem hk_sum_w (t m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m+1) :
    ∑ w ∈ Icc 1 t, hk t m w k = Nat.choose (t+m) (m+1) := by
  obtain ⟨r, hr⟩ : ∃ r, k + r = m+1 := ⟨m+1-k, by omega⟩
  clear hkm
  induction r generalizing k with
  | zero =>
    obtain rfl : k = m+1 := by omega
    exact hockey t m t
  | succ r ih =>
    rw [Slem t m k t hk1 (by omega) le_rfl, Nat.sub_self, zero_add,
      Nat.choose_eq_zero_of_lt (by omega : m - k < m+1-k), mul_zero, add_zero]
    exact ih (k+1) (by omega) (by omega)

theorem rhs_asc (t : ℕ) (d : ℕ → Bool) (m w : ℕ) (hd : d (m+1) = false) :
    ∑ j ∈ Icc 1 (m+1+1), adp t d (m+1) j * hk t (m+1) w j
      = ∑ k ∈ Icc 1 (m+1), adp t d m k *
          (k * hk t (m+1) w (k+1) + t * ∑ j ∈ Icc (k+1) (m+2), hk t (m+1) w j) := by
  have hA : ∀ j, adp t d (m+1) j =
      (if 2 ≤ j ∧ j ≤ m+2 then (j-1) * adp t d m (j-1) else 0) +
      (if 1 ≤ j ∧ j ≤ m+2 then t * ∑ k ∈ Icc 1 (j-1), adp t d m k else 0) := by
    intro j; rw [adp, hd, if_neg Bool.false_ne_true]
  simp only [hA, add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [sum_Icc_bot _ _ _ (by omega : 1 ≤ m+1+1),
      if_neg (show ¬ (2 ≤ 1 ∧ 1 ≤ m+2) by omega), zero_mul, zero_add]
    refine Finset.sum_nbij' (fun j => j-1) (fun k => k+1) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx
      rw [if_pos (show 2 ≤ x ∧ x ≤ m+2 by omega), show x-1+1 = x by omega]
      ring
  · have e : ∀ j ∈ Icc 1 (m+1+1),
        (if 1 ≤ j ∧ j ≤ m+2 then t * ∑ k ∈ Icc 1 (j-1), adp t d m k else 0) * hk t (m+1) w j
          = ∑ k ∈ Icc 1 (j-1), t * adp t d m k * hk t (m+1) w j := by
      intro j hj; rw [mem_Icc] at hj
      rw [if_pos (show 1 ≤ j ∧ j ≤ m+2 by omega), Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl e,
      Finset.sum_comm' (t' := Icc 1 (m+1)) (s' := fun k => Icc (k+1) (m+2))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro j k; simp only [mem_Icc]; omega

theorem rhs_desc (t : ℕ) (d : ℕ → Bool) (m w : ℕ) (hd : d (m+1) = true) :
    ∑ j ∈ Icc 1 (m+1+1), adp t d (m+1) j * hk t (m+1) w j
      = ∑ k ∈ Icc 1 (m+1), adp t d m k *
          ((m+2-k) * hk t (m+1) w k + t * ∑ j ∈ Icc 1 k, hk t (m+1) w j) := by
  have hA : ∀ j, adp t d (m+1) j =
      (if 1 ≤ j ∧ j ≤ m+1 then t * ∑ k ∈ Icc j (m+1), adp t d m k else 0) +
      (if 1 ≤ j ∧ j ≤ m+1 then adp t d m j * (m+2-j) else 0) := by
    intro j; rw [adp, hd, if_pos rfl]
  have hn : ¬ (1 ≤ m+1+1 ∧ m+1+1 ≤ m+1) := by omega
  rw [sum_Icc_succ_top (by omega : 1 ≤ m+1+1), hA (m+1+1), if_neg hn, if_neg hn, zero_add,
    zero_mul, add_zero]
  have e : ∀ j ∈ Icc 1 (m+1), adp t d (m+1) j * hk t (m+1) w j
      = ∑ k ∈ Icc j (m+1), t * adp t d m k * hk t (m+1) w j
        + adp t d m j * ((m+2-j) * hk t (m+1) w j) := by
    intro j hj; rw [mem_Icc] at hj
    rw [hA j, if_pos hj, if_pos hj, add_mul, Finset.mul_sum, Finset.sum_mul]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
    Finset.sum_comm' (t' := Icc 1 (m+1)) (s' := fun k => Icc 1 k), ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∑ j ∈ Icc 1 k, t * adp t d m k * hk t (m+1) w j
        = adp t d m k * (t * ∑ j ∈ Icc 1 k, hk t (m+1) w j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]; ring
  · intro j k; simp only [mem_Icc]; omega

/-- THE LEMMA (pure arithmetic). -/
theorem key (ht : 1 ≤ t) (m w : ℕ) (hw1 : 1 ≤ w) (hwt : w ≤ t) :
    Nat.choose (t+m) (m+1) * (m+1).factorial * Wdp t d m w =
      ∑ k ∈ Icc 1 (m+1), adp t d m k * hk t m w k := by
  induction m generalizing w with
  | zero => simp [Wdp, adp, hk, hw1, hwt]
  | succ m ih =>
    have hfac : Nat.choose (t + (m + 1)) (m + 1 + 1) * (m + 1 + 1).factorial
        = (t + m + 1) * (Nat.choose (t + m) (m + 1) * (m + 1).factorial) := by
      have h := Nat.add_one_mul_choose_eq (t+m) (m+1)
      calc _ = Nat.choose (t+m+1) (m+1+1) * (m+1+1) * (m+1).factorial := by
              rw [Nat.factorial_succ (m+1), show t+(m+1) = t+m+1 by ring]; ring
        _ = (t+m+1) * Nat.choose (t+m) (m+1) * (m+1).factorial := by rw [h]
        _ = _ := by ring
    have hL : ∀ s : Finset ℕ, (∀ v ∈ s, 1 ≤ v ∧ v ≤ t) →
        (t + m + 1) * (Nat.choose (t + m) (m + 1) * (m + 1).factorial) * ∑ v ∈ s, Wdp t d m v
          = ∑ k ∈ Icc 1 (m+1), adp t d m k * ((t+m+1) * ∑ v ∈ s, hk t m v k) := by
      intro s hs
      calc (t + m + 1) * (Nat.choose (t + m) (m + 1) * (m + 1).factorial) * ∑ v ∈ s, Wdp t d m v
          = (t+m+1) * ∑ v ∈ s, (Nat.choose (t + m) (m + 1) * (m + 1).factorial * Wdp t d m v) := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ => by ring
        _ = (t+m+1) * ∑ v ∈ s, ∑ k ∈ Icc 1 (m+1), adp t d m k * hk t m v k := by
            congr 1
            exact Finset.sum_congr rfl fun v hv => ih v (hs v hv).1 (hs v hv).2
        _ = _ := by
            simp only [Finset.mul_sum]
            refine Finset.sum_comm.trans ?_
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hfac, Wdp, if_pos ⟨hw1, hwt⟩]
    cases hd : d (m+1)
    · rw [if_neg Bool.false_ne_true,
        hL (Icc 1 w) (fun v hv => by rw [mem_Icc] at hv; exact ⟨by omega, by omega⟩),
        rhs_asc t d m w hd]
      exact Finset.sum_congr rfl fun k hk' => by
        rw [mem_Icc] at hk'; rw [A_id t m k w hk'.1 hk'.2 hw1 hwt]
    · rw [if_pos rfl,
        hL (Icc w t) (fun v hv => by rw [mem_Icc] at hv; exact ⟨by omega, by omega⟩),
        rhs_desc t d m w hd]
      exact Finset.sum_congr rfl fun k hk' => by
        rw [mem_Icc] at hk'; rw [D_id t m k w hk'.1 hk'.2 hw1 hwt]

/-- Consequence: `(m+1)! * Ω = Σ_k a`. -/
theorem key_sum (ht : 1 ≤ t) (m : ℕ) :
    (m+1).factorial * ∑ w ∈ Icc 1 t, Wdp t d m w = ∑ k ∈ Icc 1 (m+1), adp t d m k := by
  have hpos : 0 < Nat.choose (t+m) (m+1) := Nat.choose_pos (by omega)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc Nat.choose (t+m) (m+1) * ((m+1).factorial * ∑ w ∈ Icc 1 t, Wdp t d m w)
      = ∑ w ∈ Icc 1 t, Nat.choose (t+m) (m+1) * (m+1).factorial * Wdp t d m w := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ w ∈ Icc 1 t, ∑ k ∈ Icc 1 (m+1), adp t d m k * hk t m w k :=
        Finset.sum_congr rfl fun w hw => by
          rw [mem_Icc] at hw; exact key t d ht m w hw.1 hw.2
    _ = ∑ k ∈ Icc 1 (m+1), adp t d m k * ∑ w ∈ Icc 1 t, hk t m w k := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    _ = ∑ k ∈ Icc 1 (m+1), adp t d m k * Nat.choose (t+m) (m+1) :=
        Finset.sum_congr rfl fun k hk' => by
          rw [mem_Icc] at hk'; rw [hk_sum_w t m k hk'.1 hk'.2]
    _ = Nat.choose (t+m) (m+1) * ∑ k ∈ Icc 1 (m+1), adp t d m k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

end FenceCore


namespace FenceCore
open Finset

/-- greedy state (root label, block count) after processing positions `0..m` of the label sequence `s`;
`d i = true` iff position `i` is a descent. -/
def gst (d : ℕ → Bool) (s : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (s 0, 1)
  | m+1 =>
    if d (m+1) then
      (if (gst d s m).1 < s (m+1) then gst d s m else (s (m+1), (gst d s m).2 + 1))
    else
      (if s (m+1) < (gst d s m).1 then gst d s m else (s (m+1), (gst d s m).2 + 1))

theorem gst_congr (d : ℕ → Bool) (s s' : ℕ → ℕ) (m : ℕ) (h : ∀ i ≤ m, s i = s' i) :
    gst d s m = gst d s' m := by
  induction m with
  | zero => simp [gst, h 0 le_rfl]
  | succ m ih =>
    have h1 := ih (fun i hi => h i (by omega))
    simp only [gst, h1, h (m+1) le_rfl]

theorem gst_mono (d : ℕ → Bool) (s : ℕ → ℕ) (g : ℕ → ℕ) (hg : StrictMono g) (m : ℕ) :
    gst d (fun i => g (s i)) m = (g (gst d s m).1, (gst d s m).2) := by
  induction m with
  | zero => simp [gst]
  | succ m ih =>
    cases hd : d (m+1) <;> simp only [gst, hd, ih, if_true, Bool.false_eq_true, if_false] <;>
      by_cases h : (gst d s m).1 < s (m+1) <;> by_cases h' : s (m+1) < (gst d s m).1 <;>
      simp [h, h', hg.lt_iff_lt]

theorem gst_cnt_pos (d : ℕ → Bool) (s : ℕ → ℕ) (m : ℕ) : 1 ≤ (gst d s m).2 := by
  induction m with
  | zero => simp [gst]
  | succ m ih =>
    cases hd : d (m+1) <;> simp only [gst, hd, if_true, Bool.false_eq_true, if_false] <;>
      split_ifs <;> first | exact ih | exact Nat.succ_pos _

/-- label sequence of a function on `Fin (m+1)` -/
def seqOf {N : ℕ} (σ : Fin N → Fin N) : ℕ → ℕ := fun i => if h : i < N then (σ ⟨i, h⟩ : ℕ) else 0

theorem gst_root_lt (d : ℕ → Bool) (s : ℕ → ℕ) (N : ℕ) (hs : ∀ i, s i < N) (m : ℕ) :
    (gst d s m).1 < N := by
  induction m with
  | zero => simpa [gst] using hs 0
  | succ m ih =>
    cases hd : d (m+1) <;> simp only [gst, hd, if_true, Bool.false_eq_true, if_false] <;>
      split_ifs <;> first | exact ih | exact hs _

/-- the map adding a new last label `x` -/
def psi {m : ℕ} (x : Fin (m+2)) (τ : Equiv.Perm (Fin (m+1))) : Fin (m+2) → Fin (m+2) :=
  Fin.snoc (α := fun _ => Fin (m+2)) (fun j => x.succAbove (τ j)) x

theorem psi_inj {m : ℕ} (x : Fin (m+2)) (τ : Equiv.Perm (Fin (m+1))) : Function.Injective (psi x τ) := by
  intro a b hab
  unfold psi at hab
  revert hab
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;> intro hab
  · rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
    exact absurd hab (Fin.succAbove_ne x _ ∘ Eq.symm)
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
    exact absurd hab (Fin.succAbove_ne x _)
  · have h2 := hab
    simp only [Fin.snoc_castSucc] at h2
    have := τ.injective (Fin.succAbove_right_injective h2)
    rw [this]

noncomputable def Phi {m : ℕ} (p : Fin (m+2) × Equiv.Perm (Fin (m+1))) : Equiv.Perm (Fin (m+2)) :=
  Equiv.ofBijective (psi p.1 p.2) (Finite.injective_iff_bijective.mp (psi_inj p.1 p.2))

theorem Phi_apply {m : ℕ} (p : Fin (m+2) × Equiv.Perm (Fin (m+1))) (i : Fin (m+2)) :
    Phi p i = psi p.1 p.2 i := rfl

theorem Phi_inj {m : ℕ} : Function.Injective (Phi (m := m)) := by
  intro p q h
  have h1 : ∀ i, psi p.1 p.2 i = psi q.1 q.2 i := fun i => by
    rw [← Phi_apply, ← Phi_apply, h]
  have hx : p.1 = q.1 := by
    have := h1 (Fin.last _)
    simpa [psi, Fin.snoc_last] using this
  have hτ : p.2 = q.2 := by
    ext j
    have := h1 (Fin.castSucc j)
    simp only [psi, Fin.snoc_castSucc] at this
    rw [hx] at this
    exact congrArg Fin.val (Fin.succAbove_right_injective this)
  exact Prod.ext hx hτ

theorem Phi_bij {m : ℕ} : Function.Bijective (Phi (m := m)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨Phi_inj, ?_⟩
  simp [Fintype.card_perm, Nat.factorial_succ]

/-- the monotone relabelling -/
def gx (x : ℕ) (v : ℕ) : ℕ := if v < x then v else v + 1

theorem gx_mono (x : ℕ) : StrictMono (gx x) := by
  intro a b hab
  unfold gx
  split_ifs <;> omega

theorem seq_psi_lt {m : ℕ} (x : Fin (m+2)) (τ : Equiv.Perm (Fin (m+1))) (i : ℕ) (hi : i ≤ m) :
    seqOf (psi x τ) i = gx x.val (seqOf τ i) := by
  have hi1 : i < m + 2 := by omega
  have hi2 : i < m + 1 := by omega
  have e : (⟨i, hi1⟩ : Fin (m+2)) = Fin.castSucc ⟨i, hi2⟩ := rfl
  simp only [seqOf, hi1, hi2, dite_true, psi]
  rw [e, Fin.snoc_castSucc, Fin.succAbove, gx]
  by_cases h : Fin.castSucc (τ ⟨i, hi2⟩) < x
  · have h' : ((τ ⟨i, hi2⟩ : ℕ)) < x.val := h
    simp [h, h']
  · have h2 : ¬ ((τ ⟨i, hi2⟩ : ℕ) < x.val) := by simpa [Fin.lt_def] using h
    simp [h, h2]

theorem seq_psi_last {m : ℕ} (x : Fin (m+2)) (τ : Equiv.Perm (Fin (m+1))) :
    seqOf (psi x τ) (m+1) = x.val := by
  have e : (⟨m+1, by omega⟩ : Fin (m+2)) = Fin.last (m+1) := rfl
  simp only [seqOf, show m + 1 < m + 2 by omega, dite_true, psi]
  rw [e, Fin.snoc_last]

end FenceCore

namespace FenceCore
open Finset

theorem pc_sum_range_le (N r A : ℕ) (hr : r < N) :
    ∑ x ∈ range N, (if x ≤ r then A else 0) = (r+1) * A := by
  rw [← Finset.sum_filter]
  have : (range N).filter (fun x => x ≤ r) = range (r+1) := by
    ext x; simp only [mem_filter, mem_range]; omega
  rw [this]; simp

theorem pc_sum_gt_const (N r A : ℕ) (hr : r < N) :
    ∑ x ∈ range N, (if r < x then A else 0) = (N - 1 - r) * A := by
  rw [← Finset.sum_filter]
  have : (range N).filter (fun x => r < x) = Ico (r+1) N := by
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  congr 1; omega

theorem pc_sum_gt_point (N r ρ T : ℕ) (hρ : ρ < N) :
    ∑ x ∈ range N, (if r < x then (if x = ρ then T else 0) else 0) = if r < ρ then T else 0 := by
  rw [Finset.sum_eq_single ρ]
  · by_cases h : r < ρ <;> simp [h]
  · intro b _ hb
    simp [hb]
  · intro h; simp at h; omega

theorem pc_sum_le_point (N r ρ T : ℕ) (hρ : ρ < N) :
    ∑ x ∈ range N, (if x ≤ r then (if x = ρ then T else 0) else 0) = if ρ ≤ r then T else 0 := by
  rw [Finset.sum_eq_single ρ]
  · by_cases h : ρ ≤ r <;> simp [h]
  · intro b _ hb
    simp [hb]
  · intro h; simp at h; omega

theorem pc_Icc1 (f : ℕ → ℕ) : ∀ ρ, ∑ r ∈ range ρ, f (r+1) = ∑ k ∈ Icc 1 ρ, f k
  | 0 => by simp
  | ρ+1 => by
    rw [Finset.sum_range_succ, pc_Icc1 f ρ, Finset.sum_Icc_succ_top (by omega)]

theorem pc_hi (f : ℕ → ℕ) (ρ N : ℕ) (h : ρ ≤ N) :
    ∑ r ∈ range N, (if r < ρ then f (r+1) else 0) = ∑ k ∈ Icc 1 ρ, f k := by
  rw [← pc_Icc1, ← Finset.sum_filter]
  congr 1
  ext x; simp only [mem_filter, mem_range]; omega

theorem pc_lo (f : ℕ → ℕ) (a : ℕ) : ∀ N, ∑ r ∈ range N, (if a ≤ r then f (r+1) else 0) = ∑ k ∈ Icc (a+1) N, f k
  | 0 => by simp
  | N+1 => by
    rw [Finset.sum_range_succ, pc_lo f a N]
    by_cases h : a ≤ N
    · rw [if_pos h, Finset.sum_Icc_succ_top (by omega)]
    · have e1 : Icc (a+1) N = ∅ := Finset.Icc_eq_empty (by omega)
      have e2 : Icc (a+1) (N+1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [if_neg h, add_zero, e1, e2]

/-- the coefficient (as a function of the old root value `r`) -/
def pcH (t : ℕ) (d : ℕ → Bool) (m r ρ : ℕ) : ℕ :=
  if d (m+1) then ((if ρ = r then (m+1-r) else 0) + (if ρ ≤ r then t else 0))
  else ((if ρ = r+1 then r+1 else 0) + (if r < ρ then t else 0))

theorem pc_inner (t : ℕ) (d : ℕ → Bool) (m r c ρ : ℕ) (hr : r < m+1) (hρ : ρ < m+2) :
    ∑ x ∈ range (m+2),
      (if (if d (m+1) then (if gx x r < x then (gx x r, c) else (x, c+1))
            else (if x < gx x r then (gx x r, c) else (x, c+1))).1 = ρ
       then t ^ (if d (m+1) then (if gx x r < x then (gx x r, c) else (x, c+1))
            else (if x < gx x r then (gx x r, c) else (x, c+1))).2 else 0)
      = t ^ c * pcH t d m r ρ := by
  unfold pcH
  cases hd : d (m+1)
  · simp only [Bool.false_eq_true, if_false]
    have e : ∀ x ∈ range (m+2),
        (if (if x < gx x r then (gx x r, c) else (x, c+1)).1 = ρ
          then t ^ (if x < gx x r then (gx x r, c) else (x, c+1)).2 else 0)
        = (if x ≤ r then (if r+1 = ρ then t^c else 0) else 0)
          + (if r < x then (if x = ρ then t^(c+1) else 0) else 0) := by
      intro x _
      unfold gx
      by_cases h : r < x
      · have h' : ¬ x ≤ r := by omega
        have h'' : ¬ x < r := by omega
        simp [h, h', h'']
      · have h' : x ≤ r := by omega
        have h'' : ¬ r < x := h
        simp [h', h'', show x < r + 1 by omega]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, pc_sum_range_le _ _ _ (by omega),
      pc_sum_gt_point _ _ _ _ hρ]
    by_cases h1 : ρ = r + 1 <;> by_cases h2 : r < ρ <;> simp [h1, h2, pow_succ] <;> ring_nf <;> omega
  · simp only [if_true]
    have e : ∀ x ∈ range (m+2),
        (if (if gx x r < x then (gx x r, c) else (x, c+1)).1 = ρ
          then t ^ (if gx x r < x then (gx x r, c) else (x, c+1)).2 else 0)
        = (if r < x then (if r = ρ then t^c else 0) else 0)
          + (if x ≤ r then (if x = ρ then t^(c+1) else 0) else 0) := by
      intro x _
      unfold gx
      by_cases h : r < x
      · have h' : ¬ x ≤ r := by omega
        simp [h, h']
      · have h' : x ≤ r := by omega
        simp [h, h', show ¬ (r + 1 < x) by omega]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, pc_sum_gt_const _ _ _ (by omega),
      pc_sum_le_point _ _ _ _ hρ]
    by_cases h1 : ρ = r <;> by_cases h2 : ρ ≤ r <;> simp [h1, h2, pow_succ] <;> ring_nf <;> omega

theorem pc_gst_step (d : ℕ → Bool) {m : ℕ} (x : Fin (m+2)) (τ : Equiv.Perm (Fin (m+1)))
    (r c : ℕ) (h : gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m = (r, c)) :
    gst d (seqOf (Phi (x, τ) : Fin (m+2) → Fin (m+2))) (m+1) =
      if d (m+1) then (if gx x.val r < x.val then (gx x.val r, c) else (x.val, c+1))
        else (if x.val < gx x.val r then (gx x.val r, c) else (x.val, c+1)) := by
  have hfun : (Phi (x, τ) : Fin (m+2) → Fin (m+2)) = psi x τ := funext (Phi_apply _)
  rw [hfun]
  have h1 : gst d (seqOf (psi x τ)) m = (gx x.val r, c) := by
    rw [gst_congr d _ (fun i => gx x.val (seqOf (τ : Fin (m+1) → Fin (m+1)) i)) m
      (fun i hi => seq_psi_lt x τ i hi)]
    rw [gst_mono d _ (gx x.val) (gx_mono _) m, h]
  simp only [gst, h1, seq_psi_last]

theorem pc_pt (g : ℕ → ℕ) (N ρ : ℕ) :
    ∑ r ∈ range N, (if ρ = r+1 then g (r+1) else 0) = if 1 ≤ ρ ∧ ρ ≤ N then g ρ else 0 := by
  by_cases h : 1 ≤ ρ ∧ ρ ≤ N
  · rw [if_pos h, Finset.sum_eq_single (ρ-1)]
    · have e : ρ - 1 + 1 = ρ := by omega
      rw [e]; simp
    · intro b _ hb
      have : ρ ≠ b+1 := by omega
      simp [this]
    · intro hn; simp at hn; omega
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro r hr
    simp at hr
    have : ρ ≠ r+1 := by omega
    simp [this]

theorem pc_final (t : ℕ) (d : ℕ → Bool) (m ρ : ℕ) (hρ : ρ < m+2) :
    ∑ r ∈ range (m+1), pcH t d m r ρ * adp t d m (r+1) = adp t d (m+1) (ρ+1) := by
  unfold pcH
  cases hd : d (m+1)
  · simp only [Bool.false_eq_true, if_false]
    have e1 : ∀ r ∈ range (m+1), ((if ρ = r+1 then r+1 else 0) + (if r < ρ then t else 0)) * adp t d m (r+1)
        = (if ρ = r+1 then (r+1) * adp t d m (r+1) else 0) + t * (if r < ρ then adp t d m (r+1) else 0) := by
      intro r _
      split_ifs <;> first | ring | (exfalso; omega)
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum,
      pc_hi _ ρ (m+1) (by omega)]
    have h2 : ∑ r ∈ range (m+1), (if ρ = r+1 then (r+1) * adp t d m (r+1) else 0)
        = if 1 ≤ ρ ∧ ρ ≤ m+1 then ρ * adp t d m ρ else 0 := pc_pt (fun k => k * adp t d m k) (m+1) ρ
    rw [h2, adp, hd]
    simp only [Bool.false_eq_true, if_false, Nat.add_sub_cancel]
    by_cases h : 1 ≤ ρ
    · have c1 : 2 ≤ ρ + 1 := by omega
      have c2 : ρ + 1 ≤ m + 2 := by omega
      have c3 : 1 ≤ ρ ∧ ρ ≤ m + 1 := ⟨h, by omega⟩
      simp [c1, c2, c3]
    · have c1 : ¬ (2 ≤ ρ + 1) := by omega
      have c3 : ¬ (1 ≤ ρ ∧ ρ ≤ m + 1) := by omega
      have c4 : ρ = 0 := by omega
      subst c4
      simp [c1, c3]
  · simp only [if_true]
    have e1 : ∀ r ∈ range (m+1), ((if ρ = r then m+1-r else 0) + (if ρ ≤ r then t else 0)) * adp t d m (r+1)
        = (if ρ = r then (m+1-r) * adp t d m (r+1) else 0) + t * (if ρ ≤ r then adp t d m (r+1) else 0) := by
      intro r _
      split_ifs <;> first | ring | (exfalso; omega)
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, pc_lo _ ρ (m+1),
      Finset.sum_ite_eq]
    rw [adp, hd]
    simp only [if_true, Finset.mem_range]
    by_cases h : ρ < m + 1
    · have c3 : 1 ≤ ρ + 1 ∧ ρ + 1 ≤ m + 1 := ⟨by omega, by omega⟩
      simp [h, c3]
      ring
    · have c3 : ¬ (1 ≤ ρ + 1 ∧ ρ + 1 ≤ m + 1) := by omega
      have e2 : Icc (ρ+1) (m+1) = ∅ := Finset.Icc_eq_empty (by omega)
      have e3 : ¬ ρ ≤ m := by omega
      simp [h, c3, e2, e3]

def pcF (t : ℕ) (d : ℕ → Bool) (m r c ρ : ℕ) (x : ℕ) : ℕ :=
  if (if d (m+1) then (if gx x r < x then (gx x r, c) else (x, c+1))
        else (if x < gx x r then (gx x r, c) else (x, c+1))).1 = ρ
   then t ^ (if d (m+1) then (if gx x r < x then (gx x r, c) else (x, c+1))
        else (if x < gx x r then (gx x r, c) else (x, c+1))).2 else 0

theorem pc_inner' (t : ℕ) (d : ℕ → Bool) (m r c ρ : ℕ) (hr : r < m+1) (hρ : ρ < m+2) :
    ∑ x ∈ range (m+2), pcF t d m r c ρ x = t ^ c * pcH t d m r ρ :=
  pc_inner t d m r c ρ hr hρ

theorem pc_perm_sum (t : ℕ) (d : ℕ → Bool) : ∀ (m r : ℕ), r < m+1 →
    ∑ σ : Equiv.Perm (Fin (m+1)),
      (if (gst d (seqOf (σ : Fin (m+1) → Fin (m+1))) m).1 = r
        then t ^ (gst d (seqOf (σ : Fin (m+1) → Fin (m+1))) m).2 else 0) = adp t d m (r+1) := by
  intro m
  induction m with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    have : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [this, sum_singleton]
    simp [gst, seqOf, adp]
  | succ m ih =>
    intro ρ hρ
    set F : Equiv.Perm (Fin (m+2)) → ℕ := fun σ =>
      (if (gst d (seqOf (σ : Fin (m+2) → Fin (m+2))) (m+1)).1 = ρ
        then t ^ (gst d (seqOf (σ : Fin (m+2) → Fin (m+2))) (m+1)).2 else 0) with hF
    have key := Fintype.sum_bijective (Phi (m := m)) Phi_bij (fun p => F (Phi p)) F (fun p => rfl)
    show ∑ σ, F σ = _
    rw [← key, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ τ : Equiv.Perm (Fin (m+1)),
        ∑ x : Fin (m+2), F (Phi (x, τ)) =
          t ^ (gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).2 *
            pcH t d m (gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).1 ρ := by
      intro τ
      have hr : (gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).1 < m+1 :=
        gst_root_lt d _ (m+1) (fun i => by
          unfold seqOf; split_ifs with h
          · exact (τ ⟨i, h⟩).2
          · omega) m
      rcases hg : gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m with ⟨r, c⟩
      rw [hg] at hr
      show ∑ x : Fin (m+2), F (Phi (x, τ)) = t ^ c * pcH t d m r ρ
      have hx : ∀ x : Fin (m+2), F (Phi (x, τ)) = pcF t d m r c ρ x.val := by
        intro x
        simp only [hF, pcF]
        rw [pc_gst_step d x τ r c hg]
      rw [Finset.sum_congr rfl (fun x _ => hx x), Fin.sum_univ_eq_sum_range (pcF t d m r c ρ) (m+2)]
      exact pc_inner' t d m r c ρ hr hρ
    have hrt : ∀ τ : Equiv.Perm (Fin (m+1)), (gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).1 < m+1 := by
      intro τ
      exact gst_root_lt d _ (m+1) (fun i => by
        unfold seqOf; split_ifs with h
        · exact (τ ⟨i, h⟩).2
        · omega) m
    have hexp : ∀ τ : Equiv.Perm (Fin (m+1)),
        t ^ (gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).2 *
            pcH t d m (gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).1 ρ
        = ∑ r ∈ range (m+1), pcH t d m r ρ *
            (if (gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).1 = r
              then t ^ (gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).2 else 0) := by
      intro τ
      rw [Finset.sum_eq_single ((gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).1)]
      · simp [mul_comm]
      · intro b _ hb
        have : (gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).1 ≠ b := fun h => hb h.symm
        simp [this]
      · intro h; exact absurd (mem_range.mpr (hrt τ)) h
    rw [Finset.sum_congr rfl (fun τ _ => hinner τ), Finset.sum_congr rfl (fun τ _ => hexp τ),
      Finset.sum_comm]
    have h3 : ∀ r ∈ range (m+1), ∑ τ : Equiv.Perm (Fin (m+1)), pcH t d m r ρ *
        (if (gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).1 = r
          then t ^ (gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).2 else 0)
        = pcH t d m r ρ * adp t d m (r+1) := by
      intro r hr
      rw [← Finset.mul_sum, ih r (mem_range.mp hr)]
    rw [Finset.sum_congr rfl h3]
    exact pc_final t d m ρ hρ

theorem pc_total (t : ℕ) (d : ℕ → Bool) (m : ℕ) :
    ∑ σ : Equiv.Perm (Fin (m+1)), t ^ (gst d (seqOf (σ : Fin (m+1) → Fin (m+1))) m).2
      = ∑ k ∈ Icc 1 (m+1), adp t d m k := by
  have hrt : ∀ τ : Equiv.Perm (Fin (m+1)), (gst d (seqOf (τ : Fin (m+1) → Fin (m+1))) m).1 < m+1 := by
    intro τ
    exact gst_root_lt d _ (m+1) (fun i => by
      unfold seqOf; split_ifs with h
      · exact (τ ⟨i, h⟩).2
      · omega) m
  have h1 : ∀ σ : Equiv.Perm (Fin (m+1)), t ^ (gst d (seqOf (σ : Fin (m+1) → Fin (m+1))) m).2
      = ∑ r ∈ range (m+1), (if (gst d (seqOf (σ : Fin (m+1) → Fin (m+1))) m).1 = r
          then t ^ (gst d (seqOf (σ : Fin (m+1) → Fin (m+1))) m).2 else 0) := by
    intro σ
    rw [Finset.sum_ite_eq]
    simp [hrt σ]
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ), Finset.sum_comm,
    Finset.sum_congr rfl (fun r hr => pc_perm_sum t d m r (mem_range.mp hr))]
  exact pc_Icc1 (adp t d m) (m+1)

end FenceCore


namespace FenceCore
open Finset Classical

/-- adjacent constraints for a map `f` on the fence of `N` elements -/
def adjOK (t : ℕ) (d : ℕ → Bool) {N : ℕ} (f : Fin N → Fin t) : Prop :=
  ∀ i (h : i + 1 < N), (d (i+1) = true → f ⟨i+1, h⟩ ≤ f ⟨i, by omega⟩) ∧
    (d (i+1) = false → f ⟨i, by omega⟩ ≤ f ⟨i+1, h⟩)

noncomputable def Cnt (t : ℕ) (d : ℕ → Bool) (m w : ℕ) : ℕ :=
  ((univ : Finset (Fin (m+1) → Fin t)).filter
    (fun f => adjOK t d f ∧ (f (Fin.last m)).val + 1 = w)).card

theorem adjOK_snoc (t : ℕ) (d : ℕ → Bool) {m : ℕ} (g : Fin (m+1) → Fin t) (a : Fin t) :
    adjOK t d (Fin.snoc (α := fun _ => Fin t) g a : Fin (m+2) → Fin t) ↔
      adjOK t d g ∧ ((d (m+1) = true → a ≤ g (Fin.last m)) ∧ (d (m+1) = false → g (Fin.last m) ≤ a)) := by
  have hl : ∀ i (h : i < m+1), (Fin.snoc (α := fun _ => Fin t) g a : Fin (m+2) → Fin t) ⟨i, by omega⟩ = g ⟨i, h⟩ := by
    intro i h; simp [Fin.snoc, h]
  have hn : (Fin.snoc (α := fun _ => Fin t) g a : Fin (m+2) → Fin t) ⟨m+1, by omega⟩ = a := by
    simp [Fin.snoc]
  constructor
  · intro H
    refine ⟨fun i h => ?_, ?_⟩
    · have := H i (by omega)
      rw [hl i (by omega), hl (i+1) h] at this
      exact this
    · have := H m (by omega)
      rw [hl m (by omega), hn] at this
      exact this
  · rintro ⟨H1, H2⟩ i h
    by_cases hi : i + 1 < m + 1
    · have := H1 i hi
      rw [hl i (by omega), hl (i+1) hi]
      exact this
    · have hi' : i = m := by omega
      subst hi'
      rw [hl i (by omega), hn]
      exact H2

theorem Cnt_zero (t : ℕ) (d : ℕ → Bool) (w : ℕ) :
    Cnt t d 0 w = if 1 ≤ w ∧ w ≤ t then 1 else 0 := by
  unfold Cnt
  by_cases hw : 1 ≤ w ∧ w ≤ t
  · rw [if_pos hw]
    rw [Finset.card_eq_one]
    refine ⟨fun _ => ⟨w-1, by omega⟩, ?_⟩
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨_, h2⟩
      funext i
      have : i = Fin.last 0 := Fin.ext (by have := i.2; simp [Fin.last])
      subst this
      apply Fin.ext
      simp only
      omega
    · intro h
      subst h
      refine ⟨fun i h => by omega, ?_⟩
      simp only [Fin.last]
      omega
  · rw [if_neg hw]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ ⟨_, h2⟩
    have := (f (Fin.last 0)).2
    omega

theorem Cnt_succ (t : ℕ) (d : ℕ → Bool) (m w : ℕ) :
    Cnt t d (m+1) w = (if 1 ≤ w ∧ w ≤ t then
      (if d (m+1) then ∑ v ∈ Icc w t, Cnt t d m v else ∑ v ∈ Icc 1 w, Cnt t d m v) else 0) := by
  by_cases hw : 1 ≤ w ∧ w ≤ t
  · rw [if_pos hw]
    set a : Fin t := ⟨w-1, by omega⟩ with ha
    have ha' : a.val + 1 = w := by simp [ha]; omega
    set V : Finset ℕ := if d (m+1) then Icc w t else Icc 1 w with hV
    set T : Finset (Fin (m+1) → Fin t) := (univ : Finset (Fin (m+1) → Fin t)).filter
      (fun g => adjOK t d g ∧ ((d (m+1) = true → a ≤ g (Fin.last m)) ∧
        (d (m+1) = false → g (Fin.last m) ≤ a))) with hT
    have memT : ∀ g, g ∈ T ↔ (adjOK t d g ∧ ((d (m+1) = true → a ≤ g (Fin.last m)) ∧
        (d (m+1) = false → g (Fin.last m) ≤ a))) := by
      intro g; simp [hT]
    have step1 : Cnt t d (m+1) w = T.card := by
      unfold Cnt
      apply Finset.card_nbij' (fun f => Fin.init f) (fun g => Fin.snoc (α := fun _ => Fin t) g a)
      · intro f hf
        simp only [mem_filter, mem_univ, true_and, mem_coe] at hf
        rw [mem_coe, memT]
        have hlast : f (Fin.last (m+1)) = a := by
          apply Fin.ext; omega
        have := (Fin.snoc_init_self f)
        rw [hlast] at this
        have h2 := hf.1
        rw [← this] at h2
        rw [adjOK_snoc] at h2
        refine ⟨h2.1, ?_⟩
        simpa [Fin.init] using h2.2
      · intro g hg
        rw [mem_coe, memT] at hg
        simp only [mem_filter, mem_univ, true_and, mem_coe]
        refine ⟨(adjOK_snoc t d g a).mpr hg, ?_⟩
        simp [Fin.snoc_last, ha']
      · intro f hf
        simp only [mem_filter, mem_univ, true_and, mem_coe] at hf
        have hlast : f (Fin.last (m+1)) = a := by
          apply Fin.ext; omega
        have := (Fin.snoc_init_self f)
        rw [hlast] at this
        exact this
      · intro g _
        simp
    have step2 : T.card = ∑ v ∈ V, Cnt t d m v := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (m+1) → Fin t => (g (Fin.last m)).val + 1)
        (t := V)]
      · apply Finset.sum_congr rfl
        intro v hv
        unfold Cnt
        congr 1
        ext g
        simp only [mem_filter, mem_univ, true_and, memT]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          refine ⟨⟨h1, ?_⟩, h3⟩
          rw [hV] at hv
          cases hd : d (m+1)
          · simp only [hd, Bool.false_eq_true, if_false, mem_Icc] at hv
            refine ⟨fun h => by simp at h, fun _ => ?_⟩
            rw [Fin.le_def]; omega
          · simp only [hd, if_true, mem_Icc] at hv
            refine ⟨fun _ => ?_, fun h => by simp at h⟩
            rw [Fin.le_def]; omega
      · intro g hg
        rw [mem_coe, memT] at hg
        simp only [mem_coe]
        show (g (Fin.last m)).val + 1 ∈ V
        rw [hV]
        cases hd : d (m+1)
        · simp only [hd, Bool.false_eq_true, if_false, mem_Icc]
          have := hg.2.2 hd
          rw [Fin.le_def] at this
          have h2 := (g (Fin.last m)).2
          omega
        · simp only [hd, if_true, mem_Icc]
          have := hg.2.1 hd
          rw [Fin.le_def] at this
          have h2 := (g (Fin.last m)).2
          omega
    rw [step1, step2, hV]
    split_ifs <;> rfl
  · rw [if_neg hw]
    unfold Cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ ⟨_, h2⟩
    have := (f (Fin.last (m+1))).2
    omega

theorem Cnt_eq_Wdp (t : ℕ) (d : ℕ → Bool) : ∀ m w, Cnt t d m w = Wdp t d m w
  | 0, w => by rw [Cnt_zero]; rfl
  | m+1, w => by
    rw [Cnt_succ]
    unfold Wdp
    simp only [Cnt_eq_Wdp t d m]

theorem card_adjOK (t : ℕ) (d : ℕ → Bool) (m : ℕ) :
    ((univ : Finset (Fin (m+1) → Fin t)).filter (fun f => adjOK t d f)).card
      = ∑ w ∈ Icc 1 t, Wdp t d m w := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (m+1) → Fin t => (g (Fin.last m)).val + 1)
    (t := Icc 1 t)]
  · apply Finset.sum_congr rfl
    intro w _
    rw [← Cnt_eq_Wdp]
    unfold Cnt
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and]
  · intro g _
    have := (g (Fin.last m)).2
    simp only [mem_coe, mem_Icc]
    omega

end FenceCore


namespace FenceCore
open Finset Classical OMA.S_arxiv_2607_11225

def dOf (D : Finset ℕ) : ℕ → Bool := fun i => decide (i + 1 ∈ D)

theorem dOf_iff {n : ℕ} (D : Finset ℕ) (x : Fin n) : IsDescent D x ↔ dOf D x.val = true := by
  simp [IsDescent, dOf]

/-- positional greedy: (root position, block count) -/
def gp (d : ℕ → Bool) (s : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | i+1 =>
    if d (i+1) then
      (if s (gp d s i).1 < s (i+1) then gp d s i else (i+1, (gp d s i).2 + 1))
    else
      (if s (i+1) < s (gp d s i).1 then gp d s i else (i+1, (gp d s i).2 + 1))

theorem gst_eq_gp (d : ℕ → Bool) (s : ℕ → ℕ) (m : ℕ) :
    gst d s m = (s (gp d s m).1, (gp d s m).2) := by
  induction m with
  | zero => simp [gst, gp]
  | succ m ih =>
    cases hd : d (m+1)
    · simp only [gst, gp, hd, ih, Bool.false_eq_true, if_false]
      by_cases h : s (m + 1) < s (gp d s m).1 <;> simp [h]
    · simp only [gst, gp, hd, ih, if_true]
      by_cases h : s (gp d s m).1 < s (m + 1) <;> simp [h]

/-- the join condition at step `i+1` -/
def JJ (d : ℕ → Bool) (s : ℕ → ℕ) (i : ℕ) : Prop :=
  (d (i+1) = true → s (gp d s i).1 < s (i+1)) ∧ (d (i+1) = false → s (i+1) < s (gp d s i).1)

theorem gp_join (d s i) (h : JJ d s i) : gp d s (i+1) = gp d s i := by
  cases hd : d (i+1)
  · have := h.2 hd
    simp [gp, hd, this]
  · have := h.1 hd
    simp [gp, hd, this]

theorem gp_new (d s i) (h : ¬ JJ d s i) : gp d s (i+1) = (i+1, (gp d s i).2 + 1) := by
  cases hd : d (i+1)
  · have : ¬ s (i+1) < s (gp d s i).1 := fun h' => h ⟨fun h2 => by simp [hd] at h2, fun _ => h'⟩
    simp [gp, hd, this]
  · have : ¬ s (gp d s i).1 < s (i+1) := fun h' => h ⟨fun _ => h', fun h2 => by simp [hd] at h2⟩
    simp [gp, hd, this]

theorem rt_le (d s) : ∀ i, (gp d s i).1 ≤ i
  | 0 => by simp [gp]
  | i+1 => by
    by_cases h : JJ d s i
    · rw [gp_join d s i h]; have := rt_le d s i; omega
    · rw [gp_new d s i h]

theorem rt_mono (d s) (i j : ℕ) (h : i ≤ j) : (gp d s i).1 ≤ (gp d s j).1 := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    by_cases hj : JJ d s j
    · rw [gp_join d s j hj]; exact ih
    · rw [gp_new d s j hj]; have := rt_le d s j; simp only; omega

theorem rt_idem (d s) : ∀ i, (gp d s (gp d s i).1).1 = (gp d s i).1
  | 0 => by simp [gp]
  | i+1 => by
    by_cases h : JJ d s i
    · rw [gp_join d s i h]; exact rt_idem d s i
    · rw [gp_new d s i h]
      show (gp d s (i+1)).1 = i+1
      rw [gp_new d s i h]

theorem cnt_eq_card (d s) : ∀ m, (gp d s m).2 = ((range (m+1)).image (fun i => (gp d s i).1)).card
  | 0 => by simp [gp]
  | m+1 => by
    have e : (range (m+2)).image (fun i => (gp d s i).1) =
        insert (gp d s (m+1)).1 ((range (m+1)).image (fun i => (gp d s i).1)) := by
      ext x; simp only [mem_image, mem_range, mem_insert]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases h : i = m+1
        · left; rw [h]
        · right; exact ⟨i, by omega, rfl⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨m+1, by omega, rfl⟩
        · exact ⟨i, by omega, rfl⟩
    rw [e]
    by_cases h : JJ d s m
    · rw [gp_join d s m h]
      rw [Finset.insert_eq_of_mem]
      · exact cnt_eq_card d s m
      · simp only [mem_image, mem_range]; exact ⟨m, by omega, rfl⟩
    · rw [gp_new d s m h, Finset.card_insert_of_notMem]
      · simp only; rw [cnt_eq_card d s m]
      · simp only [mem_image, mem_range, not_exists, not_and]
        intro i hi
        have := rt_le d s i
        omega

theorem notJJ_label (d s i) (hinj : ∀ a b, a ≤ i + 1 → b ≤ i + 1 → s a = s b → a = b) (h : ¬ JJ d s i) :
    (d (i+1) = false → s (gp d s i).1 < s (i+1)) ∧ (d (i+1) = true → s (i+1) < s (gp d s i).1) := by
  have hr := rt_le d s i
  have hne : s (gp d s i).1 ≠ s (i+1) := fun h' => by
    have := hinj _ _ (by omega) (le_refl _) h'; omega
  constructor
  · intro hd
    by_contra hc
    exact h ⟨fun h2 => by simp [hd] at h2, fun _ => lt_of_le_of_ne (not_lt.mp hc) hne.symm⟩
  · intro hd
    by_contra hc
    exact h ⟨fun _ => lt_of_le_of_ne (not_lt.mp hc) hne, fun h2 => by simp [hd] at h2⟩

theorem chain_asc (d s) (N : ℕ) (hinj : ∀ a b, a ≤ N → b ≤ N → s a = s b → a = b) (y : ℕ) :
    ∀ k, y ≤ k → k ≤ N → (∀ i, y ≤ i → i < k → d (i+1) = false) →
      s (gp d s y).1 ≤ s (gp d s k).1 ∧ ((gp d s y).1 ≠ (gp d s k).1 → s (gp d s y).1 < s (gp d s k).1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _ _; exact ⟨le_rfl, fun h => absurd rfl h⟩
  | succ k hyk ih =>
    intro hkN hall
    have ih' := ih (by omega) (fun i h1 h2 => hall i h1 (by omega))
    have hdk : d (k+1) = false := hall k hyk (by omega)
    by_cases hj : JJ d s k
    · rw [gp_join d s k hj]; exact ih'
    · rw [gp_new d s k hj]
      have := (notJJ_label d s k (fun a b ha hb h => hinj a b (by omega) (by omega) h) hj).1 hdk
      simp only
      have h2 : s (gp d s y).1 < s (k+1) := lt_of_le_of_lt ih'.1 this
      exact ⟨h2.le, fun _ => h2⟩

theorem chain_desc (d s) (N : ℕ) (hinj : ∀ a b, a ≤ N → b ≤ N → s a = s b → a = b) (z : ℕ) :
    ∀ k, z ≤ k → k ≤ N → (∀ i, z ≤ i → i < k → d (i+1) = true) →
      s (gp d s k).1 ≤ s (gp d s z).1 ∧ ((gp d s z).1 ≠ (gp d s k).1 → s (gp d s k).1 < s (gp d s z).1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _ _; exact ⟨le_rfl, fun h => absurd rfl h⟩
  | succ k hyk ih =>
    intro hkN hall
    have ih' := ih (by omega) (fun i h1 h2 => hall i h1 (by omega))
    have hdk : d (k+1) = true := hall k hyk (by omega)
    by_cases hj : JJ d s k
    · rw [gp_join d s k hj]; exact ih'
    · rw [gp_new d s k hj]
      have := (notJJ_label d s k (fun a b ha hb h => hinj a b (by omega) (by omega) h) hj).2 hdk
      simp only
      have h2 : s (k+1) < s (gp d s z).1 := lt_of_lt_of_le this ih'.1
      exact ⟨h2.le, fun _ => h2⟩

theorem PLE_char (D : Finset ℕ) {n : ℕ} {x y : Fin n} (h : PLE D x y) :
    x = y ∨ (x.val < y.val ∧ ∀ i, x.val ≤ i → i < y.val → dOf D (i+1) = false) ∨
      (y.val < x.val ∧ ∀ i, y.val ≤ i → i < x.val → dOf D (i+1) = true) := by
  induction h with
  | refl => left; rfl
  | tail hxy hc ih =>
    rename_i b c
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd : dOf D (b.val+1) = false := by
        have h3 : ¬ (dOf D c.val = true) := fun h => h2 ((dOf_iff D c).2 h)
        rw [h1] at h3
        simpa using h3
      rcases ih with rfl | ⟨hlt, hall⟩ | ⟨hlt, hall⟩
      · right; left
        refine ⟨by omega, fun i hi1 hi2 => ?_⟩
        have : i = x.val := by omega
        rw [this]; exact hd
      · right; left
        refine ⟨by omega, fun i hi1 hi2 => ?_⟩
        by_cases hi : i < b.val
        · exact hall i hi1 hi
        · have : i = b.val := by omega
          rw [this]; exact hd
      · exfalso
        have := hall b.val le_rfl hlt
        rw [hd] at this
        simp at this
    · have hd : dOf D (c.val+1) = true := by
        have h3 := (dOf_iff D b).1 h2
        rw [h1] at h3
        exact h3
      rcases ih with rfl | ⟨hlt, hall⟩ | ⟨hlt, hall⟩
      · right; right
        refine ⟨by omega, fun i hi1 hi2 => ?_⟩
        have : i = c.val := by omega
        rw [this]; exact hd
      · exfalso
        have := hall c.val (by omega) (by omega)
        rw [hd] at this
        simp at this
      · right; right
        refine ⟨by omega, fun i hi1 hi2 => ?_⟩
        by_cases hi : i < b.val
        · have : i = c.val := by omega
          rw [this]; exact hd
        · exact hall i (by omega) hi2

end FenceCore


namespace FenceCore
open Finset Classical OMA.S_arxiv_2607_11225

variable {n : ℕ}

abbrev sq (σ : Equiv.Perm (Fin n)) : ℕ → ℕ := seqOf (σ : Fin n → Fin n)

theorem sq_val (σ : Equiv.Perm (Fin n)) (x : Fin n) : sq σ x.val = (σ x).val := by
  simp [sq, seqOf, x.2]

theorem sq_inj (σ : Equiv.Perm (Fin n)) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : sq σ i = sq σ j) : i = j := by
  have h1 := sq_val σ ⟨i, hi⟩
  have h2 := sq_val σ ⟨j, hj⟩
  simp only at h1 h2
  rw [h1, h2] at h
  have := σ.injective (Fin.ext h)
  simpa using congrArg Fin.val this

def rtF (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ := (gp (dOf D) (sq σ) i.val).1

theorem rtF_lt (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : rtF D σ i < n :=
  lt_of_le_of_lt (rt_le _ _ _) i.2

def rtEl (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Fin n := ⟨rtF D σ i, rtF_lt D σ i⟩

theorem rtF_rtEl (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rtF D σ (rtEl D σ i) = rtF D σ i := by
  unfold rtF rtEl
  exact rt_idem _ _ _

theorem rtF_le (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : rtF D σ i ≤ i.val :=
  rt_le _ _ _

theorem rtF_mono (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) {a b : Fin n} (h : a ≤ b) :
    rtF D σ a ≤ rtF D σ b :=
  rt_mono _ _ _ _ h

noncomputable def greedyPart (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofSetoid (Setoid.ker (rtF D σ))

theorem greedy_Hg (D : Finset ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    j ∈ (greedyPart D σ).part i ↔ rtF D σ i = rtF D σ j := by
  unfold greedyPart
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact Iff.rfl

theorem parts_form (Q : Finpartition (Finset.univ : Finset (Fin n))) {B : Finset (Fin n)}
    (hB : B ∈ Q.parts) : ∃ i, B = Q.part i := by
  obtain ⟨a, ha⟩ := Q.nonempty_of_mem_parts hB
  exact ⟨a, (Q.part_eq_of_mem hB ha).symm⟩

theorem block_of_Hg (D : Finset ℕ) (σ : Equiv.Perm (Fin n))
    (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (Hg : ∀ i j : Fin n, j ∈ Q.part i ↔ rtF D σ i = rtF D σ j) :
    ∀ B ∈ Q.parts, IsBlock D σ B := by
  intro B hB
  obtain ⟨i, rfl⟩ := parts_form Q hB
  refine ⟨⟨i, (Hg i i).2 rfl⟩, ?_, ?_⟩
  · intro a ha c hc b hab hbc
    rw [Hg] at ha hc ⊢
    have h1 := rtF_mono D σ hab
    have h2 := rtF_mono D σ hbc
    omega
  · refine ⟨rtEl D σ i, (Hg i _).2 (rtF_rtEl D σ i).symm, ?_, ?_⟩
    · intro y hy
      rw [Hg] at hy
      show rtF D σ i ≤ y.val
      rw [hy]; exact rtF_le D σ y
    · intro y hy hne
      rw [Hg] at hy
      have hy0 : y.val ≠ 0 := by
        intro h0
        apply hne
        apply Fin.ext
        have := rtF_le D σ y
        show y.val = rtF D σ i
        omega
      obtain ⟨j, hj⟩ : ∃ j, y.val = j + 1 := ⟨y.val - 1, by omega⟩
      have hrt : (gp (dOf D) (sq σ) (j+1)).1 = rtF D σ i := by
        have := hy.symm
        unfold rtF at this
        rw [hj] at this
        exact this
      have hJ : JJ (dOf D) (sq σ) j := by
        by_contra hnot
        have := gp_new _ _ j hnot
        rw [this] at hrt
        apply hne
        apply Fin.ext
        show y.val = rtF D σ i
        simp only at hrt
        omega
      rw [gp_join _ _ j hJ] at hrt
      have hx : (rtEl D σ i).val = (gp (dOf D) (sq σ) j).1 := by
        show rtF D σ i = _
        exact hrt.symm
      have ls1 : sq σ y.val = (σ y).val := sq_val σ y
      have ls2 : sq σ (rtEl D σ i).val = (σ (rtEl D σ i)).val := sq_val σ _
      rw [hj] at ls1
      rw [hx] at ls2
      constructor
      · intro hnd
        have hd : dOf D (j+1) = false := by
          have : ¬ (dOf D y.val = true) := fun h => hnd ((dOf_iff D y).2 h)
          rw [hj] at this; simpa using this
        have := hJ.2 hd
        rw [ls1, ls2] at this
        exact this
      · intro hd
        have hd' : dOf D (j+1) = true := by
          have := (dOf_iff D y).1 hd
          rw [hj] at this; exact this
        have := hJ.1 hd'
        rw [ls1, ls2] at this
        exact this

theorem root_eq (D : Finset ℕ) (σ : Equiv.Perm (Fin n))
    (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (Hg : ∀ i j : Fin n, j ∈ Q.part i ↔ rtF D σ i = rtF D σ j)
    (y x : Fin n) (hx : x ∈ Q.part y) (hmin : ∀ w ∈ Q.part y, x ≤ w) : x.val = rtF D σ y := by
  have h1 : rtF D σ y = rtF D σ x := (Hg y x).1 hx
  have h2 : rtEl D σ y ∈ Q.part y := (Hg y _).2 (rtF_rtEl D σ y).symm
  have h3 := hmin _ h2
  have h4 := rtF_le D σ x
  have h5 : x.val ≤ rtF D σ y := h3
  omega

theorem valid_of_Hg (D : Finset ℕ) (σ : Equiv.Perm (Fin n))
    (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (Hg : ∀ i j : Fin n, j ∈ Q.part i ↔ rtF D σ i = rtF D σ j) :
    IsValidBlockPartition D σ Q := by
  refine ⟨block_of_Hg D σ Q Hg, ?_⟩
  intro B hB C hC hBC ⟨y, hy, z, hz, hyz⟩ x hx x' hx' hmin hmin'
  have hBy : Q.part y = B := Q.part_eq_of_mem hB hy
  have hCz : Q.part z = C := Q.part_eq_of_mem hC hz
  have hne : rtF D σ y ≠ rtF D σ z := by
    intro h
    apply hBC
    rw [← hBy, ← hCz]
    have : z ∈ Q.part y := (Hg y z).2 h
    exact (Q.part_eq_of_mem (Q.part_mem.2 (mem_univ y)) this).symm
  have hxB : x ∈ Q.part y := by rw [hBy]; exact hx
  have hmB : ∀ w ∈ Q.part y, x ≤ w := by rw [hBy]; exact hmin
  have hxC : x' ∈ Q.part z := by rw [hCz]; exact hx'
  have hmC : ∀ w ∈ Q.part z, x' ≤ w := by rw [hCz]; exact hmin'
  have e1 := root_eq D σ Q Hg y x hxB hmB
  have e2 := root_eq D σ Q Hg z x' hxC hmC
  have l1 : (σ x).val = sq σ (rtF D σ y) := by rw [← e1, sq_val]
  have l2 : (σ x').val = sq σ (rtF D σ z) := by rw [← e2, sq_val]
  show σ x < σ x'
  rw [Fin.lt_def, l1, l2]
  have hn : 0 < n := Fin.pos y
  have hinj : ∀ a b, a ≤ n-1 → b ≤ n-1 → sq σ a = sq σ b → a = b :=
    fun a b ha hb h => sq_inj σ (by omega) (by omega) h
  rcases PLE_char D hyz.1 with h | ⟨hlt, hall⟩ | ⟨hlt, hall⟩
  · exact absurd h hyz.2
  · have := (chain_asc (dOf D) (sq σ) (n-1) hinj y.val z.val hlt.le (by have := z.2; omega) hall).2
    exact this hne
  · have := (chain_desc (dOf D) (sq σ) (n-1) hinj z.val y.val hlt.le (by have := y.2; omega) hall).2
    exact this (fun h => hne h.symm)

theorem root_claim (D : Finset ℕ) (σ : Equiv.Perm (Fin n))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) (hv : IsValidBlockPartition D σ Q) :
    ∀ i (hi : i < n) (x : Fin n), x ∈ Q.part ⟨i, hi⟩ → (∀ w ∈ Q.part ⟨i, hi⟩, x ≤ w) →
      x.val = (gp (dOf D) (sq σ) i).1 := by
  intro i
  induction i with
  | zero =>
    intro hi x hx hmin
    have h0 : x.val ≤ 0 := hmin ⟨0, hi⟩ (Q.mem_part (mem_univ _))
    simp only [gp]
    omega
  | succ i ih =>
    intro hi x hx hmin
    have hi' : i < n := by omega
    have hB : Q.part ⟨i, hi'⟩ ∈ Q.parts := Q.part_mem.2 (mem_univ _)
    have hB' : Q.part ⟨i+1, hi⟩ ∈ Q.parts := Q.part_mem.2 (mem_univ _)
    obtain ⟨hne, hint, xB, hxB, hminB, hcond⟩ := hv.1 _ hB
    obtain ⟨hne', hint', _⟩ := hv.1 _ hB'
    have ihB := ih hi' xB hxB hminB
    have hrt_le := rt_le (dOf D) (sq σ) i
    by_cases hBB : Q.part ⟨i, hi'⟩ = Q.part ⟨i+1, hi⟩
    · have hyB : (⟨i+1, hi⟩ : Fin n) ∈ Q.part ⟨i, hi'⟩ := by
        rw [hBB]; exact Q.mem_part (mem_univ _)
      have hxB' : xB ∈ Q.part ⟨i+1, hi⟩ := by rw [← hBB]; exact hxB
      have hx' : x ∈ Q.part ⟨i, hi'⟩ := by rw [hBB]; exact hx
      have hxx : x = xB := le_antisymm (hmin xB hxB') (hminB x hx')
      have hyne : (⟨i+1, hi⟩ : Fin n) ≠ xB := by
        intro h
        have : xB.val = i + 1 := by rw [← h]
        omega
      have hc := hcond _ hyB hyne
      have l1 := sq_val σ xB
      have l2 := sq_val σ ⟨i+1, hi⟩
      rw [ihB] at l1
      simp only at l2
      have hJ : JJ (dOf D) (sq σ) i := by
        constructor
        · intro hd
          have := hc.2 ((dOf_iff D ⟨i+1, hi⟩).2 hd)
          rw [Fin.lt_def, ← l1, ← l2] at this
          exact this
        · intro hd
          have := hc.1 (fun h => by have := (dOf_iff D ⟨i+1, hi⟩).1 h; simp [hd] at this)
          rw [Fin.lt_def, ← l1, ← l2] at this
          exact this
      rw [gp_join _ _ i hJ, ← ihB, hxx]
    · have hx1 : x.val ≤ i + 1 := hmin ⟨i+1, hi⟩ (Q.mem_part (mem_univ _))
      have hxeq : x.val = i + 1 := by
        by_contra hne2
        have hxle : x.val ≤ i := by omega
        have hmem : (⟨i, hi'⟩ : Fin n) ∈ Q.part ⟨i+1, hi⟩ :=
          hint' x hx ⟨i+1, hi⟩ (Q.mem_part (mem_univ _)) ⟨i, hi'⟩ hxle (by show i ≤ i + 1; omega)
        exact hBB (Q.part_eq_of_mem hB' hmem)
      have l1 := sq_val σ xB
      have l2 := sq_val σ x
      rw [ihB] at l1
      rw [hxeq] at l2
      have hnot : ¬ JJ (dOf D) (sq σ) i := by
        intro hJ
        cases hd : dOf D (i+1)
        · have hlt := hJ.2 hd
          have hc : Cover D (⟨i, hi'⟩ : Fin n) ⟨i+1, hi⟩ :=
            Or.inl ⟨rfl, fun h => by have := (dOf_iff D _).1 h; simp [hd] at this⟩
          have hplt : PLT D (⟨i, hi'⟩ : Fin n) ⟨i+1, hi⟩ :=
            ⟨Relation.ReflTransGen.single hc, fun h => by have := congrArg Fin.val h; simp at this⟩
          have hxm := hv.2 _ hB _ hB' hBB ⟨_, Q.mem_part (mem_univ _), _, Q.mem_part (mem_univ _), hplt⟩
            xB hxB x hx hminB hmin
          rw [Fin.lt_def, ← l1, ← l2] at hxm
          omega
        · have hlt := hJ.1 hd
          have hc : Cover D (⟨i+1, hi⟩ : Fin n) ⟨i, hi'⟩ :=
            Or.inr ⟨rfl, (dOf_iff D _).2 hd⟩
          have hplt : PLT D (⟨i+1, hi⟩ : Fin n) ⟨i, hi'⟩ :=
            ⟨Relation.ReflTransGen.single hc, fun h => by have := congrArg Fin.val h; simp at this⟩
          have hxm := hv.2 _ hB' _ hB (fun h => hBB h.symm)
            ⟨_, Q.mem_part (mem_univ _), _, Q.mem_part (mem_univ _), hplt⟩ x hx xB hxB hmin hminB
          rw [Fin.lt_def, ← l1, ← l2] at hxm
          omega
      rw [gp_new _ _ i hnot]
      simpa using hxeq

theorem Hg_of_valid (D : Finset ℕ) (σ : Equiv.Perm (Fin n))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) (hv : IsValidBlockPartition D σ Q)
    (i j : Fin n) : j ∈ Q.part i ↔ rtF D σ i = rtF D σ j := by
  have hroot : ∀ k : Fin n, ∃ x, x ∈ Q.part k ∧ (∀ w ∈ Q.part k, x ≤ w) := fun k => by
    obtain ⟨_, _, x, hx, hmin, _⟩ := hv.1 _ (Q.part_mem.2 (mem_univ k))
    exact ⟨x, hx, hmin⟩
  have key : ∀ k x, x ∈ Q.part k → (∀ w ∈ Q.part k, x ≤ w) → x.val = rtF D σ k :=
    fun k x h1 h2 => root_claim D σ Q hv k.val k.2 x h1 h2
  constructor
  · intro hj
    have hpj : Q.part j = Q.part i := Q.part_eq_of_mem (Q.part_mem.2 (mem_univ i)) hj
    obtain ⟨x, hx, hm⟩ := hroot i
    have h1 := key i x hx hm
    have h2 := key j x (by rw [hpj]; exact hx) (by rw [hpj]; exact hm)
    omega
  · intro h
    obtain ⟨x, hx, hm⟩ := hroot i
    obtain ⟨x', hx', hm'⟩ := hroot j
    have h1 := key i x hx hm
    have h2 := key j x' hx' hm'
    have hxx : x = x' := Fin.ext (by omega)
    subst hxx
    have e1 : Q.part x = Q.part i := Q.part_eq_of_mem (Q.part_mem.2 (mem_univ i)) hx
    have e2 : Q.part x = Q.part j := Q.part_eq_of_mem (Q.part_mem.2 (mem_univ j)) hx'
    rw [← e1, e2]
    exact Q.mem_part (mem_univ j)

theorem card_of_Hg (D : Finset ℕ) (σ : Equiv.Perm (Fin n))
    (Q : Finpartition (Finset.univ : Finset (Fin n)))
    (Hg : ∀ i j : Fin n, j ∈ Q.part i ↔ rtF D σ i = rtF D σ j) :
    Q.parts.card = (Finset.univ.image (rtF D σ)).card := by
  have e1 : Q.parts = Finset.univ.image Q.part := by
    ext B
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hB
      obtain ⟨i, rfl⟩ := parts_form Q hB
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact Q.part_mem.2 (mem_univ i)
  set g : ℕ → Finset (Fin n) := fun r => Finset.univ.filter (fun j => rtF D σ j = r) with hg
  have e2 : ∀ i, Q.part i = g (rtF D σ i) := by
    intro i
    ext j
    simp only [hg, mem_filter, mem_univ, true_and]
    rw [Hg]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have e3 : Finset.univ.image Q.part = (Finset.univ.image (rtF D σ)).image g := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun i _ => e2 i)
  rw [e1, e3]
  apply Finset.card_image_of_injOn
  intro r hr r' hr' h
  simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hr hr'
  obtain ⟨i, rfl⟩ := hr
  obtain ⟨i', rfl⟩ := hr'
  have : i ∈ g (rtF D σ i) := by simp [hg]
  rw [h] at this
  simp only [hg, mem_filter, mem_univ, true_and] at this
  exact this

theorem card_greedy (D : Finset ℕ) (m : ℕ) (σ : Equiv.Perm (Fin (m+1))) :
    (Finset.univ.image (rtF D σ)).card = (gp (dOf D) (sq σ) m).2 := by
  rw [cnt_eq_card]
  congr 1
  ext r
  simp only [mem_image, mem_univ, true_and, mem_range, rtF]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, i.2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

theorem bl_eq (D : Finset ℕ) (m : ℕ) (σ : Equiv.Perm (Fin (m+1))) :
    bl D σ = (gst (dOf D) (sq σ) m).2 := by
  rw [gst_eq_gp]
  have hset : {k | ∃ Q : Finpartition (Finset.univ : Finset (Fin (m+1))),
      IsValidBlockPartition D σ Q ∧ Q.parts.card = k} = {(gp (dOf D) (sq σ) m).2} := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Q, hv, rfl⟩
      rw [card_of_Hg D σ Q (Hg_of_valid D σ Q hv), card_greedy]
    · rintro rfl
      exact ⟨greedyPart D σ, valid_of_Hg D σ _ (greedy_Hg D σ),
        by rw [card_of_Hg D σ _ (greedy_Hg D σ), card_greedy]⟩
  unfold bl
  rw [hset]
  exact csInf_singleton _

end FenceCore


namespace FenceCore
open Finset Classical OMA.S_arxiv_2607_11225

theorem ple_iff_adj (D : Finset ℕ) (t : ℕ) {N : ℕ} (f : Fin N → Fin t) :
    (∀ x y, PLE D x y → f x ≤ f y) ↔ adjOK t (dOf D) f := by
  constructor
  · intro H i h
    constructor
    · intro hd
      have hc : Cover D (⟨i+1, h⟩ : Fin N) ⟨i, by omega⟩ := Or.inr ⟨rfl, (dOf_iff D _).2 hd⟩
      exact H _ _ (Relation.ReflTransGen.single hc)
    · intro hd
      have hc : Cover D (⟨i, by omega⟩ : Fin N) ⟨i+1, h⟩ :=
        Or.inl ⟨rfl, fun h' => by have := (dOf_iff D _).1 h'; simp [hd] at this⟩
      exact H _ _ (Relation.ReflTransGen.single hc)
  · intro Hadj x y hxy
    induction hxy with
    | refl => exact le_rfl
    | tail hxb hc ih =>
      rename_i b c
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : dOf D (b.val+1) = false := by
          have h3 : ¬ (dOf D c.val = true) := fun h => h2 ((dOf_iff D c).2 h)
          rw [h1] at h3
          simpa using h3
        have hlt : b.val + 1 < N := by have := c.2; omega
        have := (Hadj b.val hlt).2 hd
        have e1 : (⟨b.val+1, hlt⟩ : Fin N) = c := Fin.ext h1.symm
        rw [e1] at this
        exact le_trans ih this
      · have hd : dOf D (c.val+1) = true := by
          have h3 := (dOf_iff D b).1 h2
          rw [h1] at h3
          exact h3
        have hlt : c.val + 1 < N := by have := b.2; omega
        have := (Hadj c.val hlt).1 hd
        have e1 : (⟨c.val+1, hlt⟩ : Fin N) = b := Fin.ext h1.symm
        rw [e1] at this
        exact le_trans ih this

theorem omega_eq (D : Finset ℕ) (t m : ℕ) :
    orderPoly (n := m+1) D t = ∑ w ∈ Icc 1 t, Wdp t (dOf D) m w := by
  unfold orderPoly
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_adjOK t (dOf D) m]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro f _
  exact ple_iff_adj D t f

theorem bl_zero (D : Finset ℕ) (σ : Equiv.Perm (Fin 0)) : bl D σ = 0 := by
  unfold bl
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  have hp : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).parts = ∅ := by
    simp [Finpartition.parts_bot]
  refine ⟨⊥, ⟨?_, ?_⟩, ?_⟩
  · intro B hB; rw [hp] at hB; simp at hB
  · intro B hB; rw [hp] at hB; simp at hB
  · rw [hp]; simp

theorem main_proof (n : ℕ) (D : Finset ℕ) (t : ℕ) :
    n.factorial * orderPoly (n := n) D t = ∑ σ : Equiv.Perm (Fin n), t ^ bl D σ := by
  cases n with
  | zero =>
    have h1 : Nat.card {f : Fin 0 → Fin t // ∀ x y : Fin 0, PLE D x y → f x ≤ f y} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩,
        ⟨⟨fun i => i.elim0, fun x => x.elim0⟩⟩⟩
    unfold orderPoly
    rw [h1]
    simp [bl_zero]
  | succ m =>
    by_cases ht : t = 0
    · subst ht
      have h0 : Nat.card {f : Fin (m+1) → Fin 0 // ∀ x y : Fin (m+1), PLE D x y → f x ≤ f y} = 0 := by
        haveI : IsEmpty {f : Fin (m+1) → Fin 0 // ∀ x y : Fin (m+1), PLE D x y → f x ≤ f y} :=
          ⟨fun f => (f.1 0).elim0⟩
        exact Nat.card_of_isEmpty
      unfold orderPoly
      rw [h0, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro σ _
      rw [bl_eq]
      have := gst_cnt_pos (dOf D) (sq σ) m
      exact zero_pow (by omega)
    · have ht1 : 1 ≤ t := by omega
      rw [omega_eq, key_sum t (dOf D) ht1 m]
      rw [← pc_total t (dOf D) m]
      apply Finset.sum_congr rfl
      intro σ _
      rw [bl_eq]

end FenceCore

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_11225.main := by
  intro n D _ t
  exact FenceCore.main_proof n D t
