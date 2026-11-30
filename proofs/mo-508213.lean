import OMAStatements.S_mo_508213

-- The partial alternating sums satisfy s_{k+1} = a_{k+1} - s_k. If a_{k+1} = 1 with
-- 1 ≤ k and k + 1 ≤ n - 1, then s_k ≥ 1 gives s_{k+1} ≤ 0, a contradiction. The six-element
-- example then has 2 in all four middle positions, but only two 2s.

namespace OMA.P_mo_508213

open Finset

/-- A copy of the partial alternating sum. -/
def pa (l : List ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Icc 1 k, (-1) ^ (k - j) * l.getD (j - 1) 0

theorem pa_succ (l : List ℤ) (k : ℕ) : pa l (k + 1) = l.getD k 0 - pa l k := by
  unfold pa
  rw [sum_Icc_succ_top (by omega)]
  have h : ∑ j ∈ Icc 1 k, (-1 : ℤ) ^ (k + 1 - j) * l.getD (j - 1) 0 =
      -(∑ j ∈ Icc 1 k, (-1 : ℤ) ^ (k - j) * l.getD (j - 1) 0) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Icc] at hj
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring
  rw [h]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
  ring

theorem ones (l : List ℤ) (_hpos : ∀ x ∈ l, 0 < x)
    (hv : ∀ k, 1 ≤ k → k ≤ l.length - 1 → 0 < pa l k)
    (i : ℕ) (hi : i < l.length) (h1 : l.getD i 0 = 1) : i = 0 ∨ i = l.length - 1 := by
  by_contra hc
  push Not at hc
  have h2 := hv i (by omega) (by omega)
  have h3 := hv (i + 1) (by omega) (by omega)
  rw [pa_succ, h1] at h3
  omega

end OMA.P_mo_508213

open OMA.P_mo_508213 in
theorem OMA.solution : type_of% @OMA.S_mo_508213.main := by
  refine ⟨fun l hpos hv i hi h1 => ones l hpos (fun k hk1 hk2 => hv.2 k hk1 hk2) i hi h1, ?_⟩
  rintro ⟨l, hl, hv⟩
  have hlen : l.length = 6 := hl.length_eq
  have hmem : ∀ x ∈ l, x = 1 ∨ x = 2 := by
    intro x hx
    have := hl.subset hx
    simp at this
    exact this
  have hc := hl.count_eq 2
  have hone := ones l (fun x hx => by rcases hmem x hx with rfl | rfl <;> norm_num)
    (fun k hk1 hk2 => hv.2 k hk1 hk2)
  match l, hlen, hmem, hc, hone with
  | [a0, a1, a2, a3, a4, a5], _, hmem, hc, hone =>
    have e : ∀ i, 1 ≤ i → i ≤ 4 → ∀ x, [a0, a1, a2, a3, a4, a5].getD i 0 = x → x ≠ 1 := by
      intro i hi1 hi2 x hx h1
      rcases hone i (by simp; omega) (hx.trans h1) with h | h <;> (try simp only [List.length_cons, List.length_nil] at h) <;> omega
    have h1 := e 1 le_rfl (by norm_num) a1 rfl
    have h2 := e 2 (by norm_num) (by norm_num) a2 rfl
    have h3 := e 3 (by norm_num) (by norm_num) a3 rfl
    have h4 := e 4 (by norm_num) (by norm_num) a4 rfl
    have m1 := hmem a1 (by simp)
    have m2 := hmem a2 (by simp)
    have m3 := hmem a3 (by simp)
    have m4 := hmem a4 (by simp)
    have b1 : a1 = 2 := m1.resolve_left h1
    have b2 : a2 = 2 := m2.resolve_left h2
    have b3 : a3 = 2 := m3.resolve_left h3
    have b4 : a4 = 2 := m4.resolve_left h4
    subst b1 b2 b3 b4
    simp [List.count_cons] at hc
    split_ifs at hc <;> omega
