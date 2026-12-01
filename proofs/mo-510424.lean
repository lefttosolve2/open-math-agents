import OMAStatements.S_mo_510424
import Mathlib

/-!
Proof of mo-510424 as stated. Take `α = 1/8`, `β = 2`, and for every `M ≥ 7` take `N = 2M + 1`,
`x = N + 1`, the involution `φ` swapping `2j ↔ 2j + 1`, and `K` the even `k` with
`2 ≤ k ≤ N - 3` (so `φ K` is the odd `k` with `3 ≤ k ≤ N - 2`). The binomial coefficients in
these ranges exceed `N + 1`, the masses are `(2^(N-1) - N - 1) / 2^N > 1/8` (even and odd
binomial sums are both `2^(N-1)`), and `c = d = -1` makes the last inequality hold since the
remainders are natural numbers.
-/

open Finset OMA.S_mo_510424

namespace OMA.P_mo_510424

theorem even_odd (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ range (N + 1), if k % 2 = 0 then N.choose k else 0) = 2 ^ (N - 1) ∧
    (∑ k ∈ range (N + 1), if k % 2 = 1 then N.choose k else 0) = 2 ^ (N - 1) := by
  set E := ∑ k ∈ range (N + 1), if k % 2 = 0 then N.choose k else 0
  set O := ∑ k ∈ range (N + 1), if k % 2 = 1 then N.choose k else 0
  have hsum : E + O = 2 ^ N := by
    rw [← Nat.sum_range_choose N, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  have halt : (E : ℤ) - O = 0 := by
    rw [← Int.alternating_sum_range_choose_of_ne (n := N) (by omega)]
    simp only [E, O, Nat.cast_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : (-1 : ℤ) ^ k = 1 := by
        rw [← Nat.div_add_mod k 2, h, pow_add, pow_mul]; simp
      simp [h, this]
    · have : (-1 : ℤ) ^ k = -1 := by
        rw [← Nat.div_add_mod k 2, h, pow_add, pow_mul]; simp
      simp [h, this]
  have hEO : E = O := by omega
  have h2 : 2 ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ']; congr 1; omega
  constructor <;> omega

theorem choose_ge (N : ℕ) (hN : 5 ≤ N) : ∀ j, 2 + j ≤ N / 2 → N.choose 2 ≤ N.choose (2 + j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro h
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem binom_lb (N k : ℕ) (hN : 5 ≤ N) (h2 : 2 ≤ k) (hk : k + 2 ≤ N) : N + 2 ≤ N.choose k := by
  have hc2 : N + 2 ≤ N.choose 2 := by
    rw [Nat.choose_two_right]
    have : 2 * (N + 2) ≤ N * (N - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 5 := ⟨N - 5, by omega⟩
      simp only [show m + 5 - 1 = m + 4 by omega]
      nlinarith
    omega
  rcases le_or_gt k (N / 2) with h | h
  · have := choose_ge N hN (k - 2) (by omega)
    rw [show 2 + (k - 2) = k by omega] at this
    omega
  · rw [← Nat.choose_symm (by omega : k ≤ N)]
    have := choose_ge N hN (N - k - 2) (by omega)
    rw [show 2 + (N - k - 2) = N - k by omega] at this
    omega

end OMA.P_mo_510424

open OMA.P_mo_510424 in
theorem OMA.solution : type_of% @OMA.S_mo_510424.main := by
  refine ⟨1 / 8, 2, by norm_num, by norm_num, ?_⟩
  apply Set.Infinite.mono _ (Set.Ici_infinite 7)
  intro M hM
  simp only [Set.mem_Ici] at hM
  set N := 2 * M + 1 with hNdef
  have hN : 15 ≤ N := by omega
  refine ⟨by omega, N, N + 1, by omega, by omega, ?_⟩
  -- the involution swapping 2j and 2j+1
  let f : Fin (N + 1) → Fin (N + 1) := fun i =>
    ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
      have := i.isLt; split_ifs <;> omega⟩
  have hf : Function.Involutive f := by
    intro i
    apply Fin.ext
    simp only [f]
    split_ifs <;> simp_all <;> omega
  have hfv : ∀ i : Fin (N + 1), (f i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 :=
    fun i => rfl
  let K : Finset (Fin (N + 1)) :=
    univ.filter fun k => k.val % 2 = 0 ∧ 2 ≤ k.val ∧ k.val + 3 ≤ N
  have hKimg : K.image (Function.Involutive.toPerm f hf) =
      univ.filter fun k : Fin (N + 1) => k.val % 2 = 1 ∧ 3 ≤ k.val ∧ k.val + 2 ≤ N := by
    ext j
    simp only [K, mem_image, mem_filter, mem_univ, true_and, Function.Involutive.coe_toPerm]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [hfv, if_pos hk.1]
      omega
    · intro hj
      refine ⟨f j, ?_, hf j⟩
      rw [hfv, if_neg (by omega)]
      omega
  have hmass : ∀ (P : ℕ → Prop) [DecidablePred P],
      (∑ k ∈ (univ.filter fun k : Fin (N + 1) => P k.val), ((N.choose k.val : ℕ) : ℝ)) =
        ((∑ k ∈ range (N + 1), if P k then N.choose k else 0 : ℕ) : ℝ) := by
    intro P _
    rw [sum_filter, Nat.cast_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun k => ((if P k then N.choose k else 0 : ℕ) : ℝ))]
    apply sum_congr rfl
    intro k _
    split_ifs <;> simp
  obtain ⟨hE, hO⟩ := even_odd N (by omega)
  have hsK : (∑ k ∈ range (N + 1), if (k % 2 = 0 ∧ 2 ≤ k ∧ k + 3 ≤ N) then N.choose k else 0)
      + 1 + N = 2 ^ (N - 1) := by
    rw [← hE]
    have h1 : (∑ k ∈ range (N + 1), if k % 2 = 0 then N.choose k else 0) =
        ∑ k ∈ range (N + 1), ((if (k % 2 = 0 ∧ 2 ≤ k ∧ k + 3 ≤ N) then N.choose k else 0) +
          (if k = 0 then 1 else 0) + (if k = N - 1 then N else 0)) := by
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.1 hk
      by_cases h0 : k = 0
      · subst h0; simp <;> omega
      by_cases h1 : k = N - 1
      · subst h1
        rw [if_pos (by omega), if_neg (by omega), if_neg h0, if_pos rfl,
          Nat.choose_symm_of_eq_add (show N = (N - 1) + 1 by omega), Nat.choose_one_right]
        try simp
      rw [if_neg h0, if_neg h1]
      split_ifs <;> omega
    rw [h1, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    rw [if_pos (by simp), if_pos (by simp <;> omega)]
  have hsO : (∑ k ∈ range (N + 1), if (k % 2 = 1 ∧ 3 ≤ k ∧ k + 2 ≤ N) then N.choose k else 0)
      + N + 1 = 2 ^ (N - 1) := by
    rw [← hO]
    have h1 : (∑ k ∈ range (N + 1), if k % 2 = 1 then N.choose k else 0) =
        ∑ k ∈ range (N + 1), ((if (k % 2 = 1 ∧ 3 ≤ k ∧ k + 2 ≤ N) then N.choose k else 0) +
          (if k = 1 then N else 0) + (if k = N then 1 else 0)) := by
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.1 hk
      by_cases h0 : k = 1
      · subst h0; simp <;> omega
      by_cases h1 : k = N
      · subst h1
        rw [if_pos (by omega), if_neg (by omega), if_neg h0, if_pos rfl, Nat.choose_self]
        try simp
      rw [if_neg h0, if_neg h1]
      split_ifs <;> omega
    rw [h1, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    rw [if_pos (by simp <;> omega), if_pos (by simp)]
  have hpow : (8 : ℝ) * (N + 2) < 2 ^ (N - 1) := by
    have : 8 * (N + 2) < 2 ^ (N - 1) := by
      have key : ∀ t, 8 * (t + 15 + 2) < 2 ^ (t + 15 - 1) := by
        intro t
        induction t with
        | zero => norm_num
        | succ t ih =>
          rw [show t + 1 + 15 - 1 = (t + 15 - 1) + 1 by omega, pow_succ]
          omega
      have := key (N - 15)
      rwa [show N - 15 + 15 = N by omega] at this
    exact_mod_cast this
  have h2N : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ']; congr 1; try omega
  have hpos : (0 : ℝ) < 2 ^ N := by positivity
  refine ⟨Function.Involutive.toPerm f hf, K, ?_, ?_, ?_⟩
  · rw [hKimg, disjoint_filter]
    intro k _ h1 h2
    omega
  · rw [lt_min_iff, hKimg]
    constructor
    · unfold mass
      rw [hmass (fun k => k % 2 = 0 ∧ 2 ≤ k ∧ k + 3 ≤ N), lt_div_iff₀ hpos]
      generalize (∑ k ∈ range (N + 1), if (k % 2 = 0 ∧ 2 ≤ k ∧ k + 3 ≤ N) then N.choose k else 0) = S
        at hsK ⊢
      have : (S : ℝ) + 1 + N = 2 ^ (N - 1) := by exact_mod_cast hsK
      rw [h2N]
      nlinarith
    · unfold mass
      rw [hmass (fun k => k % 2 = 1 ∧ 3 ≤ k ∧ k + 2 ≤ N), lt_div_iff₀ hpos]
      generalize (∑ k ∈ range (N + 1), if (k % 2 = 1 ∧ 3 ≤ k ∧ k + 2 ≤ N) then N.choose k else 0) = S
        at hsO ⊢
      have : (S : ℝ) + N + 1 = 2 ^ (N - 1) := by exact_mod_cast hsO
      rw [h2N]
      nlinarith
  · intro k hk
    simp only [K, mem_filter, mem_univ, true_and] at hk
    have hφ : ((Function.Involutive.toPerm f hf k : Fin (N + 1)) : ℕ) = k.val + 1 := by
      simp only [Function.Involutive.coe_toPerm]
      rw [hfv, if_pos hk.1]
    refine ⟨?_, ?_, ?_, -1, -1, by norm_num, by norm_num, by norm_num, ?_⟩
    · have := binom_lb N k.val (by omega) hk.2.1 (by omega); omega
    · rw [hφ]; have := binom_lb N (k.val + 1) (by omega) (by omega) (by omega); omega
    · rw [hφ]; push_cast; norm_num
    · have h1 : (0 : ℝ) ≤ remainder N k.val M (N + 1) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ remainder N (Function.Involutive.toPerm f hf k).val M (N + 1) := Nat.cast_nonneg _
      push_cast
      linarith
