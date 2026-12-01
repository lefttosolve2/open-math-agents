import OMAStatements.S_oeis_a360657
import Mathlib

/-! Proof. Put `w 0 = 0`, `w l = l + 1` for `l ≥ 1`, and let `M c = ∏_{l < c} (X - w l)` (so
`M c = X (X - 2) ⋯ (X - c)`). The recurrence of `A` is exactly the one of the coefficients in
`X ^ r = ∑_c A(r, c) M c` (multiply by `X = (X - w c) + w c`). The defining recursion of `B`
says `A B = 1`, and by strong induction it gives `M n = ∑_i B(n, i) X ^ i`. Expanding
`X ^ (m - 1) M n` (with `n = m - k`) in the basis `M` in two ways and comparing the coefficient of
`M (m - 1)` (the expansion is unique, `M c` being monic of degree `c`) gives
`T(m, k) = h_n(n + 1, …, m)`, the coefficient of `X ^ (m - 1)` in the Newton basis with nodes
`n + 1, n + 2, …`. Finally `c! · (that coefficient)` is the forward difference
`∑_i (-1)^i C(c, i) (a + 1 + c - i) ^ r`, by induction on `r` from the Leibniz rule
`Δ^(c+1)(x f) = (a + c + 2) Δ^(c+1) f + (c + 1) Δ^c f`. -/

namespace OMA.P_a360657
open OMA.S_oeis_a360657 Polynomial Finset

/-- Coefficient of `M c` in `X ^ r` for the Newton basis with nodes `v`. -/
def Ag (v : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, 0 => v 0 * Ag v r 0
  | r + 1, c + 1 => Ag v r c + v (c + 1) * Ag v r (c + 1)

lemma Ag_zero_of_lt (v : ℕ → ℤ) : ∀ r c, r < c → Ag v r c = 0
  | 0, c + 1, _ => rfl
  | r + 1, c + 1, h => by
    rw [show Ag v (r + 1) (c + 1) = Ag v r c + v (c + 1) * Ag v r (c + 1) from rfl,
      Ag_zero_of_lt v r c (by omega), Ag_zero_of_lt v r (c + 1) (by omega)]
    ring

lemma Ag_diag (v : ℕ → ℤ) : ∀ r, Ag v r r = 1
  | 0 => rfl
  | r + 1 => by
    rw [show Ag v (r + 1) (r + 1) = Ag v r r + v (r + 1) * Ag v r (r + 1) from rfl,
      Ag_diag v r, Ag_zero_of_lt v r (r + 1) (by omega)]
    ring

/-- The Newton basis with nodes `v`. -/
noncomputable def Mv (v : ℕ → ℤ) (c : ℕ) : ℤ[X] := ∏ l ∈ range c, (X - C (v l))

lemma X_mul_Mv (v : ℕ → ℤ) (c : ℕ) : X * Mv v c = Mv v (c + 1) + C (v c) * Mv v c := by
  unfold Mv; rw [prod_range_succ]; ring

lemma Mv_monic (v : ℕ → ℤ) (c : ℕ) : (Mv v c).Monic :=
  monic_prod_of_monic _ _ fun l _ => monic_X_sub_C (v l)

lemma Mv_natDegree (v : ℕ → ℤ) (c : ℕ) : (Mv v c).natDegree = c := by
  unfold Mv
  rw [natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C (v l),
    sum_congr rfl fun l _ => natDegree_X_sub_C (v l)]
  simp

lemma coeff_Mv_self (v : ℕ → ℤ) (c : ℕ) : (Mv v c).coeff c = 1 := by
  have := (Mv_monic v c).coeff_natDegree
  rwa [Mv_natDegree] at this

lemma coeff_Mv_of_lt (v : ℕ → ℤ) {c d : ℕ} (h : c < d) : (Mv v c).coeff d = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [Mv_natDegree]; exact h)

lemma expand (v : ℕ → ℤ) : ∀ r, (X : ℤ[X]) ^ r = ∑ c ∈ range (r + 1), C (Ag v r c) * Mv v c
  | 0 => by simp [Ag, Mv]
  | r + 1 => by
    rw [pow_succ', expand v r, mul_sum]
    have h1 : ∀ c ∈ range (r + 1), X * (C (Ag v r c) * Mv v c) =
        C (Ag v r c) * Mv v (c + 1) + C (Ag v r c * v c) * Mv v c := by
      intro c _; rw [mul_left_comm, X_mul_Mv, C_mul]; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_range_succ' (fun c => C (Ag v (r + 1) c) * Mv v c),
      sum_range_succ' (fun c => C (Ag v r c * v c) * Mv v c)]
    have h2 : ∑ c ∈ range r, C (Ag v r (c + 1) * v (c + 1)) * Mv v (c + 1) =
        ∑ c ∈ range (r + 1), C (Ag v r (c + 1) * v (c + 1)) * Mv v (c + 1) := by
      rw [sum_range_succ, Ag_zero_of_lt v r (r + 1) (by omega)]; simp
    have h3 : ∑ c ∈ range (r + 1), C (Ag v (r + 1) (c + 1)) * Mv v (c + 1) =
        ∑ c ∈ range (r + 1), C (Ag v r c) * Mv v (c + 1) +
          ∑ c ∈ range (r + 1), C (Ag v r (c + 1) * v (c + 1)) * Mv v (c + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [show Ag v (r + 1) (c + 1) = Ag v r c + v (c + 1) * Ag v r (c + 1) from rfl,
        C_add, C_mul, C_mul]
      ring
    rw [h2, h3, show Ag v (r + 1) 0 = v 0 * Ag v r 0 from rfl, C_mul, C_mul]
    ring

lemma uniq (v : ℕ → ℤ) : ∀ (K : ℕ) (a : ℕ → ℤ),
    ∑ c ∈ range K, C (a c) * Mv v c = 0 → ∀ c < K, a c = 0
  | 0, _, _, c, hc => absurd hc (Nat.not_lt_zero _)
  | K + 1, a, h, c, hc => by
    have hK : a K = 0 := by
      have := congrArg (fun p => p.coeff K) h
      simp only [sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_Mv_self,
        coeff_zero, mul_one] at this
      have h0 : ∑ i ∈ range K, a i * (Mv v i).coeff K = 0 :=
        sum_eq_zero fun i hi => by rw [coeff_Mv_of_lt v (mem_range.mp hi), mul_zero]
      linarith
    rw [sum_range_succ, hK, C_0, zero_mul, add_zero] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
    · exact uniq v K a h c hc
    · exact hK

lemma uniq2 (v : ℕ → ℤ) (K : ℕ) (a b : ℕ → ℤ)
    (h : ∑ c ∈ range K, C (a c) * Mv v c = ∑ c ∈ range K, C (b c) * Mv v c) :
    ∀ c < K, a c = b c := by
  intro c hc
  have := uniq v K (fun c => a c - b c)
    (by simp only [C_sub, sub_mul, sum_sub_distrib, h, sub_self]) c hc
  linarith

/-- The nodes of the 2-Stirling basis. -/
def w (l : ℕ) : ℤ := if l = 0 then 0 else l + 1

lemma A_eq : ∀ r c, A r c = Ag w r c
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | r + 1, 0 => by
    rw [show Ag w (r + 1) 0 = w 0 * Ag w r 0 from rfl, show A (r + 1) 0 = 0 from rfl]
    simp [w]
  | r + 1, c + 1 => by
    rw [show A (r + 1) (c + 1) = A r c + ((c : ℤ) + 2) * A r (c + 1) from rfl,
      show Ag w (r + 1) (c + 1) = Ag w r c + w (c + 1) * Ag w r (c + 1) from rfl,
      A_eq r c, A_eq r (c + 1)]
    simp only [w, Nat.succ_ne_zero, if_false]
    push_cast; ring

lemma B_zero_of_lt : ∀ r c, r < c → B r c = 0
  | 0, c, h => by rw [B, if_neg (by omega)]
  | r + 1, c, h => by rw [B, if_pos h]

lemma B_diag : ∀ r, B r r = 1
  | 0 => by rw [B, if_pos rfl]
  | r + 1 => by rw [B, if_neg (lt_irrefl _), if_pos rfl]

lemma B_lt (r c : ℕ) (h : c < r + 1) :
    B (r + 1) c = -∑ j ∈ range (r + 1), if c ≤ j then A (r + 1) j * B j c else 0 := by
  rw [B, if_neg (by omega), if_neg (by omega),
    Fin.sum_univ_eq_sum_range (fun j => if c ≤ j then A (r + 1) j * B j c else 0)]

lemma Bpoly (n : ℕ) : Mv w n = ∑ i ∈ range (n + 1), C (B n i) * X ^ i := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  rcases n with _ | r
  · simp [Mv, B_diag]
  · have inner : ∀ j ∈ range (r + 1),
        ∑ i ∈ range (r + 1), C (if i ≤ j then A (r + 1) j * B j i else 0) * X ^ i =
          C (A (r + 1) j) * Mv w j := by
      intro j hj
      have hj' : j < r + 1 := mem_range.mp hj
      have e : ∀ i ∈ range (r + 1), C (if i ≤ j then A (r + 1) j * B j i else 0) * X ^ i =
          C (A (r + 1) j) * (C (B j i) * X ^ i) := by
        intro i _
        split_ifs with hij
        · rw [C_mul, mul_assoc]
        · rw [B_zero_of_lt j i (by omega)]; simp
      rw [sum_congr rfl e, ← mul_sum, IH j hj']
      congr 1
      symm
      apply sum_subset (range_subset_range.mpr (show j + 1 ≤ r + 1 by omega))
      intro i _ hni
      rw [mem_range] at hni
      rw [B_zero_of_lt j i (by omega)]; simp
    have hb : ∑ i ∈ range (r + 1), C (B (r + 1) i) * X ^ i =
        -∑ j ∈ range (r + 1), C (A (r + 1) j) * Mv w j := by
      have e2 : ∀ i ∈ range (r + 1), C (B (r + 1) i) * X ^ i =
          -∑ j ∈ range (r + 1), C (if i ≤ j then A (r + 1) j * B j i else 0) * X ^ i := by
        intro i hi
        rw [B_lt r i (mem_range.mp hi), C_neg, map_sum, neg_mul, sum_mul]
      rw [sum_congr rfl e2, sum_neg_distrib, sum_comm, sum_congr rfl inner]
    rw [sum_range_succ, B_diag, C_1, one_mul, hb]
    have hX := expand w (r + 1)
    rw [sum_range_succ, Ag_diag, C_1, one_mul] at hX
    simp_rw [← A_eq] at hX
    rw [hX]; ring

lemma shift (n c : ℕ) : Mv w (n + c) = Mv w n * Mv (fun l => w (n + l)) c := by
  unfold Mv; rw [prod_range_add]

lemma T_eq (n M : ℕ) (hnM : n ≤ M) :
    ∑ i ∈ range (n + 1), B n i * A (M + i) M = Ag (fun l => w (n + l)) M (M - n) := by
  have E1 : X ^ M * Mv w n = ∑ c ∈ range (n + (M + 1)),
      C (∑ i ∈ range (n + 1), B n i * A (M + i) c) * Mv w c := by
    rw [Bpoly n, mul_sum]
    have h : ∀ i ∈ range (n + 1), X ^ M * (C (B n i) * X ^ i) =
        ∑ c ∈ range (n + (M + 1)), C (B n i * A (M + i) c) * Mv w c := by
      intro i hi
      rw [mul_left_comm, ← pow_add, expand w (M + i), mul_sum]
      simp_rw [← A_eq, ← mul_assoc, ← C_mul]
      apply sum_subset (range_subset_range.mpr (show M + i + 1 ≤ n + (M + 1) by simp at hi; omega))
      intro c _ hc
      rw [mem_range] at hc
      rw [A_eq, Ag_zero_of_lt w (M + i) c (by omega)]; simp
    rw [sum_congr rfl h, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_mul, map_sum]
  have E2 : X ^ M * Mv w n = ∑ c ∈ range (n + (M + 1)),
      C (if n ≤ c then Ag (fun l => w (n + l)) M (c - n) else 0) * Mv w c := by
    rw [sum_range_add, sum_eq_zero (fun c hc => by rw [if_neg (by simp at hc; omega)]; simp),
      zero_add]
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [expand (fun l => w (n + l)) M, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [shift]; ring
  have := uniq2 w _ _ _ (E1.symm.trans E2) M (by omega)
  rw [this, if_pos hnM]

/-- `Δ^c (x ↦ x ^ r)` at `a + 1`. -/
def D (a r c : ℕ) : ℤ :=
  ∑ i ∈ range (c + 1), (-1) ^ i * (c.choose i : ℤ) * ((a : ℤ) + 1 + c - i) ^ r

lemma D_succ (a r c : ℕ) :
    D a (r + 1) (c + 1) = ((a : ℤ) + c + 2) * D a r (c + 1) + (c + 1) * D a r c := by
  unfold D
  have h1 : ∀ i ∈ range (c + 1 + 1), (-1 : ℤ) ^ i * ((c + 1).choose i : ℤ) *
      ((a : ℤ) + 1 + ((c + 1 : ℕ) : ℤ) - i) ^ (r + 1) =
      ((a : ℤ) + c + 2) *
          ((-1) ^ i * ((c + 1).choose i : ℤ) * ((a : ℤ) + 1 + ((c + 1 : ℕ) : ℤ) - i) ^ r)
        - (-1) ^ i * ((c + 1).choose i : ℤ) * i * ((a : ℤ) + 1 + ((c + 1 : ℕ) : ℤ) - i) ^ r := by
    intro i _; push_cast; ring
  rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum]
  have h2 : ∑ i ∈ range (c + 1 + 1), (-1 : ℤ) ^ i * ((c + 1).choose i : ℤ) * i *
      ((a : ℤ) + 1 + ((c + 1 : ℕ) : ℤ) - i) ^ r =
      -((c + 1) * ∑ i ∈ range (c + 1), (-1) ^ i * (c.choose i : ℤ) * ((a : ℤ) + 1 + c - i) ^ r) := by
    rw [sum_range_succ', mul_sum, ← sum_neg_distrib]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun i _ => ?_
    have hc : ((c + 1).choose (i + 1) : ℤ) * ((i : ℤ) + 1) = ((c : ℤ) + 1) * c.choose i := by
      exact_mod_cast (Nat.add_one_mul_choose_eq c i).symm
    have hb : (a : ℤ) + 1 + ((c + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = (a : ℤ) + 1 + c - i := by
      push_cast; ring
    rw [hb]
    push_cast
    linear_combination (-(-1 : ℤ) ^ i * ((a : ℤ) + 1 + c - i) ^ r) * hc
  rw [h2]; ring

lemma D_zero (a r : ℕ) : D a r 0 = ((a : ℤ) + 1) ^ r := by
  simp [D]

lemma D_r0 (a c : ℕ) : D a 0 c = if c = 0 then 1 else 0 := by
  simp only [D, pow_zero, mul_one]
  exact Int.alternating_sum_range_choose

lemma diff (a : ℕ) : ∀ r c, ((c.factorial : ℕ) : ℤ) * Ag (fun l => (a : ℤ) + 1 + l) r c = D a r c
  | 0, 0 => by rw [D_r0]; rfl
  | 0, c + 1 => by rw [D_r0, if_neg (Nat.succ_ne_zero c)]; simp [Ag]
  | r + 1, 0 => by
    rw [show Ag (fun l => (a : ℤ) + 1 + l) (r + 1) 0 =
      ((a : ℤ) + 1 + ((0 : ℕ) : ℤ)) * Ag (fun l => (a : ℤ) + 1 + l) r 0 from rfl, D_zero]
    have := diff a r 0
    rw [D_zero] at this
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at this ⊢
    rw [this, pow_succ]; ring
  | r + 1, c + 1 => by
    rw [show Ag (fun l => (a : ℤ) + 1 + l) (r + 1) (c + 1) =
      Ag (fun l => (a : ℤ) + 1 + l) r c + ((a : ℤ) + 1 + ((c + 1 : ℕ) : ℤ)) *
        Ag (fun l => (a : ℤ) + 1 + l) r (c + 1) from rfl, D_succ, ← diff a r c, ← diff a r (c + 1),
      Nat.factorial_succ]
    push_cast; ring

theorem result : type_of% @OMA.S_oeis_a360657.main := by
  intro m k hk hkm
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + (k' + 1) := ⟨m - (k' + 1), by omega⟩
  have e1 : n + (k' + 1) - (k' + 1) = n := by omega
  have e2 : n + (k' + 1) - 1 = n + k' := by omega
  have hT : T (n + (k' + 1)) (k' + 1) =
      ∑ i ∈ range (n + 1), B n i * A (n + k' + i) (n + k') := by
    unfold T; rw [e1, e2]
  rw [hT, T_eq n (n + k') (by omega), Nat.add_sub_cancel_left, e2, Nat.add_sub_cancel]
  have hv : Ag (fun l => w (n + l)) (n + k') k' = Ag (fun l => (n : ℤ) + 1 + l) (n + k') k' := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [zero_add, Ag_diag, Ag_diag]
    · congr 1
      funext l
      simp only [w]
      rw [if_neg (by omega)]
      push_cast; ring
  rw [hv, diff n (n + k') k', D]
  refine sum_congr rfl fun i _ => ?_
  push_cast; ring

end OMA.P_a360657

theorem OMA.solution : type_of% @OMA.S_oeis_a360657.main := OMA.P_a360657.result
