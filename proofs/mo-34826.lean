import OMAStatements.S_mo_34826

/-!
Proof for mo-34826. The `d = 1` term of the hypothesis is `F n` itself, so `F = L - step F`
at every `n > 0`. `step` is additive, commutes with the constants `(-1)^k`, only looks at
values below `n`, and `step^[k] P n = 0` for `0 < n < 2^k` (each step divides `n` by some
`d ≥ 2`). Strong induction on `n` then gives the alternating sum, truncated at `k < n`.
-/

open OMA.S_mo_34826 Finset

namespace OMA.P_mo_34826

variable {R : Type*} [CommRing R]

abbrev LP (R : Type*) [CommRing R] := LaurentPolynomial R

theorem step_sum (s : Finset ℕ) (c : ℕ → LP R) (hc : ∀ k d, dilate d (c k) = c k)
    (f : ℕ → ℕ → LP R) (n : ℕ) :
    step (fun m => ∑ k ∈ s, c k * f k m) n = ∑ k ∈ s, c k * step (f k) n := by
  unfold step
  simp_rw [map_sum, map_mul, hc, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun d _ => ?_
  ring

theorem step_congr (P Q : ℕ → LP R) (n : ℕ) (h : ∀ m, 0 < m → m < n → P m = Q m) :
    step P n = step Q n := by
  unfold step
  refine sum_congr rfl fun d hd => ?_
  have hd1 := (mem_erase.1 hd).1
  have hdn := Nat.mem_divisors.1 (mem_erase.1 hd).2
  have hn : 0 < n := Nat.pos_of_ne_zero hdn.2
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn.1 hn
  have hd2 : 2 ≤ d := by omega
  rw [h]
  · exact Nat.div_pos (Nat.le_of_dvd hn hdn.1) hd0
  · exact Nat.div_lt_self hn (by omega)

theorem step_iter_zero (P : ℕ → LP R) (k : ℕ) :
    ∀ n, 0 < n → n < 2 ^ k → step^[k] P n = 0 := by
  induction k with
  | zero => intro n h1 h2; simp at h2; omega
  | succ k ih =>
    intro n hn hlt
    rw [Function.iterate_succ_apply']
    rw [show step (step^[k] P) n = ∑ d ∈ n.divisors.erase 1,
      weight d * dilate d ((step^[k] P) (n / d)) from rfl]
    refine sum_eq_zero fun d hd => ?_
    have hd1 := (mem_erase.1 hd).1
    have hdn := Nat.mem_divisors.1 (mem_erase.1 hd).2
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn.1 hn
    have hd2 : 2 ≤ d := by omega
    rw [ih (n / d) (Nat.div_pos (Nat.le_of_dvd hn hdn.1) hd0), map_zero, mul_zero]
    rw [Nat.div_lt_iff_lt_mul hd0]
    rw [pow_succ] at hlt
    nlinarith

theorem dilate_neg_one_pow (k d : ℕ) :
    dilate d ((-1 : LP R) ^ k) = (-1 : LP R) ^ k := by
  rw [map_pow, map_neg, map_one]

theorem dilate_one_apply (x : LP R) : dilate 1 x = x := by
  unfold dilate
  rw [one_smul, AddMonoidAlgebra.mapDomainRingHom_id]
  rfl

end OMA.P_mo_34826

open OMA.P_mo_34826 in
theorem OMA.solution : type_of% @OMA.S_mo_34826.main := by
  intro R _ F L hFL
  set L' : ℕ → LaurentPolynomial R := fun j => Polynomial.toLaurent (L j) with hL'
  set F' : ℕ → LaurentPolynomial R := fun j => Polynomial.toLaurent (F j) with hF'
  -- the truncated alternating sums
  let S : ℕ → ℕ → LaurentPolynomial R := fun N m =>
    ∑ k ∈ range N, (-1 : LaurentPolynomial R) ^ k * (step^[k] L') m
  have hS : ∀ m N, 0 < m → m ≤ N → S N m = S m m := by
    intro m N hm hmN
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmN
    show ∑ k ∈ range (m + j), _ = ∑ k ∈ range m, _
    rw [sum_range_add]
    have : ∑ x ∈ range j, (-1 : LaurentPolynomial R) ^ (m + x) * (step^[m + x] L') m = 0 := by
      refine sum_eq_zero fun x _ => ?_
      rw [step_iter_zero L' (m + x) m hm, mul_zero]
      calc m < 2 ^ m := Nat.lt_two_pow_self
        _ ≤ 2 ^ (m + x) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [this, add_zero]
  have key : ∀ n, 0 < n → F' n = S n n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have h := hFL n hn
      rw [← add_sum_erase _ _ (Nat.one_mem_divisors.2 hn.ne')] at h
      have hw : weight (R := R) 1 = 1 := by simp [weight]
      rw [hw, one_mul, Nat.div_one, dilate_one_apply] at h
      -- `h : F' n + step F' n = L' n`
      have h' : F' n + step F' n = L' n := h
      have hstep : step F' n = step (S n) n := by
        apply step_congr
        intro m hm hmn
        rw [ih m hmn hm, hS m n hm hmn.le]
      have hstep2 : step (S n) n =
          ∑ k ∈ range n, (-1 : LaurentPolynomial R) ^ k * (step^[k + 1] L') n := by
        rw [step_sum (range n) (fun k => (-1 : LaurentPolynomial R) ^ k)
          (fun k d => dilate_neg_one_pow k d) (fun k => step^[k] L') n]
        refine sum_congr rfl fun k _ => ?_
        rw [Function.iterate_succ_apply']
      have hSn : S n n = S (n + 1) n := (hS n (n + 1) hn (Nat.le_succ n)).symm
      rw [hSn]
      show F' n = ∑ k ∈ range (n + 1), (-1 : LaurentPolynomial R) ^ k * (step^[k] L') n
      rw [sum_range_succ']
      have e : ∀ k, (-1 : LaurentPolynomial R) ^ (k + 1) * (step^[k + 1] L') n =
          -((-1 : LaurentPolynomial R) ^ k * (step^[k + 1] L') n) := by
        intro k; rw [pow_succ]; ring
      simp_rw [e, sum_neg_distrib]
      rw [← hstep2, ← hstep]
      simp only [pow_zero, one_mul, Function.iterate_zero, id]
      rw [← h']
      ring
  intro n hn
  exact key n hn
