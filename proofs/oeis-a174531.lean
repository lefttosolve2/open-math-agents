import OMAStatements.S_oeis_a174531
import Mathlib

open Polynomial Finset OMA.S_oeis_a174531

namespace A174

noncomputable def B (m j : ℕ) : ℚ[X] := ∏ i ∈ range j, (X + C ((m:ℚ) - i))

lemma B_succ (m j : ℕ) : B m (j+1) = B m j * (X + C ((m:ℚ) - j)) := prod_range_succ _ _

lemma B_top (m i : ℕ) : B (m+1) (i+1) = B m i * (X + C ((m:ℚ) + 1)) := by
  unfold B
  rw [prod_range_succ']
  congr 1
  · apply prod_congr rfl
    intro x _
    congr 2
    push_cast; ring
  · simp

lemma B_shift (m j : ℕ) : B (m+1) j = B m j + C (j:ℚ) * B m (j-1) := by
  cases j with
  | zero => simp [B]
  | succ i =>
    rw [B_top, Nat.add_sub_cancel, B_succ]
    simp only [map_sub, map_add, Nat.cast_add, Nat.cast_one, map_one]
    ring

lemma B_comp (m j : ℕ) : (B m j).comp (X+1) = B (m+1) j := by
  unfold B
  rw [Polynomial.prod_comp]
  apply prod_congr rfl
  intro x _
  rw [add_comp, X_comp, C_comp]
  simp only [Nat.cast_add, Nat.cast_one, map_sub, map_add, map_one]
  ring

lemma B_Icc (m : ℕ) : ∏ i ∈ Icc 1 m, (X + C (i : ℚ)) = B m m := by
  induction m with
  | zero => simp [B]
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega), ih, B_top, Nat.cast_add, Nat.cast_one]

noncomputable def a (m k : ℕ) : ℚ := (m-k).factorial * ((2*m+1).choose (2*k) : ℚ)
noncomputable def e (m k : ℕ) : ℚ := (m-k).factorial * ((2*m+2).choose (2*k+1) : ℚ) / 2
noncomputable def A (m : ℕ) : ℚ[X] := ∑ j ∈ range (m+1), C (a m j) * B m j
noncomputable def E (m : ℕ) : ℚ[X] := ∑ j ∈ range (m+1), C (e m j) * B m j

lemma a_zero (m k : ℕ) (h : m < k) : a m k = 0 := by
  unfold a; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
lemma e_zero (m k : ℕ) (h : m < k) : e m k = 0 := by
  unfold e; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

def pr (f : ℕ → ℚ) (k : ℕ) : ℚ := if k = 0 then 0 else f (k-1)

lemma reindex (m n : ℕ) (f β γ : ℕ → ℚ) (α : ℚ) (h1 : f (n+1) = 0) (h2 : f (n+2) = 0)
    (g0 : γ 0 = 0) :
    ∑ j ∈ range (n+1), C (f j) * (C α * B m (j+1) + C (β j) * B m j + C (γ j) * B m (j-1))
    = ∑ k ∈ range (n+2), C (α * pr f k + β k * f k + γ (k+1) * f (k+1)) * B m k := by
  have p1 : ∑ j ∈ range (n+1), C (α * f j) * B m (j+1)
      = ∑ k ∈ range (n+2), C (α * pr f k) * B m k := by
    rw [sum_range_succ' _ (n+1)]
    simp [pr]
  have p2 : ∑ j ∈ range (n+1), C (β j * f j) * B m j
      = ∑ k ∈ range (n+2), C (β k * f k) * B m k := by
    rw [sum_range_succ _ (n+1), h1]
    simp
  have h2' : f (n+1+1) = 0 := h2
  have p3 : ∑ j ∈ range (n+1), C (γ j * f j) * B m (j-1)
      = ∑ k ∈ range (n+2), C (γ (k+1) * f (k+1)) * B m k := by
    rw [sum_range_succ' _ n, sum_range_succ _ (n+1), sum_range_succ _ n]
    simp [h1, h2', g0]
  simp only [map_add, add_mul, sum_add_distrib]
  rw [← p1, ← p2, ← p3, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [map_mul]
  ring

lemma ch (n k : ℕ) : (n.choose (k+1) : ℚ) * ((k:ℚ)+1) = n.choose k * ((n:ℚ)-k) := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have := congrArg (fun x : ℕ => (x:ℚ)) this
    simpa [Nat.cast_sub h] using this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k+1)]; simp

lemma odd_pr (m k : ℕ) (h : k ≤ m) :
    4 * pr (e m) k = 2 * pr (a m) k + 2 * k * (m-k).factorial * ((2*m+1).choose (2*k) : ℚ) := by
  cases k with
  | zero => simp [pr]
  | succ i =>
    simp only [pr, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, a, e]
    have hf : m - i = (m-(i+1)) + 1 := by omega
    have hp : (2*m+2).choose (2*i+1) = (2*m+1).choose (2*i) + (2*m+1).choose (2*i+1) :=
      Nat.choose_succ_succ' _ _
    have hc := ch (2*m+1) (2*i+1)
    have e2 : 2*(i+1) = 2*i+1+1 := by ring
    rw [hf, hp, e2, Nat.factorial_succ]
    obtain ⟨d, rfl⟩ : ∃ d, m = i+1+d := ⟨m-(i+1), by omega⟩
    rw [Nat.add_sub_cancel_left]
    push_cast at hc ⊢
    linear_combination (-(d.factorial:ℚ)) * hc

lemma even_pr (m k : ℕ) (h : k ≤ m+1) :
    a (m+1) k = 2 * pr (e m) k + (m+1-k).factorial * ((2*m+2).choose (2*k) : ℚ) := by
  cases k with
  | zero => simp [pr, a]
  | succ i =>
    simp only [pr, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, a, e]
    have e2 : 2*(i+1) = 2*i+1+1 := by ring
    have e3 : 2*(m+1)+1 = 2*m+2+1 := by ring
    have e4 : m+1-(i+1) = m-i := by omega
    rw [e2, e3, e4, Nat.choose_succ_succ' (2*m+2)]
    push_cast; ring

lemma odd_step (m : ℕ) : step (2*m+1) (A m) = E m := by
  have hodd : ¬ Even (2*m+1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
  have hd : (2*m+1-1)/2 = m := by omega
  unfold step
  rw [if_neg hodd, hd, B_Icc]
  have hne : (C (2:ℚ) * (2 * X + C ((2*m+1 : ℕ) : ℚ))) ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_ofNat, eval_zero, mul_zero, zero_add] at this
    have h2 : (0:ℚ) < ((2*m+1 : ℕ):ℚ) := Nat.cast_pos.2 (by omega)
    linarith
  have key : (X + C ((2*m+1 : ℕ):ℚ)) * A m
      + C (1 / 2 : ℚ) * (2 * X + C ((2*m+1 : ℕ):ℚ)) * (A m).comp (X + 1)
      + C (1 / 2 : ℚ) * (4 * X + C ((2*m+1 : ℕ):ℚ)) * B m m
      = C (2:ℚ) * (2 * X + C ((2*m+1 : ℕ):ℚ)) * E m := by
    have L : (X + C ((2*m+1 : ℕ):ℚ)) * A m
        + C (1 / 2 : ℚ) * (2 * X + C ((2*m+1 : ℕ):ℚ)) * (A m).comp (X + 1)
        = ∑ j ∈ range (m+1), C (a m j) * (C 2 * B m (j+1) + C ((m:ℚ)+3*j+3/2) * B m j
            + C ((j:ℚ)*(j-1/2)) * B m (j-1)) := by
      unfold A
      rw [Polynomial.sum_comp, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [mul_comp, C_comp, B_comp, B_shift]
      cases j with
      | zero =>
        have h1 := B_succ m 0
        rw [h1]
        apply Polynomial.funext
        intro x
        simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat, eval_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
        ring
      | succ i =>
        rw [Nat.add_sub_cancel, B_succ m (i+1), B_succ m i]
        apply Polynomial.funext
        intro x
        simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat, eval_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
        ring
    have R : C (2:ℚ) * (2 * X + C ((2*m+1 : ℕ):ℚ)) * E m
        = ∑ j ∈ range (m+1), C (e m j) * (C 4 * B m (j+1) + C (4*(j:ℚ)+2) * B m j
            + C 0 * B m (j-1)) := by
      unfold E
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [B_succ]
      apply Polynomial.funext
      intro x
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat, eval_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
      ring
    have T : C (1 / 2 : ℚ) * (4 * X + C ((2*m+1 : ℕ):ℚ)) * B m m
        = C 2 * B m (m+1) + C ((m:ℚ)+1/2) * B m m := by
      rw [B_succ]
      apply Polynomial.funext
      intro x
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat, eval_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
      ring
    rw [L, R, T, reindex m m (a m) (fun j => (m:ℚ)+3*j+3/2) (fun j => (j:ℚ)*(j-1/2)) 2
        (a_zero _ _ (by omega)) (a_zero _ _ (by omega)) (by simp),
      reindex m m (e m) (fun j => 4*(j:ℚ)+2) (fun _ => 0) 4
        (e_zero _ _ (by omega)) (e_zero _ _ (by omega)) rfl]
    rw [sum_range_succ _ (m+1), sum_range_succ _ (m+1), sum_range_succ _ m, sum_range_succ _ m]
    have S : ∑ k ∈ range m, C (2 * pr (a m) k + ((m:ℚ)+3*k+3/2) * a m k
          + (((k+1 : ℕ):ℚ)*(((k+1:ℕ):ℚ)-1/2)) * a m (k+1)) * B m k
        = ∑ k ∈ range m, C (4 * pr (e m) k + (4*(k:ℚ)+2) * e m k + 0 * e m (k+1)) * B m k := by
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      congr 2
      rw [odd_pr m k (by omega)]
      obtain ⟨d, rfl⟩ : ∃ d, m = k+d+1 := ⟨m-k-1, by omega⟩
      have f1 : k+d+1-k = d+1 := by omega
      have f2 : k+d+1-(k+1) = d := by omega
      have e2 : 2*(k+1) = 2*k+1+1 := by ring
      have hp : (2*(k+d+1)+2).choose (2*k+1)
          = (2*(k+d+1)+1).choose (2*k) + (2*(k+d+1)+1).choose (2*k+1) :=
        Nat.choose_succ_succ' _ _
      have h0 := ch (2*(k+d+1)+1) (2*k)
      have h1 := ch (2*(k+d+1)+1) (2*k+1)
      simp only [a, e, f1, f2, hp, e2, Nat.factorial_succ]
      push_cast at h0 h1 ⊢
      have q1 : ((2*(k+d+1)+1).choose (2*k+1) : ℚ)
          = (2*(k+d+1)+1).choose (2*k) * (2*d+3) / (2*k+1) := by
        rw [eq_div_iff (by positivity)]; linear_combination h0
      have q2 : ((2*(k+d+1)+1).choose (2*k+1+1) : ℚ)
          = (2*(k+d+1)+1).choose (2*k+1) * (2*d+2) / (2*k+2) := by
        rw [eq_div_iff (by positivity)]; linear_combination h1
      rw [q2, q1]
      field_simp
      try ring
    have M : 2 * pr (a m) m + ((m:ℚ)+3*m+3/2) * a m m
          + (((m+1 : ℕ):ℚ)*(((m+1:ℕ):ℚ)-1/2)) * a m (m+1) + ((m:ℚ)+1/2)
        = 4 * pr (e m) m + (4*(m:ℚ)+2) * e m m + 0 * e m (m+1) := by
      have c1 : (2*m+1).choose (2*m) = 2*m+1 := Nat.choose_succ_self_right _
      have c2 : (2*m+2).choose (2*m+1) = 2*m+2 := Nat.choose_succ_self_right _
      rw [odd_pr m m le_rfl, a_zero m (m+1) (by omega)]
      simp only [a, e, c1, c2, Nat.sub_self, Nat.factorial_zero]
      push_cast; ring
    have N : 2 * pr (a m) (m+1) + ((m:ℚ)+3*((m+1:ℕ):ℚ)+3/2) * a m (m+1)
          + ((((m+1)+1 : ℕ):ℚ)*((((m+1)+1:ℕ):ℚ)-1/2)) * a m (m+1+1) + 2
        = 4 * pr (e m) (m+1) + (4*((m+1:ℕ):ℚ)+2) * e m (m+1) + 0 * e m (m+1+1) := by
      have c1 : (2*m+1).choose (2*m) = 2*m+1 := Nat.choose_succ_self_right _
      have c2 : (2*m+2).choose (2*m+1) = 2*m+2 := Nat.choose_succ_self_right _
      rw [a_zero m (m+1) (by omega), a_zero m (m+1+1) (by omega), e_zero m (m+1) (by omega)]
      simp only [pr, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, a, e, c1, c2, Nat.sub_self, Nat.factorial_zero]
      push_cast; ring
    rw [S, ← M, ← N]
    simp only [map_add]
    ring
  rw [key]
  exact mul_div_cancel_left₀ _ hne

lemma even_step (m : ℕ) : step (2*m+2) (E m) = A (m+1) := by
  have hev : Even (2*m+2) := ⟨m+1, by ring⟩
  have hd : (2*m+2)/2-1 = m := by omega
  unfold step
  rw [if_pos hev, hd, B_Icc]
  have L : (X + C ((2*m+2 : ℕ):ℚ)) * E m
      + C (1 / 2 : ℚ) * (2 * X + C (((2*m+2 : ℕ):ℚ)+1)) * (E m).comp (X + 1)
      = ∑ j ∈ range (m+1), C (e m j) * (C 2 * B m (j+1) + C ((m:ℚ)+3*j+7/2) * B m j
          + C ((j:ℚ)*(j+1/2)) * B m (j-1)) := by
    unfold E
    rw [Polynomial.sum_comp, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [mul_comp, C_comp, B_comp, B_shift]
    cases j with
    | zero =>
      have h1 := B_succ m 0
      rw [h1]
      apply Polynomial.funext
      intro x
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat, eval_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
      ring
    | succ i =>
      rw [Nat.add_sub_cancel, B_succ m (i+1), B_succ m i]
      apply Polynomial.funext
      intro x
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat, eval_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
      ring
  have R : A (m+1) = ∑ j ∈ range (m+1+1), C (a (m+1) j) * (C 0 * B m (j+1) + C 1 * B m j
          + C (j:ℚ) * B m (j-1)) := by
    unfold A
    apply sum_congr rfl
    intro j _
    rw [B_shift]
    simp
  have T : C (1 / 4 : ℚ) * (4 * X + C ((2*m+2 : ℕ):ℚ)) * B m m
      = C 1 * B m (m+1) + C (((m:ℚ)+1)/2) * B m m := by
    rw [B_succ]
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat, eval_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    ring
  rw [L, R, T, reindex m m (e m) (fun j => (m:ℚ)+3*j+7/2) (fun j => (j:ℚ)*(j+1/2)) 2
      (e_zero _ _ (by omega)) (e_zero _ _ (by omega)) (by simp),
    reindex m (m+1) (a (m+1)) (fun _ => 1) (fun j => (j:ℚ)) 0
      (a_zero _ _ (by omega)) (a_zero _ _ (by omega)) (by simp)]
  rw [sum_range_succ _ (m+2), sum_range_succ _ (m+1), sum_range_succ _ m,
    sum_range_succ _ (m+1), sum_range_succ _ m]
  have Z : C (0 * pr (a (m+1)) (m+2) + 1 * a (m+1) (m+2) + (((m+2)+1 : ℕ):ℚ) * a (m+1) (m+2+1))
      = 0 := by
    rw [a_zero (m+1) (m+2) (by omega), a_zero (m+1) (m+2+1) (by omega)]; simp
  have S : ∑ k ∈ range m, C (2 * pr (e m) k + ((m:ℚ)+3*k+7/2) * e m k
        + (((k+1 : ℕ):ℚ)*(((k+1:ℕ):ℚ)+1/2)) * e m (k+1)) * B m k
      = ∑ k ∈ range m, C (0 * pr (a (m+1)) k + 1 * a (m+1) k
        + ((k+1 : ℕ):ℚ) * a (m+1) (k+1)) * B m k := by
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    congr 2
    rw [even_pr m k (by omega), even_pr m (k+1) (by omega)]
    have p1 : pr (e m) (k+1) = e m k := by simp [pr]
    rw [p1]
    obtain ⟨d, rfl⟩ : ∃ d, m = k+d+1 := ⟨m-k-1, by omega⟩
    have f1 : k+d+1-k = d+1 := by omega
    have f2 : k+d+1-(k+1) = d := by omega
    have f3 : k+d+1+1-k = d+1+1 := by omega
    have f4 : k+d+1+1-(k+1) = d+1 := by omega
    have e2 : 2*(k+1) = 2*k+1+1 := by ring
    have e3 : 2*k+1+1+1 = 2*(k+1)+1 := by ring
    have h0 := ch (2*(k+d+1)+2) (2*k)
    have h1 := ch (2*(k+d+1)+2) (2*k+1)
    have h2 := ch (2*(k+d+1)+2) (2*k+1+1)
    simp only [e, f1, f2, f3, f4, ← e3, e2, Nat.factorial_succ]
    push_cast at h0 h1 h2 ⊢
    have q0 : ((2*(k+d+1)+2).choose (2*k) : ℚ)
        = (2*(k+d+1)+2).choose (2*k+1) * (2*k+1) / (2*d+4) := by
      rw [eq_div_iff (by positivity)]; linear_combination -h0
    have q1 : ((2*(k+d+1)+2).choose (2*k+1+1) : ℚ)
        = (2*(k+d+1)+2).choose (2*k+1) * (2*d+3) / (2*k+2) := by
      rw [eq_div_iff (by positivity)]; linear_combination h1
    have q2 : ((2*(k+d+1)+2).choose (2*k+1+1+1) : ℚ)
        = (2*(k+d+1)+2).choose (2*k+1+1) * (2*d+2) / (2*k+3) := by
      rw [eq_div_iff (by positivity)]; linear_combination h2
    rw [q2, q1, q0]
    field_simp
    try ring
  have M : 2 * pr (e m) m + ((m:ℚ)+3*m+7/2) * e m m
        + (((m+1 : ℕ):ℚ)*(((m+1:ℕ):ℚ)+1/2)) * e m (m+1) + ((m:ℚ)+1)/2
      = 0 * pr (a (m+1)) m + 1 * a (m+1) m + ((m+1 : ℕ):ℚ) * a (m+1) (m+1) := by
    have c2 : (2*m+2).choose (2*m+1) = 2*m+2 := Nat.choose_succ_self_right _
    have c3 : (2*m+2).choose (2*(m+1)) = 1 := Nat.choose_self _
    have h0 := ch (2*m+2) (2*m)
    rw [c2] at h0
    have q0 : ((2*m+2).choose (2*m) : ℚ) = ((m:ℚ)+1) * (2*m+1) := by
      push_cast at h0; linear_combination (-1/2 : ℚ) * h0
    have p1 : pr (e m) (m+1) = e m m := by simp [pr]
    rw [even_pr m m (by omega), even_pr m (m+1) le_rfl, p1, e_zero m (m+1) (by omega)]
    have f1 : m+1-m = 1 := by omega
    simp only [e, c2, c3, q0, f1, Nat.sub_self, Nat.factorial_zero, Nat.factorial_one]
    push_cast; ring
  have N : 2 * pr (e m) (m+1) + ((m:ℚ)+3*((m+1:ℕ):ℚ)+7/2) * e m (m+1)
        + ((((m+1)+1 : ℕ):ℚ)*((((m+1)+1:ℕ):ℚ)+1/2)) * e m (m+1+1) + 1
      = 0 * pr (a (m+1)) (m+1) + 1 * a (m+1) (m+1) + (((m+1)+1 : ℕ):ℚ) * a (m+1) (m+1+1) := by
    have c2 : (2*m+2).choose (2*m+1) = 2*m+2 := Nat.choose_succ_self_right _
    have c3 : (2*(m+1)+1).choose (2*(m+1)) = 2*(m+1)+1 := Nat.choose_succ_self_right _
    rw [a_zero (m+1) (m+1+1) (by omega), e_zero m (m+1) (by omega), e_zero m (m+1+1) (by omega)]
    simp only [pr, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, a, e, c2, c3, Nat.sub_self, Nat.factorial_zero]
    push_cast; ring
  rw [S, Z, ← M, ← N]
  simp only [map_add, zero_mul, add_zero]
  ring

lemma P_succ (n : ℕ) (h : 2 ≤ n) : P (n+1) = step n (P n) := by
  rw [P, if_neg (by omega)]

lemma closed (m : ℕ) : P (2*m+1) = A m ∧ P (2*m+2) = E m := by
  induction m with
  | zero =>
    have h1 : P 1 = 1 := by
      show P (0+1) = 1
      rw [P, if_pos (by omega)]
    have h2 : P 2 = 1 := by
      show P (1+1) = 1
      rw [P, if_pos (by omega)]
    have h3 : A 0 = 1 := by simp [A, a, B]
    have h4 : E 0 = 1 := by norm_num [E, e, B]
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  | succ m ih =>
    have h1 : P (2*(m+1)+1) = A (m+1) := by
      have : 2*(m+1)+1 = (2*m+2)+1 := by ring
      rw [this, P_succ _ (by omega), ih.2, even_step]
    refine ⟨h1, ?_⟩
    have : 2*(m+1)+2 = (2*(m+1)+1)+1 := by ring
    rw [this, P_succ _ (by omega), h1, odd_step]

lemma B_monic (m j : ℕ) : (B m j).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_add_C _)
lemma B_deg (m j : ℕ) : (B m j).natDegree = j := by
  unfold B
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]
lemma B_self (m j : ℕ) : (B m j).coeff j = 1 := by
  have := (B_monic m j).coeff_natDegree
  rwa [B_deg] at this
lemma B_high (m j k : ℕ) (h : j < k) : (B m j).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [B_deg]; exact h)

/-- nonnegative coefficients -/
def NN (p : ℚ[X]) : Prop := ∀ k, 0 ≤ p.coeff k

lemma NN_mul {p q : ℚ[X]} (hp : NN p) (hq : NN q) : NN (p*q) := by
  intro k
  rw [coeff_mul]
  exact sum_nonneg (fun x _ => mul_nonneg (hp _) (hq _))

lemma NN_lin (c : ℚ) (hc : 0 ≤ c) : NN (X + C c) := by
  intro k
  rw [coeff_add, coeff_X, coeff_C]
  split_ifs <;> linarith

lemma NN_prod (s : Finset ℕ) (f : ℕ → ℚ) (h : ∀ i ∈ s, 0 ≤ f i) :
    NN (∏ i ∈ s, (X + C (f i))) := by
  apply prod_induction _ NN (fun _ _ => NN_mul)
  · intro k; rw [coeff_one]; split_ifs <;> norm_num
  · exact fun i hi => NN_lin _ (h i hi)

lemma NN_B (m j : ℕ) (h : j ≤ m) : NN (B m j) := by
  apply NN_prod
  intro i hi
  rw [mem_range] at hi
  have : (i:ℚ) ≤ m := by exact_mod_cast (by omega : i ≤ m)
  linarith

/-- positivity of the coefficients of a product of positive linear factors -/
lemma pos_prod (s : Finset ℕ) (f : ℕ → ℚ) (h : ∀ i ∈ s, 0 < f i) :
    ∀ k ≤ s.card, 0 < (∏ i ∈ s, (X + C (f i))).coeff k := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k hk
    simp at hk
    subst hk; simp
  | insert x s hx ih =>
    intro k hk
    have ih' := ih (fun i hi => h i (mem_insert_of_mem hi))
    have nn := NN_prod s f (fun i hi => (h i (mem_insert_of_mem hi)).le)
    have hf := h x (mem_insert_self _ _)
    rw [prod_insert hx, add_mul, coeff_add, coeff_C_mul]
    rw [card_insert_of_notMem hx] at hk
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, zero_add]
      exact mul_pos hf (ih' 0 (by omega))
    | succ i =>
      rw [coeff_X_mul]
      exact add_pos_of_pos_of_nonneg (ih' i (by omega)) (mul_nonneg hf.le (nn _))

noncomputable def dd (m j : ℕ) : ℚ := (((2*m+1).choose (2*j) : ℚ) - (2*m+1).choose (2*j+1)) / 2

lemma diff_eq (m : ℕ) : A m - E m = ∑ j ∈ range (m+1), C (dd m j * (m-j).factorial) * B m j := by
  unfold A E
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sub_mul, ← map_sub]
  congr 2
  have hp : (2*m+2).choose (2*j+1) = (2*m+1).choose (2*j) + (2*m+1).choose (2*j+1) :=
    Nat.choose_succ_succ' _ _
  simp only [a, e, dd, hp]
  push_cast; ring

lemma dd_anti (m j : ℕ) (h : j ≤ m) : dd m (m-j) = - dd m j := by
  have h1 : (2*m+1).choose (2*(m-j)) = (2*m+1).choose (2*j+1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have h2 : (2*m+1).choose (2*(m-j)+1) = (2*m+1).choose (2*j) :=
    Nat.choose_symm_of_eq_add (by omega)
  unfold dd
  rw [h1, h2]; ring

lemma dd_nonneg (m l : ℕ) (h : l ≤ m) (h2 : m < 2*l) : 0 ≤ dd m l := by
  have hc := ch (2*m+1) (2*l)
  push_cast at hc
  have hl : (m:ℚ)+1 ≤ 2*l := by exact_mod_cast (by omega : m+1 ≤ 2*l)
  have h0 : (0:ℚ) ≤ ((2*m+1).choose (2*l) : ℚ) := by positivity
  have : ((2*m+1).choose (2*l+1) : ℚ) ≤ (2*m+1).choose (2*l) := by
    have hpos : (0:ℚ) < 2*l+1 := by positivity
    apply le_of_mul_le_mul_right _ hpos
    rw [hc]
    apply mul_le_mul_of_nonneg_left _ h0
    linarith
  unfold dd; linarith

/-- the paired term -/
noncomputable def T (m l : ℕ) : ℚ[X] :=
  C ((m-l).factorial : ℚ) * B m l - C (l.factorial : ℚ) * B m (m-l)

lemma T_prop (m l : ℕ) (h : l ≤ m) (h2 : m < 2*l) :
    (T m l).coeff 0 = 0 ∧ NN (T m l) ∧ (l = m → ∀ k, 1 ≤ k → k ≤ m → 0 < (T m l).coeff k) := by
  obtain ⟨j, hj⟩ : ∃ j, j = m - l := ⟨_, rfl⟩
  have hjl : j ≤ l := by omega
  set Q : ℚ[X] := ∏ i ∈ Ico j l, (X + C ((m:ℚ) - i)) with hQ
  have hB : B m l = B m j * Q := (prod_range_mul_prod_Ico _ hjl).symm
  have hfac : ∀ t, j ≤ t → t ≤ l →
      (j.factorial : ℚ) * (∏ i ∈ Ico j t, ((m:ℚ) - i)) * ((m-t).factorial : ℚ)
        = (j.factorial : ℚ) * ((m-j).factorial : ℚ) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; simp
    | succ t ht ih =>
      intro htl
      rw [prod_Ico_succ_top ht, ← ih (by omega)]
      have : m - t = (m-(t+1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
      have c : (((m-(t+1))+1 : ℕ) : ℚ) = (m:ℚ) - t := by
        rw [← this, Nat.cast_sub (by omega)]
      push_cast at c ⊢
      linear_combination (-((j.factorial : ℚ) * (∏ i ∈ Ico j t, ((m:ℚ) - i))
        * ((m-(t+1)).factorial : ℚ))) * c
  have hQ0 : (j.factorial : ℚ) * Q.coeff 0 = (l.factorial : ℚ) := by
    have h3 := hfac l hjl le_rfl
    have e1 : m - l = j := hj.symm
    have e2 : m - j = l := by omega
    rw [e1, e2] at h3
    have e3 : Q.coeff 0 = ∏ i ∈ Ico j l, ((m:ℚ) - i) := by
      rw [coeff_zero_eq_eval_zero, hQ, eval_prod]
      simp
    rw [e3]
    have : (j.factorial : ℚ) ≠ 0 := by positivity
    exact mul_right_cancel₀ this (by rw [h3]; ring)
  have hT : T m l = B m j * (C (j.factorial : ℚ) * Q - C (l.factorial : ℚ)) := by
    unfold T
    rw [← hj, hB]; ring
  have hpos : ∀ i ∈ Ico j l, (0:ℚ) < (m:ℚ) - i := by
    intro i hi
    rw [mem_Ico] at hi
    have : (i:ℚ) < m := by exact_mod_cast (by omega : i < m)
    linarith
  have nnQ : NN Q := NN_prod _ (fun i => (m:ℚ) - i) (fun i hi => (hpos i hi).le)
  have hR : NN (C (j.factorial : ℚ) * Q - C (l.factorial : ℚ)) := by
    intro k
    rw [coeff_sub, coeff_C_mul, coeff_C]
    split_ifs with hk
    · subst hk; rw [hQ0]; simp
    · rw [sub_zero]; exact mul_nonneg (by positivity) (nnQ k)
  have hR0 : (C (j.factorial : ℚ) * Q - C (l.factorial : ℚ)).coeff 0 = 0 := by
    rw [coeff_sub, coeff_C_mul, coeff_C_zero, hQ0, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · rw [hT, mul_coeff_zero, hR0, mul_zero]
  · rw [hT]; exact NN_mul (NN_B m j (by omega)) hR
  · intro hlm k hk1 hkm
    have j0 : j = 0 := by omega
    have : B m j = 1 := by rw [j0]; simp [B]
    rw [hT, this, one_mul, coeff_sub, coeff_C_mul, coeff_C, if_neg (by omega), sub_zero]
    apply mul_pos (by positivity)
    exact pos_prod _ (fun i => (m:ℚ) - i) hpos k (by rw [Nat.card_Ico]; omega)

lemma diff_pairs (m : ℕ) :
    A m - E m = ∑ l ∈ (range (m+1)).filter (fun l => m < 2*l), C (dd m l) * T m l := by
  rw [diff_eq, ← sum_filter_add_sum_filter_not (range (m+1)) (fun l => m < 2*l)]
  have : ∑ j ∈ (range (m+1)).filter (fun l => ¬ m < 2*l), C (dd m j * (m-j).factorial) * B m j
      = ∑ l ∈ (range (m+1)).filter (fun l => m < 2*l),
          -(C (dd m l) * (C (l.factorial : ℚ) * B m (m-l))) := by
    symm
    apply sum_bij_ne_zero (fun l _ _ => m - l)
    · intro l hl _
      simp only [mem_filter, mem_range] at hl ⊢
      refine ⟨by omega, ?_⟩
      intro hc
      omega
    · intro x hx _ y hy _ hxy
      simp only [mem_filter, mem_range] at hx hy
      change m - x = m - y at hxy
      omega
    · intro j hj hne
      simp only [mem_filter, mem_range] at hj
      have hjm : j ≤ m := by omega
      have hmid : 2*j ≠ m := by
        intro hc
        apply hne
        have h1 := dd_anti m j hjm
        rw [show m - j = j by omega] at h1
        have : dd m j = 0 := by linarith
        simp [this]
      have e1 : m - (m-j) = j := by omega
      refine ⟨m-j, ?_, ?_, e1⟩
      · simp only [mem_filter, mem_range]; omega
      · intro hz
        apply hne
        rw [e1, dd_anti m j hjm] at hz
        rw [← hz]
        simp only [map_neg, map_mul]; ring
    · intro l hl _
      simp only [mem_filter, mem_range] at hl
      have hlm : l ≤ m := by omega
      show _ = C (dd m (m-l) * ((m-(m-l)).factorial : ℚ)) * B m (m-l)
      rw [dd_anti m l hlm, show m - (m-l) = l by omega]
      simp only [map_neg, map_mul]; ring
  rw [this, ← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  unfold T
  rw [map_mul]; ring

lemma part3 (m k : ℕ) (hk : k ≤ m) :
    (E m).coeff k ≤ (A m).coeff k ∧ ((E m).coeff k = (A m).coeff k ↔ k = 0) := by
  have hd : (A m).coeff k - (E m).coeff k
      = ∑ l ∈ (range (m+1)).filter (fun l => m < 2*l), dd m l * (T m l).coeff k := by
    rw [← coeff_sub, diff_pairs, finset_sum_coeff]
    simp only [coeff_C_mul]
  have hnn : ∀ l ∈ (range (m+1)).filter (fun l => m < 2*l), 0 ≤ dd m l * (T m l).coeff k := by
    intro l hl
    simp only [mem_filter, mem_range] at hl
    exact mul_nonneg (dd_nonneg m l (by omega) hl.2) ((T_prop m l (by omega) hl.2).2.1 k)
  have h0 := sum_nonneg hnn
  refine ⟨by linarith, ?_, ?_⟩
  · intro heq
    by_contra hk0
    have hm : m ∈ (range (m+1)).filter (fun l => m < 2*l) := by
      simp only [mem_filter, mem_range]; omega
    have h1 := single_le_sum hnn hm
    have h2 : 0 < dd m m := by
      have c1 : (2*m+1).choose (2*m) = 2*m+1 := Nat.choose_succ_self_right _
      have c2 : (2*m+1).choose (2*m+1) = 1 := Nat.choose_self _
      have : (1:ℚ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      unfold dd; rw [c1, c2]; push_cast; linarith
    have h3 := (T_prop m m le_rfl (by omega)).2.2 rfl k (by omega) hk
    have h4 := mul_pos h2 h3
    linarith
  · intro hk0
    have : ∑ l ∈ (range (m+1)).filter (fun l => m < 2*l), dd m l * (T m l).coeff k = 0 := by
      apply sum_eq_zero
      intro l hl
      simp only [mem_filter, mem_range] at hl
      rw [hk0, (T_prop m l (by omega) hl.2).1, mul_zero]
    linarith

def IP (p : ℚ[X]) : Prop := ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = p

lemma B_int (m j : ℕ) : ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = B m j := by
  refine ⟨∏ i ∈ range j, (X + C ((m:ℤ) - i)), ?_⟩
  unfold B
  rw [Polynomial.map_prod]
  apply prod_congr rfl
  intro i _
  simp

lemma prime_dvd (m j : ℕ) (hp : (2*m+1).Prime) (hj : 1 ≤ j) :
    ∃ z : ℤ, (A m).coeff j = ((2*m+1 : ℕ):ℚ) * z := by
  have : ∀ i ∈ range (m+1), ∃ z : ℤ, a m i * (B m i).coeff j = ((2*m+1 : ℕ):ℚ) * z := by
    intro i hi
    rw [mem_range] at hi
    rcases Nat.eq_zero_or_pos i with h | h
    · refine ⟨0, ?_⟩
      rw [h, B_high m 0 j (by omega)]; simp
    · obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := 2*i) (by omega) (by omega)
      obtain ⟨q, hq⟩ := B_int m i
      refine ⟨(m-i).factorial * c * q.coeff j, ?_⟩
      rw [← hq, coeff_map, a, hc]
      simp only [eq_intCast]
      push_cast; ring
  choose! z hz using this
  refine ⟨∑ i ∈ range (m+1), z i, ?_⟩
  unfold A
  rw [finset_sum_coeff, Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [coeff_C_mul, hz i hi]

lemma composite (m : ℕ) (hm : 1 ≤ m) (hnp : ¬ (2*m+1).Prime)
    (H : ∀ j : ℕ, 1 ≤ j → ∃ z : ℤ, (A m).coeff j = ((2*m+1 : ℕ):ℚ) * z) : False := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2*m+1 := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p, p = n.minFac := ⟨_, rfl⟩
  have hp : p.Prime := by rw [hpdef]; exact Nat.minFac_prime (by omega)
  have hpn : p ∣ n := by rw [hpdef]; exact Nat.minFac_dvd n
  have hplt : p < n := by
    have h1 := Nat.le_of_dvd (by omega) hpn
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      apply hnp
      rw [← hn, ← h]; exact hp
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · rw [h] at hpn; omega
    · exact h
  have hp2 := hp.two_le
  -- the bad index
  obtain ⟨j0, hj0⟩ : ∃ j, 2*j = n - p := ⟨(n-p)/2, by omega⟩
  let Bad : ℕ → Prop := fun j => ¬ n ∣ (m-j).factorial * n.choose (2*j)
  have hbad : Bad j0 := by
    intro hdvd
    have hr : m - j0 < p := by omega
    have cop : Nat.Coprime n (m-j0).factorial := by
      apply Nat.coprime_of_dvd
      intro q hq hqn hqf
      have h1 := (hq.dvd_factorial).1 hqf
      have h2 : p ≤ q := by rw [hpdef]; exact Nat.minFac_le_of_dvd hq.two_le hqn
      omega
    have h1 : n ∣ n.choose (2*j0) := cop.dvd_of_dvd_mul_left hdvd
    rw [hj0, Nat.choose_symm hplt.le] at h1
    obtain ⟨c, hc⟩ := h1
    have h2 : n * (n-1).choose (p-1) = n.choose p * p := by
      have e1 : n-1+1 = n := by omega
      have e2 : p-1+1 = p := by omega
      first
        | (have := Nat.add_one_mul_choose_eq (n-1) (p-1); rwa [e1, e2] at this)
        | (have := Nat.succ_mul_choose_eq (n-1) (p-1)
           simp only [Nat.succ_eq_add_one] at this
           rwa [e1, e2] at this)
    have h3 : (n-1).choose (p-1) = p * c := by
      have : n * (n-1).choose (p-1) = n * (p * c) := by rw [h2, hc]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have h4 : p ∣ (n-1).descFactorial (p-1) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, h3]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [Nat.descFactorial_eq_prod_range] at h4
    obtain ⟨i, hi, hdi⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 h4
    rw [mem_range] at hi
    have h5 : p ∣ i+1 := by
      have : p ∣ n - (n-1-i) := by
        first
          | exact Nat.dvd_sub hpn hdi
          | exact Nat.dvd_sub' hpn hdi
          | exact Nat.dvd_sub (by omega) hpn hdi
      rwa [show n - (n-1-i) = i+1 by omega] at this
    have := Nat.le_of_dvd (by omega) h5
    omega
  classical
  have hj0m : j0 ≤ m := by omega
  obtain ⟨J, hJ⟩ : ∃ J, J = Nat.findGreatest Bad m := ⟨_, rfl⟩
  have hJbad : Bad J := by rw [hJ]; exact Nat.findGreatest_spec hj0m hbad
  have hJm : J ≤ m := by rw [hJ]; exact Nat.findGreatest_le m
  have hJ1 : 1 ≤ J := by
    have : j0 ≤ J := by rw [hJ]; exact Nat.le_findGreatest hj0m hbad
    omega
  have hgood : ∀ i, J < i → i ≤ m → n ∣ (m-i).factorial * n.choose (2*i) := by
    intro i hi him
    have := Nat.findGreatest_is_greatest (P := Bad) (by rw [← hJ]; exact hi) him
    exact not_not.1 this
  have : ∀ i ∈ (range (m+1)).erase J,
      ∃ z : ℤ, a m i * (B m i).coeff J = (n:ℚ) * z := by
    intro i hi
    rw [mem_erase, mem_range] at hi
    rcases lt_or_gt_of_ne hi.1 with h | h
    · refine ⟨0, ?_⟩
      rw [B_high m i J h]; simp
    · obtain ⟨c, hc⟩ := hgood i h (by omega)
      obtain ⟨q, hq⟩ := B_int m i
      refine ⟨c * q.coeff J, ?_⟩
      have : a m i = (n:ℚ) * c := by
        unfold a
        rw [← hn]
        exact_mod_cast hc
      rw [← hq, coeff_map, this]
      simp only [eq_intCast]
      push_cast; ring
  choose! z hz using this
  obtain ⟨w, hw⟩ := H J hJ1
  have hs : (A m).coeff J = a m J + (n:ℚ) * ((∑ i ∈ (range (m+1)).erase J, z i : ℤ) : ℚ) := by
    unfold A
    rw [finset_sum_coeff, ← add_sum_erase _ _ (mem_range.2 (by omega : J < m+1)),
      coeff_C_mul, B_self, mul_one, Int.cast_sum, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [coeff_C_mul, hz i hi]
  rw [← hn] at hw
  apply hJbad
  have : (((m-J).factorial * n.choose (2*J) : ℕ) : ℤ)
      = (n:ℤ) * (w - ∑ i ∈ (range (m+1)).erase J, z i) := by
    have h' : a m J = (n:ℚ) * ((w:ℚ) - ((∑ i ∈ (range (m+1)).erase J, z i : ℤ) : ℚ)) := by
      rw [hs] at hw; linear_combination hw
    unfold a at h'
    rw [← hn] at h'
    exact_mod_cast h'
  exact Int.natCast_dvd_natCast.1 ⟨_, this⟩

end A174

open A174

theorem OMA.solution : type_of% @OMA.S_oeis_a174531.main := by
  constructor
  · intro n hn h2 j hj
    obtain ⟨t, ht⟩ := hn
    obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+2 := ⟨t-1, by omega⟩
    rw [show 2*m+2-1 = 2*m+1 by omega, (closed m).1, (closed m).2]
    exact part3 m j (by omega)
  · intro n h2
    rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, t = m+1 := ⟨t-1, by omega⟩
      rw [show 2*(m+1) = 2*m+2 by ring, (closed m).2]
      constructor
      · intro H
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; exact Nat.prime_two
        · exfalso
          obtain ⟨z, hz⟩ := H m h
          have hc : (E m).coeff m = (m:ℚ)+1 := by
            unfold E
            rw [finset_sum_coeff, sum_range_succ, sum_eq_zero, zero_add, coeff_C_mul, B_self]
            · have c2 : (2*m+2).choose (2*m+1) = 2*m+2 := Nat.choose_succ_self_right _
              simp only [e, c2, Nat.sub_self, Nat.factorial_zero]
              push_cast; ring
            · intro i hi
              rw [mem_range] at hi
              rw [coeff_C_mul, B_high m i m hi, mul_zero]
          rw [hc] at hz
          have : (1:ℤ) = 2 * z := by
            have h' : ((m:ℚ)+1) * 1 = ((m:ℚ)+1) * (2 * z) := by
              push_cast at hz; linear_combination hz
            have := mul_left_cancel₀ (by positivity) h'
            exact_mod_cast this
          omega
      · intro hp j hj
        have : m = 0 := by
          have := (Nat.Prime.even_iff hp).1 ⟨m+1, by ring⟩
          omega
        subst this
        refine ⟨0, ?_⟩
        have : E 0 = 1 := by simp [E, e, B]
        rw [this, coeff_one, if_neg (by omega)]; simp
    · rw [(closed t).1]
      constructor
      · intro H
        by_contra hnp
        exact composite t (by omega) hnp H
      · intro hp j hj
        exact prime_dvd t j hp hj
