import OMAStatements.S_mo_450857
import Mathlib


namespace OMA.S_mo_450857

open Finset PowerSeries

lemma qi (n : ℕ) : E2 (n + 1) 0 = 0 := by rw [E2]

lemma qh (k : ℕ) : E2 0 (k + 1) = 0 := by rw [E2]

lemma q7 (n k : ℕ) :
    E2 (n + 1) (k + 1) =
      ((k : ℤ) + 1) * E2 n (k + 1) + (2 * ((n : ℤ) + 1) - ((k : ℤ) + 1)) * E2 n k := by
  rw [E2]

lemma qr : ∀ n k : ℕ, n < k → E2 n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact qh k
  | succ n ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [q7, ih (k + 1) (by omega), ih k (by omega), mul_zero, mul_zero, add_zero]

def w (n k : ℕ) : ℚ := (E2 n k : ℚ) * 2 ^ k

lemma qj (n : ℕ) : w (n + 1) 0 = 0 := by
  rw [w, qi]
  simp

lemma w_top (n : ℕ) : w n (n + 1) = 0 := by
  rw [w, qr n (n + 1) (Nat.lt_succ_self n)]
  simp

lemma qk (n k : ℕ) :
    w (n + 1) (k + 1) =
      ((k : ℚ) + 1) * w n (k + 1) + 2 * (2 * (n : ℚ) + 1 - k) * w n k := by
  unfold w
  rw [q7]
  push_cast
  ring

lemma qq (n : ℕ) (g : ℕ → PowerSeries ℚ) :
    ∑ k ∈ range (n + 1 + 1), C (w (n + 1) k) * g k =
      ∑ k ∈ range (n + 1),
        C (w n k) * (C (k : ℚ) * g k + C 2 * (C 2 * C (n : ℚ) + 1 - C (k : ℚ)) * g (k + 1)) := by
  have hC : ∀ k : ℕ, C (w (n + 1) (k + 1)) =
      (C (k : ℚ) + 1) * C (w n (k + 1)) +
        C 2 * (C 2 * C (n : ℚ) + 1 - C (k : ℚ)) * C (w n k) := by
    intro k
    rw [qk]
    simp only [map_add, map_mul, map_sub, map_one]
  have hF : ∑ k ∈ range (n + 1), (C (k : ℚ) + 1) * C (w n (k + 1)) * g (k + 1) =
      ∑ k ∈ range (n + 1), C (k : ℚ) * C (w n k) * g k := by
    have h1 := sum_range_succ' (fun k : ℕ => C (k : ℚ) * C (w n k) * g k) (n + 1)
    have h2 := sum_range_succ (fun k : ℕ => C (k : ℚ) * C (w n k) * g k) (n + 1)
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, map_add,
      map_one] at h1
    simp only [w_top, map_zero, mul_zero, zero_mul, add_zero] at h2
    rw [← h1, h2]
  have hsum : ∀ k ∈ range (n + 1), C (w (n + 1) (k + 1)) * g (k + 1) =
      (C (k : ℚ) + 1) * C (w n (k + 1)) * g (k + 1) +
        C 2 * (C 2 * C (n : ℚ) + 1 - C (k : ℚ)) * C (w n k) * g (k + 1) := by
    intro k _
    rw [hC k, add_mul]
  rw [sum_range_succ' (fun k : ℕ => C (w (n + 1) k) * g k) (n + 1), qj, map_zero,
    zero_mul, add_zero, sum_congr rfl hsum, sum_add_distrib, hF, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

noncomputable def W : PowerSeries ℚ := 1 - X

noncomputable def B : PowerSeries ℚ := 1 - C 2 * X

noncomputable def Bi : PowerSeries ℚ := B⁻¹

lemma qc : constantCoeff W = 1 := by simp [W]

lemma q5 : constantCoeff B = 1 := by simp [B]

lemma q2 : constantCoeff Bi = 1 := by
  rw [Bi, constantCoeff_inv, q5, inv_one]

lemma qp : B * Bi = 1 := by
  rw [Bi]
  exact PowerSeries.mul_inv_cancel B (by rw [q5]; exact one_ne_zero)

lemma B_eq : B = C 2 * W - 1 := by
  have h2 : (C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat C 2
  rw [B, W, h2]
  ring

lemma qx : derivative ℚ W = -1 := by simp [W]

lemma qy : derivative ℚ B = -C 2 := by simp [B]

lemma qs : derivative ℚ Bi = C 2 * Bi ^ 2 := by
  rw [Bi, derivative_inv', qy]
  ring

lemma q6 (k : ℕ) : W * derivative ℚ (W ^ k) = -(C (k : ℚ) * W ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, qx, smul_eq_mul, smul_eq_mul, Nat.cast_succ, map_add,
      map_one]
    linear_combination W * ih

lemma qf (r : ℕ) : derivative ℚ (Bi ^ r) = C 2 * C (r : ℚ) * Bi ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Derivation.leibniz, ih, qs, smul_eq_mul, smul_eq_mul, Nat.cast_succ,
      map_add, map_one]
    ring

lemma qd (n k : ℕ) :
    W * derivative ℚ (W ^ k * Bi ^ (2 * n + 1)) =
      B * (C (k : ℚ) * (W ^ k * Bi ^ (2 * n + 3)) +
        C 2 * (C 2 * C (n : ℚ) + 1 - C (k : ℚ)) * (W ^ (k + 1) * Bi ^ (2 * n + 3))) := by
  have h1 := q6 k
  have h2 := qf (2 * n + 1)
  have h3 : (C ((2 * n + 1 : ℕ) : ℚ) : PowerSeries ℚ) = C 2 * C (n : ℚ) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul, map_one]
  rw [h3] at h2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h2]
  linear_combination (Bi ^ (2 * n + 1)) * h1 +
    (-(C (k : ℚ) * W ^ k * Bi ^ (2 * n + 2))
      - C 2 * (C 2 * C (n : ℚ) + 1 - C (k : ℚ)) * W ^ (k + 1) * Bi ^ (2 * n + 2)
      + C (k : ℚ) * W ^ k * Bi ^ (2 * n + 1)) * qp +
    (-(C (k : ℚ) * W ^ k * Bi ^ (2 * n + 2))) * B_eq

noncomputable def c (n : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ range (n + 1), C (w n k) * (W ^ k * Bi ^ (2 * n + 1))

lemma qt : c 0 = Bi := by
  simp [c, w, E2]

lemma qg (n : ℕ) : coeff 0 (c n) = (a n : ℚ) := by
  rw [coeff_zero_eq_constantCoeff_apply, c, map_sum, a, Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  simp [w, qc, q2]

lemma q8 (n : ℕ) : B * c (n + 1) = W * derivative ℚ (c n) := by
  unfold c
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 from by omega,
    qq n (fun k => W ^ k * Bi ^ (2 * n + 3)), map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]
  linear_combination (-(C (w n k))) * qd n k

lemma q3 (j : ℕ) (g : PowerSeries ℚ) :
    coeff (j + 1) (B * g) = coeff (j + 1) g - 2 * coeff j g := by
  have h : B * g = g - C 2 * (X * g) := by
    unfold B
    ring
  rw [h, map_sub, coeff_C_mul, coeff_succ_X_mul]

lemma qa (g : PowerSeries ℚ) : coeff 0 (B * g) = coeff 0 g := by
  have h : B * g = g - C 2 * (X * g) := by
    unfold B
    ring
  rw [h, map_sub, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero]

lemma qb (j : ℕ) (g : PowerSeries ℚ) :
    coeff (j + 1) (W * g) = coeff (j + 1) g - coeff j g := by
  have h : W * g = g - X * g := by
    unfold W
    ring
  rw [h, map_sub, coeff_succ_X_mul]

lemma q9 (g : PowerSeries ℚ) : coeff 0 (W * g) = coeff 0 g := by
  have h : W * g = g - X * g := by
    unfold W
    ring
  rw [h, map_sub, coeff_zero_X_mul, sub_zero]

noncomputable def u (n j : ℕ) : ℚ := coeff j (c n)

lemma qe (n : ℕ) : u n 0 = (a n : ℚ) := qg n

lemma ql : u 0 0 = 1 := by
  rw [u, qt, coeff_zero_eq_constantCoeff_apply, q2]

lemma qm (j : ℕ) : u 0 (j + 1) = 2 * u 0 j := by
  have h := congrArg (coeff (j + 1)) qp
  rw [q3, coeff_one, if_neg (Nat.succ_ne_zero j)] at h
  rw [u, u, qt]
  linear_combination h

lemma qn (n : ℕ) : u (n + 1) 0 = u n 1 := by
  have h := congrArg (coeff 0) (q8 n)
  rw [qa, q9, coeff_derivative] at h
  rw [u, u, h]
  simp

lemma qo (n j : ℕ) :
    u (n + 1) (j + 1) =
      2 * u (n + 1) j + ((j : ℚ) + 2) * u n (j + 2) - ((j : ℚ) + 1) * u n (j + 1) := by
  have h := congrArg (coeff (j + 1)) (q8 n)
  rw [q3, qb, coeff_derivative, coeff_derivative,
    show j + 1 + 1 = j + 2 from rfl] at h
  push_cast at h
  unfold u
  linear_combination h

noncomputable def Xs (j : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => u n j

noncomputable def Ys (j : ℕ) : PowerSeries ℚ := Xs j - C ((j : ℚ) + 1) * X * Xs (j + 1)

lemma q0 (j : ℕ) : coeff 0 (Ys j) = u 0 j := by
  rw [Ys, map_sub, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero, Xs, coeff_mk]

lemma q1 (j n : ℕ) :
    coeff (n + 1) (Ys j) = u (n + 1) j - ((j : ℚ) + 1) * u n (j + 1) := by
  rw [Ys, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, Xs, Xs, coeff_mk, coeff_mk]

lemma qA (j : ℕ) : Ys (j + 1) = Ys j + Xs j := by
  ext n
  cases n with
  | zero =>
    rw [map_add, q0, q0, Xs, coeff_mk, qm]
    ring
  | succ n =>
    rw [map_add, q1, q1, Xs, coeff_mk, qo,
      show j + 1 + 1 = j + 2 from rfl]
    push_cast
    ring

lemma qz : Ys 0 = 1 := by
  ext n
  cases n with
  | zero => rw [q0, ql, coeff_one, if_pos rfl]
  | succ n =>
    rw [q1, qn, coeff_one, if_neg (Nat.succ_ne_zero n)]
    simp

lemma qu (j : ℕ) : G 0 j = 1 := by rw [G]

lemma qv (m j : ℕ) :
    G (m + 1) j =
      (1 - C ((j : ℚ) + 1) * X * (G m (j + 1))⁻¹) *
        (1 + C ((j : ℚ) + 1) * X * (G m (j + 1))⁻¹)⁻¹ := by
  rw [G]

lemma q4 (m j : ℕ) : constantCoeff (G m j) = 1 := by
  cases m with
  | zero => rw [qu, map_one]
  | succ m =>
    rw [qv]
    simp

lemma qw : ∀ m j : ℕ, X ^ (m + 1) ∣ G m j * Xs j - Ys j := by
  intro m
  induction m with
  | zero =>
    intro j
    refine ⟨C ((j : ℚ) + 1) * Xs (j + 1), ?_⟩
    rw [qu, Ys]
    ring
  | succ m ih =>
    intro j
    obtain ⟨e, he⟩ := ih (j + 1)
    obtain ⟨g, hg⟩ : ∃ g : PowerSeries ℚ, g = G m (j + 1) := ⟨_, rfl⟩
    have hg1 : g * g⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel g (by rw [hg, q4]; exact one_ne_zero)
    obtain ⟨d, hd⟩ : ∃ d : PowerSeries ℚ, d = 1 + C ((j : ℚ) + 1) * X * g⁻¹ := ⟨_, rfl⟩
    have hd1 : d * d⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel d (by rw [hd]; simp)
    have hY : Ys (j + 1) = Ys j + Xs j := qA j
    have hYdef : Ys j = Xs j - C ((j : ℚ) + 1) * X * Xs (j + 1) := by rw [Ys]
    rw [← hg] at he
    refine ⟨d⁻¹ * C ((j : ℚ) + 1) * g⁻¹ * e, ?_⟩
    rw [qv, ← hg, ← hd]
    linear_combination (Ys j) * hd1 - (Ys j * d⁻¹) * hd - d⁻¹ * hYdef
      - (X * d⁻¹ * C ((j : ℚ) + 1) * Xs (j + 1)) * hg1
      + (C ((j : ℚ) + 1) * X * g⁻¹ * d⁻¹) * hY
      + (X * d⁻¹ * C ((j : ℚ) + 1) * g⁻¹) * he

end OMA.S_mo_450857

open OMA.S_mo_450857 in
theorem OMA.solution : type_of% @OMA.S_mo_450857.main := by
  intro n m hnm
  obtain ⟨e, he⟩ := qw m 0
  rw [qz] at he
  have hG : (G m 0)⁻¹ * G m 0 = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [q4]; exact one_ne_zero)
  have h2 : Xs 0 - (G m 0)⁻¹ = PowerSeries.X ^ (m + 1) * ((G m 0)⁻¹ * e) := by
    linear_combination (G m 0)⁻¹ * he - Xs 0 * hG
  have h3 : PowerSeries.X ^ (m + 1) ∣ Xs 0 - (G m 0)⁻¹ := ⟨_, h2⟩
  rw [PowerSeries.X_pow_dvd_iff] at h3
  have h4 := h3 n (by omega)
  rw [map_sub, sub_eq_zero, Xs, PowerSeries.coeff_mk, qe] at h4
  exact h4
