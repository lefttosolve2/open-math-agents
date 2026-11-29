import OMAStatements.S_oeis_a376395

-- Problem: A376395, Kurkov's conjecture: with shift f(n) = n mod 2 or f(n) = [(n mod 3) > 0] the
-- two-index recurrence P gives P(n+1, n+1) = A006318(n), the large Schroeder numbers.
-- Upstream: statements/oeis-a376395.lean (declaration OMA.S_oeis_a376395.main)
--
-- Proof outline. Let s(0) = 1, s(n+1) = s(n) + Sum_{k<=n} s(k) s(n-k), and let R be the
-- generating function of s, so R = 1 + x R + x R^2.
-- (1) Royal paths. Along the diagonals, royalRow (j + d) j = [x^j] R^(d+1): both sides are 1 at
-- j = 0, and the three-term recurrence of royalRow is R^(d+1) = R^d + x R^(d+2) + x R^(d+1)
-- (with the R^d term absent for d = 0). So schroeder n = [x^n] R.
-- (2) The array P. Write Q_n(j) = P(n, n + j). The recurrence reads Q_n(0) = Q_{n-1}(1) and
-- Q_n(j) = Q_n(j-1) + Q_{n-1}(j + 1 + f(j)) for j >= 1, with Q_0(j) = 1. Hence if power series
-- G_j with constant term 1 satisfy G_0 = 1 + x G_1 and G_{j+1} = G_j + x G_{j+2+f(j+1)}, then
-- Q_n(j) = [x^n] G_j, and P(n+1, n+1) = Q_n(1) = [x^n] G_1.
-- For f(n) = n mod 2: G_{2i} = R^i (1 + x R), G_{2i+1} = R^(i+1).
-- For f(n) = [(n mod 3) > 0]: with T = R (1 + R) / 2,
-- G_{3i} = T^i (1 + x R), G_{3i+1} = T^i R, G_{3i+2} = T^(i+1).
-- In both cases G_1 = R.

namespace OMA.P376395

open OMA.S_oeis_a376395 PowerSeries

/-! ### The array `P` -/

lemma P_zero (f : ℕ → ℕ) (m : ℕ) : P f 0 m = 1 := rfl

lemma P_le (f : ℕ → ℕ) (n m : ℕ) (h : m ≤ n + 1) : P f (n + 1) m = P f n m := by
  cases m with
  | zero => rfl
  | succ m =>
    show nextRow f n (P f n) (m + 1) = P f n (m + 1)
    rw [nextRow, if_pos h]

lemma step (f : ℕ → ℕ) (n j : ℕ) :
    P f (n + 1) (n + 1 + (j + 1)) =
      P f (n + 1) (n + 1 + j) + P f n (n + (j + 2 + f (j + 1))) := by
  show nextRow f n (P f n) (n + 1 + j + 1) =
    nextRow f n (P f n) (n + 1 + j) + P f n (n + (j + 2 + f (j + 1)))
  have h2 : n + 1 + j - n = j + 1 := by omega
  have h3 : n + 1 + j + 1 + f (j + 1) = n + (j + 2 + f (j + 1)) := by omega
  rw [nextRow, if_neg (by omega), h2, h3]

/-! ### The generating function of the large Schroeder numbers -/

/-- Large Schroeder numbers by the convolution recurrence. -/
def S : ℕ → ℕ
  | 0 => 1
  | n + 1 => S n + ∑ k : Fin (n + 1), S k * S (n - k)

lemma S_succ (n : ℕ) :
    S (n + 1) = S n + ∑ k ∈ Finset.range (n + 1), S k * S (n - k) := by
  rw [S, Fin.sum_univ_eq_sum_range (fun k => S k * S (n - k))]

noncomputable def R : ℚ⟦X⟧ := PowerSeries.mk (fun n => (S n : ℚ))

lemma R_const : constantCoeff R = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, R, coeff_mk, S]
  simp

lemma hR : R = 1 + X * R + X * R ^ 2 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, R_const]
    simp
  | succ n =>
    rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [R, coeff_mk]
    rw [S_succ]
    push_cast
    simp

/-! ### Royal paths -/

lemma royal_zero (i : ℕ) : royalRow i 0 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show royalNext i (royalRow i) 0 = 1
    rw [royalNext]
    exact ih

lemma royal_succ (i j : ℕ) (h : j + 1 ≤ i + 1) :
    royalRow (i + 1) (j + 1) = royalRow i (j + 1) + royalRow (i + 1) j + royalRow i j := by
  show royalNext i (royalRow i) (j + 1) =
    royalRow i (j + 1) + royalNext i (royalRow i) j + royalRow i j
  rw [royalNext, if_pos h]

lemma royal_above (i : ℕ) : royalRow i (i + 1) = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    show royalNext i (royalRow i) (i + 1 + 1) = 0
    rw [royalNext, if_neg (by omega)]

theorem royal_diag : ∀ j d : ℕ, (royalRow (j + d) j : ℚ) = coeff j (R ^ (d + 1)) := by
  intro j
  induction j with
  | zero =>
    intro d
    rw [royal_zero, coeff_zero_eq_constantCoeff_apply, map_pow, R_const]
    simp
  | succ j ih =>
    intro d
    induction d with
    | zero =>
      have h0 := ih 0
      have h1 := ih 1
      rw [Nat.add_zero] at h0
      rw [Nat.add_zero, royal_succ j j le_rfl, royal_above]
      push_cast
      rw [h0, h1]
      have key : R ^ (0 + 1) = 1 + X * R ^ (1 + 1) + X * R ^ (0 + 1) := by
        linear_combination hR
      have key2 : coeff (j + 1) (R ^ (0 + 1)) =
          coeff j (R ^ (1 + 1)) + coeff j (R ^ (0 + 1)) := by
        conv_lhs => rw [key]
        rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul]
        simp
      rw [key2]
      ring
    | succ d ihd =>
      have h1 := ih (d + 2)
      have h2 := ih (d + 1)
      have e1 : j + (d + 2) = j + 1 + d + 1 := by omega
      have e2 : j + (d + 1) = j + 1 + d := by omega
      rw [e1] at h1
      rw [e2] at h2
      show ((royalRow (j + 1 + d + 1) (j + 1) : ℕ) : ℚ) = coeff (j + 1) (R ^ (d + 1 + 1))
      rw [royal_succ (j + 1 + d) j (by omega)]
      push_cast
      rw [ihd, h1, h2]
      have key : R ^ (d + 1 + 1) = R ^ (d + 1) + X * R ^ (d + 2 + 1) + X * R ^ (d + 1 + 1) := by
        linear_combination R ^ (d + 1) * hR
      have key2 : coeff (j + 1) (R ^ (d + 1 + 1)) =
          coeff (j + 1) (R ^ (d + 1)) + coeff j (R ^ (d + 2 + 1)) + coeff j (R ^ (d + 1 + 1)) := by
        conv_lhs => rw [key]
        rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul]
      rw [key2]

lemma schroeder_coeff (n : ℕ) : (schroeder n : ℚ) = coeff n R := by
  have h := royal_diag n 0
  rw [Nat.add_zero] at h
  rw [schroeder, h]
  simp

/-! ### The general principle -/

theorem gen (f : ℕ → ℕ) (G : ℕ → ℚ⟦X⟧) (g0 : ∀ j, constantCoeff (G j) = 1)
    (g1 : G 0 = 1 + X * G 1)
    (g2 : ∀ j, G (j + 1) = G j + X * G (j + 2 + f (j + 1))) :
    ∀ n j : ℕ, (P f n (n + j) : ℚ) = coeff n (G j) := by
  intro n
  induction n with
  | zero =>
    intro j
    rw [P_zero, coeff_zero_eq_constantCoeff_apply, g0]
    simp
  | succ n ih =>
    intro j
    induction j with
    | zero =>
      rw [Nat.add_zero, P_le f n (n + 1) le_rfl, ih 1, g1, map_add, coeff_succ_X_mul]
      simp
    | succ j ihj =>
      rw [step f n j, Nat.cast_add, ihj, ih, g2 j, map_add, coeff_succ_X_mul]

/-! ### The shift `n mod 2` -/

noncomputable def G2 (j : ℕ) : ℚ⟦X⟧ :=
  if j % 2 = 0 then R ^ (j / 2) * (1 + X * R) else R ^ (j / 2 + 1)

lemma G2_even (i : ℕ) : G2 (2 * i) = R ^ i * (1 + X * R) := by
  have h1 : (2 * i) % 2 = 0 := by omega
  have h2 : (2 * i) / 2 = i := by omega
  rw [G2, if_pos h1, h2]

lemma G2_odd (i : ℕ) : G2 (2 * i + 1) = R ^ (i + 1) := by
  have h1 : ¬ (2 * i + 1) % 2 = 0 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [G2, if_neg h1, h2]

lemma G2_const (j : ℕ) : constantCoeff (G2 j) = 1 := by
  unfold G2
  split_ifs <;> simp [R_const]

lemma G2_rec (j : ℕ) : G2 (j + 1) = G2 j + X * G2 (j + 2 + (j + 1) % 2) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · have e1 : (2 * i + 1) % 2 = 1 := by omega
    have e2 : 2 * i + 2 + 1 = 2 * (i + 1) + 1 := by ring
    rw [e1, e2, G2_odd, G2_even, G2_odd]
    linear_combination R ^ i * hR
  · have e1 : (2 * i + 1 + 1) % 2 = 0 := by omega
    have e2 : 2 * i + 1 + 1 = 2 * (i + 1) := by ring
    have e3 : 2 * i + 1 + 2 + 0 = 2 * (i + 1) + 1 := by ring
    rw [e1, e3, e2, G2_even, G2_odd, G2_odd]
    ring

/-! ### The shift `[(n mod 3) > 0]` -/

noncomputable def Rp : ℚ⟦X⟧ := C (1 / 2 : ℚ) * (R * (1 + R))

lemma half : (2 : ℚ⟦X⟧) * C (1 / 2 : ℚ) = 1 := by
  rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm, ← map_mul]
  norm_num

lemma Rp_const : constantCoeff Rp = 1 := by
  unfold Rp
  simp [R_const]
  norm_num

lemma kA : R = (1 + X * R) * (1 + X * Rp) := by
  unfold Rp
  linear_combination (1 + X * C (1 / 2 : ℚ) * R) * hR - (X * R ^ 2) * half

lemma kB : Rp = R * (1 + X * Rp) := by
  unfold Rp
  linear_combination (C (1 / 2 : ℚ) * R) * hR + R * half

noncomputable def G3 (j : ℕ) : ℚ⟦X⟧ :=
  if j % 3 = 0 then Rp ^ (j / 3) * (1 + X * R)
  else if j % 3 = 1 then Rp ^ (j / 3) * R else Rp ^ (j / 3 + 1)

lemma G3_zero (i : ℕ) : G3 (3 * i) = Rp ^ i * (1 + X * R) := by
  have h1 : (3 * i) % 3 = 0 := by omega
  have h2 : (3 * i) / 3 = i := by omega
  rw [G3, if_pos h1, h2]

lemma G3_one (i : ℕ) : G3 (3 * i + 1) = Rp ^ i * R := by
  have h0 : ¬ (3 * i + 1) % 3 = 0 := by omega
  have h1 : (3 * i + 1) % 3 = 1 := by omega
  have h2 : (3 * i + 1) / 3 = i := by omega
  rw [G3, if_neg h0, if_pos h1, h2]

lemma G3_two (i : ℕ) : G3 (3 * i + 2) = Rp ^ (i + 1) := by
  have h0 : ¬ (3 * i + 2) % 3 = 0 := by omega
  have h1 : ¬ (3 * i + 2) % 3 = 1 := by omega
  have h2 : (3 * i + 2) / 3 = i := by omega
  rw [G3, if_neg h0, if_neg h1, h2]

lemma G3_const (j : ℕ) : constantCoeff (G3 j) = 1 := by
  unfold G3
  split_ifs <;> simp [R_const, Rp_const]

lemma G3_rec (j : ℕ) :
    G3 (j + 1) = G3 j + X * G3 (j + 2 + (if 0 < (j + 1) % 3 then 1 else 0)) := by
  obtain ⟨i, rfl | rfl | rfl⟩ : ∃ i, j = 3 * i ∨ j = 3 * i + 1 ∨ j = 3 * i + 2 :=
    ⟨j / 3, by omega⟩
  · have e1 : 0 < (3 * i + 1) % 3 := by omega
    have e2 : 3 * i + 2 + 1 = 3 * (i + 1) := by ring
    rw [if_pos e1, e2, G3_one, G3_zero, G3_zero]
    linear_combination Rp ^ i * kA
  · have e1 : 0 < (3 * i + 1 + 1) % 3 := by omega
    have e2 : 3 * i + 1 + 1 = 3 * i + 2 := by ring
    have e3 : 3 * i + 1 + 2 + 1 = 3 * (i + 1) + 1 := by ring
    rw [if_pos e1, e3, e2, G3_two, G3_one, G3_one]
    linear_combination Rp ^ i * kB
  · have e1 : ¬ 0 < (3 * i + 2 + 1) % 3 := by omega
    have e2 : 3 * i + 2 + 1 = 3 * (i + 1) := by ring
    have e3 : 3 * i + 2 + 2 + 0 = 3 * (i + 1) + 1 := by ring
    rw [if_neg e1, e3, e2, G3_zero, G3_two, G3_one]
    ring

end OMA.P376395

open OMA.S_oeis_a376395 OMA.P376395 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a376395.main := by
  constructor
  · intro n
    have h := gen (fun k => k % 2) G2 G2_const
      (by rw [show (0 : ℕ) = 2 * 0 from rfl, G2_even, show (1 : ℕ) = 2 * 0 + 1 from rfl, G2_odd]
          ring)
      G2_rec n 1
    rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, G2_odd] at h
    have hs := schroeder_coeff n
    simp only [zero_add, pow_one] at h
    rw [← hs] at h
    show P (fun d => d % 2) (n + 1) (n + 1) = schroeder n
    rw [P_le _ n (n + 1) le_rfl]
    exact_mod_cast h
  · intro n
    have h := gen (fun k => if 0 < k % 3 then 1 else 0) G3 G3_const
      (by rw [show (0 : ℕ) = 3 * 0 from rfl, G3_zero, show (1 : ℕ) = 3 * 0 + 1 from rfl, G3_one]
          ring)
      G3_rec n 1
    rw [show (1 : ℕ) = 3 * 0 + 1 from rfl, G3_one] at h
    have hs := schroeder_coeff n
    simp only [pow_zero, one_mul] at h
    rw [← hs] at h
    show P (fun d => if 0 < d % 3 then 1 else 0) (n + 1) (n + 1) = schroeder n
    rw [P_le _ n (n + 1) le_rfl]
    exact_mod_cast h
