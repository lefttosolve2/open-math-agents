import OMAStatements.S_oeis_a057081

/-!
Proof of Peter Bala's alternating series identity for OEIS A057081:
Let alpha = (sqrt 11 + sqrt 7) / 2 and beta = (sqrt 11 - sqrt 7) / 2, so alpha * beta = 1
and alpha^2 + beta^2 = 9. Then (alpha - beta) * a n = alpha^(2n+1) - beta^(2n+1), which
yields the recurrence a(n+2) = 9*a(n+1) - a(n), growth a(n) >= 8^n, 7 * s(k) = c(k) - 2
where c(k) = alpha^(2k) + beta^(2k), a(k*j) + a(k*(j+2)) = c(k) * a(k*(j+1)), and
a(k*(j+1))^2 - a(k*j)*a(k*(j+2)) = (c(k) + 2) * s(k). Hence each term decomposes as
(-1)^j * (1 / (a(k*j) + a(k*(j+1))) + 1 / (a(k*(j+1)) + a(k*(j+2)))), telescoping
the N-th partial sum to 1 / (1 + a k) - (-1)^N / (a(k*N) + a(k*(N+1))) -> 1 / (1 + a k).
-/

namespace O57
open OMA.S_oeis_a057081 Real

noncomputable def α : ℝ := (sqrt 11 + sqrt 7) / 2

noncomputable def β : ℝ := (sqrt 11 - sqrt 7) / 2

lemma amb : α * β = 1 := by
  have h11 : sqrt 11 ^ 2 = 11 := sq_sqrt (by norm_num)
  have h7 : sqrt 7 ^ 2 = 7 := sq_sqrt (by norm_num)
  dsimp [α, β]
  linear_combination (h11 - h7) / 4

lemma aab : α + β = sqrt 11 := by
  dsimp [α, β]
  ring

lemma asb : α - β = sqrt 7 := by
  dsimp [α, β]
  ring

lemma asbn : α - β ≠ 0 := by
  rw [asb]
  exact ne_of_gt (sqrt_pos.mpr (by norm_num))

lemma asb2 : (α - β) ^ 2 = 7 := by
  rw [asb]
  exact sq_sqrt (by norm_num)

lemma asbs : α ^ 2 + β ^ 2 = 9 := by
  have h11 : sqrt 11 ^ 2 = 11 := sq_sqrt (by norm_num)
  have h7 : sqrt 7 ^ 2 = 7 := sq_sqrt (by norm_num)
  dsimp [α, β]
  linear_combination (h11 + h7) / 2

lemma ub : ∀ m : ℕ,
    (α - β) * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (sqrt 11 / 2) =
      α ^ (m + 1) - β ^ (m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      simp [Polynomial.Chebyshev.U_zero]
    | 1 =>
      rw [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← aab]
      ring
    | k + 2 =>
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      have hrec := Polynomial.Chebyshev.U_add_two ℝ (k : ℤ)
      have heval : (Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ)).eval (sqrt 11 / 2) =
          (α + β) * (Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval (sqrt 11 / 2) -
            (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (sqrt 11 / 2) := by
        rw [Nat.cast_add, Nat.cast_ofNat, hrec, hk1, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
          mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), aab]
      have ih0 := ih k (by omega)
      have ih1 := ih (k + 1) (by omega)
      have hab := amb
      rw [heval]
      linear_combination (α + β) * ih1 - ih0 + (α ^ (k + 1) - β ^ (k + 1)) * hab

lemma ab (n : ℕ) :
    (α - β) * a n = α ^ (2 * n + 1) - β ^ (2 * n + 1) := by
  have h := ub (2 * n)
  simpa [a] using h

lemma a_zero : a 0 = 1 := by
  simp [a, Polynomial.Chebyshev.U_zero]

lemma a_one : a 1 = 10 := by
  have h11 : sqrt 11 ^ 2 = 11 := sq_sqrt (by norm_num)
  rw [a, show (2 * (1 : ℕ) : ℤ) = 2 by rfl, Polynomial.Chebyshev.U_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  linear_combination h11

lemma a_rec (n : ℕ) :
    a (n + 2) = 9 * a (n + 1) - a n := by
  apply mul_left_cancel₀ asbn
  have h0 := ab n
  have h1 := ab (n + 1)
  have h2 := ab (n + 2)
  have hab := amb
  have hsq := asbs
  rw [mul_sub, mul_left_comm, h0, h1, h2]
  have hp : α ^ (2 * (n + 2) + 1) - β ^ (2 * (n + 2) + 1) =
      (α ^ 2 + β ^ 2) * (α ^ (2 * (n + 1) + 1) - β ^ (2 * (n + 1) + 1)) -
        (α * β) ^ 2 * (α ^ (2 * n + 1) - β ^ (2 * n + 1)) := by
    ring
  rw [hp, hsq, hab]
  ring

lemma agr (n : ℕ) :
    1 ≤ a n ∧ 8 * a n ≤ a (n + 1) := by
  induction n with
  | zero =>
    rw [a_zero, a_one]
    norm_num
  | succ n ih =>
    have hrec := a_rec n
    obtain ⟨h1, h8⟩ := ih
    constructor <;> linarith

lemma ag1 (n : ℕ) : 1 ≤ a n := (agr n).1

lemma apl (n : ℕ) : (8 : ℝ) ^ n ≤ a n := by
  induction n with
  | zero =>
    rw [pow_zero, a_zero]
  | succ n ih =>
    have h8 := (agr n).2
    rw [pow_succ']
    linarith

lemma a_mono {m n : ℕ} (h : m ≤ n) :
    a m ≤ a n := by
  refine monotone_nat_of_le_succ (fun k => ?_) h
  have ⟨h1, h8⟩ := agr k
  linarith

lemma ssl (k : ℕ) : 7 * s k < a k := by
  induction k with
  | zero =>
    simp [s, a_zero]
  | succ k ih =>
    simp only [s, Finset.sum_range_succ] at ih ⊢
    have h8 := (agr k).2
    linarith

noncomputable def c (k : ℕ) : ℝ := α ^ (2 * k) + β ^ (2 * k)

lemma sf (k : ℕ) : 7 * s k = c k - 2 := by
  induction k with
  | zero =>
    simp [s, c]
    norm_num
  | succ k ih =>
    have hs_succ : s (k + 1) =
        s k + a k := by
      simp [s, Finset.sum_range_succ]
    rw [hs_succ, mul_add, ih, ← asb2]
    have hb := ab k
    have hab := amb
    have hc0 : c k = α ^ (2 * k) + β ^ (2 * k) := rfl
    have hc1 : c (k + 1) = α ^ (2 * (k + 1)) + β ^ (2 * (k + 1)) := rfl
    rw [hc0, hc1]
    have hmul : (α - β) ^ 2 * a k =
        (α - β) * (α ^ (2 * k + 1) - β ^ (2 * k + 1)) := by
      rw [sq, mul_assoc, hb]
    have ha_step : α ^ (2 * (k + 1)) = α ^ (2 * k) * α ^ 2 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    have hb_step : β ^ (2 * (k + 1)) = β ^ (2 * k) * β ^ 2 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    rw [hmul, ha_step, hb_step]
    linear_combination -α ^ (2 * k) * hab - β ^ (2 * k) * hab

lemma ass (k j : ℕ) :
    a (k * j) + a (k * (j + 2)) =
      c k * a (k * (j + 1)) := by
  apply mul_left_cancel₀ asbn
  rw [mul_add, mul_left_comm, ab, ab, ab]
  have habk : α ^ (2 * k) * β ^ (2 * k) = 1 := by rw [← mul_pow, amb, one_pow]
  have hc : c k = α ^ (2 * k) + β ^ (2 * k) := rfl
  rw [hc]
  have ha1 : α ^ (2 * (k * (j + 1)) + 1) = α ^ (2 * k) * α ^ (2 * (k * j) + 1) := by
    rw [show 2 * (k * (j + 1)) + 1 = 2 * k + (2 * (k * j) + 1) by ring, pow_add]
  have hb1 : β ^ (2 * (k * (j + 1)) + 1) = β ^ (2 * k) * β ^ (2 * (k * j) + 1) := by
    rw [show 2 * (k * (j + 1)) + 1 = 2 * k + (2 * (k * j) + 1) by ring, pow_add]
  have ha2 : α ^ (2 * (k * (j + 2)) + 1) = α ^ (2 * k) * α ^ (2 * (k * (j + 1)) + 1) := by
    rw [show 2 * (k * (j + 2)) + 1 = 2 * k + (2 * (k * (j + 1)) + 1) by ring, pow_add]
  have hb2 : β ^ (2 * (k * (j + 2)) + 1) = β ^ (2 * k) * β ^ (2 * (k * (j + 1)) + 1) := by
    rw [show 2 * (k * (j + 2)) + 1 = 2 * k + (2 * (k * (j + 1)) + 1) by ring, pow_add]
  rw [ha2, hb2, ha1, hb1]
  linear_combination -(α ^ (2 * (k * j) + 1) - β ^ (2 * (k * j) + 1)) * habk

lemma acs (k j : ℕ) :
    a (k * (j + 1)) ^ 2 -
        a (k * j) * a (k * (j + 2)) =
      (c k + 2) * s k := by
  apply mul_left_cancel₀ (by norm_num : (7 : ℝ) ≠ 0)
  have h7s := sf k
  rw [show (7 : ℝ) * ((c k + 2) * s k) = (c k + 2) * (7 * s k)
    by ring, h7s]
  rw [show (7 : ℝ) = (α - β) ^ 2 from asb2.symm]
  have h0 := ab (k * j)
  have h1 := ab (k * (j + 1))
  have h2 := ab (k * (j + 2))
  have hsq : ((α - β) ^ 2) * (a (k * (j + 1)) ^ 2 -
      a (k * j) * a (k * (j + 2))) =
      ((α - β) * a (k * (j + 1))) ^ 2 -
        ((α - β) * a (k * j)) *
          ((α - β) * a (k * (j + 2))) := by
    ring
  rw [hsq, h0, h1, h2]
  have habk : α ^ (2 * k) * β ^ (2 * k) = 1 := by rw [← mul_pow, amb, one_pow]
  have habm : α ^ (2 * (k * j) + 1) * β ^ (2 * (k * j) + 1) = 1 := by
    rw [← mul_pow, amb, one_pow]
  have ha1 : α ^ (2 * (k * (j + 1)) + 1) = α ^ (2 * k) * α ^ (2 * (k * j) + 1) := by
    rw [show 2 * (k * (j + 1)) + 1 = 2 * k + (2 * (k * j) + 1) by ring, pow_add]
  have hb1 : β ^ (2 * (k * (j + 1)) + 1) = β ^ (2 * k) * β ^ (2 * (k * j) + 1) := by
    rw [show 2 * (k * (j + 1)) + 1 = 2 * k + (2 * (k * j) + 1) by ring, pow_add]
  have ha2 : α ^ (2 * (k * (j + 2)) + 1) = α ^ (2 * k) * (α ^ (2 * k) * α ^ (2 * (k * j) + 1)) := by
    rw [show 2 * (k * (j + 2)) + 1 = 2 * k + (2 * k + (2 * (k * j) + 1)) by ring, pow_add, pow_add]
  have hb2 : β ^ (2 * (k * (j + 2)) + 1) = β ^ (2 * k) * (β ^ (2 * k) * β ^ (2 * (k * j) + 1)) := by
    rw [show 2 * (k * (j + 2)) + 1 = 2 * k + (2 * k + (2 * (k * j) + 1)) by ring, pow_add, pow_add]
  have hc : c k = α ^ (2 * k) + β ^ (2 * k) := rfl
  rw [ha1, hb1, ha2, hb2, hc]
  set U := α ^ (2 * k)
  set V := β ^ (2 * k)
  set X := α ^ (2 * (k * j) + 1)
  set Y := β ^ (2 * (k * j) + 1)
  have hid : (U * X - V * Y) ^ 2 - (X - Y) * (U * (U * X) - V * (V * Y)) =
      (U ^ 2 + V ^ 2 - 2 * (U * V)) * (X * Y) := by
    ring
  rw [hid, habm]
  calc (U ^ 2 + V ^ 2 - 2 * (U * V)) * 1
      = U ^ 2 + V ^ 2 - 2 * 1 := by rw [habk, mul_one]
    _ = U ^ 2 + 2 * 1 + V ^ 2 - 4 := by ring
    _ = U ^ 2 + 2 * (U * V) + V ^ 2 - 4 := by rw [habk]
    _ = (U + V + 2) * (U + V - 2) := by ring

lemma teq (k j : ℕ) :
    term k (j + 1) =
      (-1 : ℝ) ^ j *
        (1 / (a (k * j) + a (k * (j + 1))) +
         1 / (a (k * (j + 1)) + a (k * (j + 2)))) := by
  have ha0 : 1 ≤ a (k * j) := ag1 _
  have ha1 : 1 ≤ a (k * (j + 1)) := ag1 _
  have ha2 : 1 ≤ a (k * (j + 2)) := ag1 _
  have hsk : 7 * s k < a k := ssl k
  have hle : k ≤ k * (j + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos j)
  have hmono : a k ≤ a (k * (j + 1)) := a_mono hle
  have hs_nonneg : 0 ≤ s k :=
    Finset.sum_nonneg (fun i _ => by linarith [ag1 i])
  have hnum_pos : 0 < a (k * (j + 1)) ^ 2 - s k := by
    nlinarith
  have h1_pos : 0 < a (k * j) + a (k * (j + 1)) := by
    linarith
  have h2_pos : 0 < a (k * (j + 1)) + a (k * (j + 2)) := by
    linarith
  have hpow : (-1 : ℝ) ^ (j + 1 + 1) = (-1 : ℝ) ^ j := by
    rw [pow_succ, pow_succ]
    ring
  have ha1_ne : a (k * (j + 1)) ≠ 0 := by linarith
  have hnum_ne : a (k * (j + 1)) ^ 2 - s k ≠ 0 :=
    ne_of_gt hnum_pos
  have h1_ne : a (k * j) + a (k * (j + 1)) ≠ 0 :=
    ne_of_gt h1_pos
  have h2_ne : a (k * (j + 1)) + a (k * (j + 2)) ≠ 0 :=
    ne_of_gt h2_pos
  have hsub :
      a (k * (j + 1)) -
          s k / a (k * (j + 1)) =
        (a (k * (j + 1)) ^ 2 - s k) /
          a (k * (j + 1)) := by
    field_simp [ha1_ne]
  have hsum := ass k j
  have hcas := acs k j
  have hfrac :
      1 / ((a (k * (j + 1)) ^ 2 - s k) /
            a (k * (j + 1))) =
        1 / (a (k * j) + a (k * (j + 1))) +
        1 / (a (k * (j + 1)) + a (k * (j + 2))) := by
    field_simp [ha1_ne, hnum_ne, h1_ne, h2_ne]
    linear_combination s k * hsum - a (k * (j + 1)) * hcas
  dsimp [term]
  rw [hpow, hsub, div_eq_mul_one_div, hfrac]

lemma pse (k N : ℕ) :
    (∑ j ∈ Finset.range N, term k (j + 1)) =
      1 / (1 + a k) -
        (-1 : ℝ) ^ N /
          (a (k * N) + a (k * (N + 1))) := by
  induction N with
  | zero =>
    simp [a_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, teq k N]
    rw [show (-1 : ℝ) ^ (N + 1) = -(-1 : ℝ) ^ N by rw [pow_succ]; ring]
    ring

end O57

open OMA.S_oeis_a057081 Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a057081.main := by
  intro k hk
  have hps : (fun N => ∑ j ∈ Finset.range N, term k (j + 1)) =
      fun N => 1 / (1 + a k) -
        (-1 : ℝ) ^ N /
          (a (k * N) + a (k * (N + 1))) := by
    ext N
    exact O57.pse k N
  rw [hps]
  have hrem : Filter.Tendsto
      (fun N => (-1 : ℝ) ^ N /
        (a (k * N) + a (k * (N + 1))))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun N : ℕ => ((1 : ℝ) / 8) ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hbound : ∀ N : ℕ,
        -((1 : ℝ) / 8) ^ N ≤
          (-1 : ℝ) ^ N /
            (a (k * N) + a (k * (N + 1))) ∧
        (-1 : ℝ) ^ N /
            (a (k * N) + a (k * (N + 1))) ≤
          ((1 : ℝ) / 8) ^ N := by
      intro N
      have h1 : (8 : ℝ) ^ N ≤ (8 : ℝ) ^ (k * N) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left N hk)
      have h2 := O57.apl (k * N)
      have h3 := O57.ag1 (k * (N + 1))
      have hden_pos : (8 : ℝ) ^ N ≤
          a (k * N) + a (k * (N + 1)) := by linarith
      have h8_pos : (0 : ℝ) < (8 : ℝ) ^ N := by positivity
      have hinv : 1 / (a (k * N) + a (k * (N + 1))) ≤
          ((1 : ℝ) / 8) ^ N := by
        rw [one_div, one_div, inv_pow]
        exact inv_anti₀ h8_pos hden_pos
      have hnonneg :
          0 ≤ 1 / (a (k * N) + a (k * (N + 1))) :=
        div_nonneg zero_le_one (by linarith)
      rcases neg_one_pow_eq_or ℝ N with h | h <;> rw [h]
      · constructor <;> linarith
      · have hneg :
            -1 / (a (k * N) + a (k * (N + 1))) =
              -(1 / (a (k * N) + a (k * (N + 1)))) := by
          ring
        rw [hneg]
        constructor <;> linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [neg_zero] using hpow.neg) hpow
      (fun N => (hbound N).1) (fun N => (hbound N).2)
  simpa using tendsto_const_nhds.sub hrem
