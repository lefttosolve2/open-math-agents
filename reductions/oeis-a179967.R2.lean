import OMAStatements.S_oeis_a179967

-- Reduction oeis-a179967.R2 of A179967: Number of permutations p of [2*n+9] such that |p(i)-p(i-1)| > n for i>1.
-- Credit: @kingsznhone

namespace OMA.R_oeis_a179967_R2

open PowerSeries

def H1 : Prop :=
  OMA.S_oeis_a179967.a 0 = 362880 ∧
  OMA.S_oeis_a179967.a 1 = 5296790 ∧
  OMA.S_oeis_a179967.a 2 = 88422296 ∧
  OMA.S_oeis_a179967.a 3 = 1634227958

def H2 : Prop :=
  OMA.S_oeis_a179967.a 4 = 32096768008

def H3 : Prop :=
  OMA.S_oeis_a179967.a 5 = 649347224736

def H4 : Prop :=
  (OMA.S_oeis_a179967.a 6 = 13291588850304 ∧
   OMA.S_oeis_a179967.a 7 = 272770133833728 ∧
   OMA.S_oeis_a179967.a 8 = 5592974244848640 ∧
   OMA.S_oeis_a179967.a 9 = 114589457811509760 ∧
   OMA.S_oeis_a179967.a 10 = 2346003227357153280) ∧
  ∀ n : ℕ, 6 ≤ n →
    OMA.S_oeis_a179967.a (n + 5) + 2508 * OMA.S_oeis_a179967.a (n + 3) +
      283840 * OMA.S_oeis_a179967.a (n + 1) =
    80 * OMA.S_oeis_a179967.a (n + 4) + 38336 * OMA.S_oeis_a179967.a (n + 2) +
      806400 * OMA.S_oeis_a179967.a n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a179967.main := by
  intro h1 h2 h3 h4
  let formula : ℕ → ℚ := fun n =>
    (154924827300000 * (n : ℚ) + 5704752193340625) / 31250000000 * 20 ^ n
      - 3073238635 / 354294 * 18 ^ n - 13406475 / 235298 * 14 ^ n
      - 105 / 8192 * 8 ^ n
  let initial : ℕ → ℚ := fun n =>
    match n with
    | 0 => 362880
    | 1 => 5296790
    | 2 => 88422296
    | 3 => 1634227958
    | 4 => 32096768008
    | 5 => 649347224736
    | 6 => 13291588850304
    | 7 => 272770133833728
    | 8 => 5592974244848640
    | 9 => 114589457811509760
    | 10 => 2346003227357153280
    | _ => 0
  let b : ℕ → ℚ := fun n => (OMA.S_oeis_a179967.a n : ℚ)
  have hinit : ∀ n, n ≤ 10 → b n = initial n := by
    intro n hn
    interval_cases n
    · simp only [b, initial, h1.1]; norm_num
    · simp only [b, initial, h1.2.1]; norm_num
    · simp only [b, initial, h1.2.2.1]; norm_num
    · simp only [b, initial, h1.2.2.2]; norm_num
    · simp only [b, initial, show OMA.S_oeis_a179967.a 4 = 32096768008 from h2]; norm_num
    · simp only [b, initial, show OMA.S_oeis_a179967.a 5 = 649347224736 from h3]; norm_num
    · simp only [b, initial, h4.1.1]; norm_num
    · simp only [b, initial, h4.1.2.1]; norm_num
    · simp only [b, initial, h4.1.2.2.1]; norm_num
    · simp only [b, initial, h4.1.2.2.2.1]; norm_num
    · simp only [b, initial, h4.1.2.2.2.2]; norm_num
  have hrec : ∀ n, 6 ≤ n →
      b (n + 5) = 80 * b (n + 4) - 2508 * b (n + 3) + 38336 * b (n + 2)
        - 283840 * b (n + 1) + 806400 * b n := by
    intro n hn
    have hc := congrArg (fun k : ℕ => (k : ℚ)) (h4.2 n hn)
    push_cast at hc
    dsimp only [b]
    linarith
  have hform_rec : ∀ n,
      formula (n + 5) = 80 * formula (n + 4) - 2508 * formula (n + 3)
        + 38336 * formula (n + 2) - 283840 * formula (n + 1) + 806400 * formula n := by
    intro n
    simp only [formula, Nat.cast_add, pow_add]
    norm_num
    ring
  have hinit_form : ∀ n, 6 ≤ n → n ≤ 10 → initial n = formula n := by
    intro n hlo hhi
    interval_cases n <;> norm_num [initial, formula]
  have hclosed : ∀ n : ℕ, 5 < n → b n = formula n := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hsmall : n ≤ 10
      · exact (hinit n hsmall).trans (hinit_form n (by omega) hsmall)
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
        rw [hrec k (by omega), hform_rec k]
        rw [ih (k + 4) (by omega) (by omega), ih (k + 3) (by omega) (by omega),
          ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega),
          ih k (by omega) (by omega)]
  have hgf :
      PowerSeries.mk b *
          ((1 - 8 * X) * (1 - 14 * X) * (1 - 18 * X) * (1 - 20 * X) ^ 2) =
        (362880 - 23733610 * X + 574782136 * X ^ 2 - 6066574082 * X ^ 3
          + 23063767496 * X ^ 4 + 1306804904 * X ^ 5 + 19195078240 * X ^ 6
          + 99691196928 * X ^ 7 + 5798373293056 * X ^ 8 + 140546260769280 * X ^ 9
          - 1838864889858048 * X ^ 10 : PowerSeries ℚ) := by
    have hdenom :
        ((1 - 8 * X) * (1 - 14 * X) * (1 - 18 * X) * (1 - 20 * X) ^ 2 : PowerSeries ℚ) =
          1 - 80 * X + 2508 * X ^ 2 - 38336 * X ^ 3 + 283840 * X ^ 4 - 806400 * X ^ 5 := by
      ring
    have hpoly :
        PowerSeries.mk b *
            ((1 - 8 * X) * (1 - 14 * X) * (1 - 18 * X) * (1 - 20 * X) ^ 2) =
          PowerSeries.mk b - C 80 * (PowerSeries.mk b * X ^ 1)
            + C 2508 * (PowerSeries.mk b * X ^ 2) - C 38336 * (PowerSeries.mk b * X ^ 3)
            + C 283840 * (PowerSeries.mk b * X ^ 4) - C 806400 * (PowerSeries.mk b * X ^ 5) := by
      rw [hdenom]
      simp only [map_ofNat]
      ring
    have hnum_eq :
        (362880 - 23733610 * X + 574782136 * X ^ 2 - 6066574082 * X ^ 3
          + 23063767496 * X ^ 4 + 1306804904 * X ^ 5 + 19195078240 * X ^ 6
          + 99691196928 * X ^ 7 + 5798373293056 * X ^ 8 + 140546260769280 * X ^ 9
          - 1838864889858048 * X ^ 10 : PowerSeries ℚ) =
        C 362880 - C 23733610 * X ^ 1 + C 574782136 * X ^ 2 - C 6066574082 * X ^ 3
          + C 23063767496 * X ^ 4 + C 1306804904 * X ^ 5 + C 19195078240 * X ^ 6
          + C 99691196928 * X ^ 7 + C 5798373293056 * X ^ 8 + C 140546260769280 * X ^ 9
          - C 1838864889858048 * X ^ 10 := by
      simp only [map_ofNat, pow_one]
    rw [hpoly, hnum_eq]
    apply PowerSeries.ext
    intro n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
    by_cases hsmall : n ≤ 10
    · interval_cases n <;>
        norm_num [hinit, initial, coeff_C_mul, coeff_C, coeff_X_pow]
    · simp only [ite_eq_left (show 1 ≤ n by omega), ite_eq_left (show 2 ≤ n by omega),
        ite_eq_left (show 3 ≤ n by omega), ite_eq_left (show 4 ≤ n by omega),
        ite_eq_left (show 5 ≤ n by omega), ite_eq_left (show 6 ≤ n by omega),
        ite_eq_left (show 7 ≤ n by omega), ite_eq_left (show 8 ≤ n by omega),
        ite_eq_left (show 9 ≤ n by omega), ite_eq_left (show 10 ≤ n by omega),
        coeff_C,
        show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega,
        show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 5 ≠ 0 by omega,
        show n - 6 ≠ 0 by omega, show n - 7 ≠ 0 by omega, show n - 8 ≠ 0 by omega,
        show n - 9 ≠ 0 by omega, show n - 10 ≠ 0 by omega,
        ↓reduceIte, add_zero, sub_zero]
      have hr := hrec (n - 5) (by omega)
      have h5 : n - 5 + 5 = n := by omega
      have h4 : n - 5 + 4 = n - 1 := by omega
      have h3 : n - 5 + 3 = n - 2 := by omega
      have h2 : n - 5 + 2 = n - 3 := by omega
      have h1 : n - 5 + 1 = n - 4 := by omega
      rw [h5, h4, h3, h2, h1] at hr
      linarith
  exact ⟨hclosed, hgf⟩

end OMA.R_oeis_a179967_R2
