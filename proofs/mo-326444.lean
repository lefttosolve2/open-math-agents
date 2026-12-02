import OMAStatements.S_mo_326444
import Mathlib

/-!
Proof of mo-326444 (with `C = 2`). Write `(χ₀⁽²⁾(n) + χ₄(n)) χ₀⁽ᵏ⁾(n) = χ₀⁽²ᵏ⁾(n) + χ₄(n) χ₀⁽ᵏ⁾(n)`.
By Möbius inversion over the divisors, `∑_{n ≤ N} χ₀⁽²ᵏ⁾(n) = ∑_{d | 2k} μ(d) ⌊N/d⌋`, which is
`N φ(2k)/(2k)` up to `τ(2k) ≤ 2 τ(k)` (using `∑_{d | m} μ(d)/d = φ(m)/m`, from `∑_{d | n} φ(d) = n`),
and `∑_{n ≤ N} χ₄(n) χ₀⁽ᵏ⁾(n) = ∑_{d | k} μ(d) χ₄(d) ∑_{m ≤ N/d} χ₄(m)` is at most `τ(k)` in size,
because `χ₄` is completely multiplicative with partial sums in `{0, 1}`. Replacing `⌊X/a²⌋` by
`X/a²` costs at most `1`, and there are at most `√X` values of `a`.
-/

open OMA.S_mo_326444

namespace OMA.P_mo_326444

theorem sum_moebius_divisors (g : ℕ) :
    ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F g)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h2 := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [Int.cast_sum] at h2
  rw [h2]
  split_ifs <;> simp

theorem coprime_ind (n m : ℕ) (hm : m ≠ 0) :
    (if n.Coprime m then (1 : ℝ) else 0) =
      ∑ d ∈ m.divisors, if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  have e : m.divisors.filter (· ∣ n) = (Nat.gcd n m).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff,
      hm, and_false, not_false_eq_true, and_true]
    tauto
  rw [e, sum_moebius_divisors]

theorem count_coprime (N m : ℕ) (hm : m ≠ 0) :
    ∑ n ∈ Finset.Icc 1 N, (if n.Coprime m then (1 : ℝ) else 0) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * ((N / d : ℕ) : ℝ) := by
  simp_rw [coprime_ind _ m hm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have : Finset.Icc 1 N = Finset.Ioc 0 N := by ext x; simp; omega
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]

theorem chi4_mul (d m : ℕ) : chi4 (d * m) = chi4 d * chi4 m := by
  unfold chi4
  have hd : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rw [Nat.mul_mod]
  rcases hd with h | h | h | h <;> rcases hm with h' | h' | h' | h' <;> simp [h, h']

theorem chi4_abs (d : ℕ) : |chi4 d| ≤ 1 := by
  unfold chi4; split_ifs <;> simp

theorem chi4_partial (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, chi4 m = if M % 4 = 1 ∨ M % 4 = 2 then 1 else 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    unfold chi4
    have hM : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3 := by omega
    rcases hM with h | h | h | h
    · have h1 : (M + 1) % 4 = 1 := by omega
      simp [h, h1]
    · have h1 : (M + 1) % 4 = 2 := by omega
      simp [h, h1]
    · have h1 : (M + 1) % 4 = 3 := by omega
      simp [h, h1]
    · have h1 : (M + 1) % 4 = 0 := by omega
      simp [h, h1]

theorem chi4_dvd_sum (N d : ℕ) (hd : 0 < d) :
    |∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), chi4 n| ≤ 1 := by
  have e : (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · rw [Nat.le_div_iff_mul_le hd]; linarith [mul_comm d m]
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d m⟩
      · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hd.ne' (by omega))
      · rw [Nat.le_div_iff_mul_le hd] at h2; linarith [mul_comm d m]
  rw [e, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  rw [Finset.sum_congr rfl (fun m _ => chi4_mul d m)]
  rw [← Finset.mul_sum, chi4_partial, abs_mul]
  have h1 := chi4_abs d
  have h2 : |(if N / d % 4 = 1 ∨ N / d % 4 = 2 then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> simp
  nlinarith [abs_nonneg (chi4 d)]

theorem sum_moebius_div (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / d = (m.totient : ℝ) / m := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (R := ℤ)
    (f := fun n => (n.totient : ℤ)) (g := fun n => (n : ℤ))).1
    (fun n _ => by exact_mod_cast Nat.sum_totient n) m hm
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a) • (b : ℤ))] at h
  have h2 := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h2
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [← h2, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd; positivity
  rw [Nat.cast_div hdm hd0]
  field_simp

theorem card_divisors_two_mul (k : ℕ) :
    ((2 * k).divisors.card : ℝ) ≤ 2 * (k.divisors.card : ℝ) := by
  have hsub : (2 * k).divisors ⊆ k.divisors ∪ k.divisors.image (2 * ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_union, Finset.mem_image]
    have hk : k ≠ 0 := by intro h; subst h; simp at hd
    rcases Nat.even_or_odd d with ⟨e, he⟩ | ho
    · right
      refine ⟨e, ?_, by omega⟩
      rw [Nat.mem_divisors]
      refine ⟨?_, hk⟩
      have : 2 * e ∣ 2 * k := by rw [show 2 * e = e + e by ring, ← he]; exact hd.1
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
    · left
      rw [Nat.mem_divisors]
      refine ⟨?_, hk⟩
      have hc : Nat.Coprime d 2 := Nat.coprime_two_right.2 ho
      exact hc.dvd_of_dvd_mul_left hd.1
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s := k.divisors) (f := (2 * ·))
  have : (2 * k).divisors.card ≤ 2 * k.divisors.card := by omega
  exact_mod_cast this

/-- The inner sum, up to `3 τ(k)`. -/
theorem inner_bound (k : ℕ) (hk : 1 ≤ k) (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, (chi0 2 n + chi4 n) * chi0 k n -
        N * ((Nat.totient (2 * k) : ℝ) / (2 * (k : ℝ)))| ≤ 3 * (k.divisors.card : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have h2k0 : 2 * k ≠ 0 := by omega
  have split : ∀ n, (chi0 2 n + chi4 n) * chi0 k n =
      (if n.Coprime (2 * k) then (1 : ℝ) else 0) + chi4 n * (if n.Coprime k then 1 else 0) := by
    intro n
    unfold chi0
    simp only [Nat.coprime_mul_iff_right]
    by_cases h1 : n.Coprime 2 <;> by_cases h2 : n.Coprime k
    · rw [if_pos h2, if_pos h1, if_pos (And.intro h1 h2)]; ring
    · rw [if_neg h2, if_neg (show ¬ (n.Coprime 2 ∧ n.Coprime k) from fun h => h2 h.2)]; ring
    · rw [if_pos h2, if_neg h1, if_neg (show ¬ (n.Coprime 2 ∧ n.Coprime k) from fun h => h1 h.1)]
      ring
    · rw [if_neg h2, if_neg (show ¬ (n.Coprime 2 ∧ n.Coprime k) from fun h => h2 h.2)]; ring
  simp_rw [split]
  rw [Finset.sum_add_distrib, count_coprime N (2 * k) h2k0]
  -- the coprime part
  have hA : |∑ d ∈ (2 * k).divisors, (ArithmeticFunction.moebius d : ℝ) * ((N / d : ℕ) : ℝ) -
      N * ((Nat.totient (2 * k) : ℝ) / (2 * (k : ℝ)))| ≤ 2 * (k.divisors.card : ℝ) := by
    have hid := sum_moebius_div (2 * k) (by omega)
    push_cast at hid
    rw [← hid, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (card_divisors_two_mul k)
    have : ∀ d ∈ (2 * k).divisors, |(ArithmeticFunction.moebius d : ℝ) * ((N / d : ℕ) : ℝ) -
        N * ((ArithmeticFunction.moebius d : ℝ) / d)| ≤ 1 := by
      intro d hd
      have hd0 : (0 : ℝ) < d := by have := Nat.pos_of_mem_divisors hd; positivity
      rw [show (ArithmeticFunction.moebius d : ℝ) * ((N / d : ℕ) : ℝ) -
          N * ((ArithmeticFunction.moebius d : ℝ) / d) =
          (ArithmeticFunction.moebius d : ℝ) * (((N / d : ℕ) : ℝ) - (N : ℝ) / d) by ring,
        abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        have := ArithmeticFunction.abs_moebius_le_one (n := d)
        exact_mod_cast this
      have hfl1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
      have hfl2 : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hd0]
        have := Nat.lt_div_mul_add (a := N) (Nat.pos_of_mem_divisors hd)
        exact_mod_cast (by nlinarith [Nat.div_add_mod N d, Nat.mod_lt N (Nat.pos_of_mem_divisors hd)] :
          N < (N / d + 1) * d)
      have : |((N / d : ℕ) : ℝ) - (N : ℝ) / d| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ),
        abs_nonneg (((N / d : ℕ) : ℝ) - (N : ℝ) / d)]
    calc ∑ d ∈ (2 * k).divisors, |(ArithmeticFunction.moebius d : ℝ) * ((N / d : ℕ) : ℝ) -
          N * ((ArithmeticFunction.moebius d : ℝ) / d)|
        ≤ ∑ d ∈ (2 * k).divisors, (1 : ℝ) := Finset.sum_le_sum this
      _ = ((2 * k).divisors.card : ℝ) := by simp
  -- the χ₄ part
  have hB : |∑ n ∈ Finset.Icc 1 N, chi4 n * (if n.Coprime k then (1 : ℝ) else 0)| ≤
      (k.divisors.card : ℝ) := by
    simp_rw [coprime_ind _ k hk0, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ d ∈ k.divisors, |∑ n ∈ Finset.Icc 1 N,
        chi4 n * (if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0)| ≤ 1 := by
      intro d hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have e : ∑ n ∈ Finset.Icc 1 N,
          chi4 n * (if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) =
          (ArithmeticFunction.moebius d : ℝ) * ∑ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), chi4 n := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
      rw [e, abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        have := ArithmeticFunction.abs_moebius_le_one (n := d)
        exact_mod_cast this
      have := chi4_dvd_sum N d hd0
      nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ)]
    calc _ ≤ ∑ d ∈ k.divisors, (1 : ℝ) := Finset.sum_le_sum this
      _ = (k.divisors.card : ℝ) := by simp
  have e : ∀ A B C : ℝ, A + B - C = (A - C) + B := fun A B C => by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

end OMA.P_mo_326444

open OMA.P_mo_326444 in
theorem OMA.solution : type_of% @OMA.S_mo_326444.main := by
  refine ⟨2, ?_⟩
  intro X hX k hk
  set ρ : ℝ := (Nat.totient (2 * k) : ℝ) / (2 * (k : ℝ)) with hρ
  set τ : ℝ := (k.divisors.card : ℝ) with hτ
  have hτ1 : 1 ≤ τ := by
    rw [hτ]
    have : 1 ≤ k.divisors.card :=
      Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by omega)⟩
    exact_mod_cast this
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    have := Nat.totient_le (2 * k)
    have : ((2 * k).totient : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  set A := Finset.Icc 1 ⌊Real.sqrt X⌋₊ with hA
  -- rewrite the difference as one sum
  have e : (1 / 2 : ℝ) * ∑ a ∈ A, (ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a *
        ∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n
      - (1 / 2 : ℝ) * X * ρ * ∑ a ∈ A,
        (ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a / (a : ℝ) ^ 2 =
      (1 / 2 : ℝ) * ∑ a ∈ A, (ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a *
        ((∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n) -
          X / (a : ℝ) ^ 2 * ρ) := by
    rw [Finset.mul_sum (s := A), Finset.mul_sum (s := A), Finset.mul_sum (s := A),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [e]
  have hterm : ∀ a ∈ A, |(ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a *
      ((∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n) -
        X / (a : ℝ) ^ 2 * ρ)| ≤ 4 * τ := by
    intro a ha
    have hY : 0 ≤ X / (a : ℝ) ^ 2 := by positivity
    have h1 := inner_bound k hk ⌊X / (a : ℝ) ^ 2⌋₊
    have hf1 := Nat.floor_le hY
    have hf2 := Nat.lt_floor_add_one (X / (a : ℝ) ^ 2)
    have h2 : |(⌊X / (a : ℝ) ^ 2⌋₊ : ℝ) * ρ - X / (a : ℝ) ^ 2 * ρ| ≤ 1 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hρ0]
      have : |(⌊X / (a : ℝ) ^ 2⌋₊ : ℝ) - X / (a : ℝ) ^ 2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg ((⌊X / (a : ℝ) ^ 2⌋₊ : ℝ) - X / (a : ℝ) ^ 2)]
    have h3 : |(∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n) -
        X / (a : ℝ) ^ 2 * ρ| ≤ 4 * τ := by
      have e2 : (∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n) -
          X / (a : ℝ) ^ 2 * ρ =
          ((∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n) -
            (⌊X / (a : ℝ) ^ 2⌋₊ : ℝ) * ρ) +
          ((⌊X / (a : ℝ) ^ 2⌋₊ : ℝ) * ρ - X / (a : ℝ) ^ 2 * ρ) := by ring
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      linarith
    have hmu : |(ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a| ≤ 1 := by
      rw [abs_mul]
      have h4 : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
        have := ArithmeticFunction.abs_moebius_le_one (n := a)
        exact_mod_cast this
      have h5 : |chi0 (2 * k) a| ≤ 1 := by unfold chi0; split_ifs <;> simp
      nlinarith [abs_nonneg (ArithmeticFunction.moebius a : ℝ), abs_nonneg (chi0 (2 * k) a)]
    rw [abs_mul]
    nlinarith [abs_nonneg ((ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a),
      abs_nonneg ((∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n) -
        X / (a : ℝ) ^ 2 * ρ)]
  have hcard : (A.card : ℝ) ≤ Real.sqrt X := by
    rw [hA, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (Real.sqrt_nonneg X)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum := (Finset.abs_sum_le_sum_abs _ A).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have : (A.card : ℝ) * (4 * τ) ≤ Real.sqrt X * (4 * τ) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  nlinarith
