import OMAReductions.R_oeis_a237517_R1

/-!
# OEIS A237517, step R1.H2: Wall's lifting law for Pisano periods

For a prime `p` with `pisano (p ^ 2) ≠ pisano p` we show `pisano (p ^ (e + 1)) = p ^ e * pisano p`.

* `periodMatrix`, `periodDvdIff` and `periodPos` are adapted from the private helpers of the
  reduction file: `pisano m` is the order of the Fibonacci matrix in `GL (Fin 2) (ZMod m)`, so
  `pisano m ∣ k` exactly when `fib k ≡ 0` and `fib (k + 1) ≡ 1` modulo `m`.
* Over `ℤ` the matrix `fibQ = !![1, 1; 1, 0]` has
  `fibQ ^ n = !![fib (n + 1), fib n; fib n, fib (n + 1) - fib n]`. `Cong m M` says
  `M = 1 + m • B` for an integer matrix `B`, and `fibDecode` shows that `Cong m (fibQ ^ n)` is the
  Fibonacci congruence modulo `m`.
* Binomial lifting (`liftComm` in a commutative ring, transported to any ring through
  `Polynomial.aeval` in `liftRing`): for `j ≥ 1`, and `j ≥ 2` when `p = 2`,
  `(1 + p ^ j * c) ^ p = 1 + p ^ (j + 1) * c + p ^ (j + 2) * e`.
* With `π = pisano p` we get `fibQ ^ π = 1 + p • C` where `p` does not divide `C`, since otherwise
  `pisano (p ^ 2) ∣ π`. Lifting gives `fibQ ^ (π * p ^ j) = 1 + p ^ (j + 1) • C_j` with `p` not
  dividing `C_j`, for every `j`. For `p = 2` the step from `j = 0` to `j = 1` uses `pisano 2 = 3`
  and `fibQ ^ 6 = 1 + 4 • !![3, 2; 2, 1]`.
* Hence `π ∣ pisano (p ^ (e + 1)) ∣ π * p ^ e`, the quotient is a power `p ^ i`, and `i < e` would
  make `fibQ ^ (π * p ^ (e - 1))` congruent to `1` modulo `p ^ (e + 1)`, so `p` would divide
  `C_(e - 1)`.
-/

namespace OMA.Q4_oeis_a237517_R1_H2

open Matrix OMA.S_oeis_a237517

theorem periodMatrix (m : ℕ) (hm : 0 < m) :
    ∃ U : GL (Fin 2) (ZMod m), pisano m = orderOf U ∧
      ∀ k : ℕ, U ^ k = 1 ↔ Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let Q : Matrix (Fin 2) (Fin 2) (ZMod m) := !![1, 1; 1, 0]
  have hunit : IsUnit Q.det := by
    simp [Q, Matrix.det_fin_two]
  let U := Matrix.GeneralLinearGroup.mk'' Q hunit
  have hQ (k : ℕ) : Q ^ k =
      !![(Nat.fib (k + 1) : ZMod m), (Nat.fib k : ZMod m);
        (Nat.fib k : ZMod m), (Nat.fib (k + 1) : ZMod m) - (Nat.fib k : ZMod m)] := by
    induction k with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Q, Nat.fib_add_two, Nat.cast_add]
      all_goals ring
  have hpow (k : ℕ) :
      U ^ k = 1 ↔ Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m] := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    change Q ^ k = 1 ↔ _
    rw [hQ k]
    simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero, Nat.cast_one]
    constructor
    · intro he
      have h₀ := congrFun (congrFun he (0 : Fin 2)) (1 : Fin 2)
      have h₁ := congrFun (congrFun he (0 : Fin 2)) (0 : Fin 2)
      simpa [Matrix.one_apply] using And.intro h₀ h₁
    · rintro ⟨h₀, h₁⟩
      rw [h₀, h₁]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  refine ⟨U, ?_, hpow⟩
  have hp : 0 < orderOf U := orderOf_pos U
  have hmem : orderOf U ∈ {k : ℕ | 0 < k ∧ Nat.fib k ≡ 0 [MOD m] ∧
      Nat.fib (k + 1) ≡ 1 [MOD m]} :=
    ⟨hp, (hpow _).mp (pow_orderOf_eq_one U)⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hleast := Nat.sInf_mem ⟨orderOf U, hmem⟩
  exact Nat.le_of_dvd hleast.1 (orderOf_dvd_iff_pow_eq_one.mpr ((hpow _).mpr hleast.2))

theorem periodPos {m : ℕ} (hm : 0 < m) : 0 < pisano m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨U, h, _⟩ := periodMatrix m hm
  rw [h]
  exact orderOf_pos U

theorem periodDvdIff {m : ℕ} (hm : 0 < m) (k : ℕ) :
    pisano m ∣ k ↔ Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m] := by
  obtain ⟨U, he, h⟩ := periodMatrix m hm
  rw [he, orderOf_dvd_iff_pow_eq_one, h]

theorem pisanoTwo : pisano 2 = 3 := by
  have h3 : pisano 2 ∣ 3 := (periodDvdIff (m := 2) (by norm_num) 3).mpr ⟨by decide, by decide⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp h3 with h | h
  · exfalso
    have h1 : pisano 2 ∣ 1 := by rw [h]
    have h2 := ((periodDvdIff (m := 2) (by norm_num) 1).mp h1).1
    revert h2
    decide
  · exact h

/-- The Fibonacci matrix over `ℤ`. -/
def fibQ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

theorem fibQ_pow (n : ℕ) : fibQ ^ n =
    !![(Nat.fib (n + 1) : ℤ), (Nat.fib n : ℤ);
      (Nat.fib n : ℤ), (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ)] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, fibQ, Nat.fib_add_two, Nat.cast_add]
    all_goals ring

/-- `M` is congruent to `1` modulo `m`, entrywise. -/
abbrev Cong (m : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ B : Matrix (Fin 2) (Fin 2) ℤ, M = 1 + m • B

theorem fibDecode (m n : ℕ) :
    Cong (m : ℤ) (fibQ ^ n) ↔ Nat.fib n ≡ 0 [MOD m] ∧ Nat.fib (n + 1) ≡ 1 [MOD m] := by
  rw [Nat.modEq_zero_iff_dvd, Nat.ModEq.comm, Nat.modEq_iff_dvd, ← Int.natCast_dvd_natCast,
    Cong, fibQ_pow]
  constructor
  · rintro ⟨B, hB⟩
    have h01 := congrFun (congrFun hB 0) 1
    have h00 := congrFun (congrFun hB 0) 0
    rw [Matrix.add_apply, Matrix.smul_apply] at h01 h00
    simp at h01 h00
    refine ⟨⟨B 0 1, h01⟩, ⟨B 0 0, ?_⟩⟩
    push_cast
    linear_combination h00
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    push_cast at hb
    refine ⟨!![b, a; a, b - a], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp
      linear_combination hb
    · simp
      linear_combination ha
    · simp
      linear_combination ha
    · simp
      linear_combination hb - ha

theorem expandTwo {A : Type*} [CommRing A] (a : A) : ∀ i : ℕ, ∃ D : A,
    (1 + a) ^ i = 1 + (i : A) * a + ((i.choose 2 : ℕ) : A) * a ^ 2 + a ^ 3 * D
  | 0 => ⟨0, by rw [show Nat.choose 0 2 = 0 from rfl]; simp⟩
  | i + 1 => by
    obtain ⟨D, hD⟩ := expandTwo a i
    refine ⟨((i.choose 2 : ℕ) : A) + D + D * a, ?_⟩
    have hc : (i + 1).choose 2 = i.choose 1 + i.choose 2 := Nat.choose_succ_succ i 1
    rw [Nat.choose_one_right] at hc
    rw [pow_succ, hD, hc]
    push_cast
    ring

theorem liftComm {A : Type*} [CommRing A] {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (h2 : p = 2 → 2 ≤ j) (c : A) :
    ∃ e : A, (1 + (p : A) ^ j * c) ^ p = 1 + (p : A) ^ (j + 1) * c + (p : A) ^ (j + 2) * e := by
  obtain ⟨D, hD⟩ := expandTwo ((p : A) ^ j * c) p
  rw [hD]
  rcases hp.eq_two_or_odd' with hp2 | ⟨q, hq⟩
  · subst hp2
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by have := h2 rfl; omega⟩
    refine ⟨(2 : A) ^ j' * c ^ 2 + (2 : A) ^ (2 * j' + 2) * c ^ 3 * D, ?_⟩
    rw [show Nat.choose 2 2 = 1 from rfl]
    push_cast
    ring
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hc : p.choose 2 = p * q := by
      rw [Nat.choose_two_right, hq, Nat.add_sub_cancel,
        show (2 * q + 1) * (2 * q) = 2 * ((2 * q + 1) * q) by ring,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    refine ⟨(q : A) * (p : A) ^ j' * c ^ 2 + (p : A) ^ (2 * j') * c ^ 3 * D, ?_⟩
    rw [hc]
    push_cast
    ring

theorem liftRing {R : Type*} [Ring R] {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (h2 : p = 2 → 2 ≤ j) (c : R) :
    ∃ e : R, (1 + (p : R) ^ j * c) ^ p = 1 + (p : R) ^ (j + 1) * c + (p : R) ^ (j + 2) * e := by
  obtain ⟨e, he⟩ := liftComm (A := Polynomial ℤ) hp hj h2 Polynomial.X
  refine ⟨Polynomial.aeval c e, ?_⟩
  have h := congrArg (Polynomial.aeval c) he
  simp only [map_pow, map_add, map_one, map_mul, map_natCast, Polynomial.aeval_X] at h
  exact h

theorem castPowMul (p j : ℕ) (c : Matrix (Fin 2) (Fin 2) ℤ) :
    ((p : Matrix (Fin 2) (Fin 2) ℤ)) ^ j * c = ((p : ℤ) ^ j) • c := by
  simp [zsmul_eq_mul]

theorem smulCancel {p : ℕ} (hp : p ≠ 0) {a : ℕ} {C B : Matrix (Fin 2) (Fin 2) ℤ}
    (h : ((p : ℤ) ^ a) • C = ((p : ℤ) ^ (a + 1)) • B) : C = (p : ℤ) • B := by
  have hpa : ((p : ℤ) ^ a) ≠ 0 := pow_ne_zero a (by exact_mod_cast hp)
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij ⊢
  apply mul_left_cancel₀ hpa
  rw [hij]
  ring

theorem fibQ_six : fibQ ^ 6 = 1 + (4 : ℤ) • !![3, 2; 2, 1] := by
  rw [fibQ_pow]
  have f7 : Nat.fib 7 = 13 := by decide
  have f6 : Nat.fib 6 = 8 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [f7, f6]

theorem wall_lift (p : ℕ) (hp : p.Prime) (hne : pisano (p ^ 2) ≠ pisano p) (e : ℕ) :
    pisano (p ^ (e + 1)) = p ^ e * pisano p := by
  have hp0 : 0 < p := hp.pos
  have hπpos : 0 < pisano p := periodPos hp0
  -- the first lift is strict
  have hC0 : ∃ C, fibQ ^ pisano p = 1 + ((p : ℤ) ^ (0 + 1)) • C ∧ ¬ ∃ B, C = (p : ℤ) • B := by
    obtain ⟨C, hC⟩ := (fibDecode p (pisano p)).mpr ((periodDvdIff hp0 _).mp dvd_rfl)
    refine ⟨C, by rw [zero_add, pow_one]; exact hC, ?_⟩
    rintro ⟨B, rfl⟩
    apply hne
    have h2 : Cong ((p ^ 2 : ℕ) : ℤ) (fibQ ^ pisano p) := by
      refine ⟨B, ?_⟩
      rw [hC, smul_smul, show ((p : ℤ) * p) = ((p ^ 2 : ℕ) : ℤ) by push_cast; ring]
    rw [fibDecode, ← periodDvdIff (pow_pos hp0 2)] at h2
    have hd2 : pisano p ∣ pisano (p ^ 2) := by
      rw [periodDvdIff hp0]
      have h3 := (periodDvdIff (pow_pos hp0 2) (pisano (p ^ 2))).mp dvd_rfl
      exact ⟨h3.1.of_dvd (dvd_pow_self p two_ne_zero),
        h3.2.of_dvd (dvd_pow_self p two_ne_zero)⟩
    exact Nat.dvd_antisymm h2 hd2
  -- lifting along powers of `p`
  have inv : ∀ j, ∃ C, fibQ ^ (pisano p * p ^ j) = 1 + ((p : ℤ) ^ (j + 1)) • C ∧
      ¬ ∃ B, C = (p : ℤ) • B := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, mul_one]
      exact hC0
    | succ j ih =>
      obtain ⟨C, hC, hnd⟩ := ih
      by_cases hcase : p = 2 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := hcase
        refine ⟨!![3, 2; 2, 1], ?_, ?_⟩
        · rw [pisanoTwo, show 3 * 2 ^ (0 + 1) = 6 by norm_num, fibQ_six]
          norm_num
        · rintro ⟨B, hB⟩
          have h00 := congrFun (congrFun hB 0) 0
          simp at h00
          omega
      · have hj : 1 ≤ j + 1 := by omega
        have h2 : p = 2 → 2 ≤ j + 1 := by
          intro hp2
          have : j ≠ 0 := fun hj0 => hcase ⟨hp2, hj0⟩
          omega
        obtain ⟨E, hE⟩ := liftRing (R := Matrix (Fin 2) (Fin 2) ℤ) hp hj h2 C
        simp only [castPowMul] at hE
        refine ⟨C + (p : ℤ) • E, ?_, ?_⟩
        · rw [pow_succ p j, ← mul_assoc, pow_mul fibQ (pisano p * p ^ j) p, hC, hE,
            smul_add, smul_smul,
            show (p : ℤ) ^ (j + 1 + 2) = (p : ℤ) ^ (j + 1 + 1) * p by ring, add_assoc]
        · rintro ⟨B, hB⟩
          exact hnd ⟨B - E, by rw [smul_sub, ← hB]; abel⟩
  have hdvd : ∀ j, pisano (p ^ (j + 1)) ∣ pisano p * p ^ j := by
    intro j
    obtain ⟨C, hC, -⟩ := inv j
    rw [periodDvdIff (pow_pos hp0 _), ← fibDecode]
    exact ⟨C, by rw [hC, Nat.cast_pow]⟩
  have hdvd2 : ∀ j, pisano p ∣ pisano (p ^ (j + 1)) := by
    intro j
    rw [periodDvdIff hp0]
    have h3 := (periodDvdIff (pow_pos hp0 (j + 1)) (pisano (p ^ (j + 1)))).mp dvd_rfl
    exact ⟨h3.1.of_dvd (dvd_pow_self p (Nat.succ_ne_zero j)),
      h3.2.of_dvd (dvd_pow_self p (Nat.succ_ne_zero j))⟩
  obtain ⟨d, hd⟩ := hdvd2 e
  have hd' : d ∣ p ^ e := by
    have h4 := hdvd e
    rw [hd] at h4
    exact Nat.dvd_of_mul_dvd_mul_left hπpos h4
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd'
  rcases lt_or_eq_of_le hi with hlt | rfl
  · exfalso
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have hdiv : pisano (p ^ (e' + 1 + 1)) ∣ pisano p * p ^ e' := by
      rw [hd]
      exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow p (by omega))
    rw [periodDvdIff (pow_pos hp0 _), ← fibDecode] at hdiv
    obtain ⟨B, hB⟩ := hdiv
    obtain ⟨C, hC, hnd⟩ := inv e'
    rw [hC] at hB
    apply hnd
    refine ⟨B, smulCancel hp.ne_zero (a := e' + 1) ?_⟩
    have h5 := add_left_cancel hB
    rw [Nat.cast_pow] at h5
    exact h5
  · rw [hd, mul_comm]

end OMA.Q4_oeis_a237517_R1_H2

theorem OMA.solution : OMA.R_oeis_a237517_R1.H2 := by
  intro p hp hne e
  exact OMA.Q4_oeis_a237517_R1_H2.wall_lift p hp hne e
