import OMAStatements.S_mo_405692
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Countable.Basic
import Mathlib.Tactic.Ring

/-!
# Disproof of generic truth for perturbed `∀* ∃*`-sentences in polynomialish models of `Q`

We disprove `OMA.S_mo_405692.main` using the explicit `∀∃`-sentence `pellSentence` in the language
`{0, S, +, ·}` of Robinson arithmetic asserting that every `x` lies between `y₁ / 6` and `y₁` for
some solution `(y₁, y₂)` of the Pell equation `y₁² = 2 y₂² + 1`:
`∀ x, ∃ y₁ y₂ y₃ y₄, y₁ · y₁ = 2 · (y₂ · y₂) + 1 ∧ x + y₃ = y₁ ∧ y₁ + y₄ = 6 · x + 3`.

1. **Truth in `ℕ`:** The Pell sequence `(p₀, q₀) = (3, 2)`,
   `(p_{m+1}, q_{m+1}) = (3 p_m + 4 q_m, 2 p_m + 3 q_m)` satisfies `p_m² = 2 q_m² + 1` and
   `p_m < p_{m+1} < 6 p_m` (since `(4 q_m)² = 8 (p_m² - 1) < 9 p_m² = (3 p_m)²`). Taking
   `(p₀, q₀)` for `x ≤ 3` and `(p_{m+1}, q_{m+1})` where `p_m < x ≤ p_{m+1}` for `x > 3` yields
   `x ≤ y₁ ≤ 6 x + 3`, giving `ℕ ⊨ pellSentence`.
2. **Failure of `pellSentence°` in every `Rob_ℛ`:** Over any strictly ordered commutative ring
   `R`, every polynomial solution `P² = 2 Q² + 1` in `R[X]` is constant: if `m = P.natDegree ≥ 1`
   with leading coefficient `a ≠ 0`, degree comparison forces `Q.natDegree = m` and `a² = 2 b²`
   for `b = Q.leadingCoeff ≠ 0`, whereupon `(C b · P + C a · Q)(C b · P - C a · Q) = C (b²)` has
   degree `0` while `(C b · P + C a · Q).coeff m = 2 a b ≠ 0`, contradiction. Given any nonzero
   `u ∈ Rob_ℛ`, testing `x := u · X ∈ Rob_ℛ` forces `u · X < (z + 1) · u`, hence `z.natDegree ≥ 1`,
   and `z + y₃ = y₁` with `z, y₃ ∈ Rob_ℛ` forces `y₁.natDegree ≥ 1`, contradicting constancy of
   `y₁`.
3. **Generic existence (Rasiowa–Sikorski):** Given any countable family `(D_m)_{m ∈ ℕ}` of dense
   sets of forcing conditions, we build a chain of conditions `c_0, c_1, …` with `c_m ∈ D_m` and
   `m ≤ c_m.len` and form the ordered-ring direct limit `ℛ` of `(c_m.Carrier)`, which is a valid
   `RingSeq` meeting every `D_m`, contradicting `Rob_ℛ ⊨ pellSentence°`.
-/

namespace OMA.P_mo_405692

open Polynomial
open OMA.S_mo_405692

/-! ## Part 1: The Pell `∀∃`-sentence and its truth in `ℕ` -/

/-- Closed numeral term `S^k(0)` in `ArithTerm v`. -/
private def numeral {v : ℕ} : ℕ → ArithTerm v
  | 0 => .zero
  | k + 1 => .succ (numeral k)

private theorem numeral_evalNat {v : ℕ} (env : Fin v → ℕ) :
    ∀ k : ℕ, (numeral k).evalNat env = k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (numeral_evalNat env k)

private theorem numeral_evalPoly {R : Type} [CommRing R] {v : ℕ}
    (env : Fin v → Polynomial R) :
    ∀ k : ℕ, (numeral k).evalPoly env = (k : Polynomial R)
  | 0 => by simp [numeral, ArithTerm.evalPoly]
  | k + 1 => by simp [numeral, ArithTerm.evalPoly, numeral_evalPoly env k]

/-- The Pell `∀∃`-sentence:
`∀ x, ∃ y₁ y₂ y₃ y₄, y₁² = 2 y₂² + 1 ∧ x + y₃ = y₁ ∧ y₁ + y₄ = 6 x + 3`. -/
private def pellSentence : PiTwoSentence where
  numUniv := 1
  numExist := 4
  matrix :=
    let x : ArithTerm (1 + 4) := .var 0
    let y₁ : ArithTerm (1 + 4) := .var 1
    let y₂ : ArithTerm (1 + 4) := .var 2
    let y₃ : ArithTerm (1 + 4) := .var 3
    let y₄ : ArithTerm (1 + 4) := .var 4
    .and (.eq (.mul y₁ y₁) (.add (.mul (numeral 2) (.mul y₂ y₂)) (numeral 1)))
      (.and (.eq (.add x y₃) y₁)
        (.eq (.add y₁ y₄) (.add (.mul (numeral 6) x) (numeral 3))))

/-- Solutions `(p_m, q_m)` of `p² = 2 q² + 1` in `ℕ`. -/
private def pellPair : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | m + 1 =>
      let pq := pellPair m
      (3 * pq.1 + 4 * pq.2, 2 * pq.1 + 3 * pq.2)

private theorem pellPair_eq : ∀ m : ℕ, (pellPair m).1 ^ 2 = 2 * (pellPair m).2 ^ 2 + 1
  | 0 => rfl
  | m + 1 => by
      have ih := pellPair_eq m
      dsimp only [pellPair]
      calc (3 * (pellPair m).1 + 4 * (pellPair m).2) ^ 2
          = 9 * (pellPair m).1 ^ 2 + 24 * (pellPair m).1 * (pellPair m).2 +
              16 * (pellPair m).2 ^ 2 := by ring
        _ = 9 * (2 * (pellPair m).2 ^ 2 + 1) + 24 * (pellPair m).1 * (pellPair m).2 +
              16 * (pellPair m).2 ^ 2 := by rw [ih]
        _ = 8 * (2 * (pellPair m).2 ^ 2 + 1) + 24 * (pellPair m).1 * (pellPair m).2 +
              18 * (pellPair m).2 ^ 2 + 1 := by ring
        _ = 8 * (pellPair m).1 ^ 2 + 24 * (pellPair m).1 * (pellPair m).2 +
              18 * (pellPair m).2 ^ 2 + 1 := by rw [← ih]
        _ = 2 * (2 * (pellPair m).1 + 3 * (pellPair m).2) ^ 2 + 1 := by ring

private theorem pellPair_pos : ∀ m : ℕ, 1 ≤ (pellPair m).1 ∧ 1 ≤ (pellPair m).2
  | 0 => ⟨Nat.le_add_left 1 2, Nat.le_add_left 1 1⟩
  | m + 1 => by
      obtain ⟨hp, hq⟩ := pellPair_pos m
      dsimp only [pellPair]
      exact ⟨by omega, by omega⟩

private theorem pellPair_step_bounds (m : ℕ) :
    (pellPair m).1 < (pellPair (m + 1)).1 ∧ (pellPair (m + 1)).1 < 6 * (pellPair m).1 := by
  obtain ⟨hp, _⟩ := pellPair_pos m
  have heq := pellPair_eq m
  dsimp only [pellPair]
  constructor
  · omega
  · have hsq : (4 * (pellPair m).2) ^ 2 < (3 * (pellPair m).1) ^ 2 := by
      have h1 : 16 * (pellPair m).2 ^ 2 + 8 = 8 * (pellPair m).1 ^ 2 := by
        rw [heq]
        ring
      have h2 : (4 * (pellPair m).2) ^ 2 = 16 * (pellPair m).2 ^ 2 := by ring
      have h3 : (3 * (pellPair m).1) ^ 2 = 8 * (pellPair m).1 ^ 2 + (pellPair m).1 ^ 2 := by ring
      omega
    have hlt : 4 * (pellPair m).2 < 3 * (pellPair m).1 := by
      by_contra hge
      have hle : 3 * (pellPair m).1 ≤ 4 * (pellPair m).2 := Nat.le_of_not_lt hge
      exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hle 2) hsq
    calc 3 * (pellPair m).1 + 4 * (pellPair m).2
        < 3 * (pellPair m).1 + 3 * (pellPair m).1 := Nat.add_lt_add_left hlt _
      _ = 6 * (pellPair m).1 := by ring

private theorem pellPair_ge : ∀ m : ℕ, m + 3 ≤ (pellPair m).1
  | 0 => le_rfl
  | m + 1 => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (pellPair_ge m) (pellPair_step_bounds m).1)

/-- For every `x : ℕ`, some Pell solution `(p, q)` satisfies `x ≤ p ≤ 6 x + 3`. -/
private theorem exists_pell_in_range (x : ℕ) :
    ∃ p q : ℕ, p * p = 2 * (q * q) + 1 ∧ x ≤ p ∧ p ≤ 6 * x + 3 := by
  have hex : ∀ m : ℕ, x ≤ (pellPair m).1 →
      ∃ p q : ℕ, p * p = 2 * (q * q) + 1 ∧ x ≤ p ∧ p ≤ 6 * x + 3 := by
    intro m
    induction m with
    | zero =>
        intro hx
        refine ⟨3, 2, rfl, hx, Nat.le_add_left 3 (6 * x)⟩
    | succ k ih =>
        intro hx
        by_cases hxk : x ≤ (pellPair k).1
        · exact ih hxk
        · have hgt : (pellPair k).1 < x := Nat.lt_of_not_ge hxk
          refine ⟨(pellPair (k + 1)).1, (pellPair (k + 1)).2, ?_, hx, ?_⟩
          · simpa [sq] using pellPair_eq (k + 1)
          · have hlt6 : (pellPair (k + 1)).1 < 6 * x :=
              Nat.lt_trans (pellPair_step_bounds k).2
                (Nat.mul_lt_mul_of_pos_left hgt (Nat.succ_pos 5))
            exact Nat.le_trans (Nat.le_of_lt hlt6) (Nat.le_add_right _ 3)
  exact hex x (Nat.le_trans (Nat.le_add_right x 3) (pellPair_ge x))

private theorem pellSentence_holdsInNat : pellSentence.HoldsInNat := by
  intro xs
  let x0 : ℕ := xs (0 : Fin 1)
  obtain ⟨p, q, hpq, hxp, hpx⟩ := exists_pell_in_range x0
  let ys : Fin 4 → ℕ
    | ⟨0, _⟩ => p
    | ⟨1, _⟩ => q
    | ⟨2, _⟩ => p - x0
    | ⟨3, _⟩ => 6 * x0 + 3 - p
  refine ⟨ys, ?_⟩
  simp only [pellSentence, ArithQF.holdsNat, ArithTerm.evalNat, numeral_evalNat]
  have h0 : Fin.addCases xs ys (0 : Fin (1 + 4)) = x0 := dif_pos Nat.zero_lt_one
  have h1 : Fin.addCases xs ys (1 : Fin (1 + 4)) = p := dif_neg (Nat.lt_irrefl 1)
  have h2 : Fin.addCases xs ys (2 : Fin (1 + 4)) = q :=
    dif_neg (Nat.not_lt_of_ge (Nat.le_succ 1))
  have h3 : Fin.addCases xs ys (3 : Fin (1 + 4)) = p - x0 :=
    dif_neg (Nat.not_lt_of_ge (Nat.le_add_right 1 2))
  have h4 : Fin.addCases xs ys (4 : Fin (1 + 4)) = 6 * x0 + 3 - p :=
    dif_neg (Nat.not_lt_of_ge (Nat.le_add_right 1 3))
  rw [h0, h1, h2, h3, h4]
  exact ⟨hpq, Nat.add_sub_of_le hxp, Nat.add_sub_of_le hpx⟩

/-! ## Part 2: `Rob_ℛ ⊭ pellSentence°` for every `RingSeq ℛ` -/

/-- Over any strictly ordered commutative ring `R`, every polynomial solution `P² = 2 Q² + 1` in
`R[X]` has `P.natDegree = 0`. -/
private theorem pell_poly_natDegree_zero {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P Q : Polynomial R} (hPQ : P * P = 2 * (Q * Q) + 1) :
    P.natDegree = 0 := by
  by_contra hm0
  set m : ℕ := P.natDegree
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
  have hPne : P ≠ 0 := fun h => hm0 (by simp [m, h])
  have h2pos : (0 : R) < 2 := two_pos
  have h2ne : (2 : R) ≠ 0 := h2pos.ne'
  have hP2deg : (P * P).natDegree = 2 * m := by
    rw [Polynomial.natDegree_mul hPne hPne, two_mul]
  have hQne : Q ≠ 0 := by
    intro hQ
    rw [hQ, mul_zero, mul_zero, zero_add] at hPQ
    rw [hPQ, Polynomial.natDegree_one] at hP2deg
    exact hm0 ((mul_eq_zero.1 hP2deg.symm).resolve_left (Nat.succ_ne_zero 1))
  set k : ℕ := Q.natDegree
  have h2QQdeg : ((2 : Polynomial R) * (Q * Q)).natDegree = 2 * k := by
    rw [show (2 : Polynomial R) = C (2 : R) from map_ofNat C 2,
      Polynomial.natDegree_mul (Polynomial.C_ne_zero.2 h2ne) (mul_ne_zero hQne hQne),
      Polynomial.natDegree_C, zero_add, Polynomial.natDegree_mul hQne hQne, two_mul]
  have hk : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := Nat.eq_zero_of_not_pos hk0
    have hle : (2 * (Q * Q) + 1).natDegree ≤ 0 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [h2QQdeg, hkz, mul_zero, Polynomial.natDegree_one, max_self]
    rw [← hPQ, hP2deg] at hle
    exact Nat.not_lt_of_ge hle
      (Nat.mul_pos (Nat.succ_pos 1) (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))
  have hRHSdeg : (2 * (Q * Q) + 1).natDegree = 2 * k := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h2QQdeg
    · rw [Polynomial.natDegree_one, h2QQdeg]
      exact Nat.mul_pos (Nat.succ_pos 1) (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hmk : k = m := by
    have h2eq : 2 * m = 2 * k :=
      hP2deg.symm.trans ((congrArg Polynomial.natDegree hPQ).trans hRHSdeg)
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) h2eq.symm
  set a : R := P.leadingCoeff
  set b : R := Q.leadingCoeff
  have hane : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hPne
  have hbne : b ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQne
  have h2mne : 2 * m ≠ 0 :=
    Nat.ne_zero_of_lt (Nat.mul_pos (Nat.succ_pos 1) (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))
  have ha2 : a * a = 2 * (b * b) := by
    have hL : (P * P).coeff (2 * m) = a * a := by
      rw [← hP2deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul]
    have hR : (2 * (Q * Q) + 1).coeff (2 * m) = 2 * (b * b) := by
      have h1z : (1 : Polynomial R).coeff (2 * m) = 0 := by
        rw [Polynomial.coeff_one, if_neg h2mne]
      have hQQdeg : (Q * Q).natDegree = 2 * m := by
        rw [Polynomial.natDegree_mul hQne hQne, ← two_mul]
        exact congrArg (2 * ·) hmk
      rw [Polynomial.coeff_add, h1z, add_zero,
        show (2 : Polynomial R) = C (2 : R) from map_ofNat C 2, Polynomial.coeff_C_mul,
        ← hQQdeg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul]
    exact hL.symm.trans ((congrArg (fun f => f.coeff (2 * m)) hPQ).trans hR)
  let F : Polynomial R := C b * P + C a * Q
  let G : Polynomial R := C b * P - C a * Q
  have hFG : F * G = C (b * b) := by
    have hring : F * G = C (b * b) * (P * P) - C (a * a) * (Q * Q) := by
      simp only [F, G, map_mul]
      ring
    rw [hring, hPQ, ha2]
    simp only [map_mul, map_ofNat]
    ring
  have hCb2ne : (C (b * b) : Polynomial R) ≠ 0 :=
    Polynomial.C_ne_zero.2 (mul_ne_zero hbne hbne)
  have hGne : G ≠ 0 := right_ne_zero_of_mul (hFG.symm ▸ hCb2ne)
  have hFm : F.coeff m ≠ 0 := by
    have hFcoeff : F.coeff m = 2 * (a * b) := by
      simp only [F, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have hPm : P.coeff m = a := rfl
      have hQm : Q.coeff m = b := by
        rw [← hmk]
        rfl
      rw [hPm, hQm]
      ring
    rw [hFcoeff]
    exact mul_ne_zero h2ne (mul_ne_zero hane hbne)
  have hFne : F ≠ 0 := fun h => hFm (by simp [h])
  have hFle : m ≤ F.natDegree := Polynomial.le_natDegree_of_ne_zero hFm
  have hFGdeg : (F * G).natDegree = 0 := by
    rw [hFG, Polynomial.natDegree_C]
  rw [Polynomial.natDegree_mul hFne hGne] at hFGdeg
  have hmle0 : m ≤ 0 := hFle.trans ((Nat.le_add_right _ _).trans hFGdeg.le)
  exact Nat.not_lt_of_ge hmle0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)

/-- `X` belongs to `Rob_ℛ`, and `Rob_ℛ` is closed under multiplication. -/
private theorem isRobPoly_X (ℛ : RingSeq) : IsRobPoly ℛ Polynomial.X := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_X]
    split_ifs with h
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  · rw [Polynomial.leadingCoeff_X]
    exact zero_le_one

private theorem isRobPoly_mul (ℛ : RingSeq) {f g : Polynomial ℛ.Carrier}
    (hf : IsRobPoly ℛ f) (hg : IsRobPoly ℛ g) : IsRobPoly ℛ (f * g) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    refine Subring.sum_mem _ fun pq hpq => ?_
    have hsum : pq.1 + pq.2 = i := Finset.mem_antidiagonal.1 hpq
    have h1 : pq.1 ≤ i := hsum ▸ Nat.le_add_right pq.1 pq.2
    have h2 : pq.2 ≤ i := hsum ▸ Nat.le_add_left pq.2 pq.1
    exact Subring.mul_mem _ (ℛ.mono h1 (hf.1 pq.1)) (ℛ.mono h2 (hg.1 pq.2))
  · rw [Polynomial.leadingCoeff_mul]
    exact mul_nonneg hf.2 hg.2

/-- Every `RingSeq ℛ` refutes `pellSentence°`. -/
private theorem not_perturbedHolds_pellSentence (ℛ : RingSeq) :
    ¬ pellSentence.PerturbedHolds ℛ := by
  rintro ⟨u, huRob, _, hAll⟩
  let xs : Fin 1 → Polynomial ℛ.Carrier := fun _ => u * X
  have hxs : ∀ i : Fin 1, IsRobPoly ℛ (xs i) := fun _ =>
    isRobPoly_mul ℛ huRob (isRobPoly_X ℛ)
  obtain ⟨zs, hzsRob, hzsBnd, ys, hysRob, hMat⟩ := hAll xs hxs
  let i2 : Fin 4 := ⟨2, by omega⟩
  set z : Polynomial ℛ.Carrier := zs (0 : Fin 1)
  set y₁ : Polynomial ℛ.Carrier := ys (0 : Fin 4)
  set y₂ : Polynomial ℛ.Carrier := ys (1 : Fin 4)
  set y₃ : Polynomial ℛ.Carrier := ys i2
  have hLt : 0 < (((z + 1) * u) - u * X).leadingCoeff := (hzsBnd (0 : Fin 1)).1
  have hFac : (z + 1) * u - u * X = (z + 1 - X) * u := by ring
  rw [hFac, Polynomial.leadingCoeff_mul] at hLt
  have hDiffPos : 0 < (z + 1 - X).leadingCoeff := pos_of_mul_pos_left hLt huRob.2
  have hzDeg : 1 ≤ z.natDegree := by
    by_contra hz0
    have hzz : z.natDegree = 0 := Nat.eq_zero_of_not_pos hz0
    have hzC : z = C (z.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hzz
    have hEq : z + 1 - X = C (z.coeff 0 + 1) - X := by
      rw [map_add, map_one, ← hzC]
    have hDeg1 : (C (z.coeff 0 + 1) - X).natDegree = 1 := by
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
      · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
      · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_C]
        exact Nat.zero_lt_one
    have hLC : (C (z.coeff 0 + 1) - X).leadingCoeff = -1 := by
      rw [Polynomial.leadingCoeff, hDeg1, Polynomial.coeff_sub,
        Polynomial.coeff_C_of_ne_zero one_ne_zero, Polynomial.coeff_X_one, zero_sub]
    rw [hEq, hLC] at hDiffPos
    exact not_lt_of_ge (neg_nonpos.2 (zero_le_one' ℛ.Carrier)) hDiffPos
  simp only [pellSentence, ArithQF.holdsPoly, ArithTerm.evalPoly, numeral_evalPoly] at hMat
  have he0 : Fin.addCases zs ys (0 : Fin (1 + 4)) = z := dif_pos Nat.zero_lt_one
  have he1 : Fin.addCases zs ys (1 : Fin (1 + 4)) = y₁ := dif_neg (Nat.lt_irrefl 1)
  have he2 : Fin.addCases zs ys (2 : Fin (1 + 4)) = y₂ :=
    dif_neg (Nat.not_lt_of_ge (Nat.le_succ 1))
  have he3 : Fin.addCases zs ys (3 : Fin (1 + 4)) = y₃ :=
    dif_neg (Nat.not_lt_of_ge (Nat.le_add_right 1 2))
  rw [he0, he1, he2, he3] at hMat
  obtain ⟨hPell, hSum, _⟩ := hMat
  have hy₁Deg0 : y₁.natDegree = 0 := pell_poly_natDegree_zero (by simpa using hPell)
  have hzNe : z ≠ 0 := fun h => by
    rw [h, Polynomial.natDegree_zero] at hzDeg
    exact Nat.not_succ_le_zero 0 hzDeg
  have hzPos : 0 < z.leadingCoeff :=
    lt_of_le_of_ne (hzsRob (0 : Fin 1)).2 (Polynomial.leadingCoeff_ne_zero.2 hzNe).symm
  set d : ℕ := max z.natDegree y₃.natDegree
  have hd1 : 1 ≤ d := hzDeg.trans (le_max_left _ _)
  have hy₁Coeff0 : y₁.coeff d = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (hy₁Deg0.trans_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1))
  have hzNonneg : 0 ≤ z.coeff d := by
    rcases lt_or_eq_of_le (le_max_left z.natDegree y₃.natDegree) with hlt | heq
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    · have hcd : z.coeff d = z.leadingCoeff := congrArg z.coeff heq.symm
      exact hcd ▸ hzPos.le
  have hy₃Nonneg : 0 ≤ y₃.coeff d := by
    rcases lt_or_eq_of_le (le_max_right z.natDegree y₃.natDegree) with hlt | heq
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    · have hcd : y₃.coeff d = y₃.leadingCoeff := congrArg y₃.coeff heq.symm
      exact hcd ▸ (hysRob i2).2
  have hSumPos : 0 < z.coeff d + y₃.coeff d := by
    rcases le_total y₃.natDegree z.natDegree with hle | hle
    · have hdz : d = z.natDegree := max_eq_left hle
      have hzp : 0 < z.coeff d := hdz ▸ hzPos
      exact add_pos_of_pos_of_nonneg hzp hy₃Nonneg
    · have hdy : d = y₃.natDegree := max_eq_right hle
      have hy₃Ne : y₃ ≠ 0 := fun h => by
        simp [hdy, h] at hd1
      have hy₃Pos : 0 < y₃.leadingCoeff :=
        lt_of_le_of_ne (hysRob i2).2 (Polynomial.leadingCoeff_ne_zero.2 hy₃Ne).symm
      have hyp : 0 < y₃.coeff d := hdy ▸ hy₃Pos
      exact add_pos_of_nonneg_of_pos hzNonneg hyp
  have hEqCoeff : z.coeff d + y₃.coeff d = y₁.coeff d := by
    rw [← Polynomial.coeff_add, hSum]
  exact hSumPos.ne' (hEqCoeff.trans hy₁Coeff0)

/-! ## Part 3: Rasiowa–Sikorski construction of a generic `RingSeq` -/

/-- The initial condition `(ℤ)` of length `0`. -/
private def initCond : ForcingCond where
  len := 0
  Carrier := ℤ
  subring := fun _ => ⊤
  mono := fun _ _ _ => le_rfl
  zero_eq_bot := le_antisymm (fun n _ => intCast_mem (⊥ : Subring ℤ) n) bot_le
  last_eq_top := rfl

/-- Transitivity of `ForcingCond.Extends`. -/
private theorem extends_trans {p q r : ForcingCond}
    (hpq : p.Extends q) (hqr : q.Extends r) : p.Extends r := by
  obtain ⟨h1, f, hf, hmapf⟩ := hpq
  obtain ⟨h2, g, hg, hmapg⟩ := hqr
  refine ⟨Nat.le_trans h1 h2, g.comp f, hg.comp hf, fun i => ?_⟩
  rw [← Subring.map_map, hmapf i, hmapg]

/-- Every condition `p` has a length-`(p.len + 1)` extension obtained by repeating `p.Carrier`. -/
private def padCond (p : ForcingCond) : ForcingCond where
  len := p.len + 1
  Carrier := p.Carrier
  subring i :=
    if h : i.1 < p.len + 1 then p.subring ⟨i.1, h⟩ else ⊤
  mono := by
    intro i j hij
    dsimp only
    split_ifs with hi hj hj
    · exact p.mono hij
    · exact le_top
    · exact False.elim (hi (Nat.lt_of_le_of_lt hij hj))
    · exact le_rfl
  zero_eq_bot := by
    simp [p.zero_eq_bot]
  last_eq_top := by
    simp [Fin.last]

private theorem extends_padCond (p : ForcingCond) : p.Extends (padCond p) := by
  refine ⟨Nat.le_succ p.len, RingHom.id p.Carrier, strictMono_id, fun i => ?_⟩
  simp only [padCond, i.2, ↓reduceDIte, Fin.eta]
  exact Subring.map_id (p.subring i)

/-- Directed system data extracted from a countable family of dense sets of conditions. -/
private structure ChainData (D : ℕ → Set ForcingCond) : Type 1 where
  c : ℕ → ForcingCond
  mem : ∀ m : ℕ, c m ∈ D m
  len_ge : ∀ m : ℕ, m ≤ (c m).len
  step_le : ∀ m : ℕ, (c m).len ≤ (c (m + 1)).len
  f : ∀ m : ℕ, (c m).Carrier →+* (c (m + 1)).Carrier
  strict : ∀ m : ℕ, StrictMono (f m)
  map_eq : ∀ (m : ℕ) (i : Fin ((c m).len + 1)),
    Subring.map (f m) ((c m).subring i) =
      (c (m + 1)).subring ⟨i.1,
        Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2) (step_le m))⟩

private noncomputable def buildChain (D : ℕ → Set ForcingCond)
    (hD : ∀ m : ℕ, IsDense (D m)) : ChainData D := by
  have h0 := hD 0 initCond
  have hstep : ∀ (m : ℕ) (p : {q : ForcingCond // m ≤ q.len}),
      ∃ q : {r : ForcingCond // m + 1 ≤ r.len}, q.1 ∈ D (m + 1) ∧ p.1.Extends q.1 := by
    rintro m ⟨p, hmp⟩
    obtain ⟨q, hqD, hpq⟩ := hD (m + 1) (padCond p)
    have hlen : m + 1 ≤ q.len := Nat.le_trans (Nat.succ_le_succ hmp) hpq.1
    exact ⟨⟨q, hlen⟩, hqD, extends_trans (extends_padCond p) hpq⟩
  choose nxt hnxtD hnxtExt using hstep
  let q0 : ForcingCond := Classical.choose h0
  have hq0D : q0 ∈ D 0 := (Classical.choose_spec h0).1
  let seq : ∀ m : ℕ, {q : ForcingCond // m ≤ q.len} :=
    Nat.rec ⟨q0, Nat.zero_le q0.len⟩ fun m prev => nxt m prev
  have hExt : ∀ m : ℕ, (seq m).1.Extends (seq (m + 1)).1 := fun m => hnxtExt m (seq m)
  refine
    { c := fun m => (seq m).1
      mem := fun m => by
        cases m with
        | zero => exact hq0D
        | succ k => exact hnxtD k (seq k)
      len_ge := fun m => (seq m).2
      step_le := fun m => Classical.choose (hExt m)
      f := fun m => Classical.choose (Classical.choose_spec (hExt m))
      strict := fun m => (Classical.choose_spec (Classical.choose_spec (hExt m))).1
      map_eq := fun m => (Classical.choose_spec (Classical.choose_spec (hExt m))).2 }

section DirectLimit

variable {D : ℕ → Set ForcingCond} (C : ChainData D)

private theorem ChainData.len_mono {a b : ℕ} (h : a ≤ b) : (C.c a).len ≤ (C.c b).len := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact Nat.le_trans ih (C.step_le k)

/-- Iterated transition ring homomorphism `(C.c a).Carrier →+* (C.c b).Carrier` for `a ≤ b`. -/
private def ChainData.trans {a : ℕ} : ∀ {b : ℕ}, a ≤ b → (C.c a).Carrier →+* (C.c b).Carrier
  | 0, h =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero h
      ha ▸ RingHom.id (C.c a).Carrier
  | k + 1, h =>
      if hle : a ≤ k then (C.f k).comp (ChainData.trans hle)
      else
        have ha : a = k + 1 := Nat.le_antisymm h (Nat.gt_of_not_le hle)
        ha ▸ RingHom.id (C.c a).Carrier

private theorem ChainData.trans_rfl (a : ℕ) : C.trans (le_refl a) = RingHom.id _ := by
  cases a with
  | zero => rfl
  | succ k =>
      dsimp only [ChainData.trans]
      exact dif_neg (Nat.not_succ_le_self k)

private theorem ChainData.trans_step {a k : ℕ} (h : a ≤ k) :
    C.trans (Nat.le.step h) = (C.f k).comp (C.trans h) := by
  dsimp only [ChainData.trans]
  exact dif_pos h

private theorem ChainData.trans_strictMono {a b : ℕ} (h : a ≤ b) :
    StrictMono (C.trans h) := by
  induction h with
  | refl =>
      rw [C.trans_rfl]
      exact strictMono_id
  | @step k hk ih =>
      rw [C.trans_step hk]
      exact (C.strict k).comp ih

private theorem ChainData.trans_comp {a b d : ℕ} (h1 : a ≤ b) (h2 : b ≤ d) :
    (C.trans h2).comp (C.trans h1) = C.trans (Nat.le_trans h1 h2) := by
  induction h2 with
  | refl =>
      rw [C.trans_rfl, RingHom.id_comp]
  | @step k hk ih =>
      rw [C.trans_step hk, C.trans_step (Nat.le_trans h1 hk), RingHom.comp_assoc, ih]

private theorem ChainData.trans_apply_comp {a b d : ℕ} (h1 : a ≤ b) (h2 : b ≤ d)
    (x : (C.c a).Carrier) :
    C.trans h2 (C.trans h1 x) = C.trans (Nat.le_trans h1 h2) x := by
  rw [← C.trans_comp h1 h2]
  rfl

private theorem ChainData.trans_map_subring {a b : ℕ} (h : a ≤ b)
    (i : Fin ((C.c a).len + 1)) :
    Subring.map (C.trans h) ((C.c a).subring i) =
      (C.c b).subring ⟨i.1,
        Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2) (C.len_mono h))⟩ := by
  induction h with
  | refl =>
      rw [C.trans_rfl]
      exact Subring.map_id ((C.c a).subring i)
  | @step k hk ih =>
      rw [C.trans_step hk, ← Subring.map_map, ih, C.map_eq k]

/-- Elements of the raw disjoint union `Σ m, (C.c m).Carrier`. -/
private abbrev Raw (C : ChainData D) : Type := Σ m : ℕ, (C.c m).Carrier

/-- Equivalence relation identifying `⟨a, x⟩` and `⟨b, y⟩` when equal at `max a b`. -/
private def rawRel (u v : Raw C) : Prop :=
  C.trans (Nat.le_max_left u.1 v.1) u.2 = C.trans (Nat.le_max_right u.1 v.1) v.2

private theorem rawRel_iff (u v : Raw C) :
    rawRel C u v ↔ ∃ (k : ℕ) (hu : u.1 ≤ k) (hv : v.1 ≤ k),
      C.trans hu u.2 = C.trans hv v.2 := by
  constructor
  · intro h
    exact ⟨max u.1 v.1, Nat.le_max_left _ _, Nat.le_max_right _ _, h⟩
  · rintro ⟨k, hu, hv, hEq⟩
    have hm : max u.1 v.1 ≤ k := max_le hu hv
    apply (C.trans_strictMono hm).injective
    rw [C.trans_apply_comp, C.trans_apply_comp]
    exact hEq

private def rawSetoid : Setoid (Raw C) where
  r := rawRel C
  iseqv :=
    { refl := fun _ => rfl
      symm := fun {u v} h => by
        obtain ⟨k, hu, hv, hEq⟩ := (rawRel_iff C u v).1 h
        exact (rawRel_iff C v u).2 ⟨k, hv, hu, hEq.symm⟩
      trans := fun {u v w} h1 h2 => by
        obtain ⟨k1, hu1, hv1, hEq1⟩ := (rawRel_iff C u v).1 h1
        obtain ⟨k2, hv2, hw2, hEq2⟩ := (rawRel_iff C v w).1 h2
        let k : ℕ := max k1 k2
        have hk1 : k1 ≤ k := Nat.le_max_left k1 k2
        have hk2 : k2 ≤ k := Nat.le_max_right k1 k2
        refine (rawRel_iff C u w).2 ⟨k, hu1.trans hk1, hw2.trans hk2, ?_⟩
        calc C.trans (hu1.trans hk1) u.2
            = C.trans hk1 (C.trans hu1 u.2) := (C.trans_apply_comp hu1 hk1 u.2).symm
          _ = C.trans hk1 (C.trans hv1 v.2) := by rw [hEq1]
          _ = C.trans hk2 (C.trans hv2 v.2) := by
                rw [C.trans_apply_comp, C.trans_apply_comp]
          _ = C.trans hk2 (C.trans hw2 w.2) := by rw [hEq2]
          _ = C.trans (hw2.trans hk2) w.2 := C.trans_apply_comp hw2 hk2 w.2 }

/-- The direct-limit carrier type `Lim C`. -/
private def Lim (C : ChainData D) : Type := Quotient (rawSetoid C)

private def limMk (m : ℕ) (x : (C.c m).Carrier) : Lim C :=
  Quotient.mk (rawSetoid C) ⟨m, x⟩

private theorem limMk_trans {a b : ℕ} (h : a ≤ b) (x : (C.c a).Carrier) :
    limMk C b (C.trans h x) = limMk C a x :=
  Quotient.sound ((rawRel_iff C ⟨b, C.trans h x⟩ ⟨a, x⟩).2
    ⟨b, le_refl b, h, by rw [C.trans_rfl]; rfl⟩)

private theorem limMk_eq_imp {m : ℕ} {x y : (C.c m).Carrier}
    (h : limMk C m x = limMk C m y) : x = y := by
  have hrel : rawRel C ⟨m, x⟩ ⟨m, y⟩ := Quotient.exact h
  exact (C.trans_strictMono (Nat.le_max_left m m)).injective hrel

private def limAdd : Lim C → Lim C → Lim C :=
  Quotient.lift₂
    (fun u v : Raw C =>
      limMk C (max u.1 v.1)
        (C.trans (Nat.le_max_left u.1 v.1) u.2 + C.trans (Nat.le_max_right u.1 v.1) v.2))
    fun u₁ v₁ u₂ v₂ hu hv => by
      obtain ⟨ka, hu1, hu2, hEqU⟩ := (rawRel_iff C u₁ u₂).1 hu
      obtain ⟨kb, hv1, hv2, hEqV⟩ := (rawRel_iff C v₁ v₂).1 hv
      let k : ℕ := max ka kb
      have h1 : max u₁.1 v₁.1 ≤ k :=
        max_le (hu1.trans (Nat.le_max_left _ _)) (hv1.trans (Nat.le_max_right _ _))
      have h2 : max u₂.1 v₂.1 ≤ k :=
        max_le (hu2.trans (Nat.le_max_left _ _)) (hv2.trans (Nat.le_max_right _ _))
      apply Quotient.sound
      refine (rawRel_iff C _ _).2 ⟨k, h1, h2, ?_⟩
      simp only [map_add, ChainData.trans_apply_comp]
      have hU : C.trans (hu1.trans (Nat.le_max_left ka kb)) u₁.2 =
          C.trans (hu2.trans (Nat.le_max_left ka kb)) u₂.2 := by
        rw [← C.trans_apply_comp hu1 (Nat.le_max_left ka kb),
          ← C.trans_apply_comp hu2 (Nat.le_max_left ka kb), hEqU]
      have hV : C.trans (hv1.trans (Nat.le_max_right ka kb)) v₁.2 =
          C.trans (hv2.trans (Nat.le_max_right ka kb)) v₂.2 := by
        rw [← C.trans_apply_comp hv1 (Nat.le_max_right ka kb),
          ← C.trans_apply_comp hv2 (Nat.le_max_right ka kb), hEqV]
      exact congrArg₂ (· + ·) hU hV

private def limMul : Lim C → Lim C → Lim C :=
  Quotient.lift₂
    (fun u v : Raw C =>
      limMk C (max u.1 v.1)
        (C.trans (Nat.le_max_left u.1 v.1) u.2 * C.trans (Nat.le_max_right u.1 v.1) v.2))
    fun u₁ v₁ u₂ v₂ hu hv => by
      obtain ⟨ka, hu1, hu2, hEqU⟩ := (rawRel_iff C u₁ u₂).1 hu
      obtain ⟨kb, hv1, hv2, hEqV⟩ := (rawRel_iff C v₁ v₂).1 hv
      let k : ℕ := max ka kb
      have h1 : max u₁.1 v₁.1 ≤ k :=
        max_le (hu1.trans (Nat.le_max_left _ _)) (hv1.trans (Nat.le_max_right _ _))
      have h2 : max u₂.1 v₂.1 ≤ k :=
        max_le (hu2.trans (Nat.le_max_left _ _)) (hv2.trans (Nat.le_max_right _ _))
      apply Quotient.sound
      refine (rawRel_iff C _ _).2 ⟨k, h1, h2, ?_⟩
      simp only [map_mul, ChainData.trans_apply_comp]
      have hU : C.trans (hu1.trans (Nat.le_max_left ka kb)) u₁.2 =
          C.trans (hu2.trans (Nat.le_max_left ka kb)) u₂.2 := by
        rw [← C.trans_apply_comp hu1 (Nat.le_max_left ka kb),
          ← C.trans_apply_comp hu2 (Nat.le_max_left ka kb), hEqU]
      have hV : C.trans (hv1.trans (Nat.le_max_right ka kb)) v₁.2 =
          C.trans (hv2.trans (Nat.le_max_right ka kb)) v₂.2 := by
        rw [← C.trans_apply_comp hv1 (Nat.le_max_right ka kb),
          ← C.trans_apply_comp hv2 (Nat.le_max_right ka kb), hEqV]
      exact congrArg₂ (· * ·) hU hV

private def limNeg : Lim C → Lim C :=
  Quotient.lift (fun u : Raw C => limMk C u.1 (-u.2)) fun u₁ u₂ hu => by
    obtain ⟨k, h1, h2, hEq⟩ := (rawRel_iff C u₁ u₂).1 hu
    exact Quotient.sound ((rawRel_iff C _ _).2 ⟨k, h1, h2, by rw [map_neg, map_neg, hEq]⟩)

private def limLe : Lim C → Lim C → Prop :=
  Quotient.lift₂
    (fun u v : Raw C =>
      C.trans (Nat.le_max_left u.1 v.1) u.2 ≤ C.trans (Nat.le_max_right u.1 v.1) v.2)
    fun u₁ v₁ u₂ v₂ hu hv => propext <| by
      obtain ⟨ka, hu1, hu2, hEqU⟩ := (rawRel_iff C u₁ u₂).1 hu
      obtain ⟨kb, hv1, hv2, hEqV⟩ := (rawRel_iff C v₁ v₂).1 hv
      let k : ℕ := max ka kb
      have h1 : max u₁.1 v₁.1 ≤ k :=
        max_le (hu1.trans (Nat.le_max_left _ _)) (hv1.trans (Nat.le_max_right _ _))
      have h2 : max u₂.1 v₂.1 ≤ k :=
        max_le (hu2.trans (Nat.le_max_left _ _)) (hv2.trans (Nat.le_max_right _ _))
      have hU : C.trans (hu1.trans (Nat.le_max_left ka kb)) u₁.2 =
          C.trans (hu2.trans (Nat.le_max_left ka kb)) u₂.2 := by
        rw [← C.trans_apply_comp hu1 (Nat.le_max_left ka kb),
          ← C.trans_apply_comp hu2 (Nat.le_max_left ka kb), hEqU]
      have hV : C.trans (hv1.trans (Nat.le_max_right ka kb)) v₁.2 =
          C.trans (hv2.trans (Nat.le_max_right ka kb)) v₂.2 := by
        rw [← C.trans_apply_comp hv1 (Nat.le_max_right ka kb),
          ← C.trans_apply_comp hv2 (Nat.le_max_right ka kb), hEqV]
      rw [← (C.trans_strictMono h1).le_iff_le, ← (C.trans_strictMono h2).le_iff_le,
        C.trans_apply_comp, C.trans_apply_comp, C.trans_apply_comp, C.trans_apply_comp, hU, hV]

private theorem limAdd_mk (m : ℕ) (x y : (C.c m).Carrier) :
    limAdd C (limMk C m x) (limMk C m y) = limMk C m (x + y) := by
  change limMk C (max m m) (C.trans _ x + C.trans _ y) = limMk C m (x + y)
  rw [← map_add, limMk_trans]

private theorem limMul_mk (m : ℕ) (x y : (C.c m).Carrier) :
    limMul C (limMk C m x) (limMk C m y) = limMk C m (x * y) := by
  change limMk C (max m m) (C.trans _ x * C.trans _ y) = limMk C m (x * y)
  rw [← map_mul, limMk_trans]

private theorem limNeg_mk (m : ℕ) (x : (C.c m).Carrier) :
    limNeg C (limMk C m x) = limMk C m (-x) := rfl

private theorem limLe_mk (m : ℕ) (x y : (C.c m).Carrier) :
    limLe C (limMk C m x) (limMk C m y) ↔ x ≤ y := by
  change C.trans (Nat.le_max_left m m) x ≤ C.trans (Nat.le_max_right m m) y ↔ x ≤ y
  exact (C.trans_strictMono (Nat.le_max_left m m)).le_iff_le

/-- Common-stage representative lemma for any three elements of `Lim C`. -/
private theorem exists_common3 (a b d : Lim C) :
    ∃ (m : ℕ) (x y z : (C.c m).Carrier),
      a = limMk C m x ∧ b = limMk C m y ∧ d = limMk C m z := by
  refine Quotient.inductionOn₃ a b d fun u v w => ?_
  let m : ℕ := max u.1 (max v.1 w.1)
  have hu : u.1 ≤ m := Nat.le_max_left _ _
  have hv : v.1 ≤ m := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hw : w.1 ≤ m := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  exact ⟨m, C.trans hu u.2, C.trans hv v.2, C.trans hw w.2,
    (limMk_trans C hu u.2).symm, (limMk_trans C hv v.2).symm, (limMk_trans C hw w.2).symm⟩

private instance instZeroLim : Zero (Lim C) := ⟨limMk C 0 0⟩
private instance instOneLim : One (Lim C) := ⟨limMk C 0 1⟩
private instance instAddLim : Add (Lim C) := ⟨limAdd C⟩
private instance instNegLim : Neg (Lim C) := ⟨limNeg C⟩
private instance instMulLim : Mul (Lim C) := ⟨limMul C⟩

private noncomputable instance instCommRingLim : CommRing (Lim C) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b d := by
    obtain ⟨m, x, y, z, rfl, rfl, rfl⟩ := exists_common3 C a b d
    show limAdd C (limAdd C (limMk C m x) (limMk C m y)) (limMk C m z) =
      limAdd C (limMk C m x) (limAdd C (limMk C m y) (limMk C m z))
    simp only [limAdd_mk, add_assoc]
  zero_add a := by
    obtain ⟨m, x, _, _, rfl, -, -⟩ := exists_common3 C a a a
    show limAdd C (limMk C 0 0) (limMk C m x) = limMk C m x
    rw [← limMk_trans C (Nat.zero_le m) 0, map_zero, limAdd_mk, zero_add]
  add_zero a := by
    obtain ⟨m, x, _, _, rfl, -, -⟩ := exists_common3 C a a a
    show limAdd C (limMk C m x) (limMk C 0 0) = limMk C m x
    rw [← limMk_trans C (Nat.zero_le m) 0, map_zero, limAdd_mk, add_zero]
  add_comm a b := by
    obtain ⟨m, x, y, _, rfl, rfl, -⟩ := exists_common3 C a b a
    show limAdd C (limMk C m x) (limMk C m y) = limAdd C (limMk C m y) (limMk C m x)
    simp only [limAdd_mk, add_comm]
  neg_add_cancel a := by
    obtain ⟨m, x, _, _, rfl, -, -⟩ := exists_common3 C a a a
    show limAdd C (limNeg C (limMk C m x)) (limMk C m x) = limMk C 0 0
    rw [limNeg_mk, limAdd_mk, neg_add_cancel, ← map_zero (C.trans (Nat.zero_le m)), limMk_trans]
  mul_assoc a b d := by
    obtain ⟨m, x, y, z, rfl, rfl, rfl⟩ := exists_common3 C a b d
    show limMul C (limMul C (limMk C m x) (limMk C m y)) (limMk C m z) =
      limMul C (limMk C m x) (limMul C (limMk C m y) (limMk C m z))
    simp only [limMul_mk, mul_assoc]
  one_mul a := by
    obtain ⟨m, x, _, _, rfl, -, -⟩ := exists_common3 C a a a
    show limMul C (limMk C 0 1) (limMk C m x) = limMk C m x
    rw [← limMk_trans C (Nat.zero_le m) 1, map_one, limMul_mk, one_mul]
  mul_one a := by
    obtain ⟨m, x, _, _, rfl, -, -⟩ := exists_common3 C a a a
    show limMul C (limMk C m x) (limMk C 0 1) = limMk C m x
    rw [← limMk_trans C (Nat.zero_le m) 1, map_one, limMul_mk, mul_one]
  mul_comm a b := by
    obtain ⟨m, x, y, _, rfl, rfl, -⟩ := exists_common3 C a b a
    show limMul C (limMk C m x) (limMk C m y) = limMul C (limMk C m y) (limMk C m x)
    simp only [limMul_mk, mul_comm]
  left_distrib a b d := by
    obtain ⟨m, x, y, z, rfl, rfl, rfl⟩ := exists_common3 C a b d
    show limMul C (limMk C m x) (limAdd C (limMk C m y) (limMk C m z)) =
      limAdd C (limMul C (limMk C m x) (limMk C m y)) (limMul C (limMk C m x) (limMk C m z))
    simp only [limAdd_mk, limMul_mk, left_distrib]
  right_distrib a b d := by
    obtain ⟨m, x, y, z, rfl, rfl, rfl⟩ := exists_common3 C a b d
    show limMul C (limAdd C (limMk C m x) (limMk C m y)) (limMk C m z) =
      limAdd C (limMul C (limMk C m x) (limMk C m z)) (limMul C (limMk C m y) (limMk C m z))
    simp only [limAdd_mk, limMul_mk, right_distrib]
  zero_mul a := by
    obtain ⟨m, x, _, _, rfl, -, -⟩ := exists_common3 C a a a
    show limMul C (limMk C 0 0) (limMk C m x) = limMk C 0 0
    rw [← limMk_trans C (Nat.zero_le m) 0, map_zero, limMul_mk, zero_mul]
  mul_zero a := by
    obtain ⟨m, x, _, _, rfl, -, -⟩ := exists_common3 C a a a
    show limMul C (limMk C m x) (limMk C 0 0) = limMk C 0 0
    rw [← limMk_trans C (Nat.zero_le m) 0, map_zero, limMul_mk, mul_zero]

private noncomputable instance instLinearOrderLim : LinearOrder (Lim C) where
  le := limLe C
  le_refl a := by
    obtain ⟨m, x, _, _, rfl, -, -⟩ := exists_common3 C a a a
    exact (limLe_mk C m x x).2 le_rfl
  le_trans a b d hab hbd := by
    obtain ⟨m, x, y, z, rfl, rfl, rfl⟩ := exists_common3 C a b d
    exact (limLe_mk C m x z).2 (le_trans ((limLe_mk C m x y).1 hab) ((limLe_mk C m y z).1 hbd))
  le_antisymm a b hab hba := by
    obtain ⟨m, x, y, _, rfl, rfl, -⟩ := exists_common3 C a b a
    exact congrArg (limMk C m) (le_antisymm ((limLe_mk C m x y).1 hab) ((limLe_mk C m y x).1 hba))
  le_total a b := by
    obtain ⟨m, x, y, _, rfl, rfl, -⟩ := exists_common3 C a b a
    rcases le_total x y with h | h
    · exact Or.inl ((limLe_mk C m x y).2 h)
    · exact Or.inr ((limLe_mk C m y x).2 h)
  toDecidableLE := Classical.decRel _

private instance instStrictOrderedLim : IsStrictOrderedRing (Lim C) := by
  have : IsOrderedAddMonoid (Lim C) :=
    { add_le_add_left := fun a b hab d => by
        obtain ⟨m, x, y, z, rfl, rfl, rfl⟩ := exists_common3 C a b d
        show limLe C (limAdd C (limMk C m x) (limMk C m z))
          (limAdd C (limMk C m y) (limMk C m z))
        rw [limAdd_mk, limAdd_mk, limLe_mk]
        exact add_le_add_left ((limLe_mk C m x y).1 hab) z }
  have : ZeroLEOneClass (Lim C) :=
    { zero_le_one := (limLe_mk C 0 0 1).2 zero_le_one }
  have : Nontrivial (Lim C) :=
    ⟨⟨limMk C 0 0, limMk C 0 1, fun h => zero_ne_one (limMk_eq_imp C h)⟩⟩
  refine IsStrictOrderedRing.of_mul_pos fun a b ha hb => ?_
  obtain ⟨m, x, y, _, rfl, rfl, -⟩ := exists_common3 C a b a
  have h0 : (0 : Lim C) = limMk C m 0 := by
    rw [← map_zero (C.trans (Nat.zero_le m))]
    exact (limMk_trans C (Nat.zero_le m) 0).symm
  have hx : 0 < x := by
    rw [h0, lt_iff_le_not_ge] at ha
    exact lt_iff_le_not_ge.2 ⟨(limLe_mk C m 0 x).1 ha.1, fun h => ha.2 ((limLe_mk C m x 0).2 h)⟩
  have hy : 0 < y := by
    rw [h0, lt_iff_le_not_ge] at hb
    exact lt_iff_le_not_ge.2 ⟨(limLe_mk C m 0 y).1 hb.1, fun h => hb.2 ((limLe_mk C m y 0).2 h)⟩
  change (0 : Lim C) < limMul C (limMk C m x) (limMk C m y)
  rw [h0, limMul_mk, lt_iff_le_not_ge]
  have hxy : 0 < x * y := mul_pos hx hy
  exact ⟨(limLe_mk C m 0 (x * y)).2 hxy.le, fun h => hxy.not_ge ((limLe_mk C m (x * y) 0).1 h)⟩

private noncomputable def limHom (m : ℕ) : (C.c m).Carrier →+* Lim C where
  toFun := limMk C m
  map_one' := by
    rw [← map_one (C.trans (Nat.zero_le m))]
    exact limMk_trans C (Nat.zero_le m) 1
  map_mul' x y := (limMul_mk C m x y).symm
  map_zero' := by
    rw [← map_zero (C.trans (Nat.zero_le m))]
    exact limMk_trans C (Nat.zero_le m) 0
  map_add' x y := (limAdd_mk C m x y).symm

private theorem limHom_strictMono (m : ℕ) : StrictMono (limHom C m) := by
  intro x y hxy
  rw [lt_iff_le_not_ge]
  exact ⟨(limLe_mk C m x y).2 hxy.le, fun h => not_lt_of_ge ((limLe_mk C m y x).1 h) hxy⟩

private theorem limHom_comp_trans {a b : ℕ} (h : a ≤ b) :
    (limHom C b).comp (C.trans h) = limHom C a := by
  ext x
  exact limMk_trans C h x

/-- The generic `RingSeq` assembled as the direct limit of `C`. -/
private noncomputable def genericSeq : RingSeq :=
  have hCount : Countable (Lim C) :=
    Function.Surjective.countable (Quotient.mk_surjective (s := rawSetoid C))
  let sub : ℕ → Subring (Lim C) := fun i =>
    Subring.map (limHom C i) ((C.c i).subring ⟨i, Nat.lt_succ_of_le (C.len_ge i)⟩)
  have hsubEq : ∀ (m i : ℕ) (hi : i < (C.c m).len + 1),
      Subring.map (limHom C m) ((C.c m).subring ⟨i, hi⟩) = sub i := fun m i hi => by
    let k : ℕ := max m i
    have hm : m ≤ k := Nat.le_max_left m i
    have hik : i ≤ k := Nat.le_max_right m i
    have hL : Subring.map (limHom C m) ((C.c m).subring ⟨i, hi⟩) =
        Subring.map (limHom C k)
          ((C.c k).subring ⟨i,
            Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ hi) (C.len_mono hm))⟩) := by
      rw [← limHom_comp_trans C hm, ← Subring.map_map, C.trans_map_subring hm]
    have hR : sub i =
        Subring.map (limHom C k)
          ((C.c k).subring ⟨i,
            Nat.lt_succ_of_le (Nat.le_trans (C.len_ge i) (C.len_mono hik))⟩) := by
      dsimp only [sub]
      rw [← limHom_comp_trans C hik, ← Subring.map_map, C.trans_map_subring hik]
    exact hL.trans hR.symm
  { Carrier := Lim C
    instCountable := hCount
    subring := sub
    mono := fun i j hij => by
      have hi : i < (C.c j).len + 1 := Nat.lt_succ_of_le (Nat.le_trans hij (C.len_ge j))
      have hj : j < (C.c j).len + 1 := Nat.lt_succ_of_le (C.len_ge j)
      rw [← hsubEq j i hi, ← hsubEq j j hj]
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, (C.c j).mono (show (⟨i, hi⟩ : Fin _) ≤ ⟨j, hj⟩ from hij) hy, rfl⟩
    zero_eq_bot := by
      dsimp only [sub]
      have h0 : (⟨0, Nat.lt_succ_of_le (C.len_ge 0)⟩ : Fin ((C.c 0).len + 1)) = 0 := rfl
      rw [h0, (C.c 0).zero_eq_bot, Subring.map_bot]
    exhaustive := fun a => by
      refine Quotient.inductionOn a fun u => ?_
      refine ⟨(C.c u.1).len, ?_⟩
      rw [← hsubEq u.1 (C.c u.1).len (Nat.lt_succ_self _)]
      refine ⟨u.2, ?_, rfl⟩
      have hlast : (⟨(C.c u.1).len, Nat.lt_succ_self _⟩ : Fin ((C.c u.1).len + 1)) =
          Fin.last (C.c u.1).len := rfl
      rw [hlast, (C.c u.1).last_eq_top]
      trivial }

private theorem genericSeq_extends (m : ℕ) : (genericSeq C).ExtendsCond (C.c m) := by
  refine ⟨limHom C m, limHom_strictMono C m, fun i => ?_⟩
  let k : ℕ := max m i.1
  have hm : m ≤ k := Nat.le_max_left m i.1
  have hik : i.1 ≤ k := Nat.le_max_right m i.1
  have hL : Subring.map (limHom C m) ((C.c m).subring i) =
      Subring.map (limHom C k)
        ((C.c k).subring ⟨i.1,
          Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2) (C.len_mono hm))⟩) := by
    rw [← limHom_comp_trans C hm, ← Subring.map_map, C.trans_map_subring hm]
  have hR : (genericSeq C).subring i.1 =
      Subring.map (limHom C k)
        ((C.c k).subring ⟨i.1,
          Nat.lt_succ_of_le (Nat.le_trans (C.len_ge i.1) (C.len_mono hik))⟩) := by
    change Subring.map (limHom C i.1) ((C.c i.1).subring ⟨i.1, _⟩) = _
    rw [← limHom_comp_trans C hik, ← Subring.map_map, C.trans_map_subring hik]
  exact hL.trans hR.symm

end DirectLimit

/-- `pellSentence°` is not generically true. -/
private theorem not_genericallyTrue_pellSentence :
    ¬ IsGenericallyTrue pellSentence.PerturbedHolds := by
  rintro ⟨D, hD, hGen⟩
  let C : ChainData D := buildChain D hD
  have hMeets : ∀ m : ℕ, ∃ q ∈ D m, (genericSeq C).ExtendsCond q :=
    fun m => ⟨C.c m, C.mem m, genericSeq_extends C m⟩
  exact not_perturbedHolds_pellSentence (genericSeq C) (hGen (genericSeq C) hMeets)

end OMA.P_mo_405692

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405692.main) := fun h =>
  OMA.P_mo_405692.not_genericallyTrue_pellSentence
    (h OMA.P_mo_405692.pellSentence OMA.P_mo_405692.pellSentence_holdsInNat)
