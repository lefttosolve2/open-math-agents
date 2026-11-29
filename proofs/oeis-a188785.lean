import OMAStatements.S_oeis_a188785
import Mathlib

/-!
# Proof of OEIS A188785 (Colin Barker's conjectures)

We prove that the number `a n` of 2-step self-avoiding walks on the `n × n × n × n` 4-cube
satisfies `a n = 8 * n ^ 3 * (n - 1)` for all `n : ℕ`, i.e., `(a n : ℤ) = 8 * n ^ 4 - 8 * n ^ 3`.
From this closed form, both the 5th-order linear recurrence for `n > 5` and the rational
generating function identity over `ℚ[[X]]` follow directly by polynomial arithmetic.
-/

namespace OMA.P_oeis_a188785

open OMA.S_oeis_a188785

private abbrev Cell (n : ℕ) := Fin n × Fin n × Fin n × Fin n

private abbrev Adj1 (n : ℕ) := {p : Fin n × Fin n // ((p.1 : ℤ) - p.2).natAbs = 1}

private def adj1Equiv (n : ℕ) : Adj1 n ≃ Bool × Fin (n - 1) where
  toFun p :=
    if h : (p.1.1 : ℕ) < p.1.2 then
      (true, ⟨p.1.1, by have := p.2; have := p.1.2.2; omega⟩)
    else
      (false, ⟨p.1.2, by have := p.2; have := p.1.1.2; omega⟩)
  invFun q :=
    if q.1 then
      ⟨(⟨q.2.1, by have := q.2.2; omega⟩, ⟨q.2.1 + 1, by have := q.2.2; omega⟩), by
        dsimp only; omega⟩
    else
      ⟨(⟨q.2.1 + 1, by have := q.2.2; omega⟩, ⟨q.2.1, by have := q.2.2; omega⟩), by
        dsimp only; omega⟩
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, h⟩
    dsimp only at h ⊢
    by_cases hlt : (x : ℕ) < y
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      apply Subtype.ext
      ext
      · rfl
      · dsimp only; omega
    · simp only [hlt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      apply Subtype.ext
      ext
      · dsimp only; omega
      · rfl
  right_inv q := by
    rcases q with ⟨b, i⟩
    cases b <;> simp

private lemma card_adj1 (n : ℕ) : Fintype.card (Adj1 n) = 2 * (n - 1) := by
  rw [Fintype.card_congr (adj1Equiv n), Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

private def walkEquivAdj (n : ℕ) :
    {w : Fin 2 → Cell n // IsWalk w} ≃ {pq : Cell n × Cell n // Adj pq.1 pq.2} where
  toFun w := ⟨(w.1 0, w.1 1), w.2.2⟩
  invFun pq :=
    ⟨Fin.cons pq.1.1 (Fin.cons pq.1.2 finZeroElim), by
      refine ⟨?_, by simpa using pq.2⟩
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        have h : pq.1.1 = pq.1.2 := by simpa using hij
        have hadj := pq.2
        rw [h] at hadj
        simp [Adj] at hadj
      · exfalso
        have h : pq.1.2 = pq.1.1 := by simpa using hij
        have hadj := pq.2
        rw [h] at hadj
        simp [Adj] at hadj
      · rfl⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv pq := by
    apply Subtype.ext
    rfl

private def adjEquiv (n : ℕ) :
    {pq : Cell n × Cell n // Adj pq.1 pq.2} ≃ Fin 4 × (Fin n × Fin n × Fin n) × Adj1 n where
  toFun pq :=
    let p := pq.1.1
    let q := pq.1.2
    if h1 : ((p.1 : ℤ) - q.1).natAbs = 1 then
      (0, (p.2.1, p.2.2.1, p.2.2.2), ⟨(p.1, q.1), h1⟩)
    else if h2 : ((p.2.1 : ℤ) - q.2.1).natAbs = 1 then
      (1, (p.1, p.2.2.1, p.2.2.2), ⟨(p.2.1, q.2.1), h2⟩)
    else if h3 : ((p.2.2.1 : ℤ) - q.2.2.1).natAbs = 1 then
      (2, (p.1, p.2.1, p.2.2.2), ⟨(p.2.2.1, q.2.2.1), h3⟩)
    else
      (3, (p.1, p.2.1, p.2.2.1), ⟨(p.2.2.2, q.2.2.2), by
        have h := pq.2
        unfold Adj at h
        dsimp only [p, q] at h h1 h2 h3 ⊢
        omega⟩)
  invFun x :=
    let c := x.2.1
    let d := x.2.2
    match x.1 with
    | 0 => ⟨((d.1.1, c.1, c.2.1, c.2.2), (d.1.2, c.1, c.2.1, c.2.2)), by simp [Adj, d.2]⟩
    | 1 => ⟨((c.1, d.1.1, c.2.1, c.2.2), (c.1, d.1.2, c.2.1, c.2.2)), by simp [Adj, d.2]⟩
    | 2 => ⟨((c.1, c.2.1, d.1.1, c.2.2), (c.1, c.2.1, d.1.2, c.2.2)), by simp [Adj, d.2]⟩
    | 3 => ⟨((c.1, c.2.1, c.2.2, d.1.1), (c.1, c.2.1, c.2.2, d.1.2)), by simp [Adj, d.2]⟩
  left_inv pq := by
    rcases pq with ⟨⟨⟨p1, p2, p3, p4⟩, ⟨q1, q2, q3, q4⟩⟩, hadj⟩
    unfold Adj at hadj
    dsimp only at hadj ⊢
    by_cases h1 : ((p1 : ℤ) - q1).natAbs = 1
    · simp only [h1, ↓reduceDIte]
      apply Subtype.ext
      have h2 : p2 = q2 := Fin.ext (by omega)
      have h3 : p3 = q3 := Fin.ext (by omega)
      have h4 : p4 = q4 := Fin.ext (by omega)
      subst h2; subst h3; subst h4; rfl
    · by_cases h2 : ((p2 : ℤ) - q2).natAbs = 1
      · simp only [h1, h2, ↓reduceDIte]
        apply Subtype.ext
        have h1' : p1 = q1 := Fin.ext (by omega)
        have h3 : p3 = q3 := Fin.ext (by omega)
        have h4 : p4 = q4 := Fin.ext (by omega)
        subst h1'; subst h3; subst h4; rfl
      · by_cases h3 : ((p3 : ℤ) - q3).natAbs = 1
        · simp only [h1, h2, h3, ↓reduceDIte]
          apply Subtype.ext
          have h1' : p1 = q1 := Fin.ext (by omega)
          have h2' : p2 = q2 := Fin.ext (by omega)
          have h4 : p4 = q4 := Fin.ext (by omega)
          subst h1'; subst h2'; subst h4; rfl
        · simp only [h1, h2, h3, ↓reduceDIte]
          apply Subtype.ext
          have h1' : p1 = q1 := Fin.ext (by omega)
          have h2' : p2 = q2 := Fin.ext (by omega)
          have h3' : p3 = q3 := Fin.ext (by omega)
          subst h1'; subst h2'; subst h3'; rfl
  right_inv x := by
    rcases x with ⟨k, ⟨c1, c2, c3⟩, ⟨⟨u, v⟩, huv⟩⟩
    fin_cases k <;> simp [huv]

private lemma a_eq (n : ℕ) : a n = 8 * n ^ 3 * (n - 1) := by
  classical
  unfold a
  rw [Fintype.card_congr ((walkEquivAdj n).trans (adjEquiv n))]
  simp only [Fintype.card_prod, Fintype.card_fin, card_adj1]
  ring

private lemma a_int (n : ℕ) : (a n : ℤ) = 8 * (n : ℤ) ^ 4 - 8 * (n : ℤ) ^ 3 := by
  rw [a_eq]
  cases n with
  | zero => simp
  | succ m => push_cast; ring

private lemma a_rat (n : ℕ) : (if n = 0 then (0 : ℚ) else (a n : ℚ)) =
    8 * (n : ℚ) ^ 4 - 8 * (n : ℚ) ^ 3 := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h := a_int (m + 1)
    exact_mod_cast h

private lemma recurrence (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  simp only [a_int]
  have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have h3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have h4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
  have h5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
  rw [h1, h2, h3, h4, h5]
  ring

open PowerSeries in
private lemma gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
      16 * X ^ 2 * (4 + 7 * X + X ^ 2) := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have hF : ∀ k, PowerSeries.coeff k F = 8 * (k : ℚ) ^ 4 - 8 * (k : ℚ) ^ 3 := fun k => by
    simp [F, a_rat]
  have h1 : F * (1 - X) ^ 5 =
      F - 5 • (F * X ^ 1) + 10 • (F * X ^ 2) - 10 • (F * X ^ 3) + 5 • (F * X ^ 4) -
        F * X ^ 5 := by
    have : (1 - X : PowerSeries ℚ) ^ 5 =
        1 - 5 • X ^ 1 + 10 • X ^ 2 - 10 • X ^ 3 + 5 • X ^ 4 - X ^ 5 := by
      simp [nsmul_eq_mul]
      ring
    rw [this]
    simp [nsmul_eq_mul]
    ring
  have h2 : (16 * X ^ 2 * (4 + 7 * X + X ^ 2) : PowerSeries ℚ) =
      64 • X ^ 2 + 112 • X ^ 3 + 16 • X ^ 4 := by
    simp [nsmul_eq_mul]
    ring
  rw [h1, h2]
  ext k
  simp only [map_sub, map_add, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, hF]
  rcases k with _ | _ | _ | _ | _ | m
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simp only [↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
      show ¬(m + 5 = 2) by omega, show ¬(m + 5 = 3) by omega, show ¬(m + 5 = 4) by omega,
      show 1 ≤ m + 5 by omega, show 2 ≤ m + 5 by omega, show 3 ≤ m + 5 by omega,
      show 4 ≤ m + 5 by omega, show 5 ≤ m + 5 by omega, nsmul_eq_mul]
    push_cast
    ring

end OMA.P_oeis_a188785

theorem OMA.solution : type_of% @OMA.S_oeis_a188785.main :=
  ⟨OMA.P_oeis_a188785.gf, OMA.P_oeis_a188785.recurrence⟩
