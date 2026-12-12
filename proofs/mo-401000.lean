import OMAStatements.S_mo_401000

open Matrix OMA.S_mo_401000
open scoped BigOperators ComplexOrder MatrixOrder

namespace KrausNullspace

private lemma qg {r d e : Type*} [Fintype r] [Fintype d] [Fintype e]
    (X : r → Matrix d e ℂ) : (∑ k, (X k)ᴴ * X k) = 0 ↔ ∀ k, X k = 0 := by
  let Y : Matrix (r × d) e ℂ := fun p j => X p.1 p.2 j
  have hY : Yᴴ * Y = ∑ k, (X k)ᴴ * X k := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Fintype.sum_prod_type]
    rfl
  rw [← hY, conjTranspose_mul_self_eq_zero]
  constructor
  · intro h k
    ext i j
    exact congrArg (fun M : Matrix (r × d) e ℂ => M (k, i) j) h
  · intro h
    ext ⟨k, i⟩ j
    simp [Y, h]

private lemma q7 (n m r : ℕ) (K : Fin r → Matrix (Fin n) (Fin m) ℂ)
    (A : Square n) : krausMap K (Aᴴ * A) = 0 ↔ ∀ k, A * K k = 0 := by
  simpa only [krausMap, conjTranspose_mul, Matrix.mul_assoc] using qg (fun k => A * K k)

private lemma q1 :
    (0 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 0 ∧ (0 : Fin 3) ≠ 2 ∧
      (2 : Fin 3) ≠ 0 ∧ (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 1 := by
  decide

private lemma qf : krausMap twoKraus (1 : Square 3) = 1 := by
  simp only [krausMap, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three, q1, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, twoKraus, Complex.star_def, Complex.conj_ofNat]

private lemma q2 (A : Square 3) (h : krausMap twoKraus (Aᴴ * A) = 0) :
    A = 0 := by
  have hh := (q7 3 2 2 twoKraus A).mp h
  ext i j
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℂ => M i 0) (hh 0)
  have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℂ => M i 1) (hh 0)
  have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℂ => M i 1) (hh 1)
  norm_num [Matrix.mul_apply, Fin.sum_univ_three, q1, twoKraus] at h0 h1 h2
  fin_cases j
  · exact h0
  · change A i 1 = 0
    exact h1
  · change A i 2 = 0
    simpa [h0] using h2

private def q0 : Square 3 :=
  fun i j => if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

private lemma qc : q0 ≠ 0 := by
  intro h
  have he := congrArg (fun M : Square 3 => M 1 2) h
  norm_num [q0] at he

private lemma q3 : q0.IsHermitian := by
  show q0ᴴ = q0
  ext i j
  by_cases h : (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 1)
  · have hs : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by tauto
    simp [Matrix.conjTranspose_apply, q0, h, hs]
  · have hs : ¬((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) := by tauto
    simp [Matrix.conjTranspose_apply, q0, h, hs]

private lemma qd : krausMap twoKraus q0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [krausMap, Fin.sum_univ_two, Fin.sum_univ_three, q1, Matrix.mul_apply,
      Matrix.conjTranspose_apply, twoKraus, q0, Complex.star_def, Complex.conj_ofNat]

private lemma q6 : krausMap twoKraus (q0 * q0) ≠ 0 := by
  intro h
  apply qc (q2 q0 ?_)
  simpa only [q3.eq] using h

private lemma qh (i j : Fin 3) (a b : Fin 2) :
    exampleChoi (i, a) (j, b) = krausMap twoKraus (Matrix.single i j 1) a b := by
  rw [exampleChoi, Matrix.mul_apply, krausMap, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [krausColumns, Matrix.conjTranspose_apply, star_star]
  change star (twoKraus k i a) * twoKraus k j b =
    ((twoKraus k)ᴴ * Matrix.single i j (1 : ℂ) * twoKraus k) a b
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  symm
  trans ∑ l : Fin 3, if l = i then star (twoKraus k l a) * twoKraus k j b else 0
  · apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l = i
    · subst l
      simp [Matrix.single_mul_apply_same, Matrix.conjTranspose_apply]
    · rw [Matrix.single_mul_apply_of_ne (1 : ℂ) i j l b hl (twoKraus k), mul_zero, if_neg hl]
  · simp

private noncomputable def q4 : Matrix (Fin 2) (Fin 3 × Fin 2) ℂ :=
  fun k p =>
    if k = 0 then if p = (0, 0) then 1 else 0
    else if p = (2, 1) then 3 / 2 else 0

private lemma q9 : q4 * krausColumns = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [q4, krausColumns, twoKraus, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, q1, Complex.star_def, Complex.conj_ofNat]

private lemma q5 (H : Square 2) (a b : Fin 2) :
    marginal (krausColumns * H * krausColumnsᴴ) a b =
      if a = 0 then
        if b = 0 then H 0 0 else (2 / 3) * H 0 1
      else
        if b = 0 then (2 / 3) * H 1 0 else (1 / 9) * H 0 0 + (8 / 9) * H 1 1 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [marginal, krausColumns, twoKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, q1, Complex.star_def, Complex.conj_ofNat] <;> ring

private lemma qa : marginal (krausColumns * (1 : Square 2) * krausColumnsᴴ) = 1 := by
  ext a b
  rw [q5]
  fin_cases a <;> fin_cases b <;> norm_num [Matrix.one_apply]

private lemma qb (H : Square 2)
    (h : marginal (krausColumns * H * krausColumnsᴴ) = 1) : H = 1 := by
  have h00 := congrArg (fun M : Square 2 => M 0 0) h
  have h01 := congrArg (fun M : Square 2 => M 0 1) h
  have h10 := congrArg (fun M : Square 2 => M 1 0) h
  have h11 := congrArg (fun M : Square 2 => M 1 1) h
  norm_num [q5, Matrix.one_apply] at h00 h01 h10 h11
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [Matrix.one_apply]
  · exact h00
  · exact h01
  · exact h10
  · linear_combination 9 / 8 * h11 - 1 / 8 * h00

private lemma q8 (D E : Choi) (hD : D.PosSemidef) (hE : E.PosSemidef)
    (hsum : D + E = exampleChoi + exampleChoi) :
    D = krausColumns * (q4 * D * q4ᴴ) * krausColumnsᴴ := by
  let P : Choi := krausColumns * q4
  let B : Choi := 1 - P
  have hBQ : B * krausColumns = 0 := by
    simp [B, P, Matrix.sub_mul, Matrix.mul_assoc, q9]
  have hBC : B * exampleChoi = 0 := by
    rw [exampleChoi, ← Matrix.mul_assoc, hBQ, Matrix.zero_mul]
  have htotal : (B * D * Bᴴ) + (B * E * Bᴴ) = 0 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hsum, Matrix.mul_add, hBC, add_zero, Matrix.zero_mul]
  have hBDpos := (hD.mul_mul_conjTranspose_same B).nonneg
  have hBEpos := (hE.mul_mul_conjTranspose_same B).nonneg
  have hBDB : B * D * Bᴴ = 0 := by
    refine le_antisymm ?_ hBDpos
    calc B * D * Bᴴ ≤ B * D * Bᴴ + B * E * Bᴴ := le_add_of_nonneg_right hBEpos
      _ = 0 := htotal
  have hBD : B * D = 0 := by
    obtain ⟨G, hG⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
    rw [star_eq_conjTranspose] at hG
    rw [hG] at hBDB ⊢
    have hgram : (G * Bᴴ)ᴴ * (G * Bᴴ) = 0 := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hBDB
    have hGB := conjTranspose_mul_self_eq_zero.mp hgram
    have hz : B * Gᴴ = 0 := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
        congrArg Matrix.conjTranspose hGB
    rw [← Matrix.mul_assoc, hz, Matrix.zero_mul]
  have hPD : P * D = D := by
    have he : D - P * D = 0 := by simpa [B, Matrix.sub_mul] using hBD
    exact (sub_eq_zero.mp he).symm
  have hDP : D * Pᴴ = D := by
    simpa only [conjTranspose_mul, hD.isHermitian.eq] using congrArg Matrix.conjTranspose hPD
  calc
    D = (P * D) * Pᴴ := by rw [hPD, hDP]
    _ = krausColumns * (q4 * D * q4ᴴ) * krausColumnsᴴ := by
      simp only [P, conjTranspose_mul, Matrix.mul_assoc]

private lemma qe (D E : Choi) (hD : D.PosSemidef) (hE : E.PosSemidef)
    (hmD : marginal D = 1) (hmE : marginal E = 1) (h : D + E = exampleChoi + exampleChoi) :
    D = exampleChoi ∧ E = exampleChoi := by
  have one_side (X Y : Choi) (hX : X.PosSemidef) (hY : Y.PosSemidef)
      (hmX : marginal X = 1) (hXY : X + Y = exampleChoi + exampleChoi) : X = exampleChoi := by
    have hshape := q8 X Y hX hY hXY
    have hsmall := qb (q4 * X * q4ᴴ) (hshape ▸ hmX)
    rw [hsmall, Matrix.mul_one] at hshape
    exact hshape
  exact ⟨one_side D E hD hE hmD h, one_side E D hE hD hmE (by simpa only [add_comm E D] using h)⟩

end KrausNullspace

open KrausNullspace in
theorem OMA.solution : type_of% @OMA.S_mo_401000.main := by
  refine ⟨q7, qf, q2,
    ⟨q0, qc, q3, qd, q6⟩,
    qh, posSemidef_self_mul_conjTranspose krausColumns, ?_, qe⟩
  simpa only [exampleChoi, Matrix.mul_one] using qa
