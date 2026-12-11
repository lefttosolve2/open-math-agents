import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2_H2_R1
import Mathlib

/-! Reduce near-full weighing matrices of even quarter-order to skew conference
seeds at the odd part. The two Paley orders are handled by finite fields, and
the remaining seeds are obtained by bordering balanced skew sign matrices. -/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2_H2_R1_H1_R1

open Matrix WeighingMatrix

private theorem conference_of_core {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℤ) (diag : ∀ i, T i i = 0)
    (signs : ∀ i j, i ≠ j → T i j = -1 ∨ T i j = 1)
    (skew : ∀ i j, T j i = -T i j)
    (balanced : ∀ i, ∑ j, T i j = 0)
    (gram : ∀ i j, ∑ k, T i k * T j k = if i = j then (Fintype.card ι : ℤ) - 1 else -1) :
    ∃ A : Matrix (Fin (Fintype.card ι + 1)) (Fin (Fintype.card ι + 1)) ℤ,
      IsWeighingMatrix (Fintype.card ι) A ∧ A.transpose = -A := by
  let A : Matrix (Option ι) (Option ι) ℤ
    | none, none => 0
    | none, some _ => 1
    | some _, none => -1
    | some i, some j => T i j
  have entries (i j : Option ι) : A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := by
    rcases i with _ | i <;> rcases j with _ | j <;> simp only [A]
    · simp
    · simp
    · simp
    · by_cases hij : i = j
      · subst j
        exact Or.inr (Or.inl (diag i))
      · rcases signs i j hij with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  have hskew : A.transpose = -A := by
    ext i j
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · rfl
    · rfl
    · exact skew i j
  have hgram : A * A.transpose = (Fintype.card ι : ℤ) • 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [Matrix.transpose_apply]
    rcases i with _ | i <;> rcases j with _ | j
    · simp [A]
    · simp [A, balanced]
    · simp [A, balanced]
    · change (-1 : ℤ) * (-1) + (∑ k, T i k * T j k) = _
      rw [gram]
      by_cases hij : i = j <;> simp [hij]
  let e : Fin (Fintype.card ι + 1) ≃ Option ι :=
    (finCongr (Fintype.card_option (α := ι)).symm).trans (Fintype.equivFin (Option ι)).symm
  refine ⟨A.submatrix e e, ⟨fun i j => entries (e i) (e j), ?_⟩, ?_⟩
  · change A.submatrix e e * A.transpose.submatrix e e = _
    rw [Matrix.submatrix_mul_equiv, hgram]
    change (Fintype.card ι : ℤ) • (1 : Matrix (Option ι) (Option ι) ℤ).submatrix e e = _
    rw [Matrix.submatrix_one_equiv]
  · change A.transpose.submatrix e e = _
    rw [hskew]
    rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/reductions/WeighingMatrix.weighing_matrix_conjecture.R2.lean#L343-L364 (via LTS Wiki)
private theorem paley_correlation {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ x : F, quadraticChar F (x-a) * quadraticChar F (x-b) = -1 := by
  let χ := quadraticChar F
  have hdiff : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  let e := (Equiv.mulLeft₀ (b-a) hdiff).trans (Equiv.addLeft a)
  have he (t : F) : e t = a + (b-a)*t := rfl
  have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by
    simpa only [← pow_two] using MulChar.isQuadratic_iff_sq_eq_one.mp (quadraticChar_isQuadratic F))
  have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one hchar)
  change jacobiSum χ χ⁻¹ = -χ (-1) at hJ
  rw [hinv] at hJ
  have hterm (t : F) : χ (e t-a) * χ (e t-b) = χ (-1) * (χ t * χ (1-t)) := by
    rw [he,show a+(b-a)*t-a = (b-a)*t by ring,
      show a+(b-a)*t-b = (b-a)*(-1)*(1-t) by ring, map_mul, map_mul, map_mul]
    have hs : χ (b-a)^2 = 1 := quadraticChar_sq_one hdiff
    calc
      _ = χ (b-a)^2 * (χ (-1) * (χ t * χ (1-t))) := by ring
      _ = _ := by rw [hs,one_mul]
  calc
    _ = ∑ t, χ (e t-a) * χ (e t-b) := (e.sum_comp (fun x => χ (x-a) * χ (x-b))).symm
    _ = χ (-1)*jacobiSum χ χ := by simp only [hterm, jacobiSum, Finset.mul_sum]
    _ = -1 := by rw [hJ,mul_neg, ← pow_two, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]

private theorem paley_skew {v : ℕ} (primePower : IsPrimePow v) (residue : v % 4 = 3) :
    ∃ A : Matrix (Fin (v + 1)) (Fin (v + 1)) ℤ,
      IsWeighingMatrix v A ∧ A.transpose = -A := by
  classical
  obtain ⟨p, k, hp, hk, hv⟩ := (isPrimePow_nat_iff v).mp primePower
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = v := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega), hv]
  have hchar : ringChar F ≠ 2 := by
    intro h
    have even := FiniteField.even_card_of_char_two h
    rw [hcard] at even
    omega
  have hminus : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hchar, ZMod.χ₄_nat_eq_if_mod_four, hcard]
    have odd : v % 2 ≠ 0 := by omega
    simp [odd, residue]
  rw [← hcard]
  apply conference_of_core (ι := F) (fun i j => quadraticChar F (j - i))
  · intro i
    simp
  · intro i j hij
    rcases quadraticChar_isQuadratic F (j-i) with h | h | h
    · exact False.elim (hij ((sub_eq_zero.mp (quadraticChar_eq_zero_iff.mp h)).symm))
    · exact Or.inr h
    · exact Or.inl h
  · intro i j
    rw [show i-j = (-1 : F)*(j-i) by ring, map_mul, hminus, neg_one_mul]
  · intro i
    calc
      _ = ∑ x : F, quadraticChar F x := (Equiv.subRight i).sum_comp (quadraticChar F)
      _ = 0 := quadraticChar_sum_zero hchar
  · intro i j
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      calc
        _ = ∑ k : F, (1 - if k = i then (1 : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hki : k = i
          · simp [hki]
          · simpa [hki, ← pow_two] using quadraticChar_sq_one (sub_ne_zero.mpr hki)
        _ = _ := by simp [Finset.sum_sub_distrib]
    · rw [if_neg hij]
      exact paley_correlation hchar hij

private theorem lift_conference {n : ℕ} (positive : 0 < n)
    (seed : ∃ A : Matrix (Fin n) (Fin n) ℤ, IsWeighingMatrix (n - 1) A ∧ A.transpose = -A)
    (s : ℕ) : ∃ A : Matrix (Fin (2 ^ s * n)) (Fin (2 ^ s * n)) ℤ,
      IsWeighingMatrix (2 ^ s * n - 1) A ∧ A.transpose = -A := by
  induction s with
  | zero => rw [pow_zero, one_mul]; exact seed
  | succ s ih =>
    have hn : 0 < 2 ^ s * n := Nat.mul_pos (pow_pos (by decide) _) positive
    have order : 2 ^ (s + 1) * n = 2 ^ s * n + 2 ^ s * n := by rw [pow_succ]; ring
    rw [order, show 2 ^ s * n + 2 ^ s * n - 1 = (2 ^ s * n - 1) + (2 ^ s * n - 1) + 1 by omega]
    exact OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2.oddLift ih

private theorem paley_seed {n : ℕ} (positive : 0 < n) (hp : IsPrimePow (4 * n - 1)) :
    ∃ A : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ,
      IsWeighingMatrix (4 * n - 1) A ∧ A.transpose = -A := by
  have order : 4 * n - 1 + 1 = 4 * n := by omega
  have result := paley_skew hp (by omega)
  rw [order] at result
  exact result

/-- For the first residue class of the odd part, a balanced sign core of order `8*q-1`
with the indicated Gram matrix borders to a skew conference matrix of order `8*q`. -/
def H1 : Prop :=
  ∀ q : ℕ, q % 4 = 1 → ¬ IsPrimePow (4 * q - 1) → ¬ IsPrimePow (8 * q - 1) →
    (¬ ∃ A : Matrix (Fin (4 * q)) (Fin (4 * q)) ℤ,
      IsWeighingMatrix (4 * q - 1) A ∧ A.transpose = -A) →
    ∃ T : Matrix (Fin (8 * q - 1)) (Fin (8 * q - 1)) ℤ,
      (∀ i, T i i = 0) ∧ (∀ i j, i ≠ j → T i j = -1 ∨ T i j = 1) ∧
      (∀ i j, T j i = -T i j) ∧ (∀ i, ∑ j, T i j = 0) ∧
      (∀ i j, ∑ k, T i k * T j k = if i = j then ((8 * q - 1 : ℕ) : ℤ) - 1 else -1)

/-- The second residue class has the same normalized core, with both Paley orders excluded. -/
def H2 : Prop :=
  ∀ q : ℕ, q % 4 = 3 → ¬ IsPrimePow (4 * q - 1) → ¬ IsPrimePow (8 * q - 1) →
    (¬ ∃ A : Matrix (Fin (4 * q)) (Fin (4 * q)) ℤ,
      IsWeighingMatrix (4 * q - 1) A ∧ A.transpose = -A) →
    ∃ T : Matrix (Fin (8 * q - 1)) (Fin (8 * q - 1)) ℤ,
      (∀ i, T i i = 0) ∧ (∀ i j, i ≠ j → T i j = -1 ∨ T i j = 1) ∧
      (∀ i j, T j i = -T i j) ∧ (∀ i, ∑ j, T i j = 0) ∧
      (∀ i j, ∑ k, T i k * T j k = if i = j then ((8 * q - 1 : ℕ) : ℤ) - 1 else -1)

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 m w hm parity hw _ _ noHalf
  obtain ⟨s, q, hq, hfactor⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
  have hqodd := Nat.odd_iff.mp hq
  have hqpos : 0 < q := by omega
  cases s with
  | zero => simp only [pow_zero, one_mul] at hfactor; omega
  | succ s =>
    have half : 2 * m = 2 ^ s * (4 * q) := by rw [hfactor, pow_succ]; ring
    have full : 4 * m = 2 ^ s * (8 * q) := by rw [hfactor, pow_succ]; ring
    have noSeed : ¬ ∃ A : Matrix (Fin (4 * q)) (Fin (4 * q)) ℤ,
        IsWeighingMatrix (4 * q - 1) A ∧ A.transpose = -A := by
      intro seed
      have lifted := lift_conference (n := 4 * q) (by omega) seed s
      rw [← half, show 2 * m - 1 = w / 2 by omega] at lifted
      exact noHalf lifted
    have noPaley : ¬ IsPrimePow (4 * q - 1) := fun hp => noSeed (paley_seed hqpos hp)
    have seed : ∃ A : Matrix (Fin (8 * q)) (Fin (8 * q)) ℤ,
        IsWeighingMatrix (8 * q - 1) A ∧ A.transpose = -A := by
      by_cases hp : IsPrimePow (8 * q - 1)
      · have order : 8 * q - 1 + 1 = 8 * q := by omega
        have result := paley_skew hp (by omega)
        rw [order] at result
        exact result
      · have core := if h : q % 4 = 1 then h1 q h noPaley hp noSeed
          else h2 q (by omega) noPaley hp noSeed
        obtain ⟨T, diag, signs, skew, balanced, gram⟩ := core
        have order : 8 * q - 1 + 1 = 8 * q := by omega
        have result := conference_of_core T diag signs skew balanced
          (by simpa only [Fintype.card_fin] using gram)
        rw [Fintype.card_fin, order] at result
        exact result
    have lifted := lift_conference (n := 8 * q) (by omega) seed s
    rw [← full, show 4 * m - 1 = w by omega] at lifted
    obtain ⟨B, hB, _⟩ := lifted
    exact ⟨B, hB⟩

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2_H2_R1_H1_R1
