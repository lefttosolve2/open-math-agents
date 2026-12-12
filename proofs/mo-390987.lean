import OMAStatements.S_mo_390987
import Mathlib
-- Credit: @pankajarm

namespace OMA.X177w2b
open OMA.S_mo_390987

theorem part4 : Part4 := by
  intro A x1 x2 hne htr hdet
  obtain ⟨a11, a12, a21, a22⟩ := A
  simp only [mat2Det] at hdet htr
  have ha22 : a22 = x1 + x2 - a11 := by linarith
  subst ha22
  have hsub : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  refine ⟨fun h1 => ⟨?_, ?_⟩, fun h2 => ⟨?_, ?_⟩, ?_⟩
  · have : mat2Det (sec1 ⟨a11, a12, a21, x1 + x2 - a11⟩ x1 x2) = (a11 - x2) * (x2 - x1) := by
      simp only [mat2Det, sec1]; first | linear_combination hdet | linear_combination -hdet
    rw [this]; exact mul_ne_zero (sub_ne_zero.mpr h1) hsub
  · simp only [mat2Mul, sec1, mat2Diag, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linear_combination hdet | linear_combination -hdet | linear_combination (0:ℚ) * hdet
  · have : mat2Det (sec2 ⟨a11, a12, a21, x1 + x2 - a11⟩ x1 x2) = (a11 - x1) * (x2 - x1) := by
      simp only [mat2Det, sec2]; first | linear_combination hdet | linear_combination -hdet
    rw [this]; exact mul_ne_zero (sub_ne_zero.mpr h2) hsub
  · simp only [mat2Mul, sec2, mat2Diag, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | linear_combination hdet | linear_combination -hdet | linear_combination (0:ℚ) * hdet
  · by_contra h
    push Not at h
    exact hne (h.2.symm.trans h.1)

theorem p2a (p q : ℕ) (v : Fin (min p q) → ℚ) :
    Intertwines p q (toeplitzBuild p q v) ∧
    toeplitzParam p q (toeplitzBuild p q v) = v := by
  constructor
  · intro i j
    simp only [toeplitzBuild]
    split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)
  · funext t
    simp only [toeplitzParam, toeplitzBuild]
    rw [dif_pos (by have := t.2; omega)]
    congr 1; ext; simp; have := t.2; omega

theorem p2b (p q : ℕ) (M : Fin p → Fin q → ℚ) (hM : Intertwines p q M) :
    toeplitzBuild p q (toeplitzParam p q M) = M := by
  have ha : ∀ i j (hi : i + 1 < p) (hj : j + 1 < q),
      M ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ = M ⟨i, by omega⟩ ⟨j, by omega⟩ := by
    intro i j hi hj
    have := hM ⟨i, by omega⟩ ⟨j + 1, hj⟩
    simp only [hi, dif_pos, show 0 < j + 1 by omega] at this
    simpa using this
  have hb : ∀ i (hi : i + 1 < p) (hq : 0 < q), M ⟨i + 1, hi⟩ ⟨0, hq⟩ = 0 := by
    intro i hi hq
    have := hM ⟨i, by omega⟩ ⟨0, hq⟩
    simpa [hi] using this
  have hc : ∀ j (hp : 0 < p) (hj : j + 1 < q), M ⟨p - 1, by omega⟩ ⟨j, by omega⟩ = 0 := by
    intro j hp hj
    have := hM ⟨p - 1, by omega⟩ ⟨j + 1, hj⟩
    have h1 : ¬ (p - 1 + 1 < p) := by omega
    simp only [h1, dif_neg, not_false_eq_true, show 0 < j + 1 by omega, dif_pos] at this
    simpa using this.symm
  have L1 : ∀ i j (hi : i < p) (hj : j < q), i ≤ j →
      M ⟨i, hi⟩ ⟨j, hj⟩ = M ⟨0, by omega⟩ ⟨j - i, by omega⟩ := by
    intro i
    induction i with
    | zero => intro j hi hj _; rfl
    | succ i ih =>
      intro j hi hj hij
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [ha i j' hi hj, ih j' (by omega) (by omega) (by omega)]
      congr 2; omega
  have L2 : ∀ j i (hi : i < p) (hj : j < q), j < i → M ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
    intro j
    induction j with
    | zero =>
      intro i hi hj hij
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact hb i' hi hj
    | succ j ih =>
      intro i hi hj hij
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [ha i' j hi hj]
      exact ih i' (by omega) (by omega) (by omega)
  have L3 : ∀ t i j (hi : i < p) (hj : j < q), t = p - 1 - i → i ≤ j →
      j + min p q < i + q → M ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
    intro t
    induction t with
    | zero =>
      intro i j hi hj ht hij hlt
      have : i = p - 1 := by omega
      subst this
      exact hc j (by omega) (by omega)
    | succ t ih =>
      intro i j hi hj ht hij hlt
      rw [← ha i j (by omega) (by omega)]
      exact ih (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  funext i j
  simp only [toeplitzBuild, toeplitzParam]
  split_ifs with h
  · rw [L1 i.1 j.1 i.2 j.2 (by omega)]
    congr 2; omega
  · by_cases hij : i.1 ≤ j.1
    · exact (L3 _ i.1 j.1 i.2 j.2 rfl hij (by omega)).symm
    · exact (L2 j.1 i.1 i.2 j.2 (by omega)).symm

end OMA.X177w2b


namespace OMA.X177w2c
open OMA.S_mo_390987

theorem conjPart_eq (lam : List ℕ) (s : ℕ) :
    conjPart lam s = (lam.map fun a => if s < a then 1 else 0).sum := by
  induction lam with
  | nil => simp [conjPart]
  | cons a l ih =>
    simp only [conjPart] at ih ⊢
    rw [List.filter_cons]
    split_ifs <;> simp_all <;> omega

theorem conjSqSum_eq (lam : List ℕ) (M : ℕ) :
    conjSqSum lam M = ∑ s ∈ Finset.range M, conjPart lam s * conjPart lam s := by
  induction M with
  | zero => simp [conjSqSum]
  | succ m ih => rw [conjSqSum, ih, Finset.sum_range_succ]

theorem swapL {α : Type} (l : List α) (S : Finset ℕ) (g : α → ℕ → ℕ) :
    ∑ s ∈ S, (l.map fun a => g a s).sum = (l.map fun a => ∑ s ∈ S, g a s).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

theorem innerSum (a b M : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    ∑ s ∈ Finset.range M, (if s < b then 1 else 0) * (if s < a then 1 else 0) = min a b := by
  have : ∀ s, (if s < b then 1 else 0) * (if s < a then 1 else 0) =
      if s < min a b then 1 else 0 := by
    intro s; split_ifs <;> omega
  simp only [this]
  rw [Finset.sum_boole]
  have hf : (Finset.range M).filter (fun s => s < min a b) = Finset.range (min a b) := by
    ext s; simp; omega
  rw [hf]; simp

theorem p2c (lam : List ℕ) (M : ℕ) (hM : ∀ a ∈ lam, a ≤ M) :
    centDimSum lam = conjSqSum lam M ∧ centDimSum lam ≤ lam.sum * lam.sum := by
  constructor
  · rw [conjSqSum_eq]
    simp only [conjPart_eq]
    simp only [← List.sum_map_mul_right, ← List.sum_map_mul_left]
    rw [swapL]
    simp only [swapL]
    unfold centDimSum
    congr 1
    apply List.map_congr_left
    intro a ha
    congr 1
    apply List.map_congr_left
    intro b hb
    exact (innerSum a b M (hM a ha) (hM b hb)).symm
  · unfold centDimSum
    have h1 : ∀ a b : ℕ, min a b ≤ a * b := by
      intro a b
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; simp
      · calc min a b ≤ b := min_le_right _ _
          _ ≤ a * b := Nat.le_mul_of_pos_left b h
    calc (lam.map fun a => (lam.map fun b => min a b).sum).sum
        ≤ (lam.map fun a => (lam.map fun b => a * b).sum).sum := by
          apply List.sum_le_sum
          intro a _
          apply List.sum_le_sum
          intro b _
          exact h1 a b
      _ = lam.sum * lam.sum := by
          have e1 : ∀ a : ℕ, (lam.map fun b => a * b).sum = a * lam.sum := fun a => by
            simpa using List.sum_map_mul_left (l := lam) (r := a) (f := id)
          simp only [e1]
          simpa using List.sum_map_mul_right (l := lam) (r := lam.sum) (f := id)

end OMA.X177w2c


namespace OMA.X177w2e
open OMA.S_mo_390987 Polynomial

noncomputable def toPoly (P : QPoly) : ℚ[X] :=
  ∑ k ∈ Finset.range (P.bound + 1), Polynomial.monomial k (P.coeff k)

theorem coeff_toPoly (P : QPoly) (k : ℕ) : (toPoly P).coeff k = P.coeff k := by
  simp only [toPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp at h; exact (P.above k (by omega)).symm

theorem convSum_eq (P Q : ℕ → ℚ) (i k : ℕ) :
    convSum P Q i k = ∑ j ∈ Finset.range (i + 1), P j * Q (k - j) := by
  induction i with
  | zero => simp [convSum]
  | succ i ih => rw [convSum, ih, Finset.sum_range_succ (n := i + 1)]

theorem toPoly_mul (P Q : QPoly) : toPoly (polyMul P Q) = toPoly P * toPoly Q := by
  ext k
  rw [coeff_toPoly, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (toPoly P).coeff a * (toPoly Q).coeff b)]
  simp only [coeff_toPoly]
  show convSum P.coeff Q.coeff k k = _
  rw [convSum_eq]

theorem polyEq_iff (P Q : QPoly) : PolyEq P Q ↔ toPoly P = toPoly Q := by
  rw [Polynomial.ext_iff]; simp only [coeff_toPoly]; rfl

theorem nonzero_iff (P : QPoly) : PolyNonzero P ↔ toPoly P ≠ 0 := by
  rw [Ne, Polynomial.ext_iff]; simp only [coeff_toPoly, Polynomial.coeff_zero]
  simp [PolyNonzero]

abbrev K := FractionRing ℚ[X]

noncomputable def phi (r : RatFun) : K :=
  algebraMap ℚ[X] K (toPoly r.1) / algebraMap ℚ[X] K (toPoly r.2)

theorem alg_ne {p : ℚ[X]} (h : p ≠ 0) : algebraMap ℚ[X] K p ≠ 0 := by
  rwa [Ne, ← map_zero (algebraMap ℚ[X] K), (IsFractionRing.injective ℚ[X] K).eq_iff]

theorem rfEq_iff (a b : RatFun) (ha : IsRatFun a) (hb : IsRatFun b) :
    rfEq a b ↔ phi a = phi b := by
  rw [IsRatFun, nonzero_iff] at ha hb
  rw [rfEq, polyEq_iff, toPoly_mul, toPoly_mul, phi, phi, div_eq_div_iff (alg_ne ha) (alg_ne hb),
    ← map_mul, ← map_mul, (IsFractionRing.injective ℚ[X] K).eq_iff]

theorem phi_mul (a b : RatFun) : phi (rfMul a b) = phi a * phi b := by
  simp only [phi, rfMul, toPoly_mul, map_mul, div_mul_div_comm]

theorem isRat_mul (a b : RatFun) (ha : IsRatFun a) (hb : IsRatFun b) : IsRatFun (rfMul a b) := by
  rw [IsRatFun, nonzero_iff] at *
  simp only [rfMul, toPoly_mul]
  exact mul_ne_zero ha hb

theorem isRat_T : IsRatFun rfT := ⟨0, by simp [rfT, polyOne]⟩

theorem toPoly_one : toPoly polyOne = 1 := by
  ext k; rw [coeff_toPoly, Polynomial.coeff_one]; simp [polyOne]

theorem toPoly_T : toPoly polyT = X := by
  ext k; rw [coeff_toPoly, Polynomial.coeff_X]; simp [polyT, eq_comm]

theorem part3 : Part3 := by
  rintro ⟨g11, g12, g21, g22, x1, x2, h11, h12, h21, h22, hx1, hx2, hdet, e1, e2, e3, e4⟩
  rw [rfEq_iff _ _ (isRat_mul _ _ h11 h22) (isRat_mul _ _ h12 h21), phi_mul, phi_mul] at hdet
  rw [rfEq_iff _ _ (isRat_mul _ _ isRat_T h21) (isRat_mul _ _ h11 hx1), phi_mul, phi_mul] at e1
  rw [rfEq_iff _ _ h11 (isRat_mul _ _ h21 hx1), phi_mul] at e3
  have hT : phi rfT = algebraMap ℚ[X] K X := by
    simp [phi, rfT, toPoly_one, toPoly_T]
  rw [hT] at e1
  have hg21 : phi g21 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e3
    rw [e3, h0] at hdet
    simp at hdet
  have hsq : algebraMap ℚ[X] K X = phi x1 * phi x1 := by
    rw [e3] at e1
    apply mul_right_cancel₀ hg21
    linear_combination e1
  have hq := hx1
  rw [IsRatFun, nonzero_iff] at hq
  simp only [phi] at hsq
  set p := toPoly x1.1
  set q := toPoly x1.2
  have hpoly : X * (q * q) = p * p := by
    apply IsFractionRing.injective ℚ[X] K
    rw [map_mul, map_mul, map_mul, hsq]
    field_simp [alg_ne hq]
  have hp : p ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpoly
    exact mul_ne_zero X_ne_zero (mul_ne_zero hq hq) hpoly
  have := congrArg natDegree hpoly
  rw [natDegree_mul X_ne_zero (mul_ne_zero hq hq), natDegree_mul hq hq, natDegree_mul hp hp,
    natDegree_X] at this
  omega

end OMA.X177w2e


namespace OMA.X177w2d
open OMA.S_mo_390987

theorem finSum_eq : ∀ (m : ℕ) (f : Fin m → ℚ), finSum m f = ∑ i, f i
  | 0, f => by simp [finSum]
  | m + 1, f => by
    rw [finSum, finSum_eq m, Fin.sum_univ_castSucc]
    rfl

def toM {n : ℕ} (A : Mat n) : Matrix (Fin n) (Fin n) ℚ := Matrix.of A

theorem toM_mul {n : ℕ} (A B : Mat n) : toM (matMul A B) = toM A * toM B := by
  ext i j; simp [toM, matMul, finSum_eq, Matrix.mul_apply]

theorem toM_one (n : ℕ) : toM (matOne n) = 1 := by
  ext i j; simp [toM, matOne, Matrix.one_apply]

theorem toM_pow {n : ℕ} (A : Mat n) (m : ℕ) : toM (matPow A m) = toM A ^ m := by
  induction m with
  | zero => simp [matPow, toM_one]
  | succ m ih => rw [matPow, toM_mul, ih, pow_succ]

theorem eqM {n : ℕ} (A B C D : Mat n) :
    matMul A B = matMul C D ↔ toM A * toM B = toM C * toM D := by
  rw [← toM_mul, ← toM_mul]
  exact Matrix.of.injective.eq_iff.symm

theorem sylv {n : ℕ} (U Y V : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) (hU : IsUnit U)
    (h : U * Y = Y * V) (hV : V ^ m = 0) : Y = 0 := by
  have : ∀ j : ℕ, U ^ j * Y = Y * V ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  have h2 := this m
  rw [hV, mul_zero] at h2
  exact ((hU.pow m).mul_right_eq_zero).mp h2

section
variable {n k : ℕ} (B : BlockJordan n k)

def Lam (x : Fin k → ℚ) : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal fun r => x (B.blk r)

def Pr (c : Fin k) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.diagonal fun r => if B.blk r = c then (1 : ℚ) else 0

theorem toM_diag (x : Fin k → ℚ) : toM (diagBlock B x) = Lam B x * (1 + toM B.N) := by
  ext r s
  simp [toM, diagBlock, Lam, Matrix.diagonal_mul, matOne, Matrix.one_apply]

theorem PN (c : Fin k) : Pr B c * toM B.N = toM B.N * Pr B c := by
  ext r s
  simp only [Pr, toM, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases h : B.blk r = B.blk s
  · rw [h]; ring
  · rw [B.N_block r s h]; ring

theorem LN (x : Fin k → ℚ) : Lam B x * toM B.N = toM B.N * Lam B x := by
  ext r s
  simp only [Lam, toM, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases h : B.blk r = B.blk s
  · rw [h]; ring
  · rw [B.N_block r s h]; ring

theorem LP (x : Fin k → ℚ) (c : Fin k) : Lam B x * Pr B c = x c • Pr B c := by
  ext r s
  simp only [Lam, Pr, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2 <;> simp_all

theorem PL (x : Fin k → ℚ) (c : Fin k) : Pr B c * Lam B x = x c • Pr B c := by
  ext r s
  simp only [Lam, Pr, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2 <;> simp_all

theorem onePN (c : Fin k) : (1 + toM B.N) * Pr B c = Pr B c * (1 + toM B.N) := by
  rw [add_mul, mul_add, one_mul, mul_one, PN]

theorem AP (x : Fin k → ℚ) (c : Fin k) :
    Lam B x * (1 + toM B.N) * Pr B c = x c • (Pr B c * (1 + toM B.N)) := by
  rw [mul_assoc, onePN, ← mul_assoc, LP, smul_mul_assoc]

theorem PA (x : Fin k → ℚ) (c : Fin k) :
    Pr B c * (Lam B x * (1 + toM B.N)) = x c • (Pr B c * (1 + toM B.N)) := by
  rw [← mul_assoc, PL, smul_mul_assoc]

theorem commPA (x : Fin k → ℚ) (c : Fin k) :
    Pr B c * (Lam B x * (1 + toM B.N)) = Lam B x * (1 + toM B.N) * Pr B c := by
  rw [PA, AP]

theorem nilp : toM B.N ^ B.nilpDeg = 0 := by
  rw [← toM_pow, B.N_nilp]; rfl

theorem support (x x' : Fin k → ℚ) (h : Matrix (Fin n) (Fin n) ℚ)
    (hA : h * (Lam B x * (1 + toM B.N)) = Lam B x' * (1 + toM B.N) * h) :
    ∀ r s, x' (B.blk r) ≠ x (B.blk s) → h r s = 0 := by
  intro r s hne
  have e1 : Pr B (B.blk r) * h * Pr B (B.blk s) * (Lam B x * (1 + toM B.N)) =
      x (B.blk s) • (Pr B (B.blk r) * h * Pr B (B.blk s) * (1 + toM B.N)) := by
    rw [mul_assoc _ (Pr B (B.blk s)), PA, mul_smul_comm, ← mul_assoc]
  have e2 : Pr B (B.blk r) * h * Pr B (B.blk s) * (Lam B x * (1 + toM B.N)) =
      Lam B x' * (1 + toM B.N) * (Pr B (B.blk r) * h * Pr B (B.blk s)) := by
    calc Pr B (B.blk r) * h * Pr B (B.blk s) * (Lam B x * (1 + toM B.N))
        = Pr B (B.blk r) * h * (Pr B (B.blk s) * (Lam B x * (1 + toM B.N))) := by
          rw [mul_assoc _ (Pr B (B.blk s))]
      _ = Pr B (B.blk r) * (h * (Lam B x * (1 + toM B.N))) * Pr B (B.blk s) := by
          rw [commPA]; simp only [mul_assoc]
      _ = Pr B (B.blk r) * (Lam B x' * (1 + toM B.N) * h) * Pr B (B.blk s) := by rw [hA]
      _ = Pr B (B.blk r) * (Lam B x' * (1 + toM B.N)) * h * Pr B (B.blk s) := by
          simp only [mul_assoc]
      _ = Lam B x' * (1 + toM B.N) * (Pr B (B.blk r) * h * Pr B (B.blk s)) := by
          rw [commPA]; simp only [mul_assoc]
  have e3 : Lam B x' * (1 + toM B.N) * (Pr B (B.blk r) * h * Pr B (B.blk s)) =
      x' (B.blk r) • ((1 + toM B.N) * (Pr B (B.blk r) * h * Pr B (B.blk s))) := by
    calc Lam B x' * (1 + toM B.N) * (Pr B (B.blk r) * h * Pr B (B.blk s))
        = (Lam B x' * (1 + toM B.N) * Pr B (B.blk r)) * h * Pr B (B.blk s) := by
          simp only [mul_assoc]
      _ = _ := by
          rw [AP, smul_mul_assoc, smul_mul_assoc, ← onePN]; simp only [mul_assoc]
  have e := e1.symm.trans (e2.trans e3)
  have key : ((x' (B.blk r) - x (B.blk s)) • (1 : Matrix (Fin n) (Fin n) ℚ) +
      x' (B.blk r) • toM B.N) * (Pr B (B.blk r) * h * Pr B (B.blk s)) =
      (Pr B (B.blk r) * h * Pr B (B.blk s)) * (x (B.blk s) • toM B.N) := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm]
    rw [mul_add, mul_one, add_mul, one_mul] at e
    first
      | linear_combination (norm := module) e
      | linear_combination (norm := module) -e
  have hd : x' (B.blk r) - x (B.blk s) ≠ 0 := sub_ne_zero.mpr hne
  have hU : IsUnit ((x' (B.blk r) - x (B.blk s)) • (1 : Matrix (Fin n) (Fin n) ℚ) +
      x' (B.blk r) • toM B.N) := by
    apply IsNilpotent.isUnit_add_left_of_commute
    · exact ⟨B.nilpDeg, by rw [smul_pow, nilp, smul_zero]⟩
    · exact ⟨⟨(x' (B.blk r) - x (B.blk s)) • 1, (x' (B.blk r) - x (B.blk s))⁻¹ • 1,
        by simp [smul_smul, hd], by simp [smul_smul, hd]⟩, rfl⟩
    · exact ((Commute.one_right _).smul_right _).smul_left _
  have hY0 := sylv _ _ _ B.nilpDeg hU key (by rw [smul_pow, nilp, smul_zero])
  have := congrFun (congrFun hY0 r) s
  simpa [Pr, Matrix.diagonal_mul, Matrix.mul_diagonal] using this

theorem charac (x x' : Fin k → ℚ) (hx : ∀ c, x c ≠ 0) (h : Matrix (Fin n) (Fin n) ℚ) :
    h * (Lam B x * (1 + toM B.N)) = Lam B x' * (1 + toM B.N) * h ↔
      (∀ r s, x' (B.blk r) ≠ x (B.blk s) → h r s = 0) ∧ h * toM B.N = toM B.N * h := by
  set N' := toM B.N
  have hcomm : ∀ (_ : ∀ r s, x' (B.blk r) ≠ x (B.blk s) → h r s = 0),
      Lam B x' * h = h * Lam B x := by
    intro hs
    ext r s
    simp only [Lam, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h0 : h r s = 0
    · rw [h0]; ring
    · have : x' (B.blk r) = x (B.blk s) := by
        by_contra hne; exact h0 (hs r s hne)
      rw [this]; ring
  constructor
  · intro hA
    have hs := support B x x' h hA
    refine ⟨hs, ?_⟩
    have hc := hcomm hs
    have e : h * N' * Lam B x = N' * h * Lam B x := by
      calc h * N' * Lam B x = h * (Lam B x * N') := by rw [mul_assoc, LN]
        _ = h * (Lam B x * (1 + N')) - h * Lam B x := by noncomm_ring
        _ = Lam B x' * (1 + N') * h - Lam B x' * h := by rw [hA, hc]
        _ = Lam B x' * N' * h := by noncomm_ring
        _ = N' * (Lam B x' * h) := by rw [LN, mul_assoc]
        _ = N' * h * Lam B x := by rw [hc, mul_assoc]
    have hinv : Lam B x * Lam B (fun c => (x c)⁻¹) = 1 := by
      rw [Lam, Lam, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext r; exact mul_inv_cancel₀ (hx _)
    have := congrArg (· * Lam B (fun c => (x c)⁻¹)) e
    simpa only [mul_assoc, hinv, mul_one] using this
  · rintro ⟨hs, hN⟩
    have hc := hcomm hs
    calc h * (Lam B x * (1 + N')) = h * Lam B x * (1 + N') := by rw [mul_assoc]
      _ = Lam B x' * (h * (1 + N')) := by rw [← hc, mul_assoc]
      _ = Lam B x' * ((1 + N') * h) := by rw [mul_add, add_mul, hN, mul_one, one_mul]
      _ = Lam B x' * (1 + N') * h := by rw [mul_assoc]

end

theorem part1 : Part1 := by
  intro n k B x x' hx hx' h hinv
  have hxinj : Function.Injective x := fun a b hab => by
    by_contra hne; exact hx.2 a b hne hab
  have hx'inj : Function.Injective x' := fun a b hab => by
    by_contra hne; exact hx'.2 a b hne hab
  have conv : ∀ y : Fin k → ℚ, matMul h (diagBlock B x) = matMul (diagBlock B y) h ↔
      (∀ r s, y (B.blk r) ≠ x (B.blk s) → h r s = 0) ∧ matMul h B.N = matMul B.N h := by
    intro y
    rw [eqM, eqM, toM_diag, toM_diag]
    exact charac B x y hx.1 (toM h)
  refine ⟨?_, ?_, ?_⟩
  · rw [conv x]
    apply and_congr_left'
    constructor
    · intro hs r s hb
      exact hs r s (fun he => hb (hxinj he))
    · intro hb r s hne
      exact hb r s (fun he => hne (by rw [he]))
  · rw [conv x']
    constructor
    · rintro ⟨hs, hN⟩
      have hex : ∀ c, ∃ c', x' c' = x c := by
        intro c
        obtain ⟨s, hs0⟩ := B.nonempty c
        by_contra hno
        push Not at hno
        obtain ⟨ginv, -, hg⟩ := hinv
        have := congrFun (congrFun hg s) s
        simp only [matMul, finSum_eq, matOne] at this
        rw [Finset.sum_eq_zero] at this
        · exact zero_ne_one this
        · intro r _
          rw [hs r s (by rw [hs0]; exact hno _), mul_zero]
      choose σ hσ using hex
      have hinj : Function.Injective σ := fun a b hab => hxinj (by rw [← hσ a, ← hσ b, hab])
      have hbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hinj
      set e := Equiv.ofBijective σ hbij
      refine ⟨σ, e.symm, fun c => e.symm_apply_apply c, fun c => e.apply_symm_apply c, hσ,
        ?_, hN⟩
      intro r s hne
      apply hs r s
      intro heq
      apply hne
      apply hx'inj
      rw [heq, hσ]
    · rintro ⟨σ, σinv, -, -, hσ, hsup, hN⟩
      refine ⟨fun r s hne => hsup r s (fun he => hne (by rw [he, hσ])), hN⟩
  · intro _ σ1 σ2 h1 h2
    funext c
    exact hx'inj (by rw [h1, h2])

end OMA.X177w2d

theorem OMA.solution : type_of% @OMA.S_mo_390987.main :=
  ⟨OMA.X177w2d.part1,
    ⟨fun p q v => OMA.X177w2b.p2a p q v, fun p q M h => OMA.X177w2b.p2b p q M h,
      fun lam M h => OMA.X177w2c.p2c lam M h⟩,
    OMA.X177w2e.part3, OMA.X177w2b.part4⟩
