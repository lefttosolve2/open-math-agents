import OMAStatements.S_mo_361138

namespace OMA.P_mo_361138

open OMA.S_mo_361138

private lemma part1_rigidity (n a m : Nat) (k : Fin (n + 1) → Nat)
    (hm : 1 ≤ m)
    (hk : ∀ i : Fin (n + 1), 1 ≤ k i)
    (ha : (∑ i : Fin (n + 1), k i) - 1 ≤ a)
    (heq : (a + 1) * m = n + 1) :
    a = n ∧ m = 1 ∧ ∀ i : Fin (n + 1), k i = 1 := by
  have hsum_ge : n + 1 ≤ ∑ i : Fin (n + 1), k i := by
    calc
      n + 1 = ∑ _ : Fin (n + 1), (1 : Nat) := by simp
      _ ≤ ∑ i : Fin (n + 1), k i := Finset.sum_le_sum (fun i _ => hk i)
  have han : n ≤ a := by omega
  have ha1 : a + 1 ≤ n + 1 := by
    calc
      a + 1 = (a + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (a + 1) * m := Nat.mul_le_mul_left (a + 1) hm
      _ = n + 1 := heq
  have ha_eq : a = n := by omega
  have hm_eq : m = 1 := by
    rw [ha_eq] at heq
    have h1 : (n + 1) * m = (n + 1) * 1 := by rw [heq, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h1
  have hsum_eq : ∑ i : Fin (n + 1), (1 : Nat) = ∑ i : Fin (n + 1), k i := by
    have hcard : ∑ _ : Fin (n + 1), (1 : Nat) = n + 1 := by simp
    omega
  have hk_eq : ∀ i : Fin (n + 1), k i = 1 := by
    intro i
    have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun _ : Fin (n + 1) => (1 : Nat)) (g := k)
      (fun j _ => hk j)).mp hsum_eq
    exact (hall i (Finset.mem_univ i)).symm
  exact ⟨ha_eq, hm_eq, hk_eq⟩

private lemma part2_weighted_jac {R : Type} [CommRing R] (n : Nat) (t : R)
    (k : Fin (n + 1) → Nat)
    (h dh_t : Fin (n + 1) → R) (dh_u : Fin (n + 1) → Fin n → R)
    (hk : ∀ i : Fin (n + 1), 1 ≤ k i) :
    (weightedPullbackJac t k h dh_t dh_u).det =
      t ^ ((∑ i : Fin (n + 1), k i) - 1) * (weightedReducedJac t k h dh_t dh_u).det ∧
    ((∃ i : Fin (n + 1), 2 ≤ k i) →
      t ^ (n + 1) ∣ (weightedPullbackJac t k h dh_t dh_u).det) := by
  let D_row : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.diagonal (fun i => t ^ (k i - 1))
  let D_col : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.diagonal (Fin.cases (1 : R) (fun _ => t))
  have hfac : weightedPullbackJac t k h dh_t dh_u =
      D_row * weightedReducedJac t k h dh_t dh_u * D_col := by
    ext i j
    simp only [D_row, D_col, Matrix.diagonal_mul, Matrix.mul_diagonal]
    refine Fin.cases ?_ ?_ j
    · simp only [weightedPullbackJac, weightedReducedJac, Fin.cases_zero, mul_one, mul_add]
      have hpow : t ^ (k i - 1) * t = t ^ (k i) := by
        rw [← pow_succ, Nat.sub_add_cancel (hk i)]
      have h1 : t ^ (k i - 1) * ((k i : R) * h i) = (k i : R) * t ^ (k i - 1) * h i := by
        rw [mul_left_comm, mul_assoc]
      have h2 : t ^ (k i - 1) * (t * dh_t i) = t ^ (k i) * dh_t i := by
        rw [← mul_assoc, hpow]
      rw [h1, h2]
    · intro j'
      simp only [weightedPullbackJac, weightedReducedJac, Fin.cases_succ]
      have hpow : t ^ (k i - 1) * t = t ^ (k i) := by
        rw [← pow_succ, Nat.sub_add_cancel (hk i)]
      rw [mul_right_comm, hpow]
  have hdet_row : D_row.det = t ^ (∑ i : Fin (n + 1), (k i - 1)) := by
    simp only [D_row, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  have hdet_col : D_col.det = t ^ n := by
    simp only [D_col, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
      one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hexp : (∑ i : Fin (n + 1), (k i - 1)) + n = (∑ i : Fin (n + 1), k i) - 1 := by
    have hadd : (∑ i : Fin (n + 1), (k i - 1)) + (n + 1) = ∑ i : Fin (n + 1), k i := by
      calc
        (∑ i : Fin (n + 1), (k i - 1)) + (n + 1)
          = (∑ i : Fin (n + 1), (k i - 1)) + ∑ _ : Fin (n + 1), (1 : Nat) := by simp
        _ = ∑ i : Fin (n + 1), ((k i - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin (n + 1), k i := by
          refine Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hk i))
    omega
  have hdet : (weightedPullbackJac t k h dh_t dh_u).det =
      t ^ ((∑ i : Fin (n + 1), k i) - 1) * (weightedReducedJac t k h dh_t dh_u).det := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, hdet_row, hdet_col,
      mul_right_comm, ← pow_add, hexp]
  refine ⟨hdet, ?_⟩
  rintro ⟨i0, hi0⟩
  have hsum_gt : n + 2 ≤ ∑ i : Fin (n + 1), k i := by
    have hsplit : ∑ i : Fin (n + 1), k i =
        k i0 + ∑ i ∈ Finset.univ.erase i0, k i :=
      (Finset.add_sum_erase Finset.univ k (Finset.mem_univ i0)).symm
    have hrest : n ≤ ∑ i ∈ Finset.univ.erase i0, k i := by
      calc
        n = (Finset.univ.erase i0).card := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i0)]
        _ = ∑ _ ∈ Finset.univ.erase i0, (1 : Nat) := by simp
        _ ≤ ∑ i ∈ Finset.univ.erase i0, k i := Finset.sum_le_sum (fun i _ => hk i)
    omega
  have hle : n + 1 ≤ (∑ i : Fin (n + 1), k i) - 1 := by omega
  rw [hdet]
  exact dvd_mul_of_dvd_left (pow_dvd_pow t hle) _

private lemma part3_unit_ideal {R : Type} [CommRing R] (n : Nat)
    (h : Fin (n + 1) → R) (dh_u : Fin (n + 1) → Fin n → R)
    (hu : IsUnit (leadingJac h dh_u).det) :
    ∃ c : Fin (n + 1) → R, ∑ i : Fin (n + 1), c i * h i = 1 := by
  rcases hu with ⟨u, hu_eq⟩
  refine ⟨fun i => (u⁻¹ : Rˣ) * ((-1 : R) ^ (i : Nat) *
    ((leadingJac h dh_u).submatrix i.succAbove Fin.succ).det), ?_⟩
  have hexp := Matrix.det_succ_column_zero (leadingJac h dh_u)
  calc
    ∑ i : Fin (n + 1),
        ((u⁻¹ : Rˣ) : R) * ((-1 : R) ^ (i : Nat) *
          ((leadingJac h dh_u).submatrix i.succAbove Fin.succ).det) * h i
      = ((u⁻¹ : Rˣ) : R) * ∑ i : Fin (n + 1),
          (-1 : R) ^ (i : Nat) * leadingJac h dh_u i 0 *
            ((leadingJac h dh_u).submatrix i.succAbove Fin.succ).det := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [leadingJac, Fin.cases_zero]
        rw [mul_assoc, mul_assoc, mul_comm (((leadingJac h dh_u).submatrix i.succAbove Fin.succ).det) (h i),
          ← mul_assoc ((-1 : R) ^ (i : Nat))]
    _ = ((u⁻¹ : Rˣ) : R) * (leadingJac h dh_u).det := by rw [← hexp]
    _ = ((u⁻¹ : Rˣ) : R) * (u : R) := by rw [hu_eq]
    _ = 1 := by exact_mod_cast u.inv_mul

private lemma part4_blowup_jac {R : Type} [CommRing R] (n : Nat)
    (h : Fin (n + 1) → R) (h0_inv : R)
    (dw_t : Fin n → R) (dh_u : Fin (n + 1) → Fin n → R)
    (hinv : h 0 * h0_inv = 1) :
    (h 0) ^ n * (blowupFactorJac h h0_inv dw_t dh_u).det = (leadingJac h dh_u).det ∧
    (IsUnit (leadingJac h dh_u).det ↔
      IsUnit (blowupFactorJac h h0_inv dw_t dh_u).det) := by
  let B : Matrix (Fin n) (Fin n) R :=
    fun i j => h 0 * dh_u i.succ j - h i.succ * dh_u 0 j
  -- Lower-triangular shear matrix E with diagonal (1, h 0, ..., h 0)
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Fin.cases
      (Fin.cases (1 : R) (fun _ => 0))
      (fun i => Fin.cases (-h i.succ) (fun j => if i = j then h 0 else 0))
  have hE_det : E.det = (h 0) ^ n := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin n, (-1 : R) ^ (j.succ : Nat) *
        E 0 j.succ * (E.submatrix Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      simp [E]
    rw [hrest, add_zero]
    have hsubE : E.submatrix Fin.succ Fin.succ = Matrix.diagonal (fun _ : Fin n => h 0) := by
      ext i j
      rw [Matrix.submatrix_apply]
      simp [E, Matrix.diagonal]
    simp only [E, Fin.cases_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
      hsubE, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hEM_col0 : ∀ i : Fin (n + 1), (E * leadingJac h dh_u) i 0 =
      Fin.cases (h 0) (fun _ => 0) i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [E, leadingJac, Fin.cases_zero, Fin.cases_succ, one_mul, zero_mul,
        Finset.sum_const_zero, add_zero]
    · intro i'
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [E, leadingJac, Fin.cases_zero, Fin.cases_succ, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [neg_mul, mul_comm (h i'.succ) (h 0), neg_add_cancel]
  have hEM_sub : (E * leadingJac h dh_u).submatrix Fin.succ Fin.succ = B := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [E, leadingJac, B, Fin.cases_zero, Fin.cases_succ, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [neg_mul, add_comm, sub_eq_add_neg]
  have hEM_det : (h 0) ^ n * (leadingJac h dh_u).det = h 0 * B.det := by
    rw [← hE_det, ← Matrix.det_mul, Matrix.det_succ_column_zero]
    rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin n, (-1 : R) ^ (i.succ : Nat) *
        (E * leadingJac h dh_u) i.succ 0 *
        ((E * leadingJac h dh_u).submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [hEM_col0 i.succ]
      simp
    rw [hrest, add_zero, hEM_col0 0]
    simp only [Fin.cases_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hEM_sub]
  have hbf_det : (blowupFactorJac h h0_inv dw_t dh_u).det =
      h 0 * (h0_inv ^ 2) ^ n * B.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin n, (-1 : R) ^ (j.succ : Nat) *
        blowupFactorJac h h0_inv dw_t dh_u 0 j.succ *
        ((blowupFactorJac h h0_inv dw_t dh_u).submatrix Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      simp [blowupFactorJac]
    rw [hrest, add_zero]
    have hsub : (blowupFactorJac h h0_inv dw_t dh_u).submatrix Fin.succ Fin.succ =
        (h0_inv ^ 2) • B := by
      ext i j
      rfl
    simp only [blowupFactorJac, Fin.cases_zero, Fin.val_zero, pow_zero, one_mul,
      Fin.succAbove_zero, hsub, Matrix.det_smul, Fintype.card_fin, mul_assoc]
  have hid : (h 0) ^ n * (blowupFactorJac h h0_inv dw_t dh_u).det = (leadingJac h dh_u).det := by
    have hcancel1 : (h 0) ^ n * (h0_inv ^ 2) ^ n = h0_inv ^ n := by
      rw [← mul_pow, pow_two, ← mul_assoc, hinv, one_mul]
    have hcancel2 : h0_inv ^ n * (h 0) ^ n = 1 := by
      rw [← mul_pow, mul_comm h0_inv (h 0), hinv, one_pow]
    calc
      (h 0) ^ n * (blowupFactorJac h h0_inv dw_t dh_u).det
        = (h 0) ^ n * (h 0 * (h0_inv ^ 2) ^ n * B.det) := by rw [hbf_det]
      _ = ((h 0) ^ n * (h0_inv ^ 2) ^ n) * (h 0 * B.det) := by
        rw [mul_assoc, mul_left_comm (h 0) ((h0_inv ^ 2) ^ n), ← mul_assoc, ← mul_assoc,
          mul_assoc ((h 0) ^ n * (h0_inv ^ 2) ^ n)]
      _ = h0_inv ^ n * ((h 0) ^ n * (leadingJac h dh_u).det) := by
        rw [hcancel1, ← hEM_det]
      _ = (h0_inv ^ n * (h 0) ^ n) * (leadingJac h dh_u).det := by rw [← mul_assoc]
      _ = (leadingJac h dh_u).det := by rw [hcancel2, one_mul]
  refine ⟨hid, ?_⟩
  have hu0 : IsUnit ((h 0) ^ n) :=
    IsUnit.pow n ⟨⟨h 0, h0_inv, hinv, by rw [mul_comm, hinv]⟩, rfl⟩
  rw [← hid, IsUnit.mul_iff]
  exact ⟨fun h2 => h2.2, fun h2 => ⟨hu0, h2⟩⟩

private lemma part5_unique_lift {R : Type} [CommRing R] (n : Nat) (t : R)
    (h : Fin (n + 1) → R) (h0_inv : R)
    (hinv : h 0 * h0_inv = 1)
    (ht : ∀ a b : R, t * a = t * b → a = b) :
    ∃! lift : R × (Fin n → R),
      lift.1 = t * h 0 ∧ ∀ i : Fin n, lift.1 * lift.2 i = t * h i.succ := by
  refine ⟨(t * h 0, fun i => h i.succ * h0_inv), ⟨rfl, ?_⟩, ?_⟩
  · intro i
    calc
      t * h 0 * (h i.succ * h0_inv) = t * h i.succ * (h 0 * h0_inv) := by
        rw [mul_assoc, mul_left_comm (h 0) (h i.succ) h0_inv, ← mul_assoc]
      _ = t * h i.succ := by rw [hinv, mul_one]
  · rintro ⟨t', w'⟩ ⟨ht', hw'⟩
    dsimp only at ht' hw'
    subst ht'
    congr 1
    funext i
    have h1 : t * (h 0 * w' i) = t * h i.succ := by
      rw [← mul_assoc]
      exact hw' i
    have h2 : h 0 * w' i = h i.succ := ht _ _ h1
    calc
      w' i = 1 * w' i := (one_mul _).symm
      _ = (h0_inv * h 0) * w' i := by rw [mul_comm h0_inv (h 0), hinv]
      _ = h0_inv * (h 0 * w' i) := mul_assoc _ _ _
      _ = h0_inv * h i.succ := by rw [h2]
      _ = h i.succ * h0_inv := mul_comm _ _

end OMA.P_mo_361138

open OMA.S_mo_361138 OMA.P_mo_361138 in
theorem OMA.solution : type_of% @OMA.S_mo_361138.main :=
  ⟨part1_rigidity,
   fun _ _ n t k h dh_t dh_u hk => part2_weighted_jac n t k h dh_t dh_u hk,
   fun _ _ n h dh_u hu => part3_unit_ideal n h dh_u hu,
   fun _ _ n h h0_inv dw_t dh_u hinv => part4_blowup_jac n h h0_inv dw_t dh_u hinv,
   fun _ _ n t h h0_inv hinv ht => part5_unique_lift n t h h0_inv hinv ht⟩
