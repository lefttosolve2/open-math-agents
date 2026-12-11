import OMAReductions.R_mo_258124_R1
import Mathlib

namespace MO258124R1H1

open Matrix Classical

private def transv {R : Type*} [Ring R] {m : ℕ} (i j : Fin m) (c : R) :
    Matrix (Fin m) (Fin m) R :=
  1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)

private def IsTransv {R : Type*} [Ring R] {m : ℕ} (T : Matrix (Fin m) (Fin m) R) : Prop :=
  ∃ (i j : Fin m) (c : R), i ≠ j ∧ T = transv i j c

private def IsElemProd {R : Type*} [Ring R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) : Prop :=
  ∃ factors : List (Matrix (Fin m) (Fin m) R),
    (∀ T ∈ factors, IsTransv T) ∧ M = factors.prod

private theorem transv_mul_apply {R : Type*} [Ring R] {m : ℕ} (i j : Fin m) (c : R)
    (M : Matrix (Fin m) (Fin m) R) (a b : Fin m) :
    (transv i j c * M) a b = M a b + if a = i then c * M j b else 0 := by
  rw [transv, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  simp only [Matrix.of_apply]
  by_cases hai : a = i
  · subst hai
    rw [if_pos rfl, Finset.sum_eq_single j]
    · simp
    · intro t _ htj
      simp [htj]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  · rw [if_neg hai]
    apply Finset.sum_eq_zero
    intro t _
    simp [hai]

private theorem mul_transv_apply {R : Type*} [Ring R] {m : ℕ} (i j : Fin m) (c : R)
    (M : Matrix (Fin m) (Fin m) R) (a b : Fin m) :
    (M * transv i j c) a b = M a b + if b = j then M a i * c else 0 := by
  rw [transv, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  simp only [Matrix.of_apply]
  by_cases hbj : b = j
  · subst hbj
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp
    · intro t _ hti
      simp [hti]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · rw [if_neg hbj]
    apply Finset.sum_eq_zero
    intro t _
    simp [hbj]

private theorem transv_mul_neg {R : Type*} [Ring R] {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : R) :
    transv i j c * transv i j (-c) = 1 := by
  ext a b
  rw [transv_mul_apply]
  simp only [transv, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hai : a = i
  · subst hai
    have hji : j ≠ a := hij.symm
    by_cases hbj : b = j
    · subst hbj
      simp [hij, hji]
    · have hjb : j ≠ b := fun h => hbj h.symm
      simp [hbj, hjb, hji]
  · simp [hai]

private theorem isUnit_transv {R : Type*} [Ring R] {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : R) :
    IsUnit (transv i j c) :=
  ⟨⟨transv i j c, transv i j (-c), transv_mul_neg hij c, by simpa using transv_mul_neg hij (-c)⟩, rfl⟩

private theorem isElemProd_one {R : Type*} [Ring R] {m : ℕ} :
    IsElemProd (1 : Matrix (Fin m) (Fin m) R) :=
  ⟨[], by simp, by simp⟩

private theorem isElemProd_transv {R : Type*} [Ring R] {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : R) :
    IsElemProd (transv i j c) :=
  ⟨[transv i j c], by
    intro T hT
    simp only [List.mem_singleton] at hT
    exact ⟨i, j, c, hij, hT⟩, by simp⟩

private theorem isElemProd_mul {R : Type*} [Ring R] {m : ℕ} {A B : Matrix (Fin m) (Fin m) R}
    (hA : IsElemProd A) (hB : IsElemProd B) : IsElemProd (A * B) := by
  obtain ⟨fA, hfA, rfl⟩ := hA
  obtain ⟨fB, hfB, rfl⟩ := hB
  refine ⟨fA ++ fB, ?_, by simp⟩
  intro T hT
  rcases List.mem_append.mp hT with h | h
  · exact hfA T h
  · exact hfB T h

private theorem isElemProd_inv {R : Type*} [Ring R] {m : ℕ} {A : Matrix (Fin m) (Fin m) R}
    (hA : IsElemProd A) : ∃ B : Matrix (Fin m) (Fin m) R, IsElemProd B ∧ B * A = 1 ∧ A * B = 1 := by
  obtain ⟨factors, hf, rfl⟩ := hA
  induction factors with
  | nil =>
    exact ⟨1, isElemProd_one, by simp, by simp⟩
  | cons T ts ih =>
    obtain ⟨i, j, c, hij, rfl⟩ := hf T (List.mem_cons_self ..)
    obtain ⟨B, hB, hBA, hAB⟩ := ih (fun S hS => hf S (List.mem_cons_of_mem _ hS))
    refine ⟨B * transv i j (-c), isElemProd_mul hB (isElemProd_transv hij (-c)), ?_, ?_⟩
    · calc
        B * transv i j (-c) * (transv i j c * ts.prod)
            = B * (transv i j (-c) * transv i j c) * ts.prod := by simp [mul_assoc]
        _ = B * 1 * ts.prod := by rw [show transv i j (-c) * transv i j c = 1 by
            simpa using transv_mul_neg hij (-c)]
        _ = 1 := by simpa using hBA
    · calc
        transv i j c * ts.prod * (B * transv i j (-c))
            = transv i j c * (ts.prod * B) * transv i j (-c) := by simp [mul_assoc]
        _ = transv i j c * 1 * transv i j (-c) := by rw [hAB]
        _ = 1 := by simpa using transv_mul_neg hij c

private theorem transv_mul_diagonal {R : Type*} [Ring R] {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (d : Fin m → Rˣ) (c : R) :
    transv i j c * Matrix.diagonal (fun k => (d k : R)) =
      Matrix.diagonal (fun k => (d k : R)) * transv i j (((d i)⁻¹ : Rˣ) * c * (d j : R)) := by
  ext a b
  rw [transv_mul_apply, mul_transv_apply]
  simp only [Matrix.diagonal_apply]
  by_cases hai : a = i
  · subst hai
    by_cases hbj : b = j
    · subst hbj
      have hab : a ≠ b := hij
      simp only [if_true, if_neg hab, zero_add]
      rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    · have hjb : j ≠ b := fun h => hbj h.symm
      simp [hbj, hjb]
  · by_cases hbj : b = j
    · subst hbj
      have hia : a ≠ i := hai
      simp [hia]
    · simp [hai, hbj]

private theorem isElemProd_mul_diagonal {R : Type*} [Ring R] {m : ℕ}
    (d : Fin m → Rˣ) {A : Matrix (Fin m) (Fin m) R} (hA : IsElemProd A) :
    ∃ A' : Matrix (Fin m) (Fin m) R,
      IsElemProd A' ∧ A * Matrix.diagonal (fun k => (d k : R)) =
        Matrix.diagonal (fun k => (d k : R)) * A' := by
  obtain ⟨factors, hf, rfl⟩ := hA
  induction factors with
  | nil =>
    exact ⟨1, isElemProd_one, by simp⟩
  | cons T ts ih =>
    obtain ⟨i, j, c, hij, rfl⟩ := hf T (List.mem_cons_self ..)
    obtain ⟨A', hA', hcomm⟩ := ih (fun S hS => hf S (List.mem_cons_of_mem _ hS))
    let c' : R := ((d i)⁻¹ : Rˣ) * c * (d j : R)
    refine ⟨transv i j c' * A', isElemProd_mul (isElemProd_transv hij c') hA', ?_⟩
    calc
      transv i j c * ts.prod * Matrix.diagonal (fun k => (d k : R))
          = transv i j c * (ts.prod * Matrix.diagonal (fun k => (d k : R))) := by rw [mul_assoc]
      _ = transv i j c * (Matrix.diagonal (fun k => (d k : R)) * A') := by rw [hcomm]
      _ = (transv i j c * Matrix.diagonal (fun k => (d k : R))) * A' := by rw [← mul_assoc]
      _ = Matrix.diagonal (fun k => (d k : R)) * transv i j c' * A' := by
            rw [transv_mul_diagonal hij d c]
      _ = Matrix.diagonal (fun k => (d k : R)) * (transv i j c' * A') := by rw [mul_assoc]

private def swapMat {R : Type*} [Ring R] {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) R :=
  transv i j 1 * transv j i (-1) * transv i j 1

private theorem isElemProd_swap {R : Type*} [Ring R] {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    IsElemProd (swapMat i j : Matrix (Fin m) (Fin m) R) :=
  isElemProd_mul (isElemProd_mul (isElemProd_transv hij 1) (isElemProd_transv hij.symm (-1)))
    (isElemProd_transv hij 1)

private theorem isUnit_swap {R : Type*} [Ring R] {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    IsUnit (swapMat i j : Matrix (Fin m) (Fin m) R) :=
  ((isUnit_transv hij 1).mul (isUnit_transv hij.symm (-1))).mul (isUnit_transv hij 1)

private theorem swapMat_mul_row {R : Type*} [Ring R] {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (M : Matrix (Fin m) (Fin m) R) (b : Fin m) :
    ((swapMat i j : Matrix (Fin m) (Fin m) R) * M) i b = M j b := by
  simp only [swapMat, mul_assoc, transv_mul_apply, hij, hij.symm, if_true, if_false,
    add_zero, one_mul, neg_one_mul]
  abel

private theorem mul_swapMat_col {R : Type*} [Ring R] {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (M : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    (M * (swapMat j i : Matrix (Fin m) (Fin m) R)) a i = M a j := by
  simp only [swapMat, ← mul_assoc, mul_transv_apply, hij, hij.symm, if_true, if_false,
    add_zero, mul_one, mul_neg_one]
  abel

private def DiagBelow {R : Type*} [Ring R] {m : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ a b : Fin m, (a.val < k ∨ b.val < k) → a ≠ b → M a b = 0

private theorem diagBelow_transv_mul {R : Type*} [Ring R] {m : ℕ} {k : ℕ}
    {M : Matrix (Fin m) (Fin m) R} (hD : DiagBelow k M)
    {i j : Fin m} (hi : k ≤ i.val) (hj : k ≤ j.val) (c : R) :
    DiagBelow k (transv i j c * M) := by
  intro a b hab hne
  rw [transv_mul_apply, hD a b hab hne, zero_add]
  split_ifs with hai
  · subst hai
    have hbk : b.val < k := hab.resolve_left (by omega)
    have hjb : j ≠ b := fun h => by subst h; omega
    rw [hD j b (Or.inr hbk) hjb, mul_zero]
  · rfl

private theorem diagBelow_mul_transv {R : Type*} [Ring R] {m : ℕ} {k : ℕ}
    {M : Matrix (Fin m) (Fin m) R} (hD : DiagBelow k M)
    {i j : Fin m} (hi : k ≤ i.val) (hj : k ≤ j.val) (c : R) :
    DiagBelow k (M * transv i j c) := by
  intro a b hab hne
  rw [mul_transv_apply, hD a b hab hne, zero_add]
  split_ifs with hbj
  · subst hbj
    have hak : a.val < k := hab.resolve_right (by omega)
    have hai : a ≠ i := fun h => by subst h; omega
    rw [hD a i (Or.inl hak) hai, zero_mul]
  · rfl

private theorem diagBelow_swap_mul {R : Type*} [Ring R] {m : ℕ} {k : ℕ}
    {M : Matrix (Fin m) (Fin m) R} (hD : DiagBelow k M)
    {i j : Fin m} (hi : k ≤ i.val) (hj : k ≤ j.val) :
    DiagBelow k (swapMat i j * M) := by
  rw [swapMat, mul_assoc, mul_assoc]
  exact diagBelow_transv_mul (diagBelow_transv_mul (diagBelow_transv_mul hD hi hj 1) hj hi (-1)) hi hj 1

private theorem diagBelow_mul_swap {R : Type*} [Ring R] {m : ℕ} {k : ℕ}
    {M : Matrix (Fin m) (Fin m) R} (hD : DiagBelow k M)
    {i j : Fin m} (hi : k ≤ i.val) (hj : k ≤ j.val) :
    DiagBelow k (M * swapMat i j) := by
  rw [swapMat, ← mul_assoc, ← mul_assoc]
  exact diagBelow_mul_transv (diagBelow_mul_transv (diagBelow_mul_transv hD hi hj 1) hj hi (-1)) hi hj 1

private theorem exists_nonzero_ge {R : Type*} [Ring R] [Nontrivial R] {m : ℕ} {k : ℕ}
    (hk : k < m) {M : Matrix (Fin m) (Fin m) R} (hU : IsUnit M) (hD : DiagBelow k M) :
    ∃ i j : Fin m, k ≤ i.val ∧ k ≤ j.val ∧ M i j ≠ 0 := by
  let k' : Fin m := ⟨k, hk⟩
  by_contra hall
  push Not at hall
  obtain ⟨u, rfl⟩ := hU
  have h1 : ((u : Matrix (Fin m) (Fin m) R) * u.inv) k' k' = 1 := by
    rw [u.val_inv, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have h0 : ∑ j : Fin m, (u : Matrix (Fin m) (Fin m) R) k' j * u.inv j k' = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hjk : k ≤ j.val
    · rw [hall k' j le_rfl hjk, zero_mul]
    · have hne : k' ≠ j := fun h => by subst h; exact hjk le_rfl
      rw [hD k' j (Or.inr (by omega)) hne, zero_mul]
  exact one_ne_zero (h1.symm.trans h0)

private theorem clear_col_clean {R : Type*} [Ring R] {m : ℕ} (deg : R → ℕ)
    (hleft : ∀ a b : R, b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ deg r < deg b))
    {k : ℕ} (hk : k < m) :
    ∀ cnt : ℕ, ∀ M : Matrix (Fin m) (Fin m) R,
      IsUnit M → DiagBelow k M →
      M ⟨k, hk⟩ ⟨k, hk⟩ ≠ 0 →
      (Finset.univ.filter fun i : Fin m => k < i.val ∧ M i ⟨k, hk⟩ ≠ 0).card ≤ cnt →
      ∃ L : Matrix (Fin m) (Fin m) R,
        IsElemProd L ∧ IsUnit (L * M) ∧ DiagBelow k (L * M) ∧
        ((∃ i j : Fin m, k ≤ i.val ∧ k ≤ j.val ∧ (L * M) i j ≠ 0 ∧ deg ((L * M) i j) < deg (M ⟨k, hk⟩ ⟨k, hk⟩)) ∨
          ((L * M) ⟨k, hk⟩ ⟨k, hk⟩ = M ⟨k, hk⟩ ⟨k, hk⟩ ∧
            ∀ i : Fin m, k < i.val → (L * M) i ⟨k, hk⟩ = 0)) := by
  classical
  let k' : Fin m := ⟨k, hk⟩
  intro cnt
  induction cnt with
  | zero =>
    intro M hU hD hp hcnt
    refine ⟨1, isElemProd_one, by simpa using hU, by simpa using hD, Or.inr ⟨by simp, ?_⟩⟩
    intro i hi
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun i : Fin m => k < i.val ∧ M i k' ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, by simpa using hne⟩
    have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
    exact Nat.not_lt_zero _ (lt_of_lt_of_le hpos hcnt)
  | succ cnt ih =>
    intro M hU hD hp hcnt
    set S := Finset.univ.filter (fun i : Fin m => k < i.val ∧ M i k' ≠ 0)
    by_cases hS : S.Nonempty
    · obtain ⟨i0, hi0⟩ := hS
      obtain ⟨_, hi0_gt, hi0_ne⟩ := Finset.mem_filter.mp hi0
      have hik : i0 ≠ k' := fun h => by subst h; exact Nat.lt_irrefl k hi0_gt
      obtain ⟨q, r, hqr, hrem⟩ := hleft (M i0 k') (M k' k') hp
      let E : Matrix (Fin m) (Fin m) R := transv i0 k' (-q)
      let M1 : Matrix (Fin m) (Fin m) R := E * M
      have hM1_unit : IsUnit M1 := (isUnit_transv hik (-q)).mul hU
      have hM1_diag : DiagBelow k M1 := diagBelow_transv_mul hD (by omega) le_rfl (-q)
      have hM1_kk : M1 k' k' = M k' k' := by
        simp [M1, E, transv_mul_apply, hik.symm]
      have hM1_i0 : M1 i0 k' = r := by
        rw [show M1 i0 k' = M i0 k' + (-q) * M k' k' by simp [M1, E, transv_mul_apply]]
        rw [hqr, neg_mul]
        abel
      by_cases hr0 : r = 0
      · have hS1_sub : Finset.univ.filter (fun i : Fin m => k < i.val ∧ M1 i k' ≠ 0) ⊆ S.erase i0 := by
          intro i hi
          obtain ⟨_, hi_gt, hi_ne⟩ := Finset.mem_filter.mp hi
          have hii0 : i ≠ i0 := fun h => by subst h; exact hi_ne (hM1_i0.trans hr0)
          refine Finset.mem_erase.mpr ⟨hii0, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_gt, ?_⟩⟩
          have heq : M1 i k' = M i k' := by simp [M1, E, transv_mul_apply, hii0]
          rwa [← heq]
        have hcard1 : (Finset.univ.filter fun i : Fin m => k < i.val ∧ M1 i k' ≠ 0).card ≤ cnt := by
          have hle := Finset.card_le_card hS1_sub
          rw [Finset.card_erase_of_mem hi0] at hle
          omega
        obtain ⟨L1, hL1_el, hL1_u, hL1_d, hres⟩ := ih M1 hM1_unit hM1_diag (by rwa [hM1_kk]) hcard1
        refine ⟨L1 * E, isElemProd_mul hL1_el (isElemProd_transv hik (-q)),
          by simpa [M1, mul_assoc] using hL1_u, by simpa [M1, mul_assoc] using hL1_d, ?_⟩
        rcases hres with hdrop | ⟨hkk, hzero⟩
        · left
          rw [hM1_kk] at hdrop
          simpa [M1, mul_assoc] using hdrop
        · right
          rw [hM1_kk] at hkk
          exact ⟨by simpa [M1, mul_assoc] using hkk,
            by simpa [M1, mul_assoc] using hzero⟩
      · have hlt : deg r < deg (M k' k') := hrem.resolve_left hr0
        refine ⟨E, isElemProd_transv hik (-q), hM1_unit, hM1_diag, Or.inl ?_⟩
        exact ⟨i0, k', by omega, le_rfl, show M1 i0 k' ≠ 0 by rwa [hM1_i0],
          show deg (M1 i0 k') < deg (M k' k') by rwa [hM1_i0]⟩
    · refine ⟨1, isElemProd_one, by simpa using hU, by simpa using hD, Or.inr ⟨by simp, ?_⟩⟩
      intro i hi
      by_contra hne
      exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, by simpa using hne⟩⟩

private theorem clear_row_clean {R : Type*} [Ring R] {m : ℕ} (deg : R → ℕ)
    (hright : ∀ a b : R, b ≠ 0 → ∃ q r : R, a = b * q + r ∧ (r = 0 ∨ deg r < deg b))
    {k : ℕ} (hk : k < m) :
    ∀ cnt : ℕ, ∀ M : Matrix (Fin m) (Fin m) R,
      IsUnit M → DiagBelow k M →
      M ⟨k, hk⟩ ⟨k, hk⟩ ≠ 0 →
      (∀ i : Fin m, k < i.val → M i ⟨k, hk⟩ = 0) →
      (Finset.univ.filter fun j : Fin m => k < j.val ∧ M ⟨k, hk⟩ j ≠ 0).card ≤ cnt →
      ∃ Q : Matrix (Fin m) (Fin m) R,
        IsElemProd Q ∧ IsUnit (M * Q) ∧ DiagBelow k (M * Q) ∧
        ((∃ i j : Fin m, k ≤ i.val ∧ k ≤ j.val ∧ (M * Q) i j ≠ 0 ∧ deg ((M * Q) i j) < deg (M ⟨k, hk⟩ ⟨k, hk⟩)) ∨
          ((∀ i : Fin m, k < i.val → (M * Q) i ⟨k, hk⟩ = 0) ∧
           (∀ j : Fin m, k < j.val → (M * Q) ⟨k, hk⟩ j = 0))) := by
  classical
  let k' : Fin m := ⟨k, hk⟩
  intro cnt
  induction cnt with
  | zero =>
    intro M hU hD _ hcol hcnt
    refine ⟨1, isElemProd_one, by simpa using hU, by simpa using hD, Or.inr ⟨by simpa using hcol, ?_⟩⟩
    intro j hj
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun j : Fin m => k < j.val ∧ M k' j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, by simpa using hne⟩
    have hpos := Finset.card_pos.mpr ⟨j, hmem⟩
    exact Nat.not_lt_zero _ (lt_of_lt_of_le hpos hcnt)
  | succ cnt ih =>
    intro M hU hD hp hcol hcnt
    set S := Finset.univ.filter (fun j : Fin m => k < j.val ∧ M k' j ≠ 0)
    by_cases hS : S.Nonempty
    · obtain ⟨j0, hj0⟩ := hS
      obtain ⟨_, hj0_gt, hj0_ne⟩ := Finset.mem_filter.mp hj0
      have hkj : k' ≠ j0 := fun h => by subst h; exact Nat.lt_irrefl k hj0_gt
      obtain ⟨q, r, hqr, hrem⟩ := hright (M k' j0) (M k' k') hp
      let E : Matrix (Fin m) (Fin m) R := transv k' j0 (-q)
      let M1 : Matrix (Fin m) (Fin m) R := M * E
      have hM1_unit : IsUnit M1 := hU.mul (isUnit_transv hkj (-q))
      have hM1_diag : DiagBelow k M1 := diagBelow_mul_transv hD le_rfl (by omega) (-q)
      have hM1_col : ∀ i : Fin m, k < i.val → M1 i k' = 0 := by
        intro i hi
        have heq : M1 i k' = M i k' := by simp [M1, E, mul_transv_apply, hkj]
        rw [heq, hcol i hi]
      have hM1_kk : M1 k' k' = M k' k' := by
        simp [M1, E, mul_transv_apply, hkj]
      have hM1_j0 : M1 k' j0 = r := by
        rw [show M1 k' j0 = M k' j0 + M k' k' * (-q) by simp [M1, E, mul_transv_apply]]
        rw [hqr, mul_neg]
        abel
      by_cases hr0 : r = 0
      · have hS1_sub : Finset.univ.filter (fun j : Fin m => k < j.val ∧ M1 k' j ≠ 0) ⊆ S.erase j0 := by
          intro j hj
          obtain ⟨_, hj_gt, hj_ne⟩ := Finset.mem_filter.mp hj
          have hjj0 : j ≠ j0 := fun h => by subst h; exact hj_ne (hM1_j0.trans hr0)
          refine Finset.mem_erase.mpr ⟨hjj0, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_gt, ?_⟩⟩
          have heq : M1 k' j = M k' j := by simp [M1, E, mul_transv_apply, hjj0]
          rwa [← heq]
        have hcard1 : (Finset.univ.filter fun j : Fin m => k < j.val ∧ M1 k' j ≠ 0).card ≤ cnt := by
          have hle := Finset.card_le_card hS1_sub
          rw [Finset.card_erase_of_mem hj0] at hle
          omega
        obtain ⟨Q1, hQ1_el, hQ1_u, hQ1_d, hres⟩ :=
          ih M1 hM1_unit hM1_diag (by rwa [hM1_kk]) hM1_col hcard1
        refine ⟨E * Q1, isElemProd_mul (isElemProd_transv hkj (-q)) hQ1_el,
          by simpa [M1, mul_assoc] using hQ1_u, by simpa [M1, mul_assoc] using hQ1_d, ?_⟩
        rcases hres with hdrop | ⟨hcol', hrow'⟩
        · left
          rw [hM1_kk] at hdrop
          simpa [M1, mul_assoc] using hdrop
        · right
          exact ⟨by simpa [M1, mul_assoc] using hcol', by simpa [M1, mul_assoc] using hrow'⟩
      · have hlt : deg r < deg (M k' k') := hrem.resolve_left hr0
        refine ⟨E, isElemProd_transv hkj (-q), hM1_unit, hM1_diag, Or.inl ?_⟩
        exact ⟨k', j0, le_rfl, by omega, show M1 k' j0 ≠ 0 by rwa [hM1_j0],
          show deg (M1 k' j0) < deg (M k' k') by rwa [hM1_j0]⟩
    · refine ⟨1, isElemProd_one, by simpa using hU, by simpa using hD, Or.inr ⟨by simpa using hcol, ?_⟩⟩
      intro j hj
      by_contra hne
      exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, by simpa using hne⟩⟩

private theorem advance_step_of_deg {R : Type*} [Ring R] {m : ℕ} (deg : R → ℕ)
    (hleft : ∀ a b : R, b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ deg r < deg b))
    (hright : ∀ a b : R, b ≠ 0 → ∃ q r : R, a = b * q + r ∧ (r = 0 ∨ deg r < deg b))
    {k : ℕ} (hk : k < m) :
    ∀ N : ℕ, ∀ M : Matrix (Fin m) (Fin m) R,
      IsUnit M → DiagBelow k M →
      (∃ i j : Fin m, k ≤ i.val ∧ k ≤ j.val ∧ M i j ≠ 0 ∧ deg (M i j) ≤ N) →
      ∃ L Q : Matrix (Fin m) (Fin m) R,
        IsElemProd L ∧ IsElemProd Q ∧ IsUnit (L * M * Q) ∧ DiagBelow (k + 1) (L * M * Q) := by
  let k' : Fin m := ⟨k, hk⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro M hU hD ⟨i0, j0, hi0, hj0, hne0, hdeg0⟩
    -- Step 1: move (i0, j0) to (k', k') without changing sign
    have hmove : ∃ L0 Q0 : Matrix (Fin m) (Fin m) R,
        IsElemProd L0 ∧ IsElemProd Q0 ∧ IsUnit (L0 * M * Q0) ∧ DiagBelow k (L0 * M * Q0) ∧
        (L0 * M * Q0) k' k' = M i0 j0 := by
      have hrow : ∃ L0 : Matrix (Fin m) (Fin m) R,
          IsElemProd L0 ∧ IsUnit (L0 * M) ∧ DiagBelow k (L0 * M) ∧ (L0 * M) k' j0 = M i0 j0 := by
        by_cases hik : k' = i0
        · subst hik
          exact ⟨1, isElemProd_one, by simpa using hU, by simpa using hD, by simp⟩
        · exact ⟨swapMat k' i0, isElemProd_swap hik, (isUnit_swap hik).mul hU,
            diagBelow_swap_mul hD le_rfl hi0, swapMat_mul_row hik M j0⟩
      obtain ⟨L0, hL0_el, hL0_u, hL0_d, hL0_eq⟩ := hrow
      by_cases hjk : k' = j0
      · subst hjk
        exact ⟨L0, 1, hL0_el, isElemProd_one, by simpa using hL0_u, by simpa using hL0_d, by simpa using hL0_eq⟩
      · refine ⟨L0, swapMat j0 k', hL0_el, isElemProd_swap (Ne.symm hjk),
          hL0_u.mul (isUnit_swap (Ne.symm hjk)),
          diagBelow_mul_swap hL0_d hj0 le_rfl, ?_⟩
        rw [mul_swapMat_col hjk (L0 * M) k', hL0_eq]
    obtain ⟨L0, Q0, hL0_el, hQ0_el, hM0_u, hM0_d, hM0_kk⟩ := hmove
    set M0 := L0 * M * Q0
    have hM0_ne : M0 k' k' ≠ 0 := by rwa [hM0_kk]
    obtain ⟨L1, hL1_el, hM1_u, hM1_d, hcol_res⟩ :=
      clear_col_clean deg hleft hk m M0 hM0_u hM0_d hM0_ne
        ((Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin m)))
    rcases hcol_res with ⟨i1, j1, hi1, hj1, hne1, hlt1⟩ | ⟨hM1_kk, hM1_col⟩
    · have hltN : deg ((L1 * M0) i1 j1) < N := by
        rw [hM0_kk] at hlt1
        omega
      obtain ⟨L2, Q2, hL2_el, hQ2_el, hM2_u, hM2_d⟩ :=
        ih (deg ((L1 * M0) i1 j1)) hltN (L1 * M0) hM1_u hM1_d ⟨i1, j1, hi1, hj1, hne1, le_rfl⟩
      refine ⟨L2 * L1 * L0, Q0 * Q2,
        isElemProd_mul (isElemProd_mul hL2_el hL1_el) hL0_el,
        isElemProd_mul hQ0_el hQ2_el, ?_, ?_⟩
      · simpa [M0, mul_assoc] using hM2_u
      · simpa [M0, mul_assoc] using hM2_d
    · set M1 := L1 * M0
      obtain ⟨Q1, hQ1_el, hM2_u, hM2_d, hrow_res⟩ :=
        clear_row_clean deg hright hk m M1 hM1_u hM1_d (by rwa [hM1_kk]) hM1_col
          ((Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin m)))
      rcases hrow_res with ⟨i2, j2, hi2, hj2, hne2, hlt2⟩ | ⟨hM2_col, hM2_row⟩
      · have hltN : deg ((M1 * Q1) i2 j2) < N := by
          rw [hM1_kk, hM0_kk] at hlt2
          omega
        obtain ⟨L2, Q2, hL2_el, hQ2_el, hM3_u, hM3_d⟩ :=
          ih (deg ((M1 * Q1) i2 j2)) hltN (M1 * Q1) hM2_u hM2_d ⟨i2, j2, hi2, hj2, hne2, le_rfl⟩
        refine ⟨L2 * L1 * L0, Q0 * Q1 * Q2,
          isElemProd_mul (isElemProd_mul hL2_el hL1_el) hL0_el,
          isElemProd_mul (isElemProd_mul hQ0_el hQ1_el) hQ2_el, ?_, ?_⟩
        · simpa [M1, M0, mul_assoc] using hM3_u
        · simpa [M1, M0, mul_assoc] using hM3_d
      · refine ⟨L1 * L0, Q0 * Q1, isElemProd_mul hL1_el hL0_el, isElemProd_mul hQ0_el hQ1_el,
          by simpa [M1, M0, mul_assoc] using hM2_u, ?_⟩
        have hD_next : DiagBelow (k + 1) (M1 * Q1) := by
          intro a b hab hne
          by_cases habk : a.val < k ∨ b.val < k
          · exact hM2_d a b habk hne
          · push Not at habk
            rcases hab with hak1 | hbk1
            · have hak : a = k' := Fin.ext (show a.val = k by omega)
              subst hak
              have hbk : k < b.val := by
                have hne_val : k ≠ b.val := fun h => hne (Fin.ext h)
                omega
              exact hM2_row b hbk
            · have hbk : b = k' := Fin.ext (show b.val = k by omega)
              subst hbk
              have hak : k < a.val := by
                have hne_val : a.val ≠ k := fun h => hne (Fin.ext h)
                omega
              exact hM2_col a hak
        simpa [M1, M0, mul_assoc] using hD_next

private theorem diagonalize_prefix {R : Type*} [Ring R] [Nontrivial R] {m : ℕ} (deg : R → ℕ)
    (hleft : ∀ a b : R, b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ deg r < deg b))
    (hright : ∀ a b : R, b ≠ 0 → ∃ q r : R, a = b * q + r ∧ (r = 0 ∨ deg r < deg b))
    (X : Matrix (Fin m) (Fin m) R) (hX : IsUnit X) :
    ∀ k ≤ m, ∃ L Q : Matrix (Fin m) (Fin m) R,
      IsElemProd L ∧ IsElemProd Q ∧ IsUnit (L * X * Q) ∧ DiagBelow k (L * X * Q) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, 1, isElemProd_one, isElemProd_one, by simpa using hX, ?_⟩
    intro a b hab
    omega
  | succ k ih =>
    intro hk1
    obtain ⟨L1, Q1, hL1, hQ1, hU1, hD1⟩ := ih (by omega)
    obtain ⟨i0, j0, hi0, hj0, hne0⟩ := exists_nonzero_ge (by omega) hU1 hD1
    obtain ⟨L2, Q2, hL2, hQ2, hU2, hD2⟩ :=
      advance_step_of_deg deg hleft hright (by omega) (deg ((L1 * X * Q1) i0 j0))
        (L1 * X * Q1) hU1 hD1 ⟨i0, j0, hi0, hj0, hne0, le_rfl⟩
    refine ⟨L2 * L1, Q1 * Q2, isElemProd_mul hL2 hL1, isElemProd_mul hQ1 hQ2, ?_, ?_⟩
    · simpa [mul_assoc] using hU2
    · simpa [mul_assoc] using hD2

private theorem factor_of_euclidean {R : Type*} [Ring R] [Nontrivial R] {m : ℕ} (deg : R → ℕ)
    (hleft : ∀ a b : R, b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ deg r < deg b))
    (hright : ∀ a b : R, b ≠ 0 → ∃ q r : R, a = b * q + r ∧ (r = 0 ∨ deg r < deg b))
    (X : (Matrix (Fin m) (Fin m) R)ˣ) :
    ∃ (d : Fin m → Rˣ) (factors : List (Matrix (Fin m) (Fin m) R)),
      (∀ T ∈ factors, IsTransv T) ∧
      (X : Matrix (Fin m) (Fin m) R) = Matrix.diagonal (fun i => (d i : R)) * factors.prod := by
  obtain ⟨L, Q, hL, hQ, hU, hD⟩ :=
    diagonalize_prefix deg hleft hright (X : Matrix (Fin m) (Fin m) R) X.isUnit m le_rfl
  set D : Matrix (Fin m) (Fin m) R := L * (X : Matrix (Fin m) (Fin m) R) * Q
  have hD_diag : D = Matrix.diagonal (fun i => D i i) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, hD a b (Or.inl a.isLt) hab]
  obtain ⟨uD, huD⟩ := hU
  have hdiag_unit : ∀ i : Fin m, IsUnit (D i i) := by
    intro i
    have hmul1 : (D * uD.inv) i i = 1 := by
      rw [← huD, uD.val_inv, Matrix.one_apply_eq]
    have hmul2 : (uD.inv * D) i i = 1 := by
      rw [← huD, uD.inv_val, Matrix.one_apply_eq]
    rw [hD_diag, Matrix.diagonal_mul] at hmul1
    rw [hD_diag, Matrix.mul_diagonal] at hmul2
    exact ⟨⟨D i i, uD.inv i i, hmul1, hmul2⟩, rfl⟩
  choose d hd using hdiag_unit
  have hD_eq : D = Matrix.diagonal (fun i => (d i : R)) := by
    rw [hD_diag]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [hd a]
    · simp [hab]
  obtain ⟨Linv, hLinv_el, hLinv_L, _⟩ := isElemProd_inv hL
  obtain ⟨Qinv, hQinv_el, _, hQ_Qinv⟩ := isElemProd_inv hQ
  obtain ⟨L', hL'_el, hcomm⟩ := isElemProd_mul_diagonal d hLinv_el
  have hprod_el : IsElemProd (L' * Qinv) := isElemProd_mul hL'_el hQinv_el
  obtain ⟨factors, hfactors, hprod⟩ := hprod_el
  refine ⟨d, factors, hfactors, ?_⟩
  rw [← hprod]
  calc
    (X : Matrix (Fin m) (Fin m) R)
        = (Linv * L) * (X : Matrix (Fin m) (Fin m) R) * (Q * Qinv) := by
            rw [hLinv_L, hQ_Qinv, one_mul, mul_one]
    _ = Linv * (L * (X : Matrix (Fin m) (Fin m) R) * Q) * Qinv := by simp [mul_assoc]
    _ = Linv * Matrix.diagonal (fun i => (d i : R)) * Qinv := by rw [← hD_eq]
    _ = Matrix.diagonal (fun i => (d i : R)) * L' * Qinv := by rw [hcomm]
    _ = Matrix.diagonal (fun i => (d i : R)) * (L' * Qinv) := by rw [mul_assoc]

private theorem poly_left_div {D : Type*} [DivisionRing D] :
    ∀ a b : Polynomial D, b ≠ 0 →
      ∃ q r : Polynomial D, a = q * b + r ∧ (r = 0 ∨ r.natDegree < b.natDegree) := by
  intro a b hb
  suffices h : ∀ N : ℕ, ∀ a : Polynomial D, a.natDegree ≤ N →
      ∃ q r : Polynomial D, a = q * b + r ∧ (r = 0 ∨ r.natDegree < b.natDegree) from
    h a.natDegree a le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a haN
    by_cases ha0 : a = 0
    · exact ⟨0, 0, by simp [ha0], Or.inl rfl⟩
    by_cases hlt : a.natDegree < b.natDegree
    · exact ⟨0, a, by simp, Or.inr hlt⟩
    have hle : b.natDegree ≤ a.natDegree := by omega
    let k : ℕ := a.natDegree - b.natDegree
    let c : D := a.leadingCoeff * b.leadingCoeff⁻¹
    let term : Polynomial D := Polynomial.C c * Polynomial.X ^ k
    let a' : Polynomial D := a - term * b
    have hcoeff_zero : ∀ n : ℕ, a.natDegree ≤ n → a'.coeff n = 0 := by
      intro n hn
      have hnk : k ≤ n := by omega
      have hsplit : n = (n - k) + k := (Nat.sub_add_cancel hnk).symm
      have hterm_coeff : (term * b).coeff n = c * b.coeff (n - k) := by
        rw [show term * b = Polynomial.C c * (Polynomial.X ^ k * b) by simp [term, mul_assoc]]
        rw [Polynomial.coeff_C_mul]
        congr 1
        rw [hsplit, Polynomial.coeff_X_pow_mul']
        simp
      rw [show a'.coeff n = a.coeff n - (term * b).coeff n by simp [a'], hterm_coeff]
      by_cases hneq : n = a.natDegree
      · subst hneq
        have hsub : a.natDegree - k = b.natDegree := by omega
        rw [hsub, Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
        have hb_lc : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb
        simp [c, mul_assoc, inv_mul_cancel₀ hb_lc]
      · have hgt : a.natDegree < n := by omega
        have hgtb : b.natDegree < n - k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
          Polynomial.coeff_eq_zero_of_natDegree_lt hgtb, mul_zero, sub_zero]
    by_cases ha'0 : a' = 0
    · refine ⟨term, 0, ?_, Or.inl rfl⟩
      rw [add_zero]
      exact sub_eq_zero.mp ha'0
    · have ha'_lt : a'.natDegree < a.natDegree := by
        by_contra hge
        have hlc := hcoeff_zero a'.natDegree (by omega)
        exact Polynomial.leadingCoeff_ne_zero.mpr ha'0 hlc
      obtain ⟨q', r, hqr, hrem⟩ := ih a'.natDegree (by omega) a' le_rfl
      refine ⟨term + q', r, ?_, hrem⟩
      have : a = term * b + a' := by dsimp [a']; abel
      rw [this, hqr, add_mul, add_assoc]

private theorem poly_right_div {D : Type*} [DivisionRing D] :
    ∀ a b : Polynomial D, b ≠ 0 →
      ∃ q r : Polynomial D, a = b * q + r ∧ (r = 0 ∨ r.natDegree < b.natDegree) := by
  intro a b hb
  suffices h : ∀ N : ℕ, ∀ a : Polynomial D, a.natDegree ≤ N →
      ∃ q r : Polynomial D, a = b * q + r ∧ (r = 0 ∨ r.natDegree < b.natDegree) from
    h a.natDegree a le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a haN
    by_cases ha0 : a = 0
    · exact ⟨0, 0, by simp [ha0], Or.inl rfl⟩
    by_cases hlt : a.natDegree < b.natDegree
    · exact ⟨0, a, by simp, Or.inr hlt⟩
    have hle : b.natDegree ≤ a.natDegree := by omega
    let k : ℕ := a.natDegree - b.natDegree
    let c : D := b.leadingCoeff⁻¹ * a.leadingCoeff
    let term : Polynomial D := Polynomial.C c * Polynomial.X ^ k
    let a' : Polynomial D := a - b * term
    have hcoeff_zero : ∀ n : ℕ, a.natDegree ≤ n → a'.coeff n = 0 := by
      intro n hn
      have hnk : k ≤ n := by omega
      have hsplit : n = (n - k) + k := (Nat.sub_add_cancel hnk).symm
      have hterm_coeff : (b * term).coeff n = b.coeff (n - k) * c := by
        rw [show b * term = (b * Polynomial.C c) * Polynomial.X ^ k by simp [term, mul_assoc]]
        rw [hsplit, Polynomial.coeff_mul_X_pow']
        simp [Polynomial.coeff_mul_C]
      rw [show a'.coeff n = a.coeff n - (b * term).coeff n by simp [a'], hterm_coeff]
      by_cases hneq : n = a.natDegree
      · subst hneq
        have hsub : a.natDegree - k = b.natDegree := by omega
        rw [hsub, Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
        have hb_lc : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb
        simp [c, ← mul_assoc, mul_inv_cancel₀ hb_lc]
      · have hgt : a.natDegree < n := by omega
        have hgtb : b.natDegree < n - k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
          Polynomial.coeff_eq_zero_of_natDegree_lt hgtb, zero_mul, sub_zero]
    by_cases ha'0 : a' = 0
    · refine ⟨term, 0, ?_, Or.inl rfl⟩
      rw [add_zero]
      exact sub_eq_zero.mp ha'0
    · have ha'_lt : a'.natDegree < a.natDegree := by
        by_contra hge
        have hlc := hcoeff_zero a'.natDegree (by omega)
        exact Polynomial.leadingCoeff_ne_zero.mpr ha'0 hlc
      obtain ⟨q', r, hqr, hrem⟩ := ih a'.natDegree (by omega) a' le_rfl
      refine ⟨term + q', r, ?_, hrem⟩
      have : a = b * term + a' := by dsimp [a']; abel
      rw [this, hqr, mul_add, add_assoc]

end MO258124R1H1

theorem OMA.solution : OMA.R_mo_258124_R1.H1 := by
  intro D _ n m hn _ X
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact MO258124R1H1.factor_of_euclidean (R := D) (fun _ : D => 0)
      (fun a b hb => ⟨a * b⁻¹, 0, by simp [mul_assoc, inv_mul_cancel₀ hb], Or.inl rfl⟩)
      (fun a b hb => ⟨b⁻¹ * a, 0, by simp [← mul_assoc, mul_inv_cancel₀ hb], Or.inl rfl⟩) X
  · exact MO258124R1H1.factor_of_euclidean (R := Polynomial D) Polynomial.natDegree
      MO258124R1H1.poly_left_div MO258124R1H1.poly_right_div X
