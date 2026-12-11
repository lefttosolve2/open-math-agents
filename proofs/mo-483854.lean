import OMAStatements.S_mo_483854
import Mathlib

-- Problem: mo-483854
-- Upstream: https://mathoverflow.net/questions/483854
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_483854

open OMA.S_mo_483854
open Matrix

theorem quad_zero {n : ℕ} {K : Type} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (h : IsAlt A) (v : Fin n → K)
    (s : Finset (Fin n)) : ∑ i ∈ s, ∑ j ∈ s, v i * A i j * v j = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha, Finset.sum_add_distrib, ih, add_zero, h.2 a, mul_zero, zero_mul, zero_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [h.1 j a]
    ring

theorem act_entry {n : ℕ} {K : Type} [CommRing K]
    (g A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    congAct g A i j = ∑ q, ∑ p, g i p * A p q * g j q := by
  simp [congAct, Matrix.mul_apply, Finset.sum_mul]

theorem alt_act {n : ℕ} {K : Type} [CommRing K]
    (g A : Matrix (Fin n) (Fin n) K) (h : IsAlt A) : IsAlt (congAct g A) := by
  constructor
  · intro i j
    rw [act_entry, act_entry, Finset.sum_comm (f := fun q p => g i p * A p q * g j q)]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [h.1 p q]
    ring
  · intro i
    rw [act_entry, Finset.sum_comm]
    exact quad_zero A h (g i) Finset.univ

theorem pairing_trace {n : ℕ} {K : Type} [CommRing K]
    (A B : Matrix (Fin n) (Fin n) K) : altPairing A B = trace (A * B.transpose) := by
  simp [altPairing, trace, Matrix.mul_apply]

theorem twice_choose (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rw [mul_comm 2, Nat.div_mul_cancel n.even_mul_pred_self.two_dvd]

theorem dim_cast (n : ℕ) (hn : 1 ≤ n) :
    2 * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  calc
    _ = ((2 * (n * (n - 1) / 2) : ℕ) : ℤ) := by simp only [Nat.cast_mul, Nat.cast_ofNat]
    _ = _ := by rw [twice_choose, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]

theorem positive_bound (n k : ℕ) (hn : 6 ≤ n) (hk : 3 ≤ k)
    (hd : k + 3 ≤ n * (n - 1) / 2) : 1 ≤ naiveModuliBound n k := by
  have he := dim_cast n (by omega)
  have hkn : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hdn : (k : ℤ) + 3 ≤ ((n * (n - 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hd
  have hnn : (6 : ℤ) ≤ n := by exact_mod_cast hn
  have hp := mul_nonneg (sub_nonneg.mpr hkn) (sub_nonneg.mpr hdn)
  have hp' : (0 : ℤ) ≤ (n - 6 : ℤ) * (n + 3 : ℤ) := by
    apply mul_nonneg <;> omega
  unfold naiveModuliBound
  nlinarith

theorem symp_blocks {r : ℕ} {K : Type} [CommRing K]
    (A B C D L : Matrix (Fin r) (Fin r) K) :
    lieCong (Matrix.fromBlocks A B C D) (Matrix.fromBlocks 0 L (-L) 0) =
      Matrix.fromBlocks (-(B * L) + L * B.transpose) (A * L + L * D.transpose)
      (-(D * L) + -(L * A.transpose)) (C * L + -(L * C.transpose)) := by
  simp [lieCong, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_add]

theorem symp_iff {r : ℕ} {K : Type} [CommRing K] (c : K)
    (A B C D : Matrix (Fin r) (Fin r) K) :
    lieCong (Matrix.fromBlocks A B C D) (sympJ r K) = c • sympJ r K ↔
      (B.transpose = B ∧ C.transpose = C ∧ A + D.transpose = c • 1) := by
  rw [sympJ, symp_blocks, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
  simp only [mul_one, one_mul, smul_zero, smul_neg]
  constructor
  · rintro ⟨hB, hAD, _, hC⟩
    exact ⟨by simpa [neg_add_eq_sub, sub_eq_zero] using hB, by simpa [← sub_eq_add_neg, sub_eq_zero, eq_comm] using hC, hAD⟩
  · rintro ⟨hB, hC, hAD⟩
    refine ⟨by rw [hB]; simp, hAD, ?_, by rw [hC]; simp⟩
    have h := congrArg Matrix.transpose hAD
    simp at h
    rw [← neg_add, add_comm D A.transpose, h]

theorem mob_diff (K : Type) [Field K] (a b c d x y : K)
    (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0) :
    (a * x + b) / (c * x + d) - (a * y + b) / (c * y + d) =
      (a * d - b * c) * (x - y) / ((c * x + d) * (c * y + d)) := by
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

theorem mob_cr (K : Type) [Field K] (a b c d x₁ x₂ x₃ x₄ : K)
    (hd : a * d - b * c ≠ 0) (h1 : c * x₁ + d ≠ 0) (h2 : c * x₂ + d ≠ 0)
    (h3 : c * x₃ + d ≠ 0) (h4 : c * x₄ + d ≠ 0) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) :
    crossRatio ((a * x₁ + b) / (c * x₁ + d)) ((a * x₂ + b) / (c * x₂ + d))
      ((a * x₃ + b) / (c * x₃ + d)) ((a * x₄ + b) / (c * x₄ + d)) =
    crossRatio x₁ x₂ x₃ x₄ := by
  unfold crossRatio
  rw [mob_diff K a b c d x₁ x₃ h1 h3, mob_diff K a b c d x₂ x₄ h2 h4,
    mob_diff K a b c d x₁ x₄ h1 h4, mob_diff K a b c d x₂ x₃ h2 h3]
  have hn14 := sub_ne_zero.mpr h14
  have hn23 := sub_ne_zero.mpr h23
  field_simp

theorem realize (K : Type) [Field K] (r : ℕ) (t : Fin (r - 3) → K)
    (h2 : (2 : K) ≠ 0) (ht : ∀ j, t j + 1 ≠ 0) :
    ∃ (lam : Fin r → K),
      ∀ (j : Fin (r - 3)) (h0 : 0 < r) (h1 : 1 < r) (h2' : 2 < r) (hj : j.val + 3 < r),
        crossRatio (lam ⟨0, h0⟩) (lam ⟨1, h1⟩) (lam ⟨2, h2'⟩) (lam ⟨j.val + 3, hj⟩) = t j := by
  let lam : Fin r → K := fun i =>
    if i.val = 0 then 0 else if i.val = 1 then 2 else if i.val = 2 then 1
    else if h : 3 ≤ i.val then 2 / (t ⟨i.val - 3, by omega⟩ + 1) else 0
  refine ⟨lam, ?_⟩
  intro j h0 h1 h2' hj
  have h03 : j.val + 3 ≠ 0 := by omega
  have h13 : j.val + 3 ≠ 1 := by omega
  have h23 : j.val + 3 ≠ 2 := by omega
  have h33 : 3 ≤ j.val + 3 := by omega
  have e : (⟨j.val + 3 - 3, by omega⟩ : Fin (r - 3)) = j := by
    apply Fin.ext
    simp
  have v0 : lam ⟨0, h0⟩ = 0 := by norm_num [lam]
  have v1 : lam ⟨1, h1⟩ = 2 := by norm_num [lam]
  have v2 : lam ⟨2, h2'⟩ = 1 := by norm_num [lam]
  have vj : lam ⟨j.val + 3, hj⟩ = 2 / (t j + 1) := by
    simp only [lam, h03, h13, h23, h33, if_false, dite_true, e]
  rw [v0, v1, v2, vj]
  unfold crossRatio
  have h := ht j
  have hv : 2 / (t j + 1) ≠ 0 := div_ne_zero h2 h
  field_simp [h, h2]
  ring

theorem lie_entry {r : ℕ} {K : Type} [CommRing K]
    (lam : Fin r → K) (A B C D : Matrix (Fin r) (Fin r) K) :
    lieCong (Matrix.fromBlocks A B C D) (pencilB lam) = 0 ↔
    ∀ i j : Fin r, (-B i j * lam j + lam i * B j i = 0) ∧
      (A i j * lam j + lam i * D j i = 0) ∧
      (-D i j * lam j - lam i * A j i = 0) ∧
      (C i j * lam j - lam i * C j i = 0) := by
  rw [pencilB, symp_blocks, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  simp only [← Matrix.ext_iff, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, neg_mul, sub_eq_add_neg]
  constructor
  · rintro ⟨hB, hAD, hDA, hC⟩ i j
    exact ⟨hB i j, hAD i j, hDA i j, hC i j⟩
  · intro h
    exact ⟨fun i j => (h i j).1, fun i j => (h i j).2.1,
      fun i j => (h i j).2.2.1, fun i j => (h i j).2.2.2⟩

theorem stabilizer {r : ℕ} {K : Type} [CommRing K] [IsDomain K]
    (lam : Fin r → K) (A B C D : Matrix (Fin r) (Fin r) K)
    (hl : ∀ i j : Fin r, i ≠ j → lam i ≠ lam j) :
    ((lieCong (Matrix.fromBlocks A B C D) (sympJ r K) = 0 ∧
      lieCong (Matrix.fromBlocks A B C D) (pencilB lam) = 0) ↔
    ((∀ i j : Fin r, i ≠ j → A i j = 0 ∧ B i j = 0 ∧ C i j = 0 ∧ D i j = 0) ∧
      (∀ i : Fin r, D i i = -A i i))) := by
  have hs := symp_iff (0 : K) A B C D
  simp only [zero_smul] at hs
  rw [hs, lie_entry]
  constructor
  · rintro ⟨⟨hB, hC, hAD⟩, h⟩
    have hB' (i j : Fin r) : B j i = B i j := congrArg (fun M : Matrix (Fin r) (Fin r) K => M i j) hB
    have hC' (i j : Fin r) : C j i = C i j := congrArg (fun M : Matrix (Fin r) (Fin r) K => M i j) hC
    have hAD' (i j : Fin r) : A i j + D j i = 0 :=
      by simpa only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] using
        congrArg (fun M : Matrix (Fin r) (Fin r) K => M i j) hAD
    have cancel (i j : Fin r) (hij : i ≠ j) (v : K) (hv : (lam i - lam j) * v = 0) : v = 0 :=
      (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr (hl i j hij))
    refine ⟨?_, fun i => by linear_combination hAD' i i⟩
    intro i j hij
    obtain ⟨hb, ha, hd, hc⟩ := h i j
    have a0 : A i j = 0 := by
      apply cancel i j hij
      linear_combination -ha + lam i * hAD' i j
    have b0 : B i j = 0 := by
      apply cancel i j hij
      linear_combination hb - lam i * hB' i j
    have c0 : C i j = 0 := by
      apply cancel i j hij
      linear_combination -hc - lam i * hC' i j
    have d0 : D i j = 0 := by
      apply cancel i j hij
      linear_combination hd + lam i * hAD' j i
    exact ⟨a0, b0, c0, d0⟩
  · rintro ⟨hoff, hdiag⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · ext i j
      by_cases hij : i = j
      · subst j; rfl
      · simp [Matrix.transpose_apply, (hoff i j hij).2.1, (hoff j i (Ne.symm hij)).2.1]
    · ext i j
      by_cases hij : i = j
      · subst j; rfl
      · simp [Matrix.transpose_apply, (hoff i j hij).2.2.1, (hoff j i (Ne.symm hij)).2.2.1]
    · ext i j
      by_cases hij : i = j
      · subst j; simp [hdiag]
      · simp [(hoff i j hij).1, (hoff j i (Ne.symm hij)).2.2.2]
    · intro i j
      by_cases hij : i = j
      · subst j
        rw [hdiag]
        exact ⟨by ring, by ring, by ring, by ring⟩
      · obtain ⟨ha, hb, hc, hd⟩ := hoff i j hij
        obtain ⟨ha', hb', hc', hd'⟩ := hoff j i (Ne.symm hij)
        simp [ha, hb, hc, hd, ha', hb', hc', hd']

end OMA.Aux_mo_483854

open OMA.S_mo_483854 OMA.Aux_mo_483854 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_483854.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n K _ g h A
    refine ⟨alt_act g A, ?_, ?_⟩
    · simp [congAct]
    · simp [congAct, Matrix.transpose_mul, mul_assoc]
  · intro n K _ c A
    simp [congAct, lieCong, smul_smul, Matrix.transpose_smul,
      two_mul, add_smul]
  · intro n K _ g A B
    rw [pairing_trace, pairing_trace]
    simp only [congAct, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [mul_assoc]
    rw [Matrix.trace_mul_comm g]
    simp only [mul_assoc]
  · intro n
    have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
    rw [Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right] at h
    change 2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = _
    rw [h, twice_choose]
  · intro n k hk
    unfold naiveModuliBound
    push_cast [Nat.cast_sub hk]
    ring
  · exact positive_bound
  · refine ⟨by decide, ?_, ?_⟩
    · intro n hn
      have h := dim_cast n (by omega)
      have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
      unfold naiveModuliBound
      generalize hm : ((n * (n - 1) / 2 : ℕ) : ℤ) = m at h ⊢
      norm_num
      nlinarith [sq_nonneg (n : ℤ)]
    · intro n hn
      have h := dim_cast n (by omega)
      have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
      unfold naiveModuliBound
      generalize hm : ((n * (n - 1) / 2 : ℕ) : ℤ) = m at h ⊢
      norm_num
      nlinarith [sq_nonneg (n : ℤ)]
  · intro r K _ c A B C D
    exact symp_iff c A B C D
  · intro n K _ A Ai B g gi hA hAi hg hgi
    dsimp only [congAct]
    have hgt := congrArg Matrix.transpose hg
    have hgit := congrArg Matrix.transpose hgi
    simp [Matrix.transpose_mul] at hgt hgit
    refine ⟨?_, ?_, ?_⟩
    · simp only [mul_assoc, ← mul_assoc g.transpose gi.transpose, hgit, one_mul, ← mul_assoc A Ai, hA, hg]
    · simp only [mul_assoc, ← mul_assoc gi g, hgi, one_mul, ← mul_assoc Ai A, hAi, hgt]
    · simp only [mul_assoc, ← mul_assoc gi g, hgi, one_mul]
  · intro r K _ lam
    simp [sympJ, pencilB, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]
  · exact mob_cr
  · exact realize
  · intro r K _ _ lam A B C D _ hl
    exact stabilizer lam A B C D hl
