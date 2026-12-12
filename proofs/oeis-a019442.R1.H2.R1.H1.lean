import OMAReductions.R_oeis_a019442_R1_H2_R1
import Mathlib

open scoped BigOperators Kronecker
open Matrix OMA.S_oeis_a019442

namespace OMA.Proof_oeis_a019442_Paley

private lemma quad_correlation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (x y : F) :
    (∑ t : F, quadraticChar F (x - t) * quadraticChar F (y - t)) =
      if x = y then (Fintype.card F : ℤ) - 1 else -1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have hterm : ∀ t : F,
        quadraticChar F (x - t) * quadraticChar F (x - t) =
          1 - (if t = x then (1 : ℤ) else 0) := by
      intro t
      by_cases ht : t = x
      · subst ht; simp
      · have hne : x - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
        have hsq := quadraticChar_sq_one hne
        rw [if_neg ht, sub_zero, ← sq, hsq]
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp
  · rw [if_neg hxy]
    have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
    let e : F ≃ F := ((Equiv.subLeft y).trans (Equiv.divLeft₀ (x - y) hd)).trans (Equiv.addLeft 1)
    have he : ∀ t : F, e t = 1 + (x - y) / (y - t) := fun _ => rfl
    have hterm : ∀ t : F,
        quadraticChar F (x - t) * quadraticChar F (y - t) =
          quadraticChar F (e t) - (if t = y then (1 : ℤ) else 0) := by
      intro t
      by_cases ht : t = y
      · subst ht
        simp [he]
      · have hyt : y - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
        have hsplit : (x - t) * (y - t) = e t * (y - t) ^ 2 := by
          rw [he]
          field_simp [hyt]
          ring
        rw [← map_mul, hsplit, map_mul, quadraticChar_sq_one' hyt, mul_one, if_neg ht, sub_zero]
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [e.sum_comp (quadraticChar F), quadraticChar_sum_zero hF]
    simp

private lemma reindex_hasHadamard {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hcard : Fintype.card α = m) (H : Matrix α α ℤ)
    (hpm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (horth : H * Hᵀ = (m : ℤ) • (1 : Matrix α α ℤ)) :
    HasHadamard m := by
  let e : Fin m ≃ α := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  refine ⟨H.submatrix e e, fun i j => hpm (e i) (e j), ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, horth]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    e.injective.eq_iff]

private lemma paleyI_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    {m : ℕ} (hm : Fintype.card F + 1 = m) :
    HasHadamard m := by
  have hneg : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr
      (fun h => FiniteField.isSquare_neg_one_iff.mp h h3)
  have hneg_c : ∀ x : F, quadraticChar F (-x) = -quadraticChar F x := fun x => by
    rw [← neg_one_mul, map_mul, hneg, neg_one_mul]
  have hsum0 : ∀ x : F, (∑ t : F, quadraticChar F (x - t)) = 0 := fun x =>
    ((Equiv.subLeft x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  let C : Matrix (Option F) (Option F) ℤ
    | none, none => 0
    | none, some _ => 1
    | some _, none => -1
    | some i, some j => quadraticChar F (i - j)
  have hC_skew : Cᵀ = -C := by
    ext u v
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    rcases u with _ | i <;> rcases v with _ | j
    · simp only [C]; norm_num
    · simp only [C]
    · simp only [C]; norm_num
    · simp only [C]
      have h := hneg_c (i - j)
      rw [neg_sub] at h
      exact h
  have hC_gram : C * Cᵀ = (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases u with _ | i <;> rcases v with _ | k
    · simp [Fintype.sum_option, C]
    · simp only [Fintype.sum_option, C, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, one_mul,
        zero_add]
      exact hsum0 k
    · simp only [Fintype.sum_option, C, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, mul_one,
        zero_add]
      exact hsum0 i
    · simp only [Fintype.sum_option, C, neg_mul, mul_neg, neg_neg, one_mul, Option.some.injEq]
      rw [quad_correlation hF i k]
      by_cases hik : i = k <;> simp [hik] <;> omega
  let H : Matrix (Option F) (Option F) ℤ := 1 + C
  refine reindex_hasHadamard (by simp [Fintype.card_option, hm]) H ?_ ?_
  · intro u v
    by_cases huv : u = v
    · subst huv
      left
      dsimp only [H]
      rw [Matrix.add_apply, Matrix.one_apply_eq]
      rcases u with _ | i
      · simp only [C, add_zero]
      · simp only [C, sub_self, MulChar.map_zero, add_zero]
    · simp only [H, Matrix.add_apply, Matrix.one_apply_ne huv, zero_add]
      rcases u with _ | i <;> rcases v with _ | j
      · exact (huv rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact quadraticChar_dichotomy (sub_ne_zero.mpr (fun h => huv (congrArg some h)))
  · dsimp only [H]
    rw [Matrix.transpose_add, Matrix.transpose_one, hC_skew, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, one_mul, one_mul, mul_one, Matrix.mul_neg]
    have hCC : -(C * C) = C * Cᵀ := by rw [hC_skew, Matrix.mul_neg]
    have h1 : (1 : Matrix (Option F) (Option F) ℤ) + (-C) + (C + -(C * C)) =
        1 + C * Cᵀ := by
      rw [hCC]
      abel
    rw [h1, hC_gram]
    ext u v
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hmZ : (Fintype.card F : ℤ) + 1 = (m : ℤ) := by exact_mod_cast hm
    by_cases huv : u = v <;> simp [huv] <;> omega

private lemma paleyII_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (h1 : Fintype.card F % 4 = 1)
    {m : ℕ} (hm : 2 * (Fintype.card F + 1) = m) :
    HasHadamard m := by
  have hpos1 : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  have hpos_c : ∀ x : F, quadraticChar F (-x) = quadraticChar F x := fun x => by
    rw [← neg_one_mul, map_mul, hpos1, one_mul]
  have hsum0 : ∀ x : F, (∑ t : F, quadraticChar F (x - t)) = 0 := fun x =>
    ((Equiv.subLeft x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  let S : Matrix (Option F) (Option F) ℤ
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some i, some j => quadraticChar F (i - j)
  have hS_diag : ∀ u : Option F, S u u = 0 := by
    rintro (_ | i) <;> simp [S]
  have hS_off : ∀ u v : Option F, u ≠ v → S u v = 1 ∨ S u v = -1 := by
    rintro (_ | i) (_ | j) huv
    · exact (huv rfl).elim
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact quadraticChar_dichotomy (sub_ne_zero.mpr (fun h => huv (congrArg some h)))
  have hS_symm : Sᵀ = S := by
    ext u v
    rw [Matrix.transpose_apply]
    rcases u with _ | i <;> rcases v with _ | j <;> simp only [S]
    rw [← hpos_c, neg_sub]
  have hS_sq : S * S = (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rcases u with _ | i <;> rcases v with _ | k
    · simp [Fintype.sum_option, S]
    · simp only [Fintype.sum_option, S, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, one_mul,
        zero_add]
      have hsub : (∑ t : F, quadraticChar F (t - k)) = 0 :=
        ((Equiv.subRight k).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
      exact hsub
    · simp only [Fintype.sum_option, S, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, mul_one,
        zero_add]
      exact hsum0 i
    · simp only [Fintype.sum_option, S, one_mul, Option.some.injEq]
      have hcorr : (∑ t : F, quadraticChar F (i - t) * quadraticChar F (t - k)) =
          ∑ t : F, quadraticChar F (i - t) * quadraticChar F (k - t) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← hpos_c (t - k), neg_sub]
      rw [hcorr, quad_correlation hF i k]
      by_cases hik : i = k <;> simp [hik] <;> omega
  let X : Matrix Bool Bool ℤ
    | false, false => 1
    | false, true => 1
    | true, false => 1
    | true, true => -1
  let Y : Matrix Bool Bool ℤ
    | false, false => 1
    | false, true => -1
    | true, false => -1
    | true, true => -1
  have hX_tr : Xᵀ = X := by ext a b; cases a <;> cases b <;> rfl
  have hY_tr : Yᵀ = Y := by ext a b; cases a <;> cases b <;> rfl
  have hXX : X * X = (2 : ℤ) • (1 : Matrix Bool Bool ℤ) := by
    ext a b; cases a <;> cases b <;> decide
  have hYY : Y * Y = (2 : ℤ) • (1 : Matrix Bool Bool ℤ) := by
    ext a b; cases a <;> cases b <;> decide
  have hXY_anti : X * Y + Y * X = 0 := by
    ext a b; cases a <;> cases b <;> decide
  let H : Matrix (Bool × Option F) (Bool × Option F) ℤ := X ⊗ₖ S + Y ⊗ₖ 1
  refine reindex_hasHadamard (by simp [Fintype.card_option, hm]) H ?_ ?_
  · rintro ⟨a, u⟩ ⟨b, v⟩
    change X a b * S u v + Y a b * (1 : Matrix (Option F) (Option F) ℤ) u v = 1 ∨
      X a b * S u v + Y a b * (1 : Matrix (Option F) (Option F) ℤ) u v = -1
    by_cases huv : u = v
    · subst huv
      simp only [hS_diag, mul_zero, zero_add, Matrix.one_apply_eq, mul_one]
      cases a <;> cases b <;> simp [Y]
    · simp only [Matrix.one_apply_ne huv, mul_zero, add_zero]
      have hXpm : X a b = 1 ∨ X a b = -1 := by cases a <;> cases b <;> simp [X]
      rcases hXpm with hx | hx <;> rcases hS_off u v huv with hs | hs <;> rw [hx, hs] <;> norm_num
  · have htr_kron : ∀ (A : Matrix Bool Bool ℤ) (B : Matrix (Option F) (Option F) ℤ),
        (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := fun A B => by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [Matrix.kroneckerMap_apply]
    have hH_tr : Hᵀ = H := by
      dsimp only [H]
      rw [Matrix.transpose_add, htr_kron, htr_kron,
        hX_tr, hS_symm, hY_tr, Matrix.transpose_one]
    rw [hH_tr]
    dsimp only [H]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hXX, hYY, hS_sq, mul_one, one_mul, mul_one]
    have hcross : (X * Y) ⊗ₖ S + (Y * X) ⊗ₖ S = 0 := by
      rw [← Matrix.add_kronecker, hXY_anti, Matrix.zero_kronecker]
    have hdiag : ((2 : ℤ) • (1 : Matrix Bool Bool ℤ)) ⊗ₖ
        ((Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ)) +
        ((2 : ℤ) • (1 : Matrix Bool Bool ℤ)) ⊗ₖ (1 : Matrix (Option F) (Option F) ℤ) =
        (m : ℤ) • (1 : Matrix (Bool × Option F) (Bool × Option F) ℤ) := by
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_kronecker,
        Matrix.one_kronecker_one, smul_smul, ← add_smul]
      congr 1
      have hmZ : 2 * ((Fintype.card F : ℤ) + 1) = (m : ℤ) := by exact_mod_cast hm
      omega
    calc
      (((2 : ℤ) • (1 : Matrix Bool Bool ℤ)) ⊗ₖ
          ((Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ)) + (X * Y) ⊗ₖ S) +
          ((Y * X) ⊗ₖ S + ((2 : ℤ) • (1 : Matrix Bool Bool ℤ)) ⊗ₖ
            (1 : Matrix (Option F) (Option F) ℤ))
          = (((2 : ℤ) • (1 : Matrix Bool Bool ℤ)) ⊗ₖ
              ((Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ)) +
              ((2 : ℤ) • (1 : Matrix Bool Bool ℤ)) ⊗ₖ (1 : Matrix (Option F) (Option F) ℤ)) +
            ((X * Y) ⊗ₖ S + (Y * X) ⊗ₖ S) := by abel
      _ = _ := by rw [hdiag, hcross, add_zero]

end OMA.Proof_oeis_a019442_Paley

theorem OMA.solution : OMA.R_oeis_a019442_R1_H2_R1.H1 := by
  intro q hq hodd h
  classical
  rcases h with ⟨p, e, hp, he, hpe⟩ | ⟨p, e, hp, he, hpe⟩
  · have hp2 : p ≠ 2 := by
      intro h2; subst h2
      have hdiv : 2 ∣ 2 ^ e := dvd_pow_self 2 he.ne'
      omega
    haveI : Fact p.Prime := ⟨hp⟩
    letI : Fintype (GaloisField p e) := Fintype.ofFinite _
    have hF : ringChar (GaloisField p e) ≠ 2 := by rw [ringChar.eq _ p]; exact hp2
    have hcard : Fintype.card (GaloisField p e) = p ^ e :=
      Fintype.card_eq_nat_card.trans (GaloisField.card p e he.ne')
    exact OMA.Proof_oeis_a019442_Paley.paleyI_field hF (by omega) (by omega)
  · have hp2 : p ≠ 2 := by
      intro h2; subst h2
      have hdiv : 2 ∣ 2 ^ e := dvd_pow_self 2 he.ne'
      omega
    haveI : Fact p.Prime := ⟨hp⟩
    letI : Fintype (GaloisField p e) := Fintype.ofFinite _
    have hF : ringChar (GaloisField p e) ≠ 2 := by rw [ringChar.eq _ p]; exact hp2
    have hcard : Fintype.card (GaloisField p e) = p ^ e :=
      Fintype.card_eq_nat_card.trans (GaloisField.card p e he.ne')
    obtain ⟨r, rfl⟩ := hodd
    exact OMA.Proof_oeis_a019442_Paley.paleyII_field hF (by omega) (by omega)
