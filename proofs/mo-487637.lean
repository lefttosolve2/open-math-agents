import OMAStatements.S_mo_487637
import Mathlib

namespace OMA.MO487637Proof

open Matrix

private abbrev SL2 (K : Type) [Field K] := Matrix.SpecialLinearGroup (Fin 2) K

private def matU (K : Type) [Field K] : SL2 K :=
  ⟨!![(1 : K), 1; 0, 1], by simp [Matrix.det_fin_two]⟩

private def matL (K : Type) [Field K] : SL2 K :=
  ⟨!![(1 : K), 0; 1, 1], by simp [Matrix.det_fin_two]⟩

private def matNegI (K : Type) [Field K] : SL2 K :=
  ⟨!![(-1 : K), 0; 0, -1], by simp [Matrix.det_fin_two]⟩

private lemma matNegI_coe (K : Type) [Field K] :
    ((matNegI K : SL2 K) : Matrix (Fin 2) (Fin 2) K) = -(1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matNegI]

private lemma matNegI_mem_center (K : Type) [Field K] :
    matNegI K ∈ Subgroup.center (SL2 K) := by
  rw [Subgroup.mem_center_iff]
  intro X
  apply Subtype.ext
  change (X : Matrix (Fin 2) (Fin 2) K) * (matNegI K : Matrix (Fin 2) (Fin 2) K) =
    (matNegI K : Matrix (Fin 2) (Fin 2) K) * (X : Matrix (Fin 2) (Fin 2) K)
  rw [matNegI_coe]
  simp

private lemma mem_center_scalar {K : Type} [Field K] {M : SL2 K}
    (hM : M ∈ Subgroup.center (SL2 K)) :
    ∃ c : K, c ^ 2 = 1 ∧ (M : Matrix (Fin 2) (Fin 2) K) = !![c, 0; 0, c] := by
  have hU := congrArg Subtype.val (Subgroup.mem_center_iff.mp hM (matU K))
  have hL := congrArg Subtype.val (Subgroup.mem_center_iff.mp hM (matL K))
  have hU00 : ((matU K : Matrix (Fin 2) (Fin 2) K) * (M : Matrix (Fin 2) (Fin 2) K)) 0 0 =
      ((M : Matrix (Fin 2) (Fin 2) K) * (matU K : Matrix (Fin 2) (Fin 2) K)) 0 0 :=
    congrFun (congrFun hU 0) 0
  have hU01 : ((matU K : Matrix (Fin 2) (Fin 2) K) * (M : Matrix (Fin 2) (Fin 2) K)) 0 1 =
      ((M : Matrix (Fin 2) (Fin 2) K) * (matU K : Matrix (Fin 2) (Fin 2) K)) 0 1 :=
    congrFun (congrFun hU 0) 1
  have hL00 : ((matL K : Matrix (Fin 2) (Fin 2) K) * (M : Matrix (Fin 2) (Fin 2) K)) 0 0 =
      ((M : Matrix (Fin 2) (Fin 2) K) * (matL K : Matrix (Fin 2) (Fin 2) K)) 0 0 :=
    congrFun (congrFun hL 0) 0
  simp only [matU, matL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, zero_mul, mul_one, mul_zero, add_zero] at hU00 hU01 hL00
  have hc : (M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
    linear_combination hU00
  have hd : (M : Matrix (Fin 2) (Fin 2) K) 1 1 = (M : Matrix (Fin 2) (Fin 2) K) 0 0 := by
    linear_combination hU01
  have hb : (M : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
    linear_combination -hL00
  have hdet : (M : Matrix (Fin 2) (Fin 2) K).det = 1 := M.2
  rw [Matrix.det_fin_two, hb, hc, hd] at hdet
  refine ⟨(M : Matrix (Fin 2) (Fin 2) K) 0 0, ?_, ?_⟩
  · linear_combination hdet
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hd]

private lemma matU_not_mem_center (K : Type) [Field K] :
    matU K ∉ Subgroup.center (SL2 K) := by
  intro hmem
  obtain ⟨c, _, hc⟩ := mem_center_scalar hmem
  have h01 := congrFun (congrFun hc 0) 1
  simp [matU] at h01

private lemma matU_pow_coe (K : Type) [Field K] (k : ℕ) :
    ((matU K ^ k : SL2 K) : Matrix (Fin 2) (Fin 2) K) = !![(1 : K), (k : K); 0, 1] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ]
    change ((matU K ^ k : SL2 K) : Matrix (Fin 2) (Fin 2) K) *
      ((matU K : SL2 K) : Matrix (Fin 2) (Fin 2) K) = _
    rw [ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [matU, Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_succ]; try ring)

private lemma matU_pow_char (K : Type) [Field K] (p : ℕ) [CharP K p] :
    matU K ^ p = 1 := by
  apply Subtype.ext
  rw [matU_pow_coe, CharP.cast_eq_zero K p]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma nilpotent_two_by_two_trace_det {K : Type} [Field K]
    (N : Matrix (Fin 2) (Fin 2) K) (p : ℕ) (hp : 0 < p) (hN : N ≠ 0) (hNp : N ^ p = 0) :
    N 0 0 + N 1 1 = 0 ∧ N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by
  have hdet : N.det = 0 := by
    have hpow : N.det ^ p = 0 := by
      rw [← Matrix.det_pow, hNp]
      simp
    exact eq_zero_of_pow_eq_zero hpow
  have hCH : N ^ 2 = (N 0 0 + N 1 1) • N := by
    have hfull : N ^ 2 = (N 0 0 + N 1 1) • N - N.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
    rw [hfull, hdet, zero_smul, sub_zero]
  have hpowN : ∀ k : ℕ, N ^ (k + 1) = (N 0 0 + N 1 1) ^ k • N := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul, ← sq, hCH, smul_smul, ← pow_succ]
  have htr : N 0 0 + N 1 1 = 0 := by
    have hpk : N ^ p = (N 0 0 + N 1 1) ^ (p - 1) • N := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
      rw [← hp1]
      exact hpowN (p - 1)
    rw [hNp] at hpk
    have hex : ∃ i j : Fin 2, N i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hN
      ext i j
      exact hall i j
    obtain ⟨i, j, hij⟩ := hex
    have hij0 : (N 0 0 + N 1 1) ^ (p - 1) * N i j = 0 := by
      have := congrFun (congrFun hpk.symm i) j
      simpa using this
    rcases mul_eq_zero.mp hij0 with hpow0 | hnij0
    · exact eq_zero_of_pow_eq_zero hpow0
    · exact absurd hnij0 hij
  exact ⟨htr, by rwa [Matrix.det_fin_two] at hdet⟩

private lemma conjugate_to_matU {K : Type} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (M : SL2 K) (hM1 : M ≠ 1) (hMp : M ^ p = 1) :
    ∃ P : SL2 K, P * matU K = M * P := by
  let N : Matrix (Fin 2) (Fin 2) K := (M : Matrix (Fin 2) (Fin 2) K) - 1
  have hN_ne : N ≠ 0 := by
    intro h0
    apply hM1
    apply Subtype.ext
    exact sub_eq_zero.mp h0
  have hNp : N ^ p = 0 := by
    have hpoly : ((Polynomial.X - 1 : Polynomial K) ^ p) = Polynomial.X ^ p - 1 := by
      simpa using sub_pow_char (Polynomial.X : Polynomial K) 1
    have hev := congrArg (Polynomial.aeval (M : Matrix (Fin 2) (Fin 2) K)) hpoly
    simp only [map_pow, map_sub, Polynomial.aeval_X, map_one] at hev
    have hMp' : (M : Matrix (Fin 2) (Fin 2) K) ^ p = 1 := by
      have := congrArg Subtype.val hMp
      simpa using this
    change ((M : Matrix (Fin 2) (Fin 2) K) - 1) ^ p = 0
    rw [hev, hMp', sub_self]
  obtain ⟨htr, hdet⟩ := nilpotent_two_by_two_trace_det N p (Fact.out : Nat.Prime p).pos hN_ne hNp
  set a : K := N 0 0
  set b : K := N 0 1
  set c : K := N 1 0
  set d : K := N 1 1
  have hd : d = -a := by linear_combination htr
  have hbc : b * c + a ^ 2 = 0 := by linear_combination -hdet + a * htr
  have hM_eq : (M : Matrix (Fin 2) (Fin 2) K) = !![1 + a, b; c, 1 - a] := by
    ext i j
    have hMN : (M : Matrix (Fin 2) (Fin 2) K) = 1 + N := eq_add_of_sub_eq' rfl
    rw [hMN]
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hd, sub_eq_add_neg]
  by_cases hb : b ≠ 0
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq b (by norm_num : (0 : ℕ) < 2)
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0] at hs
      exact hb (by simpa using hs.symm)
    let P : SL2 K := ⟨!![s, 0; -a / s, s⁻¹], by
      simp [Matrix.det_fin_two, mul_inv_cancel₀ hs0]⟩
    refine ⟨P, ?_⟩
    apply Subtype.ext
    change (P : Matrix (Fin 2) (Fin 2) K) * (matU K : Matrix (Fin 2) (Fin 2) K) =
      (M : Matrix (Fin 2) (Fin 2) K) * (P : Matrix (Fin 2) (Fin 2) K)
    rw [hM_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, matU, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hs0]
    · linear_combination -a * hs
    · linear_combination hs
    · linear_combination -c * hs - hbc
    · ring
  · push Not at hb
    have ha : a = 0 := by
      have ha2 : a ^ 2 = 0 := by linear_combination hbc - c * hb
      exact eq_zero_of_pow_eq_zero ha2
    have hd0 : d = 0 := by rw [hd, ha, neg_zero]
    have hc : c ≠ 0 := by
      intro hc0
      apply hN_ne
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha, hb, hc0, hd0]
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-c) (by norm_num : (0 : ℕ) < 2)
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0] at hs
      have : -c = 0 := by simpa using hs.symm
      exact hc (neg_eq_zero.mp this)
    let P : SL2 K := ⟨!![0, -s⁻¹; s, 0], by
      simp [Matrix.det_fin_two, inv_mul_cancel₀ hs0]⟩
    refine ⟨P, ?_⟩
    apply Subtype.ext
    change (P : Matrix (Fin 2) (Fin 2) K) * (matU K : Matrix (Fin 2) (Fin 2) K) =
      (M : Matrix (Fin 2) (Fin 2) K) * (P : Matrix (Fin 2) (Fin 2) K)
    rw [hM_eq, ha, hb]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, matU, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hs0]
    linear_combination hs

end OMA.MO487637Proof

theorem OMA.solution : type_of% @OMA.S_mo_487637.main := by
  intro K _ _ hchar
  rintro ⟨g, hfix, hsurj⟩
  let p : ℕ := ringChar K
  have hcharP : CharP K p := ringChar.charP K
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero K p).resolve_right hchar
  have : Fact p.Prime := ⟨hp_prime⟩
  let q : OMA.MO487637Proof.SL2 K →*
      (OMA.MO487637Proof.SL2 K ⧸ Subgroup.center (OMA.MO487637Proof.SL2 K)) :=
    QuotientGroup.mk' (Subgroup.center (OMA.MO487637Proof.SL2 K))
  let u := q (OMA.MO487637Proof.matU K)
  have hu_ne : u ≠ 1 := by
    intro h1
    have hmem : OMA.MO487637Proof.matU K ∈ Subgroup.center (OMA.MO487637Proof.SL2 K) :=
      (QuotientGroup.eq_one_iff _).mp h1
    exact OMA.MO487637Proof.matU_not_mem_center K hmem
  have hu_pow : u ^ p = 1 := by
    change q (OMA.MO487637Proof.matU K) ^ p = 1
    rw [← map_pow, OMA.MO487637Proof.matU_pow_char K p, map_one]
  have hgu_ne : g u ≠ 1 := by
    intro h1
    apply hu_ne
    exact g.injective (by rw [h1, map_one])
  have hgu_pow : g u ^ p = 1 := by
    rw [← map_pow, hu_pow, map_one]
  obtain ⟨M₀, hM₀⟩ := QuotientGroup.mk'_surjective (Subgroup.center (OMA.MO487637Proof.SL2 K)) (g u)
  have hM₀p_mem : M₀ ^ p ∈ Subgroup.center (OMA.MO487637Proof.SL2 K) := by
    rw [← QuotientGroup.eq_one_iff]
    change q (M₀ ^ p) = 1
    rw [map_pow, hM₀, hgu_pow]
  obtain ⟨ε, hε2, hε_eq⟩ := OMA.MO487637Proof.mem_center_scalar hM₀p_mem
  have hM_exists : ∃ M : OMA.MO487637Proof.SL2 K, q M = g u ∧ M ^ p = 1 := by
    rcases sq_eq_one_iff.mp hε2 with rfl | rfl
    · refine ⟨M₀, hM₀, ?_⟩
      apply Subtype.ext
      rw [hε_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · by_cases hp2 : p = 2
      · refine ⟨M₀, hM₀, ?_⟩
        have hneg1 : (-1 : K) = 1 := by
          have h2 : (2 : K) = 0 := by
            simpa [hp2] using (CharP.cast_eq_zero K p)
          linear_combination -h2
        apply Subtype.ext
        rw [hε_eq, hneg1]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      · have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
        refine ⟨OMA.MO487637Proof.matNegI K * M₀, ?_, ?_⟩
        · rw [map_mul]
          have hneg_one : q (OMA.MO487637Proof.matNegI K) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (OMA.MO487637Proof.matNegI_mem_center K)
          rw [hneg_one, one_mul, hM₀]
        · have hcomm : Commute (OMA.MO487637Proof.matNegI K) M₀ :=
            (Subgroup.mem_center_iff.mp (OMA.MO487637Proof.matNegI_mem_center K) M₀).symm
          rw [hcomm.mul_pow]
          apply Subtype.ext
          change (((OMA.MO487637Proof.matNegI K ^ p : OMA.MO487637Proof.SL2 K) :
              Matrix (Fin 2) (Fin 2) K) *
            ((M₀ ^ p : OMA.MO487637Proof.SL2 K) : Matrix (Fin 2) (Fin 2) K)) = 1
          have hnegp : ((OMA.MO487637Proof.matNegI K ^ p : OMA.MO487637Proof.SL2 K) :
              Matrix (Fin 2) (Fin 2) K) = -(1 : Matrix (Fin 2) (Fin 2) K) := by
            have hcoe : ((OMA.MO487637Proof.matNegI K ^ p : OMA.MO487637Proof.SL2 K) :
                Matrix (Fin 2) (Fin 2) K) =
                ((OMA.MO487637Proof.matNegI K : Matrix (Fin 2) (Fin 2) K)) ^ p := by
              simp
            rw [hcoe, OMA.MO487637Proof.matNegI_coe, hp_odd.neg_one_pow]
          have hM₀p' : ((M₀ ^ p : OMA.MO487637Proof.SL2 K) : Matrix (Fin 2) (Fin 2) K) =
              -(1 : Matrix (Fin 2) (Fin 2) K) := by
            rw [hε_eq]
            ext i j
            fin_cases i <;> fin_cases j <;> simp
          rw [hnegp, hM₀p']
          simp
  obtain ⟨M, hMq, hMp⟩ := hM_exists
  have hM_ne : M ≠ 1 := by
    intro h1
    rw [h1, map_one] at hMq
    exact hgu_ne hMq.symm
  obtain ⟨P, hP⟩ := OMA.MO487637Proof.conjugate_to_matU p M hM_ne hMp
  have hconj : g u = q P * u * (q P)⁻¹ := by
    have hqP : q P * u = g u * q P := by
      have := congrArg q hP
      simpa [map_mul, u, hMq] using this
    exact eq_mul_inv_of_mul_eq hqP.symm
  obtain ⟨A, hA⟩ := hsurj (q P)
  let v := A⁻¹ * u * A
  have hv_ne : v ≠ 1 := by
    intro hv1
    apply hu_ne
    have : A * v * A⁻¹ = A * 1 * A⁻¹ := by rw [hv1]
    simpa [v, mul_assoc] using this
  have hgv : g v = v := by
    change g (A⁻¹ * u * A) = A⁻¹ * u * A
    rw [map_mul, map_mul, map_inv, hconj, ← hA]
    group
  exact hv_ne (hfix v hgv)
