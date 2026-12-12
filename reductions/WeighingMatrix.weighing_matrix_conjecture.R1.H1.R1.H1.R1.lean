import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1
import Mathlib

/-
Paley's two constructions cover all odd multipliers `m` for which `4 * m - 1`
or `2 * m - 1` is a prime power. A real sign matrix from either construction
becomes an integer weighing matrix of full weight by reading each sign as an integer.
-/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R1

open Matrix WeighingMatrix

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b87f826fcf41e5c5c866ec0e496c01ebfed17fda/reductions/Hadamard.HadamardConjecture.R2.lean#L65-L335 (via LTS Wiki)
-- Paley lemmas by @RequirePants. The lemma signatures here are kept independent
-- of the upstream Hadamard problem statement.
/-- Transport along an equivalence of index types. -/
private theorem isHad_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι ι ℝ} (h : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (e : κ ≃ ι) : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) (M.submatrix e e) := by
  obtain ⟨hent, hmul⟩ := h
  refine ⟨fun i j => hent _ _, ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hmul, Fintype.card_congr e]
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]

private theorem hadOrder_of_isHad {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) {n : ℕ} (hn : Fintype.card ι = n) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n :=
  ⟨_, isHad_reindex h (Fintype.equivFinOfCardEq hn).symm⟩

/-- A skew conference matrix `C` gives the Hadamard matrix `C + 1`. -/
private theorem isConf_isHad_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) => (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → (C i j = 1 ∨ C i j = -1)) ∧ C * Cᵀ = ((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)) C) (hs : Cᵀ = -C) : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) (C + 1) := by
  obtain ⟨h0, h1, h2⟩ := hC
  refine ⟨fun i j => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; left; simp [h0]
    · rcases h1 i j hij with h | h <;> simp [h, Matrix.one_apply_ne hij]
  · rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, h2, hs]
    simp only [Matrix.mul_one, Matrix.one_mul, sub_smul, one_smul]
    abel

/-- A symmetric conference matrix `C` of order `n` gives a Hadamard matrix of order `2n`. -/
private theorem isConf_isHad_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) => (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → (C i j = 1 ∨ C i j = -1)) ∧ C * Cᵀ = ((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)) C) (hs : Cᵀ = C) :
    (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) (Matrix.fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1)) := by
  obtain ⟨h0, h1, h2⟩ := hC
  rw [hs] at h2
  refine ⟨?_, ?_⟩
  · have key : ∀ i j, ((C + 1) i j = 1 ∨ (C + 1) i j = -1) ∧
        ((C - 1) i j = 1 ∨ (C - 1) i j = -1) ∧
        ((-C - 1) i j = 1 ∨ (-C - 1) i j = -1) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [h0]
      · rcases h1 i j hij with h | h <;> simp [h, Matrix.one_apply_ne hij]
    rintro (i | i) (j | j)
    · exact (key i j).1
    · exact (key i j).2.1
    · exact (key i j).2.1
    · exact (key i j).2.2
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
      Matrix.transpose_one, hs]
    have e1 : (C + 1) * (C + 1) + (C - 1) * (C - 1) =
        ((Fintype.card (ι ⊕ ι) : ℕ) : ℝ) • (1 : Matrix ι ι ℝ) := by
      have : (C + 1) * (C + 1) + (C - 1) * (C - 1) = (2 : ℝ) • (C * C) + (2 : ℝ) • 1 := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
          Matrix.one_mul, two_smul]
        abel
      rw [this, h2, Fintype.card_sum]
      push_cast
      module
    have e2 : (C + 1) * (C - 1) + (C - 1) * (-C - 1) = 0 := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg]
      abel
    have e3 : (C - 1) * (C + 1) + (-C - 1) * (C - 1) = 0 := by
      simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.neg_mul]
      abel
    have e4 : (C - 1) * (C - 1) + (-C - 1) * (-C - 1) =
        ((Fintype.card (ι ⊕ ι) : ℕ) : ℝ) • (1 : Matrix ι ι ℝ) := by
      rw [← e1]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
      abel
    rw [e1, e2, e3, e4]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]

section Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section PaleyChar

variable {chi : F → ℝ} (hchi : ∀ x : F, chi x = ((quadraticChar F x : ℤ) : ℝ))

include hchi

private lemma chi_zero : chi (0 : F) = 0 := by simp [hchi]

private lemma chi_one : chi (1 : F) = 1 := by simp [hchi]

private lemma chi_mul (a b : F) : chi (a * b) = chi a * chi b := by
  simp only [hchi]; rw [map_mul]; push_cast; rfl

private lemma chi_cases {a : F} (ha : a ≠ 0) : chi a = 1 ∨ chi a = -1 := by
  rcases quadraticChar_dichotomy ha with h | h <;> simp [hchi, h]

private lemma chi_mul_self {a : F} (ha : a ≠ 0) : chi a * chi a = 1 := by
  rcases chi_cases hchi ha with h | h <;> simp [h]

private lemma chi_sum (hF : ringChar F ≠ 2) : ∑ a : F, chi a = 0 := by
  have := quadraticChar_sum_zero hF
  have h2 : ((∑ a : F, quadraticChar F a : ℤ) : ℝ) = 0 := by rw [this]; simp
  simpa [hchi] using h2

private lemma chi_neg_one (hF : ringChar F ≠ 2) :
    chi (-1 : F) = if Fintype.card F % 4 = 3 then -1 else 1 := by
  have h := quadraticChar_neg_one hF
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have h4 : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4] at h; simp [hchi, h, h4]
  · rw [ZMod.χ₄_nat_three_mod_four h4] at h; simp [hchi, h, h4]

private lemma chi_neg (a : F) : chi (-a) = chi (-1 : F) * chi a := by
  rw [← chi_mul hchi]; simp

/-- Two-level autocorrelation of the quadratic character. -/
private lemma chi_corr (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ y : F, chi (a - y) * chi (b - y) = -1 := by
  have hd0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 : ∑ y : F, chi (a - y) * chi (b - y) = ∑ z : F, chi z * chi (z + (b - a)) := by
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun y => ?_
    simp only [Equiv.subLeft_apply]
    congr 2; ring
  have h2 : ∀ z : F, chi z * chi (z + (b - a)) =
      if z = 0 then 0 else chi (1 + (b - a) * z⁻¹) := by
    intro z
    by_cases hz : z = 0
    · simp [hz, chi_zero hchi]
    · rw [if_neg hz]
      have : z + (b - a) = z * (1 + (b - a) * z⁻¹) := by field_simp
      rw [this, chi_mul hchi, ← mul_assoc, chi_mul_self hchi hz, one_mul]
  have h3 : ∑ z : F, (if z = 0 then 0 else chi (1 + (b - a) * z⁻¹)) =
      ∑ u : F, (if u = 0 then 0 else chi (1 + (b - a) * u)) := by
    refine Fintype.sum_equiv (Equiv.inv F) _ _ fun z => ?_
    simp [Equiv.inv_apply]
  have h4 : ∀ u : F, (if u = 0 then 0 else chi (1 + (b - a) * u)) =
      chi (1 + (b - a) * u) - (if u = 0 then 1 else 0) := by
    intro u
    by_cases hu : u = 0
    · simp [hu, chi_one hchi]
    · simp [hu]
  have h5 : ∑ u : F, chi (1 + (b - a) * u) = ∑ w : F, chi w := by
    refine Fintype.sum_equiv ((Equiv.mulLeft₀ (b - a) hd0).trans (Equiv.addLeft 1)) _ _ fun u => ?_
    simp
  rw [h1, Finset.sum_congr rfl fun z _ => h2 z, h3, Finset.sum_congr rfl fun u _ => h4 u,
    Finset.sum_sub_distrib, h5, chi_sum hchi hF]
  simp

private lemma chi_corr_self (a : F) :
    ∑ y : F, chi (a - y) * chi (a - y) = (Fintype.card F : ℝ) - 1 := by
  have h : ∀ y : F, chi (a - y) * chi (a - y) = 1 - (if y = a then 1 else 0) := by
    intro y
    by_cases hy : y = a
    · simp [hy, chi_zero hchi]
    · rw [chi_mul_self hchi (sub_ne_zero.mpr (Ne.symm hy))]; simp [hy]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_sub_distrib]
  simp

private lemma chi_sum_sub (hF : ringChar F ≠ 2) (a : F) : ∑ z : F, chi (a - z) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subLeft a) (fun z => chi (a - z)) (fun w => chi w)
    (fun z => by simp), chi_sum hchi hF]

section PaleyMat

variable {paleyConf : Matrix (Option F) (Option F) ℝ}
  (hpc : ∀ i j, paleyConf i j = i.elim (j.elim 0 (fun _ => 1)) (fun x => j.elim (chi (-1 : F)) (fun y => chi (x - y))))

include hpc

private theorem paleyConf_transpose :
    paleyConfᵀ = chi (-1 : F) • paleyConf := by
  have hm : chi (-1 : F) * chi (-1 : F) = 1 := chi_mul_self hchi (by simp)
  ext i j
  rcases i with _ | x <;> rcases j with _ | y
  · simp [hpc, Option.elim, Matrix.transpose_apply]
  · simp [hpc, Option.elim, Matrix.transpose_apply]
  · simp [hpc, Option.elim, Matrix.transpose_apply, hm]
  · simp only [hpc, Option.elim, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← chi_neg hchi]; simp

private theorem paleyConf_isConf (hF : ringChar F ≠ 2) : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) => (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → (C i j = 1 ∨ C i j = -1)) ∧ C * Cᵀ = ((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)) paleyConf := by
  have hm : chi (-1 : F) * chi (-1 : F) = 1 := chi_mul_self hchi (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | x) <;> simp [hpc, Option.elim, chi_zero hchi]
  · rintro (_ | x) (_ | y) hij
    · exact absurd rfl hij
    · left; simp [hpc, Option.elim]
    · have h := chi_cases hchi (a := (-1 : F)) (by simp)
      simpa [hpc, Option.elim] using h
    · have h := chi_cases hchi (a := x - y) (sub_ne_zero.mpr (fun h => hij (by rw [h])))
      simpa [hpc, Option.elim] using h
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    rcases i with _ | x <;> rcases j with _ | y
    · simp [hpc, Option.elim, Matrix.transpose_apply, Fintype.card_option]
    · simp only [hpc, Option.elim, Matrix.transpose_apply, zero_mul, one_mul, zero_add]
      simp [chi_sum_sub hchi hF]
    · simp only [hpc, Option.elim, Matrix.transpose_apply, mul_zero, mul_one, zero_add]
      simp [chi_sum_sub hchi hF]
    · simp only [hpc, Option.elim, Matrix.transpose_apply, hm]
      by_cases hxy : x = y
      · subst hxy
        rw [chi_corr_self hchi]
        simp [Fintype.card_option]
      · rw [chi_corr hchi hF hxy]
        simp [hxy]

end PaleyMat

end PaleyChar

/-- **Paley I**: if `q ≡ 3 (mod 4)` is the order of a finite field, order `q + 1` exists. -/
private theorem hadOrder_paleyI (hq : Fintype.card F % 4 = 3) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (Fintype.card F + 1) := by
  obtain ⟨chi, hchi⟩ : ∃ chi : F → ℝ, ∀ x : F, chi x = ((quadraticChar F x : ℤ) : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨paleyConf, hpc⟩ : ∃ P : Matrix (Option F) (Option F) ℝ, ∀ i j, P i j = i.elim (j.elim 0 (fun _ => 1)) (fun x => j.elim (chi (-1 : F)) (fun y => chi (x - y))) :=
    ⟨_, fun _ _ => rfl⟩
  have hF : ringChar F ≠ 2 := by
    intro h; have := FiniteField.even_card_iff_char_two.mp h; omega
  have hneg : chi (-1 : F) = -1 := by rw [chi_neg_one hchi hF]; simp [hq]
  have hs : paleyConfᵀ = -paleyConf := by
    rw [paleyConf_transpose hchi hpc, hneg]; simp
  exact hadOrder_of_isHad (isConf_isHad_of_skew (paleyConf_isConf hchi hpc hF) hs) (by simp)

/-- **Paley II**: if `q ≡ 1 (mod 4)` is the order of a finite field, order `2(q + 1)` exists. -/
private theorem hadOrder_paleyII (hq : Fintype.card F % 4 = 1) :
    (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (2 * (Fintype.card F + 1)) := by
  obtain ⟨chi, hchi⟩ : ∃ chi : F → ℝ, ∀ x : F, chi x = ((quadraticChar F x : ℤ) : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨paleyConf, hpc⟩ : ∃ P : Matrix (Option F) (Option F) ℝ, ∀ i j, P i j = i.elim (j.elim 0 (fun _ => 1)) (fun x => j.elim (chi (-1 : F)) (fun y => chi (x - y))) :=
    ⟨_, fun _ _ => rfl⟩
  have hF : ringChar F ≠ 2 := by
    intro h; have := FiniteField.even_card_iff_char_two.mp h; omega
  have hneg : chi (-1 : F) = 1 := by rw [chi_neg_one hchi hF]; simp [hq]
  have hs : paleyConfᵀ = paleyConf := by
    rw [paleyConf_transpose hchi hpc, hneg]; simp
  exact hadOrder_of_isHad (isConf_isHad_of_symm (paleyConf_isConf hchi hpc hF) hs)
    (by simp [Fintype.card_sum]; ring)

end Paley

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b87f826fcf41e5c5c866ec0e496c01ebfed17fda/reductions/Hadamard.HadamardConjecture.R2.lean#L1284-L1307 (via LTS Wiki)
/-- Paley I for a prime power `q = 3 (mod 4)`. -/
private lemma hadOrder_paleyI_primePow (q : ℕ) (hq : IsPrimePow q) (h3 : q % 4 = 3) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (q + 1) := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have := hadOrder_paleyI (F := GaloisField p k) (by rw [hc]; exact h3)
  rwa [hc] at this

/-- Paley II for a prime power `q = 1 (mod 4)`. -/
private lemma hadOrder_paleyII_primePow (q : ℕ) (hq : IsPrimePow q) (h1 : q % 4 = 1) :
    (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (2 * (q + 1)) := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have := hadOrder_paleyII (F := GaloisField p k) (by rw [hc]; exact h1)
  rwa [hc] at this

private theorem weighing_of_sign_matrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hentry : ∀ i j, M i j = 1 ∨ M i j = -1)
    (hgram : M * Mᵀ = (Fintype.card (Fin n) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ W, IsWeighingMatrix (n := n) n W := by
  classical
  let W : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if M i j = 1 then 1 else -1
  have hcast (i j : Fin n) : (W i j : ℝ) = M i j := by
    rcases hentry i j with h | h <;> norm_num [W, h]
  refine ⟨W, fun i j => ?_, ?_⟩
  · by_cases h : M i j = 1 <;> simp [W, h]
  · ext i j
    apply Int.cast_injective (α := ℝ)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    push_cast
    simp only [hcast]
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hgram
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply] using h

private theorem paley_weighing {m : ℕ} (hm : m % 2 = 1)
    (h : IsPrimePow (4 * m - 1) ∨ IsPrimePow (2 * m - 1)) :
    ∃ W, IsWeighingMatrix (n := 4 * m) (4 * m) W := by
  rcases h with h | h
  · have hM := hadOrder_paleyI_primePow (4 * m - 1) h (by omega)
    rw [show 4 * m - 1 + 1 = 4 * m by omega] at hM
    obtain ⟨M, he, hg⟩ := hM
    exact weighing_of_sign_matrix he hg
  · have hM := hadOrder_paleyII_primePow (2 * m - 1) h (by omega)
    rw [show 2 * (2 * m - 1 + 1) = 4 * m by omega] at hM
    obtain ⟨M, he, hg⟩ := hM
    exact weighing_of_sign_matrix he hg

/-- Odd prime-power multipliers for which neither Paley construction applies. -/
def H1 : Prop :=
  ∀ m : ℕ, 7 < m → m % 2 = 1 → IsPrimePow m →
    ¬ IsPrimePow (4 * m - 1) → ¬ IsPrimePow (2 * m - 1) →
    ∃ W, IsWeighingMatrix (n := 4 * m) (4 * m) W

/-- Odd multipliers with more than one prime divisor outside both Paley families. -/
def H2 : Prop :=
  ∀ m : ℕ, 7 < m → m % 2 = 1 → ¬ IsPrimePow m →
    ¬ IsPrimePow (4 * m - 1) → ¬ IsPrimePow (2 * m - 1) →
    ∃ W, IsWeighingMatrix (n := 4 * m) (4 * m) W

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1.H1 := by
  intro hpow hcomposite m hsize hm
  by_cases hI : IsPrimePow (4 * m - 1)
  · exact paley_weighing hm (Or.inl hI)
  by_cases hII : IsPrimePow (2 * m - 1)
  · exact paley_weighing hm (Or.inr hII)
  by_cases hp : IsPrimePow m
  · exact hpow m hsize hm hp hI hII
  · exact hcomposite m hsize hm hp hI hII

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R1
