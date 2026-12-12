import OMAStatements.S_mo_125073
import Mathlib

open OMA.S_mo_125073
open scoped BigOperators

namespace OMA.P_mo_125073

lemma mix_star {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (ha : isSkewHermitian A) (hb : isSkewHermitian B) :
    (A + Complex.I • B).conjTranspose = -A + Complex.I • B := by
  change A.conjTranspose = -A at ha
  change B.conjTranspose = -B at hb
  simp [Matrix.conjTranspose_smul, ha, hb, Complex.star_def, Complex.conj_I]

lemma split_skew {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    ∃! p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
      isSkewHermitian p.1 ∧ isSkewHermitian p.2 ∧ X = p.1 + Complex.I • p.2 := by
  let A := (1 / 2 : ℂ) • (X - X.conjTranspose)
  let B := (-Complex.I / 2) • (X + X.conjTranspose)
  have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
  have hs : X = A + Complex.I • B := by
    dsimp [A, B]
    rw [smul_smul, hI]
    module
  refine ⟨(A, B), ⟨?_, ?_, hs⟩, ?_⟩
  · change A.conjTranspose = -A
    dsimp [A]
    simp [Matrix.conjTranspose_smul, Complex.star_def, sub_neg_eq_add, ← neg_smul,
      ← smul_neg, neg_sub] <;> module
  · change B.conjTranspose = -B
    dsimp [B]
    simp [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, add_comm, ← neg_smul, neg_div]
  · rintro ⟨C, D⟩ ⟨hc, hd, he⟩
    have hC : A = C := by
      dsimp [A]
      rw [he, mix_star hc hd]
      module
    have hD : Complex.I • D = Complex.I • B := by
      rw [hC] at hs
      exact add_left_cancel (he.symm.trans hs)
    exact Prod.ext hC.symm ((IsUnit.smul_left_cancel (isUnit_iff_ne_zero.mpr Complex.I_ne_zero)).mp hD)

lemma skew_trace_re {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (ha : isSkewHermitian A) : A.trace.re = 0 := by
  change A.conjTranspose = -A at ha
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.trace.re) ha
  simp [Matrix.trace_conjTranspose, Complex.star_def] at h
  linarith

lemma reductive (n : ℕ) (hn : 1 ≤ n) :
    isReductiveLieAlg ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
  let o : Fin n := ⟨0, hn⟩
  let D := derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n)
  let Z := lieCenter ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n)
  have htrace : D ≤ (Matrix.traceLinearMap (n := Fin n) ℂ ℂ).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨U, V, rfl⟩
    change (U * V - V * U).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm U V, sub_self]
  have hmem (X : Matrix (Fin n) (Fin n) ℂ) (hx : X.trace = 0) : X ∈ D := by
    have he : (∑ i : Fin n, matBr n (Matrix.single i o 1) (Matrix.single o i 1 * X)) = X := by
      change (∑ i : Fin n, (Matrix.single i o 1 * (Matrix.single o i 1 * X) -
        Matrix.single o i 1 * X * Matrix.single i o 1)) = X
      simp only [← Matrix.mul_assoc (Matrix.single _ _ _) (Matrix.single _ _ _) X,
        Matrix.single_mul_single_same, one_mul, Matrix.single_mul_mul_single, mul_one,
        Finset.sum_sub_distrib, ← Finset.sum_mul, Matrix.sum_single_one, one_mul]
      have hsum := map_sum (Matrix.singleAddMonoidHom o o) (fun i => X i i) Finset.univ
      change Matrix.single o o X.trace = ∑ i : Fin n, Matrix.single o o (X i i) at hsum
      rw [← hsum, hx, Matrix.single_zero, sub_zero]
    rw [← he]
    exact D.sum_mem fun i _ => Submodule.subset_span ⟨_, _, rfl⟩
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht : (1 : Matrix (Fin n) (Fin n) ℂ).trace = n := by simp [Matrix.trace_one]
  change D ⊔ Z = ⊤ ∧ D ⊓ Z = ⊥
  constructor
  · refine eq_top_iff.mpr fun X _ => Submodule.mem_sup.mpr ?_
    let c := X.trace / (n : ℂ)
    refine ⟨X - c • 1, hmem _ ?_, c • 1, ?_, sub_add_cancel _ _⟩
    · simp [Matrix.trace_sub, Matrix.trace_smul, ht, c, div_mul_cancel₀ _ hn']
    · change ∀ Y : Matrix (Fin n) (Fin n) ℂ, (c • 1) * Y - Y * (c • 1) = 0
      intro Y
      simp [Matrix.smul_mul, Matrix.mul_smul]
  · refine (Submodule.eq_bot_iff _).mpr fun X ⟨hd, hz⟩ => ?_
    have hcomm (Y : Matrix (Fin n) (Fin n) ℂ) : X * Y = Y * X :=
      sub_eq_zero.mp (hz Y)
    have hscalar : X = X o o • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i o)
          (hcomm (Matrix.single i o 1))
      · simpa [Matrix.one_apply_ne hij, Matrix.single_mul_apply_of_ne _ _ _ _ _ hij] using
          congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) (hcomm (Matrix.single j j 1))
    have hx : X.trace = 0 := htrace hd
    rw [hscalar, Matrix.trace_smul, ht, smul_eq_mul, mul_eq_zero] at hx
    exact hscalar.trans (by rw [hx.resolve_right hn', zero_smul])

lemma unip_mul (z w : ℂ) : unipMat z * unipMat w = unipMat (z + w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma unip_pow (z : ℂ) (m : ℕ) : unipMat z ^ m = unipMat (m * z) := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipMat, Matrix.one_apply]
  | succ m ih => rw [pow_succ, ih, unip_mul, Nat.cast_succ, add_mul, one_mul]

lemma block_mul (k m : ℕ) (v w : Fin k → ℂ) (A B : Matrix (Fin m) (Fin m) ℂ) :
    blockExt k m v A * blockExt k m w B = blockExt k m (v + w) (A * B) := by
  ext (i | (i | i)) (j | (j | j)) <;>
    simp [blockExt, Matrix.mul_apply, Fintype.sum_sum_type, ite_mul, mul_ite, Pi.add_apply,
      add_comm]

lemma block_one (k m : ℕ) : blockExt k m 0 1 = 1 := by
  ext (i | (i | i)) (j | (j | j)) <;>
    simp [blockExt, Matrix.one_apply]

end OMA.P_mo_125073

open OMA.P_mo_125073

theorem OMA.solution : type_of% @OMA.S_mo_125073.main := by
  refine ⟨fun _ X => split_skew X, ?_, reductive, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n A B ha hb
    have hA := skew_trace_re ha
    have hB := skew_trace_re hb
    rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    constructor
    · intro h
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hA, hB] at hr hi
      exact ⟨Complex.ext hA hi, Complex.ext hB hr⟩
    · rintro ⟨h, k⟩
      simp [h, k]
  · intro z w
    refine ⟨unip_mul z w, ?_⟩
    change unipLie z * unipLie w - unipLie w * unipLie z = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipLie, Matrix.mul_apply, Fin.sum_univ_two]
  · intro z h
    rcases h with h | ⟨m, hm, h⟩
    · change (unipMat z).conjTranspose * unipMat z = 1 at h
      simpa [unipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.one_apply, Complex.star_def] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    · rw [unip_pow] at h
      have hz : (m : ℂ) * z = 0 := by
        simpa [unipMat, Matrix.one_apply] using
          congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
      exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  · intro φ h w m hm hw
    have h1 : φ 1 = 0 := by have hh := h 1 1 one_ne_zero one_ne_zero; simp at hh; exact hh
    have hw' : w ≠ 0 := by intro e; simp [e, hm.ne'] at hw
    have hp (k : ℕ) : φ (w ^ k) = (k : ℂ) * φ w := by
      induction k with
      | zero => simp [h1]
      | succ k ih => rw [pow_succ, h _ _ (pow_ne_zero _ hw') hw', ih, Nat.cast_succ, add_mul, one_mul]
    have hz := hp m
    rw [hw, h1] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  · intro ψ h h1 hI a b
    let f : ℂ →+ ℂ :=
      { toFun := ψ
        map_zero' := by have hh := h 0 0; simp at hh; exact hh
        map_add' := h }
    have ha := map_rat_smul f a (1 : ℂ)
    have hb := map_rat_smul f b Complex.I
    simp only [Rat.smul_def] at ha hb
    change ψ ((a : ℂ) * 1) = (a : ℂ) * ψ 1 at ha
    change ψ ((b : ℂ) * Complex.I) = (b : ℂ) * ψ Complex.I at hb
    rw [h, ← mul_one (a : ℂ), ha, hb, h1, hI]
    simp
  · intro k m v w A B
    refine ⟨block_mul k m v w A B, block_one k m, ?_, ?_, ?_⟩
    · simp only [block_mul, one_mul, mul_one, add_comm]
    · simp only [pow_two, sub_mul, mul_sub, one_mul, mul_one, block_mul]
      ext (i | (i | i)) (j | (j | j)) <;>
        simp [blockExt, Matrix.one_apply, Pi.add_apply] <;> ring
    · constructor
      · intro h
        exact ⟨funext fun i => congrArg (fun M => M (.inl i) (.inr (.inl ()))) h,
          Matrix.ext fun i j => congrArg (fun M => M (.inr (.inr i)) (.inr (.inr j))) h⟩
      · rintro ⟨rfl, rfl⟩
        rfl
