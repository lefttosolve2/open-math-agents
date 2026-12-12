import OMAStatements.S_mo_167580

open OMA.S_mo_167580 Matrix

namespace OMA.P_mo_167580

variable {I : Type} [Fintype I] {k : ℕ} {p : I → ℤ}
variable {Q R X : Matrix I I ℂ}

lemma sign_sq : ((-1 : ℂ)^k) * ((-1 : ℂ)^k) = 1 := by
  rw [← mul_pow]
  norm_num

lemma reverse_skew {u v : ℂ} (h : v = -((-1 : ℂ)^k) * u) :
    u = -((-1 : ℂ)^k) * v := by
  rw [h, ← mul_assoc, neg_mul_neg, sign_sq, one_mul]

lemma cut_entry (a : ℤ) (i j : I) :
    cut p X a i j = if p i < a ∧ a ≤ p j then X i j else 0 := rfl

lemma right_cut (hQ : Polar k p Q) {a : ℤ} {i j : I} (h : (k : ℤ) < p i + a)
    (hj : a ≤ p j) : (Q * cut p X a) i j = (Q * X) i j := by
  simp only [Matrix.mul_apply, cut_entry]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : p i + p r = k
  · rw [if_pos ⟨by omega, hj⟩]
  · rw [hQ.2 i r hr, zero_mul, zero_mul]

lemma left_cut (hQ : Polar k p Q) {a : ℤ} {i j : I} (h : (k : ℤ) < a + p j)
    (hi : a ≤ p i) : ((cut p X a)ᵀ * Q) i j = (Xᵀ * Q) i j := by
  simp only [Matrix.mul_apply, transpose_apply, cut_entry]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : p r + p j = k
  · rw [if_pos ⟨by omega, hi⟩]
  · rw [hQ.2 r j hr, mul_zero, mul_zero]

lemma encode_cut (hQ : Polar k p Q) : encode p Q (cut p X) = mask k p (Q * X) := by
  ext i j
  change (Q * cut p X (p j)) i j = if (k : ℤ) < p i + p j then (Q * X) i j else 0
  split
  · rename_i h
    exact right_cut hQ h le_rfl
  · rename_i h
    simp only [Matrix.mul_apply, cut_entry]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : p i + p r = k
    · rw [if_neg (by omega), mul_zero]
    · rw [hQ.2 i r hr, zero_mul]

lemma skew_entry (hQ : Polar k p Q) (i j : I) :
    (Xᵀ * Q) i j = ((-1 : ℂ)^k) * (Q * X) j i := by
  have h : Xᵀ * Q = (Qᵀ * X)ᵀ := by rw [transpose_mul, transpose_transpose]
  rw [h, hQ.1, Matrix.smul_mul] <;> rfl

lemma tangent_cut (hQ : Polar k p Q) (hX : Xᵀ * Q + Q * X = 0) :
    Tangent k p Q (cut p X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a i j h
    simp [cut_entry, h]
  · intro a b i j hi hab hj
    simp [cut_entry, hi, hj, hi.trans_le hab, hab.trans hj]
  · intro a b i j hab hi hj
    rw [Matrix.add_apply, left_cut hQ (j := j) (by omega) hi,
      right_cut hQ (i := i) (by omega) hj,
      ← Matrix.add_apply, hX, Matrix.zero_apply]

lemma cut_collect {f : ℤ → Matrix I I ℂ} (hf : Tangent k p Q f) :
    cut p (collect p f) = f := by
  funext a
  ext i j
  rw [cut_entry]
  split
  · rename_i h
    exact (hf.2.1 a (p j) i j h.1 h.2 le_rfl).symm
  · rename_i h
    exact (hf.1 a i j h).symm

lemma encoded_blocks (hQ : Polar k p Q) {f : ℤ → Matrix I I ℂ} (hf : Tangent k p Q f) :
    Blocks k p (encode p Q f) := by
  let X := collect p f
  have hc : cut p X = f := cut_collect hf
  have he : encode p Q f = mask k p (Q * X) := by rw [← hc]; exact encode_cut hQ
  refine ⟨fun i j h => by rw [he]; exact if_neg (not_lt.mpr h), ?_⟩
  intro i j
  rw [he]
  change (if (k : ℤ) < p j + p i then (Q * X) j i else 0) =
    -((-1 : ℂ)^k) * (if (k : ℤ) < p i + p j then (Q * X) i j else 0)
  by_cases h : (k : ℤ) < p i + p j
  · have hz := hf.2.2 (p i) (p j) i j h le_rfl le_rfl
    rw [← hc, Matrix.add_apply, left_cut hQ h le_rfl, right_cut hQ h le_rfl,
      skew_entry hQ] at hz
    rw [if_pos (by omega), if_pos h]
    apply reverse_skew
    linear_combination hz
  · simp [h, show ¬ (k : ℤ) < p j + p i by omega]

lemma matrix_skew (hQ : Polar k p Q) {B : Matrix I I ℂ}
    (hB : ∀ i j, B j i = -((-1 : ℂ)^k) * B i j)
    (he : Q * X = B) : Xᵀ * Q + Q * X = 0 := by
  ext i j
  rw [Matrix.add_apply, skew_entry hQ, he, hB i j, Matrix.zero_apply]
  rw [neg_mul, mul_neg, ← mul_assoc, sign_sq, one_mul, neg_add_cancel]

lemma lift_tangent [DecidableEq I] (hQ : Polar k p Q) (hQR : Q * R = 1) (hRQ : R * Q = 1)
    {f : ℤ → Matrix I I ℂ} (hf : Tangent k p Q f) :
    ∃ X : Matrix I I ℂ, Xᵀ * Q + Q * X = 0 ∧ cut p X = f ∧ Q * X = encode p Q f := by
  have he : R * encode p Q f = collect p f := by
    change R * (Q * collect p f) = _
    rw [← Matrix.mul_assoc, hRQ, Matrix.one_mul]
  refine ⟨R * encode p Q f, ?_, ?_, ?_⟩
  · apply matrix_skew hQ (encoded_blocks hQ hf).2
    rw [← Matrix.mul_assoc, hQR, Matrix.one_mul]
  · rw [he, cut_collect hf]
  · rw [← Matrix.mul_assoc, hQR, Matrix.one_mul]

lemma mask_blocks {B : Matrix I I ℂ} (hB : Blocks k p B) : mask k p B = B := by
  ext i j
  change (if (k : ℤ) < p i + p j then B i j else 0) = B i j
  split
  · rfl
  · exact (hB.1 i j (by omega)).symm

lemma sandwich {L M A L' M' A' : Matrix I I ℂ} {i j : I}
    (h : ∀ r t, L i r * M r t * A t j = L' i r * M' r t * A' t j) :
    (L * M * A) i j = (L' * M' * A') i j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => h r t

lemma reframe_cut {A C : Matrix I I ℂ} (hA : Filtered p A) (hC : Filtered p C) :
    reframe p A C (cut p X) = cut p (C * X * A) := by
  funext a
  ext i j
  change cut p (C * cut p X a * A) a i j = _
  simp only [cut_entry]
  split
  · rename_i h
    apply sandwich
    intro r t
    by_cases hr : p i < p r
    · simp [hC i r hr]
    by_cases ht : p t < p j
    · simp [hA t j ht]
    rw [cut_entry, if_pos ⟨by omega, by omega⟩]
  · rfl

lemma piece_bij : Set.BijOn (upper p) {B | Blocks k p B} {U | Pieces k p U} := by
  have up (B : Matrix I I ℂ) (i j : I) :
      upper p B i j = if p i ≤ p j then B i j else 0 := rfl
  have parity (z : ℂ) : (if Even k then -z else z) = -((-1 : ℂ)^k) * z := by
    rw [neg_one_pow_eq_ite]
    split <;> simp_all
  refine ⟨?_, ?_, ?_⟩
  · intro B (hB : Blocks k p B)
    refine ⟨?_, fun i j h => by simp [up, h, parity, hB.2 i j]⟩
    intro i j h
    rw [up]
    rcases h with h | h
    · simp [hB.1 i j h]
    · simp [not_le.mpr h]
  · intro B (hB : Blocks k p B) D (hD : Blocks k p D) h
    ext i j
    by_cases hij : p i ≤ p j
    · simpa [up, hij] using congrArg (fun M : Matrix I I ℂ => M i j) h
    · have hji : p j ≤ p i := by omega
      rw [hB.2 j i, hD.2 j i]
      congr 1
      simpa [up, hji] using congrArg (fun M : Matrix I I ℂ => M j i) h
  · intro U (hU : Pieces k p U)
    let B : Matrix I I ℂ := Matrix.of fun i j =>
      if p i ≤ p j then U i j else -((-1 : ℂ)^k) * U j i
    have b (i j : I) : B i j = if p i ≤ p j then U i j else -((-1 : ℂ)^k) * U j i := rfl
    refine ⟨B, ⟨?_, ?_⟩, ?_⟩
    · intro i j h
      simp [b, hU.1 i j (Or.inl h), hU.1 j i (Or.inl (by omega))]
    · intro i j
      rcases lt_trichotomy (p i) (p j) with h | h | h
      · simp [b, h.le, not_le.mpr h]
      · simpa [b, h] using (hU.2 i j h).trans (parity (U i j))
      · simp only [b, if_pos h.le, if_neg (not_le.mpr h)]
        exact reverse_skew (k := k) (u := U j i) rfl
    · ext i j
      by_cases h : p i ≤ p j
      · simp [up, b, h]
      · simp [up, h, hU.1 i j (Or.inr (by omega))]

end OMA.P_mo_167580

open OMA.P_mo_167580

theorem OMA.solution : type_of% @OMA.S_mo_167580.main := by
  intro k _ I _ _ p Q R hQ hQR hRQ
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, piece_bij, ?_, ?_⟩
  · intro f
    constructor
    · intro hf
      obtain ⟨X, hx, hc, _⟩ := lift_tangent hQ hQR hRQ hf
      exact ⟨X, hx, hc⟩
    · rintro ⟨X, hx, rfl⟩
      exact tangent_cut hQ hx
  · intro X Y
    constructor
    · intro h i j hij
      have he := congrArg (fun f : ℤ → Matrix I I ℂ => f (p j) i j) h
      have hxy : X i j = Y i j := by simpa [cut_entry, hij] using he
      simp [Matrix.sub_apply, hxy]
    · intro h
      funext a
      ext i j
      simp only [cut_entry]
      split
      · rename_i ha
        exact sub_eq_zero.mp (h i j (ha.1.trans_le ha.2))
      · rfl
  · intro f hf
    exact encoded_blocks hQ hf
  · intro f hf g hg h
    have he : Q * collect p f = Q * collect p g := h
    have hc := congrArg (fun B : Matrix I I ℂ => R * B) he
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRQ, Matrix.one_mul, Matrix.one_mul] at hc
    rw [← cut_collect (Q := Q) hf, ← cut_collect (Q := Q) hg, hc]
  · intro B (hB : Blocks k p B)
    have he : Q * (R * B) = B := by rw [← Matrix.mul_assoc, hQR, Matrix.one_mul]
    refine ⟨cut p (R * B), tangent_cut hQ (matrix_skew hQ hB.2 he), ?_⟩
    rw [encode_cut hQ, he, mask_blocks hB]
  · intro A C hA hC hAC _ hP f hf
    obtain ⟨X, _, hc, hX⟩ := lift_tangent hQ hQR hRQ hf
    have hB := encoded_blocks hQ hf
    rw [← hc, reframe_cut hA hC]
    have he : (Aᵀ * Q * A) * (C * X * A) = Aᵀ * encode p Q f * A := by
      rw [← hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Aᵀ * Q) A C,
        hAC, Matrix.mul_one, Matrix.mul_assoc Aᵀ Q X]
    have ht : (encode p Q f)ᵀ = -((-1 : ℂ)^k) • encode p Q f := by
      ext i j
      exact hB.2 i j
    have hs : (Aᵀ * Q * A) * (C * X * A) = Aᵀ * encode p Q (cut p X) * A := by rw [hc]; exact he
    refine ⟨?_, by rw [encode_cut hP, hs]⟩
    apply tangent_cut hP
    apply matrix_skew hP (B := Aᵀ * encode p Q f * A) _ he
    intro i j
    have hh : (Aᵀ * encode p Q f * A)ᵀ =
        -((-1 : ℂ)^k) • (Aᵀ * encode p Q f * A) := by
      rw [transpose_mul, transpose_mul, transpose_transpose, ht, Matrix.smul_mul,
        Matrix.mul_smul, ← Matrix.mul_assoc]
    exact congrArg (fun B : Matrix I I ℂ => B i j) hh
  · intro A B d hA hd hB i j hij
    change (if (k : ℤ) < p i + p j then (Aᵀ * B * A) i j else 0) = _
    rw [if_pos (hd.trans_le hij)]
    apply sandwich
    intro r t
    change A r i * B r t * A t j =
      (if p r = p i then A r i else 0) * B r t * (if p t = p j then A t j else 0)
    by_cases hr : p r < p i
    · simp [hA r i hr]
    by_cases ht : p t < p j
    · simp [hA t j ht]
    by_cases h : p r = p i ∧ p t = p j
    · simp [h.1, h.2]
    · simp [hB r t (by omega)]
