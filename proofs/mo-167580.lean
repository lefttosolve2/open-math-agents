import OMAStatements.S_mo_167580

open Matrix OMA.S_mo_167580
namespace Hodge
variable {I : Type} [Fintype I] {k : ℕ} {p : I → ℤ} {Q R : Matrix I I ℂ}

private theorem cut_collect {f : ℤ → Matrix I I ℂ} (hf : Tangent k p Q f) :
    cut p (collect p f) = f := by
  funext a
  ext i j
  simp only [cut, collect, of_apply]
  split
  · next h => exact (hf.2.1 a (p j) i j h.1 h.2 le_rfl).symm
  · next h => exact (hf.1 a i j h).symm

private theorem project (hq : Polar k p Q) (X : Matrix I I ℂ) :
    Q * collect p (cut p X) = mask k p (Q * X) := by
  ext i j
  simp only [mask, of_apply, Matrix.mul_apply, collect, cut]
  split
  · next h =>
      apply Finset.sum_congr rfl
      intro l _
      by_cases e : p i + p l = k
      · rw [if_pos (by omega)]
      · rw [hq.2 i l e, zero_mul, zero_mul]
  · next h =>
      apply Finset.sum_eq_zero
      intro l _
      by_cases e : p i + p l = k
      · rw [if_neg (by omega), mul_zero]
      · rw [hq.2 i l e, zero_mul]

private theorem right_cut (hq : Polar k p Q) (X : Matrix I I ℂ)
    (b : ℤ) (i j : I) (h : (k : ℤ) < p i + b) (hj : b ≤ p j) :
    (Q * cut p X b) i j = (Q * X) i j := by
  simp only [Matrix.mul_apply, cut, of_apply]
  apply Finset.sum_congr rfl
  intro l _
  by_cases e : p i + p l = k
  · rw [if_pos (by omega)]
  · rw [hq.2 i l e, zero_mul, zero_mul]

private theorem flipQ (hq : Polar k p Q) (X : Matrix I I ℂ) (i j : I) :
    (Xᵀ * Q) i j = (-1 : ℂ)^k * (Q * X) j i := by
  have e : (Xᵀ * Q)ᵀ = ((-1 : ℂ)^k) • (Q * X) := by
    rw [transpose_mul, transpose_transpose, hq.1, Matrix.smul_mul]
  exact congrArg (fun M : Matrix I I ℂ => M j i) e

private theorem flag_iff (hq : Polar k p Q) (X : Matrix I I ℂ) :
    Tangent k p Q (cut p X) ↔ Blocks k p (mask k p (Q * X)) := by
  constructor
  · intro hf
    constructor
    · intro i j h
      simp [mask, not_lt.mpr h]
    · intro i j
      by_cases h : (k : ℤ) < p i + p j
      · have h' : (k : ℤ) < p j + p i := by omega
        have e := hf.2.2 (p j) (p i) j i h' le_rfl le_rfl
        rw [Matrix.add_apply, flipQ hq, right_cut hq X _ _ _ h le_rfl,
          right_cut hq X _ _ _ h' le_rfl] at e
        simp only [mask, of_apply, if_pos h, if_pos h', neg_mul]
        exact eq_neg_of_add_eq_zero_right e
      · simp [mask, h, show ¬ (k : ℤ) < p j + p i by omega]
  · intro hb
    refine ⟨?_, ?_, ?_⟩
    · intro a i j h
      simp [cut, h]
    · intro a b i j hi hab hj
      simp [cut, hi, hj, hi.trans_le hab, hab.trans hj]
    · intro a b i j h hi hj
      have h₁ : (k : ℤ) < p j + a := by omega
      have h₂ : (k : ℤ) < p i + b := by omega
      have e := hb.2 j i
      simp only [mask, of_apply, if_pos (show (k : ℤ) < p i + p j by omega),
        if_pos (show (k : ℤ) < p j + p i by omega)] at e
      rw [Matrix.add_apply, flipQ hq, right_cut hq X _ _ _ h₁ hi,
        right_cut hq X _ _ _ h₂ hj, e, neg_mul, add_neg_cancel]

private theorem encode_cut (hq : Polar k p Q) (X : Matrix I I ℂ) :
    encode p Q (cut p X) = mask k p (Q * X) := project hq X

private theorem encode_flag (hq : Polar k p Q) {f : ℤ → Matrix I I ℂ}
    (hf : Tangent k p Q f) : Blocks k p (encode p Q f) := by
  have h := (flag_iff hq (collect p f)).mp (by rwa [cut_collect hf])
  rw [← encode_cut hq, cut_collect hf] at h
  exact h

variable [DecidableEq I]

private theorem decode_flag (hq : Polar k p Q) (hr : Q * R = 1)
    {B : Matrix I I ℂ} (hb : Blocks k p B) :
    Tangent k p Q (cut p (R * B)) ∧ encode p Q (cut p (R * B)) = B := by
  have h : mask k p (Q * (R * B)) = B := by
    rw [← Matrix.mul_assoc, hr, Matrix.one_mul]
    ext i j
    simp only [mask, of_apply]
    split
    · rfl
    · next h => exact (hb.1 i j (by omega)).symm
  rw [flag_iff hq, encode_cut hq, h]
  exact ⟨hb, rfl⟩

private theorem decode_encode (hr : R * Q = 1) {f : ℤ → Matrix I I ℂ}
    (hf : Tangent k p Q f) : cut p (R * encode p Q f) = f := by
  change cut p (R * (Q * collect p f)) = f
  rw [← Matrix.mul_assoc, hr, Matrix.one_mul, cut_collect hf]

omit [DecidableEq I] in
private theorem reframe_cut {A C : Matrix I I ℂ} (ha : Filtered p A)
    (hc : Filtered p C) (X : Matrix I I ℂ) :
    reframe p A C (cut p X) = cut p (C * X * A) := by
  funext a
  ext i j
  simp only [reframe, cut, of_apply]
  split
  · next h =>
      simp only [Matrix.mul_apply, of_apply]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : p l < p j
      · rw [ha l j hl, mul_zero, mul_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : p i < p m
      · rw [hc i m hm, zero_mul, zero_mul]
      rw [if_pos (by omega)]
  · rfl

private theorem naturality {A C : Matrix I I ℂ}
    (ha : Filtered p A) (hc : Filtered p C) (hac : A * C = 1)
    (hq' : Polar k p (Aᵀ * Q * A)) {f : ℤ → Matrix I I ℂ} (hf : Tangent k p Q f) :
    encode p (Aᵀ * Q * A) (reframe p A C f) =
      mask k p (Aᵀ * encode p Q f * A) := by
  have h := reframe_cut ha hc (collect p f)
  rw [cut_collect hf] at h
  rw [h, encode_cut hq']
  change mask k p (_ * (C * collect p f * A)) =
    mask k p (Aᵀ * (Q * collect p f) * A)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Aᵀ * Q) A C,
    hac, Matrix.mul_one, Matrix.mul_assoc Aᵀ Q]

section
omit [DecidableEq I]

private theorem sign_rule (n : ℕ) (z : ℂ) :
    -((-1 : ℂ)^n) * z = if Even n then -z else z := by
  by_cases h : Even n
  · simp [h, h.neg_one_pow]
  · simp [h, (Nat.not_even_iff_odd.mp h).neg_one_pow]

private theorem twice (n : ℕ) (z : ℂ) :
    -((-1 : ℂ)^n) * (-((-1 : ℂ)^n) * z) = z := by
  simp only [sign_rule]
  split <;> simp

omit [Fintype I] in
private theorem upper_apply (B : Matrix I I ℂ) (i j : I) :
    upper p B i j = if p i ≤ p j then B i j else 0 := rfl

omit [Fintype I] in
private theorem split_blocks : Set.BijOn (upper p) {B | Blocks k p B} {U | Pieces k p U} := by
  refine ⟨?_, ?_, ?_⟩
  · intro B (h : Blocks k p B)
    constructor
    · intro i j hij
      rw [upper_apply]
      split
      · exact h.1 i j (by omega)
      · rfl
    · intro i j hij
      rw [upper_apply, upper_apply, if_pos hij.ge, if_pos hij.le, h.2 i j, sign_rule]
  · intro B (h : Blocks k p B) D (g : Blocks k p D) e
    have same : ∀ i j, p i ≤ p j → B i j = D i j := by
      intro i j hij
      have eq := congrArg (fun M : Matrix I I ℂ => M i j) e
      simpa only [upper_apply, if_pos hij] using eq
    ext i j
    rcases le_total (p i) (p j) with hij | hji
    · exact same i j hij
    · rw [h.2 j i, g.2 j i, same j i hji]
  · intro U (h : Pieces k p U)
    let B : Matrix I I ℂ := Matrix.of fun i j =>
      if p i ≤ p j then U i j else -((-1 : ℂ)^k) * U j i
    refine ⟨B, ?_, ?_⟩
    · constructor
      · intro i j hij
        simp [B, h.1 i j (.inl hij), h.1 j i (.inl (by omega))]
      · intro i j
        simp only [B, of_apply]
        rcases lt_trichotomy (p i) (p j) with e | e | e
        · rw [if_neg (by omega), if_pos e.le]
        · rw [if_pos e.ge, if_pos e.le, h.2 i j e, sign_rule]
        · rw [if_pos e.le, if_neg (by omega), twice]
    · ext i j
      rw [upper_apply]
      split
      · next e => simp [B, e]
      · next e => exact (h.1 i j (.inr (by omega))).symm

private theorem change_blocks (A : Matrix I I ℂ) {B : Matrix I I ℂ} (hb : Blocks k p B) :
    Blocks k p (mask k p (Aᵀ * B * A)) := by
  have ht : Bᵀ = -((-1 : ℂ)^k) • B := by
    ext i j
    exact hb.2 i j
  have e : (Aᵀ * B * A)ᵀ = -((-1 : ℂ)^k) • (Aᵀ * B * A) := by
    rw [transpose_mul, transpose_mul, transpose_transpose, ht,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  constructor
  · intro i j h
    simp [mask, not_lt.mpr h]
  · intro i j
    by_cases h : (k : ℤ) < p i + p j
    · simp only [mask, of_apply, if_pos h, if_pos (show (k : ℤ) < p j + p i by omega)]
      exact congrArg (fun M : Matrix I I ℂ => M i j) e
    · simp [mask, h, show ¬ (k : ℤ) < p j + p i by omega]

end

section
omit [DecidableEq I]

private theorem lie_iff (hq : Polar k p Q) (X : Matrix I I ℂ) :
    Xᵀ * Q + Q * X = 0 ↔ ∀ i j, (Q * X) j i = -((-1 : ℂ)^k) * (Q * X) i j := by
  constructor
  · intro h i j
    have e := congrArg (fun M : Matrix I I ℂ => M j i) h
    simp only [Matrix.add_apply, flipQ hq, Matrix.zero_apply] at e
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_right e
  · intro h
    ext i j
    rw [Matrix.add_apply, flipQ hq, h j i, neg_mul, add_neg_cancel, Matrix.zero_apply]

private theorem homogeneous (hq : Polar k p Q) (f : ℤ → Matrix I I ℂ) :
    Tangent k p Q f ↔ ∃ X : Matrix I I ℂ, Xᵀ * Q + Q * X = 0 ∧ cut p X = f := by
  constructor
  · intro hf
    exact ⟨collect p f, (lie_iff hq _).mpr (encode_flag hq hf).2, cut_collect hf⟩
  · rintro ⟨X, hx, rfl⟩
    rw [flag_iff hq]
    constructor
    · intro i j h
      simp [mask, not_lt.mpr h]
    · intro i j
      by_cases h : (k : ℤ) < p i + p j
      · simp only [mask, of_apply, if_pos h, if_pos (show (k : ℤ) < p j + p i by omega)]
        exact (lie_iff hq X).mp hx i j
      · simp [mask, h, show ¬ (k : ℤ) < p j + p i by omega]

omit [Fintype I] in
private theorem stabilizer (X Y : Matrix I I ℂ) :
    cut p X = cut p Y ↔ Filtered p (X - Y) := by
  constructor
  · intro e i j h
    have he := congrArg (fun f : ℤ → Matrix I I ℂ => f (p j) i j) e
    rw [Matrix.sub_apply, sub_eq_zero]
    simpa [cut, h] using he
  · intro h
    funext a
    ext i j
    simp only [cut, of_apply]
    split
    · next e => exact sub_eq_zero.mp (h i j (e.1.trans_le e.2))
    · rfl

end

private theorem bijective (hq : Polar k p Q) (hr : Q * R = 1) (hl : R * Q = 1) :
    Set.BijOn (encode p Q) {f | Tangent k p Q f} {B | Blocks k p B} := by
  refine ⟨fun _ hf => encode_flag hq hf, ?_, ?_⟩
  · intro f hf g hg e
    calc
      f = cut p (R * encode p Q f) := (decode_encode hl hf).symm
      _ = cut p (R * encode p Q g) := by rw [e]
      _ = g := decode_encode hl hg
  · intro B hb
    exact ⟨cut p (R * B), decode_flag hq hr hb⟩

omit [DecidableEq I] in
private theorem graded (A B : Matrix I I ℂ) (d : ℤ) (ha : Filtered p A)
    (hd : (k : ℤ) < d) (hb : ∀ i j, d < p i + p j → B i j = 0)
    (i j : I) (h : d ≤ p i + p j) :
    mask k p (Aᵀ * B * A) i j = ((gradedFrame p A)ᵀ * B * gradedFrame p A) i j := by
  simp only [mask, of_apply, if_pos (hd.trans_le h), Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, gradedFrame]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : p m < p i
  · simp [ha m i hm]
  by_cases hl : p l < p j
  · simp [ha l j hl]
  by_cases e : d < p m + p l
  · simp [hb m l e]
  rw [if_pos (show p m = p i by omega), if_pos (show p l = p j by omega)]

end Hodge

open Hodge

theorem OMA.solution : type_of% @OMA.S_mo_167580.main := by
  intro k _ I instI decI p Q R hq hr hl
  refine ⟨homogeneous hq, stabilizer, bijective hq hr hl, split_blocks, ?_, graded⟩
  intro A C ha hc hac _ hq' f hf
  have e := naturality ha hc hac hq' hf
  refine ⟨?_, e⟩
  have hb := change_blocks A (encode_flag hq hf)
  rw [← e] at hb
  have h := reframe_cut ha hc (collect p f)
  rw [cut_collect hf] at h
  rw [h, encode_cut hq'] at hb
  rw [h, flag_iff hq']
  exact hb
