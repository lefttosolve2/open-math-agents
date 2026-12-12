import OMAStatements.S_mo_167580
import Mathlib

-- Problem: mo-167580
-- Upstream: https://mathoverflow.net/questions/167580
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Matrix OMA.S_mo_167580
namespace OMA.Aux_mo_167580
variable {I : Type} [Fintype I] {k : ℕ} {p : I → ℤ}
  {Q R X : Matrix I I ℂ} {f : ℤ → Matrix I I ℂ}

lemma recover (h : Tangent k p Q f) : cut p (collect p f) = f := by
  funext a
  ext i j
  simp only [cut, collect, of_apply]
  split
  next e => exact (h.2.1 a (p j) i j e.1 e.2 le_rfl).symm
  next e => exact (h.1 a i j e).symm

lemma low (q : Polar k p Q) (h : Tangent k p Q f) (i j : I)
    (e : p i + p j ≤ k) : (Q * collect p f) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases t : p i + p l = k
  · exact mul_eq_zero_of_right _ (h.1 (p j) l j (by omega))
  · rw [q.2 i l t, zero_mul]

lemma flipQ (q : Polar k p Q) (X : Matrix I I ℂ) (i j : I) :
    (Xᵀ * Q) i j = (-1 : ℂ)^k * (Q * X) j i := by
  have e := congrArg (fun M : Matrix I I ℂ => M j i)
    (show (Xᵀ * Q)ᵀ = ((-1 : ℂ)^k) • (Q * X) by
      rw [transpose_mul, transpose_transpose, q.1, Matrix.smul_mul])
  exact e

lemma liftF (q : Polar k p Q) (h : Tangent k p Q f) :
    (collect p f)ᵀ * Q + Q * collect p f = 0 := by
  ext i j
  by_cases e : (k : ℤ) < p i + p j
  · simpa only [Matrix.zero_apply, Matrix.add_apply, Matrix.mul_apply, transpose_apply, collect, of_apply]
      using h.2.2 (p i) (p j) i j e le_rfl le_rfl
  · rw [Matrix.add_apply, flipQ q, low q h j i (by omega), low q h i j (by omega)]
    simp

lemma tangentCut (q : Polar k p Q) (h : Xᵀ * Q + Q * X = 0) :
    Tangent k p Q (cut p X) := by
  refine ⟨fun a i j e => by simp [cut, e], ?_, ?_⟩
  · intro a b i j e g t
    simp [cut, e, show a ≤ p j by omega, show p i < b by omega, t]
  intro a b i j e g t
  change _ = (0 : Matrix I I ℂ) i j
  rw [← h]
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, cut, of_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    by_cases u : p l + p j = k
    · rw [if_pos ⟨by omega, g⟩]
    · simp [q.2 l j u]
  · apply Finset.sum_congr rfl
    intro l _
    by_cases u : p i + p l = k
    · rw [if_pos ⟨by omega, t⟩]
    · simp [q.2 i l u]

lemma masked (q : Polar k p Q) (X : Matrix I I ℂ) :
    encode p Q (cut p X) = mask k p (Q * X) := by
  change Q * collect p (cut p X) = _
  ext i j
  simp only [mask, Matrix.mul_apply, of_apply, collect, cut]
  split
  next e =>
    apply Finset.sum_congr rfl
    intro l _
    by_cases u : p i + p l = k
    · rw [if_pos ⟨by omega, le_rfl⟩]
    · simp [q.2 i l u]
  next e =>
    apply Finset.sum_eq_zero
    intro l _
    by_cases u : p i + p l = k
    · rw [if_neg (by omega), mul_zero]
    · rw [q.2 i l u, zero_mul]

lemma signSq (k : ℕ) : (-((-1 : ℂ)^k)) * (-((-1 : ℂ)^k)) = 1 := by
  rw [neg_mul_neg, ← mul_pow]
  simp

lemma diag (k : ℕ) (z : ℂ) :
    -((-1 : ℂ)^k) * z = if Even k then -z else z := by
  rcases Nat.even_or_odd k with h | h
  · simp [h, h.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr h, h.neg_one_pow]

omit [Fintype I] in
lemma piecesBij (k : ℕ) (p : I → ℤ) :
    Set.BijOn (upper p) {B | Blocks k p B} {U | Pieces k p U} := by
  have up (B : Matrix I I ℂ) (i j : I) :
      upper p B i j = if p i ≤ p j then B i j else 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro B h
    constructor
    · intro i j e
      rw [up]
      split
      · exact h.1 i j (by omega)
      · rfl
    · intro i j e
      rw [up, up, if_pos e.ge, if_pos e.le, h.2 i j, diag]
  · intro B h D g e
    have same (i j : I) (t : p i ≤ p j) : B i j = D i j := by
      simpa only [up, if_pos t] using congrArg (fun M : Matrix I I ℂ => M i j) e
    ext i j
    rcases le_total (p i) (p j) with t | t
    · exact same i j t
    · rw [h.2 j i, g.2 j i, same j i t]
  · intro U h
    refine ⟨Matrix.of fun i j => if p i ≤ p j then U i j else -((-1 : ℂ)^k) * U j i,
      ⟨?_, ?_⟩, ?_⟩
    · intro i j e
      simp only [of_apply]
      split
      · exact h.1 i j (.inl e)
      · rw [h.1 j i (.inl (by omega)), mul_zero]
    · intro i j
      simp only [of_apply]
      rcases lt_trichotomy (p i) (p j) with t | t | t
      · rw [if_neg t.not_ge, if_pos t.le]
      · rw [if_pos t.ge, if_pos t.le, diag, h.2 i j t]
      · rw [if_pos t.le, if_neg t.not_ge, ← mul_assoc, signSq, one_mul]
    · ext i j
      rw [up, of_apply]
      split
      next => rfl
      next t => exact (h.1 i j (.inr (by omega))).symm

lemma changeCut {A C : Matrix I I ℂ} (ha : Filtered p A) (hc : Filtered p C)
    (X : Matrix I I ℂ) : reframe p A C (cut p X) = cut p (C * X * A) := by
  funext a
  ext i j
  simp only [reframe, cut, of_apply, Matrix.mul_apply]
  split
  next e =>
    apply Finset.sum_congr rfl
    intro l _
    by_cases t : p l < p j
    · simp [ha l j t]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    by_cases u : p i < p m
    · simp [hc i m u]
    rw [if_pos (by omega)]
  next => rfl

lemma graded (A B : Matrix I I ℂ) (d : ℤ) (ha : Filtered p A) (hd : (k : ℤ) < d)
    (hb : ∀ i j, d < p i + p j → B i j = 0)
    (i j : I) (e : d ≤ p i + p j) :
    mask k p (Aᵀ * B * A) i j =
      ((gradedFrame p A)ᵀ * B * gradedFrame p A) i j := by
  simp only [mask, of_apply, if_pos (hd.trans_le e), Matrix.mul_apply, transpose_apply,
    gradedFrame, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  by_cases t : p l < p j
  · simp [ha l j t, t.ne]
  by_cases u : p m < p i
  · simp [ha m i u, u.ne]
  by_cases v : d < p m + p l
  · simp [hb m l v]
  rw [if_pos (by omega), if_pos (by omega)]

variable [DecidableEq I]

lemma encodeBij (q : Polar k p Q) (qr : Q * R = 1) (rq : R * Q = 1) :
    Set.BijOn (encode p Q) {f | Tangent k p Q f} {B | Blocks k p B} := by
  refine ⟨?_, ?_, ?_⟩
  · intro f h
    change Blocks k p (Q * collect p f)
    refine ⟨low q h, ?_⟩
    intro i j
    have e := congrArg (fun M : Matrix I I ℂ => M j i) (liftF q h)
    simp only [Matrix.add_apply, flipQ q, Matrix.zero_apply] at e
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e)
  · intro f h g t e
    change Q * collect p f = Q * collect p g at e
    have u := congrArg (fun M => R * M) e
    simp only [← Matrix.mul_assoc, rq, Matrix.one_mul] at u
    exact (recover h).symm.trans ((congrArg (cut p) u).trans (recover t))
  · intro B h
    have eq : Q * (R * B) = B := by rw [← Matrix.mul_assoc, qr, Matrix.one_mul]
    refine ⟨cut p (R * B), tangentCut q ?_, ?_⟩
    · ext i j
      rw [Matrix.add_apply, flipQ q, eq, h.2 i j, neg_mul, mul_neg, ← mul_assoc, Matrix.zero_apply]
      have sq := signSq k
      rw [neg_mul_neg] at sq
      rw [sq]
      ring
    · rw [masked q, eq]
      ext i j
      simp only [mask, of_apply]
      split
      · rfl
      · exact (h.1 i j (by omega)).symm

lemma transition (q : Polar k p Q) {A C : Matrix I I ℂ}
    (ha : Filtered p A) (hc : Filtered p C) (ac : A * C = 1)
    (q' : Polar k p (Aᵀ * Q * A)) (h : Tangent k p Q f) :
    Tangent k p (Aᵀ * Q * A) (reframe p A C f) ∧
    encode p (Aᵀ * Q * A) (reframe p A C f) = mask k p (Aᵀ * encode p Q f * A) := by
  let Y := collect p f
  have e : reframe p A C f = cut p (C * Y * A) := by
    exact (congrArg (reframe p A C) (recover h).symm).trans (changeCut ha hc Y)
  have eq : Aᵀ * Q * A * (C * Y * A) = Aᵀ * (Q * Y) * A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Aᵀ * Q), ac,
      Matrix.mul_one, Matrix.mul_assoc Aᵀ Q Y]
  rw [e]
  constructor
  · apply tangentCut q'
    have ct : Cᵀ * Aᵀ = 1 := by rw [← transpose_mul, ac, transpose_one]
    rw [eq, transpose_mul, transpose_mul]
    have z : Yᵀ * Q + Q * Y = 0 := liftF q h
    have w := congrArg (fun M => Aᵀ * M * A) z
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc] at w
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Cᵀ Aᵀ, ct, Matrix.one_mul]
    exact w
  · rw [masked q', eq]
    rfl

end OMA.Aux_mo_167580

open OMA.Aux_mo_167580

theorem OMA.solution : type_of% @OMA.S_mo_167580.main := by
  intro k _ I _ _ p Q R q qr rq
  refine ⟨?_, ?_, encodeBij q qr rq, piecesBij k p, ?_, ?_⟩
  · intro f
    constructor
    · intro h
      exact ⟨collect p f, liftF q h, recover h⟩
    · rintro ⟨X, h, rfl⟩
      exact tangentCut q h
  · intro X Y
    constructor
    · intro h i j t
      have e := congrArg (fun g : ℤ → Matrix I I ℂ => g (p j) i j) h
      rw [Matrix.sub_apply, sub_eq_zero]
      simpa [cut, t] using e
    · intro h
      funext a
      ext i j
      simp only [cut, of_apply]
      split
      next e => exact sub_eq_zero.mp (h i j (by omega))
      next => rfl
  · intro A C ha hc ac _ q' f h
    exact transition q ha hc ac q' h
  · exact fun A B d => graded A B d
