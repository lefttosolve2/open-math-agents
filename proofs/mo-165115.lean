import OMAStatements.S_mo_165115
import Mathlib.Tactic

open OMA.S_mo_165115

namespace OMA.P_mo_165115

variable {E : Type*} [Field E]

lemma mat_ext {A B : Mat2 E} (ha : A.a = B.a) (hb : A.b = B.b)
    (hc : A.c = B.c) (hd : A.d = B.d) : A = B := by
  cases A
  cases B
  simp_all

lemma assoc (A B C : Mat2 E) : (A.mul B).mul C = A.mul (B.mul C) := by
  apply mat_ext <;> simp [Mat2.mul] <;> ring

lemma mul_id (A : Mat2 E) : A.mul (redMat 1 0) = A := by
  apply mat_ext <;> simp [Mat2.mul, redMat]

lemma inv_mul (A : Mat2 E) (h : A.det ≠ 0) : A.inv.mul A = redMat 1 0 := by
  apply mat_ext <;> simp only [Mat2.mul, Mat2.inv, redMat] <;> field_simp [h] <;> simp only [Mat2.det] <;> ring

lemma mul_inv (A : Mat2 E) (h : A.det ≠ 0) : A.mul A.inv = redMat 1 0 := by
  apply mat_ext <;> simp only [Mat2.mul, Mat2.inv, redMat] <;> field_simp [h] <;> simp only [Mat2.det] <;> ring

lemma cancel_inv (M F Y : Mat2 E) (h : F.det ≠ 0) :
    M.mul F.inv = Y ↔ M = Y.mul F := by
  constructor
  · intro he
    have h' := congrArg (fun N : Mat2 E => N.mul F) he
    rw [assoc, inv_mul F h, mul_id] at h'
    exact h'
  · intro he
    rw [he, assoc, mul_inv F h, mul_id]

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP E p]

lemma frob_det (A : Mat2 E) : (A.frob p).det = A.det ^ p := by
  simp [Mat2.det, Mat2.frob, sub_pow_char, mul_pow]

lemma det_mul (A B : Mat2 E) : (A.mul B).det = A.det * B.det := by
  simp [Mat2.det, Mat2.mul]
  ring

lemma red_det (x y : E) : (redMat x y).det = x := by simp [redMat, Mat2.det]

lemma gauge_iff (A : Mat2 E) (h : A.det ≠ 0) (x y x' y' : E) :
    (A.mul (redMat x y)).mul (A.frob p).inv = redMat x' y' ↔
      A.a * x = x' * A.a ^ p + y' * A.c ^ p ∧
      A.a * y + A.b = x' * A.b ^ p + y' * A.d ^ p ∧
      A.c * x = A.c ^ p ∧ A.c * y + A.d = A.d ^ p := by
  rw [cancel_inv _ _ _ (by rw [frob_det]; exact pow_ne_zero _ h)]
  constructor
  · intro he
    exact ⟨by simpa [Mat2.mul, redMat, Mat2.frob] using congrArg Mat2.a he,
      by simpa [Mat2.mul, redMat, Mat2.frob] using congrArg Mat2.b he,
      by simpa [Mat2.mul, redMat, Mat2.frob] using congrArg Mat2.c he,
      by simpa [Mat2.mul, redMat, Mat2.frob] using congrArg Mat2.d he⟩
  · rintro ⟨h1, h2, h3, h4⟩
    apply mat_ext
    · simpa [Mat2.mul, redMat, Mat2.frob] using h1
    · simpa [Mat2.mul, redMat, Mat2.frob] using h2
    · simpa [Mat2.mul, redMat, Mat2.frob] using h3
    · simpa [Mat2.mul, redMat, Mat2.frob] using h4

lemma as_add (x a b : E) : twistedAS p x (a + b) = twistedAS p x a + twistedAS p x b := by
  simp [twistedAS, add_pow_char]
  ring

lemma as_neg (x a : E) : twistedAS p x (-a) = -twistedAS p x a := by
  have h := as_add (p := p) x a (-a)
  simp [zero_pow (Fact.out : Nat.Prime p).ne_zero, twistedAS] at h ⊢
  linear_combination -h

lemma as_scale {x x' u : E} (h : x' * u ^ p = u * x) (a : E) :
    twistedAS p x' (u * a) = u * twistedAS p x a := by
  rw [twistedAS, twistedAS, mul_pow, ← mul_assoc, h]
  ring

def params (p : ℕ) (x y x' y' : E) : Prop :=
  ∃ u v a : E, u ≠ 0 ∧ v ≠ 0 ∧ IsFrobFixed p v ∧
    x' * u ^ p = u * x ∧ v * y' = u * y + twistedAS p x' a

lemma borel_params (x y x' y' : E) :
    BorelEquiv p x y x' y' ↔ params p x y x' y' := by
  have hp := (Fact.out : Nat.Prime p).ne_zero
  constructor
  · rintro ⟨u, v, a, hu, hv, H⟩
    have hd : (borelMat u v a).det ≠ 0 := by simpa [Mat2.det, borelMat] using mul_ne_zero hu hv
    obtain ⟨h1,h2,h3,h4⟩ := (gauge_iff _ hd _ _ _ _).1 H
    simp [borelMat, zero_pow hp] at h1 h2 h4
    refine ⟨u,v,a,hu,hv,h4.symm,h1.symm,?_⟩
    unfold twistedAS
    rw [← h4] at h2
    linear_combination -h2
  · rintro ⟨u,v,a,hu,hv,hv',h1,h2⟩
    refine ⟨u,v,a,hu,hv,?_⟩
    have hd : (borelMat u v a).det ≠ 0 := by simpa [Mat2.det, borelMat] using mul_ne_zero hu hv
    apply (gauge_iff _ hd _ _ _ _).2
    unfold IsFrobFixed at hv'
    simp [borelMat, zero_pow hp, hv', h1]
    unfold twistedAS at h2
    linear_combination -h2

lemma borel_gl (x y x' y' : E) : BorelEquiv p x y x' y' → GL2Equiv p x y x' y' := by
  rintro ⟨u,v,a,hu,hv,h⟩
  exact ⟨borelMat u v a, by simpa [borelMat, Mat2.det] using mul_ne_zero hu hv, h⟩

lemma gl_params (x y x' y' : E) (hx : x ≠ 0) :
    GL2Equiv p x y x' y' ↔ params p x y x' y' := by
  constructor
  · rintro ⟨A,hd,H⟩
    have hp := (Fact.out : Nat.Prime p).ne_zero
    obtain ⟨h1,h2,h3,h4⟩ := (gauge_iff _ hd _ _ _ _).1 H
    by_cases hc : A.c = 0
    · have huv : A.a * A.d ≠ 0 := by simpa [Mat2.det, hc] using hd
      refine ⟨A.a,A.d,A.b, (mul_ne_zero_iff.mp huv).1, (mul_ne_zero_iff.mp huv).2, ?_, ?_, ?_⟩
      · simpa [IsFrobFixed,hc] using h4.symm
      · simpa [hc, zero_pow hp] using h1.symm
      · have hfix : A.d ^ p = A.d := by simpa [hc] using h4.symm
        rw [hfix] at h2
        unfold twistedAS
        linear_combination -h2
    · have hg := (cancel_inv _ _ _ (by rw [frob_det]; exact pow_ne_zero _ hd)).1 H
      have hd' := congrArg Mat2.det hg
      simp only [det_mul, red_det, frob_det] at hd'
      have hsplit : twistedAS p x (A.d / A.c) = -y := by
        unfold twistedAS
        rw [div_pow, ← h3]
        field_simp [hc,hx]
        linear_combination h4
      have hy' : twistedAS p x' (A.a / A.c) = y' := by
        unfold twistedAS
        rw [div_pow, ← h3]
        field_simp [hc,hx]
        linear_combination h1 - y' * h3
      refine ⟨A.det,1,A.a / A.c + A.det * (A.d / A.c),hd,one_ne_zero,by simp [IsFrobFixed],hd'.symm,?_⟩
      rw [as_add, as_scale hd'.symm, hsplit, hy']
      ring
  · intro h
    exact borel_gl _ _ _ _ ((borel_params _ _ _ _).2 h)

lemma split_iff (x y : E) (hx : x ≠ 0) :
    GL2Equiv p x y x 0 ↔ ∃ a : E, y = twistedAS p x a := by
  rw [gl_params _ _ _ _ hx]
  constructor
  · rintro ⟨u,v,a,hu,hv,hfix,h1,h2⟩
    have hs := as_scale h1 (a / u)
    rw [mul_div_cancel₀ _ hu] at hs
    refine ⟨-(a / u),?_⟩
    rw [as_neg]
    apply mul_left_cancel₀ hu
    linear_combination -h2 - hs
  · rintro ⟨a,ha⟩
    refine ⟨1,1,-a,one_ne_zero,one_ne_zero,by simp [IsFrobFixed],by simp,?_⟩
    simp [as_neg, ha]

lemma unip_formula (x y a : E) :
    ((unipMat a).mul (redMat x y)).mul ((unipMat a).frob p).inv =
    redMat x (y - a ^ p * x + a) := by
  apply mat_ext <;> simp [Mat2.mul, Mat2.inv, Mat2.frob, Mat2.det, redMat, unipMat,
    zero_pow (Fact.out : Nat.Prime p).ne_zero] <;> ring

end OMA.P_mo_165115

open OMA.P_mo_165115

theorem OMA.solution : type_of% @OMA.S_mo_165115.main := by
  intro E _ p _ _
  refine ⟨⟨unip_formula, as_add, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x c a hc
    apply as_scale
    rw [hc]
    ring
  · intro x y y'
    constructor
    · rintro ⟨a,h⟩
      rw [unip_formula] at h
      have h' := congrArg Mat2.b h
      change y - a ^ p * x + a = y' at h'
      refine ⟨a,?_⟩
      unfold twistedAS
      linear_combination -h'
    · rintro ⟨a,h⟩
      refine ⟨a,?_⟩
      rw [unip_formula]
      apply mat_ext <;> simp [redMat]
      unfold twistedAS at h
      linear_combination -h
  · intro x x' y y' hx hx'
    have h := gl_params (p := p) x y x' y' hx
    exact ⟨h.trans (borel_params x y x' y').symm, h⟩
  · intro x y hx
    refine ⟨split_iff x y hx,?_⟩
    intro H x' y' hx' A hd hg
    by_contra hc
    apply H
    obtain ⟨_,_,h3,h4⟩ := (gauge_iff _ hd _ _ _ _).1 hg
    apply (gl_params _ _ _ _ hx).2
    refine ⟨A.c,1,A.d,hc,one_ne_zero,by simp [IsFrobFixed],by simpa using h3.symm,?_⟩
    simp [twistedAS]
    linear_combination -h4
  · intro hf
    have hf' (a : E) : a ^ p = a := hf a
    have hn : ¬ GL2Equiv p (1 : E) 1 1 0 := by
      intro h
      obtain ⟨a,ha⟩ := (split_iff _ _ one_ne_zero).1 h
      simp [twistedAS,hf'] at ha
    have hy (y : E) (h : y ≠ 0) : GL2Equiv p (1 : E) y 1 1 := by
      apply (gl_params _ _ _ _ one_ne_zero).2
      exact ⟨1,y,0,one_ne_zero,h,hf y,by simp,by simp [twistedAS,hf']⟩
    have hs (x y : E) (hx : x ≠ 0) (hx' : x ≠ 1) : GL2Equiv p x y x 0 := by
      apply (split_iff _ _ hx).2
      refine ⟨y / (1-x),?_⟩
      rw [twistedAS,hf']
      have hn' : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx')
      field_simp <;> ring
    refine ⟨hn,hy,hs,?_,?_⟩
    · intro x x' hx hx'
      constructor
      · intro h
        obtain ⟨u,v,a,hu,_,_,he,_⟩ := (gl_params _ _ _ _ hx).1 h
        rw [hf',mul_comm u x] at he
        exact (mul_right_cancel₀ hu he).symm
      · rintro rfl
        exact (split_iff _ _ hx).2 ⟨0,by simp [twistedAS,hf']⟩
    · intro x y hx
      by_cases he : x = 1
      · subst x
        by_cases hy' : y = 0
        · subst y
          exact Or.inl ((split_iff _ _ hx).2 ⟨0,by simp [twistedAS,hf']⟩)
        · exact Or.inr ⟨rfl,hy y hy'⟩
      · exact Or.inl (hs x y hx he)
