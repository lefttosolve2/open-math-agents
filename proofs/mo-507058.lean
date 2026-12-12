import OMAStatements.S_mo_507058
import Mathlib

/-!
# Frobenius by the leading-residue recurrence and two splitting tests

Compute the residue power as an additive polynomial of degree at most
p on the root plane. Independence on a pair is the nonvanishing Moore
determinant. On a filtered two-space compute the upper-right entry
of the nth power in both the distinct and repeated eigenvalue cases.
This yields uniform tests even at p = 2.
-/

namespace OMA.P507058
open OMA.S_mo_507058

lemma leading (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (A B : K) (f : ℕ) :
      let z := coeffs p A B f
      let plane := fun x : K => (x^p)^p = A*x + B*x^p
      (∀ x, plane x → x^(p^f) = z.1*x + z.2*x^p) ∧
      (∀ x y, plane x → plane y → x*y^p ≠ y*x^p →
        ((∃ lam : K, x^(p^f) = lam*x ∧ y^(p^f) = lam*y) ↔ z.2 = 0)) ∧
      (∀ c x : K, c^(p^f) = c → x^p = c*x → (x^(p^f)/x)^p = x^(p^f)/x) := by
  dsimp only
  have power (x : K) (h : (x^p)^p = A*x + B*x^p) :
      x^(p^f) = (coeffs p A B f).1*x + (coeffs p A B f).2*x^p := by
    induction f with
    | zero => simp [coeffs]
    | succ n ih =>
      rw [pow_succ,pow_mul,ih,add_pow_char,mul_pow,mul_pow,h,coeffs]
      ring
  refine ⟨power, ?_, ?_⟩
  · intro x y hx hy hxy
    rw [power x hx, power y hy]
    constructor
    · rintro ⟨l,hx',hy'⟩
      apply (mul_eq_zero.mp (show (x*y^p-y*x^p)*(coeffs p A B f).2 = 0 by
        linear_combination x*hy' - y*hx')).resolve_left (sub_ne_zero.mpr hxy)
    · intro he
      exact ⟨(coeffs p A B f).1, by simp [he], by simp [he]⟩
  · intro c x hc hx
    rw [div_pow,← pow_mul,mul_comm (p^f),pow_mul,hx,mul_pow,hc]
    by_cases he : c = 0
    · rw [he,zero_mul] at hx
      have hx0 : x = 0 := by by_contra h; exact pow_ne_zero p h hx
      simp [hx0]
    · exact mul_div_mul_left _ _ he

end OMA.P507058

namespace OMA.P507058
open OMA.S_mo_507058 Matrix

lemma powers {K : Type} [Field K] (a b d : K) (n : ℕ) :
    ∃ z, (T a b d)^n = T (a^n) z (d^n) ∧
      (a-d)*z = (a^n-d^n)*b ∧ (a = d → a*z = (n:K)*b*a^n) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [T,Matrix.one_fin_two]
  | succ n ih =>
    obtain ⟨z,hz,he,ht⟩ := ih
    refine ⟨a^n*b+z*d,?_,?_,?_⟩
    · rw [pow_succ,hz,pow_succ,pow_succ]
      simp [T]
    · rw [pow_succ,pow_succ]
      linear_combination d * he
    · intro h
      subst d
      rw [pow_succ, Nat.cast_succ]
      linear_combination a * ht rfl

lemma triangular (p : ℕ) [hp : Fact p.Prime] (a b d : ZMod p) (ha : a ≠ 0) (hd : d ≠ 0) :
    (T a b d)^(p*(p-1)) = 1 ∧ ((T a b d)^(p-1) = 1 ↔ a ≠ d ∨ b = 0) := by
  obtain ⟨z,hz,he,ht⟩ := powers a b d (p-1)
  rw [ZMod.pow_card_sub_one_eq_one ha, ZMod.pow_card_sub_one_eq_one hd] at hz he
  rw [ZMod.pow_card_sub_one_eq_one ha, Nat.cast_sub hp.out.one_le, ZMod.natCast_self,
    Nat.cast_one,zero_sub,neg_one_mul, mul_one] at ht
  have hiff (u : ZMod p) : T 1 u 1 = 1 ↔ u = 0 := by
    constructor
    · intro h
      simpa [T] using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 1) h
    · rintro rfl
      exact Matrix.one_fin_two.symm
  rw [mul_comm p, pow_mul, hz, hiff]
  constructor
  · obtain ⟨r,hr,_,hs⟩ := powers (1:ZMod p) z 1 p
    rw [hr,one_pow,hiff]
    simpa using hs rfl
  · constructor
    · intro h
      by_cases h' : a = d
      · right
        simpa [h,eq_comm] using ht h'
      · exact Or.inl h'
    · rintro (h|h)
      · rw [sub_self,zero_mul] at he
        exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)
      · by_cases h' : a = d
        · exact (mul_eq_zero.mp (by simpa [h] using ht h' : a*z=0)).resolve_left ha
        · rw [sub_self,zero_mul] at he
          exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h')

end OMA.P507058

open OMA.S_mo_507058 OMA.P507058

theorem OMA.solution : type_of% @OMA.S_mo_507058.main := by
  intro p hp
  refine ⟨leading p,?_⟩
  intro a b d ha hd
  obtain ⟨h1,h2⟩ := triangular p a b d ha hd
  refine ⟨h1,h2,?_,?_,?_,?_⟩
  · intro c
    refine ⟨(c-b)/d,?_⟩
    simp [T,div_mul_cancel₀ _ hd]
  · intro he
    let u := -b/(a-d)
    have h : u*(a-d) = -b := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
    have heq : a*u+b = u*d := by linear_combination h
    refine ⟨u,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T,Matrix.mul_apply,Fin.sum_univ_two,heq]
  · intro r s hrs he
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 1) he
    simp [T,Matrix.mul_apply,Fin.sum_univ_two] at h
    exact (mul_eq_zero.mp (show (r-s)*b = 0 by linear_combination h)).resolve_left
      (sub_ne_zero.mpr hrs)
  · intro h _
    subst d
    simp [T,mul_comm]
