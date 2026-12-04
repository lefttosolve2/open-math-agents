import OMAStatements.S_mo_57962
import Mathlib

open OMA.S_mo_57962

namespace OMA.X_mo_57962

private theorem scale_entry (r t a b c d : ℝ) (ht : t ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : r^2*(d*a)=b*c) :
    (r*t/(t/a*c))*(r*t/b)*d=t := by
  field_simp
  first | linear_combination t^2*h | linear_combination t*h | linear_combination h

end OMA.X_mo_57962

open OMA.X_mo_57962 in
theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  let r := Real.sqrt (b*c/(d*a))
  have hratio : 0 < b*c/(d*a) := by positivity
  have hr : 0 < r := Real.sqrt_pos_of_pos hratio
  have hsq : r^2 * (d*a) = b*c :=
    (eq_div_iff (by positivity)).mp (Real.sq_sqrt hratio.le)
  let t := 1/(2*(1+r))
  let s := r*t
  have ht : 0 < t := by dsimp [t]; positivity
  have hs : 0 < s := mul_pos hr ht
  have hts : t+s=1/2 := by
    dsimp [s,t]
    have hr' : 1+r ≠ 0 := by positivity
    field_simp
    <;> ring
  constructor
  · let α := t/a
    let β := s/b
    let m := s/(α*c)
    have hα : 0 < α := div_pos ht ha
    have hβ : 0 < β := div_pos hs hb
    have hm : 0 < m := by dsimp [m]; positivity
    have hA : α*a = t := div_mul_cancel₀ _ ha.ne'
    have hB : β*b = s := div_mul_cancel₀ _ hb.ne'
    have hC : m*α*c = s := by
      rw [mul_assoc]
      exact div_mul_cancel₀ _ (by positivity)
    have hD : m*β*d = t := scale_entry r t a b c d ht.ne' ha.ne' hb.ne' hc.ne' hsq
    refine ⟨1,m,α,β,one_pos,hm,hα,hβ,?_⟩
    unfold OMA.S_mo_57962.Balanced
    simp only [one_mul,hA,hB,hC,hD]
    exact ⟨hts,(add_comm _ _).trans hts,hts,(add_comm _ _).trans hts⟩
  · intro l m α β hl hm hα hβ h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    let A := l*α*a
    let B := l*β*b
    let C := m*α*c
    let D := m*β*d
    change A+B=1/2 at h₁
    change C+D=1/2 at h₂
    change A+C=1/2 at h₃
    change B+D=1/2 at h₄
    have hBC : B=C := by linarith
    have hAD : A=D := by linarith
    have hprop : B*C * (d*a) = (A*D)*(b*c) := by dsimp [A,B,C,D]; ring
    rw [← hBC, ← hAD, ← hsq, ← pow_two, ← pow_two] at hprop
    have hcancel : B^2 = (r*A)^2 := by
      apply mul_right_cancel₀ (show d*a ≠ 0 by positivity)
      convert hprop using 1 <;> ring
    have hA0 : 0 < A := by dsimp [A]; positivity
    have hB0 : 0 < B := by dsimp [B]; positivity
    have hrA : 0 < r*A := mul_pos hr hA0
    have hrel : B=r*A := by
      have hz : (B-r*A)*(B+r*A)=0 := by linear_combination hcancel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (add_pos hB0 hrA).ne')
    change A = t ∧ B = C ∧ A = D
    refine ⟨?_,hBC,hAD⟩
    rw [hrel] at h₁
    dsimp [t]
    apply (eq_div_iff (by positivity : 2*(1+r) ≠ 0)).mpr
    linear_combination 2*h₁
