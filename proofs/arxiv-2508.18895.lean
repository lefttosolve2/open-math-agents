import OMAStatements.S_arxiv_2508_18895
import Mathlib

open OMA.S_arxiv_2508_18895

private lemma injectRegion (p q x y z w : ℤ) (hq : 2 ≤ q) (hc : IsCoprime p q) (hy : 1 ≤ y) (hy' : y ≤ q) (hw : 1 ≤ w) (hw' : w ≤ q) (h : q*x-p*y=q*z-p*w) : x=z ∧ y=w := by
  obtain ⟨u,v,hc⟩ := hc
  let k := u*(x-z)+v*(y-w)
  have he : q*k=y-w := by
    dsimp [k]; linear_combination u*h + (y-w)*hc
  have hk : k=0 := by
    rcases lt_trichotomy k 0 with hn|hz|hp
    · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ q by omega); nlinarith
    · exact hz
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ q by omega); nlinarith
  rw [hk,mul_zero] at he
  have : y=w := by omega
  subst w
  exact ⟨by nlinarith [mul_eq_zero.mp (show q*(x-z)=0 by linarith only [h] <;> ring_nf at * <;> omega)],rfl⟩

private lemma canonical (p q d : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 0 ≤ d) (hc : IsCoprime p q) : ∃ x y : ℤ, 1 ≤ x ∧ 1 ≤ y ∧ y ≤ q ∧ q*x-p*y=d := by
  obtain ⟨u,v,h⟩ := hc
  let t := -u*d-1
  let k := t / q
  have he : t % q + q*k = t := ((Int.ediv_emod_unique (a := t) (show 0 < q by omega)).mp ⟨rfl,rfl⟩).1 
  have hl := Int.emod_nonneg t (show q ≠ 0 by omega)
  have hu := Int.emod_lt_of_pos t (show 0 < q by omega)
  let y := t % q + 1
  let x := v*d-p*k
  have hy : 1 ≤ y := by dsimp [y]; omega
  have heq : q*x-p*y=d := by
    dsimp [x,y]; dsimp [t] at he
    linear_combination d*h - p*he
  refine ⟨x,y,?_,hy,by dsimp [y]; omega,heq⟩
  by_contra! hn
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q by omega) (show x ≤ 0 by omega)
  have := mul_pos (show 0 < p by omega) (show 0 < y by omega)
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_18895.main := by
  intro p q hp hq hc r s _ _
  let d := q*r-p*s
  obtain ⟨x,y,hx,hy,hy',he⟩ := canonical p q |d| hp hq (abs_nonneg _) hc
  have hsq : (q*x-p*y)^2=d^2 := by rw [he,sq_abs]
  have hW : conformalWeight p q x y = conformalWeight p q r s := by
    unfold conformalWeight
    rw [show ((q*x-p*y : ℤ) : ℚ)^2=((q*r-p*s : ℤ) : ℚ)^2 by exact_mod_cast hsq]
  refine ⟨(x,y),⟨hx,hy,hy',by dsimp; linarith [abs_nonneg d],hW⟩,?_⟩
  rintro ⟨z,w⟩ ⟨_,hw,hw',hz,hW'⟩
  change p*w ≤ q*z at hz
  have h := hW'.trans hW.symm
  change conformalWeight p q z w = conformalWeight p q x y at h
  unfold conformalWeight at h
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  field_simp [hp',hq'] at h
  have hh : (q*z-p*w)^2=(q*x-p*y)^2 := by exact_mod_cast (show ((q*z-p*w : ℤ) : ℚ)^2=((q*x-p*y : ℤ) : ℚ)^2 by linarith)
  have he' : q*z-p*w=q*x-p*y := by nlinarith [sq_abs d,abs_nonneg d,sq_eq_sq_iff_eq_or_eq_neg.mp hh]
  obtain ⟨h1,h2⟩ := injectRegion p q z w x y hq hc hw hw' hy hy' he'
  simp [h1,h2]
