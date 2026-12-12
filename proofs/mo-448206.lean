import OMAStatements.S_mo_448206
import Mathlib

/-!
# A three-fibre pencil with product domination at every layer

Keep the prescribed fibre at t=0. A slope c avoids the two discriminant
collisions. The same slope lets us separate the power-cover equation using
a square root w of the original cubic and a d-th root u of its quotient
by x-c. This verifies the product domination hypothesis uniformly in d.
-/

namespace OMA.S_mo_448206

variable {K : Type} [Field K]

lemma cover (a b c : K) (d : ℕ) (hd : 0 < d) : dominates a b c d := by
  intro L _ _ i
  dsimp only
  constructor
  · intro x w u v h e j k
    rw [mul_pow,k,mul_pow,e]
    rw [← j]
    ring
  · intro x y s hf hg e
    let f := fibre (i a) (i b) x
    let g := x-i c
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq f (show 0 < 2 by decide)
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (f/g) hd
    have hw' : w≠0 := fun z => hf (hw.symm.trans (by rw [z];norm_num))
    have hu' : u≠0 := by
      intro h
      rw [h,zero_pow hd.ne'] at hu
      exact div_ne_zero hf hg hu.symm
    have e' : u^d*g=f := (div_eq_iff hg).mp hu.symm |>.symm
    refine ⟨w,u,s/u,y/w,hw,e',?_,mul_div_cancel₀ _ hw',mul_div_cancel₀ _ hu'⟩
    rw [div_pow,div_pow,hw,hu]
    change y^2=f+s^d*g at e
    rw [e]
    have nf : f≠0 := hf
    have ng : g≠0 := hg
    field_simp

lemma choose (n2 : (2:K) ≠ 0) (n3 : (3:K) ≠ 0)
    (a b : K) (h : disc a b ≠ 0) : ∃ c, fibre a b c ≠ 0 ∧ b+a*c≠0 := by
  by_cases hb : b=0
  · subst b
    have ha : a≠0 := by intro e; simp [disc,e] at h
    by_cases he : 1+a=0
    · have e : a = -1 := by linear_combination he
      refine ⟨2,?_,?_⟩
      · unfold fibre
        rw [e,show (2:K)^3 + -1*2+0 = 2*3 by ring]
        exact mul_ne_zero n2 n3
      · simpa using mul_ne_zero ha n2
    · exact ⟨1,by simpa [fibre] using he,by simpa using ha⟩
  · exact ⟨0,by simpa [fibre] using hb,by simpa using hb⟩

end OMA.S_mo_448206

namespace OMA.S_mo_448206
open Polynomial

variable {K : Type} [Field K]

lemma jAll (n2 : (2:K)≠0) (n3 : (3:K)≠0) (j : K) :
    ∃ a b : K, disc a b ≠ 0 ∧ jf a b = j := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K)=2^2 by ring];exact pow_ne_zero _ n2
  have h27 : (27:K) ≠ 0 := by rw [show (27:K)=3^3 by ring];exact pow_ne_zero _ n3
  by_cases h : j=0
  · exact ⟨0,1,by simpa [disc] using h27,by simp [jf,h]⟩
  by_cases e : j=1728
  · exact ⟨1,0,by simpa [disc] using h4,by simp [jf,disc,e,mul_div_cancel_right₀ _ h4]⟩
  let x := j/(1728-j)
  have ne := sub_ne_zero.mpr (Ne.symm e)
  have x0 : x≠0 := div_ne_zero h ne
  have hc : (1728:K)≠0 := by
    rw [show (1728:K)=2^6*3^3 by ring]
    exact mul_ne_zero (pow_ne_zero _ n2) (pow_ne_zero _ n3)
  have x1 : x+1≠0 := by
    unfold x
    rw [div_add_one ne,add_sub_cancel]
    exact div_ne_zero hc ne
  have ed : disc (3*x) (2*x)=4*27*x^2*(x+1) := by unfold disc;ring
  have nd : disc (3*x) (2*x)≠0 := by
    rw [ed]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h27) (pow_ne_zero _ x0)) x1
  refine ⟨3*x,2*x,nd,?_⟩
  rw [jf,div_eq_iff nd,ed]
  have he : x*(1728-j)=j := div_mul_cancel₀ _ ne
  linear_combination 108*x^2*he

lemma invariants (n2 : (2:K)≠0) (n3 : (3:K)≠0)
    (a b c : K) (hf : fibre a b c ≠ 0) (h : b+a*c≠0) :
    (D a b c).eval 0 = disc a b ∧ (D a b c).natDegree = 3 ∧
      (D a b c).discr ≠ 0 ∧ (D a b c).eval (-a) ≠ 0 := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K)=2^2 by ring];exact pow_ne_zero _ n2
  have h27 : (27:K) ≠ 0 := by rw [show (27:K)=3^3 by ring];exact pow_ne_zero _ n3
  have E : D a b c = C 4 * X^3 + C (12*a+27*c^2)*X^2 + C (12*a^2-54*b*c)*X + C (disc a b) := by
    simp only [D,disc,map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  have d : (D a b c).natDegree=3 := by
    rw [E]
    compute_degree!
  refine ⟨by simp [D,disc],d,?_,?_⟩
  · have e : (D a b c).discr = -(2^4 * 3^9) * (b+a*c)^3 * fibre a b c := by
      rw [discr_of_degree_eq_three ((degree_eq_iff_natDegree_eq_of_pos (n:=3) (by decide)).mpr d),E]
      simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,disc,fibre]
      norm_num
      ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
      (pow_ne_zero _ n2) (pow_ne_zero _ n3))) (pow_ne_zero _ h)) hf
  · have e : (D a b c).eval (-a)=27*(b+a*c)^2 := by simp [D,mul_comm c a]
    rw [e]
    exact mul_ne_zero h27 (pow_ne_zero _ h)

end OMA.S_mo_448206

open OMA.S_mo_448206

theorem OMA.solution : type_of% @OMA.S_mo_448206.main := by
  intro p fact hp
  have hn (i : ℕ) (hi : 0 < i) (le : i < p) : (i:ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff i p).not.mpr (fun d => le.not_ge (Nat.le_of_dvd hi d))
  have h2 : (2:ZMod p) ≠ 0 := by exact_mod_cast hn 2 (by decide) (by omega)
  have h3 : (3:ZMod p) ≠ 0 := by exact_mod_cast hn 3 (by decide) hp
  refine ⟨jAll h2 h3,?_,?_⟩
  · intro a b h
    obtain ⟨c,hf,hc⟩ := OMA.S_mo_448206.choose h2 h3 a b h
    obtain ⟨o,d,dis,nz⟩ := invariants h2 h3 a b c hf hc
    exact ⟨c,hf,hc,o,d,dis,nz,cover a b c⟩
  · intro B C
    let m := 2*(B+C)+1
    have hm : 0 < m := by unfold m;omega
    refine ⟨m,hm,?_,?_⟩
    · rw [← Nat.dvd_add_iff_right (dvd_pow_self p hm.ne')] at *
      exact fact.out.not_dvd_one
    · have e : m*m ≤ 4^m := by
        rw [show 4 = 2*2 by decide,mul_pow]
        exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      have h := Nat.pow_le_pow_left (show 4 ≤ p by omega) m
      have hh : 2*m*(B+C) ≤ m*m := by unfold m; nlinarith
      omega
