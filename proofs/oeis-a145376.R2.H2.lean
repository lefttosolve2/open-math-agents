import OMAReductions.R_oeis_a145376_R2

namespace TriangularNecessary
open OMA.S_oeis_a145376
private def tri (t : ℕ) := t*(t+1)/2
private theorem twice (t : ℕ) : tri t*2=t*(t+1) := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one t)
private theorem mono : Monotone tri := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
private theorem succ (t : ℕ) : tri (t+1)=tri t+(t+1) := by nlinarith only [twice t,twice (t+1)]

private theorem strict : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [succ]; omega

private theorem factor_bound {P q d e : ℕ} (hP : P.Prime) (hq : 0<q)
    (large : 2*q<P) (hd : 0<d) (ord : d≤e) (eq : d*e=2*q*P) : P+2*q ≤ d+e := by
  have dv : P ∣ d*e := eq.symm ▸ dvd_mul_left P (2*q)
  rcases hP.dvd_mul.mp dv with left | right
  · have pd := Nat.le_of_dvd hd left
    have bound := Nat.mul_le_mul pd (pd.trans ord)
    have lt := Nat.mul_lt_mul_of_pos_right large hP.pos
    omega
  · obtain ⟨u,rfl⟩ := right
    have eq' : (d*u)*P=(2*q)*P := by linear_combination eq
    have du := Nat.eq_of_mul_eq_mul_right hP.pos eq'
    have upos : 0<u := by
      by_contra! z
      have uz : u=0 := by omega
      rw [uz,Nat.mul_zero] at du
      omega
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero upos.ne'
    rw [Nat.mul_succ] at du
    have small : d≤P := by omega
    have mult := Nat.mul_le_mul_right v small
    nlinarith only [mult,du]

end TriangularNecessary
open TriangularNecessary OMA.S_oeis_a145376

theorem OMA.solution : OMA.R_oeis_a145376_R2.H2 := by
  intro P q hP hp hq good
  have qp := hq.pos
  by_cases near : P ≤ 2*q+2
  · rw [Nat.sub_eq_zero_of_le near]; omega
  let x := q*P
  have xp : 0<x := Nat.mul_pos qp hP.pos
  have big : (tri x) ∈ {y : ℕ | IsTriangular y ∧ x≤y} := by
    refine ⟨⟨x,rfl⟩,?_⟩
    have hh := Nat.mul_le_mul_left x (show 2≤x+1 by omega)
    have tt := twice x
    nlinarith
  obtain ⟨⟨s,hs⟩,above⟩ := Nat.sInf_mem (show {y : ℕ | IsTriangular y ∧ x≤y}.Nonempty from ⟨_,big⟩)
  change triCeil x=tri s at hs
  change x ≤ triCeil x at above
  obtain ⟨t,ht⟩ := good
  change triCeil x-x=tri t at ht
  have eq : tri s=x+tri t := by omega
  have lt : t<s := by
    by_contra! h
    have hh := mono h
    omega
  have prev (j : ℕ) (hj : j<s) : tri j<x := by
    by_contra! nx
    have mem : tri j ∈ {y : ℕ | IsTriangular y ∧ x≤y} := ⟨⟨j,rfl⟩,nx⟩
    have le : triCeil x ≤ tri j := Nat.sInf_le mem
    have smaller := strict hj
    omega
  obtain ⟨v,hv⟩ : ∃ v, s=t+(v+1) := ⟨s-t-1,by omega⟩
  subst s
  have factor : (v+1)*(2*t+v+2)=2*q*P := by
    change tri (t+(v+1))=q*P+tri t at eq
    nlinarith only [eq,twice (t+(v+1)),twice t]
  have sum := factor_bound hP qp (by omega : 2*q<P) (by omega : 0<v+1) (by omega) factor
  obtain ⟨b,hb⟩ := hP.odd_of_ne_two (by omega)
  have orden : q<b := by omega
  obtain ⟨u,hu⟩ : ∃ u, b=q+(u+1) := ⟨b-q-1,by omega⟩
  have smaller := prev (2*q+u) (by omega)
  change tri (2*q+u)<q*P at smaller
  rw [hb,hu] at smaller ⊢
  rw [show 2*(q+(u+1))+1-(2*q+2)=2*u+1 by omega]
  nlinarith only [smaller,twice (2*q+u)]
