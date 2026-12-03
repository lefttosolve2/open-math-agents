import OMAStatements.S_arxiv_2305_18058

/-!
Full binomial identity, Section3 formula4 and Remark5 of Anton Fonarev,
Derived category of moduli of parabolic bundles on P^1, arXiv:2305.18058v1;
Russian Mathematical Surveys78(3)(2023)563–565,
DOI10.4213/rm10116e (refereed journal).
Uses: #139420 — canonical statement by @ceejcake.

All proof code is newly written. The finite Pascal convolution F(n,m)
and the second difference of choose(x,2) give the recurrence
S(g+1)=4S(g)+4^g. Induction then proves the complete identity.
The generic ingredient Nat.sum_range_choose_halfway is imported from
Mathlib. This is the exact arithmetic root, not the derived-category
conjecture in the abstract or a claimed combinatorial bijection.
-/

open scoped BigOperators
open Finset

namespace OMA.Binomial230518058

def weight (m t : ℕ) : ℕ := (m+1-t).choose 2
def F (n m : ℕ) : ℕ := ∑ t ∈ range m, weight m t * n.choose t

lemma weight_self (m : ℕ) : weight m m=0 := by
  unfold weight
  rw [show m+1-m=1 by omega]
  decide

lemma weight_next (m : ℕ) : weight (m+1) m=1 := by
  unfold weight
  rw [show m+1+1-m=2 by omega]
  decide

lemma weight_shift (m t : ℕ) : weight (m+1) (t+1)=weight m t := by
  unfold weight
  congr 1
  omega

lemma F_expand (n m : ℕ) : F n (m+1)=
    weight (m+1) 0 + ∑ t ∈ range m, weight m t*n.choose (t+1) := by
  unfold F
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right, mul_one, weight_shift]
  exact add_comm _ _

lemma pascal (n m : ℕ) : F (n+1) (m+1)=F n (m+1)+F n m := by
  rw [F_expand, F_expand]
  unfold F
  simp only [Nat.choose_succ_succ', mul_add, sum_add_distrib]
  omega

lemma choose_second (x : ℕ) :
    (x+2).choose 2+x.choose 2=2*(x+1).choose 2+1 := by
  have h1 : (x+2).choose 2=(x+1)+(x+1).choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ' (x+1) 1
  have h0 : (x+1).choose 2=x+x.choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ' x 1
  omega

lemma weight_second (m t : ℕ) (ht : t ≤ m) :
    weight (m+2) t+weight m t=2*weight (m+1) t+1 := by
  unfold weight
  have h1 : m+2+1-t=(m+1-t)+2 := by omega
  have h2 : m+1+1-t=(m+1-t)+1 := by omega
  rw [h1,h2]
  exact choose_second _

lemma second_difference (n m : ℕ) :
    F n (m+2)+F n m=2*F n (m+1)+∑ t ∈ range (m+2), n.choose t := by
  have hlow : (∑ t ∈ range (m+1), weight m t*n.choose t)=F n m := by
    rw [sum_range_succ,weight_self,zero_mul,add_zero]
    rfl
  have hhigh : F n (m+2)=
      (∑ t ∈ range (m+1), weight (m+2) t*n.choose t)+n.choose (m+1) := by
    unfold F
    rw [sum_range_succ, weight_next (m+1), one_mul]
  have hs : (∑ t ∈ range (m+1), weight (m+2) t*n.choose t)+
      (∑ t ∈ range (m+1), weight m t*n.choose t)=
      2*F n (m+1)+∑ t ∈ range (m+1), n.choose t := by
    unfold F
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    have hw := weight_second m t (by have := mem_range.mp ht; omega)
    calc
      _ = (weight (m+2) t+weight m t)*n.choose t := by ring
      _ = (2*weight (m+1) t+1)*n.choose t := by rw [hw]
      _ = _ := by ring
  have htop : (∑ t ∈ range (m+2), n.choose t)=
      (∑ t ∈ range (m+1), n.choose t)+n.choose (m+1) :=
    sum_range_succ _ _
  rw [hhigh, ← hlow, htop]
  omega

lemma two_pascal (n m : ℕ) :
    F (n+2) (m+2)=F n (m+2)+2*F n (m+1)+F n m := by
  change F ((n+1)+1) ((m+1)+1)=_
  rw [pascal (n+1) (m+1), pascal n (m+1), pascal n m]
  ring

lemma recurrence (m : ℕ) :
    F ((2*m+3)+2) (m+2)=4*F (2*m+3) (m+1)+4^(m+1) := by
  have hs := second_difference (2*m+3) m
  have hh : (∑ t ∈ range (m+2), (2*m+3).choose t)=4^(m+1) := by
    have hn : 2*m+3=2*(m+1)+1 := by omega
    rw [hn]
    exact Nat.sum_range_choose_halfway (m+1)
  rw [two_pascal]
  omega

lemma shifted (m : ℕ) : F (2*(m+1)+1) (m+1)=(m+1)*4^m := by
  induction m with
  | zero => norm_num [F,weight]
  | succ m ih =>
    change F (2*(m+2)+1) (m+2)=(m+2)*4^(m+1)
    rw [show 2*(m+2)+1=(2*m+3)+2 by omega, recurrence]
    have hn : 2*m+3=2*(m+1)+1 := by omega
    rw [hn, ih, pow_succ]
    ring

theorem full_target : ∀ g : ℕ, 1 ≤ g →
    ∑ t ∈ range g, (g+1-t).choose 2*(2*g+1).choose t=g*4^(g-1) := by
  intro g hg
  cases g with
  | zero => omega
  | succ m => simpa only [F,weight,Nat.add_sub_cancel] using shifted m

end OMA.Binomial230518058

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_18058.main :=
  OMA.Binomial230518058.full_target
