import OMAStatements.S_mo_333323
import Mathlib
open MvPolynomial
namespace OMA.S_mo_333323
private def P (s : Fin 2 →₀ ℕ) : Prop := ∃ a b c d : ℕ, s 0 = 4*a+3*b+c ∧ s 1=b+3*c+4*d
private lemma P_add {s t : Fin 2 →₀ ℕ} (hs:P s) (ht:P t) : P (s+t) := by
 obtain ⟨a,b,c,d,h0,h1⟩:=hs; obtain ⟨e,f,k,l,i0,i1⟩:=ht
 refine ⟨a+e,b+f,c+k,d+l,?_, ?_⟩ <;> simp only [Finsupp.add_apply] <;> omega
private lemma support_R {p : MvPolynomial (Fin 2) ℂ} (hp:p∈R) : ∀ s∈p.support,P s := by
 classical
 unfold R at hp
 induction hp using Algebra.adjoin_induction with
 | mem x hx =>
   simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
   rcases hx with rfl|rfl|rfl|rfl <;> intro s hs
   all_goals rw [X_pow_eq_monomial] at hs
   all_goals try simp only [X, monomial_mul, one_mul] at hs
   all_goals have he := Finset.mem_singleton.mp (support_monomial_subset hs)
   all_goals subst s
   · refine ⟨1,0,0,0,?_,?_⟩ <;> norm_num [Finsupp.single_apply]
   · refine ⟨0,1,0,0,?_,?_⟩ <;> norm_num [Finsupp.single_apply]
   · refine ⟨0,0,1,0,?_,?_⟩ <;> norm_num [Finsupp.single_apply]
   · refine ⟨0,0,0,1,?_,?_⟩ <;> norm_num [Finsupp.single_apply]
 | algebraMap r =>
   intro s hs
   change s ∈ ((monomial 0) r : MvPolynomial (Fin 2) ℂ).support at hs
   have he := Finset.mem_singleton.mp (support_monomial_subset hs)
   subst s
   exact ⟨0,0,0,0,by decide,by decide⟩
 | add x y hx hy ix iy =>
   intro s hs
   rcases Finset.mem_union.mp (support_add hs) with h|h
   · exact ix _ h
   · exact iy _ h
 | mul x y hx hy ix iy =>
   intro s hs
   obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp (support_mul x y hs)
   exact P_add (ix _ hu) (iy _ hv)
private lemma hnot : (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ∉ R := by
 intro h
 have hs:=support_R h
 have he : (Finsupp.single 0 2 + Finsupp.single 1 2) ∈ (X 0^2*X 1^2 : MvPolynomial (Fin 2) ℂ).support := by
   rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul]
   simp
 obtain ⟨a,b,c,d,h0,h1⟩:=hs _ he
 norm_num [Finsupp.single_apply] at h0 h1
 have : a=0 := by omega
 have : b=0 := by omega
 omega

end OMA.S_mo_333323
open OMA.S_mo_333323

theorem OMA.solution : type_of% @OMA.S_mo_333323.main := by
 have ha : (X 0^3*X 1 : MvPolynomial (Fin 2) ℂ) ∈ S_mo_333323.R := Algebra.subset_adjoin (by simp)
 have hb : (X 0*X 1^3 : MvPolynomial (Fin 2) ℂ) ∈ S_mo_333323.R := Algebra.subset_adjoin (by simp)
 refine ⟨_, S_mo_333323.R.mul_mem ha ha, ?_, _, S_mo_333323.R.mul_mem hb hb, by ring⟩
 rintro ⟨h,hh,eq⟩
 have ee : X 0^4*(X 0^2*X 1^2) = X 0^4*h := by rw [←eq]; ring
 have hn : (X 0^4 : MvPolynomial (Fin 2) ℂ) ≠ 0 := pow_ne_zero _ (X_ne_zero _)
 apply S_mo_333323.hnot
 rw [mul_left_cancel₀ hn ee]
 exact hh
