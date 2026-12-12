import OMAReductions.R_mo_311632_R1_H1_R1

/-!
# Resultants under monomial substitution

For each complex root a, with its multiplicity, the k roots of
X^k - a all give the same evaluation g(a) after substitution.
This yields Res(f(X^k), g(X^k)) = Res(f, g)^k. Apply the identity
with g = f' and evaluate the remaining monomial from the chain rule.
-/

open Polynomial

namespace MonomialSubstitution

private noncomputable def J (f g : ℂ[X]) := resultant f g f.natDegree g.natDegree

private theorem prod (f g h : ℂ[X]) (hf : f ≠ 0) (hg : g ≠ 0) :
    J (f*g) h = J f h * J g h := by
  rw [J,J,J,natDegree_mul hf hg,resultant_mul_left _ _ _ _ le_rfl]

private theorem linear (k : ℕ) (hk : 0 < k) (g : ℂ[X]) (a : ℂ) :
    J (expand ℂ k (X-C a)) (expand ℂ k g) = J (X-C a) g ^ k := by
  let p : ℂ[X] := X^k-C a
  have split := IsAlgClosed.splits p
  have he (x : ℂ) (hx : x ∈ p.roots) : eval x (expand ℂ k g) = eval a g := by
    have eq := (mem_roots (X_pow_sub_C_ne_zero hk a)).mp hx
    rw [IsRoot.def,eval_sub,eval_C,eval_pow,eval_X,sub_eq_zero] at eq
    rw [expand_eval,eq]
  have hp : p.natDegree = k := natDegree_X_pow_sub_C
  have hl : p.leadingCoeff = 1 := (monic_X_pow_sub_C _ hk.ne').leadingCoeff
  rw [J,J,map_sub,expand_X,expand_C,natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ le_rfl]
  change resultant p _ p.natDegree _ = _
  rw [resultant_eq_prod_eval _ _ _ le_rfl split,hl,one_pow,one_mul,
    Multiset.map_congr (s := p.roots) (g := fun _ => eval a g) rfl he,
    Multiset.map_const',Multiset.prod_replicate,← split.natDegree_eq_card_roots,hp]

private theorem roots (s : Multiset ℂ) (g : ℂ[X]) (k : ℕ) (hk : 0 < k) :
    J (expand ℂ k (s.map (X-C ·)).prod) (expand ℂ k g) =
      J (s.map (X-C ·)).prod g ^ k := by
  induction s using Multiset.induction_on with
  | empty => simp [J]
  | @cons a s ih =>
    have ha := X_sub_C_ne_zero a
    have hs := (monic_multisetProd_X_sub_C s).ne_zero
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,
      prod _ _ _ ((expand_ne_zero hk).mpr ha) ((expand_ne_zero hk).mpr hs),
      prod _ _ _ ha hs,ih,linear k hk,mul_pow]

private theorem complex (f g : ℂ[X]) (hf : f ≠ 0) (k : ℕ) (hk : 0 < k) :
    J (expand ℂ k f) (expand ℂ k g) = J f g ^ k := by
  have ha := leadingCoeff_ne_zero.mpr hf
  have hh (a : ℂ) (p q : ℂ[X]) (h : a ≠ 0) :
      J (C a*p) q = a^q.natDegree * J p q := by
    rw [J,J,natDegree_C_mul h,resultant_C_mul_left]
  rw [(IsAlgClosed.splits f).eq_prod_roots,map_mul,expand_C,
    hh _ _ _ ha,hh _ _ _ ha,roots f.roots g k hk,natDegree_expand,mul_pow,pow_mul]

private theorem integer (f g : ℤ[X]) (hf : f ≠ 0) (k : ℕ) (hk : 0 < k) :
    resultant (expand ℤ k f) (expand ℤ k g) (expand ℤ k f).natDegree (expand ℤ k g).natDegree =
      resultant f g f.natDegree g.natDegree ^ k := by
  let φ := Int.castRingHom ℂ
  have inj : Function.Injective φ := Int.cast_injective
  have eq := complex (f.map φ) (g.map φ) ((Polynomial.map_ne_zero_iff inj).mpr hf) k hk
  rw [J,J,← map_expand,← map_expand] at eq
  simp only [natDegree_map_eq_of_injective inj,resultant_map_map] at eq
  apply inj
  rw [map_pow]
  exact eq

end MonomialSubstitution

open MonomialSubstitution

theorem OMA.solution : OMA.R_mo_311632_R1_H1_R1.H3 := by
  intro Q k hd hk P
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  have he : P.natDegree = Q.natDegree * k := natDegree_expand _ _
  have hf : P.coeff 0 = Q.coeff 0 := by
    rw [show P = expand ℤ k Q from rfl,coeff_expand hk,if_pos (dvd_zero _),Nat.zero_div]
  have hdeg : (expand ℤ k Q.derivative).natDegree + (X^(k-1):ℤ[X]).natDegree =
      P.natDegree - 1 := by
    rw [natDegree_expand,natDegree_derivative,natDegree_X_pow,he,Nat.sub_mul,one_mul]
    have ht : k ≤ Q.natDegree*k := le_mul_of_one_le_left (by omega) hd
    omega
  have hm := resultant_mul_right P (expand ℤ k Q.derivative) (X^(k-1)) _ le_rfl
  rw [hdeg,natDegree_X_pow,resultant_X_pow_right _ _ _ le_rfl,hf] at hm
  have hi := integer Q Q.derivative hQ k hk
  rw [natDegree_derivative] at hi
  rw [show P.derivative = C (k:ℤ) * (expand ℤ k Q.derivative * X^(k-1)) by
    rw [show P = expand ℤ k Q from rfl,derivative_expand,C_eq_natCast]; ring]
  rw [resultant_C_mul_right,hm,hi]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (Int.natCast_nonneg k)]
  ring
