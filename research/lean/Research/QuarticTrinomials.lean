import Research.PrimePowerTrinomials

/-!
# Quartic near-repdigit trinomials and Fermat’s right-triangle theorem

Any factorization of a rootless monic quartic X⁴ + dX − 1 or X⁴ + dX³ − 1
over the rationals supplies a rational right triangle of area one. The proofs
below expose Fermat’s right-triangle theorem as their only mathematical
hypothesis. A standalone Lean formalization of that classical input is credited
by formal-conjectures to Daniel Veljjanoski:
https://github.com/veljjanoski/formal-conjectures-proofs/blob/11f00a9b53956ee79ae72574ff8348b1bdeb5ac2/FcProofs/CongruentNumberOne.lean#L231
-/

open Polynomial

namespace PrimePositions

/-- A nonzero rational point away from the horizontal axis on y²=x³−x
gives a rational right triangle of area one. -/
theorem area_one_of_congruent_curve {x y : ℚ} (yn : y≠0) (h : x^3-x=y^2) :
    ∃ A B C : ℚ, A^2+B^2=C^2 ∧ A*B=2 := by
  refine ⟨(x^2-1)/y,2*x/y,(x^2+1)/y,?_,?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination h

private theorem monic_quadratic_eval {f:ℚ[X]} (fm:f.Monic) (fd:f.natDegree=2) (x:ℚ) :
    f.eval x=x^2+(f.coeff 1)*x+f.coeff 0 := by
  have sum := f.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
  have coef : f.coeff 2=1 := fd ▸ fm.coeff_natDegree
  conv_lhs => rw [sum]
  simp [Finset.sum_range_succ,coef]
  ring

private theorem quartic_factors_give_triangle {a b : ℚ} (az : a=0 ∨ b=0) (nz : a≠0 ∨ b≠0)
    {p q : ℚ[X]} (pm:p.Monic) (qm:q.Monic) (pd:p.natDegree=2) (qd:q.natDegree=2)
    (eq : p*q=X^4+(C a*X^3+C b*X-1)) :
    ∃ A B C : ℚ, A^2+B^2=C^2 ∧ A*B=2 := by
  let u := p.coeff 1
  let v := p.coeff 0
  let w := q.coeff 1
  let t := q.coeff 0
  have H (x:ℚ) : (x^2+u*x+v)*(x^2+w*x+t)=x^4+(a*x^3+b*x-1) := by
    have := congrArg (eval x) eq
    simpa [monic_quadratic_eval pm pd,monic_quadratic_eval qm qd,u,v,w,t] using this
  have h0 : v*t= -1 := by simpa using H 0
  have h1 := H 1
  have hm := H (-1)
  have h2 := H 2
  have cub : u+w=a := by linear_combination (1/6:ℚ)*(h2-3*h1-hm+3*h0)
  have sq : v+t+u*w=0 := by linear_combination (1/2:ℚ)*(h1+hm-2*h0)
  have lin : u*t+v*w=b := by linear_combination (1/6:ℚ)*(6*h1-2*hm-h2-3*h0)
  have vn : v≠0 := by intro e; rw [e,zero_mul] at h0; norm_num at h0
  rcases az with ac|bc
  · have un : u≠0 := by
      intro un
      have wn : w=0 := by linarith
      have bn : b=0 := by simpa [un,wn] using lin.symm
      exact nz.elim (· ac) (· bn)
    apply area_one_of_congruent_curve (x:=v) (y:=u*v) (mul_ne_zero un vn)
    linear_combination v^2*sq - v*h0 - u*v^2*(cub.trans ac)
  · have un : u≠0 := by
      intro un
      have vw : v*w=0 := by simpa [un,bc] using lin
      have wn := (mul_eq_zero.mp vw).resolve_left vn
      have an : a=0 := by simpa [un,wn] using cub.symm
      exact nz.elim (· an) (· bc)
    apply area_one_of_congruent_curve (x:=-v) (y:=u) un
    linear_combination -v^2*sq + (v-u^2)*h0 + u*v*(lin.trans bc)

theorem irreducible_quartic_of_no_area_one {a b:ℚ} (az : a=0 ∨ b=0) (nz : a≠0 ∨ b≠0)
    (noArea : ¬∃ A B C : ℚ, A^2+B^2=C^2 ∧ A*B=2)
    (noRoot : ∀ x:ℚ, x^4+(a*x^3+b*x-1)≠0) :
    Irreducible (X^4+(C a*X^3+C b*X-1)) := by
  let f : ℚ[X] := X^4+(C a*X^3+C b*X-1)
  have low : degree (C a*X^3+C b*X-1)<(4:WithBot ℕ) := by
    apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt (degree_add_le _ _)
      exact max_lt ((degree_C_mul_X_pow_le _ _).trans_lt (by decide)) ((degree_C_mul_X_le _).trans_lt (by decide))
    · simp
  have fm : f.Monic := monic_X_pow_add low
  have fd : f.natDegree=4 := (natDegree_add_eq_left_of_degree_lt (by simpa using low)).trans (natDegree_X_pow _)
  apply fm.irreducible_iff_natDegree.mpr
  refine ⟨fun e => by simp [e] at fd,?_⟩
  intro p q pm qm pq
  have sd : p.natDegree+q.natDegree=4 := by rw [←pm.natDegree_mul qm,pq,fd]
  have not1 {r:ℚ[X]} (rm:r.Monic) (rd:r∣f) : r.natDegree≠1 := by
    intro h
    have e : f.eval (-(r.coeff 0))=0 := by
      obtain ⟨g,eg⟩ := rd
      rw [eg,eval_mul]
      have eva : r.eval (-(r.coeff 0))=0 := by
        conv_lhs => rw [rm.eq_X_add_C h]
        simp
      rw [eva,zero_mul]
    exact noRoot (-(r.coeff 0)) (by simpa [f] using e)
  have pn := not1 pm (pq ▸ dvd_mul_right p q)
  have qn := not1 qm (pq ▸ dvd_mul_left q p)
  by_contra! hn
  exact noArea (quartic_factors_give_triangle az nz pm qm (by omega) (by omega) pq)

/-- Fermat's area-one theorem implies irreducibility at either quarter-position
for all six digit patterns, including after arbitrarily many dyadic dilations. -/
theorem irreducible_quarter_permutableTrinomial_of_no_area_one
    (noArea : ¬∃ A B C : ℚ, A^2+B^2=C^2 ∧ A*B=2) {j : ℕ} (jj:j=1 ∨ j=3)
    {a b : ℤ} (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)))
    (s:ℤ) (t:ℕ) : Irreducible (permutableTrinomial (4*2^t) (j*2^t) a b s) := by
  have valid : ∀ q∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)),
      q.1≠0 ∧ q.2≠q.1 := by decide
  obtain ⟨a0,ba⟩ := valid _ p
  have aq : (a:ℚ)≠0 := by exact_mod_cast a0
  let d : ℚ := ((9*(b-a):ℤ):ℚ)*10^s/a
  have dn : d≠0 := by
    apply div_ne_zero _ aq
    apply mul_ne_zero _ (zpow_ne_zero _ (by decide : (10:ℚ)≠0))
    exact_mod_cast mul_ne_zero (by decide : (9:ℤ)≠0) (sub_ne_zero.mpr ba)
  have bc : ((9*(b-a):ℤ):ℚ)*10^s=(a:ℚ)*d := by dsimp [d]; field_simp
  let u : ℚ := if j=3 then d else 0
  let v : ℚ := if j=1 then d else 0
  let f : ℚ[X] := X^4+(C u*X^3+C v*X-1)
  have low : degree (C u*X^3+C v*X-1)<(4:WithBot ℕ) := by
    apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt (degree_add_le _ _)
      exact max_lt ((degree_C_mul_X_pow_le _ _).trans_lt (by decide)) ((degree_C_mul_X_le _).trans_lt (by decide))
    · simp
  have hm : f.Monic := monic_X_pow_add low
  have deg : f.natDegree=4 := (natDegree_add_eq_left_of_degree_lt (by simpa using low)).trans (natDegree_X_pow _)
  have cf : f.coeff 0<0 := by norm_num [f]
  have az : u=0 ∨ v=0 := by rcases jj with rfl|rfl <;> simp [u,v]
  have nz : u≠0 ∨ v≠0 := by rcases jj with rfl|rfl <;> simp [u,v,dn]
  have ei (n:ℕ) : permutableTrinomial (4*n) (j*n) a b s = C (a:ℚ)*(f.comp (X^n)) := by
    simp only [permutableTrinomial,f,add_comp,sub_comp,mul_comp,pow_comp,X_comp,C_comp,one_comp]
    rw [bc,map_mul,←pow_mul,mul_comm n 4]
    rcases jj with rfl|rfl <;> simp [u,v,pow_mul'] <;> ring
  have hf : Irreducible f := by
    apply irreducible_quartic_of_no_area_one az nz noArea
    intro x h
    have hx : f.eval x=0 := by simpa [f] using h
    have ef : permutableTrinomial 4 j a b s=C (a:ℚ)*f := by simpa only [mul_one,pow_one,comp_X] using ei 1
    have e0 : (permutableTrinomial 4 j a b s).eval x=0 := by rw [ef,eval_mul,hx,mul_zero]
    apply no_rational_root_permutable_trinomial (by omega : 0<j) (by omega : j<4) p s x
    simpa [permutableTrinomial] using e0
  rw [ei,irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr aq))]
  exact irreducible_comp_dyadic_of_negative_constant hm hf (deg ▸ (by decide : Even 4)) cf t

/-- Conditional only on Fermat's right-triangle theorem, every interior
permutable-prime substitution of degree two, three, or four is irreducible. -/
theorem irreducible_permutable_trinomial_of_degree_le_four_of_no_area_one
    (noArea : ¬∃ A B C : ℚ, A^2+B^2=C^2 ∧ A*B=2) {m j : ℕ} (hj:0<j) (jm:j<m) (md:m≤4)
    {a b : ℤ} (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)))
    (s:ℤ) : Irreducible (permutableTrinomial m j a b s) := by
  by_cases h : m≤3
  · exact irreducible_permutable_trinomial_of_degree_le_three hj jm h p s
  have mf : m=4 := by omega
  subst m
  by_cases h2 : j=2
  · subst j
    exact irreducible_midpoint_permutableTrinomial 1 p s
  simpa using irreducible_quarter_permutableTrinomial_of_no_area_one noArea
    (show j=1 ∨ j=3 by omega) p s 0

end PrimePositions
