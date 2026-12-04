import OMAStatements.S_mo_413704

open Finset AddChar OMA.S_mo_413704
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_413704.main := by
  classical
  intro N _
  let ψ := (ZMod.stdAddChar : AddChar (ZMod N) ℂ)
  let b := (Pi.basisFun ℂ (ZMod N)).map (ZMod.dft (N := N) (E := ℂ))
  have hb (k x : ZMod N) : b k x = ψ (-(k*x)) := by
    simp [b,ψ,ZMod.dft_apply,Pi.basisFun_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  have hconj (x : ZMod N) : conj (ψ x) = ψ (-x) := by
    simp only [ψ,ZMod.stdAddChar_apply,← Circle.coe_inv_eq_conj,map_neg_eq_inv,Circle.coe_inv]
  have hsum (q : ZMod N) : ∑ x, ψ (q*x) = if q = 0 then (N:ℂ) else 0 := by
    by_cases h : q=0
    · simp [h,ψ,ZMod.card]
    · rw [if_neg h]
      exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)
  have hp (k l : ZMod N) : innerPer N (b k) (b l) = if k = l then 1 else 0 := by
    simp only [innerPer,hb,hconj,neg_neg,← map_add_eq_mul]
    simp_rw [← neg_mul,← add_mul]
    rw [hsum]
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    by_cases h : k=l
    · subst l
      simp [hn]
    · have hh : -k+l ≠ 0 := by
        intro he
        apply h
        rwa [add_comm,← sub_eq_add_neg,sub_eq_zero,eq_comm] at he
      simp [h,hh]
  refine ⟨b,?_,hp,?_⟩
  · intro k
    refine ⟨Complex.I*(N:ℂ)*(ψ (-k)-1),?_⟩
    funext x
    simp only [diffOp,hb,Pi.smul_apply,smul_eq_mul,mul_add,mul_one,neg_add,map_add_eq_mul]
    ring
  · intro k l
    rw [← hp]
    have hc : innerLit N (b k) (b l)-innerPer N (b k) (b l) = 1/(N:ℂ) := by
      simp only [innerLit,innerPer,hb,mul_zero,neg_zero,map_zero_eq_one,map_one,mul_one]
      ring
    rw [hc,norm_div,norm_one,Complex.norm_natCast]
