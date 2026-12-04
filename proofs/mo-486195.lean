import OMAStatements.S_mo_486195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h x y
  have hc (e r : R) (he : e*e=e) : e*r = r*e := by
    have h₁ : (e*r*(1-e))^2=0 := by
      have hz : (1-e)*e=0 := by rw [sub_mul,one_mul,he,sub_self]
      calc
        _ = (e*r)*(((1-e)*e)*r)*(1-e) := by noncomm_ring
        _ = _ := by rw [hz]; simp
    have h₂ : ((1-e)*r*e)^2=0 := by
      have hz : e*(1-e)=0 := by rw [mul_sub,mul_one,he,sub_self]
      calc
        _ = ((1-e)*r)*((e*(1-e))*r)*e := by noncomm_ring
        _ = _ := by rw [hz]; simp
    have hzero (a : R) (ha : a^2=0) : a=0 := by
      have hh := h a
      rwa [pow_succ,ha,zero_mul,eq_comm] at hh
    calc
      e*r = e*r*e := by simpa [mul_sub,mul_one,sub_eq_zero] using hzero _ h₁
      _ = r*e := by
        have heq := hzero _ h₂
        rw [sub_mul,one_mul,sub_mul,sub_eq_zero] at heq
        exact heq.symm
  have hsq (a r : R) : (a*a)*r = r*(a*a) := by
    apply hc
    rw [show (a*a)*(a*a)=a^3*a by noncomm_ring,h a]
  have ht : (x+x)*y = y*(x+x) := by
    calc
      (x+x)*y = ((x+1)*(x+1))*y - (x*x)*y - y := by noncomm_ring
      _ = y*((x+1)*(x+1)) - y*(x*x) - y := by rw [hsq,hsq]
      _ = y*(x+x) := by noncomm_ring
  have h3 : x+x+x = -(x*x+x*x+x*x) := by
    calc
      _ = (x+1)^3-(x+1)-(x^3-x)-(x*x+x*x+x*x) := by noncomm_ring
      _ = _ := by rw [h,h]; simp
  have h3c : (x+x+x)*y = y*(x+x+x) := by
    rw [h3, neg_mul,mul_neg,add_mul,add_mul,mul_add,mul_add,hsq]
  apply sub_eq_zero.mp
  calc
    x*y-y*x = ((x+x+x)*y-y*(x+x+x))-((x+x)*y-y*(x+x)) := by noncomm_ring
    _ = 0 := by rw [h3c,ht]; simp
