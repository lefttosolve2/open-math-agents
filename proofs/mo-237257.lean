import OMAStatements.S_mo_237257

open MeasureTheory ProbabilityTheory
namespace D7ScaledVariance

theorem whole : type_of% @OMA.S_mo_237257.main := by
  intro Ω _ μ n X c v hX hind hv
  rw [variance_const_mul]
  have hs : variance (fun ω => ∑ i, X i ω) μ = ∑ i, variance (X i) μ := by
    have h := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hX i)
      (by intro i _ j _ hij; exact hind i j hij)
    calc
      variance (fun ω => ∑ i, X i ω) μ = variance (∑ i, X i) μ := by
        apply variance_congr
        exact Filter.Eventually.of_forall (fun ω => by simp)
      _ = _ := h
  rw [hs]
  simp_rw [hv]
  simp
  ring

end D7ScaledVariance

theorem OMA.solution : type_of% @OMA.S_mo_237257.main := D7ScaledVariance.whole
