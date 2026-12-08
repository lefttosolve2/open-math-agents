import OMAStatements.S_mo_262258
import Mathlib

open OMA.S_mo_262258 MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_262258.main := by
  intro Ω _ μ _ n x hsym
  refine ⟨fun k _ hw => variance_fun_sum hw, fun hmem hindep => ?_⟩
  let w : Fin n × Fin n → ℝ := fun p => if p.1 = p.2 then 1 else 2
  have hsq : ∀ i j ω, (x i j ω * x j i ω).re = square x (i, j) ω := fun i j ω => by
    dsimp [square]; rw [hsym i j ω]; simp [Complex.mul_conj, Complex.normSq_apply]
  have e : ∀ g : Fin n × Fin n → ℝ, ∑ p : Fin n × Fin n, g (p.2, p.1) = ∑ p, g p := fun g =>
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  have key : ∀ f g : Fin n × Fin n → ℝ, (∀ p, g p + g (p.2, p.1) = f p + f (p.2, p.1)) →
      ∑ p, g p = ∑ p, f p := fun f g h => by
    have := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => h p
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e g, e f] at this
    linarith
  have hs : ∀ ω, ∑ i, ∑ j, (x i j ω * x j i ω).re =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2), w p * square x p ω := fun ω => by
    simp only [hsq, Finset.sum_filter]
    rw [← Fintype.sum_prod_type']
    refine (key _ _ fun ⟨a, b⟩ => ?_).symm
    have hab : square x (b, a) ω = square x (a, b) ω := by rw [← hsq, ← hsq, mul_comm]
    simp only [w, hab]
    split_ifs <;> first | linarith | (exfalso; omega)
  simp_rw [hs]
  rw [← Finset.sum_fn, IndepFun.variance_sum (X := fun p ω => w p * square x p ω)
    (fun p _ => (hmem p).const_mul (w p)) fun p hp q hq hpq =>
      (hindep p q (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2 hpq).comp
        (measurable_const_mul (w p)) (measurable_const_mul (w q))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [variance_const_mul]
  simp only [w]
  split_ifs <;> norm_num
