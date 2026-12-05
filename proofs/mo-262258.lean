import OMAStatements.S_mo_262258

open OMA.S_mo_262258

namespace OMA.P_mo_262258

theorem hsum (n : ℕ) (f : Fin n × Fin n → ℝ) (hf : ∀ p, f p.swap = f p) :
    ∑ i, ∑ j, f (i, j) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
        (if p.1 = p.2 then (1:ℝ) else 2) * f p := by
  rw [← Fintype.sum_prod_type, Finset.sum_filter]
  have e : ∑ p : Fin n × Fin n, (if p.2 < p.1 then f p else 0) =
      ∑ p : Fin n × Fin n, (if p.1 < p.2 then f p else 0) := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ _
    have := hf (i, j)
    simp only [Prod.swap_prod_mk] at this
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, this]
  have e2 : ∀ p : Fin n × Fin n, f p = (if p.1 < p.2 then f p else 0) +
      (if p.1 = p.2 then f p else 0) + (if p.2 < p.1 then f p else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have e3 : ∀ p : Fin n × Fin n,
      (if p.1 ≤ p.2 then (if p.1 = p.2 then (1:ℝ) else 2) * f p else 0) =
      2 * (if p.1 < p.2 then f p else 0) + (if p.1 = p.2 then f p else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, h.le]
    · simp [h]
    · simp [h, h.ne', h.not_ge, h.not_gt]
  calc ∑ p, f p = ∑ p : Fin n × Fin n, ((if p.1 < p.2 then f p else 0) +
      (if p.1 = p.2 then f p else 0) + (if p.2 < p.1 then f p else 0)) :=
        Finset.sum_congr rfl (fun p _ => e2 p)
    _ = ∑ p : Fin n × Fin n, (2 * (if p.1 < p.2 then f p else 0) +
          (if p.1 = p.2 then f p else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e, Finset.sum_add_distrib,
          ← Finset.mul_sum]; ring
    _ = _ := Finset.sum_congr rfl (fun p _ => (e3 p).symm)

end OMA.P_mo_262258

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_262258.main := by
  intro Ω _ μ _ n x hx
  refine ⟨fun k _ hw => variance_fun_sum hw, ?_⟩
  intro hsq hind
  have h1 : (fun ω => ∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
        (fun ω => (if p.1 = p.2 then (1:ℝ) else 2) * square x p ω) := by
    funext ω
    rw [Finset.sum_apply]
    rw [← OMA.P_mo_262258.hsum n (fun p => square x p ω)]
    · apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hx i j ω]
      simp [square, Complex.normSq_apply]
    · intro p
      simp only [square, Prod.fst_swap, Prod.snd_swap]
      rw [hx p.1 p.2 ω]
      simp [Complex.normSq_apply]
  rw [h1, IndepFun.variance_sum]
  · apply Finset.sum_congr rfl
    intro p _
    rw [variance_const_mul]
    split_ifs <;> norm_num
  · intro p _
    exact (hsq p).const_mul _
  · intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact (hind p q hp' hq' hpq).comp (measurable_const_mul _) (measurable_const_mul _)
