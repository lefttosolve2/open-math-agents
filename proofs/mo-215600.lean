import OMAStatements.S_mo_215600

open Finset OMA.S_mo_215600

private abbrev V := Fin 4 × Bool × Fin 7

private def G : SimpleGraph V where
  Adj v w := v.1 = w.1 ∧ v.2.1 ≠ w.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private instance : DecidableRel G.Adj := fun v w => inferInstanceAs (Decidable (v.1 = w.1 ∧ v.2.1 ≠ w.2.1))

private lemma csum (f : Bool → ℝ) (v : V) :
    closedSum G (fun u => f u.2.1) v = f v.2.1 + 7 * f (!v.2.1) := by
  rcases v with ⟨i, b, _⟩
  unfold closedSum
  rw [sum_filter]
  simp only [G, Fintype.sum_prod_type]
  cases b <;> simp [ite_and]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215600.main) := by
  intro h
  let γ (_ : V) : ℝ := 1 / 8
  let a (v : V) : ℝ := if v.2.1 then 1 else 0
  have h1 := h V G γ a 7 (by decide) (fun _ => by norm_num [γ, Set.mem_Icc])
    (fun v => by cases h : v.2.1 <;> norm_num [a, h, Set.mem_Icc])
    (fun v => by simpa [γ] using (csum (fun _ => 1 / 8) v).trans (by norm_num))
    (by simp [γ, Fintype.card_prod]; norm_num)
    (Real.log 2) (Real.log_pos one_lt_two)
  have hl2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have hac (v : V) : closedSum G (fun u => a u * γ u) v = if v.2.1 then 1 / 8 else 7 / 8 := by
    have hc := csum (fun b => (if b then 1 else 0) * (1 / 8 : ℝ)) v
    cases hb : v.2.1 <;> simp [a, γ, hb] at hc ⊢ <;> linarith
  simp_rw [hl2, hac] at h1
  let g (b : Bool) := (1 / 8 : ℝ) * Real.exp (-(2 - 1) * (if b then 1 / 8 else 7 / 8) +
    Real.log 2 * if b then 1 else 0)
  have hs : (∑ v : V, γ v * Real.exp (-(2 - 1) * (if v.2.1 then 1 / 8 else 7 / 8) + Real.log 2 * a v)) =
      28 * (g false + g true) := by
    change (∑ v : V, g v.2.1) = _
    simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_bool]
    ring
  rw [hs] at h1
  norm_num [g, Real.exp_add, hl2] at h1
  have he1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8)) := by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  have he2 : (1 / 4 : ℝ) < Real.exp (-(7 / 8)) := by
    calc (1 / 4 : ℝ) < (Real.exp 1)⁻¹ := by
          simpa using (lt_inv_mul_iff₀ (Real.exp_pos 1)).2 (by linarith [Real.exp_one_lt_three] : Real.exp 1 * (1 / 4) < 1)
      _ = Real.exp (-1) := (Real.exp_neg 1).symm
      _ < Real.exp (-(7 / 8)) := Real.exp_lt_exp.mpr (by norm_num)
  linarith
