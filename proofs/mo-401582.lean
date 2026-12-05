import OMAStatements.S_mo_401582

namespace OMA.P_mo_401582

open scoped BigOperators
open Polynomial

private lemma quadraticValue_eq (mass : ℝ →₀ ℝ) (h : ℝ) (k : ℕ) :
    OMA.S_mo_401582.quadraticValue mass h k =
      (OMA.S_mo_401582.moment mass (2 * k) - OMA.S_mo_401582.moment mass (2 * k + 1)) / h := by
  simp only [OMA.S_mo_401582.quadraticValue, OMA.S_mo_401582.moment, Finsupp.sum]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private lemma moment_sub (a b : ℝ →₀ ℝ) (m : ℕ) :
    OMA.S_mo_401582.moment (a - b) m =
      OMA.S_mo_401582.moment a m - OMA.S_mo_401582.moment b m := by
  let s := a.support ∪ b.support
  have hsum : ∀ f : ℝ →₀ ℝ, f.support ⊆ s →
      OMA.S_mo_401582.moment f m = ∑ r ∈ s, f r * r ^ m := fun f hf =>
    Finset.sum_subset hf fun r _ hr => by
      have : f r = 0 := Classical.byContradiction fun hne => hr (Finsupp.mem_support_iff.mpr hne)
      simp [this]
  have hc : (a - b).support ⊆ s := by
    intro r hr
    simp only [s, Finset.mem_union, Finsupp.mem_support_iff, Finsupp.coe_sub, Pi.sub_apply,
      ne_eq, sub_eq_zero] at hr ⊢
    by_contra! h
    exact hr (h.1.trans h.2.symm)
  rw [hsum (a - b) hc, hsum a Finset.subset_union_left, hsum b Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finsupp.coe_sub, Pi.sub_apply]
  ring

/-- Two finitely supported spectral measures on `ℝ` with support size at most `d`
are uniquely determined by `moment mass (2 * k)` and `quadraticValue mass h k` for
`k < d`: these recover all moments `moment mass m` for `m < 2 * d`, and testing the
difference `a - b` against `P(r) = ∏_{s ∈ supp(a - b) \ {r₀}} (r - s)` of degree
`< 2 * d` forces `(a - b) r₀ = 0`, contradicting `a ≠ b`. -/
theorem solution_main : type_of% @OMA.S_mo_401582.main := by
  intro h d a b hh ha hb hmom
  have hmom_all : ∀ m < 2 * d, OMA.S_mo_401582.moment a m = OMA.S_mo_401582.moment b m := by
    intro m hm
    have hk : m / 2 < d := by omega
    obtain ⟨heven, hquad⟩ := hmom (m / 2) hk
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk_eq : 2 * k / 2 = k := by omega
      simpa [hk_eq] using heven
    · have hk_eq : (2 * k + 1) / 2 = k := by omega
      rw [hk_eq] at heven hquad
      rw [quadraticValue_eq, quadraticValue_eq, heven] at hquad
      have hnum : OMA.S_mo_401582.moment a (2 * k) - OMA.S_mo_401582.moment a (2 * k + 1) =
          OMA.S_mo_401582.moment b (2 * k) - OMA.S_mo_401582.moment b (2 * k + 1) := by
        calc
          OMA.S_mo_401582.moment a (2 * k) - OMA.S_mo_401582.moment a (2 * k + 1)
            = ((OMA.S_mo_401582.moment a (2 * k) - OMA.S_mo_401582.moment a (2 * k + 1)) / h) *
                h := by field_simp
          _ = ((OMA.S_mo_401582.moment b (2 * k) - OMA.S_mo_401582.moment b (2 * k + 1)) / h) *
                h := by rw [heven, hquad]
          _ = OMA.S_mo_401582.moment b (2 * k) - OMA.S_mo_401582.moment b (2 * k + 1) := by
                field_simp
      linarith
  by_contra hab
  let c : ℝ →₀ ℝ := a - b
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr hab
  have hc_supp_ne : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hc_ne (Finsupp.support_eq_empty.mp hemp)
  obtain ⟨r₀, hr₀⟩ := hc_supp_ne
  have hcard_le : c.support.card ≤ 2 * d := by
    have hc_sub : c.support ⊆ a.support ∪ b.support := by
      intro r hr
      simp only [c, Finset.mem_union, Finsupp.mem_support_iff, Finsupp.coe_sub, Pi.sub_apply,
        ne_eq, sub_eq_zero] at hr ⊢
      by_contra! h
      exact hr (h.1.trans h.2.symm)
    calc
      c.support.card ≤ (a.support ∪ b.support).card := Finset.card_le_card hc_sub
      _ ≤ a.support.card + b.support.card := Finset.card_union_le _ _
      _ ≤ d + d := Nat.add_le_add ha hb
      _ = 2 * d := by ring
  let t : Finset ℝ := c.support.erase r₀
  have ht_lt : t.card < 2 * d := by
    have hpos : 0 < c.support.card := Finset.card_pos.mpr ⟨r₀, hr₀⟩
    have hcard_t : t.card = c.support.card - 1 := Finset.card_erase_of_mem hr₀
    omega
  let P : ℝ[X] := ∏ s ∈ t, (Polynomial.X - Polynomial.C s)
  have hdeg : P.natDegree < 2 * d := by
    have h1 : P.natDegree ≤ ∑ s ∈ t, (Polynomial.X - Polynomial.C s).natDegree :=
      Polynomial.natDegree_prod_le t _
    have h2 : ∑ s ∈ t, (Polynomial.X - Polynomial.C s).natDegree = t.card := by
      simp
    omega
  have hsum_zero : ∑ r ∈ c.support, c r * P.eval r = 0 := by
    have heval : ∀ r : ℝ, c r * P.eval r =
        ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * (c r * r ^ m) := fun r => by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    simp_rw [heval]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [← Finset.mul_sum]
    have hm_lt : m < 2 * d := by
      rw [Finset.mem_range] at hm
      omega
    have hcm : OMA.S_mo_401582.moment c m = 0 := by
      rw [moment_sub, hmom_all m hm_lt, sub_self]
    change P.coeff m * OMA.S_mo_401582.moment c m = 0
    rw [hcm, mul_zero]
  have hsum_single : ∑ r ∈ c.support, c r * P.eval r = c r₀ * P.eval r₀ := by
    rw [← Finset.add_sum_erase c.support (fun r => c r * P.eval r) hr₀]
    have hrest : ∑ r ∈ t, c r * P.eval r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hp0 : P.eval r = 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero hr (sub_self r)
      rw [hp0, mul_zero]
    rw [hrest, add_zero]
  have hP0_ne : P.eval r₀ ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm
  have hcr0_ne : c r₀ ≠ 0 := Finsupp.mem_support_iff.mp hr₀
  exact mul_ne_zero hcr0_ne hP0_ne (hsum_single.symm.trans hsum_zero)

end OMA.P_mo_401582

theorem OMA.solution : type_of% @OMA.S_mo_401582.main :=
  OMA.P_mo_401582.solution_main
