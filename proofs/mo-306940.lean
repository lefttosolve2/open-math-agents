import OMAStatements.S_mo_306940

-- Problem: Ordinary differential operators satisfying braid relation?
-- Upstream: formal-conjectures statements/mo-306940.lean:0 (declaration OMA.S_mo_306940.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Disproof: the braid relation forces `L₁ = L₂`.

For operators `A, B` of orders `a, b`, the coefficient of `∂^n` in `A ∘ B` vanishes for `n > a + b`
and equals `α β` at `n = a + b` (leading coefficients `α, β`), since a term `∂^{i+j-l}` reaches
index `a + b` only for `i = a, j = b, l = 0`. Analytic functions on `ℝ` form a domain (identity
theorem), so orders add and leading coefficients multiply.

If `ABA = BAB` with orders `≥ 1`, comparing orders gives `a = b`, and comparing leading
coefficients gives `α²β = αβ²`, so `α = β`. Then `R = A - B` is nonzero of order `k < a`.
Composition is biadditive, so expanding `A = B + R` and cancelling `B(BB)` gives
`B(BR) + R(BB) + R(BR) = B(RB)`. At index `2a + k` the four terms contribute
`β²ρ`, `ρβ²`, `0`, `β²ρ`, hence `ρβ² = 0`, a contradiction.
-/

open OMA.S_mo_306940 Finset Filter Topology

namespace OMA.MO306940Proof

lemma val_mul (f g : analyticRing) : (f * g).val = f.val * g.val := rfl

lemma mul_eq_zero' {f g : analyticRing} (h : f * g = 0) : f = 0 ∨ g = 0 := by
  by_contra hc
  push_neg at hc
  obtain ⟨hf, hg⟩ := hc
  obtain ⟨x₀, hx₀⟩ : ∃ x, f.val x ≠ 0 := by
    by_contra h'
    push_neg at h'
    exact hf (Subtype.ext (funext h'))
  have hev : ∀ᶠ x in 𝓝 x₀, f.val x ≠ 0 := (f.property x₀).continuousAt.eventually_ne hx₀
  have hgz : g.val =ᶠ[𝓝 x₀] 0 := hev.mono fun x hx => by
    have := congrFun (congrArg Subtype.val h) x
    rw [val_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hx
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun x _ => g.property x) isPreconnected_univ (Set.mem_univ x₀) hgz
  exact hg (Subtype.ext (funext fun x => this (Set.mem_univ x)))

lemma mul_ne_zero' {f g : analyticRing} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 :=
  fun h => (mul_eq_zero' h).elim hf hg

lemma le_order {A : Op} {i : ℕ} (hi : i ∈ A.support) : i ≤ order A :=
  Finset.le_sup (f := id) hi

lemma eq_zero_of_order_lt {A : Op} {i : ℕ} (hi : order A < i) : A i = 0 := by
  by_contra h
  exact absurd (le_order (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)

lemma lead_ne_zero {A : Op} (hA : A ≠ 0) : A (order A) ≠ 0 := by
  have hne : A.support.Nonempty := Finsupp.support_nonempty_iff.2 hA
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup A.support hne id
  rw [order, heq]
  exact Finsupp.mem_support_iff.1 hi

lemma comp_apply (A B : Op) (n : ℕ) :
    comp A B n = ∑ i ∈ A.support, ∑ j ∈ B.support, ∑ l ∈ range (i + 1),
      if i + j - l = n then (i.choose l) • (A i * (D ^ l) (B j)) else 0 := by
  simp only [comp, Finsupp.sum, Finsupp.finsetSum_apply, term, Finsupp.single_apply]

lemma coeff_comp_ge (A B : Op) (n : ℕ) (hn : order A + order B ≤ n) :
    comp A B n = if n = order A + order B then A (order A) * B (order B) else 0 := by
  rw [comp_apply]
  split_ifs with hn'
  · subst hn'
    by_cases ha : order A ∈ A.support
    · rw [Finset.sum_eq_single (order A)]
      · by_cases hb : order B ∈ B.support
        · rw [Finset.sum_eq_single (order B)]
          · rw [Finset.sum_eq_single 0]
            · simp
            · intro l hl hl0
              have := mem_range.1 hl
              rw [if_neg]; omega
            · intro h; simp at h
          · intro j hj hjb
            apply Finset.sum_eq_zero
            intro l _
            have := le_order hj
            rw [if_neg]; omega
          · intro h; exact absurd hb h
        · rw [Finsupp.notMem_support_iff.1 hb, mul_zero]
          apply Finset.sum_eq_zero
          intro j hj
          apply Finset.sum_eq_zero
          intro l _
          have := le_order hj
          have hjb : j ≠ order B := fun h => hb (h ▸ hj)
          rw [if_neg]; omega
      · intro i hi hia
        apply Finset.sum_eq_zero
        intro j hj
        apply Finset.sum_eq_zero
        intro l _
        have := le_order hi
        have := le_order hj
        rw [if_neg]; omega
      · intro h; exact absurd ha h
    · rw [Finsupp.notMem_support_iff.1 ha, zero_mul]
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      apply Finset.sum_eq_zero
      intro l _
      have := le_order hi
      have := le_order hj
      have hia : i ≠ order A := fun h => ha (h ▸ hi)
      rw [if_neg]; omega
  · apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro l _
    have := le_order hi
    have := le_order hj
    rw [if_neg]; omega

lemma order_comp {A B : Op} (h : A (order A) * B (order B) ≠ 0) :
    order (comp A B) = order A + order B := by
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    by_contra hlt
    push_neg at hlt
    replace hlt : order A + order B < n := hlt
    have := coeff_comp_ge A B n hlt.le
    rw [if_neg hlt.ne'] at this
    exact Finsupp.mem_support_iff.1 hn this
  · apply le_order
    rw [Finsupp.mem_support_iff, coeff_comp_ge A B _ le_rfl, if_pos rfl]
    exact h

lemma lead_comp {A B : Op} (h : A (order A) * B (order B) ≠ 0) :
    comp A B (order (comp A B)) = A (order A) * B (order B) := by
  rw [order_comp h, coeff_comp_ge A B _ le_rfl, if_pos rfl]

lemma comp_zero_left (B : Op) (i : ℕ) : (B.sum fun j b => term i j 0 b) = 0 := by
  simp [term]

lemma comp_add_left (X Y Z : Op) : comp (X + Y) Z = comp X Z + comp Y Z := by
  unfold comp
  refine Finsupp.sum_add_index' (fun i => comp_zero_left Z i) (fun i a₁ a₂ => ?_)
  rw [← Finsupp.sum_add]
  congr 1
  funext j b
  simp only [term, add_mul, smul_add, Finsupp.single_add, Finset.sum_add_distrib]

lemma comp_add_right (X Y Z : Op) : comp X (Y + Z) = comp X Y + comp X Z := by
  unfold comp
  rw [← Finsupp.sum_add]
  congr 1
  funext i a
  refine Finsupp.sum_add_index' (fun j => by simp [term]) (fun j b₁ b₂ => ?_)
  simp only [term, map_add, mul_add, smul_add, Finsupp.single_add, Finset.sum_add_distrib]

end OMA.MO306940Proof

open OMA.MO306940Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306940.main) := by
  rintro ⟨A, B, hA, hB, hne, h⟩
  have hA0 : A ≠ 0 := by rintro rfl; simp [order] at hA
  have hB0 : B ≠ 0 := by rintro rfl; simp [order] at hB
  set α := A (order A) with hα
  set β := B (order B) with hβ
  have hα0 : α ≠ 0 := lead_ne_zero hA0
  have hβ0 : β ≠ 0 := lead_ne_zero hB0
  -- orders and leading coefficients of both sides
  have hBA : B (order B) * A (order A) ≠ 0 := mul_ne_zero' hβ0 hα0
  have hAB : A (order A) * B (order B) ≠ 0 := mul_ne_zero' hα0 hβ0
  have h1 : A (order A) * (comp B A) (order (comp B A)) ≠ 0 := by
    rw [lead_comp hBA]; exact mul_ne_zero' hα0 hBA
  have h2 : B (order B) * (comp A B) (order (comp A B)) ≠ 0 := by
    rw [lead_comp hAB]; exact mul_ne_zero' hβ0 hAB
  have ho := congrArg order h
  rw [order_comp h1, order_comp h2, order_comp hBA, order_comp hAB] at ho
  have hab : order A = order B := by omega
  have hl := congrArg (fun X : Op => X (order X)) h
  rw [lead_comp h1, lead_comp h2, lead_comp hBA, lead_comp hAB] at hl
  -- `α = β`
  have hαβ : α = β := by
    have e : α * β * (α - β) = 0 := by
      have : α * (β * α) - β * (α * β) = 0 := by rw [hl, sub_self]
      rw [← this]; ring
    rcases mul_eq_zero' e with h' | h'
    · exact absurd h' (mul_ne_zero' hα0 hβ0)
    · exact sub_eq_zero.1 h'
  -- the difference
  set R := A - B with hR
  have hR0 : R ≠ 0 := sub_ne_zero.2 hne
  have hRlt : order R < order B := by
    have hRle : ∀ i, order B ≤ i → R i = 0 := by
      intro i hi
      rw [hR, Finsupp.sub_apply]
      rcases hi.lt_or_eq with hi | hi
      · rw [eq_zero_of_order_lt (hab ▸ hi), eq_zero_of_order_lt hi, sub_zero]
      · subst hi
        rw [← hab, ← hα, hab, ← hβ, hαβ, sub_self]
    by_contra hge
    push_neg at hge
    exact lead_ne_zero hR0 (hRle _ hge)
  set ρ := R (order R) with hρ
  have hρ0 : ρ ≠ 0 := lead_ne_zero hR0
  have hAeq : A = B + R := by rw [hR]; abel
  rw [hAeq] at h
  simp only [comp_add_left, comp_add_right] at h
  rw [add_assoc] at h
  have h' := add_left_cancel h
  -- evaluate at index `2m + k`
  set m := order B
  set k := order R
  have hBR : B (order B) * R (order R) ≠ 0 := mul_ne_zero' hβ0 hρ0
  have hRB : R (order R) * B (order B) ≠ 0 := mul_ne_zero' hρ0 hβ0
  have hBB : B (order B) * B (order B) ≠ 0 := mul_ne_zero' hβ0 hβ0
  have e1 : comp B (comp B R) (m + (m + k)) = β * (β * ρ) := by
    rw [coeff_comp_ge _ _ _ (by rw [order_comp hBR]), if_pos (by rw [order_comp hBR]),
      lead_comp hBR]
  have e2 : comp R (comp B B) (m + (m + k)) = ρ * (β * β) := by
    rw [coeff_comp_ge _ _ _ (by rw [order_comp hBB]; omega), if_pos (by rw [order_comp hBB]; omega),
      lead_comp hBB]
  have e3 : comp R (comp B R) (m + (m + k)) = 0 := by
    rw [coeff_comp_ge _ _ _ (by rw [order_comp hBR]; omega), if_neg (by rw [order_comp hBR]; omega)]
  have e4 : comp B (comp R B) (m + (m + k)) = β * (ρ * β) := by
    rw [coeff_comp_ge _ _ _ (by rw [order_comp hRB]; omega), if_pos (by rw [order_comp hRB]; omega),
      lead_comp hRB]
  have hev := congrArg (fun X : Op => X (m + (m + k))) h'
  simp only [Finsupp.add_apply] at hev
  rw [e1, e2, e3, e4, add_zero] at hev
  have : ρ * (β * β) = 0 := by linear_combination hev
  exact mul_ne_zero' hρ0 hBB this
