import OMAStatements.S_mo_306940
import Mathlib

namespace OMA.W247

open OMA.S_mo_306940

theorem an_mul_eq_zero {f g : analyticRing} (h : f * g = 0) : f = 0 ∨ g = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨hf, hg⟩ := hne
  have hx : ∃ x, f.val x ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hf (Subtype.ext (funext h'))
  obtain ⟨x0, hx0⟩ := hx
  have hev : ∀ᶠ y in nhds x0, f.val y ≠ 0 := ((f.property x0).continuousAt).eventually_ne hx0
  have hg0 : g.val =ᶠ[nhds x0] 0 := hev.mono fun y hy => by
    have h2 := congrFun (congrArg Subtype.val h) y
    have h3 : f.val y * g.val y = 0 := h2
    exact (mul_eq_zero.mp h3).resolve_left hy
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ)
    (fun x _ => g.property x) isPreconnected_univ (Set.mem_univ x0) hg0
  exact hg (Subtype.ext (funext fun x => this (Set.mem_univ x)))

theorem comp_apply (X Y : Op) (k : ℕ) : comp X Y k = ∑ i ∈ X.support, ∑ j ∈ Y.support,
    ∑ l ∈ Finset.range (i + 1), if i + j - l = k then (i.choose l) • (X i * (D ^ l) (Y j)) else 0 := by
  simp only [comp, term, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem comp_high (X Y : Op) (p q : ℕ) (hX : ∀ k, p < k → X k = 0) (hY : ∀ k, q < k → Y k = 0) :
    ∀ k, p + q < k → comp X Y k = 0 := by
  intro k hk
  rw [comp_apply]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l hl => ?_
  have hi' : i ≤ p := by
    by_contra h; exact (Finsupp.mem_support_iff.mp hi) (hX i (by omega))
  have hj' : j ≤ q := by
    by_contra h; exact (Finsupp.mem_support_iff.mp hj) (hY j (by omega))
  rw [if_neg (by omega)]

theorem comp_top (X Y : Op) (p q : ℕ) (hX : ∀ k, p < k → X k = 0) (hY : ∀ k, q < k → Y k = 0) :
    comp X Y (p + q) = X p * Y q := by
  rw [comp_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro l hl hl0
        have : l ≤ p := by simp at hl; omega
        rw [if_neg (by omega)]
      · intro h; simp at h
    · intro j hj hjq
      have hj' : j ≤ q := by
        by_contra h; exact (Finsupp.mem_support_iff.mp hj) (hY j (by omega))
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [if_neg (by omega)]
    · intro hq
      rw [Finsupp.notMem_support_iff.mp hq]
      simp
  · intro i hi hip
    have hi' : i ≤ p := by
      by_contra h; exact (Finsupp.mem_support_iff.mp hi) (hX i (by omega))
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ q := by
      by_contra h; exact (Finsupp.mem_support_iff.mp hj) (hY j (by omega))
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [if_neg (by omega)]
  · intro hp
    rw [Finsupp.notMem_support_iff.mp hp]
    simp

theorem term_zero_left (i j : ℕ) (b : analyticRing) : term i j 0 b = 0 := by
  simp [term]

theorem term_add_left (i j : ℕ) (a1 a2 b : analyticRing) :
    term i j (a1 + a2) b = term i j a1 b + term i j a2 b := by
  simp [term, add_mul, smul_add, Finsupp.single_add, Finset.sum_add_distrib]

theorem term_zero_right (i j : ℕ) (a : analyticRing) : term i j a 0 = 0 := by
  simp [term]

theorem term_add_right (i j : ℕ) (a b1 b2 : analyticRing) :
    term i j a (b1 + b2) = term i j a b1 + term i j a b2 := by
  simp [term, mul_add, smul_add, Finsupp.single_add, Finset.sum_add_distrib]

theorem opc_add_left (X Y Z : Op) : comp (X + Y) Z = comp X Z + comp Y Z := by
  unfold comp
  apply Finsupp.sum_add_index'
  · intro i; simp [term_zero_left]
  · intro i a1 a2
    simp only [term_add_left]
    rw [Finsupp.sum_add]

theorem opc_add_right (X Y Z : Op) : comp X (Y + Z) = comp X Y + comp X Z := by
  unfold comp
  rw [← Finsupp.sum_add]
  congr 1
  funext i a
  apply Finsupp.sum_add_index'
  · intro j; exact term_zero_right i j a
  · intro j b1 b2; exact term_add_right i j a b1 b2

theorem high_zero (A : Op) : ∀ k, order A < k → A k = 0 := by
  intro k hk
  by_contra h
  have : k ≤ order A := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr h)
  omega

theorem top_ne (A : Op) (hA : A ≠ 0) : A (order A) ≠ 0 := by
  have hne : A.support.Nonempty := Finsupp.support_nonempty_iff.mpr hA
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ hne id
  have : order A = i := he
  rw [this]
  exact Finsupp.mem_support_iff.mp hi

theorem ne_zero_of_order (A : Op) (h : 1 ≤ order A) : A ≠ 0 := by
  rintro rfl
  simp [order] at h

end OMA.W247

open OMA.S_mo_306940 OMA.W247 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306940.main) := by
  rintro ⟨A, B, hA, hB, hAB, heq⟩
  have nzd : ∀ {f g : analyticRing}, f ≠ 0 → g ≠ 0 → f * g ≠ 0 := fun hf hg h =>
    (an_mul_eq_zero h).elim hf hg
  set m := order A with hm
  set n := order B with hn
  have hAh := high_zero A
  have hBh := high_zero B
  have ha := top_ne A (ne_zero_of_order A hA)
  have hb := top_ne B (ne_zero_of_order B hB)
  rw [← hm] at hAh ha
  rw [← hn] at hBh hb
  have hmn : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exfalso
      have h1 := congrArg (fun F => F (n + (m + n))) heq
      rw [comp_top B (comp A B) n (m + n) hBh (comp_high A B m n hAh hBh), comp_top A B m n hAh hBh,
        comp_high A (comp B A) m (n + m) hAh (comp_high B A n m hBh hAh) _ (by omega)] at h1
      exact nzd hb (nzd ha hb) h1.symm
    · exact h
    · exfalso
      have h1 := congrArg (fun F => F (m + (n + m))) heq
      rw [comp_top A (comp B A) m (n + m) hAh (comp_high B A n m hBh hAh), comp_top B A n m hBh hAh,
        comp_high B (comp A B) n (m + n) hBh (comp_high A B m n hAh hBh) _ (by omega)] at h1
      exact nzd ha (nzd hb ha) h1
  set E := B - A with hE
  have hBE : B = A + E := by rw [hE]; abel
  have hEne : E ≠ 0 := by
    intro h; apply hAB; rw [hBE, h, add_zero]
  set e := order E with he
  have hEh := high_zero E
  have hε := top_ne E hEne
  rw [← he] at hEh hε
  have hem : e ≤ m := by
    by_contra h
    apply hε
    rw [hE, Finsupp.sub_apply, hBh e (by rw [← hmn]; omega), hAh e (by omega), sub_zero]
  have hEh' : ∀ k, e < k → E k = 0 := hEh
  rw [hBE] at heq
  simp only [opc_add_left, opc_add_right] at heq
  have h1 := congrArg (fun F => F (m + (e + m))) heq
  simp only [Finsupp.add_apply] at h1
  have t2 : comp A (comp E A) (m + (e + m)) = A m * (E e * A m) := by
    rw [comp_top A (comp E A) m (e + m) hAh (comp_high E A e m hEh hAh), comp_top E A e m hEh hAh]
  have t3 : comp A (comp A E) (m + (e + m)) = A m * (A m * E e) := by
    rw [show m + (e + m) = m + (m + e) by omega,
      comp_top A (comp A E) m (m + e) hAh (comp_high A E m e hAh hEh), comp_top A E m e hAh hEh]
  have t4 : comp E (comp A A) (m + (e + m)) = E e * (A m * A m) := by
    rw [show m + (e + m) = e + (m + m) by omega,
      comp_top E (comp A A) e (m + m) hEh (comp_high A A m m hAh hAh), comp_top A A m m hAh hAh]
  rcases lt_or_eq_of_le hem with hlt | heqm
  · have t5 : comp E (comp A E) (m + (e + m)) = 0 :=
      comp_high E (comp A E) e (m + e) hEh (comp_high A E m e hAh hEh) _ (by omega)
    rw [t2, t3, t4, t5] at h1
    have : A m * A m * E e = 0 := by linear_combination -h1
    exact nzd (nzd ha ha) hε this
  · have t5 : comp E (comp A E) (m + (e + m)) = E e * (A m * E e) := by
      rw [show m + (e + m) = e + (m + e) by omega,
        comp_top E (comp A E) e (m + e) hEh (comp_high A E m e hAh hEh), comp_top A E m e hAh hEh]
    rw [t2, t3, t4, t5] at h1
    have hBm : A m + E e = B m := by
      rw [hBE, Finsupp.add_apply, heqm]
    have : A m * E e * (A m + E e) = 0 := by linear_combination -h1
    rw [hBm] at this
    exact nzd (nzd ha hε) (hmn ▸ hb) this
