import OMAStatements.S_mo_401582
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401582.main := by
  intro h d a b hh ha hb hyp
  classical
  set T : Finset ℝ := a.support ∪ b.support with hT
  have hTcard : T.card ≤ 2 * d := by
    have h1 : T.card ≤ a.support.card + b.support.card := Finset.card_union_le _ _
    omega
  have hsumA : ∀ g : ℝ → ℝ → ℝ, (∀ r, g r 0 = 0) → a.sum g = ∑ r ∈ T, g r (a r) := by
    intro g hg
    exact Finsupp.sum_of_support_subset a Finset.subset_union_left g (fun r _ => hg r)
  have hsumB : ∀ g : ℝ → ℝ → ℝ, (∀ r, g r 0 = 0) → b.sum g = ∑ r ∈ T, g r (b r) := by
    intro g hg
    exact Finsupp.sum_of_support_subset b Finset.subset_union_right g (fun r _ => hg r)
  have hmomA : ∀ k, OMA.S_mo_401582.moment a k = ∑ r ∈ T, a r * r ^ k := by
    intro k
    exact hsumA (fun r w => w * r ^ k) (by intro r; simp)
  have hmomB : ∀ k, OMA.S_mo_401582.moment b k = ∑ r ∈ T, b r * r ^ k := by
    intro k
    exact hsumB (fun r w => w * r ^ k) (by intro r; simp)
  have hqA : ∀ k, OMA.S_mo_401582.quadraticValue a h k
      = (∑ r ∈ T, a r * r ^ (2 * k) - ∑ r ∈ T, a r * r ^ (2 * k + 1)) / h := by
    intro k
    have e : OMA.S_mo_401582.quadraticValue a h k
        = ∑ r ∈ T, a r * ((1 - r) / h) * r ^ (2 * k) :=
      hsumA (fun r w => w * ((1 - r) / h) * r ^ (2 * k)) (by intro r; simp)
    rw [e, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    field_simp
    ring
  have hqB : ∀ k, OMA.S_mo_401582.quadraticValue b h k
      = (∑ r ∈ T, b r * r ^ (2 * k) - ∑ r ∈ T, b r * r ^ (2 * k + 1)) / h := by
    intro k
    have e : OMA.S_mo_401582.quadraticValue b h k
        = ∑ r ∈ T, b r * ((1 - r) / h) * r ^ (2 * k) :=
      hsumB (fun r w => w * ((1 - r) / h) * r ^ (2 * k)) (by intro r; simp)
    rw [e, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    field_simp
    ring
  have hmom : ∀ j, j < 2 * d → ∑ r ∈ T, a r * r ^ j = ∑ r ∈ T, b r * r ^ j := by
    intro j hj
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · have hk : k < d := by omega
      have h1 := (hyp k hk).1
      rwa [hmomA, hmomB] at h1
    · have hk : k < d := by omega
      have h1 := (hyp k hk).1
      have h2 := (hyp k hk).2
      rw [hmomA, hmomB] at h1
      rw [hqA, hqB] at h2
      have h3 := (div_left_inj' hh).1 h2
      linarith
  have hc : ∀ j, j < 2 * d → ∑ r ∈ T, (a r - b r) * r ^ j = 0 := by
    intro j hj
    have h1 := hmom j hj
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hpoly : ∀ P : Polynomial ℝ, P.natDegree < 2 * d →
      ∑ r ∈ T, (a r - b r) * P.eval r = 0 := by
    intro P hP
    simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i < 2 * d := by
      have := Finset.mem_range.1 hi
      omega
    have hre : ∀ r ∈ T, (a r - b r) * (P.coeff i * r ^ i)
        = P.coeff i * ((a r - b r) * r ^ i) := by
      intro r _
      ring
    rw [Finset.sum_congr rfl hre, ← Finset.mul_sum, hc i hi', mul_zero]
  have key : ∀ r₀ ∈ T, a r₀ = b r₀ := by
    intro r₀ hr₀
    have hdeg : (∏ r ∈ T.erase r₀, (Polynomial.X - Polynomial.C r) : Polynomial ℝ).natDegree
        < 2 * d := by
      rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem hr₀]
      have : 0 < T.card := Finset.card_pos.2 ⟨r₀, hr₀⟩
      omega
    have hev : ∀ r, (∏ r' ∈ T.erase r₀, (Polynomial.X - Polynomial.C r') : Polynomial ℝ).eval r
        = ∏ r' ∈ T.erase r₀, (r - r') := by
      intro r
      rw [Polynomial.eval_prod]
      simp
    have hsum := hpoly _ hdeg
    rw [Finset.sum_eq_single r₀] at hsum
    · have hne : (∏ r' ∈ T.erase r₀, (Polynomial.X - Polynomial.C r') : Polynomial ℝ).eval r₀
          ≠ 0 := by
        rw [hev, Finset.prod_ne_zero_iff]
        intro r' hr'
        exact sub_ne_zero.2 (Finset.ne_of_mem_erase hr').symm
      have h0 := (mul_eq_zero.1 hsum).resolve_right hne
      linarith
    · intro r hr hne
      rw [hev, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hr⟩) (sub_self r), mul_zero]
    · intro hcon
      exact absurd hr₀ hcon
  ext r
  by_cases hr : r ∈ T
  · exact key r hr
  · rw [hT, Finset.mem_union, not_or] at hr
    rw [Finsupp.notMem_support_iff.1 hr.1, Finsupp.notMem_support_iff.1 hr.2]
