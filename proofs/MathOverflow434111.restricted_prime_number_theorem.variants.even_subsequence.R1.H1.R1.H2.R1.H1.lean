import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1_H2_R1
import Mathlib

/-!
# Prime squares among sums of an even number of initial primes

Write M(x) for the sum of the first 2x primes and g for its increasing first difference.
For M(x) a square write r(x) for its root. After trimming both ends, group hits by
the sum of the integer quotients of x by n^8 and g(x) by n^14, where n is just above
the fortieth root of m. Each quotient is monotone. In a block the chord slopes of r
are rational numbers with small denominators. The bounds coming from g force these
slopes to agree exactly. The numerator in lowest terms grows without bound since
r(x) divided by x does. Thus the prime roots in one block lie in a sparse progression.

The Selberg sieve with level n gives a saving proportional to the totient of the
common difference. We sum over disjoint root intervals and absorb the sieve errors
by counting blocks. The resulting bound holds with every fixed saving as m grows.

The sieve declarations below are credited individually. Their abstract argument
comes from the HilbertDB library and the work of @senamakel on the Romanoff problem.
-/

-- Credit: @thehalvo


section

open scoped Classical

open Finset

namespace HilbertDB.BrunTitchmarsh

variable {ι : Type*} [DecidableEq ι]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L999-L999 (via LTS Wiki)
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1002-L1003 (via LTS Wiki)
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1007-L1008 (via LTS Wiki)
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1011-L1045 (via LTS Wiki)
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L78-L79 (via LTS Wiki)
omit [DecidableEq ι] in
theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L81-L83 (via LTS Wiki)
omit [DecidableEq ι] in
theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun _ hp => hFun_pos hg0 hg1 (hS hp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1059-L1064 (via LTS Wiki)
omit [DecidableEq ι] in
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L93-L102 (via LTS Wiki)
theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1078-L1115 (via LTS Wiki)
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L144-L168 (via LTS Wiki)
theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (_h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1144-L1187 (via LTS Wiki)
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w]
    ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1190-L1245 (via LTS Wiki)
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L274-L281 (via LTS Wiki)
theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1264-L1328 (via LTS Wiki)
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L361-L372 (via LTS Wiki)
theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1349-L1377 (via LTS Wiki)
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L407-L433 (via LTS Wiki)
theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L435-L467 (via LTS Wiki)
theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1444-L1475 (via LTS Wiki)
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, 0 < q := fun q hq => hS q (mem_insert_of_mem hq)
    have hSc' : (S : Set ℕ).Pairwise Nat.Coprime := hSc.mono (by simp)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => hS' q hq
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      hSc (by simp) (by simp [hq]) (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp, ← ih hS' hSc']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1478-L1478 (via LTS Wiki)
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1481-L1482 (via LTS Wiki)
noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1486-L1504 (via LTS Wiki)
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => hS p hp
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS hSc
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1511-L1554 (via LTS Wiki)
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast hQ p hp)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast hQ p hp
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp))
      (hQc.mono (by exact_mod_cast hSQ)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L583-L584 (via LTS Wiki)
theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun _ hS => mem_powerset.mp (mem_filter.mp hS).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L586-L591 (via LTS Wiki)
theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => hQ p (hS.1 hp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L593-L594 (via LTS Wiki)
theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1570-L1581 (via LTS Wiki)
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T := by
  have key : ∀ {S T : Finset ℕ}, S ⊆ Q → T ⊆ Q → ∏ p ∈ S, p = ∏ p ∈ T, p → S ⊆ T := by
    intro S T hS hT h p hp
    by_contra hpT
    have hdvd : p ∣ ∏ q ∈ T, q := h ▸ dvd_prod_of_mem (fun i : ℕ => i) hp
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      hQc (hS hp) (hT hq) (fun e => hpT (e ▸ hq))
    have := Nat.Coprime.eq_one_of_dvd hcop hdvd
    have := hQ2 p (hS hp)
    omega
  exact Subset.antisymm (key hS hT h) (key hT hS h.symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L610-L620 (via LTS Wiki)
theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      exact prod_injOn hQ2 hQc hS.1 hT.1 h)
  simpa using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1598-L1635 (via LTS Wiki)
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have hQ : ∀ p ∈ Q, 0 < p := fun p hp => by have := hQ2 p hp; omega
  have key := selberg_residue N Q hQ hQc C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => hQ p (h₁'.1 (mem_inter.mp hp).1))
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ2 hQc z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1638-L1641 (via LTS Wiki)
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L672-L676 (via LTS Wiki)
theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold hFun
  apply div_nonneg (by positivity)
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1652-L1657 (via LTS Wiki)
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have := geom_sum_Ico_le_of_lt_one (m := 1) (n := K) (x := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  simpa [hFun] using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1661-L1713 (via LTS Wiki)
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  set F := (Ico 1 z).filter (fun m => m.primeFactors = S)
  set φ : ℕ → ((a : ℕ) → a ∈ S → ℕ) := fun m => fun p _ => m.factorization p
  have hF : ∀ m ∈ F, m ≠ 0 ∧ m < z ∧ m.primeFactors = S := by
    intro m hm
    simp only [F, mem_filter, mem_Ico] at hm
    exact ⟨by omega, hm.1.2, hm.2⟩
  have hinj : Set.InjOn φ F := by
    intro m hm m' hm' h
    obtain ⟨h0, -, hpf⟩ := hF m hm
    obtain ⟨h0', -, hpf'⟩ := hF m' hm'
    refine Nat.eq_of_factorization_eq h0 h0' fun p => ?_
    by_cases hp : p ∈ S
    · exact congrFun (congrFun h p) hp
    · have a : p ∉ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
      have b : p ∉ m'.factorization.support := by rw [Nat.support_factorization, hpf']; exact hp
      rw [Finsupp.notMem_support_iff.mp a, Finsupp.notMem_support_iff.mp b]
  have himg : F.image φ ⊆ S.pi (fun _ => Ico 1 z) := by
    intro f hf
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
    obtain ⟨h0, hz, hpf⟩ := hF m hm
    rw [mem_pi]
    intro p hp
    simp only [φ, mem_Ico]
    have hp' : p ∈ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp'),
      (Nat.factorization_lt p h0).trans hz⟩
  have hterm : ∀ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) = 1 / (m : ℝ) := by
    intro m hm
    obtain ⟨h0, -, hpf⟩ := hF m hm
    simp only [φ]
    rw [prod_attach S (fun p => (1 / (p : ℝ)) ^ m.factorization p)]
    have e : (m : ℝ) = ∏ p ∈ S, (p : ℝ) ^ m.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
      rw [hpf]; push_cast; rfl
    rw [e]; simp only [div_pow, one_pow]; rw [prod_div_distrib, prod_const_one]
  have hnn : ∀ f ∈ S.pi (fun _ => Ico 1 z),
      0 ≤ ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) := fun f _ =>
    prod_nonneg fun x _ => by positivity
  calc ∑ m ∈ F, 1 / (m : ℝ)
      = ∑ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) :=
        (sum_congr rfl hterm).symm
    _ = ∑ f ∈ F.image φ, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        (sum_image (f := fun f => ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2)) hinj).symm
    _ ≤ ∑ f ∈ S.pi (fun _ => Ico 1 z), ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        sum_le_sum_of_subset_of_nonneg himg fun f hf _ => hnn f hf
    _ = ∏ p ∈ S, ∑ k ∈ Ico 1 z, (1 / (p : ℝ)) ^ k :=
        (prod_sum S (fun _ => Ico 1 z) (fun p k => (1 / (p : ℝ)) ^ k)).symm
    _ ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p :=
        prod_le_prod (fun p _ => sum_nonneg fun k _ => by positivity)
          (fun p hp => geom_le_hFun (hS p hp).two_le z)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1718-L1735 (via LTS Wiki)
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) := by
  have hmaps : ∀ m ∈ Ico 1 z, m.primeFactors ∈ levelFamily Q z := by
    intro m hm
    rw [mem_Ico] at hm
    have h0 : m ≠ 0 := by omega
    simp only [levelFamily, mem_filter, mem_powerset]
    refine ⟨fun p hp => ?_, ?_⟩
    · have hpp := Nat.prime_of_mem_primeFactors hp
      exact hQz p hpp (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        hm.2)
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)) hm.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold selbergG
  refine sum_le_sum fun S hS => ?_
  have hSQ : S ⊆ Q := mem_powerset.mp (mem_filter.mp hS).1
  exact sum_fiber_le_prod S (fun p hp => hQ p (hSQ hp)) z

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1738-L1745 (via LTS Wiki)
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, z = n + 1 := ⟨z - 1, by omega⟩
  have h := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : Ico 1 (n + 1) = Icc 1 n := by ext; simp [mem_Ico, mem_Icc]
  rw [e]; simpa using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1749-L1752 (via LTS Wiki)
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
  (log_le_sum_Ico_inv z hz).trans (harmonic_le_selbergG Q hQ z hQz)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L783-L828 (via LTS Wiki)
theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  set g : ℕ → ℝ := fun p : ℕ => 1 / (p : ℝ)
  set P := q.primeFactors
  set LF := levelFamily ((range z).filter Nat.Prime) z
  set LFq := levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z
  set H : Finset ℕ → ℝ := fun S => ∏ p ∈ S, hFun g p
  have hH : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 0 ≤ H S := fun S hS =>
    prod_nonneg fun p hp => hFun_inv_nonneg (hS p hp).two_le
  set ψ : Finset ℕ → Finset ℕ × Finset ℕ := fun S => (S ∩ P, S \ P)
  have hinj : Set.InjOn ψ LF := by
    intro S _ T _ h
    simp only [ψ, Prod.mk.injEq] at h
    rw [← sdiff_union_inter S P, ← sdiff_union_inter T P, h.1, h.2]
  have himg : LF.image ψ ⊆ P.powerset ×ˢ LFq := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    simp only [LF, levelFamily, mem_filter, mem_powerset] at hS
    simp only [ψ, mem_product, mem_powerset, LFq, levelFamily, mem_filter]
    refine ⟨inter_subset_right, ?_, ?_⟩
    · intro p hp
      rw [mem_sdiff] at hp
      have h1 := hS.1 hp.1
      rw [mem_filter] at h1 ⊢
      exact ⟨h1.1, h1.2, fun hd => hp.2 (Nat.mem_primeFactors.mpr ⟨h1.2, hd, hq⟩)⟩
    · refine lt_of_le_of_lt ?_ hS.2
      exact prod_le_prod_of_subset_of_one_le' sdiff_subset
        fun p hp _ => (mem_filter.mp (hS.1 hp)).2.one_lt.le
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hLFq : ∀ S ∈ LFq, ∀ p ∈ S, p.Prime := fun S hS p hp => by
    simp only [LFq, levelFamily, mem_filter, mem_powerset] at hS
    exact (mem_filter.mp (hS.1 hp)).2.1
  calc selbergG g LF = ∑ S ∈ LF, H (ψ S).1 * H (ψ S).2 := by
        unfold selbergG; refine sum_congr rfl fun S _ => ?_
        simp only [H, ψ]; rw [prod_inter_mul_prod_sdiff]
    _ = ∑ x ∈ LF.image ψ, H x.1 * H x.2 :=
        (sum_image (f := fun x => H x.1 * H x.2) hinj).symm
    _ ≤ ∑ x ∈ P.powerset ×ˢ LFq, H x.1 * H x.2 :=
        sum_le_sum_of_subset_of_nonneg himg fun x hx _ =>
          mul_nonneg (hH _ fun p hp => hPp p (mem_powerset.mp (mem_product.mp hx).1 hp))
            (hH _ (hLFq _ (mem_product.mp hx).2))
    _ = (∑ A ∈ P.powerset, H A) * ∑ B ∈ LFq, H B := by rw [sum_product, sum_mul_sum]
    _ = _ := by rw [prod_one_add]; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1804-L1816 (via LTS Wiki)
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [h, mul_div_cancel_left₀ _ hq0, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  unfold hFun
  field_simp
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1820-L1836 (via LTS Wiki)
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  have hG := log_le_selbergG ((range z).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2) z hz
    (fun p hp hpz => mem_filter.mpr ⟨mem_range.mpr hpz, hp⟩)
  have hsplit := selbergG_le_prod_mul z q hq
  have hone := prod_one_add_hFun_mul_totient q hq
  have hr : 0 ≤ (Nat.totient q : ℝ) / q := by positivity
  calc (Nat.totient q : ℝ) / q * Real.log z
      ≤ (Nat.totient q : ℝ) / q * selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter Nat.Prime) z) := mul_le_mul_of_nonneg_left hG hr
    _ ≤ (Nat.totient q : ℝ) / q * ((∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)) :=
        mul_le_mul_of_nonneg_left hsplit hr
    _ = _ := by rw [← mul_assoc, mul_comm ((Nat.totient q : ℝ) / q), hone, one_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1840-L1896 (via LTS Wiki)
theorem sifted_count (r q N z : ℕ) (_hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 4 := by
  set Q := (range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)
  have hQ2 : ∀ p ∈ Q, 2 ≤ p := fun p hp => (mem_filter.mp hp).2.1.two_le
  have hQc : (Q : Set ℕ).Pairwise Nat.Coprime := fun p hp p' hp' hne =>
    (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hp').2.1).mpr hne
  set C : ℕ → ℕ → Prop := fun ℓ j => ℓ ∣ r + q * j
  have hper : ∀ ℓ n, C ℓ n ↔ C ℓ (n % ℓ) := by
    intro ℓ n
    simp only [C]
    have e : r + q * n = (r + q * (n % ℓ)) + ℓ * (q * (n / ℓ)) := by
      conv_lhs => rw [← Nat.mod_add_div n ℓ]
      ring
    rw [e]
    exact Nat.dvd_add_left (dvd_mul_right _ _)
  have hω : ∀ ℓ ∈ Q, omega C ℓ = 1 := by
    intro ℓ hℓ
    have hℓp := (mem_filter.mp hℓ).2.1
    have hcop : Nat.Coprime q ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓp).mpr (mem_filter.mp hℓ).2.2).symm
    have hP : ∀ n, ℓ ∣ n ↔ ℓ ∣ n % ℓ := fun n => (Nat.dvd_mod_iff (dvd_refl ℓ)).symm
    have := card_filter_range_shift (fun t => ℓ ∣ t) hℓp.pos hcop hP r
    unfold omega
    simp only [C]
    rw [this]
    have e : (range ℓ).filter (fun t => ℓ ∣ t) = {0} := by
      ext t
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 h1
      · rintro rfl; exact ⟨hℓp.pos, dvd_zero ℓ⟩
    rw [e, card_singleton]
  have hω0 : ∀ p ∈ Q, 0 < omega C p := fun p hp => by rw [hω p hp]; omega
  have hω1 : ∀ p ∈ Q, omega C p < p := fun p hp => by rw [hω p hp]; have := hQ2 p hp; omega
  have key := selberg_residue_level N z hz Q hQ2 hQc C hper hω0 hω1
  have hG : selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z)
      = selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
    selbergG_congr levelFamily_subset fun p hp => by rw [hω p hp]; simp
  rw [hG] at key
  refine le_trans ?_ key
  have hsub : (range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)
      ⊆ (range N).filter (fun n => ∀ p ∈ Q, ¬ C p n) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, fun ℓ hℓ hd => ?_⟩
    have hℓp := (mem_filter.mp hℓ).2.1
    have hℓz := mem_range.mp (mem_filter.mp hℓ).1
    rcases hj.2.1.eq_one_or_self_of_dvd ℓ hd with h | h
    · exact hℓp.one_lt.ne' h
    · omega
  have hcR : (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  refine le_of_le_of_eq hcR ?_
  congr 2
  ext n; simp only [mem_filter]

end HilbertDB.BrunTitchmarsh

end

/-! A weighted upper bound in any short progression with a large common difference. -/
noncomputable section
open Finset Filter Asymptotics MathOverflow434111
open scoped Classical Topology
namespace PrimeSquareSlices

open HilbertDB.BrunTitchmarsh

theorem phi_square (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (¬ 2 ∣ n → n ≤ n.totient ^ 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp
    by_cases he : 2 ∣ n
    · refine ⟨?_, fun h => (h he).elim⟩
      obtain ⟨m, rfl⟩ := he
      have hm := ih m (by omega)
      by_cases h : 2 ∣ m
      · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h]
        nlinarith [hm.1]
      · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]
        simpa using Nat.mul_le_mul_left 2 (hm.2 h)
    have ho : n ≤ n.totient ^ 2 := by
      obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      have hp2 : 3 ≤ p := by
        have : p ≠ 2 := fun h => he (by rw [h]; exact dvd_mul_right _ _)
        have := hp.two_le
        omega
      have hpm : p ≤ p.totient ^ 2 := by
        rw [Nat.totient_prime hp]
        have : p = p - 1 + 1 := by omega
        nlinarith [show 2 ≤ p - 1 by omega]
      have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
      have hlt : m < p * m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm0
      have hm := (ih m hlt).2 (fun h => he (dvd_mul_of_dvd_right h p))
      refine (Nat.mul_le_mul hpm hm).trans ?_
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.totient_super_multiplicative p m) 2
    exact ⟨by omega, fun _ => ho⟩

def weight (n A : ℕ) := (A : ℝ) * Real.log n

theorem weight_pos {n A : ℕ} (hn : 2 ≤ n) (hA : 0 < A) : 0 < weight n A :=
  mul_pos (Nat.cast_pos.mpr hA) (Real.log_pos (by exact_mod_cast hn))

theorem weighted_sieve {n A q : ℕ} (hn : 2 ≤ n) (hA : 0 < A) (hq : 2 * A ^ 2 ≤ q)
    (u N : ℕ) :
    (((range N).filter (fun j => (u + q * j).Prime ∧ n ≤ u + q * j)).card : ℝ) * weight n A
      ≤ ↑(N * q) + (n : ℝ) ^ 4 * weight n A := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hp : A ≤ q.totient := by
    have hh := (phi_square q).1
    by_contra! h
    have := Nat.pow_lt_pow_left h (show (2 : ℕ) ≠ 0 by decide)
    omega
  let G := selbergG (fun p : ℕ => 1 / (p : ℝ))
    (levelFamily ((range n).filter (fun p => p.Prime ∧ ¬ p ∣ q)) n)
  have hlog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  have hqR : 0 < (q : ℝ) := by positivity
  have hw := weight_pos hn hA
  have hG : weight n A ≤ q * G := calc
    weight n A ≤ (q.totient : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hlog.le
    _ = (q : ℝ) * ((q.totient : ℝ) / q * Real.log n) := by field_simp
    _ ≤ (q : ℝ) * G := mul_le_mul_of_nonneg_left
      (totient_mul_log_le_selbergG n q (by omega) hq0.ne') hqR.le
  have hG0 : 0 < G := pos_of_mul_pos_right (hw.trans_le hG) hqR.le
  have hmain : (N : ℝ) / G * weight n A ≤ ((N * q : ℕ) : ℝ) := calc
    _ ≤ (N : ℝ) / G * (q * G) := mul_le_mul_of_nonneg_left hG (by positivity)
    _ = _ := by push_cast; field_simp
  refine (mul_le_mul_of_nonneg_right (sifted_count u q N n hq0 hn) hw.le).trans ?_
  rw [add_mul]
  exact add_le_add hmain le_rfl

theorem bound_progression {n A q u v : ℕ} (hn : 2 ≤ n) (hA : 0 < A)
    (hq : 2 * A ^ 2 ≤ q) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ n ≤ p ∧ u ≤ p ∧ p ≤ v ∧ q ∣ p - u) :
    (P.card : ℝ) * weight n A ≤ ↑(v - u : ℕ) + ((n : ℝ) ^ 4 + 1) * weight n A := by
  let N := (v - u) / q
  let J := (range N).filter (fun j => (u + q * j).Prime ∧ n ≤ u + q * j)
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hsub : P ⊆ insert (u + q * N) (J.image (fun j => u + q * j)) := by
    intro p hpP
    obtain ⟨hpr, hl, hu, hv, j, hj⟩ := hp p hpP
    have hrep : u + q * j = p := by rw [← hj, Nat.add_sub_of_le hu]
    have hjle : j ≤ N := (Nat.le_div_iff_mul_le hq0).mpr (by rw [mul_comm, ← hj]; omega)
    rcases hjle.eq_or_lt with rfl | hjlt
    · exact mem_insert.mpr (Or.inl hrep.symm)
    · refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨j, ?_, hrep⟩))
      exact mem_filter.mpr ⟨mem_range.mpr hjlt, by rw [hrep]; exact ⟨hpr, hl⟩⟩
  have hc : (P.card : ℝ) ≤ (J.card : ℝ) + 1 := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  have hlen : ((N * q : ℕ) : ℝ) ≤ ((v - u : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (v - u) q
  have hs : (J.card : ℝ) * weight n A ≤ ↑(N * q : ℕ) + (n : ℝ) ^ 4 * weight n A :=
    weighted_sieve hn hA hq u N
  refine (mul_le_mul_of_nonneg_right hc (weight_pos hn hA).le).trans ?_
  linarith
end PrimeSquareSlices
end

/-! Chords of the sum of the first 2k primes and growth of the square root. -/
noncomputable section
open Finset Filter Asymptotics MathOverflow434111
open scoped Classical Topology
namespace PrimeSquareSlices

def mass (k : ℕ) := S (2 * k)

def jump (k : ℕ) := Nat.nth Nat.Prime (2 * k) + Nat.nth Nat.Prime (2 * k + 1)

def rt (k : ℕ) := (mass k).sqrt

theorem jump_mono : Monotone jump := by
  have hp : Monotone (Nat.nth Nat.Prime) := Nat.nth_monotone Nat.infinite_setOfPred_prime
  intro x y h
  exact Nat.add_le_add (hp (by omega)) (hp (by omega))

theorem mass_step (k : ℕ) : mass (k + 1) = mass k + jump k := by
  unfold mass S jump
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ]
  exact add_assoc _ _ _

theorem mass_strict : StrictMono mass := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [mass_step]
  exact Nat.lt_add_of_pos_right (Nat.add_pos_left (Nat.prime_nth_prime _).pos _)

theorem rt_mono : Monotone rt := fun _ _ h => Nat.sqrt_le_sqrt (mass_strict.monotone h)

theorem chord_add (x d : ℕ) :
    mass x + d * jump x ≤ mass (x + d) ∧
    mass (x + d) ≤ mass x + d * jump (x + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, mass_step (x + d), Nat.succ_mul, Nat.succ_mul, ← add_assoc,
      ← add_assoc (mass x) (d * jump (x + d + 1))]
    exact ⟨Nat.add_le_add ih.1 (jump_mono (by omega)),
      Nat.add_le_add (ih.2.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left d (jump_mono (by omega))) _)) (jump_mono (by omega))⟩

theorem chord {x y : ℕ} (h : x ≤ y) :
    mass x + (y - x) * jump x ≤ mass y ∧
    mass y ≤ mass x + (y - x) * jump y := by
  simpa only [Nat.add_sub_of_le h] using chord_add x (y - x)

theorem root_strict {x y : ℕ} (h : x < y) (hx : mass x = rt x ^ 2)
    (hy : mass y = rt y ^ 2) : rt x < rt y := by
  by_contra! h'
  have hlt := mass_strict h
  rw [hx, hy] at hlt
  exact hlt.not_ge (Nat.pow_le_pow_left h' 2)

theorem root_chord {x y : ℕ} (h : x ≤ y) (hx : mass x = rt x ^ 2)
    (hy : mass y = rt y ^ 2) :
    (y - x) * jump x ≤ (rt y - rt x) * (rt x + rt y) ∧
    (rt y - rt x) * (rt x + rt y) ≤ (y - x) * jump y := by
  have he : mass y = mass x + (rt y - rt x) * (rt x + rt y) := by
    rw [hx, hy]
    generalize hd : rt y - rt x = d
    have hd' : rt x + d = rt y := hd ▸ Nat.add_sub_of_le (rt_mono h)
    rw [← hd']
    ring
  have hc := chord h
  rw [he] at hc
  exact ⟨Nat.le_of_add_le_add_left hc.1, Nat.le_of_add_le_add_left hc.2⟩

theorem mass_floor (k : ℕ) : k * Nat.nth Nat.Prime k ≤ mass k := by
  unfold mass S
  rw [two_mul, sum_range_add]
  have hp : Monotone (Nat.nth Nat.Prime) := Nat.nth_monotone Nat.infinite_setOfPred_prime
  refine le_trans ?_ (Nat.le_add_left _ _)
  calc
    k * Nat.nth Nat.Prime k = ∑ _j ∈ range k, Nat.nth Nat.Prime k := by simp
    _ ≤ _ := sum_le_sum (fun j _ => hp (Nat.le_add_right _ j))

theorem index_le_root (k : ℕ) : k ≤ rt k := by
  apply Nat.le_sqrt.mpr
  exact (Nat.mul_le_mul_left k ((Nat.le_add_right k 2).trans (Nat.add_two_le_nth_prime k))).trans
    (mass_floor k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a235112.R1.lean#L17-L21 (via LTS Wiki)
theorem counting_nth_prime (k : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime k) = k + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime k)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq k)

theorem prime_growth (B : ℕ) : ∀ᶠ k : ℕ in atTop, B * k ≤ Nat.nth Nat.Prime k := by
  have hp : Tendsto (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k => by
      exact_mod_cast (Nat.le_add_right k 2).trans (Nat.add_two_le_nth_prime k))
      tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hp
  filter_upwards [hp.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by simp)),
    hlog.eventually_ge_atTop (B * (Real.log 4 + 1))] with k hπ hlarge
  let p : ℝ := (Nat.nth Nat.Prime k : ℝ)
  have hlarge' : (B : ℝ) * (Real.log 4 + 1) ≤ Real.log p := hlarge
  have hlogp : 0 < Real.log p := Real.log_pos (by
    unfold p
    exact_mod_cast (Nat.prime_nth_prime k).one_lt)
  have hπ' : (k : ℝ) + 1 ≤ (Real.log 4 + 1) * p / Real.log p := by
    simpa [p, counting_nth_prime] using hπ
  have hbound : (B : ℝ) * k ≤ p := by
    apply le_of_mul_le_mul_right _ hlogp
    calc
      (B : ℝ) * k * Real.log p ≤ B * (((k : ℝ) + 1) * Real.log p) := by
        rw [mul_assoc]
        gcongr
        linarith
      _ ≤ B * ((Real.log 4 + 1) * p) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hlogp).mp hπ') (Nat.cast_nonneg B)
      _ ≤ p * Real.log p := by
        rw [← mul_assoc, mul_comm p]
        exact mul_le_mul_of_nonneg_right hlarge' (Nat.cast_nonneg _)
  unfold p at hbound
  exact_mod_cast hbound

theorem root_growth (B : ℕ) : ∀ᶠ k : ℕ in atTop, B * k ≤ rt k := by
  filter_upwards [prime_growth (B ^ 2)] with k hk
  apply Nat.le_sqrt.mpr
  calc
    B * k * (B * k) = k * (B ^ 2 * k) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left k hk).trans (mass_floor k)

theorem jump_lower {x B : ℕ} (hpos : 0 < x) (hx : mass x = rt x ^ 2)
    (hB : B * x ≤ rt x) : B * rt x ≤ jump x := by
  have h : mass x ≤ x * jump x := by
    have hc := (chord (Nat.zero_le x)).2
    have hz : mass 0 = 0 := by simp [mass, S]
    simpa [hz] using hc
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    x * (B * rt x) = B * x * rt x := by ring
    _ ≤ rt x * rt x := Nat.mul_le_mul_right _ hB
    _ = mass x := by rw [hx, pow_two]
    _ ≤ _ := h
end PrimeSquareSlices
end

/-! Within a block the rational slopes of all chords from the first hit coincide. -/
noncomputable section
open Finset Filter Asymptotics MathOverflow434111
open scoped Classical Topology
namespace PrimeSquareSlices

def block (n x : ℕ) := x / n ^ 8 + jump x / n ^ 14

theorem block_mono (n : ℕ) : Monotone (block n) := by
  intro x y h
  exact Nat.add_le_add (Nat.div_le_div_right h) (Nat.div_le_div_right (jump_mono h))

structure Good (n B x : ℕ) : Prop where
  lower : n ^ 37 ≤ x
  upper : x ≤ n ^ 40
  slow : jump x ≤ n ^ 43
  sq : mass x = rt x ^ 2
  prime : (rt x).Prime
  high : rt x ≤ n ^ 40
  steep : 3 * B * x ≤ rt x

theorem div_gap {d x y : ℕ} (hd : 0 < d) (he : x / d = y / d) : y - x ≤ d := by
  have hy := Nat.mod_add_div y d
  rw [← he] at hy
  have hx := Nat.mul_div_le x d
  have hr := Nat.mod_lt y hd
  omega

theorem block_gap {n x y : ℕ} (hn : 2 ≤ n) (h : x ≤ y)
    (hw : block n x = block n y) : y - x ≤ n ^ 8 ∧ jump y ≤ jump x + n ^ 14 := by
  have ha : x / n ^ 8 ≤ y / n ^ 8 := Nat.div_le_div_right h
  have hb : jump x / n ^ 14 ≤ jump y / n ^ 14 := Nat.div_le_div_right (jump_mono h)
  unfold block at hw
  have hx := div_gap (show 0 < n ^ 8 by positivity) (show x / n ^ 8 = y / n ^ 8 by omega)
  have hg := div_gap (show 0 < n ^ 14 by positivity)
    (show jump x / n ^ 14 = jump y / n ^ 14 by omega)
  omega

theorem bounded_block {n B x : ℕ} (hn : 2 ≤ n) (hx : Good n B x) :
    block n x ≤ 2 * n ^ 32 := by
  have hx' : x / n ^ 8 ≤ n ^ 32 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (show 0 < n ^ 8 by positivity)).2
    rw [Nat.succ_mul, ← pow_add]
    exact lt_of_le_of_lt hx.upper (Nat.lt_add_of_pos_right (by positivity))
  have hg : jump x / n ^ 14 ≤ n ^ 32 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (show 0 < n ^ 14 by positivity)).2
    rw [Nat.succ_mul, ← pow_add]
    exact lt_of_le_of_lt (hx.slow.trans (Nat.pow_le_pow_right (by omega) (by decide)))
      (Nat.lt_add_of_pos_right (by positivity))
  exact (Nat.add_le_add hx' hg).trans (two_mul _).ge

structure Short (n p g v h : ℕ) : Prop where
  run : h ≤ n ^ 8
  rise : v ≤ n ^ 14
  below : h * g ≤ v * (2 * p + n ^ 14)
  above : 2 * p * v ≤ h * (g + n ^ 14)

theorem short_of_block {n B x y : ℕ} (hn : 2 ≤ n) (hx : Good n B x) (hy : Good n B y)
    (h : x ≤ y) (hw : block n x = block n y) :
    Short n (rt x) (jump x) (rt y - rt x) (y - x) := by
  obtain ⟨hh, hg⟩ := block_gap hn h hw
  obtain ⟨lo, hi⟩ := root_chord h hx.sq hy.sq
  have hp := hx.lower.trans (index_le_root x)
  have hr : rt y - rt x ≤ n ^ 14 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n ^ 37 by positivity)
    calc
      (rt y - rt x) * n ^ 37 ≤ (rt y - rt x) * (rt x + rt y) :=
        Nat.mul_le_mul_left _ (hp.trans (Nat.le_add_right _ _))
      _ ≤ (y - x) * jump y := hi
      _ ≤ n ^ 8 * n ^ 43 := Nat.mul_le_mul hh hy.slow
      _ = n ^ 14 * n ^ 37 := by rw [← pow_add, ← pow_add]
  have hxy := rt_mono h
  refine ⟨hh, hr, lo.trans (Nat.mul_le_mul_left _ (by omega)), ?_⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (show 2 * rt x ≤ rt x + rt y by omega)).trans
    (hi.trans (Nat.mul_le_mul_left _ hg))

theorem short_compare {n p g v h w k : ℕ} (hn : 2 ≤ n) (hp : n ^ 37 ≤ p)
    (hv : Short n p g v h) (hw : Short n p g w k) : v * k ≤ w * h := by
  have he : n ^ 14 * h * (w + k) < 2 * p := by
    have hk : k ≤ n ^ 14 := hw.run.trans (Nat.pow_le_pow_right (by omega) (by decide))
    calc
      n ^ 14 * h * (w + k) ≤ n ^ 14 * n ^ 8 * (n ^ 14 + n ^ 14) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hv.run) (Nat.add_le_add hw.rise hk)
      _ = 2 * n ^ 36 := by ring
      _ < 2 * n ^ 37 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_right (by omega) (by decide)) (by decide)
      _ ≤ 2 * p := Nat.mul_le_mul_left _ hp
  have hc : 2 * p * (v * k) < 2 * p * (w * h + 1) := calc
    2 * p * (v * k) = 2 * p * v * k := by ring
    _ ≤ h * (g + n ^ 14) * k := Nat.mul_le_mul_right _ hv.above
    _ = k * g * h + n ^ 14 * h * k := by ring
    _ ≤ w * (2 * p + n ^ 14) * h + n ^ 14 * h * k :=
      Nat.add_le_add (Nat.mul_le_mul_right h hw.below) le_rfl
    _ = 2 * p * (w * h) + n ^ 14 * h * (w + k) := by ring
    _ < 2 * p * (w * h + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left he _
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hc)

theorem short_steep {n B x v h : ℕ} (hn : 2 ≤ n) (hx : Good n B x)
    (hs : Short n (rt x) (jump x) v h) : B * h ≤ v := by
  have hpos : 0 < x := lt_of_lt_of_le (by positivity) hx.lower
  have hp := hx.lower.trans (index_le_root x)
  have hsmall : n ^ 14 ≤ rt x := (Nat.pow_le_pow_right (by omega) (by decide)).trans hp
  have ht := jump_lower hpos hx.sq hx.steep
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3 * rt x from Nat.mul_pos (by decide) hx.prime.pos)
  calc
    B * h * (3 * rt x) = h * (3 * B * rt x) := by ring
    _ ≤ h * jump x := Nat.mul_le_mul_left _ ht
    _ ≤ v * (2 * rt x + n ^ 14) := hs.below
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem modulus {v h B : ℕ} (hh : 0 < h) (hv : B * h ≤ v) :
    ∃ q : ℕ, B ≤ q ∧ ∀ w k : ℕ, v * k = w * h → q ∣ w := by
  let d := v.gcd h
  have hd : 0 < d := Nat.gcd_pos_of_pos_right v hh
  have h₁ : d ∣ v := Nat.gcd_dvd_left v h
  have h₂ : d ∣ h := Nat.gcd_dvd_right v h
  refine ⟨v / d, (Nat.le_div_iff_mul_le hd).mpr
    ((Nat.mul_le_mul_left _ (Nat.le_of_dvd hh h₂)).trans hv), ?_⟩
  intro w k he
  have hc : Nat.Coprime (v / d) (h / d) := Nat.coprime_div_gcd_div_gcd hd
  apply hc.dvd_of_dvd_mul_right
  refine ⟨k, Nat.eq_of_mul_eq_mul_right hd ?_⟩
  calc
    w * (h / d) * d = w * h := by rw [mul_assoc, Nat.div_mul_cancel h₂]
    _ = v * k := he.symm
    _ = v / d * k * d := by rw [mul_right_comm, Nat.div_mul_cancel h₁]
end PrimeSquareSlices
end

/-! Count within each block, then telescope the lengths of the root intervals. -/
noncomputable section
open Finset Filter Asymptotics MathOverflow434111
open scoped Classical Topology
namespace PrimeSquareSlices

theorem block_modulus {n B a : ℕ} {s : Finset ℕ} (hn : 2 ≤ n)
    (hg : ∀ x ∈ s, Good n B x) (ha : a ∈ s) (hle : ∀ x ∈ s, a ≤ x)
    (hw : ∀ x ∈ s, block n a = block n x) :
    ∃ q : ℕ, B ≤ q ∧ ∀ x ∈ s, q ∣ rt x - rt a := by
  by_cases ht : ∃ y ∈ s, a < y
  · obtain ⟨y, hy, hay⟩ := ht
    have sy := short_of_block hn (hg a ha) (hg y hy) hay.le (hw y hy)
    obtain ⟨q, hq, hc⟩ := modulus (Nat.sub_pos_of_lt hay) (short_steep hn (hg a ha) sy)
    refine ⟨q, hq, ?_⟩
    intro x hx
    have sx := short_of_block hn (hg a ha) (hg x hx) (hle x hx) (hw x hx)
    have hp := (hg a ha).lower.trans (index_le_root a)
    exact hc _ (x - a) (le_antisymm (short_compare hn hp sy sx) (short_compare hn hp sx sy))
  · refine ⟨B, le_rfl, ?_⟩
    intro x hx
    have h : x = a := le_antisymm (not_lt.mp (fun h => ht ⟨x, hx, h⟩)) (hle x hx)
    simp [h]

theorem bound_block {n A a v : ℕ} {s : Finset ℕ} (hn : 2 ≤ n) (hA : 0 < A)
    (hg : ∀ x ∈ s, Good n (2 * A ^ 2) x) (ha : a ∈ s) (hle : ∀ x ∈ s, a ≤ x)
    (hw : ∀ x ∈ s, block n a = block n x) (hv : ∀ x ∈ s, rt x ≤ v) :
    (s.card : ℝ) * weight n A ≤ (v : ℝ) - rt a + ((n : ℝ) ^ 4 + 1) * weight n A := by
  obtain ⟨q, hq, hdiv⟩ := block_modulus hn hg ha hle hw
  have hinj : Set.InjOn rt s := by
    intro x hx y hy he
    apply mass_strict.injective
    rw [(hg x hx).sq, (hg y hy).sq, he]
  have h := bound_progression hn hA hq (u := rt a) (v := v) (s.image rt) (by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    have hl : n ≤ rt x :=
      (Nat.le_self_pow (by decide : (37 : ℕ) ≠ 0) n).trans ((hg x hx).lower.trans (index_le_root x))
    exact ⟨(hg x hx).prime, hl, rt_mono (hle x hx), hv x hx, hdiv x hx⟩)
  rwa [card_image_of_injOn hinj, Nat.cast_sub (hv a ha)] at h

theorem sum_blocks {n A : ℕ} (hn : 2 ≤ n) (hA : 0 < A) (W : ℕ) :
    ∀ (s : Finset ℕ) (v : ℕ), (∀ x ∈ s, Good n (2 * A ^ 2) x) →
    (∀ x ∈ s, block n x < W) → (∀ x ∈ s, rt x ≤ v) →
    (s.card : ℝ) * weight n A ≤ (v : ℝ) + W * ((n : ℝ) ^ 4 + 1) * weight n A := by
  induction W with
  | zero =>
    intro s v _ hw _
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => Nat.not_lt_zero _ (hw x hx)
    simp [he]
  | succ W ih =>
    intro s v hg hw hv
    let t := s.filter (fun x => block n x = W)
    let r := s.filter (fun x => ¬ block n x = W)
    have hcard : t.card + r.card = s.card := card_filter_add_card_filter_not (fun x => block n x = W)
    have hrg : ∀ x ∈ r, Good n (2 * A ^ 2) x := fun x hx => hg x (mem_filter.mp hx).1
    have hrw : ∀ x ∈ r, block n x < W := by
      intro x hx
      obtain ⟨hxs, he⟩ := mem_filter.mp hx
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (hw x hxs)) he
    have hcut : ∃ u : ℕ, (∀ x ∈ r, rt x ≤ u) ∧
        (t.card : ℝ) * weight n A ≤ (v : ℝ) - u + ((n : ℝ) ^ 4 + 1) * weight n A := by
      by_cases ht : t.Nonempty
      · let a := t.min' ht
        have ha : a ∈ t := min'_mem t ht
        have haw : block n a = W := (mem_filter.mp ha).2
        refine ⟨rt a, ?_, bound_block hn hA (fun x hx => hg x (mem_filter.mp hx).1) ha
          (fun x hx => min'_le t x hx) (fun x hx => haw.trans (mem_filter.mp hx).2.symm)
          (fun x hx => hv x (mem_filter.mp hx).1)⟩
        intro x hx
        apply rt_mono
        exact le_of_not_ge fun h => (hrw x hx).not_ge (haw ▸ block_mono n h)
      · refine ⟨v, fun x hx => hv x (mem_filter.mp hx).1, ?_⟩
        rw [not_nonempty_iff_eq_empty.mp ht, card_empty, Nat.cast_zero, zero_mul, sub_self, zero_add]
        exact mul_nonneg (by positivity) (weight_pos hn hA).le
    obtain ⟨u, hu, ht⟩ := hcut
    have hr := ih r u hrg hrw hu
    rw [← hcard, Nat.cast_add, Nat.cast_succ]
    linarith
end PrimeSquareSlices
end

/-! Discard short ends of the index interval and control the total error from the sieve. -/
noncomputable section
open Finset Filter Asymptotics MathOverflow434111
open scoped Classical Topology
namespace PrimeSquareSlices

def hits (m : ℕ) := (Icc 1 m).filter
  (fun k => ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ p ^ 2 = S (2 * k))

theorem hit_spec {m x : ℕ} (hx : x ∈ hits m) :
    x ≤ m ∧ (rt x).Prime ∧ rt x ≤ m ∧ mass x = rt x ^ 2 := by
  obtain ⟨hx, p, hpr, hp, he⟩ := mem_filter.mp hx
  have hm : mass x = p ^ 2 := he.symm
  have hr : rt x = p := by rw [rt, hm, pow_two, Nat.sqrt_eq]
  rw [hr]
  exact ⟨(mem_Icc.mp hx).2, hpr, hp, hm⟩

def core (n m : ℕ) := (hits m).filter (fun x => n ^ 37 ≤ x ∧ jump x ≤ n ^ 43)

theorem trim {m n : ℕ} (hn : 2 ≤ n) (hm : m ≤ n ^ 40) :
    (hits m).card ≤ (core n m).card + n ^ 37 + (n ^ 37 + 1) := by
  by_cases h : (hits m).Nonempty
  · let t := (hits m).max' h
    have ht := hit_spec (max'_mem (hits m) h)
    have hmT : mass t ≤ n ^ 37 * n ^ 43 := by
      have he : mass t = rt t ^ 2 := ht.2.2.2
      rw [he, ← pow_add]
      exact (Nat.pow_le_pow_left (ht.2.2.1.trans hm) 2).trans (by rw [← pow_mul])
    have hsub : hits m ⊆ core n m ∪ range (n ^ 37) ∪ Icc (t - n ^ 37) t := by
      intro x hx
      have hxt : x ≤ t := le_max' (hits m) x hx
      rw [mem_union, mem_union, mem_range, mem_Icc]
      by_cases hlo : n ^ 37 ≤ x
      · by_cases hslow : jump x ≤ n ^ 43
        · exact Or.inl (Or.inl (mem_filter.mpr ⟨hx, hlo, hslow⟩))
        · have he : t - x ≤ n ^ 37 := by
            apply Nat.le_of_mul_le_mul_right _ (show 0 < n ^ 43 by positivity)
            calc
              (t - x) * n ^ 43 ≤ (t - x) * jump x :=
                Nat.mul_le_mul_left _ (not_le.mp hslow).le
              _ ≤ mass x + (t - x) * jump x := Nat.le_add_left _ _
              _ ≤ mass t := (chord hxt).1
              _ ≤ _ := hmT
          exact Or.inr ⟨by omega, hxt⟩
      · exact Or.inl (Or.inr (not_le.mp hlo))
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · simpa only [card_range] using card_union_le (core n m) (range (n ^ 37))
    · rw [Nat.card_Icc]; omega
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

theorem accounted {n : ℝ} (hn : 1 ≤ n) :
    (2 * n ^ 32 + 1) * (n ^ 4 + 1) + n ^ 37 + (n ^ 37 + 1) ≤ 9 * n ^ 37 := by
  have hn32 := one_le_pow₀ hn (n := 32)
  have hn4 := one_le_pow₀ hn (n := 4)
  have hn37 := one_le_pow₀ hn (n := 37)
  have hh : (2 * n ^ 32 + 1) * (n ^ 4 + 1) ≤ 6 * n ^ 37 := calc
    _ ≤ (3 * n ^ 32) * (2 * n ^ 4) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    _ = 6 * n ^ 36 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by decide)) (by norm_num)
  linarith

theorem weighted_total {n m A : ℕ} (hn : 2 ≤ n) (hA : 0 < A) (hm : m ≤ n ^ 40)
    (hsteep : ∀ x : ℕ, n ^ 37 ≤ x → 3 * (2 * A ^ 2) * x ≤ rt x) :
    ((hits m).card : ℝ) * weight n A ≤ m + 9 * (n : ℝ) ^ 37 * weight n A := by
  have hg : ∀ x ∈ core n m, Good n (2 * A ^ 2) x := by
    intro x hx
    obtain ⟨hx, hl, hs⟩ := mem_filter.mp hx
    obtain ⟨hxm, hp, hu, he⟩ := hit_spec hx
    exact ⟨hl, hxm.trans hm, hs, he, hp, hu.trans hm, hsteep x hl⟩
  have hc := sum_blocks hn hA (2 * n ^ 32 + 1) (core n m) m hg
    (fun x hx => Nat.lt_succ_of_le (bounded_block hn (hg x hx)))
    (fun _ hx => (hit_spec (mem_filter.mp hx).1).2.2.1)
  have he : ((hits m).card : ℝ) ≤ ((core n m).card : ℝ) + n ^ 37 + ((n : ℝ) ^ 37 + 1) := by
    exact_mod_cast trim hn hm
  have hw := (weight_pos hn hA).le
  have hcost := mul_le_mul_of_nonneg_right
    (accounted (n := (n : ℝ)) (by exact_mod_cast (show 1 ≤ n by omega))) hw
  push_cast at hc
  exact (mul_le_mul_of_nonneg_right he hw).trans (by linarith)
end PrimeSquareSlices
end

/-! Choice of scale and the little o estimate for roots at most m. -/
noncomputable section
open Finset Filter Asymptotics MathOverflow434111
open scoped Classical Topology
namespace PrimeSquareSlices

def scale (m : ℕ) := Nat.nthRoot 40 m + 1

theorem scale_tends : Tendsto scale atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b ^ 40)] with m hm
  exact ((Nat.le_nthRoot_iff (by decide : (40 : ℕ) ≠ 0)).mpr hm).trans (Nat.le_succ _)

theorem scale_le {m : ℕ} (hscale : 2 ^ 40 ≤ scale m) : scale m ^ 39 ≤ m := by
  have hlo : 1 ≤ Nat.nthRoot 40 m := by unfold scale at hscale; omega
  have hpos : 0 < scale m := by unfold scale; omega
  have htop : scale m ≤ 2 * Nat.nthRoot 40 m := by unfold scale; omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    scale m ^ 39 * scale m = scale m ^ 40 := by rw [← pow_succ]
    _ ≤ (2 * Nat.nthRoot 40 m) ^ 40 := Nat.pow_le_pow_left htop _
    _ = (Nat.nthRoot 40 m) ^ 40 * 2 ^ 40 := by rw [mul_pow, mul_comm]
    _ ≤ m * scale m := Nat.mul_le_mul (Nat.pow_nthRoot_le (.inl (by decide))) hscale

theorem twice_total {n m A : ℕ} (hn : 2 ≤ n) (hA : 0 < A) (ha : 9 * A ≤ n)
    (hm : m ≤ n ^ 40) (hl : n ^ 39 ≤ m)
    (hsteep : ∀ x : ℕ, n ^ 37 ≤ x → 3 * (2 * A ^ 2) * x ≤ rt x) :
    ((hits m).card : ℝ) * weight n A ≤ 2 * m := by
  have hnR : (0 : ℝ) < n := by positivity
  have hr : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hnR]
  have hbudget : 9 * (n : ℝ) ^ 37 * weight n A ≤ m := calc
    _ = (9 * A) * (n : ℝ) ^ 37 * Real.log n := by unfold weight; ring
    _ ≤ (n : ℝ) * n ^ 37 * n := by
      have har : 9 * (A : ℝ) ≤ n := by exact_mod_cast ha
      have hlog := (Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)).le
      exact mul_le_mul (mul_le_mul_of_nonneg_right har (by positivity)) hr hlog (by positivity)
    _ = (n : ℝ) ^ 39 := by ring
    _ ≤ _ := by exact_mod_cast hl
  linarith [weighted_total hn hA hm hsteep]

theorem hits_small :
    (fun m : ℕ => ((hits m).card : ℝ)) =o[atTop] (fun m : ℕ => (m : ℝ) / (2 * Real.log m)) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨A, hA⟩ := exists_nat_gt (160 / ε)
  have hA0 : 0 < A := by
    exact_mod_cast (show (0 : ℝ) < A from lt_trans (by positivity) hA)
  have hbig : (160 : ℝ) ≤ ε * A := by simpa [mul_comm] using ((div_lt_iff₀ hε).mp hA).le
  obtain ⟨K, hK⟩ := eventually_atTop.1 (root_growth (3 * (2 * A ^ 2)))
  filter_upwards [eventually_ge_atTop 2, scale_tends.eventually_ge_atTop 2,
    scale_tends.eventually_ge_atTop (2 ^ 40), scale_tends.eventually_ge_atTop (9 * A),
    scale_tends.eventually_ge_atTop K] with m hm2 hn2 hn40 ha hk
  let n := scale m
  have hm : m ≤ n ^ 40 := (Nat.lt_pow_nthRoot_add_one (by decide : (40 : ℕ) ≠ 0) m).le
  have hst : ∀ x : ℕ, n ^ 37 ≤ x → 3 * (2 * A ^ 2) * x ≤ rt x := fun x hx =>
    hK x (hk.trans ((Nat.le_self_pow (by decide : (37 : ℕ) ≠ 0) n).trans hx))
  have hb := twice_total hn2 hA0 ha hm (scale_le hn40) hst
  have hmR : 1 < (m : ℝ) := by exact_mod_cast hm2
  have hlm := Real.log_pos hmR
  have hlog : Real.log m ≤ 40 * Real.log n := by
    have hm' : (m : ℝ) ≤ (n : ℝ) ^ 40 := by exact_mod_cast hm
    simpa [Real.log_pow] using Real.log_le_log (by linarith : 0 < (m : ℝ)) hm'
  have hc : (0 : ℝ) ≤ (hits m).card := Nat.cast_nonneg _
  simp only [Real.norm_eq_abs, abs_of_nonneg hc,
    abs_of_nonneg (show (0 : ℝ) ≤ m / (2 * Real.log m) by positivity)]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2 * Real.log m)]
  apply le_of_mul_le_mul_right _ (show 0 < (A : ℝ) by positivity)
  calc
    _ ≤ ((hits m).card : ℝ) * (2 * (40 * Real.log n)) * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog (by norm_num)) hc) (by positivity)
    _ = 80 * (((hits m).card : ℝ) * weight n A) := by unfold weight; ring
    _ ≤ 80 * (2 * m) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = 160 * (m : ℝ) := by ring
    _ ≤ ε * A * m := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = ε * m * A := by ring
end PrimeSquareSlices
end

theorem OMA.solution : OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1_H2_R1.H1 := by
  exact PrimeSquareSlices.hits_small
