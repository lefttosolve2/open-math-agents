import OMAStatements.S_arxiv_2010_01511
import Mathlib

-- Theorem 2.3 of arXiv:2010.01511 (Hare-Sidorov). The complex roots of the minimal polynomial
-- are distinct and multiply to plus or minus its constant term, an integer of absolute value at
-- least 2. Every root other than q and q' has modulus below 1, so q |q'| >= 2.

namespace OMA.Proof_arxiv_2010_01511

open Polynomial

theorem prod_le_one_of_lt (s : Multiset ℂ) (h : ∀ w ∈ s, ‖w‖ < 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    nlinarith [norm_nonneg a, norm_nonneg s.prod]

theorem key (m : ℕ) (q : ℝ) (hm : 1 ≤ m) (hmq : (m : ℝ) < q) (hqm : q < m + 1)
    (hq : IsIntegral ℤ q)
    (hP : ∀ z ∈ (minpoly ℤ q).aroots ℂ, z ≠ (q : ℂ) → ‖z‖ < 1)
    (hU : ¬ IsUnit ((minpoly ℤ q).coeff 0)) :
    ∀ z ∈ (minpoly ℤ q).aroots ℂ, 2 / ((m : ℝ) + 1) ≤ ‖z‖ := by
  intro z hz
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq0 : 0 < q := by linarith
  set p := minpoly ℤ q with hp
  set pC := p.map (algebraMap ℤ ℂ) with hpC
  have hmon : p.Monic := minpoly.monic hq
  have hmonC : pC.Monic := hmon.map _
  have hroots : p.aroots ℂ = pC.roots := rfl
  -- separability
  have hqQ : IsIntegral ℚ q := hq.tower_top
  have hpQ : minpoly ℚ q = p.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hq
  have hsepQ : (minpoly ℚ q).Separable := (minpoly.irreducible hqQ).separable
  have hpC' : pC = (minpoly ℚ q).map (algebraMap ℚ ℂ) := by
    rw [hpQ, Polynomial.map_map]; rfl
  have hsep : pC.Separable := by rw [hpC']; exact hsepQ.map
  have hnd : pC.roots.Nodup := Polynomial.nodup_roots hsep
  -- product of roots
  have hspl : pC.Splits := IsAlgClosed.splits pC
  have hprod := hspl.coeff_zero_eq_prod_roots_of_monic hmonC
  have hc0 : pC.coeff 0 = ((p.coeff 0 : ℤ) : ℂ) := by
    rw [hpC, Polynomial.coeff_map]; rfl
  have hcne : p.coeff 0 ≠ 0 := by
    intro h0
    have : (minpoly ℚ q).coeff 0 = 0 := by rw [hpQ, Polynomial.coeff_map, h0, map_zero]
    exact minpoly.coeff_zero_ne_zero hqQ (ne_of_gt hq0) this
  have habs : (2 : ℝ) ≤ |((p.coeff 0 : ℤ) : ℝ)| := by
    have h1 : p.coeff 0 ≠ 1 := fun h => hU (h ▸ isUnit_one)
    have h2 : p.coeff 0 ≠ -1 := fun h => hU (h ▸ isUnit_one.neg)
    have : (2 : ℤ) ≤ |p.coeff 0| := by
      rcases le_or_gt 0 (p.coeff 0) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    exact_mod_cast this
  have hnormprod : (2 : ℝ) ≤ ‖pC.roots.prod‖ := by
    have : ‖pC.coeff 0‖ = ‖pC.roots.prod‖ := by
      rw [hprod, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [← this, hc0, Complex.norm_intCast]
    exact habs
  -- q is a root
  have hqroot : (q : ℂ) ∈ pC.roots := by
    rw [← hroots, Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hq, ?_⟩
    have : Polynomial.aeval (q : ℂ) p = algebraMap ℝ ℂ (Polynomial.aeval q p) :=
      Polynomial.aeval_algebraMap_apply ℂ q p
    rw [this, minpoly.aeval, map_zero]
  rw [hroots] at hz
  by_cases hzq : z = (q : ℂ)
  · subst hzq
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · have hz' : z ∈ pC.roots.erase (q : ℂ) := (Multiset.mem_erase_of_ne hzq).mpr hz
    have hdecomp : pC.roots = (q : ℂ) ::ₘ z ::ₘ ((pC.roots.erase (q : ℂ)).erase z) := by
      rw [Multiset.cons_erase hz', Multiset.cons_erase hqroot]
    have hrest : ∀ w ∈ (pC.roots.erase (q : ℂ)).erase z, ‖w‖ < 1 := by
      intro w hw
      have hw1 : w ∈ pC.roots.erase (q : ℂ) := Multiset.mem_of_mem_erase hw
      have hwq : w ≠ (q : ℂ) := by
        intro h; subst h
        exact (Multiset.Nodup.notMem_erase hnd) hw1
      exact hP w (by rw [hroots]; exact Multiset.mem_of_mem_erase hw1) hwq
    have hle := prod_le_one_of_lt _ hrest
    rw [hdecomp, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0] at hnormprod
    have hzn := norm_nonneg z
    have hrn := norm_nonneg ((pC.roots.erase (q : ℂ)).erase z).prod
    have hqz : 2 ≤ q * ‖z‖ := le_trans hnormprod (by rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) hle)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem main_proof : ∀ (m : ℕ) (q : ℝ), 1 ≤ m → (m : ℝ) < q → q < m + 1 → IsIntegral ℤ q →
    (∀ z ∈ (minpoly ℤ q).aroots ℂ, z ≠ (q : ℂ) → ‖z‖ < 1) →
    ¬ IsUnit ((minpoly ℤ q).coeff 0) →
    ∀ z ∈ (minpoly ℤ q).aroots ℂ,
      2 / ((m : ℝ) + 1) ≤ ‖z‖ ∧
      (m = 1 → (Real.sqrt 5 - 1) / 2 ≤ ‖z‖) ∧
      (3 ≤ m → ((m : ℝ) + 1 - Real.sqrt ((m : ℝ) ^ 2 + 2 * m - 3)) / 2 ≤ ‖z‖) := by
  intro m q hm hmq hqm hq hP hU z hz
  have h := key m q hm hmq hqm hq hP hU z hz
  refine ⟨h, fun h1 => ?_, fun h3 => ?_⟩
  · subst h1
    have h5 : Real.sqrt 5 ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    norm_num at h
    linarith
  · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast h3
    set s := Real.sqrt ((m : ℝ) ^ 2 + 2 * m - 3) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = (m : ℝ) ^ 2 + 2 * m - 3 := Real.sq_sqrt (by nlinarith)
    have hsle : s ≤ m + 1 := by nlinarith
    have hpos : (0 : ℝ) < m + 1 := by linarith
    have : ((m : ℝ) + 1 - s) / 2 ≤ 2 / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) hpos]
      nlinarith
    linarith

end OMA.Proof_arxiv_2010_01511

open OMA.Proof_arxiv_2010_01511 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01511.main := main_proof
