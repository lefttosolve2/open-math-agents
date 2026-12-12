import OMAReductions.R_Erdos853_erdos_853_parts_ii_R2
import Mathlib

/-!
# Erdős 853(ii) via binomial moments on arithmetic progressions of gaps

Credit: @billylubanski. The finite-prefix argument for the least missing
gap follows @Pixelstorm44's R1 and the R3 proof on the LTS wiki.
Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos853.erdos_853.parts.ii.R3.lean
License: Apache-2.0.

For fixed a,b, condition on prime index pairs at displacement 2(am+b)
among the first 2^m+1 primes. The random variable is the number j−i−1
of intervening primes. The Poisson moment hypothesis is open. Its
heuristic mean is 2a/log 2, but any fixed finite mean suffices.

Only these individual progressions are needed. A quotient and remainder
argument covers growing gaps, and a=0 covers the finitely many small
exceptions. No uniformity in the slope, offset or moment order is assumed.
-/

namespace OMA.R_Erdos853_erdos_853_parts_ii_R2_H2_R1

open Filter Finset Topology

/-- Arithmetic input. The moment of order zero also requires eventual
nonemptiness, since Lean interprets the empty quotient as zero. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a+b → ∃ μ : ℝ, 0 ≤ μ ∧ ∀ k : ℕ,
    Tendsto (fun m : ℕ =>
      let s := ((range (2^m+1)) ×ˢ (range (2^m+1))).filter fun z =>
        z.1 < z.2 ∧ Nat.nth Nat.Prime z.2 - Nat.nth Nat.Prime z.1 = 2*(a*m+b)
      (∑ z ∈ s, ((z.2-z.1-1).choose k : ℝ)) / s.card)
      atTop (𝓝 (μ^k / k.factorial))

/-- A finite Bonferroni truncation detects a zero from the moment limits. -/
def H2 : Prop :=
  ∀ (s : ℕ → Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (μ : ℝ), 0 ≤ μ →
    (∀ k : ℕ, Tendsto (fun m => (∑ z ∈ s m, ((f z).choose k : ℝ)) / (s m).card)
      atTop (𝓝 (μ^k / k.factorial))) →
    ∀ᶠ m in atTop, ∃ z ∈ s m, f z = 0

private theorem least_missing (n : ℕ) :
    0 < Erdos853.r n ∧ Erdos853.r n % 2 = 0 ∧ ¬ ∃ i ≤ n, primeGap i = Erdos853.r n := by
  apply Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ d % 2 = 0 ∧ ¬ ∃ i ≤ n, primeGap i = d})
  let t := (range (n+1)).sup primeGap
  refine ⟨2*t+2, by omega, by omega, ?_⟩
  rintro ⟨i, hi, he⟩
  have : primeGap i ≤ t := le_sup (f := primeGap) (mem_range.mpr (by omega : i < n+1))
  omega

theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_ii_R2.H2 := by
  intro arithmetic sieve K
  have rays (a b : ℕ) (hab : 0 < a+b) :
      ∀ᶠ m : ℕ in atTop, ∃ i ≤ 2^m, primeGap i = 2*(a*m+b) := by
    obtain ⟨μ,hμ,h⟩ := arithmetic a b hab
    let pairs (m : ℕ) := ((range (2^m+1)) ×ˢ (range (2^m+1))).filter fun z =>
      z.1 < z.2 ∧ Nat.nth Nat.Prime z.2 - Nat.nth Nat.Prime z.1 = 2*(a*m+b)
    filter_upwards [sieve pairs (fun z => z.2-z.1-1) μ hμ h] with m hm
    obtain ⟨⟨i,j⟩,hm,hzero⟩ := hm
    simp only [pairs, mem_filter, mem_product, mem_range] at hm
    change j-i-1 = 0 at hzero
    obtain ⟨⟨hi,_⟩,hij,he⟩ := hm
    have hj : j = i+1 := by omega
    subst j
    exact ⟨i, by omega, he⟩
  by_cases hK : K = 0
  · subst K
    exact ⟨0,fun n _ => by rw [pow_zero]; exact Nat.one_le_pow _ _ (by decide)⟩
  have big : ∀ᶠ m : ℕ in atTop, ∀ b ∈ range K,
      ∃ i ≤ 2^m, primeGap i = 2*(K*m+b) :=
    (eventually_all_finset _).mpr (fun b _ => rays K b (by omega))
  obtain ⟨M,hM⟩ := eventually_atTop.mp big
  have small : ∀ᶠ m : ℕ in atTop, ∀ b ∈ range (K*M), 0 < b →
      ∃ i ≤ 2^m, primeGap i = 2*b := by
    apply (eventually_all_finset _).mpr
    intro b _
    by_cases hb : 0 < b
    · simpa [hb] using rays 0 b (by omega)
    · simp [hb]
  obtain ⟨L,hL⟩ := eventually_atTop.mp small
  refine ⟨2^L,?_⟩
  intro n hn
  by_contra! hbad
  obtain ⟨hr,hr2,hmiss⟩ := least_missing n
  let t := Erdos853.r n / 2
  have ht : Erdos853.r n = 2*t := by dsimp [t]; omega
  apply hmiss
  by_cases hsmall : t < K*M
  · obtain ⟨i,hi,he⟩ := hL L le_rfl t (mem_range.mpr hsmall) (by omega)
    exact ⟨i,hi.trans hn,he.trans ht.symm⟩
  let m := t/K
  have hm : M ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr
    (by rw [mul_comm]; exact le_of_not_gt hsmall)
  have hdiv : K*m + t%K = t := Nat.div_add_mod t K
  have hmn : 2^m ≤ n := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h.le K
    rw [← pow_mul] at hp
    have hmk : m*K ≤ Erdos853.r n := by rw [mul_comm]; omega
    exact hbad.not_ge <| hp.trans (Nat.pow_le_pow_right (by decide) hmk)
  obtain ⟨i,hi,he⟩ := hM m hm (t%K) (mem_range.mpr (Nat.mod_lt t (by omega)))
  exact ⟨i,hi.trans hmn,by rw [he,hdiv,ht]⟩

end OMA.R_Erdos853_erdos_853_parts_ii_R2_H2_R1
