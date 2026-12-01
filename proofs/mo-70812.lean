import OMAStatements.S_mo_70812
import Mathlib

/-!
Both sides are the sum over N^3 of a function supported on the summation range (finite inner
sums become infinite sums of terms that vanish off the range, and iterated sums in [0, infinity]
are sums over the product). The map (lambda, mu, n) -> (n, 2 mu + lambda - n, mu) is injective
on {n <= 2 mu + lambda}, its image contains the support of the left-hand function, and it carries
the right-hand terms to the left-hand terms.
-/

namespace OMA.Q70812

theorem tri (g : ℕ → ℕ → ℕ → ENNReal) :
    ∑' p : ℕ × ℕ × ℕ, g p.1 p.2.1 p.2.2 = ∑' a : ℕ, ∑' b : ℕ, ∑' c : ℕ, g a b c := by
  calc ∑' p : ℕ × ℕ × ℕ, g p.1 p.2.1 p.2.2
      = ∑' a : ℕ, ∑' bc : ℕ × ℕ, g a bc.1 bc.2 := ENNReal.tsum_prod (f := fun (a : ℕ) (bc : ℕ × ℕ) => g a bc.1 bc.2)
    _ = ∑' a : ℕ, ∑' b : ℕ, ∑' c : ℕ, g a b c := by
      congr 1
      ext a
      exact ENNReal.tsum_prod (f := fun b c => g a b c)

end OMA.Q70812

theorem OMA.solution : type_of% @OMA.S_mo_70812.main := by
  intro f
  let F : ℕ → ℕ → ℕ → ENNReal := fun n m μ =>
    if 2 * μ ≤ m + n then f n m μ (n + m - 2 * μ) else 0
  let G : ℕ → ℕ → ℕ → ENNReal := fun l μ n =>
    if n ≤ 2 * μ + l then f n (2 * μ + l - n) μ l else 0
  have hL : ∀ n m, ∑ μ ∈ Finset.range ((m + n) / 2 + 1), f n m μ (n + m - 2 * μ) =
      ∑' μ : ℕ, F n m μ := by
    intro n m
    rw [tsum_eq_sum (s := Finset.range ((m + n) / 2 + 1))]
    · apply Finset.sum_congr rfl
      intro μ hμ
      rw [Finset.mem_range] at hμ
      simp only [F]
      rw [if_pos (by omega)]
    · intro μ hμ
      rw [Finset.mem_range] at hμ
      simp only [F]
      rw [if_neg (by omega)]
  have hR : ∀ l μ, ∑ n ∈ Finset.range (2 * μ + l + 1), f n (2 * μ + l - n) μ l =
      ∑' n : ℕ, G l μ n := by
    intro l μ
    rw [tsum_eq_sum (s := Finset.range (2 * μ + l + 1))]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_range] at hn
      simp only [G]
      rw [if_pos (by omega)]
    · intro n hn
      rw [Finset.mem_range] at hn
      simp only [G]
      rw [if_neg (by omega)]
  simp_rw [hL, hR]
  rw [← OMA.Q70812.tri F, ← OMA.Q70812.tri G]
  let S : Set (ℕ × ℕ × ℕ) := {q | q.2.2 ≤ 2 * q.2.1 + q.1}
  let i : S → ℕ × ℕ × ℕ := fun q => (q.1.2.2, 2 * q.1.2.1 + q.1.1 - q.1.2.2, q.1.2.1)
  have hi : Function.Injective i := by
    rintro ⟨⟨l, μ, n⟩, hq⟩ ⟨⟨l', μ', n'⟩, hq'⟩ he
    simp only [S, Set.mem_ofPred_eq] at hq hq'
    simp only [i, Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    omega
  have hsupp : Function.support (fun p : ℕ × ℕ × ℕ => F p.1 p.2.1 p.2.2) ⊆ Set.range i := by
    rintro ⟨n, m, μ⟩ hp
    rw [Function.mem_support] at hp
    have h2 : 2 * μ ≤ m + n := by
      by_contra hc
      apply hp
      simp only [F]
      rw [if_neg hc]
    refine ⟨⟨(n + m - 2 * μ, μ, n), ?_⟩, ?_⟩
    · simp only [S, Set.mem_ofPred_eq]
      omega
    · show (n, 2 * μ + (n + m - 2 * μ) - n, μ) = (n, m, μ)
      rw [show 2 * μ + (n + m - 2 * μ) - n = m by omega]
  rw [← hi.tsum_eq hsupp]
  have hG : Function.support (fun q : ℕ × ℕ × ℕ => G q.1 q.2.1 q.2.2) ⊆ S := by
    rintro ⟨l, μ, n⟩ hq
    rw [Function.mem_support] at hq
    simp only [S, Set.mem_ofPred_eq]
    by_contra hc
    apply hq
    simp only [G]
    rw [if_neg hc]
  rw [← tsum_subtype_eq_of_support_subset hG]
  apply tsum_congr
  rintro ⟨⟨l, μ, n⟩, hq⟩
  simp only [S, Set.mem_ofPred_eq] at hq
  simp only [i, F, G]
  rw [if_pos (by omega), if_pos hq]
  congr 1
  omega
