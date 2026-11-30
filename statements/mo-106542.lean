import Mathlib

/-!
# Popular elements in cross-intersecting families

Source: https://mathoverflow.net/questions/106542
-- Credit: @max-otc

Claim (the asker's question, answered NO by Ilya Bogdanov): for every sequence of instances
`([n], T_n, S_n)` with `T_n, S_n` families of subsets of `[n]` such that
* every `T ∈ T_n` and `S ∈ S_n` intersect,
* all sets have size at most `t = t(n) = O(log n)`,
* the union of `T_n` is `[n]`, and likewise for `S_n`,
* `|T_n| + |S_n| ≤ poly(n)`,
* `T_n` and `S_n` are Sperner families (antichains under `⊆`),

there is an element `k ∈ [n]` that is `(1/o(t))`-popular in `T_n` or in `S_n`, i.e. occurs in at
least a `1/f(n)` fraction of the sets of `T_n` (or of `S_n`), where `f = o(t)`.

Conventions: `[n]` is `Fin n`; `t : ℕ → ℕ`; `t = O(log n)` is `Asymptotics.IsBigO` along
`Filter.atTop`; `poly(n)` is `n ^ C` for some natural `C`; `f = o(t)` is `Asymptotics.IsLittleO`
with `f n > 0` for all `n`; the popularity conclusion is required for all large `n`.
The optional extra assumption (for every `U` either some `T_i ⊆ U` or some `S_j ⊆ [n] \ U`)
is not assumed.
-/

namespace OMA.S_mo_106542

theorem main :
    ∀ (t : ℕ → ℕ) (T S : ∀ n : ℕ, Finset (Finset (Fin n))),
      Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (t n : ℝ)) (fun n : ℕ => Real.log (n : ℝ)) →
      (∀ n, ∀ A ∈ T n, ∀ B ∈ S n, (A ∩ B).Nonempty) →
      (∀ n, ∀ A ∈ T n, A.card ≤ t n) →
      (∀ n, ∀ B ∈ S n, B.card ≤ t n) →
      (∀ n, ∀ x : Fin n, ∃ A ∈ T n, x ∈ A) →
      (∀ n, ∀ x : Fin n, ∃ B ∈ S n, x ∈ B) →
      (∃ C : ℕ, ∀ n, (T n).card + (S n).card ≤ n ^ C) →
      (∀ n, IsAntichain (· ⊆ ·) ((T n : Finset (Finset (Fin n))) : Set (Finset (Fin n)))) →
      (∀ n, IsAntichain (· ⊆ ·) ((S n : Finset (Finset (Fin n))) : Set (Finset (Fin n)))) →
      ∃ f : ℕ → ℝ, (∀ n, 0 < f n) ∧
        Asymptotics.IsLittleO Filter.atTop f (fun n : ℕ => (t n : ℝ)) ∧
        ∀ᶠ n in Filter.atTop, ∃ k : Fin n,
          (1 / f n) * ((T n).card : ℝ) ≤ (((T n).filter (fun A => k ∈ A)).card : ℝ) ∨
          (1 / f n) * ((S n).card : ℝ) ≤ (((S n).filter (fun B => k ∈ B)).card : ℝ) := by
  sorry

end OMA.S_mo_106542
