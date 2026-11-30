import OMAStatements.S_arxiv_2611_01892
import Mathlib

/-!
arxiv-2611.01892: annihilating operators for Erlang-convolution families
(arXiv 2611.01892, Section 3, Lemma 3: `N_k J_k = φ`, `N_k' I_k = φ`).

Both identities are the case `c = θ` and `c = -θ` of one statement: if
`F k = F (k+1) + c D (F (k+1))` for all `k`, then `(1 + c D)^k (F k) = F 0`, i.e.
`∑_{n ≤ k} C(k,n) c^n D^n (F k) = F 0`. Induction on `k`: applying `D^n` to the relation gives
`D^n (F k) = D^n (F (k+1)) + c D^(n+1) (F (k+1))`; substituting into the identity for `k`,
shifting the index in the second sum and recombining with Pascal's rule gives the identity
for `k + 1`.

AI-assisted (Claude). Credit @timlantin.
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_01892.main := by
  -- Pascal recombination
  have key : ∀ (c : ℝ) (a : ℕ → ℝ) (k : ℕ),
      ∑ n ∈ range (k + 1 + 1), ((k + 1).choose n : ℝ) * c ^ n * a n
        = ∑ n ∈ range (k + 1), (k.choose n : ℝ) * c ^ n * (a n + c * a (n + 1)) := by
    intro c a k
    rw [Finset.sum_range_succ' _ (k + 1)]
    have e1 : ∑ n ∈ range (k + 1), (k.choose n : ℝ) * c ^ n * (a n + c * a (n + 1))
        = ∑ n ∈ range (k + 1), (k.choose n : ℝ) * c ^ n * a n
          + ∑ n ∈ range (k + 1), (k.choose n : ℝ) * c ^ (n + 1) * a (n + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      ring
    have e2 : ∑ n ∈ range (k + 1), (k.choose n : ℝ) * c ^ n * a n
        = ∑ n ∈ range (k + 1), (k.choose (n + 1) : ℝ) * c ^ (n + 1) * a (n + 1) + a 0 := by
      rw [Finset.sum_range_succ' _ k, Finset.sum_range_succ _ k]
      simp
    have e3 : ∑ n ∈ range (k + 1), ((k + 1).choose (n + 1) : ℝ) * c ^ (n + 1) * a (n + 1)
        = ∑ n ∈ range (k + 1), (k.choose n : ℝ) * c ^ (n + 1) * a (n + 1)
          + ∑ n ∈ range (k + 1), (k.choose (n + 1) : ℝ) * c ^ (n + 1) * a (n + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    rw [e1, e2, e3]
    simp
    ring
  -- the general statement
  have gen : ∀ (c : ℝ) (F : ℕ → ℝ → ℝ),
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F k)) →
      (∀ k u, c * deriv (F (k + 1)) u = F k u - F (k + 1) u) →
      ∀ k u, ∑ n ∈ range (k + 1), (k.choose n : ℝ) * c ^ n * iteratedDeriv n (F k) u = F 0 u := by
    intro c F hF h k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      have hd : ∀ m, Differentiable ℝ (iteratedDeriv m (F (k + 1))) := by
        intro m
        rw [iteratedDeriv_eq_iterate]
        exact ((hF (k + 1)).iterate_deriv m).differentiable (by simp)
      have hn : ∀ n u, iteratedDeriv n (F k) u
          = iteratedDeriv n (F (k + 1)) u + c * iteratedDeriv (n + 1) (F (k + 1)) u := by
        intro n
        induction n with
        | zero =>
          intro u
          simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one]
          linarith [h k u]
        | succ n ihn =>
          intro u
          have hfun : iteratedDeriv n (F k) = fun u => iteratedDeriv n (F (k + 1)) u
              + c * iteratedDeriv (n + 1) (F (k + 1)) u := funext ihn
          calc iteratedDeriv (n + 1) (F k) u = deriv (iteratedDeriv n (F k)) u := by
                rw [iteratedDeriv_succ]
            _ = deriv (fun u => iteratedDeriv n (F (k + 1)) u
                  + c * iteratedDeriv (n + 1) (F (k + 1)) u) u := by rw [hfun]
            _ = deriv (iteratedDeriv n (F (k + 1))) u
                  + c * deriv (iteratedDeriv (n + 1) (F (k + 1))) u :=
                ((hd n u).hasDerivAt.add (((hd (n + 1) u).hasDerivAt).const_mul c)).deriv
            _ = iteratedDeriv (n + 1) (F (k + 1)) u
                  + c * iteratedDeriv (n + 1 + 1) (F (k + 1)) u := by
                rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
      calc ∑ n ∈ range (k + 1 + 1), ((k + 1).choose n : ℝ) * c ^ n
              * iteratedDeriv n (F (k + 1)) u
          = ∑ n ∈ range (k + 1), (k.choose n : ℝ) * c ^ n
              * (iteratedDeriv n (F (k + 1)) u + c * iteratedDeriv (n + 1) (F (k + 1)) u) :=
            key c (fun n => iteratedDeriv n (F (k + 1)) u) k
        _ = ∑ n ∈ range (k + 1), (k.choose n : ℝ) * c ^ n * iteratedDeriv n (F k) u :=
            Finset.sum_congr rfl (fun n _ => by rw [hn n u])
        _ = F 0 u := ih u
  intro θ _ J I hJ hI hJ' hI' k u
  refine ⟨gen θ J hJ hJ' k u, ?_⟩
  have h2 := gen (-θ) I hI (fun k u => by have := hI' k u; linarith) k u
  rw [← h2]
  apply Finset.sum_congr rfl
  intro n _
  rw [neg_pow θ n]
  ring
