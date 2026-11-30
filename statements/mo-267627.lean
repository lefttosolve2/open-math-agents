import Mathlib

/-!
# Perfect-matching thresholds in random subgraphs of regular bipartite graphs

Source: https://mathoverflow.net/questions/267627
Credit: @romechenko

The dense-host threshold and the counterexample family follow from Glebov,
Luria and Simkin, https://arxiv.org/abs/1805.06944, Theorem 1.1,
Corollary 1.2 and Proposition 1.3. Here n counts the vertices in each part.
-/

namespace OMA.S_mo_267627

open Filter

abbrev Edge (n : ℕ) := Fin n × Fin n

def IsRegular {n : ℕ} (H : Finset (Edge n)) (k : ℕ) : Prop :=
  (∀ u : Fin n, (H.filter fun e => e.1 = u).card = k) ∧
  (∀ v : Fin n, (H.filter fun e => e.2 = v).card = k)

def HasPerfectMatching {n : ℕ} (E : Finset (Edge n)) : Prop :=
  ∃ f : Fin n ≃ Fin n, ∀ u, (u, f u) ∈ E

def HasNoIsolatedVertex {n : ℕ} (E : Finset (Edge n)) : Prop :=
  (∀ u : Fin n, ∃ v : Fin n, (u, v) ∈ E) ∧
  (∀ v : Fin n, ∃ u : Fin n, (u, v) ∈ E)

/-- The probability of an event when each edge of H is retained independently
with probability p. The two parts are kept fixed. -/
noncomputable def retentionProbability {n : ℕ} (H : Finset (Edge n)) (p : ℝ)
    (event : Finset (Edge n) → Prop) : ℝ := by
  classical
  exact ∑ E ∈ H.powerset,
    if event E then p ^ E.card * (1 - p) ^ (H.card - E.card) else 0

/-- In the dense range the sharp threshold is log(n)/k. In general the
absence of isolated vertices can precede a perfect matching, even for
some hosts with degree of order at least n/(log(n) log(log(n))). -/
theorem main :
    (∀ (k : ℕ → ℕ) (H : (n : ℕ) → Finset (Edge n)) (p : ℕ → ℝ),
      (∀ n, IsRegular (H n) (k n)) →
      (∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1) →
      Tendsto (fun n : ℕ =>
        (k n : ℝ) * (Real.log n) ^ (1 / 3 : ℝ) / (n : ℝ)) atTop atTop →
      (Tendsto (fun n : ℕ => Real.log n - (k n : ℝ) * p n) atTop atTop →
        Tendsto (fun n => retentionProbability (H n) (p n) HasPerfectMatching)
          atTop (nhds 0)) ∧
      (Tendsto (fun n : ℕ => (k n : ℝ) * p n - Real.log n) atTop atTop →
        Tendsto (fun n => retentionProbability (H n) (p n) HasPerfectMatching)
          atTop (nhds 1)) ∧
      Tendsto (fun n => retentionProbability (H n) (p n)
        (fun E => HasNoIsolatedVertex E ∧ ¬ HasPerfectMatching E)) atTop (nhds 0)) ∧
    (∃ (N k : ℕ → ℕ) (H : (i : ℕ) → Finset (Edge (N i))) (c : ℝ),
      StrictMono N ∧ 0 < c ∧ (∀ i, IsRegular (H i) (k i)) ∧
      (∀ᶠ i in atTop,
        c * (N i : ℝ) / (Real.log (N i) * Real.log (Real.log (N i))) ≤ (k i : ℝ)) ∧
      Tendsto (fun i =>
        retentionProbability (H i) (2 * Real.log (N i) / (k i : ℝ))
          (fun E => HasNoIsolatedVertex E ∧ ¬ HasPerfectMatching E)) atTop (nhds 1)) := by
  sorry

end OMA.S_mo_267627
