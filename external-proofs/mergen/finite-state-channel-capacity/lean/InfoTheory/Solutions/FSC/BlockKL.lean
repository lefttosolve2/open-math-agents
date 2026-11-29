import InfoTheory.Solutions.FSC.Entropy

/-!
# Accumulating a conditional KL loss over consecutive blocks

All divergences are in bits. The prefix distribution may be arbitrary and may have
zero-mass words. A lower bound on the conditional divergence is only needed after
prefixes with positive probability.
-/

namespace InfoTheory.Solutions.FSC

open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Relabeling the two pmfs by the same bijection preserves their divergence. -/
theorem klDivergence_reindex (e : A ≃ B) (P Q : ProbDist A) (P' Q' : ProbDist B)
    (hp : ∀ a, P'.pmf (e a) = P.pmf a) (hq : ∀ a, Q'.pmf (e a) = Q.pmf a) :
    klDivergence P Q = klDivergence P' Q' := by
  unfold klDivergence
  exact Fintype.sum_equiv e _ _ fun a => by rw [hp, hq]

/-- On concatenated words the KL chain rule splits off the last block. -/
theorem klDivergence_append {n L : ℕ}
    (P Q : ProbDist (Fin n → A))
    (K J : (Fin n → A) → ProbDist (Fin L → A))
    (P' Q' : ProbDist (Fin (n + L) → A))
    (hp : ∀ a b, P'.pmf (Fin.append a b) = P.pmf a * (K a).pmf b)
    (hq : ∀ a b, Q'.pmf (Fin.append a b) = Q.pmf a * (J a).pmf b)
    (hac : AbsCont P Q)
    (hrows : ∀ a, P.pmf a ≠ 0 → AbsCont (K a) (J a)) :
    klDivergence P' Q' =
      klDivergence P Q + ∑ a, P.pmf a * klDivergence (K a) (J a) := by
  have h := klDivergence_reindex (Fin.appendEquiv n L)
    (jointLaw P K) (jointLaw Q J) P' Q' (fun ab => hp ab.1 ab.2) (fun ab => hq ab.1 ab.2)
  exact h.symm.trans (klDivergence_jointLaw P Q K J hac hrows)

/-- A loss of `δ` after each positive-mass prefix contributes at least `δ` in
the unconditional divergence of the enlarged block. -/
theorem klDivergence_append_ge {n L : ℕ} {δ : ℝ}
    (P Q : ProbDist (Fin n → A))
    (K J : (Fin n → A) → ProbDist (Fin L → A))
    (P' Q' : ProbDist (Fin (n + L) → A))
    (hp : ∀ a b, P'.pmf (Fin.append a b) = P.pmf a * (K a).pmf b)
    (hq : ∀ a b, Q'.pmf (Fin.append a b) = Q.pmf a * (J a).pmf b)
    (hQ : ∀ a, 0 < Q.pmf a)
    (hQ' : ∀ v, 0 < Q'.pmf v)
    (hgap : ∀ a, 0 < P.pmf a → δ ≤ klDivergence (K a) (J a)) :
    klDivergence P Q + δ ≤ klDivergence P' Q' := by
  have hac : AbsCont P Q := fun a ha => False.elim ((hQ a).ne' ha)
  have hrow : ∀ a, P.pmf a ≠ 0 → AbsCont (K a) (J a) := by
    intro a _ b hb
    have hpos := hQ' (Fin.append a b)
    rw [hq, hb, mul_zero] at hpos
    exact (lt_irrefl _ hpos).elim
  rw [klDivergence_append P Q K J P' Q' hp hq hac hrow]
  refine add_le_add le_rfl ?_
  calc
    δ = ∑ a, P.pmf a * δ := by rw [← Finset.sum_mul, P.sum_one, one_mul]
    _ ≤ ∑ a, P.pmf a * klDivergence (K a) (J a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rcases (P.nonneg a).eq_or_lt with ha | ha
      · rw [← ha, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hgap a ha) ha.le

/-- Lower bound along blocklengths `M+j*L`, for a process specified only from
an arbitrary initial window of length `M`. The reference law has full support. -/
theorem klDivergence_blocks_ge (M L : ℕ) (δ : ℝ)
    (P : (n : ℕ) → M ≤ n → ProbDist (Fin n → A))
    (Q : (n : ℕ) → ProbDist (Fin n → A))
    (hQ : ∀ n a, 0 < (Q n).pmf a)
    (hstep : ∀ n (hn : M ≤ n), ∃ K J : (Fin n → A) → ProbDist (Fin L → A),
      (∀ a b, (P (n + L) (by omega)).pmf (Fin.append a b) = (P n hn).pmf a * (K a).pmf b) ∧
      (∀ a b, (Q (n + L)).pmf (Fin.append a b) = (Q n).pmf a * (J a).pmf b) ∧
      ∀ a, 0 < (P n hn).pmf a → δ ≤ klDivergence (K a) (J a)) :
    ∀ j : ℕ, (j : ℝ) * δ ≤ klDivergence (P (M + j * L) (by omega)) (Q (M + j * L)) := by
  let cost (n : ℕ) : ℝ := if hn : M ≤ n then klDivergence (P n hn) (Q n) else 0
  have hcost (n : ℕ) (hn : M ≤ n) : cost n = klDivergence (P n hn) (Q n) := dite_eq_left hn
  intro j
  rw [← hcost _ (by omega)]
  induction j with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero, Nat.cast_zero, zero_mul, hcost M le_rfl]
    exact Bridge.klDivergence_nonneg (P M (by omega)) (Q M)
      (fun a ha => False.elim ((hQ M a).ne' ha))
  | succ j ih =>
    let n := M + j * L
    have hn : M ≤ n := by dsimp [n]; omega
    obtain ⟨K, J, hp, hq, hgap⟩ := hstep n hn
    have h := klDivergence_append_ge (P n hn) (Q n) K J (P (n + L) (by omega))
      (Q (n + L)) hp hq (hQ n) (hQ _) hgap
    rw [← hcost n hn, ← hcost (n + L) (by omega)] at h
    simpa only [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul, n] using
      (add_le_add ih (le_refl δ)).trans h

/-- A finite hidden generator produces a mixture of rows after each prefix. The
incoming hidden-state distribution may depend arbitrarily on that prefix. -/
theorem klDivergence_mixture_blocks_ge {S : Type*} [Fintype S] (M L : ℕ) (δ : ℝ)
    (P : (n : ℕ) → M ≤ n → ProbDist (Fin n → A))
    (Q : (n : ℕ) → ProbDist (Fin n → A))
    (row : S → ProbDist (Fin L → A))
    (J : (n : ℕ) → (Fin n → A) → ProbDist (Fin L → A))
    (hQ : ∀ n a, 0 < (Q n).pmf a)
    (hPappend : ∀ n (hn : M ≤ n) a, ∃ ρ : ProbDist S, ∀ b,
      (P (n + L) (by omega)).pmf (Fin.append a b) =
        (P n hn).pmf a * ∑ s, ρ.pmf s * (row s).pmf b)
    (hQappend : ∀ n a b, (Q (n + L)).pmf (Fin.append a b) = (Q n).pmf a * (J n a).pmf b)
    (hgap : ∀ n a (ρ : ProbDist S) (D : ProbDist (Fin L → A)),
      (∀ b, D.pmf b = ∑ s, ρ.pmf s * (row s).pmf b) → δ ≤ klDivergence D (J n a)) :
    ∀ j : ℕ, (j : ℝ) * δ ≤ klDivergence (P (M + j * L) (by omega)) (Q (M + j * L)) := by
  refine klDivergence_blocks_ge M L δ P Q hQ ?_
  intro n hn
  choose ρ hρ using hPappend n hn
  let K (a : Fin n → A) := (jointLaw (ρ a) row).snd
  exact ⟨K, J n, hρ, hQappend n, fun a _ => hgap n a (ρ a) (K a) (fun _ => rfl)⟩

end InfoTheory.Solutions.FSC
