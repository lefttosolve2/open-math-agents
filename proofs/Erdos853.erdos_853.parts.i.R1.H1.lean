import OMAReductions.R_Erdos853_erdos_853_parts_i_R1

/- An exact proof of the conditional reduction step for Erdos 853.
   If each positive even integer occurs once as a consecutive prime gap,
   the least missing positive even gap in the observed prefix tends to infinity.
   The prime-gap existence hypothesis and the parent conjecture remain open. -/

namespace Erdos853Certificate

/-- Consecutive primes occur at consecutive indices of `Nat.nth Nat.Prime`. -/
lemma gap_occurs {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q)
    (hgap : ∀ m : ℕ, p < m → m < q → ¬m.Prime) :
    ∃ n : ℕ, primeGap n = q - p := by
  have hcount_aux (m : ℕ) : p < m → m ≤ q →
      Nat.count Nat.Prime m = Nat.count Nat.Prime p + 1 := by
    induction m with
    | zero =>
        intro hpm hmq
        omega
    | succ m ih =>
        intro hpm hmq
        by_cases hmp : m = p
        · subst m
          simpa only [Nat.count_succ, hp, if_true]
        · have hpm' : p < m := by omega
          have hmnp : ¬m.Prime := hgap m hpm' (by omega)
          rw [Nat.count_succ, if_neg hmnp, Nat.add_zero]
          exact ih hpm' (by omega)
  have hcount : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 :=
    hcount_aux q hpq le_rfl
  have hnq : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
    rw [← hcount]
    exact Nat.nth_count hq
  refine ⟨Nat.count Nat.Prime p, ?_⟩
  change Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) -
    Nat.nth Nat.Prime (Nat.count Nat.Prime p) = q - p
  rw [hnq, Nat.nth_count hp]

end Erdos853Certificate

namespace Erdos853Certificate

open Filter

lemma missing_even_nonempty (g : ℕ → ℕ) (x : ℕ) :
    {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ (∃ n ≤ x, g n = t)}.Nonempty := by
  let M := (Finset.range (x + 1)).sup g
  refine ⟨2 * (M + 1), by omega, by omega, ?_⟩
  rintro ⟨n, hn, he⟩
  have hle : g n ≤ M :=
    Finset.le_sup (Finset.mem_range.mpr (by omega : n < x + 1))
  omega

lemma least_missing_even_tendsto (g : ℕ → ℕ)
    (occurs : ∀ t : ℕ, 0 < t → t % 2 = 0 → ∃ n : ℕ, g n = t) :
    Tendsto (fun x : ℕ =>
      sInf {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ (∃ n ≤ x, g n = t)}) atTop atTop := by
  classical
  have witnesses : ∀ t : ℕ, ∃ n : ℕ, 0 < t → t % 2 = 0 → g n = t := by
    intro t
    by_cases ht : 0 < t ∧ t % 2 = 0
    · obtain ⟨n, hn⟩ := occurs t ht.1 ht.2
      exact ⟨n, fun _ _ => hn⟩
    · refine ⟨0, ?_⟩
      intro hp he
      exact (ht ⟨hp, he⟩).elim
  choose f hf using witnesses
  apply tendsto_atTop_atTop.mpr
  intro b
  let X := (Finset.range b).sup f
  refine ⟨X, ?_⟩
  intro x hx
  let m := sInf {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ (∃ n ≤ x, g n = t)}
  change b ≤ m
  by_contra! hm
  have hmprop : 0 < m ∧ m % 2 = 0 ∧ ¬ (∃ n ≤ x, g n = m) :=
    Nat.sInf_mem (missing_even_nonempty g x)
  have hbound : f m ≤ X := Finset.le_sup (Finset.mem_range.mpr hm)
  exact hmprop.2.2 ⟨f m, hbound.trans hx, hf m hmprop.1 hmprop.2.1⟩

end Erdos853Certificate

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R1.H1 := by
  intro h
  change Filter.Tendsto (fun x : ℕ =>
    sInf {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ (∃ n ≤ x, primeGap n = t)})
    Filter.atTop Filter.atTop
  apply Erdos853Certificate.least_missing_even_tendsto primeGap
  intro t ht heven
  have hk : 1 ≤ t / 2 := by omega
  obtain ⟨p, hp, hq, hgap⟩ := h (t / 2) hk
  obtain ⟨n, hn⟩ := Erdos853Certificate.gap_occurs hp hq
    (show p < p + 2 * (t / 2) by omega) hgap
  refine ⟨n, ?_⟩
  rw [hn]
  omega
