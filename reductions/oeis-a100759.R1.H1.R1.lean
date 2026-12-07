import OMAReductions.R_oeis_a100759_R1

/-! A prime competes only with smaller unused primes. Once those have occurred,
its first eligible stage selects it. Eligibility is a finite divisibility and gcd test. -/
namespace OMA.R_oeis_a100759_R1_H1_R1
open OMA.S_oeis_a100759

/-- An absent prime has at most one eligible stage per previously unused smaller prime. -/
def H1 : Prop := ∀ p N L : ℕ, p.Prime → p ∉ seqList N → ∀ I : Finset ℕ,
  (∀ k ∈ I, L ≤ k ∧ k < N ∧ (cat (seqList k ++ [p])).minFac = Nat.nth Nat.Prime (seqList k).length) →
  I.card ≤ ((Finset.range p).filter Nat.Prime).card -
    ((seqList L).toFinset ∩ (Finset.range p).filter Nat.Prime).card

/-- Eventual arithmetic eligibility when all smaller primes are already used. -/
def H2 : Prop := ∀ p K : ℕ, p.Prime → p ∉ seqList K →
  (∀ r : ℕ, r.Prime → r < p → r ∈ seqList K) → ∃ k ≥ K,
    let q := Nat.nth Nat.Prime (seqList k).length
    let x := cat (seqList k ++ [p])
    q ∣ x ∧ x.Coprime (q-1).factorial

theorem main : H1 → H2 → OMA.R_oeis_a100759_R1.H1 := by
  intro count hit
  have monotone {r j k : ℕ} (hj : j ≤ k) (h : r ∈ seqList j) : r ∈ seqList k := by
    induction hj with
    | refl => exact h
    | step _ ih => exact List.mem_append_left _ ih
  have upto (p : ℕ) : ∃ N : ℕ, ∀ r : ℕ, r.Prime → r ≤ p → r ∈ seqList N := by
    induction p with
    | zero => exact ⟨0, fun r hr h => by have := hr.two_le; omega⟩
    | succ p ih =>
      obtain ⟨K,prev⟩ := ih
      by_cases prime : (p+1).Prime
      · by_cases mem : p+1 ∈ seqList K
        · exact ⟨K, fun r hr h => (lt_or_eq_of_le h).elim (fun lt => prev r hr (by omega)) (fun eq => eq ▸ mem)⟩
        obtain ⟨k,hK,dvd,cop⟩ := hit (p+1) K prime mem (fun r hr lt => prev r hr (by omega))
        let x := cat (seqList k ++ [p+1])
        let q := Nat.nth Nat.Prime (seqList k).length
        change q ∣ x at dvd
        change x.Coprime (q-1).factorial at cop
        have hq : q.Prime := Nat.prime_nth_prime _
        have hx : x ≠ 1 := fun eq => hq.not_dvd_one (eq ▸ dvd)
        have hp := Nat.minFac_prime hx
        have fac : x.minFac = q := by
          apply le_antisymm (Nat.minFac_le_of_dvd hq.two_le dvd)
          by_contra small
          exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd x) (hp.dvd_factorial.mpr (by omega))) cop
        have seen : p+1 ∈ seqList (k+1) := by
          by_contra absent
          have h := count (p+1) (k+1) K prime absent {k} (by simpa using And.intro hK (And.intro (Nat.lt_succ_self k) fac))
          have sub : (Finset.range (p+1)).filter Nat.Prime ⊆ (seqList K).toFinset := by
            intro r hr; obtain ⟨lt,pr⟩ := Finset.mem_filter.mp hr
            exact List.mem_toFinset.mpr (prev r pr (by have := Finset.mem_range.mp lt; omega))
          rw [Finset.inter_eq_right.mpr sub] at h; simp at h
        exact ⟨k+1, fun r hr h => (lt_or_eq_of_le h).elim (fun lt => monotone (by omega : K ≤ k+1) (prev r hr (by omega))) (fun eq => eq ▸ seen)⟩
      · refine ⟨K, fun r hr h => prev r hr ?_⟩
        by_contra! lt
        have eq : r=p+1 := by omega
        exact prime (eq ▸ hr)
  intro p hp; obtain ⟨N,h⟩ := upto p; exact ⟨N,h p hp le_rfl⟩
end OMA.R_oeis_a100759_R1_H1_R1
