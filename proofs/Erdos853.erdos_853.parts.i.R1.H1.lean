import OMAReductions.R_Erdos853_erdos_853_parts_i_R1

-- Credit: @Oceanswave
/-! Consecutive-prime gap realization (`Nat.nth Nat.Prime` indexing) and `sInf` bridge
(`Erdos853.erdos_853.parts.i.R1.H1`). -/

open Filter
open scoped Classical

private lemma exists_primeGap_eq {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hpd : (p + d).Prime)
    (hnone : ∀ m : ℕ, p < m → m < p + d → ¬ m.Prime) :
    ∃ n : ℕ, primeGap n = d := by
  let n := Nat.count Nat.Prime p
  have hnth_n : Nat.nth Nat.Prime n = p := Nat.nth_count hp
  have hlt : p < Nat.nth Nat.Prime (n + 1) := by
    rw [← hnth_n]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  have hprime_next : (Nat.nth Nat.Prime (n + 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + 1)
  have hge : p + d ≤ Nat.nth Nat.Prime (n + 1) := by
    by_contra hlt'
    exact hnone (Nat.nth Nat.Prime (n + 1)) hlt (by omega) hprime_next
  have hle : Nat.nth Nat.Prime (n + 1) ≤ p + d := by
    have hsucc : Nat.count Nat.Prime (p + 1) = n + 1 := by
      rw [Nat.count_succ, if_pos hp]
    have hle_cnt : n + 1 ≤ Nat.count Nat.Prime (p + d) := by
      rw [← hsucc]
      exact Nat.count_monotone Nat.Prime (by omega)
    have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle_cnt
    rwa [Nat.nth_count hpd] at hmono
  refine ⟨n, ?_⟩
  unfold primeGap
  rw [hnth_n]
  omega

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R1.H1 := by
  intro h2
  rw [tendsto_atTop_atTop]
  intro M
  have hex : ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, primeGap n = 2 * k := by
    intro k hk
    obtain ⟨p, hp, hpk, hnone⟩ := h2 k hk
    exact exists_primeGap_eq hp (by omega) hpk hnone
  let witness : ℕ → ℕ := fun k =>
    if hk : 1 ≤ k then Classical.choose (hex k hk) else 0
  let X := (Finset.Icc 1 M).sup witness
  refine ⟨X, fun x hx => ?_⟩
  unfold Erdos853.r
  have hne : { t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ (∃ n ≤ x, primeGap n = t) }.Nonempty := by
    let T := 2 * (1 + (Finset.range (x + 1)).sup primeGap)
    refine ⟨T, by dsimp [T]; omega, by dsimp [T]; omega, ?_⟩
    rintro ⟨n, hnx, hgap⟩
    have hle : primeGap n ≤ (Finset.range (x + 1)).sup primeGap :=
      Finset.le_sup (f := primeGap) (Finset.mem_range.mpr (by omega))
    dsimp [T] at hgap
    omega
  refine le_csInf hne ?_
  rintro t ⟨ht_pos, ht_even, ht_none⟩
  by_contra hlt
  have ht_le : t ≤ 2 * M := by omega
  let k := t / 2
  have hk1 : 1 ≤ k := by omega
  have hkM : k ≤ M := by omega
  have h2k : 2 * k = t := by omega
  have hwk_gap : primeGap (witness k) = 2 * k := by
    dsimp only [witness]
    rw [dif_pos hk1]
    exact Classical.choose_spec (hex k hk1)
  have hwk_le : witness k ≤ x :=
    (Finset.le_sup (f := witness) (Finset.mem_Icc.mpr ⟨hk1, hkM⟩)).trans hx
  exact ht_none ⟨witness k, hwk_le, hwk_gap.trans h2k⟩
