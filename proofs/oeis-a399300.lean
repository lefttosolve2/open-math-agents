import OMAStatements.S_oeis_a399300

namespace OMA.A399300Proof

open OMA.S_oeis_a399300

private lemma missing_of_card_lt (S : Finset ℕ) {p : ℕ}
    (hcard : S.card < p) :
    ∃ a < p, ∀ s ∈ S, s % p ≠ a := by
  classical
  by_contra! h
  have hsub : Finset.range p ⊆ S.image (fun s => s % p) := by
    intro a ha
    obtain ⟨s, hs, hsa⟩ := h a (Finset.mem_range.mp ha)
    exact Finset.mem_image.mpr ⟨s, hs, hsa⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_range] at hle
  exact (not_le_of_gt hcard) hle

private lemma exists_permitted {n : ℕ} (hn : 0 < n) : ∃ Q, Permitted n Q := by
  classical
  let M := (max 2 n).factorial
  have hM : M ≠ 0 := (Nat.factorial_pos _).ne'
  obtain ⟨S, hS, hScard⟩ := (Nat.infinite_setOfPred_prime_modEq_one hM).exists_subset_card_eq n
  have hne : S.Nonempty := Finset.card_pos.mp (hScard ▸ hn)
  let Q := S.max' hne
  refine ⟨Q, S, hScard, Finset.max'_mem _ _, ?_, ?_⟩
  · intro q hq
    have hq' : q.Prime ∧ q ≡ 1 [MOD M] := hS hq
    have htwo : 2 ∣ M :=
      Nat.dvd_factorial (by decide) (le_max_left _ _)
    have hmod := hq'.2.of_dvd htwo
    have hne2 : q ≠ 2 := by
      intro he
      subst q
      exact (by decide : ¬ (2 ≡ 1 [MOD 2])) hmod
    exact ⟨hq'.1, hq'.1.odd_of_ne_two hne2, Finset.le_max' _ _ hq⟩
  · intro p hp
    by_cases hpn : p ≤ n
    · have hpM : p ∣ M :=
        Nat.dvd_factorial hp.pos (hpn.trans (le_max_right _ _))
      refine ⟨0, hp.pos, ?_⟩
      intro q hq
      have hq' : q.Prime ∧ q ≡ 1 [MOD M] := hS hq
      have hmod := hq'.2.of_dvd hpM
      change q % p = 1 % p at hmod
      rw [Nat.mod_eq_of_lt hp.one_lt] at hmod
      omega
    · exact missing_of_card_lt S (by omega)

private lemma exists_attaining (hl : PrimeTuples) {n Q : ℕ}
    (hQ : IsLeast {q | Permitted n q} Q) : ∃ N, Attains n Q N := by
  classical
  obtain ⟨S, hScard, hQS, hS, hAdm⟩ := hQ.1
  have hn : 0 < n := by
    rw [← hScard]
    exact Finset.card_pos.mpr ⟨Q, hQS⟩
  obtain ⟨N, hN, hprime⟩ := hl S hAdm (2 * Q + n + 2)
  have hNQ := hprime Q hQS
  have hEven : Even N := by
    obtain ⟨a, ha⟩ := (hS Q hQS).2.1
    obtain ⟨b, hb⟩ := hNQ.odd_of_ne_two (by omega)
    exact ⟨a + b + 1, by omega⟩
  let successful := (Finset.range (Q + 1)).filter (fun q => q.Prime ∧ (N - q).Prime)
  have hEq : successful = S := by
    ext q
    constructor
    · intro hq
      obtain ⟨hqR, hqPrime, hNq⟩ := Finset.mem_filter.mp hq
      have hqQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqR)
      by_contra hqS
      have hqLt : q < Q := lt_of_le_of_ne hqQ (fun he => hqS (he ▸ hQS))
      let T := insert q (S.erase Q)
      have hqErase : q ∉ S.erase Q := fun he => hqS (Finset.mem_erase.mp he).2
      have hTcard : T.card = n := by
        dsimp [T]
        rw [Finset.card_insert_of_notMem hqErase, Finset.card_erase_of_mem hQS, hScard]
        omega
      have hqOdd : Odd q := by
        apply hqPrime.odd_of_ne_two
        intro he
        obtain ⟨a, ha⟩ := hEven
        obtain ⟨b, hb⟩ := hNq.odd_of_ne_two (by omega)
        omega
      have hTprops : ∀ t ∈ T, t.Prime ∧ Odd t ∧ t < Q ∧ (N - t).Prime := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨hqPrime, hqOdd, hqLt, hNq⟩
        · obtain ⟨htQ, htS⟩ := Finset.mem_erase.mp ht
          obtain ⟨htPrime, htOdd, htLe⟩ := hS t htS
          exact ⟨htPrime, htOdd, lt_of_le_of_ne htLe htQ, hprime t htS⟩
      have hTadm : Admissible T := by
        intro p hp
        by_cases hpn : p ≤ n
        · refine ⟨N % p, Nat.mod_lt _ hp.pos, ?_⟩
          intro t ht hmod
          obtain ⟨_, _, htQ, hNt⟩ := hTprops t ht
          have hm : t ≡ N [MOD p] := hmod
          have hd : p ∣ N - t := (Nat.modEq_iff_dvd' (by omega)).mp hm
          rcases hNt.eq_one_or_self_of_dvd p hd with he | he
          · exact hp.ne_one he
          · omega
        · exact missing_of_card_lt T (by omega)
      have hne : T.Nonempty := ⟨q, Finset.mem_insert_self _ _⟩
      let q' := T.max' hne
      have hq'T : q' ∈ T := Finset.max'_mem _ _
      have hpermit : Permitted n q' :=
        ⟨T, hTcard, hq'T,
          fun t ht => ⟨(hTprops t ht).1, (hTprops t ht).2.1, Finset.le_max' _ _ ht⟩, hTadm⟩
      exact (not_le_of_gt (hTprops q' hq'T).2.2.1) (hQ.2 hpermit)
    · intro hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hS q hq).2.2), (hS q hq).1, hprime q hq⟩
  refine ⟨N, hEven, by omega, (hS Q hQS).1, hNQ, ?_⟩
  change successful.card = n
  rw [hEq, hScard]

private lemma least_nat {P : ℕ → Prop} (h : ∃ x, P x) :
    ∃ x, IsLeast {x | P x} x := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hP => Nat.find_min' h hP⟩

end OMA.A399300Proof

open OMA.S_oeis_a399300 OMA.A399300Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a399300.main := by
  intro hl n hn
  obtain ⟨Q, hQ⟩ := least_nat (exists_permitted hn)
  obtain ⟨N, hN⟩ := least_nat (exists_attaining hl hQ)
  exact ⟨Q, hQ, N, hN⟩
