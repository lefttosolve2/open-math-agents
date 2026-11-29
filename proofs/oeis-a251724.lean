import OMAStatements.S_oeis_a251724

namespace OMA.B5a251724

open OMA.S_oeis_a251724

lemma next_le (i q : ℕ) (hq : q.Prime) (h : primeAt i < q) : primeAt (i + 1) ≤ q := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have h' : i < Nat.count Nat.Prime q := by
    rw [← Nat.nth_lt_nth hinf, hc]
    exact h
  have : Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
    Nat.nth_monotone hinf h'
  rw [hc] at this
  exact this

lemma prime_nth (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime i

lemma lt_succ (i : ℕ) : primeAt i < primeAt (i + 1) := Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)

lemma step (i : ℕ) (h : ∃ r : ℕ, r.Prime ∧ primeAt i ^ 2 < r ∧ r < primeAt (i + 1) ^ 2) :
    ((Finset.Icc (primeAt i) ((primeAt i) ^ 2)).filter Nat.Prime).card ≤
      ((Finset.Icc (primeAt (i + 1)) ((primeAt (i + 1)) ^ 2)).filter Nat.Prime).card := by
  obtain ⟨r, hr, h1, h2⟩ := h
  have hp := prime_nth i
  have hlt := lt_succ i
  set p := primeAt i
  set p' := primeAt (i + 1)
  have hpp : p ≤ p ^ 2 := by nlinarith [hp.pos]
  have hsq : p ^ 2 ≤ p' ^ 2 := Nat.pow_le_pow_left hlt.le 2
  have hrp : p' ≤ r := next_le i r hr (by nlinarith [hp.pos])
  set S := (Finset.Icc p (p ^ 2)).filter Nat.Prime
  set S' := (Finset.Icc p' (p' ^ 2)).filter Nat.Prime
  have hpS : p ∈ S := by simp [S, hp, hpp]
  have hsub : insert r (S.erase p) ⊆ S' := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp only [S', Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hrp, h2.le⟩, hr⟩
    · simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨hne, ⟨hx1, hx2⟩, hxp⟩ := hx
      simp only [S', Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨next_le i x hxp (by omega), ?_⟩, hxp⟩
      omega
  have hrn : r ∉ S.erase p := by
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
    intro ⟨_, ⟨_, h3⟩, _⟩
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hrn, Finset.card_erase_of_mem hpS] at this
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨p, hpS⟩
  omega

end OMA.B5a251724

theorem OMA.solution : type_of% @OMA.S_oeis_a251724.main := by
  intro hyp
  apply monotone_nat_of_le_succ
  intro i
  apply OMA.B5a251724.step
  rcases hyp with hL | hB
  · have hp := OMA.B5a251724.prime_nth i
    have hl := OMA.B5a251724.lt_succ i
    obtain ⟨r, hr, h1, h2⟩ := hL _ hp.pos
    exact ⟨r, hr, h1, by nlinarith⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · refine ⟨5, by norm_num, ?_, ?_⟩
      · simp [OMA.S_oeis_a251724.primeAt, Nat.nth_prime_zero_eq_two]
      · simp [OMA.S_oeis_a251724.primeAt, Nat.nth_prime_one_eq_three]
    · have := hB i hi
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 4) this)
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hr
      exact ⟨r, hr.2, hr.1.1, hr.1.2⟩
