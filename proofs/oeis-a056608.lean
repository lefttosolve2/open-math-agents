import OMAStatements.S_oeis_a056608
import Mathlib

namespace OMA.P_oeis_a056608

open OMA.S_oeis_a056608

/-- The composite predicate used by `composite`. -/
abbrev C (m : ℕ) : Prop := 1 < m ∧ ¬ m.Prime

lemma C_infinite : (setOf C).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  have h : C (2 * (b + 2)) := by
    refine ⟨by omega, fun hp => ?_⟩
    have := hp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 _)
    omega
  have := hb h
  omega

/-- Composite numbers with least prime factor `r` are at least `r ^ 2`. -/
lemma sq_le_of_C {c : ℕ} (hc : C c) : c.minFac ^ 2 ≤ c :=
  Nat.minFac_sq_le_self (by omega) hc.2

lemma minFac_sq {q : ℕ} (hq : q.Prime) : (q ^ 2).minFac = q := by
  have hd : (q ^ 2).minFac ∣ q ^ 2 := Nat.minFac_dvd _
  have hp : (q ^ 2).minFac.Prime := Nat.minFac_prime (by
    have := hq.two_le; nlinarith)
  have h1 : (q ^ 2).minFac ∣ q := hp.dvd_of_dvd_pow hd
  rcases hq.eq_one_or_self_of_dvd _ h1 with h | h
  · exact absurd h hp.one_lt.ne'
  · exact h

lemma C_sq {q : ℕ} (hq : q.Prime) : C (q ^ 2) := by
  have h2 := hq.two_le
  refine ⟨by nlinarith, fun hp => ?_⟩
  exact Nat.Prime.not_prime_pow (le_refl 2) (by simpa using hp)

/-- No prime lies strictly between `nth Prime k` and `nth Prime (k+1)`. -/
lemma next_prime_le (k r : ℕ) (hr : r.Prime) (h : Nat.nth Nat.Prime k < r) :
    Nat.nth Nat.Prime (k + 1) ≤ r := by
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := Nat.nth_count hr
  have hk : k + 1 ≤ Nat.count Nat.Prime r := by
    by_contra hlt
    push_neg at hlt
    have : Nat.nth Nat.Prime (Nat.count Nat.Prime r) ≤ Nat.nth Nat.Prime k :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (by omega)
    omega
  calc Nat.nth Nat.Prime (k + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime r) :=
        (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone hk
    _ = r := hc

theorem solve : type_of% @OMA.S_oeis_a056608.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set p := Nat.nth Nat.Prime k with hp_def
  set q := Nat.nth Nat.Prime (k + 1) with hq_def
  have hpP : prime (k + 1) = p := by simp [prime, hp_def]
  have hqP : prime (k + 1 + 1) = q := by simp [prime, hq_def]
  have hpp : p.Prime := Nat.prime_nth_prime k
  have hqp : q.Prime := Nat.prime_nth_prime (k + 1)
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self k)
  rw [hpP, hqP]
  set K := Nat.count C (q ^ 2) with hK
  have hcomp : ∀ i, composite (i + 1) = Nat.nth C i := fun i => by simp [composite, C]
  have haK : ∀ i, a (i + 1) = (Nat.nth C i).minFac := fun i => by simp [a, hcomp]
  have hnthK : Nat.nth C K = q ^ 2 := Nat.nth_count (C_sq hqp)
  have hlt : ∀ j, j < K → Nat.nth C j < q ^ 2 := fun j hj => Nat.nth_lt_of_lt_count hj
  have hmem : ∀ j, C (Nat.nth C j) := fun j => Nat.nth_mem_of_infinite C_infinite j
  refine ⟨K + 1, by omega, ?_, ?_, ?_⟩
  · rw [haK, hnthK, minFac_sq hqp]
  · intro i hi1 hiN heq
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [haK] at heq
    have h1 := hlt j (by omega)
    have h2 := sq_le_of_C (hmem j)
    rw [heq] at h2
    omega
  · -- the set of composites below q^2 with least prime factor p
    let S := ((Finset.range (q ^ 2)).filter (fun c => C c ∧ c.minFac = p))
    have hS : ((Finset.Ico 1 (K + 1)).filter (fun i => a i = p)).card = S.card := by
      symm
      refine Finset.card_bij (fun c _ => Nat.count C c + 1) ?_ ?_ ?_
      · intro c hc
        simp only [S, Finset.mem_filter, Finset.mem_range] at hc
        obtain ⟨hc1, hc2, hc3⟩ := hc
        simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have h1 : Nat.count C (c + 1) = Nat.count C c + 1 := by
            rw [Nat.count_succ]; simp [hc2]
          have h2 : Nat.count C (c + 1) ≤ K := Nat.count_monotone C (by omega)
          omega
        · rw [haK, Nat.nth_count hc2, hc3]
      · intro c1 hc1 c2 hc2 h
        simp only [S, Finset.mem_filter] at hc1 hc2
        have h' : Nat.count C c1 = Nat.count C c2 := by omega
        rw [← Nat.nth_count hc1.2.1, ← Nat.nth_count hc2.2.1, h']
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi
        obtain ⟨⟨hi1, hi2⟩, hi3⟩ := hi
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [haK] at hi3
        refine ⟨Nat.nth C j, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_range]
          exact ⟨hlt j (by omega), hmem j, hi3⟩
        · rw [Nat.count_nth_of_infinite C_infinite]
    rw [hS]
    unfold A247509
    rw [hpP]
    have hset : {N : ℕ | preprime N ∧ N.minFac = p} = ↑S := by
      ext c
      simp only [Set.mem_setOf_eq, S, Finset.coe_filter, Finset.mem_range, preprime]
      constructor
      · rintro ⟨⟨h1, h2, hg⟩, h3⟩
        refine ⟨?_, ⟨h1, h2⟩, h3⟩
        by_contra hge
        push_neg at hge
        have := hg.2 ⟨hqp, hge⟩
        omega
      · rintro ⟨h1, hc, h3⟩
        refine ⟨⟨hc.1, hc.2, ⟨Nat.minFac_prime (by omega), sq_le_of_C hc⟩, ?_⟩, h3⟩
        rintro r ⟨hr, hr2⟩
        rw [h3]
        by_contra hgt
        push_neg at hgt
        have := next_prime_le k r hr hgt
        rw [← hq_def] at this
        have : q ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left this 2
        omega
    rw [hset, Set.ncard_coe_finset]

end OMA.P_oeis_a056608

theorem OMA.solution : type_of% @OMA.S_oeis_a056608.main := OMA.P_oeis_a056608.solve
