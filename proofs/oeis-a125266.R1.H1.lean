import OMAReductions.R_oeis_a125266_R1

namespace OMA.P_oeis_a125266_R1_H1

open OMA.S_oeis_a125266

private lemma nextPrime_spec (m : ℕ) :
    (nextPrime m).Prime ∧ m ≤ nextPrime m ∧ ∀ q : ℕ, q.Prime → m ≤ q → nextPrime m ≤ q := by
  have hne : {p : ℕ | p.Prime ∧ m ≤ p}.Nonempty := by
    obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes m
    exact ⟨p, hp, hmp⟩
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2, fun q hq hmq => Nat.sInf_le ⟨hq, hmq⟩⟩

theorem main_proof : OMA.R_oeis_a125266_R1.H1 := by
  intro n hn
  let p0 := Nat.nth Nat.Prime (n - 2)
  let p1 := Nat.nth Nat.Prime (n - 1)
  have hp0 : p0.Prime := Nat.prime_nth_prime (n - 2)
  have hp1 : p1.Prime := Nat.prime_nth_prime (n - 1)
  have hlt : p0 < p1 := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hset :
      (Finset.range (p1 + 1)).filter (fun m => nextPrime m = p1) = Finset.Ioc p0 p1 := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hm, heq⟩
      refine ⟨?_, by omega⟩
      by_contra hle
      have h1 : nextPrime m ≤ p0 := (nextPrime_spec m).2.2 p0 hp0 (by omega)
      omega
    · rintro ⟨hm0, hm1⟩
      refine ⟨by omega, ?_⟩
      obtain ⟨hq, hmq, hmin⟩ := nextPrime_spec m
      have hle1 : nextPrime m ≤ p1 := hmin p1 hp1 hm1
      by_contra hne
      have hqlt : nextPrime m < p1 := by omega
      have hqgt : p0 < nextPrime m := by omega
      have hq_nth : Nat.nth Nat.Prime (Nat.count Nat.Prime (nextPrime m)) = nextPrime m :=
        Nat.nth_count hq
      have hidx0 : n - 2 < Nat.count Nat.Prime (nextPrime m) := by
        have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
          (show Nat.nth Nat.Prime (n - 2) < Nat.nth Nat.Prime (Nat.count Nat.Prime (nextPrime m)) by
            simpa only [hq_nth] using hqgt)
        exact this
      have hidx1 : Nat.count Nat.Prime (nextPrime m) < n - 1 := by
        have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
          (show Nat.nth Nat.Prime (Nat.count Nat.Prime (nextPrime m)) < Nat.nth Nat.Prime (n - 1) by
            simpa only [hq_nth] using hqlt)
        exact this
      omega
  change ((Finset.range (p1 + 1)).filter (fun m => nextPrime m = p1)).card = p1 - p0
  rw [hset, Nat.card_Ioc]

end OMA.P_oeis_a125266_R1_H1

theorem OMA.solution : OMA.R_oeis_a125266_R1.H1 :=
  OMA.P_oeis_a125266_R1_H1.main_proof
