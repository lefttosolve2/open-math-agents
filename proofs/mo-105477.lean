import OMAStatements.S_mo_105477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_105477.main := by
  intro z y a hz hcov
  have hmemT : ∀ p, p ∈ (Finset.range z).filter Nat.Prime ↔ p < z ∧ p.Prime := by
    intro p
    simp
  have hs : ∀ i ∈ (Finset.range z).filter Nat.Prime, (id i : ℕ) ≠ 0 := by
    intro i hi
    exact ((hmemT i).1 hi).2.ne_zero
  have pp : Set.Pairwise (((Finset.range z).filter Nat.Prime : Finset ℕ) : Set ℕ)
      (Function.onFun Nat.Coprime id) := by
    intro i hi j hj hij
    have hi' := ((hmemT i).1 (Finset.mem_coe.1 hi)).2
    have hj' := ((hmemT j).1 (Finset.mem_coe.1 hj)).2
    exact (Nat.coprime_primes hi' hj').2 hij
  obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset (fun p => p - a p % p) id
    ((Finset.range z).filter Nat.Prime) hs pp
  have hPpos : 0 < ∏ p ∈ (Finset.range z).filter Nat.Prime, p :=
    Finset.prod_pos (fun p hp => ((hmemT p).1 hp).2.pos)
  have hdvdP : ∀ p ∈ (Finset.range z).filter Nat.Prime,
      p ∣ ∏ p ∈ (Finset.range z).filter Nat.Prime, p := by
    intro p hp
    exact Finset.dvd_prod_of_mem _ hp
  generalize (∏ p ∈ (Finset.range z).filter Nat.Prime, p) = P at hPpos hdvdP ⊢
  obtain ⟨n, hzn, hnP, hn⟩ : ∃ n, z < n ∧ n ≤ z + P ∧ n ≡ m [MOD P] := by
    have hlt : (m + (z + 1) * (P - 1)) % P < P := Nat.mod_lt _ hPpos
    refine ⟨z + 1 + (m + (z + 1) * (P - 1)) % P, by omega, by omega, ?_⟩
    have h1 : z + 1 + (m + (z + 1) * (P - 1)) % P ≡ z + 1 + (m + (z + 1) * (P - 1)) [MOD P] :=
      Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
    have h2 : z + 1 + (m + (z + 1) * (P - 1)) = m + (z + 1) * P := by
      obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [h2] at h1
    refine h1.trans ?_
    show (m + (z + 1) * P) % P = m % P
    exact Nat.add_mul_mod_self_right _ _ _
  have hdiv : ∀ p, p.Prime → p < z → p ∣ n + a p := by
    intro p hp hpz
    have hpT : p ∈ (Finset.range z).filter Nat.Prime := (hmemT p).2 ⟨hpz, hp⟩
    have h1 : n ≡ m [MOD p] := hn.of_dvd (hdvdP p hpT)
    have h2 : m ≡ p - a p % p [MOD p] := hm p hpT
    have h3 : n + a p ≡ (p - a p % p) + a p % p [MOD p] :=
      (h1.trans h2).add (Nat.mod_modEq _ _).symm
    have h4 : (p - a p % p) + a p % p = p := by
      have := Nat.mod_lt (a p) hp.pos
      omega
    rw [h4] at h3
    exact (Nat.modEq_zero_iff_dvd).1 (h3.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  refine ⟨n, hzn, hnP, hdiv, ?_⟩
  intro k hk1 hky hprime
  obtain ⟨p, hp, hpz, hk⟩ := hcov k hk1 hky
  have hpd : p ∣ n + k :=
    (Nat.modEq_zero_iff_dvd).1
      ((Nat.ModEq.add_left n hk).trans (Nat.modEq_zero_iff_dvd.2 (hdiv p hp hpz)))
  have heq := (Nat.prime_dvd_prime_iff_eq hp hprime).1 hpd
  omega
