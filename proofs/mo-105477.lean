import OMAStatements.S_mo_105477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_105477.main := by
  intro z y a hz hcov
  set t := (Finset.range z).filter Nat.Prime with ht
  have hmem : ∀ p, p ∈ t ↔ p < z ∧ p.Prime := by
    intro p; simp [ht, Finset.mem_filter, Finset.mem_range]
  have hs : ∀ i ∈ t, id i ≠ 0 := fun i hi => ((hmem i).1 hi).2.ne_zero
  have pp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes ((hmem p).1 hp).2 ((hmem q).1 hq).2).mpr hne
  obtain ⟨k0, hk0⟩ := Nat.chineseRemainderOfFinset (fun p => p - a p % p) id t hs pp
  set P := ∏ p ∈ t, p with hPdef
  have hP : 0 < P := Finset.prod_pos (fun i hi => ((hmem i).1 hi).2.pos)
  have hPz : z + 1 ≤ P * (z + 1) := Nat.le_mul_of_pos_left _ hP
  set m := k0 + P * (z + 1) - (z + 1) with hm
  have hmlt : m % P < P := Nat.mod_lt _ hP
  refine ⟨z + 1 + m % P, by omega, by omega, ?_⟩
  have hnP : z + 1 + m % P ≡ k0 [MOD P] := by
    have h1 : z + 1 + m % P ≡ z + 1 + m [MOD P] := (Nat.mod_modEq m P).add_left (z + 1)
    have h2 : z + 1 + m = k0 + P * (z + 1) := by omega
    rw [h2] at h1
    refine h1.trans ?_
    unfold Nat.ModEq
    simp [Nat.add_mul_mod_self_left]
  have hdiv : ∀ p, p.Prime → p < z → p ∣ z + 1 + m % P + a p := by
    intro p hp hpz
    have hpt : p ∈ t := (hmem p).2 ⟨hpz, hp⟩
    have hn : z + 1 + m % P ≡ k0 [MOD p] := Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem _ hpt) hnP
    have hk := hk0 p hpt
    simp only [id] at hk
    have h1 : z + 1 + m % P + a p ≡ (p - a p % p) + a p [MOD p] := (hn.trans hk).add_right _
    have h2 : p ∣ (p - a p % p) + a p := by
      have hr : a p % p < p := Nat.mod_lt _ hp.pos
      have hr2 : a p % p ≤ a p := Nat.mod_le _ _
      have e : (p - a p % p) + a p = p + (a p - a p % p) := by omega
      rw [e]
      exact dvd_add dvd_rfl (Nat.dvd_sub_mod (a p))
    exact (Nat.modEq_zero_iff_dvd).mp (h1.trans ((Nat.modEq_zero_iff_dvd).mpr h2))
  refine ⟨hdiv, ?_⟩
  intro k hk1 hky hprime
  obtain ⟨p, hp, hpz, hkp⟩ := hcov k hk1 hky
  have hd : p ∣ z + 1 + m % P + k := by
    have := (Nat.ModEq.add_left (z + 1 + m % P) hkp)
    exact (Nat.modEq_zero_iff_dvd).mp (this.trans ((Nat.modEq_zero_iff_dvd).mpr (hdiv p hp hpz)))
  rcases hprime.eq_one_or_self_of_dvd p hd with h | h
  · exact hp.one_lt.ne' h
  · omega
