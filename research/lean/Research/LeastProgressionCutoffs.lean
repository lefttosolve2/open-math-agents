import Research.SophieGermainProgressionBounds
import Research.SophieGermainCoverSixSeven

namespace A066818

/-- Every earlier shift is composite throughout the class above d, and k is
the first prime index at arbitrarily large starts in that class. -/
def FirstAvailableIndex (a d k : ℕ) : Prop :=
  (∀ n > d, n ≡ a [MOD d] → ∀ j, 0 < j → j < k → ¬ (n+partialSum j).Prime) ∧
  ∀ B : ℕ, ∃ n > B, n ≡ a [MOD d] ∧ FirstWitness n k

private theorem prime_at_coprime_shift (a d t : ℕ) (hd : 0 < d)
    (hc : (a+t).Coprime d) (B : ℕ) : ∃ n > B, n ≡ a [MOD d] ∧ (n+t).Prime := by
  obtain ⟨p,hp,hprime,hr⟩ := Nat.forall_exists_prime_gt_and_modEq (B+t) hd.ne' hc
  have eq : p-t+t = p := Nat.sub_add_cancel (by omega)
  rw [← eq] at hr
  exact ⟨p-t,by omega,hr.add_right_cancel' t,by rwa [eq]⟩

/-- The first available index is exactly the first shifted class coprime
to the modulus. -/
theorem firstAvailableIndex_iff {a d k : ℕ} (hd : 0 < d) :
    FirstAvailableIndex a d k ↔ 0 < k ∧ (a+partialSum k).Coprime d ∧
      ∀ j, 0 < j → j < k → ¬(a+partialSum j).Coprime d := by
  constructor
  · rintro ⟨blocked,recurs⟩
    obtain ⟨n,hn,hr,hk,hp,_⟩ := recurs d
    have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (by omega))
    refine ⟨hk,(hr.add_right _).gcd_eq.symm.trans cop,?_⟩
    intro j hj hjk hc
    obtain ⟨m,hm,hma,hp⟩ := prime_at_coprime_shift a d (partialSum j) hd hc d
    exact blocked m hm hma j hj hjk hp
  · rintro ⟨hk,hc,earlier⟩
    have blocked (n : ℕ) (hn : d < n) (hr : n ≡ a [MOD d]) (j : ℕ)
        (hj : 0 < j) (hjk : j < k) (hp : (n+partialSum j).Prime) : False := by
      have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (by omega))
      exact earlier j hj hjk ((hr.add_right _).gcd_eq.symm.trans cop)
    refine ⟨blocked,?_⟩
    intro B
    obtain ⟨n,hn,hr,hp⟩ := prime_at_coprime_shift a d (partialSum k) hd hc (max B d)
    exact ⟨n,by omega,hr,hk,hp,blocked n (by omega) hr⟩

theorem firstAvailableIndex_unique {a d k j : ℕ} (hd : 0 < d)
    (hk : FirstAvailableIndex a d k) (hj : FirstAvailableIndex a d j) : k = j := by
  obtain ⟨hkp,hkc,hkf⟩ := (firstAvailableIndex_iff hd).mp hk
  obtain ⟨hjp,hjc,hjf⟩ := (firstAvailableIndex_iff hd).mp hj
  rcases lt_trichotomy k j with h | h | h
  · exact (hjf k hkp h hkc).elim
  · exact h
  · exact (hkf j hjp h hjc).elim

/-- Bound the first available index in every class with at most r prime factors. -/
def ProgressionCutoff (r K : ℕ) : Prop :=
  ∀ d a : ℕ, 0 < d → d.primeFactors.card ≤ r →
    ∃ k ≤ K, FirstAvailableIndex a d k

theorem progressionCutoff_of_escape {r K : ℕ}
    (esc : ∀ d a : ℕ, 0 < d → d.primeFactors.card ≤ r →
      ∃ j, 0 < j ∧ j ≤ K ∧ (a+partialSum j).Coprime d) : ProgressionCutoff r K := by
  classical
  intro d a hd hr
  obtain ⟨j,hj,hjK,hc⟩ := esc d a hd hr
  let P := fun i => 0 < i ∧ (a+partialSum i).Coprime d
  have ex : ∃ i, P i := ⟨j,hj,hc⟩
  obtain ⟨hkp,hkc⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,(Nat.find_min' ex ⟨hj,hc⟩).trans hjK,
    (firstAvailableIndex_iff hd).mpr ⟨hkp,hkc,?_⟩⟩
  intro i hi hik hp
  exact Nat.find_min ex hik ⟨hi,hp⟩

/-- Every one of the first five sharp cutoffs is a least bound for the first
available index over all relevant progressions. -/
theorem least_cutoffs_through_five (i : Fin 5) :
    IsLeast {K : ℕ | ProgressionCutoff (i.val+1) K} (progressionCutoff i) := by
  constructor
  · apply progressionCutoff_of_escape
    intro d a hd hr
    obtain ⟨j,hj,hK,frequent⟩ := sharp_progression_cutoffs i hd hr a
    obtain ⟨n,hn,hrn,hp⟩ := frequent d
    have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (by omega))
    exact ⟨j,hj,hK,(hrn.add_right _).gcd_eq.symm.trans hc⟩
  · intro K h
    obtain ⟨d,a,hd,_,hcount,hbad⟩ := smaller_cutoffs_fail i
    obtain ⟨k,hk,_,recurs⟩ := h d a hd hcount.le
    obtain ⟨n,hn,hr,hpos,hp,_⟩ := recurs d
    by_contra! hlt
    exact hbad n hn hr k hpos (hk.trans_lt hlt) hp

/-- A finite escape certificate and one progression attaining its last index
determine the least uniform cutoff. -/
theorem least_of_prefix_escape {r K a₀ d₀ : ℕ} {offsets : List ℕ}
    (table : ∀ i : Fin K, partialSum (i.val+1) = offsets.getD i.val 0)
    (escape : ∀ n : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ r →
      ∃ i < K, ∀ p ∈ P, ¬p ∣ n + offsets.getD i 0)
    (hd₀ : 0 < d₀) (hcount : d₀.primeFactors.card = r)
    (exampleClass : FirstPrimeOnProgression a₀ d₀ K) :
    IsLeast {L : ℕ | ProgressionCutoff r L} K := by
  constructor
  · apply progressionCutoff_of_escape
    intro d a hd hr
    obtain ⟨i,hi,free⟩ := escape a d.primeFactors (fun _ h => (Nat.mem_primeFactors.mp h).1) hr
    have shift := table ⟨i,hi⟩
    refine ⟨i+1,by omega,by omega,?_⟩
    by_contra hn
    obtain ⟨p,hp,hps,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    rw [shift] at hps
    exact free p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩) hps
  · intro L hL
    obtain ⟨j,hj,_,recurs⟩ := hL d₀ a₀ hd₀ hcount.le
    obtain ⟨n,_,hr,hpos,hp,_⟩ := recurs d₀
    by_contra! hlt
    exact exampleClass.1 n hr j hpos (hj.trans_lt hlt) hp

/-- Among progressions with at most six prime factors, 47 is the least possible
uniform bound on the first available Sophie Germain index. -/
theorem least_cutoff_six : IsLeast {K : ℕ | ProgressionCutoff 6 K} 47 :=
  least_of_prefix_escape (fun i => partialSum_first64 ⟨i.val, by have := i.isLt; omega⟩)
    SophieCoveringMasks.escapes_six (by decide)
    six_factor_first_prime.1 six_factor_first_prime.2

/-- Among progressions with at most seven prime factors, 64 is the least possible
uniform bound on the first available Sophie Germain index. -/
theorem least_cutoff_seven : IsLeast {K : ℕ | ProgressionCutoff 7 K} 64 :=
  least_of_prefix_escape partialSum_first64 SophieCoveringMasks.escapes_seven (by decide)
    seven_factor_first_prime.1 seven_factor_first_prime.2

end A066818

#print axioms A066818.least_cutoffs_through_five
#print axioms A066818.least_cutoff_six
#print axioms A066818.least_cutoff_seven
