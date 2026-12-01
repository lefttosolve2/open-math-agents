import OMAReductions.R_oeis_a354516_R1

open OMA.S_oeis_a354516

private theorem gpfFacts (n : ℕ) (hn : 2 ≤ n) : (gpf n).Prime ∧ gpf n ∣ n := by
  have hm : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
  obtain ⟨p,hp,heg⟩ := Finset.sup_mem_of_nonempty (f := id) ⟨_,hm⟩
  have facts := Nat.mem_primeFactors.mp hp
  change p = gpf n at heg
  rw [← heg]
  exact ⟨facts.1, facts.2.1⟩

private theorem primeGpf (n : ℕ) (hn : n.Prime) : gpf n = n := by
  simp [gpf, hn.primeFactors]

theorem OMA.solution : OMA.R_oeis_a354516_R1.H1 := by
  intro k
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl]
    unfold numSol
    apply Set.Infinite.encard_eq
    apply Nat.infinite_setOfPred_prime.mono
    intro n hn
    exact ⟨hn.two_le, by rw [primeGpf n hn, Nat.sub_self]⟩
  rw [if_neg hk]
  unfold numSol
  refine Set.encard_congr (Equiv.ofBijective
    (fun (m : {m : ℕ | 2 ≤ m ∧ m - gpf m = k}) =>
      (⟨gpf m, ?_⟩ : {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k+p) = p})) ?_)
  · obtain ⟨hp, hd⟩ := gpfFacts m m.property.1
    have hle : gpf m ≤ m := Nat.le_of_dvd (by have := m.property.1; omega) hd
    have heq : k + gpf m = m := by have := m.property.2; omega
    have hgap : (m : ℕ) - gpf m = k := m.property.2
    refine ⟨hp, ?_, by rw [heq]⟩
    exact (congrArg (fun z : ℕ => gpf m.val ∣ z) hgap).mp (Nat.dvd_sub hd (dvd_refl _))
  · constructor
    · intro m n he
      have hmn : gpf m = gpf n := congrArg Subtype.val he
      have hm := m.property.2
      have hn := n.property.2
      apply Subtype.ext
      change m.val - gpf m.val = k at hm
      change n.val - gpf n.val = k at hn
      omega
    · intro p
      obtain ⟨hp,hpd,hpg⟩ := p.property
      have hmem : 2 ≤ k + p.val ∧ k + p.val - gpf (k+p.val) = k :=
        ⟨by have := hp.two_le; omega, by rw [hpg]; omega⟩
      exact ⟨⟨k+p.val,hmem⟩,Subtype.ext hpg⟩
