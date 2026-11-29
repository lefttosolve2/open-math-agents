import OMAReductions.R_Erdos971_erdos_971_R1

-- Step Erdos971.erdos_971.R1.H1
-- Credit: @xor2k

open Filter Finset Real
open scoped Classical

theorem OMA.solution : OMA.R_Erdos971_erdos_971_R1.H1 := by
  rintro ⟨m, M, hm, hM, hev⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  refine ⟨1 / (m : ℝ), by positivity, 1 / (M : ℝ), by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with d hd hd1
  have hsub : (Finset.range d).filter (fun a =>
      a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
        (1 + (1 : ℝ) / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ) < (p : ℝ)) ⊆
      (Finset.range d).filter (fun a =>
        a.Coprime d ∧ (Erdos971.leastCongruentPrime a d : ℝ) >
          (1 + 1 / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ)) := by
    intro a ha
    obtain ⟨har, hcop, hall⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨har, hcop, ?_⟩
    have hne : {p : ℕ | p.Prime ∧ p ≡ a [MOD d]}.Nonempty := by
      haveI : NeZero d := ⟨by omega⟩
      obtain ⟨p, _, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by omega : d ≠ 0) hcop
      exact ⟨p, hp, hmod⟩
    have hmem : Erdos971.leastCongruentPrime a d ∈ {p : ℕ | p.Prime ∧ p ≡ a [MOD d]} :=
      Nat.sInf_mem hne
    exact hall _ hmem.1 hmem.2
  have hcard : d.totient ≤ M * ((Finset.range d).filter (fun a =>
      a.Coprime d ∧ (Erdos971.leastCongruentPrime a d : ℝ) >
        (1 + 1 / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ))).card :=
    hd.trans (Nat.mul_le_mul_left M (Finset.card_le_card hsub))
  have hcardR : (d.totient : ℝ) ≤ (M : ℝ) * (((Finset.range d).filter (fun a =>
      a.Coprime d ∧ (Erdos971.leastCongruentPrime a d : ℝ) >
        (1 + 1 / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ))).card : ℝ) := by
    exact_mod_cast hcard
  rw [one_div, inv_mul_le_iff₀ hM_pos]
  exact hcardR
