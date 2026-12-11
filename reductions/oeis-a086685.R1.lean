import OMAStatements.S_oeis_a086685

-- Reduction oeis-a086685.R1 of A086685: Number of 1 <= i < n such that i*n+1 is prime.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a086685_R1

open Filter Topology

/-- The ordinary prime number theorem with a strict cutoff. -/
def H1 : Prop := Tendsto
  (fun x : ℕ => (((Finset.range x).filter Nat.Prime).card : ℝ) * (Real.log (x : ℝ) / x))
  atTop (𝓝 1)

/-- Aggregate cancellation of the nonprincipal character sums at the square cutoff. -/
def H2 : Prop := Tendsto
  (fun n : ℕ => (2 * Real.log (n : ℝ) / (n : ℝ) ^ 2) *
    (∑ χ ∈ @Finset.erase (DirichletCharacter ℂ n) (Classical.decEq _) Finset.univ 1,
      ∑ p ∈ (Finset.Ioo n (n ^ 2)).filter Nat.Prime, χ (p : ZMod n)).re) atTop (𝓝 0)

theorem card_residue_one (n : ℕ) (hn : 1 < n) :
    OMA.S_oeis_a086685.a n =
      (((Finset.Ioo n (n ^ 2)).filter Nat.Prime).filter fun p : ℕ => (p : ZMod n) = 1).card := by
  classical
  have hn0 : 0 < n := by omega
  have hres (p : ℕ) : (p : ZMod n) = 1 ↔ p % n = 1 := by
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt hn] using ZMod.natCast_eq_natCast_iff' p 1 n
  unfold OMA.S_oeis_a086685.a
  refine Finset.card_bij (fun (i : ℕ) _ => (i * n + 1 : ℕ)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi
    have hlo := Nat.mul_le_mul_right n hi.1.1
    have hhi := Nat.mul_le_mul_right n (show i + 1 ≤ n by omega)
    rw [Nat.add_mul, one_mul] at hhi
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨by omega, ?_⟩, hi.2⟩, (hres _).2 ?_⟩
    · rw [pow_two]
      omega
    · have hmod : i * n % n = 0 := Nat.mod_eq_zero_of_dvd ⟨i, Nat.mul_comm i n⟩
      rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hn]
  · intro i _ j _ hij
    exact (mul_right_cancel_iff_of_pos hn0).mp (Nat.add_right_cancel hij)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, hres] at hp
    have hdecomp : p / n * n + 1 = p := by
      simpa [hp.2, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div p n
    have hpos : 1 ≤ p / n := by
      apply (Nat.le_div_iff_mul_le hn0).2
      simpa only [one_mul] using hp.1.1.1.le
    have hlt : p / n < n := by
      rw [Nat.div_lt_iff_lt_mul hn0, ← pow_two]
      exact hp.1.1.2
    exact ⟨p / n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, hlt⟩,
      hdecomp.symm ▸ hp.1.2⟩, hdecomp⟩

private theorem character_count (n : ℕ) (hn : 1 < n) :
    (OMA.S_oeis_a086685.a n : ℝ) * n.totient =
      (((Finset.Ioo n (n ^ 2)).filter Nat.Prime).card : ℝ) +
        (∑ χ ∈ @Finset.erase (DirichletCharacter ℂ n) (Classical.decEq _) Finset.univ 1,
          ∑ p ∈ (Finset.Ioo n (n ^ 2)).filter Nat.Prime, χ (p : ZMod n)).re := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  let _ : DecidableEq (DirichletCharacter ℂ n) := Classical.decEq _
  let ps := (Finset.Ioo n (n ^ 2)).filter Nat.Prime
  have hprincipal : (∑ p ∈ ps, (1 : DirichletCharacter ℂ n) (p : ZMod n)) = (ps.card : ℂ) := by
    calc
      _ = ∑ _p ∈ ps, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro p hp
        change p ∈ (Finset.Ioo n (n ^ 2)).filter Nat.Prime at hp
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hp
        exact MulChar.one_apply ((ZMod.isUnit_iff_coprime p n).2
          (hp.2.coprime_iff_not_dvd.2 fun h => (not_le_of_gt hp.1.1)
            (Nat.le_of_dvd (by omega) h)))
      _ = _ := by simp
  have hcomplex : (OMA.S_oeis_a086685.a n : ℂ) * n.totient =
      (ps.card : ℂ) +
        ∑ χ ∈ @Finset.erase (DirichletCharacter ℂ n) (Classical.decEq _) Finset.univ 1,
          ∑ p ∈ ps, χ (p : ZMod n) := by
    calc
      _ = ∑ p ∈ ps, if (p : ZMod n) = 1 then (n.totient : ℂ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_residue_one n hn]
      _ = ∑ χ : DirichletCharacter ℂ n, ∑ p ∈ ps, χ (p : ZMod n) := by
        simp_rw [← DirichletCharacter.sum_characters_eq]
        exact Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ n)),
          hprincipal, add_comm]
  simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hcomplex

private theorem window_asymptotic (hPNT : H1) :
    Tendsto (fun n : ℕ => (2 * Real.log (n : ℝ) / (n : ℝ) ^ 2) *
      (((Finset.Ioo n (n ^ 2)).filter Nat.Prime).card : ℝ)) atTop (𝓝 1) := by
  let scale (n : ℕ) := 2 * Real.log (n : ℝ) / (n : ℝ) ^ 2
  let ps (n : ℕ) := (Finset.Ioo n (n ^ 2)).filter Nat.Prime
  let primesBelow (x : ℕ) := (Finset.range x).filter Nat.Prime
  change Tendsto (fun n => scale n * ((ps n).card : ℝ)) atTop (𝓝 1)
  have hfull : Tendsto (fun n : ℕ => scale n * ((primesBelow (n ^ 2)).card : ℝ))
      atTop (𝓝 1) := by
    have h := hPNT.comp (tendsto_pow_atTop (α := ℕ) (n := 2) (by decide))
    simpa [Function.comp_def, Nat.cast_pow, Real.log_pow, scale, primesBelow, mul_comm] using h
  have hlog : Tendsto (fun n : ℕ => 4 * (Real.log (n : ℝ) / n)) atTop (𝓝 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hconst : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (𝓝 4) := tendsto_const_nhds
    simpa [Function.comp_def] using hconst.mul h
  have hlower := hfull.sub hlog
  simp only [sub_zero] at hlower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hfull
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hnR : (1 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 ≤ scale n := by
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hnR.le)) (sq_nonneg _)
    have hcard : (primesBelow (n ^ 2)).card ≤ (ps n).card + (n + 1) := by
      calc
        _ ≤ (ps n ∪ Finset.range (n + 1)).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [primesBelow, Finset.mem_filter, Finset.mem_range] at hp
          simp only [ps, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range]
          by_cases h : n < p
          · exact Or.inl ⟨⟨h, hp.1⟩, hp.2⟩
          · exact Or.inr (by omega)
        _ ≤ _ := by
          simpa only [Finset.card_range] using
            Finset.card_union_le (ps n) (Finset.range (n + 1))
    have hcast : ((primesBelow (n ^ 2)).card : ℝ) ≤ (ps n).card + ((n : ℝ) + 1) := by
      exact_mod_cast hcard
    have hsmall : scale n * ((n : ℝ) + 1) ≤ 4 * (Real.log (n : ℝ) / n) := by
      calc
        _ ≤ scale n * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hs
        _ = _ := by
          unfold scale
          field_simp [show (n : ℝ) ≠ 0 by linarith]
          ring
    have hbound := mul_le_mul_of_nonneg_left hcast hs
    rw [mul_add] at hbound
    linarith
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hnR : (1 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 ≤ scale n := by
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hnR.le)) (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hs
    exact_mod_cast Finset.card_le_card (show ps n ⊆ primesBelow (n ^ 2) by
      intro p hp
      simp only [ps, Finset.mem_filter, Finset.mem_Ioo] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1.2, hp.2⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086685.main := by
  intro hPNT hCancellation
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hsum := (window_asymptotic hPNT).add hCancellation
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  change (2 * Real.log (n : ℝ) / (n : ℝ) ^ 2) * _ +
    (2 * Real.log (n : ℝ) / (n : ℝ) ^ 2) * _ =
      (OMA.S_oeis_a086685.a n : ℝ) / ((n : ℝ) ^ 2 / (2 * (n.totient : ℝ) * Real.log n))
  rw [← mul_add, ← character_count n hn, div_div_eq_mul_div]
  ring

end OMA.R_oeis_a086685_R1
