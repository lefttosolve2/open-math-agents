import OMAReductions.R_oeis_a076043_R1_H2_R1

-- Credit: @billylubanski and @torikunn
-- Prime-square residue and small-prime bounds below are due to @torikunn.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218541
namespace SquareNeighborSieve
open OMA.S_oeis_a076043 Classical
private lemma prime_sq_dvd_sub_not_two {c t : ℕ} (hc : Squarefree c) (hlt : c < (2 * t) ^ 2)
    (h4 : 2 ^ 2 ∣ (2 * t) ^ 2 - c) : False := by
  have h4sq : 4 ∣ (2 * t) ^ 2 := ⟨t ^ 2, by ring⟩
  have h4sub : 4 ∣ (2 * t) ^ 2 - c := by simpa using h4
  have h4c : 4 ∣ c := by
    have hadd : 4 ∣ (2 * t) ^ 2 - c + c := by
      rw [Nat.sub_add_cancel hlt.le]
      exact h4sq
    exact (Nat.dvd_add_right h4sub).mp hadd
  have hu : IsUnit (2 : ℕ) := hc 2 (by simpa using h4c)
  rw [Nat.isUnit_iff] at hu
  omega

private lemma prime_sq_dvd_sub_not_dvd_c {c t p : ℕ} (hc : Squarefree c) (hp : p.Prime)
    (hp2 : p ≠ 2) (hlt : c < (2 * t) ^ 2) (hdiv : p ^ 2 ∣ (2 * t) ^ 2 - c) : ¬ p ∣ c := by
  intro hpc
  have hpsub : p ∣ (2 * t) ^ 2 - c := dvd_trans (dvd_pow_self p (by decide)) hdiv
  have heq : (2 * t) ^ 2 - c + c = (2 * t) ^ 2 := Nat.sub_add_cancel hlt.le
  have hp2t2 : p ∣ (2 * t) ^ 2 := heq ▸ dvd_add hpsub hpc
  have hp2t : p ∣ 2 * t := hp.dvd_of_dvd_pow hp2t2
  have hpt : p ∣ t := by
    rcases hp.dvd_mul.mp hp2t with h2 | ht
    · have := Nat.le_of_dvd (by decide) h2
      have := hp.two_le
      omega
    · exact ht
  have hp2sq : p ^ 2 ∣ (2 * t) ^ 2 := by
    obtain ⟨k, rfl⟩ := hpt
    exact ⟨4 * k ^ 2, by ring⟩
  have hp2c : p ^ 2 ∣ c := by
    have hadd : p ^ 2 ∣ (2 * t) ^ 2 - c + c := by
      rw [heq]
      exact hp2sq
    exact (Nat.dvd_add_right hdiv).mp hadd
  have hu : IsUnit p := hc p (by simpa [pow_two] using hp2c)
  rw [Nat.isUnit_iff] at hu
  exact hp.ne_one hu

private lemma two_roots_mod_prime_sq {c p t₁ t₂ : ℕ} (hc : Squarefree c) (hp : p.Prime)
    (hp2 : p ≠ 2) (h1 : c < (2 * t₁) ^ 2) (h2 : c < (2 * t₂) ^ 2)
    (hd1 : p ^ 2 ∣ (2 * t₁) ^ 2 - c) (hd2 : p ^ 2 ∣ (2 * t₂) ^ 2 - c) :
    ((p ^ 2 : ℕ) : ℤ) ∣ (t₁ : ℤ) - (t₂ : ℤ) ∨ ((p ^ 2 : ℕ) : ℤ) ∣ (t₁ : ℤ) + (t₂ : ℤ) := by
  have hnpc : ¬ p ∣ c := prime_sq_dvd_sub_not_dvd_c hc hp hp2 h1 hd1
  have hz1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 * t₁ : ℕ) : ℤ) ^ 2 - (c : ℤ) := by
    have : (((2 * t₁) ^ 2 - c : ℕ) : ℤ) = ((2 * t₁ : ℕ) : ℤ) ^ 2 - (c : ℤ) := by
      rw [Nat.cast_sub h1.le, Nat.cast_pow]
    rw [← this]
    exact Int.natCast_dvd_natCast.mpr hd1
  have hz2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 * t₂ : ℕ) : ℤ) ^ 2 - (c : ℤ) := by
    have : (((2 * t₂) ^ 2 - c : ℕ) : ℤ) = ((2 * t₂ : ℕ) : ℤ) ^ 2 - (c : ℤ) := by
      rw [Nat.cast_sub h2.le, Nat.cast_pow]
    rw [← this]
    exact Int.natCast_dvd_natCast.mpr hd2
  have hdiff : ((p ^ 2 : ℕ) : ℤ) ∣ 4 * (((t₁ : ℤ) - (t₂ : ℤ)) * ((t₁ : ℤ) + (t₂ : ℤ))) := by
    have hEq : 4 * (((t₁ : ℤ) - (t₂ : ℤ)) * ((t₁ : ℤ) + (t₂ : ℤ))) =
        (((2 * t₁ : ℕ) : ℤ) ^ 2 - (c : ℤ)) - (((2 * t₂ : ℕ) : ℤ) ^ 2 - (c : ℤ)) := by
      push_cast
      ring
    rw [hEq]
    exact dvd_sub hz1 hz2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp4 : ¬ (p : ℤ) ∣ (4 : ℤ) := by
    intro h
    have h' : p ∣ 4 := Int.natCast_dvd_natCast.mp h
    have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h')
    have := Nat.le_of_dvd (by decide) this
    have := hp.two_le
    omega
  have hprod : (p : ℤ) ^ 2 ∣ ((t₁ : ℤ) - (t₂ : ℤ)) * ((t₁ : ℤ) + (t₂ : ℤ)) := by
    have hcop : IsCoprime ((p : ℤ) ^ 2) 4 := by
      have : IsCoprime (p : ℤ) 4 := (hpZ.coprime_iff_not_dvd).mpr hp4
      exact this.pow_left
    exact hcop.dvd_of_dvd_mul_left (by simpa [Nat.cast_pow] using hdiff)
  by_cases hminus : (p : ℤ) ∣ (t₁ : ℤ) - (t₂ : ℤ)
  · left
    have hnotplus : ¬ (p : ℤ) ∣ (t₁ : ℤ) + (t₂ : ℤ) := by
      intro hplus
      have h2t : (p : ℤ) ∣ 2 * (t₁ : ℤ) := by
        have hEq : 2 * (t₁ : ℤ) = ((t₁ : ℤ) - (t₂ : ℤ)) + ((t₁ : ℤ) + (t₂ : ℤ)) := by ring
        rw [hEq]
        exact dvd_add hminus hplus
      have h2tN : p ∣ 2 * t₁ := Int.natCast_dvd_natCast.mp (by simpa using h2t)
      have hpc : p ∣ c := by
        have hsq : p ∣ (2 * t₁) ^ 2 := dvd_trans h2tN (dvd_pow_self _ (by decide))
        have hpsub : p ∣ (2 * t₁) ^ 2 - c := dvd_trans (dvd_pow_self p (by decide)) hd1
        have hadd : p ∣ (2 * t₁) ^ 2 - c + c := by
          rw [Nat.sub_add_cancel h1.le]
          exact hsq
        exact (Nat.dvd_add_right hpsub).mp hadd
      exact hnpc hpc
    simpa [Nat.cast_pow] using hpZ.pow_dvd_of_dvd_mul_right 2 hnotplus hprod
  · right
    simpa [Nat.cast_pow] using hpZ.pow_dvd_of_dvd_mul_left 2 hminus hprod

private lemma card_filter_prime_sq_le {c p T0 X : ℕ} (hc : Squarefree c) (hp : p.Prime)
    (hp2 : p ≠ 2) (hT0 : ∀ t, T0 ≤ t → c < (2 * t) ^ 2) :
    ((Finset.Icc T0 X).filter (fun t => p ^ 2 ∣ (2 * t) ^ 2 - c)).card ≤ 2 * (X / p ^ 2 + 1) := by
  set S := (Finset.Icc T0 X).filter (fun t => p ^ 2 ∣ (2 * t) ^ 2 - c)
  by_cases hne : S.Nonempty
  · obtain ⟨t0, ht0⟩ := hne
    have ht0_mem := Finset.mem_filter.mp ht0
    have ht0_lo : T0 ≤ t0 := (Finset.mem_Icc.mp ht0_mem.1).1
    let r1 := t0 % p ^ 2
    let f : ℕ → Bool × ℕ := fun t => (decide (t % p ^ 2 = r1), t / p ^ 2)
    have hcard : S.card ≤ ((Finset.univ : Finset Bool) ×ˢ Finset.range (X / p ^ 2 + 1)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro t ht
        have hm := Finset.mem_filter.mp ht
        have htx : t ≤ X := (Finset.mem_Icc.mp hm.1).2
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
        exact Nat.lt_succ_of_le (Nat.div_le_div_right htx)
      · intro t1 ht1 t2 ht2 heq
        have hdiv_eq : t1 / p ^ 2 = t2 / p ^ 2 := congrArg Prod.snd heq
        have hbool_eq : decide (t1 % p ^ 2 = r1) = decide (t2 % p ^ 2 = r1) := congrArg Prod.fst heq
        have hmod_cases : ∀ t ∈ S, t % p ^ 2 = r1 ∨ t % p ^ 2 = (p ^ 2 - r1) % p ^ 2 := by
          intro t ht
          have hmt := Finset.mem_filter.mp ht
          have hlot : T0 ≤ t := (Finset.mem_Icc.mp hmt.1).1
          have h2r := two_roots_mod_prime_sq hc hp hp2 (hT0 t hlot) (hT0 t0 ht0_lo) hmt.2 ht0_mem.2
          have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
          rcases h2r with hsub | hadd
          · left
            have hm : (t : ℤ) % ((p ^ 2 : ℕ) : ℤ) = (t0 : ℤ) % ((p ^ 2 : ℕ) : ℤ) :=
              (Int.modEq_iff_dvd.mpr hsub).symm
            exact_mod_cast hm
          · right
            have hmod0 : ((t + t0 : ℕ) : ℤ) % ((p ^ 2 : ℕ) : ℤ) = 0 :=
              Int.emod_eq_zero_of_dvd (by simpa [Nat.cast_add] using hadd)
            have hnat : (t + t0) % p ^ 2 = 0 := by exact_mod_cast hmod0
            have hr1_lt : r1 < p ^ 2 := Nat.mod_lt t0 hp2pos
            have ht_lt : t % p ^ 2 < p ^ 2 := Nat.mod_lt t hp2pos
            have hsum_mod : (t % p ^ 2 + r1) % p ^ 2 = 0 := by
              simpa [r1, Nat.add_mod] using hnat
            by_cases hr1z : r1 = 0
            · simp [hr1z] at hsum_mod ⊢
              exact hsum_mod
            · have hdiv_sum : p ^ 2 ∣ t % p ^ 2 + r1 := Nat.dvd_of_mod_eq_zero hsum_mod
              obtain ⟨q, hq⟩ := hdiv_sum
              have hq_lt : q < 2 := by nlinarith
              interval_cases q
              · simp at hq; omega
              · have heq_sum : t % p ^ 2 = p ^ 2 - r1 := by omega
                rw [heq_sum, Nat.mod_eq_of_lt (by omega)]
        have hmod_eq : t1 % p ^ 2 = t2 % p ^ 2 := by
          by_cases h1 : t1 % p ^ 2 = r1
          · have h2 : t2 % p ^ 2 = r1 := by
              rw [decide_eq_true h1] at hbool_eq
              exact of_decide_eq_true hbool_eq.symm
            rw [h1, h2]
          · have h2 : t2 % p ^ 2 ≠ r1 := by
              rw [decide_eq_false h1] at hbool_eq
              exact of_decide_eq_false hbool_eq.symm
            have c1 := (hmod_cases t1 ht1).resolve_left h1
            have c2 := (hmod_cases t2 ht2).resolve_left h2
            rw [c1, c2]
        calc
          t1 = p ^ 2 * (t1 / p ^ 2) + t1 % p ^ 2 := (Nat.div_add_mod t1 (p ^ 2)).symm
          _ = p ^ 2 * (t2 / p ^ 2) + t2 % p ^ 2 := by rw [hdiv_eq, hmod_eq]
          _ = t2 := Nat.div_add_mod t2 (p ^ 2)
    simpa [Finset.card_product] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma telescope_recip (K : ℕ) :
    ∑ i ∈ Finset.Icc 1 K, ((1 : ℚ) / (i : ℚ) - 1 / ((i + 1 : ℕ) : ℚ)) =
      1 - 1 / ((K + 1 : ℕ) : ℚ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    ring

private lemma odd_sq_recip_sum_lt_quarter (K : ℕ) :
    ∑ i ∈ Finset.Icc 1 K, (1 : ℚ) / ((2 * i + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / 4 := by
  have hterm : ∀ i ∈ Finset.Icc 1 K,
      (1 : ℚ) / ((2 * i + 1 : ℕ) : ℚ) ^ 2 ≤ (1 / 4 : ℚ) * (1 / (i : ℚ) - 1 / ((i + 1 : ℕ) : ℚ)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiq : (0 : ℚ) < i := by exact_mod_cast (show 0 < i by omega)
    have hi1q : (0 : ℚ) < ((i + 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < i + 1 by omega)
    have hdiff : (1 : ℚ) / (i : ℚ) - 1 / ((i + 1 : ℕ) : ℚ) = 1 / ((i : ℚ) * ((i + 1 : ℕ) : ℚ)) := by
      field_simp
      push_cast
      ring
    rw [hdiff]
    have hden : (4 : ℚ) * ((i : ℚ) * ((i + 1 : ℕ) : ℚ)) ≤ ((2 * i + 1 : ℕ) : ℚ) ^ 2 := by
      push_cast
      nlinarith
    have hden_pos : (0 : ℚ) < 4 * ((i : ℚ) * ((i + 1 : ℕ) : ℚ)) := by positivity
    rw [show (1 / 4 : ℚ) * (1 / ((i : ℚ) * ((i + 1 : ℕ) : ℚ))) =
      1 / (4 * ((i : ℚ) * ((i + 1 : ℕ) : ℚ))) by ring]
    exact one_div_le_one_div_of_le hden_pos hden
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, telescope_recip K] at hsum
  have hpos : (0 : ℚ) ≤ 1 / ((K + 1 : ℕ) : ℚ) := by positivity
  linarith

private lemma small_bad_bound {c T0 X : ℕ} (hc : Squarefree c)
    (hT0 : ∀ t, T0 ≤ t → c < (2 * t) ^ 2) :
    5 * ((Finset.Icc T0 X).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ X / 10 ∧ p ^ 2 ∣ (2 * t) ^ 2 - c)).card ≤ 3 * X := by
  set P := (Finset.Icc 3 (X / 10)).filter Nat.Prime
  set SmallBad := (Finset.Icc T0 X).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ X / 10 ∧ p ^ 2 ∣ (2 * t) ^ 2 - c)
  have hsub : SmallBad ⊆ P.biUnion (fun p => (Finset.Icc T0 X).filter (fun t => p ^ 2 ∣ (2 * t) ^ 2 - c)) := by
    intro t ht
    obtain ⟨htI, p, hp, hp3, hple, hdvd⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hple⟩, hp⟩,
      Finset.mem_filter.mpr ⟨htI, hdvd⟩⟩
  have hcard1 : SmallBad.card ≤ ∑ p ∈ P, 2 * (X / p ^ 2 + 1) := by
    calc
      SmallBad.card ≤ (P.biUnion (fun p => (Finset.Icc T0 X).filter (fun t => p ^ 2 ∣ (2 * t) ^ 2 - c))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P, ((Finset.Icc T0 X).filter (fun t => p ^ 2 ∣ (2 * t) ^ 2 - c)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, 2 * (X / p ^ 2 + 1) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpm := Finset.mem_filter.mp hp
        have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hpm.1).1
        exact card_filter_prime_sq_le hc hpm.2 (by omega) hT0
  have hP_odd : ∀ p ∈ P, p % 2 = 1 := by
    intro p hp
    have hpm := Finset.mem_filter.mp hp
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hpm.1).1
    exact Nat.odd_iff.mp (hpm.2.odd_of_ne_two (by omega))
  let K := X / 20
  have hP_sub : P ⊆ (Finset.Icc 1 K).image (fun i : ℕ => 2 * i + 1) := by
    intro p hp
    have hpm := Finset.mem_filter.mp hp
    have hpi := Finset.mem_Icc.mp hpm.1
    have hodd := hP_odd p hp
    refine Finset.mem_image.mpr ⟨(p - 1) / 2, Finset.mem_Icc.mpr ⟨by omega, by dsimp [K]; omega⟩, by omega⟩
  have hP_card : P.card ≤ K := by
    calc
      P.card ≤ ((Finset.Icc 1 K).image (fun i : ℕ => 2 * i + 1)).card := Finset.card_le_card hP_sub
      _ ≤ (Finset.Icc 1 K).card := Finset.card_image_le
      _ = K := by simp
  have hsumQ : (SmallBad.card : ℚ) ≤ (3 : ℚ) / 5 * (X : ℚ) := by
    have h1Q : (SmallBad.card : ℚ) ≤ ∑ p ∈ P, (2 * ((X : ℚ) / ((p : ℚ) ^ 2) + 1)) := by
      have hcast : (SmallBad.card : ℚ) ≤ ((∑ p ∈ P, 2 * (X / p ^ 2 + 1) : ℕ) : ℚ) := by
        exact_mod_cast hcard1
      refine hcast.trans ?_
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro p _
      push_cast
      have hdiv : ((X / p ^ 2 : ℕ) : ℚ) ≤ (X : ℚ) / ((p : ℚ) ^ 2) := by
        exact_mod_cast Nat.cast_div_le (m := X) (n := p ^ 2) (α := ℚ)
      linarith
    have hsplit : ∑ p ∈ P, (2 * ((X : ℚ) / ((p : ℚ) ^ 2) + 1)) =
        2 * (X : ℚ) * (∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2) + 2 * (P.card : ℚ) := by
      have : ∀ p ∈ P, (2 : ℚ) * ((X : ℚ) / (p : ℚ) ^ 2 + 1) =
          2 * (X : ℚ) * (1 / (p : ℚ) ^ 2) + 2 := fun p _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have hrec : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / 4 := by
      have hle1 : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2 ≤
          ∑ p ∈ (Finset.Icc 1 K).image (fun i : ℕ => 2 * i + 1), (1 : ℚ) / ((p : ℕ) : ℚ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity)
      have hinj : Set.InjOn (fun i : ℕ => 2 * i + 1) (Finset.Icc 1 K : Set ℕ) := by
        intro i _ j _ h
        dsimp only at h
        omega
      rw [Finset.sum_image hinj] at hle1
      exact hle1.trans (odd_sq_recip_sum_lt_quarter K)
    have hKQ : (P.card : ℚ) ≤ (X : ℚ) / 20 := by
      have h1 : (P.card : ℚ) ≤ (K : ℚ) := by exact_mod_cast hP_card
      have h2 : (K : ℚ) ≤ (X : ℚ) / 20 := by
        exact_mod_cast Nat.cast_div_le (m := X) (n := 20) (α := ℚ)
      exact h1.trans h2
    have hX0 : (0 : ℚ) ≤ X := Nat.cast_nonneg X
    rw [hsplit] at h1Q
    nlinarith
  have h5Q : (5 * SmallBad.card : ℚ) ≤ (3 * X : ℚ) := by linarith
  exact_mod_cast h5Q


open Filter Finset

private theorem eventually_few_primes :
    ∃ B : ℕ, ∀ N ≥ B, 40 * (Nat.primesLE N).card ≤ N := by
  have h := (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num)).filter_mono
    (show Filter.map (fun n : ℕ => (n : ℝ)) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (40 * (Real.log 4 + 1))
  apply Filter.eventually_atTop.mp
  filter_upwards [h, hlog, eventually_ge_atTop (1:ℕ)] with n hu hl hn
  change (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ) ≤ _ at hu
  rw [Nat.floor_natCast] at hu
  change 40 * (Real.log 4 + 1) ≤ Real.log (n:ℝ) at hl
  have h0 : 0 < Real.log (n : ℝ) := by linarith [Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]
  have hh := (le_div_iff₀ h0).mp hu
  have hp : (0:ℝ) ≤ Nat.primeCounting n := by positivity
  have hc : 0 < Real.log 4 + 1 := by linarith [Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]
  rw [Nat.primesLE_card_eq_primeCounting]
  suffices z : (40:ℝ) * Nat.primeCounting n ≤ n by exact_mod_cast z
  by_contra! hbad
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hl), mul_pos hc (sub_pos.mpr hbad)]

private theorem uniform : OMA.R_oeis_a076043_R1_H2_R1.H1 := by
  classical
  obtain ⟨B, hB⟩ := eventually_few_primes
  refine ⟨max 200 B, ?_⟩
  intro n hn m hm hsf
  have hn200 : 200 ≤ n := le_trans (le_max_left ..) hn
  obtain ⟨hm2, hmn⟩ := mem_Icc.mp hm
  let X := 256*n
  let I := Icc (n+2) X
  let small := I.filter (fun t => ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ X / 10 ∧ p^2 ∣ (2*t)^2-m)
  let P := (Nat.primesLE (2*X)).filter (fun p => X/10 < p)
  let bad := fun p => I.filter fun t => p^2 ∣ (2*t)^2-m
  let large := P.biUnion bad
  let good := I \ (small ∪ large)
  have hT : ∀ t, n+2 ≤ t → m < (2*t)^2 := by intro t ht; nlinarith
  have hs : 5*small.card ≤ 3*X := small_bad_bound hsf hT
  have hlarge : large.card ≤ 2*P.card := by
    calc large.card ≤ ∑ p ∈ P, (bad p).card := card_biUnion_le
         _ ≤ ∑ _p ∈ P, 2 := by
           apply sum_le_sum
           intro p hp
           obtain ⟨hpL, hpX⟩ := mem_filter.mp hp
           obtain ⟨hpBound,hpPrime⟩ := Nat.mem_primesLE.mp hpL
           have hXX : 200 ≤ X := by dsimp [X]; omega
           have hp20 : 20 ≤ p := by omega
           have hp0 : X < p^2 := by nlinarith [show X < 10*p by omega]
           simpa [bad, I, Nat.div_eq_of_lt hp0] using
             (card_filter_prime_sq_le (X := X) hsf hpPrime (by omega) hT)
         _ = _ := by simp [Nat.mul_comm]
  have hP : P.card ≤ (Nat.primesLE (2*X)).card := card_le_card (filter_subset ..)
  have hπ := hB (2*X) (by dsimp [X]; have := le_trans (le_max_right 200 B) hn; omega)
  have hI : I.card = X + 1 - (n+2) := by simp [I, Nat.card_Icc]
  have hg : 5*n ≤ good.card := by
    have hu := card_union_le small large
    have hh := card_le_card_sdiff_add_card (s := I) (t := small ∪ large)
    change I.card ≤ good.card + (small ∪ large).card at hh
    dsimp only [X] at *
    omega
  apply hg.trans
  apply card_le_card_of_injOn (fun t => (2*t)^2-m)
  · intro t ht
    obtain ⟨hti, hnBad⟩ := mem_sdiff.mp (show t ∈ good from ht)
    obtain ⟨htlo, hthi⟩ := mem_Icc.mp hti
    have hmt := hT t htlo
    have heq := Nat.sub_add_cancel hmt.le
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by nlinarith, ?_⟩, ?_, ⟨2*t, by nlinarith⟩⟩
    · change (2*t)^2 - m ≤ (512*n)^2
      have hle := Nat.pow_le_pow_left (show 2*t ≤ 512*n by dsimp [X] at hthi; omega) 2
      omega
    · rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hd
      have hdiv : p^2 ∣ (2*t)^2-m := by simpa [pow_two] using hd
      have hne : p ≠ 2 := fun he => prime_sq_dvd_sub_not_two hsf hmt (he ▸ hdiv)
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      apply hnBad
      by_cases hsmall : p ≤ X/10
      · exact mem_union_left _ (mem_filter.mpr ⟨hti,p,hp,hp3,hsmall,hdiv⟩)
      · have hsq := Nat.le_of_dvd (Nat.sub_pos_of_lt hmt) hdiv
        have hpX : p ≤ 2*X := by
          by_contra! hgt
          have hlt := Nat.pow_lt_pow_left (show 2*t < p by omega) (by decide : (2:ℕ) ≠ 0)
          omega
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpX,hp⟩, by omega⟩,
           mem_filter.mpr ⟨hti,hdiv⟩⟩)
  · intro t ht u hu he
    have htm := hT t (mem_Icc.mp (mem_sdiff.mp (show t ∈ good from ht)).1).1
    have hum := hT u (mem_Icc.mp (mem_sdiff.mp (show u ∈ good from hu)).1).1
    change (2*t)^2-m = (2*u)^2-m at he
    have hh : (2*t)^2 = (2*u)^2 := by omega
    rcases lt_trichotomy t u with h|h|h
    · have := Nat.pow_lt_pow_left (show 2*t < 2*u by omega) (by decide : (2:ℕ) ≠ 0)
      omega
    · exact h
    · have := Nat.pow_lt_pow_left (show 2*u < 2*t by omega) (by decide : (2:ℕ) ≠ 0)
      omega

end SquareNeighborSieve

theorem OMA.solution : OMA.R_oeis_a076043_R1_H2_R1.H1 := SquareNeighborSieve.uniform
