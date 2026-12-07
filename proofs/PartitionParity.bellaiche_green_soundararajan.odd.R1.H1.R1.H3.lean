import OMAReductions.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1

/-!
Step `PartitionParity.bellaiche_green_soundararajan.odd.R1.H1.R1.H3`:
elementary squarefree sieve density along the progression `24 * k + 23` on dyadic blocks `[K, 2K)`.

Credit: @kili1.
-/

namespace PartitionParityBGSH3

open scoped Classical BigOperators

/-- Any prime dividing `24 * k + 23` is at least `5`. -/
lemma prime_ge_five_of_dvd_prog {k p : ℕ} (hp : p.Prime) (hdvd : p ∣ 24 * k + 23) : 5 ≤ p := by
  have h2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hdvd
    omega
  have h3 : p ≠ 3 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hdvd
    omega
  have h4 : p ≠ 4 := by
    rintro rfl
    exact absurd hp (by decide)
  have hge2 : 2 ≤ p := hp.two_le
  omega

/-- Every prime `p ≥ 5` is coprime to `24`. -/
lemma coprime_24_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime p 24 := by
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr ?_
  intro hdvd
  have hle : p ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  have hcheck : ∀ q : Fin 25, q.val.Prime → 5 ≤ q.val → ¬ q.val ∣ 24 := by decide
  exact hcheck ⟨p, by omega⟩ hp hp5 hdvd

/-- A non-squarefree value `24 * k + 23` (`k < 2 * K`) is divisible by `p ^ 2` for some prime
`5 ≤ p ≤ Nat.sqrt (48 * K + 23)`. -/
lemma exists_prime_sq_dvd {K k : ℕ} (hk : k < 2 * K) (hnsq : ¬ Squarefree (24 * k + 23)) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ≤ Nat.sqrt (48 * K + 23) ∧ p ^ 2 ∣ 24 * k + 23 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  obtain ⟨p, hp, hpp⟩ := hnsq
  have hp2 : p ^ 2 ∣ 24 * k + 23 := by simpa [sq] using hpp
  have hp1 : p ∣ 24 * k + 23 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2
  have hp5 : 5 ≤ p := prime_ge_five_of_dvd_prog hp hp1
  have hle : p ^ 2 ≤ 48 * K + 23 := by
    have hpos : 0 < 24 * k + 23 := by omega
    have h1 := Nat.le_of_dvd hpos hp2
    omega
  exact ⟨p, hp, hp5, Nat.le_sqrt.mpr (by simpa [sq] using hle), hp2⟩

/-- For each prime `p ≥ 5`, at most `K / p ^ 2 + 1` indices `k ∈ [K, 2K)` satisfy `p ^ 2 ∣ 24k + 23`. -/
lemma card_bad_for_prime (K p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((Finset.Ico K (2 * K)).filter (fun k => p ^ 2 ∣ 24 * k + 23)).card ≤ K / p ^ 2 + 1 := by
  let S := (Finset.Ico K (2 * K)).filter (fun k => p ^ 2 ∣ 24 * k + 23)
  have hp2pos : 0 < p ^ 2 := by positivity
  have hcop : Nat.Coprime (p ^ 2) 24 := (coprime_24_of_prime_ge_five hp hp5).pow_left 2
  have hmaps : Set.MapsTo (fun k => (k - K) / p ^ 2) (S : Set ℕ) (Finset.range (K / p ^ 2 + 1) : Set ℕ) := by
    intro k hk
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Ico] at hk
    simp only [Finset.mem_coe, Finset.mem_range]
    have hlt : k - K ≤ K := by omega
    have hdiv : (k - K) / p ^ 2 ≤ K / p ^ 2 := Nat.div_le_div_right hlt
    omega
  have hinj : Set.InjOn (fun k => (k - K) / p ^ 2) (S : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Ico] at ha hb
    have hstep : ∀ x y : ℕ, K ≤ x → x ≤ y →
        p ^ 2 ∣ 24 * x + 23 → p ^ 2 ∣ 24 * y + 23 →
        (x - K) / p ^ 2 = (y - K) / p ^ 2 → x = y := by
      intro x y hx hxy hdx hdy hdiv
      have hdiff : p ^ 2 ∣ 24 * (y - x) := by
        have hsub : (24 * y + 23) - (24 * x + 23) = 24 * (y - x) := by omega
        rw [← hsub]
        exact Nat.dvd_sub hdy hdx
      have hdvd : p ^ 2 ∣ y - x := hcop.dvd_of_dvd_mul_left hdiff
      obtain ⟨t, ht⟩ := hdvd
      have hyK : y - K = (x - K) + p ^ 2 * t := by omega
      rw [hyK, Nat.add_mul_div_left _ _ hp2pos] at hdiv
      have ht0 : t = 0 := by omega
      rw [ht0, mul_zero] at ht
      omega
    rcases le_total a b with hle | hle
    · exact hstep a b ha.1.1 hle ha.2 hb.2 hab
    · exact (hstep b a hb.1.1 hle hb.2 ha.2 hab.symm).symm
  have hle := Finset.card_le_card_of_injOn (fun k => (k - K) / p ^ 2) hmaps hinj
  simpa using hle

/-- Telescoping rational bound on the tail sum of inverse squares starting at `5`. -/
lemma sum_inv_sq_tail (n : ℕ) :
    (∑ d ∈ Finset.Icc 5 (n + 4), (1 : ℚ) / (d : ℚ) ^ 2) ≤ (1 : ℚ) / 4 - 1 / (n + 4 : ℚ) := by
  induction n with
  | zero =>
    have hempty : Finset.Icc 5 (0 + 4) = ∅ := by decide
    rw [hempty]
    norm_num
  | succ n ih =>
    have hsplit : Finset.Icc 5 (n + 1 + 4) = insert (n + 5) (Finset.Icc 5 (n + 4)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 5 ∉ Finset.Icc 5 (n + 4) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hpos1 : (0 : ℚ) < (n + 4 : ℚ) := by positivity
    have hpos2 : (0 : ℚ) < (n + 5 : ℚ) := by positivity
    have hterm : (1 : ℚ) / ((n + 5 : ℕ) : ℚ) ^ 2 ≤ 1 / (n + 4 : ℚ) - 1 / (n + 5 : ℚ) := by
      push_cast
      rw [div_sub_div _ _ hpos1.ne' hpos2.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hcast : ((n + 1 + 4 : ℕ) : ℚ) = (n + 5 : ℚ) := by push_cast; ring
    have hcast' : ((n + 1 : ℕ) : ℚ) + 4 = (n + 5 : ℚ) := by push_cast; ring
    rw [hcast']
    linarith

lemma sum_inv_sq_le_quarter (M : ℕ) :
    (∑ d ∈ Finset.Icc 5 M, (1 : ℚ) / (d : ℚ) ^ 2) ≤ (1 : ℚ) / 4 := by
  by_cases hM : M < 5
  · have hempty : Finset.Icc 5 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty]
    norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, M = n + 4 := ⟨M - 4, by omega⟩
    have h := sum_inv_sq_tail n
    have hpos : (0 : ℚ) ≤ 1 / (n + 4 : ℚ) := by positivity
    linarith

/-- Full proof of `H3` with explicit threshold `K₀ = 1024`. -/
theorem solve_h3 : OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1.H3 := by
  refine ⟨1024, fun K hK => ?_⟩
  let I := Finset.Ico K (2 * K)
  let good := I.filter (fun k => Squarefree (24 * k + 23))
  let bad := I.filter (fun k => ¬ Squarefree (24 * k + 23))
  let M := Nat.sqrt (48 * K + 23)
  let P := (Finset.Icc 5 M).filter Nat.Prime
  have hpart : good.card + bad.card = K := by
    have hdisj : Disjoint good bad := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : good ∪ bad = I := Finset.filter_union_filter_not_eq (fun k => Squarefree (24 * k + 23)) I
    have h1 : good.card + bad.card = I.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hI : I.card = K := by simp [I]; omega
    exact h1.trans hI
  have hsub : bad ⊆ P.biUnion (fun p => I.filter (fun k => p ^ 2 ∣ 24 * k + 23)) := by
    intro k hk
    simp only [bad, I, Finset.mem_filter, Finset.mem_Ico] at hk
    obtain ⟨p, hp, hp5, hpM, hpdvd⟩ := exists_prime_sq_dvd hk.1.2 hk.2
    rw [Finset.mem_biUnion]
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpM⟩, hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hk.1, hpdvd⟩⟩
  have hbad_le_sum : bad.card ≤ ∑ d ∈ Finset.Icc 5 M, (K / d ^ 2 + 1) := by
    calc bad.card
        ≤ (P.biUnion (fun p => I.filter (fun k => p ^ 2 ∣ 24 * k + 23))).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P, (I.filter (fun k => p ^ 2 ∣ 24 * k + 23)).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, (K / p ^ 2 + 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := Finset.mem_filter.mp hp
          exact card_bad_for_prime K p hp'.2 (Finset.mem_Icc.mp hp'.1).1
      _ ≤ ∑ d ∈ Finset.Icc 5 M, (K / d ^ 2 + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hM_bound : 4 * M ≤ K := by
    have hsq : M ^ 2 ≤ 48 * K + 23 := by simpa [sq] using Nat.sqrt_le (48 * K + 23)
    nlinarith
  have hcard_Icc : (Finset.Icc 5 M).card ≤ M := by
    rw [Nat.card_Icc]
    omega
  have hbad_rat : (bad.card : ℚ) ≤ (K : ℚ) / 2 := by
    have h1 : (bad.card : ℚ) ≤ ∑ d ∈ Finset.Icc 5 M, (((K / d ^ 2 : ℕ) : ℚ) + 1) := by
      exact_mod_cast hbad_le_sum
    have h2 : ∑ d ∈ Finset.Icc 5 M, (((K / d ^ 2 : ℕ) : ℚ) + 1) ≤
        ∑ d ∈ Finset.Icc 5 M, ((K : ℚ) / (d : ℚ) ^ 2 + 1) := by
      refine Finset.sum_le_sum fun d _ => ?_
      have hdiv : ((K / d ^ 2 : ℕ) : ℚ) ≤ (K : ℚ) / ((d ^ 2 : ℕ) : ℚ) := Nat.cast_div_le
      push_cast at hdiv
      linarith
    have hsum_split : ∑ d ∈ Finset.Icc 5 M, ((K : ℚ) / (d : ℚ) ^ 2 + 1) =
        (K : ℚ) * (∑ d ∈ Finset.Icc 5 M, (1 : ℚ) / (d : ℚ) ^ 2) + ((Finset.Icc 5 M).card : ℚ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    have htail : (K : ℚ) * (∑ d ∈ Finset.Icc 5 M, (1 : ℚ) / (d : ℚ) ^ 2) ≤ (K : ℚ) / 4 := by
      have ht := sum_inv_sq_le_quarter M
      have hK0 : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg K
      nlinarith
    have hcard_q : ((Finset.Icc 5 M).card : ℚ) ≤ (K : ℚ) / 4 := by
      have hle1 : ((Finset.Icc 5 M).card : ℚ) ≤ (M : ℚ) := by exact_mod_cast hcard_Icc
      have hle2 : 4 * (M : ℚ) ≤ (K : ℚ) := by exact_mod_cast hM_bound
      linarith
    linarith
  have h2bad : 2 * bad.card ≤ K := by
    have : (2 * bad.card : ℚ) ≤ (K : ℚ) := by linarith
    exact_mod_cast this
  change K ≤ 2 * good.card
  omega

end PartitionParityBGSH3

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1.H3 :=
  PartitionParityBGSH3.solve_h3
