import OMAStatements.S_mo_401809

-- Problem: mo-401809 (statement written in this run, statements/mo-401809.lean)
-- Credit: @julianibarz

namespace OMA.S_mo_401809

private theorem protoPrime_iff_minFac (S : Set ℕ) :
    (∃ f, ProtoPrime S f) ↔ ∀ B : ℕ, ∃ s ∈ S, 1 < s ∧ B < s.minFac := by
  constructor
  · rintro ⟨f, hf, hmem, hcoprime⟩ B
    by_contra! h
    have hgt (i : ℕ) : 1 < f (i + 2) := by
      have h₀ := hf (show 0 < 1 by omega)
      have h₁ := hf (show 1 < i + 2 by omega)
      omega
    let p (i : ℕ) := (f (i + 2)).minFac
    have hcard : (Finset.range (B + 2)).card ≤ (Finset.range (B + 1)).card := by
      apply Finset.card_le_card_of_injOn p
      · intro i _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h _ (hmem _) (hgt i)))
      · intro i _ j _ hp
        by_contra hij
        have hindices : i + 2 ≠ j + 2 := by omega
        have hprime : (p i).Prime := Nat.minFac_prime (ne_of_gt (hgt i))
        have hleft : p i ∣ f (i + 2) := Nat.minFac_dvd _
        have hright : p i ∣ f (j + 2) := by
          rw [hp]
          exact Nat.minFac_dvd _
        exact Nat.not_coprime_of_dvd_of_dvd hprime.one_lt hleft hright (hcoprime hindices)
    simp at hcard
  · intro h
    choose g hgS hg₁ hgB using h
    let r : ℕ → ℕ := Nat.rec 1 (fun _ v => g v)
    have hr : StrictMono r := strictMono_nat_of_lt_succ fun n =>
      (hgB (r n)).trans_le (Nat.minFac_le (by have := hg₁ (r n); omega))
    refine ⟨fun n => r (n + 1), ?_, fun n => hgS (r n), ?_⟩
    · intro i j hij
      exact hr (Nat.add_lt_add_right hij 1)
    · have hpair {i j : ℕ} (hij : i < j) : (r (i + 1)).Coprime (r (j + 1)) := by
        have hi : 1 < r (i + 1) := hg₁ (r i)
        have hj : r j < (r (j + 1)).minFac := hgB (r j)
        exact (Nat.coprime_of_lt_minFac (ne_of_gt (Nat.zero_lt_one.trans hi))
          ((hr.monotone (Nat.succ_le_of_lt hij)).trans_lt hj)).symm
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpair hlt
      · exact (hpair hgt).symm

private theorem primeSquare_protoPrime : ProtoPrime squaresAndSuccessors primeSquare := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hprime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  refine ⟨(Nat.pow_left_strictMono (by decide : 2 ≠ 0)).comp hmono, ?_, ?_⟩
  · intro i
    exact ⟨Nat.nth Nat.Prime i, Or.inl rfl⟩
  · intro i j hij
    exact Nat.coprime_pow_primes 2 2 (hprime i) (hprime j) (hmono.injective.ne hij)

private theorem prime_mem_squaresAndSuccessors (p : ℕ) (hp : p.Prime) :
    p ∈ squaresAndSuccessors ↔ ∃ n : ℕ, p = n ^ 2 + 1 := by
  constructor
  · rintro ⟨n, hn | hn⟩
    · exact (hp.prime.not_isSquare ⟨n, hn.trans (pow_two n)⟩).elim
    · exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Or.inr hn⟩

private theorem count_primeSquares (X : ℕ) :
    countUpTo (Set.range primeSquare) X = X.sqrt.primeCounting := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting]
  unfold countUpTo
  symm
  refine Finset.card_bij (fun p _ => p ^ 2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_sqrt'.mp hle)), ?_⟩
    obtain ⟨i, hi⟩ : p ∈ Set.range (Nat.nth Nat.Prime) := by
      rwa [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
    exact ⟨i, congrArg (fun q : ℕ => q ^ 2) hi⟩
  · intro p _ q _ hpq
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hpq
  · intro q hq
    obtain ⟨hqX, i, rfl⟩ := Finset.mem_filter.mp hq
    refine ⟨Nat.nth Nat.Prime i, Nat.mem_primesLE.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Nat.le_sqrt'.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hqX))
    · exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

open Filter Real

private theorem eventually_primeCounting_lower :
    ∀ᶠ x : ℝ in atTop, (log 2 * x / 2) / log x ≤ (⌊x⌋₊.primeCounting : ℝ) := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlog : Tendsto (fun x : ℝ => log (x + 2) / x) atTop (nhds 0) := by
    have h := (tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id)
    simpa [Function.comp_def] using h
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    hlog.eventually_le_const (show 0 < log 2 / 4 by positivity)] with x hx hsmall
  have hx₁ : 1 < x := by linarith
  have hsmall' := (div_le_iff₀ (show 0 < x by linarith)).mp hsmall
  refine (div_le_div_of_nonneg_right ?_ (log_pos hx₁).le).trans (Chebyshev.pi_ge' hx₁)
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) hlog2.le]

private theorem eventually_primeCounting_sqrt :
    ∀ᶠ X : ℕ in atTop,
      log 2 * (sqrt X / log X) ≤ (X.sqrt.primeCounting : ℝ) ∧
      (X.sqrt.primeCounting : ℝ) ≤ (2 * (log 4 + 1)) * (sqrt X / log X) := by
  have ht : Tendsto (fun X : ℕ => sqrt (X : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlower := ht.eventually eventually_primeCounting_lower
  have hupper := ht.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  filter_upwards [hlower, hupper] with X h₁ h₂
  simp only [nat_floor_real_sqrt_eq_nat_sqrt, log_sqrt (Nat.cast_nonneg X),
    div_div_eq_mul_div] at h₁ h₂
  constructor
  · convert h₁ using 1
    ring
  · convert h₂ using 1
    ring

end OMA.S_mo_401809

open OMA.S_mo_401809

theorem OMA.solution : type_of% @OMA.S_mo_401809.main := by
  refine ⟨protoPrime_iff_minFac, primeSquare_protoPrime, prime_mem_squaresAndSuccessors,
    count_primeSquares, ?_⟩
  filter_upwards [eventually_primeCounting_sqrt] with X h
  rw [count_primeSquares]
  exact h
