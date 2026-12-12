import OMAReductions.R_mo_459066_R1

-- Step mo-459066.R1.H2: hypothesis H2 of reduction mo-459066.R1
-- Credit: @MatEE404
-- H2 := a global nonsquare that stays a nonsquare in the completions at finitely many places.
-- Proof: add one finite place v0 to S. By the Chinese remainder theorem pick y in the ring of
-- integers congruent to a uniformizer of v modulo v^2 for every v in the enlarged set; then y has
-- valuation exactly one at each of them. An element of odd valuation is no square in the
-- completion, and a global square would be one in the completion at v0.

open NumberField IsDedekindDomain

theorem OMA.solution : OMA.R_mo_459066_R1.H2 := by
  classical
  intro K _ _ S _
  obtain ⟨v0⟩ : Nonempty (HeightOneSpectrum (𝓞 K)) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K)
    exact ⟨⟨M, hM.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField K)⟩⟩
  let T := insert v0 S
  have hunif : ∀ v : HeightOneSpectrum (𝓞 K), ∃ π : 𝓞 K,
      v.intValuation π = WithZero.exp (-1 : ℤ) := fun v => v.intValuation_exists_uniformizer
  choose π hπ using hunif
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T)
    (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) (fun _ => 2) (fun v _ => v.prime)
    (fun v _ w _ h he => h (HeightOneSpectrum.ext he)) (fun v => π v.1)
  let a : K := algebraMap (𝓞 K) K y
  have hval : ∀ v ∈ T, v.valuation K a = WithZero.exp (-1 : ℤ) := by
    intro v hv
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    have h1 : y - π v ∈ v.asIdeal ^ 2 := hy v hv
    have hπ1 : π v ∈ v.asIdeal ^ 1 := by
      rw [← v.intValuation_le_pow_iff_mem, hπ]
      simp
    have hπ2 : π v ∉ v.asIdeal ^ 2 := by
      rw [← v.intValuation_le_pow_iff_mem, hπ, WithZero.exp_le_exp]
      omega
    have hy1 : y ∈ v.asIdeal ^ 1 := by
      have e : y = (y - π v) + π v := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right (by norm_num) h1) hπ1
    have hy2 : y ∉ v.asIdeal ^ 2 := by
      intro hm
      apply hπ2
      have e : π v = y - (y - π v) := by ring
      rw [e]
      exact Ideal.sub_mem _ hm h1
    rw [← v.intValuation_le_pow_iff_mem] at hy1 hy2
    have hne : v.intValuation y ≠ 0 := by
      intro h0
      apply hy2
      rw [h0]
      exact zero_le'
    rw [← WithZero.exp_log hne] at hy1 hy2 ⊢
    rw [WithZero.exp_le_exp] at hy1 hy2
    congr 1
    push_cast at hy1 hy2
    omega
  have hloc : ∀ v ∈ T, ∀ b : v.adicCompletion K,
      b ^ 2 ≠ algebraMap K (v.adicCompletion K) a := by
    intro v hv b hb
    let w : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ)) := Valued.v
    have hv' : w (algebraMap K (v.adicCompletion K) a) = WithZero.exp (-1 : ℤ) := by
      change Valued.v (a : v.adicCompletion K) = _
      rw [IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_coe, hval v hv]
    have hpow := congrArg w hb
    rw [map_pow, hv'] at hpow
    have hlog := congrArg (WithZero.log : WithZero (Multiplicative ℤ) → ℤ) hpow
    rw [WithZero.log_pow, WithZero.log_exp, two_nsmul] at hlog
    omega
  refine ⟨a, ?_, fun v hv => hloc v (Finset.mem_insert_of_mem hv)⟩
  intro b hb
  exact hloc v0 (Finset.mem_insert_self v0 S) (algebraMap K (v0.adicCompletion K) b)
    (by rw [← map_pow, hb])
