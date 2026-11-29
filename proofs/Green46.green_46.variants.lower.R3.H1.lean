import OMAReductions.R_Green46_green_46_variants_lower_R3

/-! A prime-residue cover has length strictly less than the primorial.
This shortens @Stackcalw's proof (PR 55764), based on the Formal Conjectures Authors'
`Erdos687.lt_primorial_of_isCoveredByResidues` (Apache-2.0). The use of the original
residues followed by a shift of one also occurs in `plby/lean-proofs`,
`Erdos4.Tilted.residueCover_length_lt_modulus`. -/

theorem OMA.solution : OMA.R_Green46_green_46_variants_lower_R3.H1 := by
  rintro x y ⟨a, cover⟩
  by_contra! h
  have hn : ∀ p ∈ x.primesLE, id p ≠ 0 :=
    fun _ hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have hc : Set.Pairwise (x.primesLE : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr
  let k := Nat.chineseRemainderOfFinset a id x.primesLE hn hc
  have hk : (k : ℕ) < ∏ p ∈ x.primesLE, p := Nat.chineseRemainderOfFinset_lt_prod a id hn hc
  obtain ⟨p, hpx, hp, hcover⟩ := cover (k+1) (Finset.mem_Icc.mpr
    ⟨Nat.succ_pos _, (Nat.succ_le_of_lt hk).trans h⟩)
  have eqn : (k : ℕ) ≡ k+1 [MOD p] :=
    (k.2 p (Nat.mem_primesLE.mpr ⟨hpx, hp⟩)).trans hcover.symm
  exact hp.not_dvd_one (by simpa using (Nat.modEq_iff_dvd' (Nat.le_succ (k : ℕ))).mp eqn)
