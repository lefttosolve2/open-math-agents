import OMAStatements.S_mo_491604

-- Credit: @oceancheol

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_491604.main := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, fun I hI => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := PadicInt.ideal_eq_span_pow_p hI
    rw [← PadicInt.ker_toZModPow]
    exact Finite.of_injective _ (RingHom.kerLift_injective (PadicInt.toZModPow (p := 2) n))
  · by_contra! halg
    have hp : Perfect (Set.univ : Set ℤ_[2]) := ⟨isClosed_univ, fun x _ => by
      rw [accPt_iff_frequently]
      have ht : Tendsto (fun n : ℕ => x + ((2 : ℕ) : ℤ_[2]) ^ n) atTop (𝓝 x) := by
        have h0 : Tendsto (fun n : ℕ => ((2 : ℕ) : ℤ_[2]) ^ n) atTop (𝓝 0) := by
          apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one; rw [PadicInt.norm_p]; norm_num
        simpa using h0.const_add x
      refine ht.frequently (Frequently.of_forall fun n => ⟨fun h => ?_, Set.mem_univ _⟩)
      have h0 : ((2 : ℕ) : ℤ_[2]) ^ n = 0 := add_left_cancel (h.trans (add_zero x).symm)
      have h2 : ((2 : ℕ) : ℤ_[2]) ≠ 0 := fun e => by
        have h6 := PadicInt.norm_p (p := 2); rw [e, norm_zero] at h6; norm_num at h6
      exact pow_ne_zero n h2 h0⟩
    obtain ⟨f, -, -, hf⟩ := hp.exists_nat_bool_injection ⟨0, Set.mem_univ _⟩
    have hc : Countable ℤ_[2] := Set.countable_univ_iff.mp <|
      (Set.eq_univ_of_forall fun x => not_not.mp (halg x)) ▸ Algebraic.countable ℤ ℤ_[2]
    have h1 := (Cardinal.mk_le_of_injective hf).trans Cardinal.mk_le_aleph0
    have h3 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
    rw [h3] at h1
    exact not_lt_of_ge h1 Cardinal.aleph0_lt_continuum
