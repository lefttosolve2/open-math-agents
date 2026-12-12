import OMAStatements.S_mo_52643
import Mathlib

/-!
Let `A = rho g`, `m` the order of `g`, `B = -A` (so `B^(2m) = 1`), `S = sum_{k<2m} B^k` and
`P = S / (2m)`.  Then `B S = S B = S`, `P` is idempotent, and `A P = P A = -P`.
`N` is the rank of `P`: the trace of an idempotent is its rank, which gives the first formula.
Put `Q = 1 - 2P` and `C = A Q = A + 2P`.  Then `Q^2 = 1`, `A = C Q`, `det Q = (-1)^N`
(conjugate `P` to `id × 0`), and `det C = 1`: `C^(2m) = 1` and `C` has no eigenvalue `-1`, hence
no real eigenvalue `≤ 0`, so `t ↦ det ((1-t) + t C)` does not vanish on `[0,1]` and `det C > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_52643.main := by
  intro G _ _ n ρ g
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = orderOf g := ⟨_, rfl⟩
  have hm : 0 < m := by
    rw [hmdef]
    exact orderOf_pos g
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A = ((ρ g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := ⟨_, rfl⟩
  have hρk : ∀ k : ℕ, ((ρ (g ^ k) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = A ^ k := by
    intro k
    rw [map_pow, Units.val_pow_eq_pow_val, hA]
  have hAm : A ^ m = 1 := by
    rw [← hρk m, hmdef, pow_orderOf_eq_one, map_one, Units.val_one]
  have hc : (2 * (m : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  obtain ⟨B, hBdef⟩ : ∃ B : Matrix (Fin n) (Fin n) ℝ, B = -A := ⟨_, rfl⟩
  have hB : B ^ (2 * m) = 1 := by
    rw [hBdef, Even.neg_pow (even_two_mul m), mul_comm, pow_mul, hAm, one_pow]
  have hBk : ∀ k : ℕ, B ^ k = ((-1 : ℝ) ^ k) • A ^ k := by
    intro k
    rw [hBdef, ← neg_one_smul ℝ A, smul_pow]
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin n) (Fin n) ℝ, S = ∑ k ∈ Finset.range (2 * m), B ^ k :=
    ⟨_, rfl⟩
  have hBS : B * S = S := by
    have h := mul_geom_sum B (2 * m)
    rw [hB, sub_self, sub_mul, one_mul, sub_eq_zero, ← hS] at h
    exact h
  have hSB : S * B = S := by
    have h := geom_sum_mul B (2 * m)
    rw [hB, sub_self, mul_sub, mul_one, sub_eq_zero, ← hS] at h
    exact h
  have hBkS : ∀ k : ℕ, B ^ k * S = S := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => rw [pow_succ, mul_assoc, hBS, ih]
  have hSS : S * S = (2 * (m : ℝ)) • S := by
    nth_rewrite 1 [hS]
    rw [Finset.sum_mul, Finset.sum_congr rfl (fun k _ => hBkS k), Finset.sum_const,
      Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin n) (Fin n) ℝ, P = (2 * (m : ℝ))⁻¹ • S := ⟨_, rfl⟩
  have hSP : S = (2 * (m : ℝ)) • P := by
    rw [hP, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hPP : P * P = P := by
    rw [hP, smul_mul_assoc, mul_smul_comm, hSS, smul_smul (2 * (m : ℝ))⁻¹ (2 * (m : ℝ)),
      inv_mul_cancel₀ hc, one_smul]
  have hAP : A * P = -P := by
    have h : B * P = P := by rw [hP, mul_smul_comm, hBS]
    rw [hBdef, neg_mul] at h
    exact neg_eq_iff_eq_neg.mp h
  have hPA : P * A = -P := by
    have h : P * B = P := by rw [hP, smul_mul_assoc, hSB]
    rw [hBdef, mul_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  -- the sum formula
  have hsum : ∑ k ∈ Finset.range (2 * m),
      (-1 : ℝ) ^ k * Matrix.trace ((ρ (g ^ k) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      2 * (m : ℝ) * Matrix.trace P := by
    have h1 : Matrix.trace S = 2 * (m : ℝ) * Matrix.trace P := by
      rw [hSP, Matrix.trace_smul, smul_eq_mul]
    rw [← h1, hS, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hρk, hBk, Matrix.trace_smul, smul_eq_mul]
  -- the idempotent as a linear map
  obtain ⟨f, hfdef⟩ : ∃ f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), f = Matrix.toLin' P := ⟨_, rfl⟩
  have hidem : IsIdempotentElem f := by
    have h : f ∘ₗ f = f := by
      rw [hfdef, ← Matrix.toLin'_mul, hPP]
    exact h
  have hproj : LinearMap.IsProj (LinearMap.range f) f :=
    (LinearMap.isProj_range_iff_isIdempotentElem f).mpr hidem
  have htrP : Matrix.trace P = (Module.finrank ℝ (LinearMap.range f) : ℝ) := by
    rw [← Matrix.trace_toLin'_eq, ← hfdef]
    exact hproj.trace
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q = 1 - (P + P) := ⟨_, rfl⟩
  have hQQ : Q * Q = 1 := by
    have h : Q * Q = 1 + 4 • (P * P - P) := by
      rw [hQ]
      noncomm_ring
    rw [h, hPP, sub_self, smul_zero, add_zero]
  have hdetQ : Matrix.det Q = (-1 : ℝ) ^ Module.finrank ℝ (LinearMap.range f) := by
    obtain ⟨e, p, he, hp⟩ : ∃ (e : (↥(LinearMap.range f) × ↥(LinearMap.ker f)) ≃ₗ[ℝ] (Fin n → ℝ))
        (p : Module.End ℝ (↥(LinearMap.range f) × ↥(LinearMap.ker f))),
        f = e.conj p ∧ p = LinearMap.prodMap LinearMap.id 0 :=
      ⟨_, _, hproj.eq_conj_prodMap, rfl⟩
    have hg : LinearMap.prodMap (-LinearMap.id) LinearMap.id =
        (LinearMap.id : Module.End ℝ (↥(LinearMap.range f) × ↥(LinearMap.ker f))) - (p + p) := by
      rw [hp]
      exact LinearMap.ext fun z => Prod.ext
        (by
          show -z.1 = z.1 - (z.1 + z.1)
          abel)
        (by
          show z.2 = z.2 - (0 + 0)
          abel)
    have hl : Matrix.toLin' Q = LinearMap.id - (f + f) := by
      rw [hQ, map_sub, map_add, Matrix.toLin'_one, ← hfdef]
    have hr : e.conj (LinearMap.prodMap (-LinearMap.id) LinearMap.id) =
        LinearMap.id - (f + f) := by
      rw [hg]
      have h1 := map_sub e.conj LinearMap.id (p + p)
      have h2 := map_add e.conj p p
      rw [h2, ← he, LinearEquiv.conj_id] at h1
      exact h1
    have hQlin : Matrix.toLin' Q = e.conj (LinearMap.prodMap (-LinearMap.id) LinearMap.id) :=
      hl.trans hr.symm
    have hdc : LinearMap.det (e.conj (LinearMap.prodMap (-LinearMap.id) LinearMap.id)) =
        LinearMap.det (LinearMap.prodMap
          (-(LinearMap.id : ↥(LinearMap.range f) →ₗ[ℝ] ↥(LinearMap.range f)))
          (LinearMap.id : ↥(LinearMap.ker f) →ₗ[ℝ] ↥(LinearMap.ker f))) :=
      ((congrArg LinearMap.det (LinearEquiv.conj_apply e _)).trans
        (congrArg LinearMap.det (LinearMap.comp_assoc _ _ _))).trans (LinearMap.det_conj _ e)
    rw [← LinearMap.det_toLin', hQlin, hdc, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
      ← neg_one_smul ℝ (LinearMap.id : ↥(LinearMap.range f) →ₗ[ℝ] ↥(LinearMap.range f)),
      LinearMap.det_smul, LinearMap.det_id, mul_one]
  obtain ⟨C, hCdef⟩ : ∃ C : Matrix (Fin n) (Fin n) ℝ, C = A * Q := ⟨_, rfl⟩
  have hACQ : C * Q = A := by
    rw [hCdef, mul_assoc, hQQ, mul_one]
  have hC : C = A + (P + P) := by
    rw [hCdef, hQ, mul_sub, mul_one, mul_add, hAP]
    abel
  have hPC : P * C = P := by
    rw [hC, mul_add, mul_add, hPA, hPP]
    abel
  have hcomm : Commute A Q := by
    show A * Q = Q * A
    rw [hQ, mul_sub, sub_mul, mul_add, add_mul, hAP, hPA, mul_one, one_mul]
  have hCpow : C ^ (2 * m) = 1 := by
    rw [hCdef, hcomm.mul_pow, mul_comm 2 m, pow_mul, hAm, one_pow, one_mul, mul_comm m 2,
      pow_mul, pow_two, hQQ, one_pow]
  -- no real eigenvalue `≤ 0`
  have hZ : ∀ (l : ℝ) (v : Fin n → ℝ), l ≤ 0 → Matrix.mulVec C v = l • v → v = 0 := by
    intro l v hl hv
    by_contra hv0
    have hpow : ∀ j : ℕ, Matrix.mulVec (C ^ j) v = l ^ j • v := by
      intro j
      induction j with
      | zero => rw [pow_zero, pow_zero, Matrix.one_mulVec, one_smul]
      | succ j ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
          mul_comm]
    have h1 := hpow (2 * m)
    rw [hCpow, Matrix.one_mulVec] at h1
    have h2 : (1 - l ^ (2 * m)) • v = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    have h3 : l ^ (2 * m) = 1 := by
      rcases smul_eq_zero.mp h2 with h | h
      · linarith
      · exact absurd h hv0
    rw [pow_mul] at h3
    have hsq : l ^ 2 = 1 := (pow_eq_one_iff_of_nonneg (sq_nonneg l) hm.ne').mp h3
    have hfac : (l - 1) * (l + 1) = 0 := by linear_combination hsq
    have hl1 : l = -1 := by
      rcases mul_eq_zero.mp hfac with h | h
      · linarith
      · linarith
    rw [hl1, neg_one_smul] at hv
    have hPv : Matrix.mulVec P v = 0 := by
      have h4 : Matrix.mulVec P (Matrix.mulVec C v) = Matrix.mulVec P v := by
        rw [Matrix.mulVec_mulVec, hPC]
      rw [hv, Matrix.mulVec_neg] at h4
      have h5 : (2 : ℝ) • Matrix.mulVec P v = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h4]
        exact neg_add_cancel _
      rcases smul_eq_zero.mp h5 with h | h
      · exact absurd h two_ne_zero
      · exact h
    have hAv : Matrix.mulVec B v = v := by
      rw [hC, Matrix.add_mulVec, Matrix.add_mulVec, hPv, add_zero, add_zero] at hv
      rw [hBdef, Matrix.neg_mulVec, hv, neg_neg]
    have hBkv : ∀ j : ℕ, Matrix.mulVec (B ^ j) v = v := by
      intro j
      induction j with
      | zero => rw [pow_zero, Matrix.one_mulVec]
      | succ j ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hAv, ih]
    have hsumv : ∀ j : ℕ, Matrix.mulVec (∑ k ∈ Finset.range j, B ^ k) v = (j : ℝ) • v := by
      intro j
      induction j with
      | zero => rw [Finset.sum_range_zero, Matrix.zero_mulVec, Nat.cast_zero, zero_smul]
      | succ j ih =>
        rw [Finset.sum_range_succ, Matrix.add_mulVec, ih, hBkv, Nat.cast_succ, add_smul,
          one_smul]
    have hSv := hsumv (2 * m)
    rw [← hS, hSP, Matrix.smul_mulVec, hPv, smul_zero, Nat.cast_mul, Nat.cast_ofNat] at hSv
    rcases smul_eq_zero.mp hSv.symm with h | h
    · exact hc h
    · exact hv0 h
  have hdetCpos : 0 < Matrix.det C := by
    by_contra hneg
    rw [not_lt] at hneg
    have hcont : Continuous (fun t : ℝ =>
        Matrix.det ((1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • C)) := by
      fun_prop
    have hivt := intermediate_value_Icc' (zero_le_one' ℝ) hcont.continuousOn
    have hmem : (0 : ℝ) ∈ Set.Icc
        (Matrix.det ((1 - (1 : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : ℝ) • C))
        (Matrix.det ((1 - (0 : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (0 : ℝ) • C)) := by
      rw [sub_self, zero_smul, zero_add, one_smul, sub_zero, one_smul, zero_smul, add_zero,
        Matrix.det_one]
      exact ⟨hneg, zero_le_one⟩
    obtain ⟨t, ht, hdet⟩ := hivt hmem
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    have ht0 : t ≠ 0 := by
      intro h
      rw [h, sub_zero, one_smul, zero_smul, add_zero] at hv
      exact hv0 hv
    have h1 : t • Matrix.mulVec C v = (-(1 - t)) • v := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right hv
    have h2 : Matrix.mulVec C v = (t⁻¹ * -(1 - t)) • v := by
      calc Matrix.mulVec C v = t⁻¹ • (t • Matrix.mulVec C v) := (inv_smul_smul₀ ht0 _).symm
        _ = (t⁻¹ * -(1 - t)) • v := by rw [h1, smul_smul]
    exact hv0 (hZ _ v (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1)
      (by linarith [ht.2])) h2)
  have hdetC : Matrix.det C = 1 := by
    have h := congrArg Matrix.det hCpow
    rw [Matrix.det_pow, Matrix.det_one] at h
    exact (pow_eq_one_iff_of_nonneg hdetCpos.le (mul_ne_zero two_ne_zero hm.ne')).mp h
  refine ⟨Module.finrank ℝ (LinearMap.range f), ?_, ?_⟩
  · rw [← hmdef, hsum, htrP]
  · rw [← hA, ← hACQ, Matrix.det_mul, hdetC, one_mul, hdetQ]
