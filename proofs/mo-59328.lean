import OMAStatements.S_mo_59328

/-!
# Proof of MathOverflow 59328 (idempotents in A classify clopens away from the augmentation section)

In `PrimeSpectrum (Unitization k A)`, clopen sets are uniquely classified by idempotents
`e : Unitization k A` via `e ↦ basicOpen e` (`existsUnique_idempotent_basicOpen_eq_of_isClopen`).
Disjointness from the augmentation section `comap (Unitization.fstHom k A).toRingHom` says that
`e.fst` belongs to every prime ideal of `k`, hence lies in `nilradical k`; since `e.fst` is also
idempotent, `e.fst = 0`, so `e = Unitization.inr e.snd` with `IsIdempotentElem e.snd`.
-/

open PrimeSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_59328.main := by
  intro k A _ _ _ _ _ U
  constructor
  · rintro ⟨hU_clopen, hU_disj⟩
    obtain ⟨e, ⟨he_idem, hU_eq⟩, he_uniq⟩ :=
      existsUnique_idempotent_basicOpen_eq_of_isClopen hU_clopen
    have he_fst_idem : IsIdempotentElem e.fst := by
      have h := congrArg (Unitization.fstHom k A).toRingHom he_idem
      simpa [IsIdempotentElem] using h
    have he_fst_nil : IsNilpotent e.fst := by
      rw [nilpotent_iff_mem_prime]
      intro I hI
      have hnot : comap (Unitization.fstHom k A).toRingHom ⟨I, hI⟩ ∉ U :=
        hU_disj ⟨I, hI⟩
      rw [hU_eq] at hnot
      change ¬ (e ∉ (comap (Unitization.fstHom k A).toRingHom ⟨I, hI⟩).asIdeal) at hnot
      rw [not_not] at hnot
      exact hnot
    obtain ⟨n, hn⟩ := he_fst_nil
    have hpow : ∀ m : ℕ, e.fst ^ (m + 1) = e.fst := by
      intro m
      induction m with
      | zero => exact pow_one e.fst
      | succ m ih =>
        rw [pow_succ, ih]
        exact he_fst_idem
    have he_fst_zero : e.fst = 0 := by
      calc
        e.fst = e.fst ^ (n + 1) := (hpow n).symm
        _ = e.fst ^ n * e.fst := pow_succ e.fst n
        _ = 0 * e.fst := by rw [hn]
        _ = 0 := zero_mul _
    have he_eq_inr : e = Unitization.inr e.snd := by
      ext
      · simp [he_fst_zero]
      · simp
    have ha_idem : IsIdempotentElem e.snd := by
      apply Unitization.inr_injective (R := k) (A := A)
      rw [Unitization.inr_mul, ← he_eq_inr]
      exact he_idem
    refine ⟨e.snd, ⟨ha_idem, ?_⟩, ?_⟩
    · rw [← he_eq_inr]
      exact hU_eq
    · rintro b ⟨hb_idem, hUb⟩
      have hb_inr_idem : IsIdempotentElem (Unitization.inr b : Unitization k A) := by
        change (Unitization.inr b : Unitization k A) * Unitization.inr b = Unitization.inr b
        rw [← Unitization.inr_mul, hb_idem]
      have hbe : (Unitization.inr b : Unitization k A) = e :=
        he_uniq (Unitization.inr b) ⟨hb_inr_idem, hUb⟩
      rw [he_eq_inr] at hbe
      exact Unitization.inr_injective hbe
  · rintro ⟨a, ⟨ha_idem, rfl⟩, _⟩
    have he_idem : IsIdempotentElem (Unitization.inr a : Unitization k A) := by
      change (Unitization.inr a : Unitization k A) * Unitization.inr a = Unitization.inr a
      rw [← Unitization.inr_mul, ha_idem]
    refine ⟨?_, ?_⟩
    · refine isClopen_basicOpen_of_mul_add (Unitization.inr a) (1 - Unitization.inr a) ?_ ?_
      · rw [mul_sub, mul_one, he_idem, sub_self]
      · exact add_sub_cancel _ _
    · intro p hmem
      apply hmem
      change (Unitization.fstHom k A).toRingHom (Unitization.inr a) ∈ p.asIdeal
      simp
