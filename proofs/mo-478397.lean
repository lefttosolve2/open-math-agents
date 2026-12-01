import OMAStatements.S_mo_478397

open MvPolynomial OMA.S_mo_478397

theorem polyFun_C2 {R : Type*} [CommRing R] (a : Fin 0 → R) (b : R) :
    polyFun (C 2 : MvPolynomial (Option (Fin 0)) ℤ) a b = 2 := by
  simp [polyFun]

theorem polyFun_Q {R : Type*} [CommRing R] (a : Fin 0 → R) (b : R) :
    polyFun (X none ^ 2 + X none + 1 : MvPolynomial (Option (Fin 0)) ℤ) a b = b ^ 2 + b + 1 := by
  simp [polyFun]

theorem zmod_ifp : ∀ n : ℕ, 0 < n →
    HasIFP ({C 2, X none ^ 2 + X none + 1} : Finset (MvPolynomial (Option (Fin 0)) ℤ)) (ZMod n) := by
  intro n hn a b1 hb1 b2 hb2
  simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, polyFun_C2, polyFun_Q] at hb1 hb2
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast hb1.1
  rw [CharP.cast_eq_zero_iff (ZMod n) n] at h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  interval_cases n
  · exact Subsingleton.elim _ _
  · have key : ∀ b : ZMod 2, b ^ 2 + b + 1 ≠ 0 := by decide
    exact absurd hb1.2 (key b1)

theorem gf_not_ifp :
    ¬ HasIFP ({C 2, X none ^ 2 + X none + 1} : Finset (MvPolynomial (Option (Fin 0)) ℤ))
      (GaloisField 2 2) := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]; norm_num
  have h2 : (2 : GaloisField 2 2) = 0 := by
    have := CharP.cast_eq_zero (GaloisField 2 2) 2
    exact_mod_cast this
  obtain ⟨w, hw0, hw1⟩ : ∃ w : GaloisField 2 2, w ≠ 0 ∧ w ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (GaloisField 2 2)) ⊆ {0, 1} := by
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp [hcon x hx]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, hcard] at this
    have := Finset.card_le_two (a := (0 : GaloisField 2 2)) (b := 1)
    omega
  have hw3 : w ^ 3 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one w hw0
    rwa [hcard] at this
  have hroot : w ^ 2 + w + 1 = 0 := by
    have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
      have : (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
      rw [this, hw3, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hw1
    · exact h
  intro hifp
  have hmem1 : w ∈ {b : GaloisField 2 2 | ∀ p ∈ ({C 2, X none ^ 2 + X none + 1} :
      Finset (MvPolynomial (Option (Fin 0)) ℤ)), polyFun p Fin.elim0 b = 0} := by
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, polyFun_C2, polyFun_Q]
    exact ⟨h2, hroot⟩
  have hmem2 : w + 1 ∈ {b : GaloisField 2 2 | ∀ p ∈ ({C 2, X none ^ 2 + X none + 1} :
      Finset (MvPolynomial (Option (Fin 0)) ℤ)), polyFun p Fin.elim0 b = 0} := by
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, polyFun_C2, polyFun_Q]
    refine ⟨h2, ?_⟩
    have : (w + 1) ^ 2 + (w + 1) + 1 = (w ^ 2 + w + 1) + 2 * (w + 1) := by ring
    rw [this, hroot, h2]; ring
  have := hifp Fin.elim0 hmem1 hmem2
  have : (1 : GaloisField 2 2) = 0 := by
    have h' : w + 1 - w = w - w := by rw [← this]
    simp at h'
  exact one_ne_zero this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478397.main) := by
  intro h
  exact gf_not_ifp (h 0 _ zmod_ifp 2 2 (by norm_num))
