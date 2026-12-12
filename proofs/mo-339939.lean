import OMAStatements.S_mo_339939

open OMA.S_mo_339939
open Polynomial
open scoped BigOperators

section

variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (C : CoxeterSystem M W)

private theorem length_lt_of_bruhat {u v : W} (huv : BruhatLE C u v) (hne : u ≠ v) :
    C.length u < C.length v := by
  obtain ⟨l, hl, rfl⟩ := C.exists_isReduced v
  obtain ⟨k, hkl, hk, rfl⟩ := huv l hl rfl
  rw [hk.eq, hl.eq]
  exact lt_of_le_of_ne hkl.length_le (fun h => hne (congrArg C.wordProd (hkl.eq_of_length h)))

private theorem mem_upper_iff (I : Set S) (u w z : W) :
    z ∈ upper C I u w ↔ Parabolic C I z ∧ BruhatLE C u z ∧ u ≠ z ∧ BruhatLE C z w := by
  classical
  unfold upper
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hz
    have hw := Classical.choose_spec (C.exists_isReduced w)
    obtain ⟨k, hkl, _, hk⟩ := hz.2.2.2 _ hw.1 hw.2.symm
    exact ⟨Finset.mem_image.mpr ⟨k, List.mem_toFinset.mpr (List.mem_sublists.mpr hkl), hk⟩, hz⟩

private theorem chainSum_eq_coeff (I : Set S) (R : W → W → ZPoly) (w : W)
    (P : W → ZPoly) (hP : IsKLColumn C I R w P) (n : ℕ) (u : W) (i : ℕ)
    (hu : Parabolic C I u) (huw : BruhatLE C u w)
    (hd : C.length w - C.length u ≤ n) :
    chainSum C I R w n u i = (P u).coeff i := by
  classical
  induction n generalizing u i with
  | zero =>
      have he : u = w := by
        by_contra h
        have := length_lt_of_bruhat C huw h
        omega
      subst u
      simp [chainSum, hP.diagonal, Polynomial.coeff_one]
  | succ n ih =>
      by_cases he : u = w
      · subst u
        simp [chainSum, hP.diagonal, Polynomial.coeff_one]
      · by_cases hi : 2 * i < C.length w - C.length u
        · have hsmall : i ≤ C.length w - C.length u := by omega
          have hreverse : (P u).coeff (C.length w - C.length u - i) = 0 := by
            apply hP.degreeBound u hu huw he
            omega
          have hInv := hP.inversion u hu huw he i
          rw [if_pos hsmall, hreverse] at hInv
          simp only [chainSum, he, if_false, hi, if_true]
          calc
            _ = -(∑ z ∈ upper C I u w, R u z * P z).coeff i := by
              congr 1
              simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul]
              apply Finset.sum_congr rfl
              intro z hz
              obtain ⟨hzI, huz, hne, hzw⟩ := (mem_upper_iff C I u w z).mp hz
              have hlt := length_lt_of_bruhat C huz hne
              have hzBound : C.length w - C.length z ≤ n := by omega
              apply Finset.sum_congr rfl
              intro ab _
              rw [ih z ab.2 hzI hzw hzBound]
            _ = (P u).coeff i := by linarith
        · simpa only [chainSum, he, if_false, hi] using (hP.degreeBound u hu huw he i hi).symm

private theorem charge_eq_zero_iff (a : ℤ) : charge a = 0 ↔ a = 0 := by
  by_cases h0 : a = 0 <;> by_cases h1 : a = 1 <;> simp [charge, h0, h1]

private theorem charge_eq_one_iff (a : ℤ) : charge a = 1 ↔ a = 1 := by
  by_cases h0 : a = 0
  · simp [charge, h0]
  · by_cases h1 : a = 1 <;> simp [charge, h0, h1]

private theorem score_one_iff (s : Finset ℕ) (a : ℕ → ℤ) :
    (∑ i ∈ s, charge (a i)) = 1 ↔
      ∃ r ∈ s, a r = 1 ∧ ∀ i ∈ s, i ≠ r → a i = 0 := by
  constructor
  · intro h
    have hex : ∃ r ∈ s, a r ≠ 0 := by
      by_contra! hzero
      have hs : (∑ i ∈ s, charge (a i)) = 0 :=
        Finset.sum_eq_zero fun i hi => (charge_eq_zero_iff _).mpr (hzero i hi)
      omega
    obtain ⟨r, hr, hnonzero⟩ := hex
    have hle : charge (a r) ≤ 1 := h ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (charge (a i))) hr
    have hr' : charge (a r) = 1 := by
      have hne : charge (a r) ≠ 0 := fun hz => hnonzero ((charge_eq_zero_iff _).mp hz)
      omega
    refine ⟨r, hr, (charge_eq_one_iff _).mp hr', fun i hi hir => ?_⟩
    have hs := Finset.sum_erase_add s (fun i => charge (a i)) hr
    have hzero : (∑ j ∈ s.erase r, charge (a j)) = 0 := by omega
    have hle : charge (a i) ≤ ∑ j ∈ s.erase r, charge (a j) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (charge (a j))) (Finset.mem_erase.mpr ⟨hir, hi⟩)
    exact (charge_eq_zero_iff _).mp (by omega)
  · rintro ⟨r, hr, hone, hzero⟩
    rw [Finset.sum_eq_single_of_mem r hr]
    · exact (charge_eq_one_iff _).mpr hone
    · intro i hi hir
      exact (charge_eq_zero_iff _).mpr (hzero i hi hir)

private theorem score_of_poly (p : ZPoly) (b : ℕ) (hb : ∀ i, b ≤ i → p.coeff i = 0) :
    (∃ r : ℕ, p = X ^ r) ↔ (∑ i ∈ Finset.range b, charge (p.coeff i)) = 1 := by
  rw [score_one_iff]
  constructor
  · rintro ⟨r, rfl⟩
    have hlt : r < b := by
      by_contra! hnot
      simpa using hb r hnot
    refine ⟨r, Finset.mem_range.mpr hlt, by simp, ?_⟩
    intro i _ hir
    simp [Polynomial.coeff_X_pow, hir]
  · rintro ⟨r, hr, hone, hzero⟩
    refine ⟨r, Polynomial.ext fun i => ?_⟩
    by_cases he : i = r
    · subst i
      simpa using hone
    · have hz : p.coeff i = 0 := by
        by_cases hlt : i < b
        · exact hzero i (Finset.mem_range.mpr hlt) he
        · exact hb i (Nat.le_of_not_gt hlt)
      simp [Polynomial.coeff_X_pow, he, hz]

end

theorem OMA.solution : type_of% @OMA.S_mo_339939.main := by
  classical
  intro S W _ M C I R u w P hu _ hP
  by_cases he : u = w
  · subst u
    exact iff_of_true ⟨0, by simpa using hP.diagonal⟩ (Or.inl rfl)
  · by_cases huw : BruhatLE C u w
    · have hb : ∀ i, (C.length w - C.length u + 1) / 2 ≤ i → (P u).coeff i = 0 := by
        intro i hi
        exact hP.degreeBound u hu huw he i (by omega)
      have hchain (i : ℕ) :=
        chainSum_eq_coeff C I R.val w P hP (C.length w - C.length u) u i hu huw le_rfl
      simpa only [monicPowerTest, he, false_or, huw, true_and, hchain] using
        score_of_poly (P u) ((C.length w - C.length u + 1) / 2) hb
    · refine iff_of_false ?_ ?_
      · rintro ⟨r, hr⟩
        rw [hP.offOrder u hu huw] at hr
        have h := congrArg (fun p : ZPoly => p.coeff r) hr
        simp at h
      · simp [monicPowerTest, he, huw]
