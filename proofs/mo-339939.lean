import OMAStatements.S_mo_339939
import Mathlib

-- Problem: mo-339939
-- Upstream: https://mathoverflow.net/questions/339939
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.mo339939_len {S W : Type*} [Group W] {M : CoxeterMatrix S} (C : CoxeterSystem M W)
    {u v : W} (h : OMA.S_mo_339939.BruhatLE C u v) :
    C.length u ≤ C.length v ∧ (C.length v ≤ C.length u → u = v) := by
  obtain ⟨l, hl, hv⟩ := C.exists_isReduced v
  obtain ⟨k, hk, hkr, hu⟩ := h l hl hv.symm
  have h1 : C.length u = k.length := by rw [← hu]; exact hkr
  have h2 : C.length v = l.length := by rw [hv]; exact hl
  refine ⟨by rw [h1, h2]; exact hk.length_le, fun hle => ?_⟩
  have : k = l := hk.eq_of_length_le (by omega)
  rw [← hu, hv, this]

theorem OMA.mo339939_col {S W : Type*} [Group W] {M : CoxeterMatrix S} (C : CoxeterSystem M W)
    (I : Set S) (R : W → W → Polynomial ℤ) (w : W) (P : W → Polynomial ℤ)
    (hP : OMA.S_mo_339939.IsKLColumn C I R w P) :
    ∀ n : ℕ, ∀ z : W, OMA.S_mo_339939.Parabolic C I z → OMA.S_mo_339939.BruhatLE C z w →
      C.length w - C.length z ≤ n →
      ∀ i, OMA.S_mo_339939.chainSum C I R w n z i = (P z).coeff i := by
  classical
  intro n
  induction n with
  | zero =>
    intro z hz hzw hn i
    have hzw' := (OMA.mo339939_len C hzw).2 (by omega)
    subst hzw'
    simp only [OMA.S_mo_339939.chainSum, hP.diagonal, Polynomial.coeff_one]
    split_ifs <;> simp_all
  | succ n ih =>
    intro z hz hzw hn i
    simp only [OMA.S_mo_339939.chainSum]
    by_cases hzw' : z = w
    · subst hzw'
      rw [if_pos rfl, hP.diagonal, Polynomial.coeff_one]
    rw [if_neg hzw']
    by_cases hi : 2 * i < C.length w - C.length z
    · rw [if_pos hi]
      have hinv := hP.inversion z hz hzw hzw' i
      have hd : (P z).coeff (C.length w - C.length z - i) = 0 :=
        hP.degreeBound z hz hzw hzw' _ (by omega)
      rw [if_pos (by omega), hd, Polynomial.finsetSum_coeff] at hinv
      have hs : (∑ y ∈ OMA.S_mo_339939.upper C I z w, (R z y * P y).coeff i) =
          ∑ y ∈ OMA.S_mo_339939.upper C I z w, ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i,
            (R z y).coeff ab.1 * OMA.S_mo_339939.chainSum C I R w n y ab.2 := by
        apply Finset.sum_congr rfl
        intro y hy
        unfold OMA.S_mo_339939.upper at hy
        simp only [Finset.mem_filter] at hy
        obtain ⟨_, hyp, hzy, hne, hyw⟩ := hy
        rw [Polynomial.coeff_mul]
        apply Finset.sum_congr rfl
        intro ab _
        have l1 := OMA.mo339939_len C hzy
        have l3 : C.length z < C.length y := by
          by_contra hc
          exact hne (l1.2 (by omega))
        rw [ih y hyp hyw (by omega)]
      rw [← hs]
      linarith
    · rw [if_neg hi]
      exact (hP.degreeBound z hz hzw hzw' i hi).symm

theorem OMA.solution : type_of% @OMA.S_mo_339939.main := by
  classical
  intro S W _ M C I R u w P hu hw hP
  have key := OMA.mo339939_col C I R.val w P hP
  unfold OMA.S_mo_339939.monicPowerTest
  by_cases huw : u = w
  · subst huw
    simp only [true_or, iff_true]
    exact ⟨0, by rw [hP.diagonal, pow_zero]⟩
  by_cases hb : OMA.S_mo_339939.BruhatLE C u w
  swap
  · have h0 := hP.offOrder u hu hb
    simp only [huw, hb, false_and, or_false, iff_false, h0]
    rintro ⟨r, hr⟩
    have := congrArg (fun p => Polynomial.coeff p r) hr
    simp at this
  simp only [huw, hb, true_and, false_or]
  have hc : ∀ i, OMA.S_mo_339939.chainSum C I R.val w (C.length w - C.length u) u i =
      (P u).coeff i := key _ u hu hb le_rfl
  simp only [hc]
  set d := C.length w - C.length u with hd
  have hdeg : ∀ i, ¬ 2 * i < d → (P u).coeff i = 0 := hP.degreeBound u hu hb huw
  constructor
  · rintro ⟨r, hr⟩
    have hr1 : (P u).coeff r = 1 := by rw [hr]; simp
    have hrlt : r < (d + 1) / 2 := by
      by_contra hc
      rw [hdeg r (by omega)] at hr1
      exact absurd hr1 (by norm_num)
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.2 hrlt)]
    · rw [hr1]; rfl
    · intro j _ hj
      rw [hr, Polynomial.coeff_X_pow, if_neg hj]
      rfl
  · intro hs
    have hex : ∃ r ∈ Finset.range ((d + 1) / 2),
        OMA.S_mo_339939.charge ((P u).coeff r) ≠ 0 := by
      by_contra hc
      have hz : ∀ r ∈ Finset.range ((d + 1) / 2),
          OMA.S_mo_339939.charge ((P u).coeff r) = 0 := by
        intro r hr
        by_contra h
        exact hc ⟨r, hr, h⟩
      rw [Finset.sum_eq_zero hz] at hs
      exact absurd hs (by norm_num)
    obtain ⟨r, hrm, hr0⟩ := hex
    have hsplit := Finset.add_sum_erase _ (fun i => OMA.S_mo_339939.charge ((P u).coeff i)) hrm
    rw [hs] at hsplit
    have hcr : OMA.S_mo_339939.charge ((P u).coeff r) = 1 := by
      have := Nat.pos_of_ne_zero hr0
      omega
    have hrest : ∀ j ∈ (Finset.range ((d + 1) / 2)).erase r,
        OMA.S_mo_339939.charge ((P u).coeff j) = 0 := by
      have : (∑ j ∈ (Finset.range ((d + 1) / 2)).erase r,
          OMA.S_mo_339939.charge ((P u).coeff j)) = 0 := by omega
      exact Finset.sum_eq_zero_iff.1 this
    refine ⟨r, ?_⟩
    ext j
    rw [Polynomial.coeff_X_pow]
    unfold OMA.S_mo_339939.charge at hcr hrest
    by_cases hjr : j = r
    · subst hjr
      rw [if_pos rfl]
      split_ifs at hcr with h1 h2 <;> simp_all
    · rw [if_neg hjr]
      by_cases hjd : 2 * j < d
      · have := hrest j (Finset.mem_erase.2 ⟨hjr, Finset.mem_range.2 (by omega)⟩)
        split_ifs at this with h1 h2 <;> simp_all
      · exact hdeg j hjd
