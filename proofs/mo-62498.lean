import OMAStatements.S_mo_62498
import Mathlib

open Polynomial OMA.S_mo_62498

theorem OMA.mo62498_len : ∀ (xs : List BinaryPoly) (k : ℕ) (a : BinaryPoly),
    (samples xs k a).length = xs.length.choose k := by
  intro xs
  induction xs with
  | nil => intro k a; cases k <;> simp [samples]
  | cons x xs ih =>
    intro k a
    cases k with
    | zero => simp [samples, ih]
    | succ k =>
      simp only [samples, List.length_append, ih, List.length_cons]
      rw [Nat.choose_succ_succ']
      ring

theorem OMA.mo62498_cop (M s t : BinaryPoly) (h : M ∣ s - t) : IsCoprime M s ↔ IsCoprime M t := by
  obtain ⟨c, hc⟩ := h
  constructor
  · intro hs
    have := hs.add_mul_left_right (-c)
    rwa [show s + M * -c = t by rw [mul_neg, ← hc]; ring] at this
  · intro ht
    have := ht.add_mul_left_right c
    rwa [show t + M * c = s by rw [← hc]; ring] at this

open Classical in
theorem OMA.mo62498_inv (M : BinaryPoly) (hM : M.Monic) : ∀ (xs : List BinaryPoly) (k : ℕ)
    (a r : BinaryPoly), M ∣ r - a →
    countHits M xs k r = (samples xs k a).countP (fun s => decide (¬ IsCoprime M s)) := by
  intro xs
  induction xs with
  | nil =>
    intro k a r h
    cases k with
    | zero =>
      simp only [countHits, samples, true_and, List.countP_singleton]
      by_cases hr : IsCoprime M r
      · have ha := (OMA.mo62498_cop M r a h).mp hr
        simp [hr, ha]
      · have ha : ¬ IsCoprime M a := fun ha => hr ((OMA.mo62498_cop M r a h).mpr ha)
        simp [hr, ha]
    | succ k => simp [countHits, samples]
  | cons x xs ih =>
    intro k a r h
    cases k with
    | zero => simp only [countHits, samples]; exact ih 0 a r h
    | succ k =>
      simp only [countHits, samples, List.countP_append]
      rw [ih (k + 1) a r h, ih k (a + x) ((r + x) %ₘ M)]
      rw [modByMonic_eq_sub_mul_div _ M]
      obtain ⟨c, hc⟩ := h
      exact ⟨c - (r + x) /ₘ M, by rw [mul_sub, ← hc]; ring⟩

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_62498.main := by
  intro lo hi d w F hF
  intro M powers choices
  have hirr : ∀ p ∈ F, Irreducible p := fun p hp => ((hF p).mp hp).1
  have hmonic : ∀ p ∈ F, p.Monic := by
    intro p hp
    have h0 : p ≠ 0 := (hirr p hp).ne_zero
    have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h0
    unfold Polynomial.Monic
    generalize p.leadingCoeff = c at hl
    revert c
    decide
  have hM : M.Monic := monic_prod_of_monic _ _ hmonic
  have hM0 : M ≠ 0 := hM.ne_zero
  have hP : ∀ s : BinaryPoly, (∃ q ∈ F, q ∣ s) ↔ ¬ IsCoprime M s := by
    intro s
    constructor
    · rintro ⟨q, hq, hqs⟩ hc
      exact (hirr q hq).not_isUnit (hc.isUnit_of_dvd' (Finset.dvd_prod_of_mem _ hq) hqs)
    · intro hc
      by_contra hn
      apply hc
      apply isCoprime_of_prime_dvd
      · rintro ⟨h1, -⟩; exact hM0 h1
      · intro z hz hzM hzs
        obtain ⟨p, hp, hzp⟩ := (Prime.dvd_finsetProd_iff hz _).mp hzM
        have hass : Associated z p := hz.irreducible.associated_of_dvd (hirr p hp) hzp
        exact hn ⟨p, hp, (hass.dvd_iff_dvd_left).mp hzs⟩
  refine ⟨?_, ?_⟩
  · simp only [choices, powers, OMA.mo62498_len, List.length_map, List.length_range]
  · congr 2
    rw [OMA.mo62498_inv M hM powers w (X ^ d) ((X ^ d) %ₘ M) (by
      rw [modByMonic_eq_sub_mul_div _ M]; exact ⟨-((X ^ d) /ₘ M), by ring⟩)]
    rw [← List.countP_eq_length_filter]
    norm_cast
    apply List.countP_congr
    intro s _
    simp only [decide_eq_true_eq]
    exact hP s
