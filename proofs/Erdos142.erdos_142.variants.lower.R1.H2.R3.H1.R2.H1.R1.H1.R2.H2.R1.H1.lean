import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1
import Mathlib


theorem OMA.embed_core (k N p : ℕ) (hk : 2 ≤ k) (hp : 2 * N < p) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  classical
  have hb : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (hS hx)
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have h1 := hb x hx
    have h2 := hb y hy
    have := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · rintro ⟨a, d, hd, hmem⟩
    have hsel : ∀ i, i < k → ∃ s, s ∈ S ∧ ((s : ℕ) : ZMod p) = a + (i : ZMod p) * d := by
      intro i hi
      obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp (hmem i hi)
      exact ⟨s, hs, hse⟩
    choose! s hsS hsv using hsel
    have hsb : ∀ i, i < k → 1 ≤ s i ∧ s i ≤ N := fun i hi => hb _ (hsS i hi)
    have hstep : ∀ i, i + 1 < k → (s (i + 1) : ℤ) - s i = (s 1 : ℤ) - s 0 := by
      intro i hi
      have e1 : (((s (i + 1) : ℤ) - s i : ℤ) : ZMod p) = d := by
        push_cast
        rw [hsv (i + 1) hi, hsv i (by omega)]
        push_cast
        ring
      have e2 : (((s 1 : ℤ) - s 0 : ℤ) : ZMod p) = d := by
        push_cast
        rw [hsv 1 (by omega), hsv 0 (by omega)]
        push_cast
        ring
      have hdvd : (p : ℤ) ∣ ((s 1 : ℤ) - s 0) - ((s (i + 1) : ℤ) - s i) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (e1.trans e2.symm)
      have b0 := hsb 0 (by omega)
      have b1 := hsb 1 (by omega)
      have b2 := hsb i (by omega)
      have b3 := hsb (i + 1) hi
      have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
      omega
    have hlin : ∀ i, i < k → (s i : ℤ) = s 0 + i * ((s 1 : ℤ) - s 0) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hstep i hi
        push_cast
        linarith
    have hne : s 1 ≠ s 0 := by
      intro h
      apply hd
      have h1 := hsv 1 (by omega)
      have h0 := hsv 0 (by omega)
      rw [h] at h1
      have : a + ((1 : ℕ) : ZMod p) * d = a + ((0 : ℕ) : ZMod p) * d := h1.symm.trans h0
      simpa using this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- decreasing: reverse the progression
      apply hfree
      refine ⟨s (k - 1), s 0 - s 1, by omega, fun i hi => ?_⟩
      have h1 := hlin (k - 1) (by omega)
      have h2 := hlin (k - 1 - i) (by omega)
      have e : s (k - 1) + i * (s 0 - s 1) = s (k - 1 - i) := by
        zify [hlt.le]
        rw [Nat.cast_sub (by omega : i ≤ k - 1)] at h2
        linarith
      rw [e]
      exact hsS _ (by omega)
    · apply hfree
      refine ⟨s 0, s 1 - s 0, by omega, fun i hi => ?_⟩
      have h1 := hlin i hi
      have e : s 0 + i * (s 1 - s 0) = s i := by
        zify [hgt.le]
        linarith
      rw [e]
      exact hsS i hi

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1.H1 := by
  intro k N p hk hp S hS hfree
  exact OMA.embed_core k N p hk hp S hS hfree
