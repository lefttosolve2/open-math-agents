import OMAStatements.S_mo_224710
import Mathlib

open OMA.S_mo_224710

private lemma inj {a b x y x' y' : ℕ} (hab : a.Coprime b) (hne : a ≠ b)
    (hx : x ≤ min a b) (hy : y ≤ min a b) (hx' : x' ≤ min a b) (hy' : y' ≤ min a b)
    (h : a * x + b * y = a * x' + b * y') : x = x' ∧ y = y' := by
  have hc : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hz : (a : ℤ) * ((x : ℤ) - x') = (b : ℤ) * ((y' : ℤ) - y) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h; push_cast at this; linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd : (b : ℤ) ∣ (x : ℤ) - x' := hc.symm.dvd_of_dvd_mul_left ⟨_, hz⟩
    have h0 : (x : ℤ) - x' = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hd
      rw [abs_lt]; constructor <;> omega
    have : x = x' := by omega
    subst this
    refine ⟨rfl, ?_⟩
    have hb : 0 < b := by omega
    have : b * y = b * y' := by omega
    exact Nat.eq_of_mul_eq_mul_left hb this
  · have hd : (a : ℤ) ∣ (y' : ℤ) - y := hc.dvd_of_dvd_mul_left ⟨_, hz.symm⟩
    have h0 : (y' : ℤ) - y = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hd
      rw [abs_lt]; constructor <;> omega
    have : y = y' := by omega
    subst this
    refine ⟨?_, rfl⟩
    have ha : 0 < a := by omega
    have : a * x = a * x' := by omega
    exact Nat.eq_of_mul_eq_mul_left ha this

theorem OMA.solution : type_of% @OMA.S_mo_224710.main := by
  intro a b m ha hb hab h1 h2 hm
  classical
  have hne : a ≠ b := by
    rintro rfl
    have : a = 1 := by simpa using hab
    subst this; omega
  set k := min a b with hk
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range (min k (m / a) + 1)).sigma
    fun x => Finset.range (min k ((m - a * x) / b) + 1)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun p => a * p.1 + b * p.2
  have hmemS : ∀ p : (Σ _ : ℕ, ℕ), p ∈ S ↔ p.1 ≤ k ∧ p.2 ≤ k ∧ a * p.1 + b * p.2 ≤ m := by
    rintro ⟨x, y⟩
    simp only [S, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, le_min_iff,
      Nat.le_div_iff_mul_le ha, Nat.le_div_iff_mul_le hb]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨h1, h3, ?_⟩; rw [mul_comm x, mul_comm y] at *; omega
    · rintro ⟨h1, h3, h4⟩
      refine ⟨⟨h1, ?_⟩, h3, ?_⟩
      · rw [mul_comm x]; omega
      · rw [mul_comm y]; omega
  have hinj : Set.InjOn f S := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq hpq
    rw [Finset.mem_coe, hmemS] at hp hq
    obtain ⟨e1, e2⟩ := inj hab hne hp.1 hp.2.1 hq.1 hq.2.1 hpq
    subst e1; subst e2; rfl
  have himg : S.image f = insert 0 (represented a b m) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_insert, represented, Finset.mem_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨x, y⟩, hp, rfl⟩
      rw [hmemS] at hp
      by_cases h0 : f ⟨x, y⟩ = 0
      · exact Or.inl h0
      · right
        refine ⟨⟨by omega, hp.2.2⟩, x, y, hp.1, hp.2.1, rfl⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, x, y, hx, hy, rfl⟩)
      · exact ⟨⟨0, 0⟩, (hmemS _).2 ⟨Nat.zero_le _, Nat.zero_le _, by simp⟩, by simp [f]⟩
      · exact ⟨⟨x, y⟩, (hmemS _).2 ⟨hx, hy, h2⟩, rfl⟩
  have h0 : (0 : ℕ) ∉ represented a b m := by
    simp [represented]
  have := Finset.card_image_of_injOn hinj
  rw [himg, Finset.card_insert_of_notMem h0] at this
  rw [this]
  simp only [S, Finset.card_sigma, Finset.card_range]
