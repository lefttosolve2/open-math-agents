import OMAStatements.S_oeis_a277338

-- Credit: @sunidhiashtekar
-- The shared first step of 196 and 295 is recorded in OEIS A023108.
namespace OMA.R_oeis_a277338_R1

open OMA.S_oeis_a277338

def H1 : Prop := ∀ n : ℕ, 0 < n → n < 295 → n ≠ 196 →
  ∃ k : ℕ, 0 < k ∧ k ≤ 24 ∧ IsPal (step^[k] n)

def H2 : Prop := NoPal 196

theorem shared (k : ℕ) (hk : 0 < k) : step^[k] 196 = step^[k] 295 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Function.iterate_succ_apply]
  have h : step 196 = step 295 := by decide +kernel
  rw [h]

theorem sameOrbit : NoPal 196 ↔ NoPal 295 := by
  constructor
  · intro h
    exact ⟨by decide, fun k hk => (shared k hk) ▸ h.2 k hk⟩
  · intro h
    exact ⟨by decide, fun k hk => (shared k hk).symm ▸ h.2 k hk⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a277338.main := by
  intro small seed
  classical
  have count : Nat.count NoPal 295 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have singles : (Finset.range 295).filter NoPal = {196} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hn, np⟩
        by_contra ne
        obtain ⟨k, hk, _, pal⟩ := small n np.1 hn ne
        exact np.2 k hk pal
      · rintro rfl
        exact ⟨by decide, seed⟩
    simp [singles]
  rw [← count]
  exact Nat.nth_count (sameOrbit.mp seed)

theorem seed_of_conclusion (h : Nat.nth NoPal 1 = 295) : H2 := by
  apply sameOrbit.mpr
  have nz : Nat.nth NoPal 1 ≠ 0 := by omega
  simpa only [h] using Nat.nth_mem_of_ne_zero nz

end OMA.R_oeis_a277338_R1
