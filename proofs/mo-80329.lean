import OMAStatements.S_mo_80329

namespace OMA.X_mo_80329

theorem sing_iff {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x y z : K) :
    (OMA.S_mo_80329.F (x, y, z) = 0 ∧ OMA.S_mo_80329.Fx (x, y, z) = 0 ∧
      OMA.S_mo_80329.Fy (x, y, z) = 0 ∧ OMA.S_mo_80329.Fz (x, y, z) = 0) ↔
    ((x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 0, 0) ∨ (x, y, z) = (1, 1, 0) ∨
      (x, y, z) = (1, -1, 0)) := by
  simp only [OMA.S_mo_80329.F, OMA.S_mo_80329.Fx, OMA.S_mo_80329.Fy, OMA.S_mo_80329.Fz,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hF, hFx, hFy, hFz⟩
    have hz : z = 0 := by
      have : z ^ 2 = 0 := by
        rcases mul_eq_zero.mp hFz with h | h
        · exact absurd h h3
        · exact h
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    subst hz
    by_cases hx : x = 1
    · subst hx
      have : y * (y - 1) * (y + 1) = 0 := by linear_combination -hFx
      rcases mul_eq_zero.mp this with h | h
      · rcases mul_eq_zero.mp h with h | h
        · right; left; exact ⟨rfl, h, rfl⟩
        · right; right; left; exact ⟨rfl, by linear_combination h, rfl⟩
      · right; right; right; exact ⟨rfl, by linear_combination h, rfl⟩
    · have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
      have hA : 3 * y ^ 2 - x ^ 2 = 0 := by
        have : (3 * y ^ 2 - x ^ 2) * (x - 1) = 0 := by linear_combination -hFy
        exact (mul_eq_zero.mp this).resolve_right hx1
      have hB : y * (y ^ 2 - x ^ 2) = 0 := by
        have : y * (y ^ 2 - x ^ 2) * (x - 1) = 0 := by linear_combination -hF
        exact (mul_eq_zero.mp this).resolve_right hx1
      have hy : y = 0 := by
        rcases mul_eq_zero.mp hB with h | h
        · exact h
        · have : (2 : K) * y ^ 2 = 0 := by linear_combination hA - h
          rcases mul_eq_zero.mp this with h' | h'
          · exact absurd h' h2
          · exact pow_eq_zero_iff (by norm_num) |>.mp h'
      subst hy
      have : x ^ 2 = 0 := by linear_combination -hA
      have hx0 : x = 0 := pow_eq_zero_iff (by norm_num) |>.mp this
      left; exact ⟨hx0, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end OMA.X_mo_80329

theorem OMA.solution : type_of% @OMA.S_mo_80329.main := by
  intro K _ h2 h3
  refine ⟨?_, ?_⟩
  · ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact OMA.X_mo_80329.sing_iff h2 h3 x y z
  · have h1 : (1 : K) ≠ -1 := by
      intro h
      apply h2
      linear_combination h
    have h0 : (1 : K) ≠ 0 := one_ne_zero
    classical
    have hs : ({(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, -1, 0)} : Set (K × K × K)) =
        ((({(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, -1, 0)} : Finset (K × K × K))) : Set (K × K × K)) := by
      simp
    rw [hs, Set.ncard_coe_finset]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [h1]
    · simp [h1, h0.symm]
    · simp [h0.symm]
