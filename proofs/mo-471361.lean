import OMAStatements.S_mo_471361
import Mathlib

-- Problem: mo-471361
-- Upstream: https://mathoverflow.net/questions/471361
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_471361.main := by
  intro K _ _ _ a b c d e
  classical
  constructor
  · rintro ⟨x, y, z, rfl, rfl, rfl, rfl, rfl⟩
    by_cases hx : x = 0
    · subst x
      right
      exact ⟨by ring, by ring, by ring⟩
    · left
      exact ⟨pow_ne_zero _ hx, by ring, by ring⟩
  · rintro (⟨ha, hd, he⟩ | ⟨ha, hb, hd⟩)
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
      have hx0 : x ≠ 0 := by
        intro h
        apply ha
        rw [← hx, h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      let y := b / (2 * x)
      let z := (4 * a * c - b ^ 2) / (8 * a * x)
      have hy : 2 * x * y = b := by
        dsimp [y]
        field_simp
      have hz : 8 * a * x * z = 4 * a * c - b ^ 2 := by
        dsimp [z]
        field_simp
      refine ⟨x, y, z, hx.symm, hy.symm, ?_, ?_, ?_⟩
      · apply mul_left_cancel₀ (show 4 * a ≠ 0 by exact mul_ne_zero (by norm_num) ha)
        symm
        calc
          4 * a * (y ^ 2 + 2 * x * z) = (2 * x * y) ^ 2 + 8 * a * x * z := by
            rw [← hx]
            ring
          _ = 4 * a * c := by rw [hy, hz]; ring
      · apply mul_left_cancel₀
          (show 8 * a ^ 2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
        calc
          8 * a ^ 2 * d = b * (4 * a * c - b ^ 2) := hd
          _ = (2 * x * y) * (8 * a * x * z) := by rw [hy, hz]
          _ = 8 * a ^ 2 * (2 * y * z) := by rw [← hx]; ring
      · apply mul_left_cancel₀
          (show 64 * a ^ 3 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
        calc
          64 * a ^ 3 * e = (4 * a * c - b ^ 2) ^ 2 := he
          _ = (8 * a * x * z) ^ 2 := by rw [hz]
          _ = 64 * a ^ 3 * z ^ 2 := by rw [← hx]; ring
    · subst a
      subst b
      by_cases hc : c = 0
      · subst c
        have hd0 : d = 0 := by
          have h : d ^ 2 = 0 := by simpa using hd
          exact by_contradiction fun hd0 => pow_ne_zero 2 hd0 h
        subst d
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq e zero_lt_two
        exact ⟨0, 0, z, by ring, by ring, by ring, by ring, hz.symm⟩
      · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq c zero_lt_two
        have hy0 : y ≠ 0 := by
          intro h
          apply hc
          rw [← hy, h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        let z := d / (2 * y)
        have hz : 2 * y * z = d := by
          dsimp [z]
          field_simp
        refine ⟨0, y, z, by ring, by ring, ?_, hz.symm, ?_⟩
        · rw [← hy]
          ring
        · apply mul_left_cancel₀ (show 4 * c ≠ 0 by exact mul_ne_zero (by norm_num) hc)
          calc
            4 * c * e = d ^ 2 := hd.symm
            _ = (2 * y * z) ^ 2 := by rw [hz]
            _ = 4 * c * z ^ 2 := by rw [← hy]; ring
