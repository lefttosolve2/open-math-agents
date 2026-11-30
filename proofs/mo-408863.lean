import OMAStatements.S_mo_408863

open OMA.S_mo_408863

private lemma modFour (a : ℤ) : a ≡ a % 4 [ZMOD 4] := by
  unfold Int.ModEq
  simp

private lemma product_mod_four (t u w : ℤ) (h : (u ^ 2 - t * w) % 2 = 0) :
    u ^ 2 * (u - t) * (u - w) ≡ 0 [ZMOD 4] := by
  have h₁ := ((modFour u).pow 2).sub ((modFour t).mul (modFour w))
  have h₂ := (((modFour u).pow 2).mul ((modFour u).sub (modFour t))).mul
    ((modFour u).sub (modFour w))
  have h₃ := h₁.of_dvd (show (2 : ℤ) ∣ 4 by decide)
  change (u ^ 2 - t * w) % 2 = ((u % 4) ^ 2 - (t % 4) * (w % 4)) % 2 at h₃
  rw [h] at h₃
  apply h₂.trans
  clear h₁ h₂ h
  have ht₀ := Int.emod_nonneg t (by decide : (4 : ℤ) ≠ 0)
  have ht₁ := Int.emod_lt_of_pos t (by decide : (0 : ℤ) < 4)
  have hu₀ := Int.emod_nonneg u (by decide : (4 : ℤ) ≠ 0)
  have hu₁ := Int.emod_lt_of_pos u (by decide : (0 : ℤ) < 4)
  have hw₀ := Int.emod_nonneg w (by decide : (4 : ℤ) ≠ 0)
  have hw₁ := Int.emod_lt_of_pos w (by decide : (0 : ℤ) < 4)
  generalize t % 4 = t' at *
  generalize u % 4 = u' at *
  generalize w % 4 = w' at *
  interval_cases t' <;> interval_cases u' <;> interval_cases w' <;> norm_num at h₃ <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_408863.main := by
  intro t u w
  let z := u ^ 2 - t * w
  let c := u ^ 2 * (u - t) * (u - w)
  have hD : D t u w = z ^ 2 - 4 * c := by unfold D z c; ring
  have odd_case (h : z % 2 = 1) : D t u w % 4 = 1 := by
    have hz : z % 4 = 1 ∨ z % 4 = 3 := by omega
    have hc : 4 * c ≡ 0 [ZMOD 4] := by
      simp [Int.ModEq, mul_comm 4 c]
    rw [hD]
    have he := ((modFour z).pow 2).sub hc
    rcases hz with hz | hz <;> rw [hz] at he <;> exact he.trans (show _ ≡ 1 [ZMOD 4] by decide)
  have even_case (h : z % 2 = 0) : D t u w % 16 = 0 ∨ D t u w % 16 = 4 := by
    have hc := (product_mod_four t u w h).mul_left' (c := 4)
    have hz : z = 2 * (z / 2) := by omega
    have hsq : z ^ 2 = 4 * (z / 2) ^ 2 := by
      calc
        z ^ 2 = (2 * (z / 2)) ^ 2 := congrArg (fun x : ℤ => x ^ 2) hz
        _ = _ := by ring
    have he := ((modFour (z / 2)).pow 2).mul_left' (c := 4)
    rw [← hsq] at he
    change z ^ 2 ≡ 4 * (z / 2 % 4) ^ 2 [ZMOD 16] at he
    change 4 * c ≡ 0 [ZMOD 16] at hc
    have hd := he.sub hc
    rw [← hD] at hd
    have hlo := Int.emod_nonneg (z / 2) (by decide : (4 : ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos (z / 2) (by decide : (0 : ℤ) < 4)
    generalize z / 2 % 4 = r at *
    interval_cases r <;> change D t u w % 16 = _ at hd <;> norm_num at hd <;> omega
  change (z % 2 = 1 → _) ∧ (z % 2 = 0 → _) ∧ _
  refine ⟨odd_case, even_case, ?_⟩
  by_cases h : z % 2 = 0
  · rcases even_case h with h | h <;> omega
  · have h' := odd_case (by omega)
    omega
