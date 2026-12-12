import OMAReductions.R_Erdos852_erdos_852_parts_ii_R3

/-!
# Proof of H1 for Erdos852.erdos_852.parts.ii.R3

Merging the maximum value of an injective positive function on `{0, ..., H}`
with an adjacent entry produces a strictly larger value and preserves injectivity.
-/

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R3.H1 := by
  intro f H hH hpos hinj
  have hne : (Finset.Iic H).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le H)⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Iic H) f hne
  have hmH : m ≤ H := Finset.mem_Iic.mp hm
  let j : ℕ := if m < H then m else H - 1
  have hj : j < H := by
    dsimp [j]
    split_ifs <;> omega
  have hlt : ∀ i : ℕ, i ≤ H → f i < f j + f (j + 1) := by
    intro i hi
    have hle : f i ≤ f m := hmax i (Finset.mem_Iic.mpr hi)
    have hpj : 0 < f j := hpos j (Nat.le_of_lt hj)
    have hpj1 : 0 < f (j + 1) := hpos (j + 1) hj
    have hcase : m = j ∨ m = j + 1 := by
      dsimp [j]
      split_ifs <;> omega
    rcases hcase with hm' | hm'
    · rw [hm'] at hle
      omega
    · rw [hm'] at hle
      omega
  refine ⟨j, hj, ?_⟩
  intro x hx y hy hxy
  have hxH : x < H := hx
  have hyH : y < H := hy
  have hfx : f x < f j + f (j + 1) := hlt x (Nat.le_of_lt hxH)
  have hfx1 : f (x + 1) < f j + f (j + 1) := hlt (x + 1) hxH
  have hfy : f y < f j + f (j + 1) := hlt y (Nat.le_of_lt hyH)
  have hfy1 : f (y + 1) < f j + f (j + 1) := hlt (y + 1) hyH
  dsimp only at hxy
  split_ifs at hxy
  · exact hinj (Nat.le_of_lt hxH) (Nat.le_of_lt hyH) hxy
  · omega
  · have h := hinj (Nat.le_of_lt hxH) hyH hxy
    omega
  · omega
  · omega
  · omega
  · have h := hinj hxH (Nat.le_of_lt hyH) hxy
    omega
  · omega
  · have h := hinj hxH hyH hxy
    omega
