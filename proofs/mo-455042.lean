import OMAStatements.S_mo_455042

open OMA.S_mo_455042 Finset

theorem OMA.solution : type_of% @OMA.S_mo_455042.main := by
  intro n
  constructor
  · let f (i : ℕ) := 3 * i + 1
    let A := (range ((n + 2) / 3)).image f
    have hinj : Function.Injective f := by
      intro a b h
      dsimp [f] at h
      omega
    refine ⟨A, ?_, ?_, by simp [A, card_image_of_injective _ hinj]⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      rw [mem_range] at hi
      apply mem_Icc.mpr
      dsimp [f]
      omega
    · intro x hx y hy _ k hk
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := mem_image.mp hy
      have he := congrArg (· % 3) hk
      change (f i + f j) % 3 = k ^ 2 % 3 at he
      have hsq : k ^ 2 % 3 = (k % 3) * (k % 3) % 3 := by rw [pow_two, Nat.mul_mod]
      rw [hsq] at he
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hleft : (f i + f j) % 3 = 2 := by dsimp [f]; omega
      rw [hleft] at he
      rcases hmod with h | h | h <;> simp [h] at he
  · intro A hA hfree
    let s := (n + 1).sqrt ^ 2
    have hs : s ≤ n + 1 := Nat.sqrt_le' _
    have hspos : 0 < s := pow_pos (Nat.sqrt_pos.mpr (by omega)) 2
    let I := Icc 1 (s - 1)
    let C := A ∩ I
    let D := C.image (fun x => s - x)
    have hIC : I ⊆ Icc 1 n := by
      intro x hx
      have h := mem_Icc.mp hx
      exact mem_Icc.mpr ⟨h.1, by omega⟩
    have hcardI : I.card + 1 = s := by
      simp only [I, Nat.card_Icc]
      omega
    have hbound {x} (h : x ∈ I) : 1 ≤ x ∧ x < s := by
      have hi := mem_Icc.mp h
      omega
    have hD : D ⊆ I := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have h := hbound (mem_inter.mp hy).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have heq : D.card = C.card := by
      apply card_image_of_injOn
      intro x hx y hy h
      have hx' := hbound (mem_inter.mp hx).2
      have hy' := hbound (mem_inter.mp hy).2
      change s - x = s - y at h
      omega
    have hcenter : (C ∩ D).card ≤ 1 := by
      rw [card_le_one]
      intro x hx z hz
      have center {w : ℕ} (hw : w ∈ C ∩ D) : w + w = s := by
        obtain ⟨hC, hD⟩ := mem_inter.mp hw
        obtain ⟨y, hy, he⟩ := mem_image.mp hD
        have hsy := hbound (mem_inter.mp hy).2
        have hes : w + y = s := by omega
        by_cases h : w = y
        · simpa only [h] using hes
        · exact (hfree w (mem_inter.mp hC).1 y (mem_inter.mp hy).1 h _ hes).elim
      have := center hx
      have := center hz
      omega
    have hsum := card_union_add_card_inter C D
    have hunion : (C ∪ D).card ≤ I.card :=
      card_le_card (union_subset inter_subset_right hD)
    have hleft : (A \ I).card ≤ (Icc 1 n \ I).card := by
      apply card_le_card
      intro x hx
      exact mem_sdiff.mpr ⟨hA (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have hspl := card_sdiff_add_card_inter A I
    change (A \ I).card + C.card = A.card at hspl
    have hcomp := card_sdiff_add_card_eq_card hIC
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcomp
    omega
