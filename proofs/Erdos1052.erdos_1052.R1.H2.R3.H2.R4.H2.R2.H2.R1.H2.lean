import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R4.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R4.H2.R2.H2.R1
-- Credit: @NathanNT
-- H2 := ∀ (v : ℕ → ℕ) (k : ℕ), (∀ i j : ℕ, i < j → j < 2*k → v i ≠ v j) →     ∃ (s : Finset ℕ) (f : ℕ → ℕ), s.card = k ∧       Set.InjOn f (s : Set ℕ) ∧ Disjoint s (s.image f) ∧       ∀ p ∈ s, ∃ i : ℕ, i+1 < 2*k ∧ v i = p ∧ v (i+1) = f p

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H2_R1.H2 := by
  classical
  intro v k hv
  have unique {i j : ℕ} (hi : i < 2 * k) (hj : j < 2 * k) (he : v i = v j) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (hv i j h hj he).elim
    · exact h
    · exact (hv j i h hi he.symm).elim
  let s := (Finset.range k).image (fun i => v (2 * i))
  have pick (x : ℕ) (hx : x ∈ s) : ∃ i < k, v (2 * i) = x := by
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hx
    exact ⟨i, Finset.mem_range.mp hi, h⟩
  choose! index bound val using pick
  let f (x : ℕ) := v (2 * index x + 1)
  refine ⟨s, f, ?_, ?_, ?_, ?_⟩
  · have hinj : Set.InjOn (fun i => v (2 * i)) (↑(Finset.range k) : Set ℕ) := by
      intro i hi j hj hij
      have h := Finset.mem_range.mp hi
      have h' := Finset.mem_range.mp hj
      have := unique (i := 2 * i) (j := 2 * j) (by omega) (by omega) hij
      omega
    exact (Finset.card_image_of_injOn hinj).trans (Finset.card_range _)
  · intro x hx y hy he
    have bx := bound x hx
    have by' := bound y hy
    have h := unique (i := 2 * index x + 1) (j := 2 * index y + 1) (by omega) (by omega) he
    have hxy : index x = index y := by omega
    exact (val x hx).symm.trans (hxy ▸ val y hy)
  · apply Finset.disjoint_left.mpr
    intro x hx hm
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hm
    have bx := bound x hx
    have by' := bound y hy
    have := unique (i := 2 * index y + 1) (j := 2 * index x)
      (by omega) (by omega) (he.trans (val x hx).symm)
    omega
  · intro x hx
    have bx := bound x hx
    exact ⟨2 * index x, by omega, val x hx, rfl⟩
