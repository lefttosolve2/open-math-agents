import OMAReductions.R_Erdos773_erdos_773_R1

lemma maxSidonSubsetCard_mono {A B : Finset ℕ} (h : A ⊆ B) :
    Finset.maxSidonSubsetCard A ≤ Finset.maxSidonSubsetCard B := by
  unfold Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro C hC
  apply Finset.le_sup
  rw [Finset.mem_filter, Finset.mem_powerset] at hC ⊢
  exact ⟨hC.1.trans h, hC.2⟩

lemma card_le_maxSidonSubsetCard_image_sq {M : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 M)
    (hsq : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    A.card ≤ Finset.maxSidonSubsetCard ((Finset.Icc 1 M).image fun n : ℕ => n ^ 2) := by
  let B := A.image fun n : ℕ => n ^ 2
  have hsub : B ⊆ (Finset.Icc 1 M).image fun n : ℕ => n ^ 2 :=
    Finset.image_subset_image hA
  have hsid : IsSidon (B : Set ℕ) := by
    intro x hx y hy z hz w hw hsum
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hw
    rcases hsq a ha c hc b hb d hd hsum with h | h
    · exact Or.inl ⟨congrArg (· ^ 2) h.1, congrArg (· ^ 2) h.2⟩
    · exact Or.inr ⟨congrArg (· ^ 2) h.1, congrArg (· ^ 2) h.2⟩
  have hcard : B.card = A.card :=
    Finset.card_image_of_injective A (Nat.pow_left_injective (by decide : 2 ≠ 0))
  have hle : B.card ≤ Finset.maxSidonSubsetCard ((Finset.Icc 1 M).image fun n : ℕ => n ^ 2) := by
    unfold Finset.maxSidonSubsetCard
    apply Finset.le_sup
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hsub, hsid⟩
  exact hcard ▸ hle

theorem OMA.solution : OMA.R_Erdos773_erdos_773_R1.H1 := by
  intro M N hMN
  constructor
  · exact maxSidonSubsetCard_mono (Finset.image_subset_image (Finset.Icc_subset_Icc_right hMN))
  · exact fun A hA hsq => card_le_maxSidonSubsetCard_image_sq hA hsq
