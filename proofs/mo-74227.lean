import OMAStatements.S_mo_74227

namespace Mo74227Disproof

open OMA.S_mo_74227

private def B : Finset ℕ := Finset.Icc 1 10000

private def pair (i : ℕ) : Finset ℕ := {0, i}

private def F : Finset (Finset ℕ) := insert B (B.image pair)

private lemma zero_not_mem_B : (0 : ℕ) ∉ B := by
  simp [B]

private lemma pair_ne_B (i : ℕ) : pair i ≠ B := by
  intro h
  have h0 : (0 : ℕ) ∈ pair i := by simp [pair]
  rw [h] at h0
  exact zero_not_mem_B h0

private lemma B_not_mem_image : B ∉ B.image pair := by
  simp only [Finset.mem_image, not_exists, not_and]
  intro i _ hi
  exact pair_ne_B i hi

private lemma pair_injOn : Set.InjOn pair (B : Set ℕ) := by
  intro i hi j hj hij
  have hi0 : i ≠ 0 := by
    simp only [Finset.mem_coe, B, Finset.mem_Icc] at hi
    omega
  have him : i ∈ pair j := by
    rw [← hij]
    simp [pair]
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at him
  rcases him with rfl | rfl
  · exact (hi0 rfl).elim
  · rfl

private lemma card_F : F.card = 10001 := by
  rw [F, Finset.card_insert_of_notMem B_not_mem_image, Finset.card_image_of_injOn pair_injOn,
    B, Nat.card_Icc]

private lemma size_F_ge_two : 2 ≤ size F := by
  have hB : B ∈ F := Finset.mem_insert_self B _
  have h1 : 2 ≤ B.card := by
    rw [B, Nat.card_Icc]
    omega
  exact le_trans h1 (Finset.le_sup (f := Finset.card) hB)

private lemma isIntersecting_F : IsIntersecting F := by
  intro A₁ hA₁ A₂ hA₂
  simp only [F, Finset.mem_insert, Finset.mem_image] at hA₁ hA₂
  rcases hA₁ with rfl | ⟨i, hi, rfl⟩
  · rcases hA₂ with rfl | ⟨j, hj, rfl⟩
    · exact ⟨1, by simp [B]⟩
    · exact ⟨j, Finset.mem_inter.mpr ⟨hj, by simp [pair]⟩⟩
  · rcases hA₂ with rfl | ⟨j, hj, rfl⟩
    · exact ⟨i, Finset.mem_inter.mpr ⟨by simp [pair], hi⟩⟩
    · exact ⟨0, Finset.mem_inter.mpr ⟨by simp [pair], by simp [pair]⟩⟩

private lemma isMinimal_F : IsMinimal F := by
  intro A hA A' hA'ss _ hInt
  simp only [F, Finset.mem_insert, Finset.mem_image] at hA
  rcases hA with rfl | ⟨i, hi, rfl⟩
  · obtain ⟨i, hiB, hiA'⟩ := Finset.exists_of_ssubset hA'ss
    have hpiF : pair i ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem pair hiB)
    have hpiEr : pair i ∈ insert A' (F.erase B) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨pair_ne_B i, hpiF⟩)
    obtain ⟨x, hx⟩ := hInt A' (Finset.mem_insert_self _ _) (pair i) hpiEr
    rw [Finset.mem_inter] at hx
    rcases hx with ⟨hxA', hxP⟩
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hxP
    rcases hxP with rfl | rfl
    · exact zero_not_mem_B (hA'ss.subset hxA')
    · exact hiA' hxA'
  · by_cases h0 : (0 : ℕ) ∈ A'
    · have hiA' : i ∉ A' := by
        intro hiA'
        have hsub : pair i ⊆ A' := by
          intro x hx
          simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact hA'ss.not_subset hsub
      have hBEr : B ∈ insert A' (F.erase (pair i)) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(pair_ne_B i).symm, Finset.mem_insert_self _ _⟩)
      obtain ⟨x, hx⟩ := hInt A' (Finset.mem_insert_self _ _) B hBEr
      rw [Finset.mem_inter] at hx
      rcases hx with ⟨hxA', hxB⟩
      have hxP : x ∈ pair i := hA'ss.subset hxA'
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hxP
      rcases hxP with rfl | rfl
      · exact zero_not_mem_B hxB
      · exact hiA' hxA'
    · let j : ℕ := if i = 1 then 2 else 1
      have hjB : j ∈ B := by
        simp only [j, B, Finset.mem_Icc]
        split_ifs <;> omega
      have hji : j ≠ i := by
        simp only [j]
        split_ifs <;> omega
      have hpj_ne : pair j ≠ pair i := by
        intro heq
        exact hji (pair_injOn hjB hi heq)
      have hpjEr : pair j ∈ insert A' (F.erase (pair i)) :=
        Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hpj_ne, Finset.mem_insert_of_mem (Finset.mem_image_of_mem pair hjB)⟩)
      obtain ⟨x, hx⟩ := hInt A' (Finset.mem_insert_self _ _) (pair j) hpjEr
      rw [Finset.mem_inter] at hx
      rcases hx with ⟨hxA', hxPj⟩
      have hxPi : x ∈ pair i := hA'ss.subset hxA'
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hxPi hxPj
      rcases hxPi with rfl | rfl
      · exact h0 hxA'
      · rcases hxPj with hi0 | hij
        · simp only [B, Finset.mem_Icc] at hi
          omega
        · exact hji hij.symm

private lemma filter_card_le_one (C : Finset ℕ) (hC : C.card = 2) :
    (F.filter (fun A => C ⊆ A)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro A₁ h₁ A₂ h₂
  rw [Finset.mem_filter] at h₁ h₂
  rcases h₁ with ⟨hA₁, hC₁⟩
  rcases h₂ with ⟨hA₂, hC₂⟩
  simp only [F, Finset.mem_insert, Finset.mem_image] at hA₁ hA₂
  rcases hA₁ with rfl | ⟨i, hi, rfl⟩
  · rcases hA₂ with rfl | ⟨j, hj, rfl⟩
    · rfl
    · exfalso
      have hsub : C ⊆ {j} := by
        intro x hx
        have hxB := hC₁ hx
        have hxP := hC₂ hx
        simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hxP
        rcases hxP with rfl | rfl
        · exact (zero_not_mem_B hxB).elim
        · exact Finset.mem_singleton_self _
      have hle := Finset.card_le_card hsub
      simp only [hC, Finset.card_singleton] at hle
      omega
  · rcases hA₂ with rfl | ⟨j, hj, rfl⟩
    · exfalso
      have hsub : C ⊆ {i} := by
        intro x hx
        have hxP := hC₁ hx
        have hxB := hC₂ hx
        simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hxP
        rcases hxP with rfl | rfl
        · exact (zero_not_mem_B hxB).elim
        · exact Finset.mem_singleton_self _
      have hle := Finset.card_le_card hsub
      simp only [hC, Finset.card_singleton] at hle
      omega
    · by_cases hij : i = j
      · rw [hij]
      · exfalso
        have hsub : C ⊆ {0} := by
          intro x hx
          have hx1 := hC₁ hx
          have hx2 := hC₂ hx
          simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl
          · exact Finset.mem_singleton_self _
          · rcases hx2 with hi0 | heq
            · simp only [B, Finset.mem_Icc] at hi
              omega
            · exact (hij heq).elim
        have hle := Finset.card_le_card hsub
        simp only [hC, Finset.card_singleton] at hle
        omega

end Mo74227Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74227.main) := by
  intro h
  obtain ⟨C, hC_card, hC_le⟩ :=
    h ℕ Mo74227Disproof.F Mo74227Disproof.isIntersecting_F Mo74227Disproof.isMinimal_F
      2 (by norm_num) Mo74227Disproof.size_F_ge_two
  have hle1 : (Mo74227Disproof.F.filter (fun A => C ⊆ A)).card ≤ 1 :=
    Mo74227Disproof.filter_card_le_one C hC_card
  have hle1R : ((Mo74227Disproof.F.filter (fun A => C ⊆ A)).card : ℝ) ≤ 1 := by
    exact_mod_cast hle1
  have hF : (Mo74227Disproof.F.card : ℝ) = 10001 := by
    exact_mod_cast Mo74227Disproof.card_F
  have hgt : (1 : ℝ) < (10001 : ℝ) / 100 ^ 2 := by norm_num
  rw [hF] at hC_le
  linarith
