import OMAReductions.R_mo_21520_R1

-- Step mo-21520.R1.H1: hypothesis H1 of reduction mo-21520.R1
-- Credit: @walterreade
-- Complete elementary proof of the Ahlswede-Khachatrian Complete Intersection Theorem (r = 2)
-- via left-compression, Erdős-Ko-Rado on complements (n = 2k - t + 1), generating sets and
-- pushing-pulling on B_s, and reversed-complement duality (s + s^c in {n, n + 2}).

-- Scratch development for mo-21520.R1.H1: Ahlswede-Khachatrian Complete Intersection Theorem (r = 2)
-- Remember: ZERO double-quote characters anywhere in this file!

namespace Mo21520R1H1

open OMA.S_mo_21520
open scoped BigOperators Classical

/-! ### Part 1: Pairwise t-intersection, Left-Compression, EKR (t = 1), and Boundary n = 2k - t + 1 -/

def TInter {n : ℕ} (t : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card

lemma multiInter_two_iff_tInter {n t : ℕ} {F : Finset (Finset (Fin n))} :
    multiInter 2 t F ↔ TInter t F := by
  constructor
  · intro h A hA B hB
    let a : Fin 2 → Finset (Fin n) := fun j => if j = 0 then A else B
    have ha : ∀ j, a j ∈ F := fun j => by
      fin_cases j <;> simp [a, hA, hB]
    have hcard := h a ha
    have hfilt : Finset.univ.filter (fun x : Fin n => ∀ j : Fin 2, x ∈ a j) = A ∩ B := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, a]
      constructor
      · intro hx
        exact ⟨by simpa using hx 0, by simpa using hx 1⟩
      · intro ⟨hxA, hxB⟩ j
        fin_cases j <;> simp [hxA, hxB]
    rwa [hfilt] at hcard
  · intro h a ha
    have hcard := h (a 0) (ha 0) (a 1) (ha 1)
    have hfilt : Finset.univ.filter (fun x : Fin n => ∀ j : Fin 2, x ∈ a j) = a 0 ∩ a 1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · intro hx
        exact ⟨hx 0, hx 1⟩
      · intro ⟨h0, h1⟩ j
        fin_cases j <;> simp [h0, h1]
    rwa [hfilt]

def shift {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

lemma shift_card {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) :
    (shift i j A).card = A.card := by
  unfold shift
  split_ifs with h
  · rcases h with ⟨hj, hi⟩
    have hi' : i ∉ A.erase j := fun hmem => hi (Finset.mem_of_mem_erase hmem)
    rw [Finset.card_insert_of_notMem hi', Finset.card_erase_of_mem hj]
    exact Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨j, hj⟩)
  · rfl

lemma shift_idem {n : ℕ} (i j : Fin n) (A : Finset (Fin n)) :
    shift i j (shift i j A) = shift i j A := by
  unfold shift
  by_cases h : j ∈ A ∧ i ∉ A
  · simp [h]
  · simp [h]

lemma shift_mono_subset {n : ℕ} (i j : Fin n) {E T : Finset (Fin n)} (hET : E ⊆ T) :
    shift i j E ⊆ shift i j T := by
  unfold shift
  by_cases hE : j ∈ E ∧ i ∉ E <;> by_cases hT : j ∈ T ∧ i ∉ T
  · rw [if_pos hE, if_pos hT]
    intro x hx
    rcases Finset.mem_insert.mp hx with hxi | hx'
    · subst x; exact Finset.mem_insert_self i _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx').1, hET (Finset.mem_erase.mp hx').2⟩)
  · rw [if_pos hE, if_neg hT]
    intro x hx
    rcases Finset.mem_insert.mp hx with hxi | hx'
    · subst x
      by_contra hiT
      exact hT ⟨hET hE.1, hiT⟩
    · exact hET (Finset.mem_of_mem_erase hx')
  · rw [if_neg hE, if_pos hT]
    intro x hx
    have hxT := hET hx
    by_cases hxj : x = j
    · subst hxj
      exfalso
      exact hE ⟨hx, fun hiE => hT.2 (hET hiE)⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hxT⟩)
  · rw [if_neg hE, if_neg hT]
    exact hET

def setWeight {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  ∑ x ∈ A, x.val

lemma shift_setWeight_lt {n : ℕ} {i j : Fin n} (hij : i < j) {A : Finset (Fin n)}
    (hj : j ∈ A) (hi : i ∉ A) : setWeight (shift i j A) < setWeight A := by
  unfold setWeight shift
  rw [if_pos ⟨hj, hi⟩]
  have hi' : i ∉ A.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hi']
  have hsum := Finset.add_sum_erase A (fun x : Fin n => x.val) hj
  have hlt : i.val < j.val := hij
  omega

def shiftFam {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.image (fun A => if shift i j A ∈ F then A else shift i j A)

lemma mem_shiftFam_iff {n : ℕ} {i j : Fin n} {F : Finset (Finset (Fin n))} {B : Finset (Fin n)} :
    B ∈ shiftFam i j F ↔
      (B ∈ F ∧ (shift i j B ∈ F ∨ shift i j B = B)) ∨
      (B ∉ F ∧ ∃ A ∈ F, shift i j A = B) := by
  unfold shiftFam
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hA, hAB⟩
    by_cases hsh : shift i j A ∈ F
    · rw [if_pos hsh] at hAB
      subst hAB
      exact Or.inl ⟨hA, Or.inl hsh⟩
    · rw [if_neg hsh] at hAB
      subst hAB
      exact Or.inr ⟨hsh, A, hA, rfl⟩
  · rintro (⟨hB, hsh | heq⟩ | ⟨hB, A, hA, rfl⟩)
    · exact ⟨B, hB, by rw [if_pos hsh]⟩
    · exact ⟨B, hB, by rw [heq, if_pos hB]⟩
    · exact ⟨A, hA, by rw [if_neg hB]⟩

lemma shiftFam_card {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    (shiftFam i j F).card = F.card := by
  unfold shiftFam
  apply Finset.card_image_of_injOn
  intro A hA B hB hEq
  dsimp only at hEq
  by_cases hAs : shift i j A ∈ F <;> by_cases hBs : shift i j B ∈ F
  · simpa [hAs, hBs] using hEq
  · exfalso
    rw [if_pos hAs, if_neg hBs] at hEq
    exact hBs (hEq ▸ hA)
  · exfalso
    rw [if_neg hAs, if_pos hBs] at hEq
    exact hAs (hEq.symm ▸ hB)
  · rw [if_neg hAs, if_neg hBs] at hEq
    have hA_ne : shift i j A ≠ A := fun h => hAs (by rwa [h])
    have hB_ne : shift i j B ≠ B := fun h => hBs (by rwa [h])
    have hA_cond : j ∈ A ∧ i ∉ A := by
      by_contra hc; exact hA_ne (by simp [shift, hc])
    have hB_cond : j ∈ B ∧ i ∉ B := by
      by_contra hc; exact hB_ne (by simp [shift, hc])
    have hEq' : insert i (A.erase j) = insert i (B.erase j) := by
      simpa [shift, hA_cond, hB_cond] using hEq
    have hErase : A.erase j = B.erase j := by
      ext x
      have hx := Finset.ext_iff.mp hEq' x
      simp only [Finset.mem_insert, Finset.mem_erase] at hx ⊢
      by_cases hxi : x = i
      · subst hxi
        simp [hA_cond.2, hB_cond.2]
      · simpa [hxi] using hx
    ext x
    by_cases hxj : x = j
    · subst hxj; simp [hA_cond.1, hB_cond.1]
    · have := Finset.ext_iff.mp hErase x
      simpa [Finset.mem_erase, hxj] using this

lemma shiftFam_uniform {n k : ℕ} (i j : Fin n) {F : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ F, A.card = k) : ∀ B ∈ shiftFam i j F, B.card = k := by
  intro B hB
  rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
  split_ifs
  · exact hcard A hA
  · rw [shift_card]; exact hcard A hA

lemma shiftFam_tInter {n t : ℕ} (i j : Fin n) {F : Finset (Finset (Fin n))}
    (hF : TInter t F) : TInter t (shiftFam i j F) := by
  intro B₁ hB₁ B₂ hB₂
  rcases mem_shiftFam_iff.mp hB₁ with ⟨h1F, h1sh⟩ | ⟨h1nF, A₁, hA₁, rfl⟩
  · rcases mem_shiftFam_iff.mp hB₂ with ⟨h2F, h2sh⟩ | ⟨h2nF, A₂, hA₂, rfl⟩
    · exact hF B₁ h1F B₂ h2F
    · have hA₂_cond : j ∈ A₂ ∧ i ∉ A₂ := by
        by_contra hc; exact h2nF (by simpa [shift, hc] using hA₂)
      have hsh2 : shift i j A₂ = insert i (A₂.erase j) := by simp [shift, hA₂_cond]
      by_cases hi1 : i ∈ B₁
      · have hsub : (B₁ ∩ A₂).erase j ⊆ B₁ ∩ insert i (A₂.erase j) := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxj, hx12⟩
          rcases Finset.mem_inter.mp hx12 with ⟨hx1, hx2⟩
          exact Finset.mem_inter.mpr ⟨hx1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx2⟩)⟩
        have hle := Finset.card_le_card hsub
        rw [hsh2]
        by_cases hj1 : j ∈ B₁
        · have hi_not : i ∉ (B₁ ∩ A₂).erase j := fun h =>
            hA₂_cond.2 (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).2
          have hsub' : insert i ((B₁ ∩ A₂).erase j) ⊆ B₁ ∩ insert i (A₂.erase j) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with hxi | hx'
            · subst x; exact Finset.mem_inter.mpr ⟨hi1, Finset.mem_insert_self i _⟩
            · exact hsub hx'
          have hle' := Finset.card_le_card hsub'
          rw [Finset.card_insert_of_notMem hi_not,
            Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hj1, hA₂_cond.1⟩)] at hle'
          have h12 := hF B₁ h1F A₂ hA₂
          have hpos : 1 ≤ (B₁ ∩ A₂).card := Finset.one_le_card.mpr ⟨j, Finset.mem_inter.mpr ⟨hj1, hA₂_cond.1⟩⟩
          omega
        · have hnot : j ∉ B₁ ∩ A₂ := fun h => hj1 (Finset.mem_inter.mp h).1
          rw [Finset.erase_eq_of_notMem hnot] at hle
          exact le_trans (hF B₁ h1F A₂ hA₂) hle
      · by_cases hj1 : j ∈ B₁
        · have h1shF : shift i j B₁ ∈ F := by
            rcases h1sh with h | h
            · exact h
            · exfalso
              have hne : shift i j B₁ ≠ B₁ := by
                rw [shift, if_pos ⟨hj1, hi1⟩]
                intro heq
                exact hi1 (heq ▸ Finset.mem_insert_self i _)
              exact hne h
          have hsh1 : shift i j B₁ = insert i (B₁.erase j) := by simp [shift, hj1, hi1]
          have hsub : (shift i j B₁ ∩ A₂) ⊆ B₁ ∩ shift i j A₂ := by
            intro x hx
            rw [hsh1] at hx
            rw [hsh2]
            rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
            rcases Finset.mem_insert.mp hx1 with hxi | hx1'
            · subst x; exact absurd hx2 hA₂_cond.2
            · rcases Finset.mem_erase.mp hx1' with ⟨hxj, hxB₁⟩
              exact Finset.mem_inter.mpr ⟨hxB₁, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx2⟩)⟩
          exact le_trans (hF _ h1shF A₂ hA₂) (Finset.card_le_card hsub)
        · have hsub : B₁ ∩ A₂ ⊆ B₁ ∩ shift i j A₂ := by
            intro x hx
            rw [hsh2]
            rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
            have hxj : x ≠ j := fun h => hj1 (h ▸ hx1)
            exact Finset.mem_inter.mpr ⟨hx1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx2⟩)⟩
          exact le_trans (hF B₁ h1F A₂ hA₂) (Finset.card_le_card hsub)
  · rcases mem_shiftFam_iff.mp hB₂ with ⟨h2F, h2sh⟩ | ⟨h2nF, A₂, hA₂, rfl⟩
    · rw [Finset.inter_comm]
      have hA₁_cond : j ∈ A₁ ∧ i ∉ A₁ := by
        by_contra hc; exact h1nF (by simpa [shift, hc] using hA₁)
      have hsh1 : shift i j A₁ = insert i (A₁.erase j) := by simp [shift, hA₁_cond]
      by_cases hi2 : i ∈ B₂
      · have hsub : (B₂ ∩ A₁).erase j ⊆ B₂ ∩ insert i (A₁.erase j) := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxj, hx12⟩
          rcases Finset.mem_inter.mp hx12 with ⟨hx2, hx1⟩
          exact Finset.mem_inter.mpr ⟨hx2, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx1⟩)⟩
        rw [hsh1]
        by_cases hj2 : j ∈ B₂
        · have hi_not : i ∉ (B₂ ∩ A₁).erase j := fun h =>
            hA₁_cond.2 (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).2
          have hsub' : insert i ((B₂ ∩ A₁).erase j) ⊆ B₂ ∩ insert i (A₁.erase j) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with hxi | hx'
            · subst x; exact Finset.mem_inter.mpr ⟨hi2, Finset.mem_insert_self i _⟩
            · exact hsub hx'
          have hle' := Finset.card_le_card hsub'
          rw [Finset.card_insert_of_notMem hi_not,
            Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hj2, hA₁_cond.1⟩)] at hle'
          have h21 := hF B₂ h2F A₁ hA₁
          have hpos : 1 ≤ (B₂ ∩ A₁).card := Finset.one_le_card.mpr ⟨j, Finset.mem_inter.mpr ⟨hj2, hA₁_cond.1⟩⟩
          omega
        · have hnot : j ∉ B₂ ∩ A₁ := fun h => hj2 (Finset.mem_inter.mp h).1
          have hle := Finset.card_le_card hsub
          rw [Finset.erase_eq_of_notMem hnot] at hle
          exact le_trans (hF B₂ h2F A₁ hA₁) hle
      · by_cases hj2 : j ∈ B₂
        · have h2shF : shift i j B₂ ∈ F := by
            rcases h2sh with h | h
            · exact h
            · exfalso
              have hne : shift i j B₂ ≠ B₂ := by
                rw [shift, if_pos ⟨hj2, hi2⟩]
                intro heq
                exact hi2 (heq ▸ Finset.mem_insert_self i _)
              exact hne h
          have hsh2 : shift i j B₂ = insert i (B₂.erase j) := by simp [shift, hj2, hi2]
          have hsub : (shift i j B₂ ∩ A₁) ⊆ B₂ ∩ shift i j A₁ := by
            intro x hx
            rw [hsh2] at hx
            rw [hsh1]
            rcases Finset.mem_inter.mp hx with ⟨hx2, hx1⟩
            rcases Finset.mem_insert.mp hx2 with hxi | hx2'
            · subst x; exact absurd hx1 hA₁_cond.2
            · rcases Finset.mem_erase.mp hx2' with ⟨hxj, hxB₂⟩
              exact Finset.mem_inter.mpr ⟨hxB₂, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx1⟩)⟩
          exact le_trans (hF _ h2shF A₁ hA₁) (Finset.card_le_card hsub)
        · have hsub : B₂ ∩ A₁ ⊆ B₂ ∩ shift i j A₁ := by
            intro x hx
            rw [hsh1]
            rcases Finset.mem_inter.mp hx with ⟨hx2, hx1⟩
            have hxj : x ≠ j := fun h => hj2 (h ▸ hx2)
            exact Finset.mem_inter.mpr ⟨hx2, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx1⟩)⟩
          exact le_trans (hF B₂ h2F A₁ hA₁) (Finset.card_le_card hsub)
    · have hA₁_cond : j ∈ A₁ ∧ i ∉ A₁ := by
        by_contra hc; exact h1nF (by simpa [shift, hc] using hA₁)
      have hA₂_cond : j ∈ A₂ ∧ i ∉ A₂ := by
        by_contra hc; exact h2nF (by simpa [shift, hc] using hA₂)
      have hsh1 : shift i j A₁ = insert i (A₁.erase j) := by simp [shift, hA₁_cond]
      have hsh2 : shift i j A₂ = insert i (A₂.erase j) := by simp [shift, hA₂_cond]
      rw [hsh1, hsh2]
      have hsub : insert i ((A₁ ∩ A₂).erase j) ⊆ insert i (A₁.erase j) ∩ insert i (A₂.erase j) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxi | hx'
        · subst x; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self i _, Finset.mem_insert_self i _⟩
        · rcases Finset.mem_erase.mp hx' with ⟨hxj, hx12⟩
          rcases Finset.mem_inter.mp hx12 with ⟨hx1, hx2⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx1⟩),
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx2⟩)⟩
      have hi_not : i ∉ (A₁ ∩ A₂).erase j := fun h =>
        hA₁_cond.2 (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hi_not,
        Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hA₁_cond.1, hA₂_cond.1⟩)] at hle
      have h12 := hF A₁ hA₁ A₂ hA₂
      have hpos : 1 ≤ (A₁ ∩ A₂).card := Finset.one_le_card.mpr ⟨j, Finset.mem_inter.mpr ⟨hA₁_cond.1, hA₂_cond.1⟩⟩
      omega

def famWeight {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ F, setWeight A

def LeftCompressed {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ (i j : Fin n), i < j → ∀ A ∈ F, shift i j A ∈ F

lemma famWeight_shiftFam_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    {F : Finset (Finset (Fin n))} {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ F)
    (hnot : shift i j A₀ ∉ F) :
    famWeight (shiftFam i j F) < famWeight F := by
  unfold famWeight shiftFam
  have hinj : Set.InjOn (fun A => if shift i j A ∈ F then A else shift i j A) (F : Set (Finset (Fin n))) := by
    intro A hA B hB hEq
    dsimp only at hEq
    by_cases hAs : shift i j A ∈ F <;> by_cases hBs : shift i j B ∈ F
    · simpa [hAs, hBs] using hEq
    · exfalso; rw [if_pos hAs, if_neg hBs] at hEq; exact hBs (hEq ▸ hA)
    · exfalso; rw [if_neg hAs, if_pos hBs] at hEq; exact hAs (hEq.symm ▸ hB)
    · rw [if_neg hAs, if_neg hBs] at hEq
      have hA_cond : j ∈ A ∧ i ∉ A := by
        by_contra hc; exact hAs (by simpa [shift, hc] using hA)
      have hB_cond : j ∈ B ∧ i ∉ B := by
        by_contra hc; exact hBs (by simpa [shift, hc] using hB)
      have hEq' : insert i (A.erase j) = insert i (B.erase j) := by
        simpa [shift, hA_cond, hB_cond] using hEq
      ext x
      by_cases hxj : x = j
      · subst hxj; simp [hA_cond.1, hB_cond.1]
      · have hx := Finset.ext_iff.mp hEq' x
        by_cases hxi : x = i
        · subst hxi; simp [hA_cond.2, hB_cond.2]
        · simpa [Finset.mem_insert, Finset.mem_erase, hxi, hxj] using hx
  rw [Finset.sum_image hinj]
  apply Finset.sum_lt_sum
  · intro A hA
    by_cases hsh : shift i j A ∈ F
    · simp [hsh]
    · rw [if_neg hsh]
      have hA_cond : j ∈ A ∧ i ∉ A := by
        by_contra hc; exact hsh (by simpa [shift, hc] using hA)
      exact le_of_lt (shift_setWeight_lt hij hA_cond.1 hA_cond.2)
  · refine ⟨A₀, hA₀, ?_⟩
    rw [if_neg hnot]
    have hA₀_cond : j ∈ A₀ ∧ i ∉ A₀ := by
      by_contra hc; exact hnot (by simpa [shift, hc] using hA₀)
    exact shift_setWeight_lt hij hA₀_cond.1 hA₀_cond.2

lemma exists_leftCompressed {n k t : ℕ} (F : Finset (Finset (Fin n)))
    (hcard : ∀ A ∈ F, A.card = k) (hinter : TInter t F) :
    ∃ F' : Finset (Finset (Fin n)),
      F'.card = F.card ∧ (∀ A ∈ F', A.card = k) ∧ TInter t F' ∧ LeftCompressed F' := by
  induction hW : famWeight F using Nat.strong_induction_on generalizing F with
  | h W ih =>
    by_cases hLC : LeftCompressed F
    · exact ⟨F, rfl, hcard, hinter, hLC⟩
    · unfold LeftCompressed at hLC
      push Not at hLC
      rcases hLC with ⟨i, j, hij, A₀, hA₀, hnot⟩
      have hlt : famWeight (shiftFam i j F) < W := by
        rw [← hW]
        exact famWeight_shiftFam_lt hij hA₀ hnot
      obtain ⟨F', hF'card, hF'unif, hF'inter, hF'LC⟩ :=
        ih (famWeight (shiftFam i j F)) hlt (shiftFam i j F)
          (shiftFam_uniform i j hcard) (shiftFam_tInter i j hinter) rfl
      exact ⟨F', hF'card.trans (shiftFam_card i j F), hF'unif, hF'inter, hF'LC⟩

/-! ### Erdős-Ko-Rado (t = 1) via left-compression + split at Fin.last -/

lemma ekr_one : ∀ (n k : ℕ), 1 ≤ k → 2 * k ≤ n →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → TInter 1 F →
    F.card ≤ (n - 1).choose (k - 1) := by
  intro n
  induction n with
  | zero =>
    intro k hk h2k
    omega
  | succ m ih =>
    intro k hk h2k F hcard hinter
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right]
      by_contra hgt
      push Not at hgt
      obtain ⟨A, hA, B, hB, hne⟩ := Finset.one_lt_card.mp hgt
      have hAB := hinter A hA B hB
      have hA1 := hcard A hA
      have hB1 := hcard B hB
      have hsub1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub2 : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (hsub1.symm.trans hsub2)
    · by_cases heq : 2 * k = m + 1
      · -- Complement pairing: F and F.image (univ \ ·) are disjoint subsets of powersetCard k univ
        let Fc := F.image (fun A : Finset (Fin (m + 1)) => Finset.univ \ A)
        have hFc_card : Fc.card = F.card := by
          apply Finset.card_image_of_injOn
          intro A _ B _ hAB
          have := congrArg (fun X => Finset.univ \ X) hAB
          simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
        have hdisj : Disjoint F Fc := by
          rw [Finset.disjoint_left]
          intro A hA hAFc
          rcases Finset.mem_image.mp hAFc with ⟨B, hB, hBA⟩
          have h1 := hinter A hA B hB
          have hempty : A ∩ B = ∅ := by
            rw [← hBA]
            ext x
            simp
          rw [hempty, Finset.card_empty] at h1
          omega
        have hsub : F ∪ Fc ⊆ (Finset.univ : Finset (Fin (m + 1))).powersetCard k := by
          intro A hA
          rcases Finset.mem_union.mp hA with hAF | hAFc
          · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard A hAF⟩
          · rcases Finset.mem_image.mp hAFc with ⟨B, hB, rfl⟩
            refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hcard B hB]
            omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hFc_card, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin] at hle
        have hchoose : (m + 1) * m.choose (k - 1) = k * (m + 1).choose k := by
          have := Nat.add_one_mul_choose_eq m (k - 1)
          have hk' : k - 1 + 1 = k := by omega
          rw [hk'] at this
          linarith
        have h2c : (m + 1).choose k = 2 * m.choose (k - 1) := by
          have hkpos : 0 < k := by omega
          have : k * (m + 1).choose k = k * (2 * m.choose (k - 1)) := by
            rw [← hchoose, ← heq]; ring
          exact Nat.eq_of_mul_eq_mul_left hkpos this
        simp only [Nat.add_sub_cancel]
        omega
      · -- Strict case: 2 ≤ k and 2 * k ≤ m
        have hk2 : 2 ≤ k := by omega
        have h2km : 2 * k ≤ m := by omega
        obtain ⟨F', hF'card, hF'unif, hF'inter, hF'LC⟩ := exists_leftCompressed F hcard hinter
        rw [← hF'card]
        let u : Fin (m + 1) := Fin.last m
        let F0 : Finset (Finset (Fin m)) :=
          (F'.filter (fun A => u ∉ A)).image (fun A => A.preimage Fin.castSucc (Fin.castSucc_injective m).injOn)
        let F1 : Finset (Finset (Fin m)) :=
          (F'.filter (fun A => u ∈ A)).image (fun A => (A.erase u).preimage Fin.castSucc (Fin.castSucc_injective m).injOn)
        have hmap_sub : ∀ A : Finset (Fin (m + 1)), u ∉ A →
            (A.preimage Fin.castSucc (Fin.castSucc_injective m).injOn).image Fin.castSucc = A := by
          intro A hu
          ext x
          simp only [Finset.mem_image, Finset.mem_preimage]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hx
            have hxne : x ≠ u := fun h => hu (h ▸ hx)
            refine ⟨x.castPred hxne, ?_, Fin.castSucc_castPred x hxne⟩
            rwa [Fin.castSucc_castPred x hxne]
        have hF0_card : F0.card = (F'.filter (fun A => u ∉ A)).card := by
          apply Finset.card_image_of_injOn
          intro A hA B hB hEq
          have huA := (Finset.mem_filter.mp hA).2
          have huB := (Finset.mem_filter.mp hB).2
          have := congrArg (Finset.image Fin.castSucc) hEq
          rwa [hmap_sub A huA, hmap_sub B huB] at this
        have hF1_card : F1.card = (F'.filter (fun A => u ∈ A)).card := by
          apply Finset.card_image_of_injOn
          intro A hA B hB hEq
          have huA := (Finset.mem_filter.mp hA).2
          have huB := (Finset.mem_filter.mp hB).2
          have := congrArg (Finset.image Fin.castSucc) hEq
          rw [hmap_sub (A.erase u) (Finset.notMem_erase u A),
            hmap_sub (B.erase u) (Finset.notMem_erase u B)] at this
          have := congrArg (insert u) this
          rwa [Finset.insert_erase huA, Finset.insert_erase huB] at this
        have hsplit : F'.card = F0.card + F1.card := by
          rw [hF0_card, hF1_card]
          have hdisj : Disjoint (F'.filter (fun A => u ∉ A)) (F'.filter (fun A => u ∈ A)) := by
            rw [Finset.disjoint_left]
            intro A h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hunion : F'.filter (fun A => u ∉ A) ∪ F'.filter (fun A => u ∈ A) = F' := by
            ext A; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hF0_unif : ∀ E ∈ F0, E.card = k := by
          intro E hE
          rcases Finset.mem_image.mp hE with ⟨A, hA, rfl⟩
          rcases Finset.mem_filter.mp hA with ⟨hAF', huA⟩
          have := hmap_sub A huA
          rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective m), this]
          exact hF'unif A hAF'
        have hF0_inter : TInter 1 F0 := by
          intro E₁ hE₁ E₂ hE₂
          rcases Finset.mem_image.mp hE₁ with ⟨A₁, hA₁, rfl⟩
          rcases Finset.mem_image.mp hE₂ with ⟨A₂, hA₂, rfl⟩
          rcases Finset.mem_filter.mp hA₁ with ⟨hA₁F', hu1⟩
          rcases Finset.mem_filter.mp hA₂ with ⟨hA₂F', hu2⟩
          have h12 := hF'inter A₁ hA₁F' A₂ hA₂F'
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A₁ ∩ A₂).card)
          rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
          have hxne : x ≠ u := fun h => hu1 (h ▸ hx1)
          refine Finset.one_le_card.mpr ⟨x.castPred hxne, Finset.mem_inter.mpr ?_⟩
          simp [Fin.castSucc_castPred, hx1, hx2]
        have hF1_unif : ∀ E ∈ F1, E.card = k - 1 := by
          intro E hE
          rcases Finset.mem_image.mp hE with ⟨A, hA, rfl⟩
          rcases Finset.mem_filter.mp hA with ⟨hAF', huA⟩
          have := hmap_sub (A.erase u) (Finset.notMem_erase u A)
          rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective m), this,
            Finset.card_erase_of_mem huA, hF'unif A hAF']
        have hF1_inter : TInter 1 F1 := by
          intro E₁ hE₁ E₂ hE₂
          rcases Finset.mem_image.mp hE₁ with ⟨A₁, hA₁, rfl⟩
          rcases Finset.mem_image.mp hE₂ with ⟨A₂, hA₂, rfl⟩
          rcases Finset.mem_filter.mp hA₁ with ⟨hA₁F', hu1⟩
          rcases Finset.mem_filter.mp hA₂ with ⟨hA₂F', hu2⟩
          by_contra hlt
          push Not at hlt
          have hempty : (A₁.erase u).preimage Fin.castSucc (Fin.castSucc_injective m).injOn ∩
              (A₂.erase u).preimage Fin.castSucc (Fin.castSucc_injective m).injOn = ∅ :=
            Finset.card_eq_zero.mp (by omega)
          have hcardU : ((A₁.erase u).preimage Fin.castSucc (Fin.castSucc_injective m).injOn ∪
              (A₂.erase u).preimage Fin.castSucc (Fin.castSucc_injective m).injOn).card < m := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hempty),
              hF1_unif _ hE₁, hF1_unif _ hE₂]
            omega
          have hex : ∃ y : Fin m, y ∉ (A₁.erase u).preimage Fin.castSucc (Fin.castSucc_injective m).injOn ∪
              (A₂.erase u).preimage Fin.castSucc (Fin.castSucc_injective m).injOn := by
            by_contra hall
            push Not at hall
            have hsub : (Finset.univ : Finset (Fin m)) ⊆ _ := fun y _ => hall y
            have := Finset.card_le_card hsub
            rw [Finset.card_univ, Fintype.card_fin] at this
            omega
          rcases hex with ⟨y, hy⟩
          rw [Finset.mem_union, not_or] at hy
          have hy1 : y.castSucc ∉ A₁ := fun h =>
            hy.1 (Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last y, h⟩))
          have hy2 : y.castSucc ∉ A₂ := fun h =>
            hy.2 (Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last y, h⟩))
          have hsh_mem : shift y.castSucc u A₁ ∈ F' :=
            hF'LC y.castSucc u (Fin.castSucc_lt_last y) A₁ hA₁F'
          have hsh_eq : shift y.castSucc u A₁ = insert y.castSucc (A₁.erase u) := by
            simp [shift, hu1, hy1]
          have hdisj12 : shift y.castSucc u A₁ ∩ A₂ = ∅ := by
            rw [hsh_eq]
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, Finset.notMem_empty, iff_false]
            rintro ⟨rfl | ⟨hxne, hx1⟩, hx2⟩
            · exact hy2 hx2
            · have : x.castPred hxne ∈ (A₁.erase u).preimage Fin.castSucc (Fin.castSucc_injective m).injOn ∩
                  (A₂.erase u).preimage Fin.castSucc (Fin.castSucc_injective m).injOn := by
                refine Finset.mem_inter.mpr ⟨?_, ?_⟩ <;>
                  simp [Fin.castSucc_castPred, hxne, hx1, hx2]
              rw [hempty] at this
              exact Finset.notMem_empty _ this
          have h12 := hF'inter _ hsh_mem A₂ hA₂F'
          rw [hdisj12, Finset.card_empty] at h12
          omega
        have h0 := ih k hk h2km F0 hF0_unif hF0_inter
        have h1 := ih (k - 1) (by omega) (by omega) F1 hF1_unif hF1_inter
        have hpascal : (m - 1).choose (k - 1) + (m - 1).choose (k - 1 - 1) = m.choose (k - 1) := by
          have h1 : m = (m - 1) + 1 := by omega
          have h2 : k - 1 = (k - 2) + 1 := by omega
          have h3 : k - 1 - 1 = k - 2 := by omega
          rw [h3]
          conv_rhs => rw [h1, h2]
          rw [Nat.choose_succ_succ, h2, add_comm]
        simp only [Nat.add_sub_cancel]
        omega

lemma card_frankl_boundary {n k t : ℕ} (_ht : 1 ≤ t) (htk : t < k) (hn : n = 2 * k - t + 1) :
    (frankl n k 2 t (k - t)).card = (n - 1).choose k := by
  have hi : t + 2 * (k - t) = n - 1 := by omega
  have hti : t + (2 - 1) * (k - t) = k := by omega
  have hle_n : n - 1 ≤ n := Nat.sub_le n 1
  have hfeq : frankl n k 2 t (k - t) =
      ((Finset.univ : Finset (Fin (n - 1))).powersetCard k).image
        (Finset.image (Fin.castLE hle_n)) := by
    unfold frankl
    rw [hi, hti]
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    constructor
    · intro ⟨hAcard, hfilt⟩
      have hsub : A.filter (fun x : Fin n => x.val < n - 1) = A :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ A) (by omega)
      have hall : ∀ x ∈ A, x.val < n - 1 := by
        intro x hx
        rw [← hsub] at hx
        exact (Finset.mem_filter.mp hx).2
      let B : Finset (Fin (n - 1)) :=
        A.preimage (Fin.castLE hle_n) (Fin.castLE_injective hle_n).injOn
      have hBimg : B.image (Fin.castLE hle_n) = A := by
        ext x
        simp only [B, Finset.mem_image, Finset.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx
          exact ⟨⟨x.val, hall x hx⟩, hx, by ext; rfl⟩
      refine ⟨B, ?_, hBimg⟩
      rw [← Finset.card_image_of_injective B (Fin.castLE_injective hle_n), hBimg]
      exact hAcard
    · rintro ⟨B, hBcard, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Finset.card_image_of_injective B (Fin.castLE_injective hle_n)]
        exact hBcard
      · have hfilt : (B.image (Fin.castLE hle_n)).filter (fun x : Fin n => x.val < n - 1) =
            B.image (Fin.castLE hle_n) := by
          rw [Finset.filter_eq_self]
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
          exact y.isLt
        rw [hfilt, Finset.card_image_of_injective B (Fin.castLE_injective hle_n), hBcard]
  rw [hfeq, Finset.card_image_of_injective]
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro B₁ B₂ hEq
    ext y
    have := Finset.ext_iff.mp hEq (Fin.castLE hle_n y)
    simpa [Finset.mem_image, (Fin.castLE_injective hle_n).eq_iff] using this

lemma ak_boundary_case {n k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (hkn : k < n)
    (hn : n = 2 * k - t + 1)
    (F : Finset (Finset (Fin n))) (hcard : ∀ A ∈ F, A.card = k) (hinter : TInter t F) :
    ∃ i : ℕ, t + 2 * i ≤ n ∧ F.card ≤ (frankl n k 2 t i).card := by
  refine ⟨k - t, by omega, ?_⟩
  rw [card_frankl_boundary ht htk hn]
  let Fc : Finset (Finset (Fin n)) := F.image (fun A => Finset.univ \ A)
  have hFc_card : Fc.card = F.card := by
    apply Finset.card_image_of_injOn
    intro A _ B _ hEq
    have := congrArg (fun X => Finset.univ \ X) hEq
    simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
  have hFc_unif : ∀ A ∈ Fc, A.card = n - k := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hcard B hB]
  have hFc_inter : TInter 1 Fc := by
    intro A₁ hA₁ A₂ hA₂
    rcases Finset.mem_image.mp hA₁ with ⟨B₁, hB₁, rfl⟩
    rcases Finset.mem_image.mp hA₂ with ⟨B₂, hB₂, rfl⟩
    have hEq : (Finset.univ \ B₁) ∩ (Finset.univ \ B₂) = Finset.univ \ (B₁ ∪ B₂) := by
      ext x; simp [not_or]
    rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hunion := Finset.card_union_add_card_inter B₁ B₂
    have h12 := hinter B₁ hB₁ B₂ hB₂
    rw [hcard B₁ hB₁, hcard B₂ hB₂] at hunion
    omega
  have hekr := ekr_one n (n - k) (by omega) (by omega) Fc hFc_unif hFc_inter
  rw [hFc_card] at hekr
  have hsym : (n - 1).choose (n - k - 1) = (n - 1).choose k := by
    have := Nat.choose_symm (by omega : k ≤ n - 1)
    have hsub : n - 1 - k = n - k - 1 := by omega
    rwa [hsub] at this
  rwa [hsym] at hekr

/-! ### Part 2: Generating Sets, Support, Strict Slack Lemma, and Pushing-Pulling on B_s -/

def G0 {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter
    (fun E => E.card ≤ k ∧ ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, E ⊆ A → A ∈ F)

def genSet {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (G0 k F).filter (fun E => ∀ E' ∈ G0 k F, E' ⊆ E → E' = E)

def supp {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : ℕ :=
  (genSet k F).sup (fun E => E.sup (fun x => x.val + 1))

def initSeg (n s : ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun x => x.val < s)

lemma card_initSeg {n s : ℕ} (hs : s ≤ n) : (initSeg n s).card = s := by
  have hEq : initSeg n s = (Finset.univ : Finset (Fin s)).image (Fin.castLE hs) := by
    ext x
    simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx; exact ⟨⟨x.val, hx⟩, by ext; rfl⟩
    · rintro ⟨y, rfl⟩; exact y.isLt
  rw [hEq, Finset.card_image_of_injective _ (Fin.castLE_injective hs),
    Finset.card_univ, Fintype.card_fin]

def Dfam {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (initSeg n (supp k F)).powerset.filter (fun T => ∃ E ∈ genSet k F, E ⊆ T)

def wgt (n s k r : ℕ) : ℕ :=
  if r ≤ k then (n - s).choose (k - r) else 0

lemma mem_G0_iff {n k : ℕ} {F : Finset (Finset (Fin n))} {E : Finset (Fin n)} :
    E ∈ G0 k F ↔ E.card ≤ k ∧ ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, E ⊆ A → A ∈ F := by
  simp [G0]

lemma mem_F_imp_mem_G0 {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ F, A.card = k) {A : Finset (Fin n)} (hA : A ∈ F) : A ∈ G0 k F := by
  rw [mem_G0_iff]
  refine ⟨le_of_eq (hcard A hA), fun B hB hAB => ?_⟩
  have hBcard := (Finset.mem_powersetCard.mp hB).2
  have hEq : A = B := Finset.eq_of_subset_of_card_le hAB (by rw [hcard A hA, hBcard])
  rwa [← hEq]

lemma G0_upward {n k : ℕ} {F : Finset (Finset (Fin n))} {E T : Finset (Fin n)}
    (hE : E ∈ G0 k F) (hET : E ⊆ T) (hTk : T.card ≤ k) : T ∈ G0 k F := by
  rw [mem_G0_iff] at hE ⊢
  exact ⟨hTk, fun A hA hTA => hE.2 A hA (hET.trans hTA)⟩

lemma G0_leftCompressed {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hLC : LeftCompressed F) : LeftCompressed (G0 k F) := by
  intro i j hij E hE
  rw [mem_G0_iff] at hE ⊢
  refine ⟨by rw [shift_card]; exact hE.1, fun A hA hsub => ?_⟩
  by_cases hcond : j ∈ E ∧ i ∉ E
  · have hshE : shift i j E = insert i (E.erase j) := by simp [shift, hcond]
    rw [hshE] at hsub
    have hiA : i ∈ A := hsub (Finset.mem_insert_self i _)
    by_cases hjA : j ∈ A
    · -- E ⊆ A directly
      have hEA : E ⊆ A := by
        intro x hx
        by_cases hxj : x = j
        · subst hxj; exact hjA
        · exact hsub (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx⟩))
      exact hE.2 A hA hEA
    · -- A' = insert j (A.erase i) ⊇ E, so A' ∈ F, and shift i j A' = A ∈ F
      let A' : Finset (Fin n) := insert j (A.erase i)
      have hA'card : A'.card = k := by
        have hj' : j ∉ A.erase i := fun h => hjA (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hiA,
          (Finset.mem_powersetCard.mp hA).2]
        have hpos : 1 ≤ k := by
          have := (Finset.mem_powersetCard.mp hA).2
          have := Finset.one_le_card.mpr ⟨i, hiA⟩
          omega
        omega
      have hEA' : E ⊆ A' := by
        intro x hx
        by_cases hxj : x = j
        · rw [hxj]; exact Finset.mem_insert_self j _
        · have hxA : x ∈ A := hsub (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx⟩))
          have hxi : x ≠ i := fun h => hcond.2 (h ▸ hx)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, hxA⟩)
      have hA'F : A' ∈ F := hE.2 A' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA'card⟩) hEA'
      have hshA' : shift i j A' = A := by
        have hjA' : j ∈ A' := Finset.mem_insert_self j _
        have hiA' : i ∉ A' := by
          simp only [A', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨ne_of_lt hij, fun h => absurd rfl h⟩
        rw [shift, if_pos ⟨hjA', hiA'⟩]
        ext x
        simp only [A', Finset.mem_insert, Finset.mem_erase]
        by_cases hxi : x = i
        · subst hxi; simp [hiA]
        · by_cases hxj : x = j
          · subst hxj; simp [hjA, hxi]
          · simp [hxi, hxj]
      have := hLC i j hij A' hA'F
      rwa [hshA'] at this
  · have hshE : shift i j E = E := by simp [shift, hcond]
    rw [hshE] at hsub
    exact hE.2 A hA hsub

lemma G0_tInter {n k t : ℕ} (hkn : k ≤ n) (h2k : 2 * k < n + t)
    {F : Finset (Finset (Fin n))} (hinter : TInter t F) : TInter t (G0 k F) := by
  intro E₁ hE₁ E₂ hE₂
  rw [mem_G0_iff] at hE₁ hE₂
  let U : Finset (Fin n) := Finset.univ \ (E₁ ∪ E₂)
  have hU_card : U.card = n - (E₁ ∪ E₂).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hDisjU1 : Disjoint E₁ U := by
    rw [Finset.disjoint_left]; intro x hx hU; exact (Finset.mem_sdiff.mp hU).2 (Finset.mem_union_left _ hx)
  have hDisjU2 : Disjoint E₂ U := by
    rw [Finset.disjoint_left]; intro x hx hU; exact (Finset.mem_sdiff.mp hU).2 (Finset.mem_union_right _ hx)
  -- Helper: if A₁, A₂ ∈ powersetCard k univ with E₁ ⊆ A₁, E₂ ⊆ A₂ and A₁ ∪ A₂ = univ, contradiction
  have hcontra : ∀ A₁ A₂ : Finset (Fin n),
      A₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard k →
      A₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard k →
      E₁ ⊆ A₁ → E₂ ⊆ A₂ → A₁ ∪ A₂ = Finset.univ → False := by
    intro A₁ A₂ hA₁ hA₂ h1 h2 huniv
    have h12 := hinter A₁ (hE₁.2 A₁ hA₁ h1) A₂ (hE₂.2 A₂ hA₂ h2)
    have hu := Finset.card_union_add_card_inter A₁ A₂
    rw [(Finset.mem_powersetCard.mp hA₁).2, (Finset.mem_powersetCard.mp hA₂).2,
      huniv, Finset.card_univ, Fintype.card_fin] at hu
    omega
  by_cases h1 : k - E₁.card ≤ U.card
  · obtain ⟨X₁, hX₁sub, hX₁card⟩ := Finset.exists_subset_card_eq h1
    let A₁ := E₁ ∪ X₁
    have hDisj1 : Disjoint E₁ X₁ := Finset.disjoint_of_subset_right hX₁sub hDisjU1
    have hA₁card : A₁.card = k := by
      rw [Finset.card_union_of_disjoint hDisj1, hX₁card]; omega
    have hA₁mem : A₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₁card⟩
    let U' := U \ X₁
    have hU'card : U'.card = U.card - X₁.card := Finset.card_sdiff_of_subset hX₁sub
    by_cases h2 : k - E₂.card ≤ U'.card
    · obtain ⟨X₂, hX₂sub, hX₂card⟩ := Finset.exists_subset_card_eq h2
      let A₂ := E₂ ∪ X₂
      have hX₂U : X₂ ⊆ U := hX₂sub.trans Finset.sdiff_subset
      have hDisj2 : Disjoint E₂ X₂ := Finset.disjoint_of_subset_right hX₂U hDisjU2
      have hA₂card : A₂.card = k := by
        rw [Finset.card_union_of_disjoint hDisj2, hX₂card]; omega
      have hA₂mem : A₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₂card⟩
      have hInter : A₁ ∩ A₂ = E₁ ∩ E₂ := by
        ext x
        simp only [A₁, A₂, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx1, hx2 | hx2⟩
          · exact ⟨hx1, hx2⟩
          · exfalso; exact Finset.disjoint_left.mp hDisjU1 hx1 (hX₂U hx2)
          · exfalso; exact Finset.disjoint_left.mp hDisjU2 hx2 (hX₁sub hx1)
          · exfalso; exact (Finset.mem_sdiff.mp (hX₂sub hx2)).2 hx1
        · rintro ⟨hx1, hx2⟩; exact ⟨Or.inl hx1, Or.inl hx2⟩
      have h12 := hinter A₁ (hE₁.2 A₁ hA₁mem Finset.subset_union_left)
        A₂ (hE₂.2 A₂ hA₂mem Finset.subset_union_left)
      rwa [hInter] at h12
    · -- Extend E₂ ∪ U' arbitrarily to a k-set A₂
      exfalso
      have hDisjE2U' : Disjoint E₂ U' := Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjU2
      have hE2U'_card : (E₂ ∪ U').card = E₂.card + U'.card := Finset.card_union_of_disjoint hDisjE2U'
      have hE2U'_lt : (E₂ ∪ U').card < k := by omega
      have havail : k - (E₂ ∪ U').card ≤ (Finset.univ \ (E₂ ∪ U')).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨Y₂, hY₂sub, hY₂card⟩ := Finset.exists_subset_card_eq havail
      let A₂ := (E₂ ∪ U') ∪ Y₂
      have hDisjY2 : Disjoint (E₂ ∪ U') Y₂ := by
        rw [Finset.disjoint_left]
        intro x hx hxY
        exact (Finset.mem_sdiff.mp (hY₂sub hxY)).2 hx
      have hA₂card : A₂.card = k := by
        rw [Finset.card_union_of_disjoint hDisjY2, hY₂card]; omega
      have hA₂mem : A₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₂card⟩
      have huniv : A₁ ∪ A₂ = Finset.univ := by
        ext x
        simp only [A₁, A₂, U', U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
        by_cases hx1 : x ∈ E₁
        · exact Or.inl (Or.inl hx1)
        · by_cases hx2 : x ∈ E₂
          · exact Or.inr (Or.inl (Or.inl hx2))
          · by_cases hxX1 : x ∈ X₁
            · exact Or.inl (Or.inr hxX1)
            · exact Or.inr (Or.inl (Or.inr ⟨⟨trivial, by simp [hx1, hx2]⟩, hxX1⟩))
      exact hcontra A₁ A₂ hA₁mem hA₂mem Finset.subset_union_left
        (Finset.subset_union_left.trans Finset.subset_union_left) huniv
  · -- U.card < k - E₁.card: extend E₁ ∪ U arbitrarily to a k-set A₁
    exfalso
    have hE1U_card : (E₁ ∪ U).card = E₁.card + U.card := Finset.card_union_of_disjoint hDisjU1
    have hE1U_lt : (E₁ ∪ U).card < k := by omega
    have havail1 : k - (E₁ ∪ U).card ≤ (Finset.univ \ (E₁ ∪ U)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨Y₁, hY₁sub, hY₁card⟩ := Finset.exists_subset_card_eq havail1
    let A₁ := (E₁ ∪ U) ∪ Y₁
    have hDisjY1 : Disjoint (E₁ ∪ U) Y₁ := by
      rw [Finset.disjoint_left]
      intro x hx hxY
      exact (Finset.mem_sdiff.mp (hY₁sub hxY)).2 hx
    have hA₁card : A₁.card = k := by
      rw [Finset.card_union_of_disjoint hDisjY1, hY₁card]; omega
    have hA₁mem : A₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₁card⟩
    have hE₂_avail : k - E₂.card ≤ (Finset.univ \ E₂).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨Z₂, hZ₂sub, hZ₂card⟩ := Finset.exists_subset_card_eq hE₂_avail
    let A₂ := E₂ ∪ Z₂
    have hDisj2 : Disjoint E₂ Z₂ := by
      rw [Finset.disjoint_left]; intro x hx hZ; exact (Finset.mem_sdiff.mp (hZ₂sub hZ)).2 hx
    have hA₂card : A₂.card = k := by
      rw [Finset.card_union_of_disjoint hDisj2, hZ₂card]; omega
    have hA₂mem : A₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₂card⟩
    have huniv : A₁ ∪ A₂ = Finset.univ := by
      ext x
      simp only [A₁, A₂, U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
      by_cases hx1 : x ∈ E₁
      · exact Or.inl (Or.inl (Or.inl hx1))
      · by_cases hx2 : x ∈ E₂
        · exact Or.inr (Or.inl hx2)
        · exact Or.inl (Or.inl (Or.inr ⟨trivial, by simp [hx1, hx2]⟩))
    exact hcontra A₁ A₂ hA₁mem hA₂mem
      (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_left huniv

lemma exists_minimal_gen {n k : ℕ} {F : Finset (Finset (Fin n))} {E : Finset (Fin n)}
    (hE : E ∈ G0 k F) : ∃ E₀ ∈ genSet k F, E₀ ⊆ E := by
  induction hc : E.card using Nat.strong_induction_on generalizing E with
  | h m ih =>
    by_cases hmin : ∀ E' ∈ G0 k F, E' ⊆ E → E' = E
    · exact ⟨E, Finset.mem_filter.mpr ⟨hE, hmin⟩, Finset.Subset.refl E⟩
    · push Not at hmin
      rcases hmin with ⟨E', hE', hsub, hne⟩
      have hlt : E'.card < m := by
        rw [← hc]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      obtain ⟨E₀, hE₀, h0sub⟩ := ih E'.card hlt hE' rfl
      exact ⟨E₀, hE₀, h0sub.trans hsub⟩

lemma genSet_subset_initSeg {n k : ℕ} {F : Finset (Finset (Fin n))} {E : Finset (Fin n)}
    (hE : E ∈ genSet k F) : E ⊆ initSeg n (supp k F) := by
  intro x hx
  simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : x.val + 1 ≤ E.sup (fun y : Fin n => y.val + 1) := Finset.le_sup (f := fun y : Fin n => y.val + 1) hx
  have h2 : E.sup (fun y : Fin n => y.val + 1) ≤ supp k F :=
    Finset.le_sup (f := fun E : Finset (Fin n) => E.sup (fun y : Fin n => y.val + 1)) hE
  omega

lemma supp_le_n {n k : ℕ} (F : Finset (Finset (Fin n))) : supp k F ≤ n := by
  unfold supp
  refine Finset.sup_le fun E _ => Finset.sup_le fun x _ => ?_
  exact x.isLt

lemma mem_F_iff_inter_initSeg {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ F, A.card = k) {A : Finset (Fin n)}
    (hA : A ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
    A ∈ F ↔ A ∩ initSeg n (supp k F) ∈ Dfam k F := by
  constructor
  · intro hAF
    obtain ⟨E, hEg, hEA⟩ := exists_minimal_gen (mem_F_imp_mem_G0 hcard hAF)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, E, hEg, ?_⟩
    exact Finset.subset_inter hEA (genSet_subset_initSeg hEg)
  · intro hD
    rcases (Finset.mem_filter.mp hD).2 with ⟨E, hEg, hET⟩
    have hEG0 : E ∈ G0 k F := (Finset.mem_filter.mp hEg).1
    exact (mem_G0_iff.mp hEG0).2 A hA (hET.trans Finset.inter_subset_left)

lemma Dfam_tInter {n k t : ℕ} (hkn : k ≤ n) (h2k : 2 * k < n + t)
    {F : Finset (Finset (Fin n))} (hinter : TInter t F) : TInter t (Dfam k F) := by
  intro T₁ hT₁ T₂ hT₂
  rcases (Finset.mem_filter.mp hT₁).2 with ⟨E₁, hE₁, h1⟩
  rcases (Finset.mem_filter.mp hT₂).2 with ⟨E₂, hE₂, h2⟩
  have hG0 := G0_tInter hkn h2k hinter E₁ (Finset.mem_filter.mp hE₁).1 E₂ (Finset.mem_filter.mp hE₂).1
  exact le_trans hG0 (Finset.card_le_card (Finset.inter_subset_inter h1 h2))

lemma Dfam_upward {n k : ℕ} {F : Finset (Finset (Fin n))} {T₁ T₂ : Finset (Fin n)}
    (hT₁ : T₁ ∈ Dfam k F) (hsub : T₁ ⊆ T₂) (hT₂S : T₂ ⊆ initSeg n (supp k F)) :
    T₂ ∈ Dfam k F := by
  rcases (Finset.mem_filter.mp hT₁).2 with ⟨E, hEg, hE1⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT₂S, E, hEg, hE1.trans hsub⟩

lemma mem_Dfam_iff_mem_G0 {n k : ℕ} {F : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTS : T ⊆ initSeg n (supp k F)) (hTk : T.card ≤ k) :
    T ∈ Dfam k F ↔ T ∈ G0 k F := by
  constructor
  · intro hT
    rcases (Finset.mem_filter.mp hT).2 with ⟨E, hEg, hET⟩
    exact G0_upward (Finset.mem_filter.mp hEg).1 hET hTk
  · intro hT
    obtain ⟨E, hEg, hET⟩ := exists_minimal_gen hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTS, E, hEg, hET⟩

lemma Dfam_leftCompressed {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hLC : LeftCompressed F) {i j : Fin n} (hij : i < j)
    (hjS : j ∈ initSeg n (supp k F)) {T : Finset (Fin n)} (hT : T ∈ Dfam k F) :
    shift i j T ∈ Dfam k F := by
  have hiS : i ∈ initSeg n (supp k F) := by
    simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hjS ⊢
    exact lt_trans hij hjS
  rcases Finset.mem_filter.mp hT with ⟨hTS, E, hEg, hET⟩
  have hTS' : T ⊆ initSeg n (supp k F) := Finset.mem_powerset.mp hTS
  have hshTS : shift i j T ⊆ initSeg n (supp k F) := by
    unfold shift
    split_ifs with h
    · exact Finset.insert_subset hiS (Finset.erase_subset j T |>.trans hTS')
    · exact hTS'
  have hshEG0 : shift i j E ∈ G0 k F :=
    G0_leftCompressed hLC i j hij E (Finset.mem_filter.mp hEg).1
  obtain ⟨E₀, hE₀g, hE₀sub⟩ := exists_minimal_gen hshEG0
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hshTS, E₀, hE₀g,
    hE₀sub.trans (shift_mono_subset i j hET)⟩

lemma inter_union_sdiff_eq {α : Type*} [DecidableEq α] (A S : Finset α) :
    (A ∩ S) ∪ (A \ S) = A := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

lemma card_ext_with_inter {n s k : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = s) (hTS : T ⊆ S) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => A ∩ S = T)).card =
      wgt n s k T.card := by
  unfold wgt
  split_ifs with hTk
  · have hEq : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => A ∩ S = T) =
        ((Finset.univ \ S).powersetCard (k - T.card)).image (fun R => T ∪ R) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_image]
      constructor
      · intro ⟨hAcard, hAS⟩
        refine ⟨A \ S, ⟨?_, ?_⟩, ?_⟩
        · intro x hx; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
        · have hdisj : Disjoint (A ∩ S) (A \ S) := Finset.disjoint_left.mpr
            fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
          have hu : (A ∩ S) ∪ (A \ S) = A := inter_union_sdiff_eq A S
          have hc := Finset.card_union_of_disjoint hdisj
          rw [hu, hAcard, hAS] at hc
          omega
        · rw [← hAS]; exact inter_union_sdiff_eq A S
      · rintro ⟨R, ⟨hRsub, hRcard⟩, rfl⟩
        have hdisj : Disjoint T R := by
          rw [Finset.disjoint_left]
          intro x hxT hxR
          exact (Finset.mem_sdiff.mp (hRsub hxR)).2 (hTS hxT)
        refine ⟨?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
        · ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxT | hxR, hxS⟩
            · exact hxT
            · exfalso; exact (Finset.mem_sdiff.mp (hRsub hxR)).2 hxS
          · intro hxT; exact ⟨Or.inl hxT, hTS hxT⟩
    rw [hEq, Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, hS]
    · intro R₁ hR₁ R₂ hR₂ hU
      have h1sub := (Finset.mem_powersetCard.mp hR₁).1
      have h2sub := (Finset.mem_powersetCard.mp hR₂).1
      ext x
      have hx := Finset.ext_iff.mp hU x
      simp only [Finset.mem_union] at hx
      constructor
      · intro hx1
        have hxT : x ∉ T := fun h => (Finset.mem_sdiff.mp (h1sub hx1)).2 (hTS h)
        exact (hx.mp (Or.inr hx1)).resolve_left hxT
      · intro hx2
        have hxT : x ∉ T := fun h => (Finset.mem_sdiff.mp (h2sub hx2)).2 (hTS h)
        exact (hx.mpr (Or.inr hx2)).resolve_left hxT
  · apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAk, hAS⟩
    have hAcard := (Finset.mem_powersetCard.mp hAk).2
    have hle : T.card ≤ A.card := by rw [← hAS]; exact Finset.card_le_card Finset.inter_subset_left
    omega

lemma card_filter_inter_mem {n s k : ℕ} {S : Finset (Fin n)} (hS : S.card = s)
    {D : Finset (Finset (Fin n))} (hDS : ∀ T ∈ D, T ⊆ S) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => A ∩ S ∈ D)).card =
      ∑ T ∈ D, wgt n s k T.card := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => A ∩ S ∈ D))
    (t := D) (f := fun A => A ∩ S) (fun A hA => (Finset.mem_filter.mp hA).2)
  rw [hfib]
  apply Finset.sum_congr rfl
  intro T hT
  have hEq : (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => A ∩ S ∈ D)).filter
      (fun A => A ∩ S = T) =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => A ∩ S = T) := by
    ext A
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hAk, _⟩, hAT⟩; exact ⟨hAk, hAT⟩
    · rintro ⟨hAk, hAT⟩; exact ⟨⟨hAk, hAT ▸ hT⟩, hAT⟩
  rw [hEq, card_ext_with_inter hS (hDS T hT)]

lemma wgt_recurrence {n s k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) (_hslack : k - r + 1 ≤ n - s) :
    wgt n s k (r - 1) * (k - r + 1) = wgt n s k r * (n - s - (k - r)) := by
  have h1 : r - 1 ≤ k := by omega
  have h2 : k - (r - 1) = (k - r) + 1 := by omega
  simp only [wgt, if_pos h1, if_pos hrk, h2]
  have hch := Nat.choose_succ_right_eq (n - s) (k - r)
  linarith

def BsFam {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) (s₁ : Fin n) : Finset (Finset (Fin n)) :=
  (Dfam k F).filter (fun T => T.card ≤ k ∧ s₁ ∈ T ∧ T.erase s₁ ∉ Dfam k F)

lemma Bs_card_ge {n k t : ℕ} (ht : 1 ≤ t) (hkn : k < n) (h2k : 2 * k < n + t)
    {F : Finset (Finset (Fin n))} (hinter : TInter t F) (hLC : LeftCompressed F)
    (hts_lt : t < supp k F) {T : Finset (Fin n)}
    (hT : T ∈ BsFam k F ⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩) :
    t + 1 ≤ T.card := by
  set s := supp k F
  set S := initSeg n s
  set D := Dfam k F
  let s₁ : Fin n := ⟨s - 1, by have := supp_le_n (k := k) F; omega⟩
  have hsn : s ≤ n := supp_le_n F
  have hScard : S.card = s := card_initSeg hsn
  have hs₁S : s₁ ∈ S := by simp [S, initSeg, s₁]; omega
  have hDtInter : TInter t D := Dfam_tInter (le_of_lt hkn) h2k hinter
  rcases Finset.mem_filter.mp hT with ⟨hTD, _, hs₁T, _⟩
  have hs₁T' : s₁ ∈ T := hs₁T
  have hTge : t ≤ T.card := by
    have := hDtInter T hTD T hTD
    simpa using this
  by_contra hlt
  have hTeq : T.card = t := by omega
  have hltS : T.card < S.card := by omega
  obtain ⟨x, hxS, hxT⟩ := Finset.exists_mem_notMem_of_card_lt_card hltS
  have hxs₁ : x < s₁ := by
    have hxlt : x.val < s := (Finset.mem_filter.mp hxS).2
    have hxne : x ≠ s₁ := fun h => hxT (h ▸ hs₁T')
    have : x.val ≠ s - 1 := fun h => hxne (by ext; exact h)
    change x.val < s - 1
    omega
  have hshD : shift x s₁ T ∈ D := Dfam_leftCompressed hLC hxs₁ hs₁S hTD
  have hshEq : shift x s₁ T = insert x (T.erase s₁) := by simp [shift, hs₁T', hxT]
  have hinter_eq : shift x s₁ T ∩ T = T.erase s₁ := by
    rw [hshEq]
    ext y
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hyx | ⟨hyne, hyT⟩, hyT2⟩
      · subst y; exact absurd hyT2 hxT
      · exact ⟨hyne, hyT⟩
    · rintro ⟨hyne, hyT⟩
      exact ⟨Or.inr ⟨hyne, hyT⟩, hyT⟩
  have h12 := hDtInter _ hshD T hTD
  rw [hinter_eq, Finset.card_erase_of_mem hs₁T'] at h12
  omega

lemma Bs_strict_slack {n k : ℕ} {F : Finset (Finset (Fin n))} (hLC : LeftCompressed F)
    (hs_pos : 1 ≤ supp k F) {T : Finset (Fin n)}
    (hT : T ∈ BsFam k F ⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩) :
    k - T.card + 1 ≤ n - supp k F := by
  set s := supp k F
  set S := initSeg n s
  set D := Dfam k F
  let s₁ : Fin n := ⟨s - 1, by have := supp_le_n (k := k) F; omega⟩
  have hsn : s ≤ n := supp_le_n F
  have hScard : S.card = s := card_initSeg hsn
  have hs₁S : s₁ ∈ S := by simp [S, initSeg, s₁]; omega
  rcases Finset.mem_filter.mp hT with ⟨hTD, hTk, hs₁T, herase_not⟩
  have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hTD).1
  by_contra hbad
  have hns : n - s ≤ k - T.card := by omega
  have herase_G0 : T.erase s₁ ∈ G0 k F := by
    rw [mem_G0_iff]
    refine ⟨le_trans Finset.card_erase_le hTk, fun A hA hsub => ?_⟩
    by_cases hs₁A : s₁ ∈ A
    · have hTA : T ⊆ A := by
        intro x hx
        by_cases hxs : x = s₁
        · rw [hxs]; exact hs₁A
        · exact hsub (Finset.mem_erase.mpr ⟨hxs, hx⟩)
      exact (mem_G0_iff.mp ((mem_Dfam_iff_mem_G0 hTS hTk).mp hTD)).2 A hA hTA
    · have hAcard : A.card = k := (Finset.mem_powersetCard.mp hA).2
      have hAsdiff : (A \ S).card ≤ n - s := by
        have hsub' : A \ S ⊆ Finset.univ \ S :=
          Finset.sdiff_subset_sdiff (Finset.subset_univ A) (Finset.Subset.refl S)
        have := Finset.card_le_card hsub'
        rwa [Finset.card_sdiff_of_subset (Finset.subset_univ S),
          Finset.card_univ, Fintype.card_fin, hScard] at this
      have hdisj : Disjoint (A ∩ S) (A \ S) := Finset.disjoint_left.mpr
        fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      have hApart : (A ∩ S).card + (A \ S).card = k := by
        rw [← Finset.card_union_of_disjoint hdisj, inter_union_sdiff_eq, hAcard]
      have hAS_gt : (T.erase s₁).card < (A ∩ S).card := by
        rw [Finset.card_erase_of_mem hs₁T]
        have hTpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨s₁, hs₁T⟩
        omega
      obtain ⟨x, hxAS, hxnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hAS_gt
      rcases Finset.mem_inter.mp hxAS with ⟨hxA, hxS⟩
      have hxne : x ≠ s₁ := fun h => hs₁A (h ▸ hxA)
      have hxnotT : x ∉ T := fun h => hxnot (Finset.mem_erase.mpr ⟨hxne, h⟩)
      have hxs₁ : x < s₁ := by
        have hxlt : x.val < s := (Finset.mem_filter.mp hxS).2
        have : x.val ≠ s - 1 := fun h => hxne (by ext; exact h)
        change x.val < s - 1
        omega
      have hshD : shift x s₁ T ∈ D := Dfam_leftCompressed hLC hxs₁ hs₁S hTD
      have hshS : shift x s₁ T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hshD).1
      have hshk : (shift x s₁ T).card ≤ k := by rw [shift_card]; exact hTk
      have hshG0 : shift x s₁ T ∈ G0 k F := (mem_Dfam_iff_mem_G0 hshS hshk).mp hshD
      have hshA : shift x s₁ T ⊆ A := by
        rw [shift, if_pos ⟨hs₁T, hxnotT⟩]
        exact Finset.insert_subset hxA hsub
      exact (mem_G0_iff.mp hshG0).2 A hA hshA
  exact herase_not ((mem_Dfam_iff_mem_G0 ((Finset.erase_subset s₁ T).trans hTS)
    (le_trans Finset.card_erase_le hTk)).mpr herase_G0)

lemma Bs_magic_union {n k t : ℕ} (ht : 1 ≤ t) (hkn : k < n) (h2k : 2 * k < n + t)
    {F : Finset (Finset (Fin n))} (hinter : TInter t F) (hLC : LeftCompressed F)
    (hs_pos : 1 ≤ supp k F)
    {T₁ T₂ : Finset (Fin n)} (hT₁ : T₁ ∈ Dfam k F) (hT₂ : T₂ ∈ Dfam k F)
    (hs₁1 : (⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩ : Fin n) ∈ T₁)
    (hs₁2 : (⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩ : Fin n) ∈ T₂)
    (hcard12 : (T₁ ∩ T₂).card = t) :
    T₁ ∪ T₂ = initSeg n (supp k F) ∧ T₁.card + T₂.card = supp k F + t := by
  set s := supp k F
  set S := initSeg n s
  set D := Dfam k F
  let s₁ : Fin n := ⟨s - 1, by have := supp_le_n (k := k) F; omega⟩
  have hsn : s ≤ n := supp_le_n F
  have hScard : S.card = s := card_initSeg hsn
  have hs₁S : s₁ ∈ S := by simp [S, initSeg, s₁]; omega
  have hDtInter : TInter t D := Dfam_tInter (le_of_lt hkn) h2k hinter
  have h1S : T₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
  have h2S : T₂ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
  have hs₁1' : s₁ ∈ T₁ := hs₁1
  have hs₁2' : s₁ ∈ T₂ := hs₁2
  have hunion : T₁ ∪ T₂ = S := by
    by_contra hne
    have hsub : T₁ ∪ T₂ ⊆ S := Finset.union_subset h1S h2S
    have hlt : (T₁ ∪ T₂).card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    obtain ⟨x, hxS, hxU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_union, not_or] at hxU
    have hxne : x ≠ s₁ := fun h => hxU.1 (h ▸ hs₁1')
    have hxs₁ : x < s₁ := by
      have hxlt : x.val < s := (Finset.mem_filter.mp hxS).2
      have : x.val ≠ s - 1 := fun h => hxne (by ext; exact h)
      change x.val < s - 1
      omega
    have hshD : shift x s₁ T₁ ∈ D := Dfam_leftCompressed hLC hxs₁ hs₁S hT₁
    have hshEq : shift x s₁ T₁ = insert x (T₁.erase s₁) := by simp [shift, hs₁1', hxU.1]
    have hinter_eq : shift x s₁ T₁ ∩ T₂ = (T₁ ∩ T₂).erase s₁ := by
      rw [hshEq]
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hyx | ⟨hyne, hy1⟩, hy2⟩
        · subst y; exact absurd hy2 hxU.2
        · exact ⟨hyne, hy1, hy2⟩
      · rintro ⟨hyne, hy1, hy2⟩
        exact ⟨Or.inr ⟨hyne, hy1⟩, hy2⟩
    have h12 := hDtInter _ hshD T₂ hT₂
    rw [hinter_eq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hs₁1', hs₁2'⟩), hcard12] at h12
    omega
  refine ⟨hunion, ?_⟩
  have hu := Finset.card_union_add_card_inter T₁ T₂
  rw [hunion, hScard, hcard12] at hu
  omega

lemma Bs_push_pull {n k t : ℕ} (ht : 1 ≤ t) (hkn : k < n) (h2k : 2 * k < n + t)
    {F : Finset (Finset (Fin n))} (hcard : ∀ A ∈ F, A.card = k)
    (hinter : TInter t F) (hLC : LeftCompressed F)
    (hmax : ∀ F' : Finset (Finset (Fin n)), (∀ A ∈ F', A.card = k) → TInter t F' → F'.card ≤ F.card)
    (hts_lt : t < supp k F)
    (X Y : Finset (Finset (Fin n)))
    (hXBs : X ⊆ BsFam k F ⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩)
    (hYBs : Y ⊆ BsFam k F ⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩)
    (hXind : ∀ T₁ ∈ X, ∀ T₂ ∈ X, T₁ ≠ T₂ → t + 1 ≤ (T₁ ∩ T₂).card)
    (hXY : ∀ T₁ ∈ X, ∀ T₂ ∈ BsFam k F ⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩ \ Y,
      t + 1 ≤ (T₁ ∩ T₂).card) :
    ∑ T ∈ X, wgt n (supp k F) k (T.card - 1) ≤ ∑ T ∈ Y, wgt n (supp k F) k T.card := by
  set s := supp k F
  set S := initSeg n s
  set D := Dfam k F
  let s₁ : Fin n := ⟨s - 1, by have := supp_le_n (k := k) F; omega⟩
  set Bs := BsFam k F s₁
  have hsn : s ≤ n := supp_le_n F
  have hScard : S.card = s := card_initSeg hsn
  have hDtInter : TInter t D := Dfam_tInter (le_of_lt hkn) h2k hinter
  let X' : Finset (Finset (Fin n)) := X.image (fun T => T.erase s₁)
  let F_add : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => A ∩ S ∈ X')
  let F_rem : Finset (Finset (Fin n)) := F.filter (fun A => A ∩ S ∈ Y)
  let F' : Finset (Finset (Fin n)) := (F \ F_rem) ∪ F_add
  have hF'_unif : ∀ A ∈ F', A.card = k := by
    intro A hA
    rcases Finset.mem_union.mp hA with h1 | h2
    · exact hcard A (Finset.mem_sdiff.mp h1).1
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
  have hmix : ∀ B₁ ∈ F_add, ∀ B₂ ∈ F \ F_rem, t ≤ (B₁ ∩ B₂).card := by
    intro B₁ hB₁ B₂ hB₂
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hB₁).2 with ⟨T₁, hT₁X, hT₁eq⟩
    have hT₁Bs := hXBs hT₁X
    rcases Finset.mem_filter.mp hT₁Bs with ⟨hT₁D, _, _, _⟩
    rcases Finset.mem_sdiff.mp hB₂ with ⟨hB₂F, hB₂nrem⟩
    have hB₂k : B₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard B₂ hB₂F⟩
    set T₂ := B₂ ∩ S
    have hT₂D : T₂ ∈ D := (mem_F_iff_inter_initSeg hcard hB₂k).mp hB₂F
    have hT₂k : T₂.card ≤ k := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := B₂) (s₂ := S))
      rwa [hcard B₂ hB₂F] at this
    have hT₂nY : T₂ ∉ Y := fun h => hB₂nrem (Finset.mem_filter.mpr ⟨hB₂F, h⟩)
    have hsub_inter : (B₁ ∩ S) ∩ (B₂ ∩ S) ⊆ B₁ ∩ B₂ :=
      Finset.inter_subset_inter Finset.inter_subset_left Finset.inter_subset_left
    refine le_trans ?_ (Finset.card_le_card hsub_inter)
    rw [← hT₁eq]
    by_cases hT₂Bs : T₂ ∈ Bs
    · have h12 := hXY T₁ hT₁X T₂ (Finset.mem_sdiff.mpr ⟨hT₂Bs, hT₂nY⟩)
      have heq : T₁.erase s₁ ∩ T₂ = (T₁ ∩ T₂).erase s₁ := by
        ext x; simp [Finset.mem_inter, Finset.mem_erase]
      rw [heq]
      by_cases hm : s₁ ∈ T₁ ∩ T₂
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    · by_cases hs₁2 : s₁ ∈ T₂
      · have her2D : T₂.erase s₁ ∈ D := by
          by_contra hnot
          exact hT₂Bs (Finset.mem_filter.mpr ⟨hT₂D, hT₂k, hs₁2, hnot⟩)
        have heq : T₁.erase s₁ ∩ T₂ = T₁ ∩ T₂.erase s₁ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase]
          tauto
        rw [heq]
        exact hDtInter T₁ hT₁D (T₂.erase s₁) her2D
      · have heq : T₁.erase s₁ ∩ T₂ = T₁ ∩ T₂ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => hs₁2 (h ▸ h2), h1⟩, h2⟩
        rw [heq]
        exact hDtInter T₁ hT₁D T₂ hT₂D
  have hF'_inter : TInter t F' := by
    intro A₁ hA₁ A₂ hA₂
    rcases Finset.mem_union.mp hA₁ with h1 | h1 <;> rcases Finset.mem_union.mp hA₂ with h2 | h2
    · exact hinter A₁ (Finset.mem_sdiff.mp h1).1 A₂ (Finset.mem_sdiff.mp h2).1
    · rw [Finset.inter_comm]; exact hmix A₂ h2 A₁ h1
    · exact hmix A₁ h1 A₂ h2
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).2 with ⟨T₁, hT₁X, hT₁eq⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).2 with ⟨T₂, hT₂X, hT₂eq⟩
      have hsub_inter : (A₁ ∩ S) ∩ (A₂ ∩ S) ⊆ A₁ ∩ A₂ :=
        Finset.inter_subset_inter Finset.inter_subset_left Finset.inter_subset_left
      refine le_trans ?_ (Finset.card_le_card hsub_inter)
      rw [← hT₁eq, ← hT₂eq]
      by_cases hEq : T₁ = T₂
      · subst hEq
        rw [Finset.inter_self, Finset.card_erase_of_mem (Finset.mem_filter.mp (hXBs hT₁X)).2.2.1]
        have := Bs_card_ge ht hkn h2k hinter hLC hts_lt (hXBs hT₁X)
        omega
      · have h12 := hXind T₁ hT₁X T₂ hT₂X hEq
        have heq : T₁.erase s₁ ∩ T₂.erase s₁ = (T₁ ∩ T₂).erase s₁ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase]
          tauto
        rw [heq]
        by_cases hm : s₁ ∈ T₁ ∩ T₂
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
  have hdisj : Disjoint (F \ F_rem) F_add := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    have hAF := (Finset.mem_sdiff.mp hA1).1
    have hAk : A ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard A hAF⟩
    have hAD : A ∩ S ∈ D := (mem_F_iff_inter_initSeg hcard hAk).mp hAF
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hA2).2 with ⟨T, hTX, hTeq⟩
    have hnotD := (Finset.mem_filter.mp (hXBs hTX)).2.2.2
    exact hnotD (hTeq ▸ hAD)
  have hF'_card : F'.card = F.card - F_rem.card + F_add.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ F)]
  have hFrem_le : F_rem.card ≤ F.card := Finset.card_le_card (Finset.filter_subset _ F)
  have hle_max := hmax F' hF'_unif hF'_inter
  have hadd_le_rem : F_add.card ≤ F_rem.card := by omega
  have hX'subS : ∀ U ∈ X', U ⊆ S := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨T, hTX, rfl⟩
    exact (Finset.erase_subset s₁ T).trans
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hXBs hTX)).1).1)
  have hF_add_card : F_add.card = ∑ T ∈ X, wgt n s k (T.card - 1) := by
    rw [card_filter_inter_mem hScard hX'subS]
    have hinj : Set.InjOn (fun T : Finset (Fin n) => T.erase s₁) (X : Set (Finset (Fin n))) := by
      intro T₁ hT₁ T₂ hT₂ hEq
      have hs1 := (Finset.mem_filter.mp (hXBs hT₁)).2.2.1
      have hs2 := (Finset.mem_filter.mp (hXBs hT₂)).2.2.1
      have := congrArg (insert s₁) hEq
      rwa [Finset.insert_erase hs1, Finset.insert_erase hs2] at this
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp (hXBs hT)).2.2.1]
  have hYsubS : ∀ T ∈ Y, T ⊆ S := by
    intro T hT
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hYBs hT)).1).1
  have hF_rem_eq : F_rem = ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => A ∩ S ∈ Y) := by
    ext A
    simp only [F_rem, Finset.mem_filter]
    constructor
    · rintro ⟨hAF, hAY⟩
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard A hAF⟩, hAY⟩
    · rintro ⟨hAk, hAY⟩
      have hAD : A ∩ S ∈ D := (Finset.mem_filter.mp (hYBs hAY)).1
      exact ⟨(mem_F_iff_inter_initSeg hcard hAk).mpr hAD, hAY⟩
  have hF_rem_card : F_rem.card = ∑ T ∈ Y, wgt n s k T.card := by
    rw [hF_rem_eq, card_filter_inter_mem hScard hYsubS]
  omega

lemma Bs_size_eq {n k t : ℕ} (ht : 1 ≤ t) (hkn : k < n) (hn2 : 2 * k - t + 2 ≤ n)
    {F : Finset (Finset (Fin n))} (hcard : ∀ A ∈ F, A.card = k)
    (hinter : TInter t F) (hLC : LeftCompressed F)
    (hmax : ∀ F' : Finset (Finset (Fin n)), (∀ A ∈ F', A.card = k) → TInter t F' → F'.card ≤ F.card)
    (hts_lt : t < supp k F)
    {T₀ : Finset (Fin n)}
    (hT₀ : T₀ ∈ BsFam k F ⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩) :
    2 * T₀.card = supp k F + t := by
  set s := supp k F
  set S := initSeg n s
  set D := Dfam k F
  let s₁ : Fin n := ⟨s - 1, by have := supp_le_n (k := k) F; omega⟩
  set Bs := BsFam k F s₁
  have hsn : s ≤ n := supp_le_n F
  have hScard : S.card = s := card_initSeg hsn
  have h2k : 2 * k < n + t := by omega
  have hDtInter : TInter t D := Dfam_tInter (le_of_lt hkn) h2k hinter
  set a := T₀.card
  by_contra hne
  let b := s + t - a
  have ha_le : a ≤ s := by
    have hS0 : T₀ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT₀).1).1
    have := Finset.card_le_card hS0; omega
  have ha_ge : t + 1 ≤ a := Bs_card_ge ht hkn h2k hinter hLC hts_lt hT₀
  have hab : a + b = s + t := by omega
  have hane : a ≠ b := by omega
  let Ha := Bs.filter (fun T => T.card = a)
  let Hb := Bs.filter (fun T => T.card = b)
  have hHa_ne : Ha.Nonempty := ⟨T₀, Finset.mem_filter.mpr ⟨hT₀, rfl⟩⟩
  have h_no_t : ∀ (p q : ℕ), p + q ≠ s + t →
      ∀ T₁ ∈ Bs, T₁.card = p → ∀ T₂ ∈ Bs, T₂.card = q → t + 1 ≤ (T₁ ∩ T₂).card := by
    intro p q hpq T₁ h1Bs h1c T₂ h2Bs h2c
    rcases Finset.mem_filter.mp h1Bs with ⟨h1D, _, hs1, _⟩
    rcases Finset.mem_filter.mp h2Bs with ⟨h2D, _, hs2, _⟩
    have hge := hDtInter T₁ h1D T₂ h2D
    by_contra hlt
    have heq : (T₁ ∩ T₂).card = t := by omega
    have hm := (Bs_magic_union ht hkn h2k hinter hLC (by omega) h1D h2D hs1 hs2 heq).2
    omega
  have hpp1 := Bs_push_pull ht hkn h2k hcard hinter hLC hmax hts_lt Ha Hb
    (Finset.filter_subset _ Bs) (Finset.filter_subset _ Bs)
    (fun T₁ h1 T₂ h2 _ => h_no_t a a (by omega) T₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2
      T₂ (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h2).2)
    (fun T₁ h1 T₂ h2 => by
      rcases Finset.mem_sdiff.mp h2 with ⟨h2Bs, h2nHb⟩
      have h2ne : T₂.card ≠ b := fun h => h2nHb (Finset.mem_filter.mpr ⟨h2Bs, h⟩)
      exact h_no_t a T₂.card (by omega) T₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2 T₂ h2Bs rfl)
  have hpp2 := Bs_push_pull ht hkn h2k hcard hinter hLC hmax hts_lt Hb Ha
    (Finset.filter_subset _ Bs) (Finset.filter_subset _ Bs)
    (fun T₁ h1 T₂ h2 _ => h_no_t b b (by omega) T₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2
      T₂ (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h2).2)
    (fun T₁ h1 T₂ h2 => by
      rcases Finset.mem_sdiff.mp h2 with ⟨h2Bs, h2nHa⟩
      have h2ne : T₂.card ≠ a := fun h => h2nHa (Finset.mem_filter.mpr ⟨h2Bs, h⟩)
      exact h_no_t b T₂.card (by omega) T₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2 T₂ h2Bs rfl)
  have hsum_const : ∀ (H : Finset (Finset (Fin n))) (f : ℕ → ℕ) (c : ℕ),
      (∀ T ∈ H, T.card = c) → ∑ T ∈ H, f T.card = H.card * f c := by
    intro H f c hc
    calc ∑ T ∈ H, f T.card = ∑ _T ∈ H, f c := Finset.sum_congr rfl fun T hT => by rw [hc T hT]
      _ = H.card * f c := by simp
  rw [hsum_const Ha (fun r => wgt n s k (r - 1)) a (fun T hT => (Finset.mem_filter.mp hT).2),
      hsum_const Hb (fun r => wgt n s k r) b (fun T hT => (Finset.mem_filter.mp hT).2)] at hpp1
  rw [hsum_const Hb (fun r => wgt n s k (r - 1)) b (fun T hT => (Finset.mem_filter.mp hT).2),
      hsum_const Ha (fun r => wgt n s k r) a (fun T hT => (Finset.mem_filter.mp hT).2)] at hpp2
  have ha_k : a ≤ k := (Finset.mem_filter.mp hT₀).2.1
  have ha_slack : k - a + 1 ≤ n - s := Bs_strict_slack hLC (by omega) hT₀
  have hwa1_pos : 0 < wgt n s k (a - 1) := by
    simp only [wgt, if_pos (by omega : a - 1 ≤ k)]; exact Nat.choose_pos (by omega)
  have hHa_pos : 0 < Ha.card := Finset.card_pos.mpr hHa_ne
  have hHb_pos : 0 < Hb.card := by
    by_contra h0
    have h0' : Hb.card = 0 := by omega
    rw [h0', zero_mul] at hpp1
    have : 0 < Ha.card * wgt n s k (a - 1) := Nat.mul_pos hHa_pos hwa1_pos
    omega
  obtain ⟨T₁, hT₁Hb⟩ := Finset.card_pos.mp hHb_pos
  have hT₁Bs := (Finset.mem_filter.mp hT₁Hb).1
  have hT₁c : T₁.card = b := (Finset.mem_filter.mp hT₁Hb).2
  have hb_ge : t + 1 ≤ b := hT₁c ▸ Bs_card_ge ht hkn h2k hinter hLC hts_lt hT₁Bs
  have hb_k : b ≤ k := hT₁c ▸ (Finset.mem_filter.mp hT₁Bs).2.1
  have hb_slack : k - b + 1 ≤ n - s := hT₁c ▸ Bs_strict_slack hLC (by omega) hT₁Bs
  have hwa_pos : 0 < wgt n s k a := by
    simp only [wgt, if_pos ha_k]; exact Nat.choose_pos (by omega)
  have hwb_pos : 0 < wgt n s k b := by
    simp only [wgt, if_pos hb_k]; exact Nat.choose_pos (by omega)
  have hprod : (Ha.card * Hb.card) * (wgt n s k (a - 1) * wgt n s k (b - 1)) ≤
      (Ha.card * Hb.card) * (wgt n s k a * wgt n s k b) := by
    have := Nat.mul_le_mul hpp1 hpp2
    linarith
  have hw_ineq : wgt n s k (a - 1) * wgt n s k (b - 1) ≤ wgt n s k a * wgt n s k b :=
    Nat.le_of_mul_le_mul_left hprod (Nat.mul_pos hHa_pos hHb_pos)
  have hreca := wgt_recurrence (by omega : 1 ≤ a) ha_k ha_slack
  have hrecb := wgt_recurrence (by omega : 1 ≤ b) hb_k hb_slack
  have hmul : (wgt n s k a * wgt n s k b) * ((n - s - (k - a)) * (n - s - (k - b))) ≤
      (wgt n s k a * wgt n s k b) * ((k - a + 1) * (k - b + 1)) := by
    have h1 : (wgt n s k (a - 1) * wgt n s k (b - 1)) * ((k - a + 1) * (k - b + 1)) =
        (wgt n s k a * wgt n s k b) * ((n - s - (k - a)) * (n - s - (k - b))) := by
      calc (wgt n s k (a - 1) * wgt n s k (b - 1)) * ((k - a + 1) * (k - b + 1))
          = (wgt n s k (a - 1) * (k - a + 1)) * (wgt n s k (b - 1) * (k - b + 1)) := by ring
        _ = (wgt n s k a * (n - s - (k - a))) * (wgt n s k b * (n - s - (k - b))) := by rw [hreca, hrecb]
        _ = (wgt n s k a * wgt n s k b) * ((n - s - (k - a)) * (n - s - (k - b))) := by ring
    rw [← h1]
    exact Nat.mul_le_mul_right _ hw_ineq
  have hfac : (n - s - (k - a)) * (n - s - (k - b)) ≤ (k - a + 1) * (k - b + 1) :=
    Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos hwa_pos hwb_pos)
  have hc1 : k - b + 1 < n - s - (k - a) := by omega
  have hc2 : k - a + 1 < n - s - (k - b) := by omega
  have hgt : (k - b + 1) * (k - a + 1) < (n - s - (k - a)) * (n - s - (k - b)) :=
    Nat.mul_lt_mul_of_lt_of_lt hc1 hc2
  nlinarith

lemma Bs_star_pull {n k t i : ℕ} (ht : 1 ≤ t) (hkn : k < n) (h2k : 2 * k < n + t)
    {F : Finset (Finset (Fin n))} (hcard : ∀ A ∈ F, A.card = k)
    (hinter : TInter t F) (hLC : LeftCompressed F)
    (hmax : ∀ F' : Finset (Finset (Fin n)), (∀ A ∈ F', A.card = k) → TInter t F' → F'.card ≤ F.card)
    (hi : 1 ≤ i) (hs_eq : supp k F = t + 2 * i) (hti_k : t + i ≤ k)
    (hti_slack : k - (t + i) + 1 ≤ n - supp k F)
    (hBs_ne : (BsFam k F ⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩).Nonempty)
    (hBs_eq_ti : ∀ T ∈ BsFam k F ⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩, T.card = t + i) :
    i * (n - k - i) ≤ (t + i - 1) * (k - t - i + 1) := by
  set s := supp k F
  set S := initSeg n s
  set D := Dfam k F
  let s₁ : Fin n := ⟨s - 1, by have := supp_le_n (k := k) F; omega⟩
  set Bs := BsFam k F s₁
  have hts_lt : t < s := by omega
  have hsn : s ≤ n := supp_le_n F
  have hScard : S.card = s := card_initSeg hsn
  have hs₁S : s₁ ∈ S := by simp [S, initSeg, s₁]; omega
  have hDtInter : TInter t D := Dfam_tInter (le_of_lt hkn) h2k hinter
  let S' := S.erase s₁
  have hper_x : ∀ x ∈ S',
      (Bs.filter (fun T => x ∉ T)).card * wgt n s k (t + i - 1) ≤
        (Bs.filter (fun T => x ∈ T)).card * wgt n s k (t + i) := by
    intro x hxS'
    let Xx := Bs.filter (fun T => x ∉ T)
    let Yx := Bs.filter (fun T => x ∈ T)
    have hmiss : ∀ T₁ ∈ Bs, x ∉ T₁ → ∀ T₂ ∈ Bs, x ∉ T₂ → t + 1 ≤ (T₁ ∩ T₂).card := by
      intro T₁ h1Bs hx1 T₂ h2Bs hx2
      rcases Finset.mem_filter.mp h1Bs with ⟨h1D, _, hs1, _⟩
      rcases Finset.mem_filter.mp h2Bs with ⟨h2D, _, hs2, _⟩
      have hge := hDtInter T₁ h1D T₂ h2D
      by_contra hlt
      have heq : (T₁ ∩ T₂).card = t := by omega
      have hu := (Bs_magic_union ht hkn h2k hinter hLC (by omega) h1D h2D hs1 hs2 heq).1
      have hxU : x ∈ T₁ ∪ T₂ := hu.symm ▸ Finset.mem_of_mem_erase hxS'
      rcases Finset.mem_union.mp hxU with h | h
      · exact hx1 h
      · exact hx2 h
    have hpp := Bs_push_pull ht hkn h2k hcard hinter hLC hmax hts_lt Xx Yx
      (Finset.filter_subset _ Bs) (Finset.filter_subset _ Bs)
      (fun T₁ h1 T₂ h2 _ => hmiss T₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2
        T₂ (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h2).2)
      (fun T₁ h1 T₂ h2 => by
        rcases Finset.mem_sdiff.mp h2 with ⟨h2Bs, h2nYx⟩
        exact hmiss T₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2 T₂ h2Bs
          (fun h => h2nYx (Finset.mem_filter.mpr ⟨h2Bs, h⟩)))
    have hsumX : ∑ T ∈ Xx, wgt n s k (T.card - 1) = Xx.card * wgt n s k (t + i - 1) := by
      calc ∑ T ∈ Xx, wgt n s k (T.card - 1) = ∑ _T ∈ Xx, wgt n s k (t + i - 1) :=
            Finset.sum_congr rfl fun T hT => by rw [hBs_eq_ti T (Finset.mem_filter.mp hT).1]
        _ = Xx.card * wgt n s k (t + i - 1) := by simp
    have hsumY : ∑ T ∈ Yx, wgt n s k T.card = Yx.card * wgt n s k (t + i) := by
      calc ∑ T ∈ Yx, wgt n s k T.card = ∑ _T ∈ Yx, wgt n s k (t + i) :=
            Finset.sum_congr rfl fun T hT => by rw [hBs_eq_ti T (Finset.mem_filter.mp hT).1]
        _ = Yx.card * wgt n s k (t + i) := by simp
    rwa [hsumX, hsumY] at hpp
  have hsum_ineq := Finset.sum_le_sum hper_x
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hsum_ineq
  have hcnt_not : ∑ x ∈ S', (Bs.filter (fun T => x ∉ T)).card = Bs.card * i := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ T ∈ Bs, ∑ x ∈ S', (if x ∉ T then 1 else 0)
        = ∑ T ∈ Bs, (S'.filter (fun x => x ∉ T)).card := by
            apply Finset.sum_congr rfl; intro T _; rw [Finset.card_filter]
      _ = ∑ _T ∈ Bs, i := by
            apply Finset.sum_congr rfl
            intro T hT
            have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
            have hs₁T : s₁ ∈ T := (Finset.mem_filter.mp hT).2.2.1
            have hEq : S'.filter (fun x => x ∉ T) = S \ T := by
              ext x
              simp only [S', Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff]
              constructor
              · rintro ⟨⟨_, hxS⟩, hxT⟩; exact ⟨hxS, hxT⟩
              · rintro ⟨hxS, hxT⟩; exact ⟨⟨fun h => hxT (h ▸ hs₁T), hxS⟩, hxT⟩
            rw [hEq, Finset.card_sdiff_of_subset hTS, hScard, hBs_eq_ti T hT]
            omega
      _ = Bs.card * i := by simp
  have hcnt_in : ∑ x ∈ S', (Bs.filter (fun T => x ∈ T)).card = Bs.card * (t + i - 1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ T ∈ Bs, ∑ x ∈ S', (if x ∈ T then 1 else 0)
        = ∑ T ∈ Bs, (S'.filter (fun x => x ∈ T)).card := by
            apply Finset.sum_congr rfl; intro T _; rw [Finset.card_filter]
      _ = ∑ _T ∈ Bs, (t + i - 1) := by
            apply Finset.sum_congr rfl
            intro T hT
            have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
            have hs₁T : s₁ ∈ T := (Finset.mem_filter.mp hT).2.2.1
            have hEq : S'.filter (fun x => x ∈ T) = T.erase s₁ := by
              ext x
              simp only [S', Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨hne, _⟩, hxT⟩; exact ⟨hne, hxT⟩
              · rintro ⟨hne, hxT⟩; exact ⟨⟨hne, hTS hxT⟩, hxT⟩
            rw [hEq, Finset.card_erase_of_mem hs₁T, hBs_eq_ti T hT]
      _ = Bs.card * (t + i - 1) := by simp
  rw [hcnt_not, hcnt_in, mul_assoc, mul_assoc] at hsum_ineq
  have hBs_pos : 0 < Bs.card := Finset.card_pos.mpr hBs_ne
  have hw_ti : i * wgt n s k (t + i - 1) ≤ (t + i - 1) * wgt n s k (t + i) :=
    Nat.le_of_mul_le_mul_left hsum_ineq hBs_pos
  have hrec := wgt_recurrence (by omega : 1 ≤ t + i) hti_k hti_slack
  have hw_pos : 0 < wgt n s k (t + i) := by
    simp only [wgt, if_pos hti_k]; exact Nat.choose_pos (by omega)
  have hmul : wgt n s k (t + i) * (i * (n - s - (k - (t + i)))) ≤
      wgt n s k (t + i) * ((t + i - 1) * (k - (t + i) + 1)) := by
    have h1 : (i * wgt n s k (t + i - 1)) * (k - (t + i) + 1) =
        wgt n s k (t + i) * (i * (n - s - (k - (t + i)))) := by
      calc (i * wgt n s k (t + i - 1)) * (k - (t + i) + 1)
          = i * (wgt n s k (t + i - 1) * (k - (t + i) + 1)) := by ring
        _ = i * (wgt n s k (t + i) * (n - s - (k - (t + i)))) := by rw [hrec]
        _ = wgt n s k (t + i) * (i * (n - s - (k - (t + i)))) := by ring
    have h2 : ((t + i - 1) * wgt n s k (t + i)) * (k - (t + i) + 1) =
        wgt n s k (t + i) * ((t + i - 1) * (k - (t + i) + 1)) := by ring
    rw [← h1, ← h2]
    exact Nat.mul_le_mul_right _ hw_ti
  have hres := Nat.le_of_mul_le_mul_left hmul hw_pos
  have hrem1 : n - s - (k - (t + i)) = n - k - i := by omega
  have hrem2 : k - (t + i) + 1 = k - t - i + 1 := by omega
  rwa [hrem1, hrem2] at hres

lemma ak_support_lemma {n k t : ℕ} (ht : 1 ≤ t) (_htk : t < k) (hkn : k < n)
    (hn2 : 2 * k - t + 2 ≤ n)
    {F : Finset (Finset (Fin n))} (hFne : F.Nonempty) (hcard : ∀ A ∈ F, A.card = k)
    (hinter : TInter t F) (hLC : LeftCompressed F)
    (hmax : ∀ F' : Finset (Finset (Fin n)), (∀ A ∈ F', A.card = k) → TInter t F' → F'.card ≤ F.card) :
    t ≤ supp k F ∧ supp k F ≤ n ∧
    (supp k F = t → F ⊆ frankl n k 2 t 0) ∧
    (t < supp k F →
      2 ≤ t ∧
      ∃ i : ℕ, 1 ≤ i ∧ supp k F = t + 2 * i ∧ t + i ≤ k ∧ k - (t + i) + 1 ≤ n - supp k F ∧ supp k F < n ∧
        (∃ T₀ ∈ Dfam k F, T₀.card = t + i ∧
          (⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩ : Fin n) ∈ T₀ ∧
          T₀.erase ⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩ ∉ Dfam k F) ∧
        i * (n - k - i) ≤ (t + i - 1) * (k - t - i + 1)) := by
  set s := supp k F with hs_def
  set S := initSeg n s
  set D := Dfam k F
  have hsn : s ≤ n := supp_le_n F
  have hScard : S.card = s := card_initSeg hsn
  have h2k : 2 * k < n + t := by omega
  have hgne : (genSet k F).Nonempty := by
    rcases hFne with ⟨A, hA⟩
    obtain ⟨E, hEg, _⟩ := exists_minimal_gen (mem_F_imp_mem_G0 hcard hA)
    exact ⟨E, hEg⟩
  have hts : t ≤ s := by
    rcases hgne with ⟨E, hEg⟩
    have hEcard : t ≤ E.card := by
      have := G0_tInter (le_of_lt hkn) h2k hinter E (Finset.mem_filter.mp hEg).1 E (Finset.mem_filter.mp hEg).1
      simpa using this
    have hES := Finset.card_le_card (genSet_subset_initSeg hEg)
    rw [card_initSeg hsn] at hES
    omega
  refine ⟨hts, hsn, ?_, ?_⟩
  · intro hst A hAF
    have hst' : s = t := hst
    have hAk : A ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard A hAF⟩
    have hAD : A ∩ S ∈ D := (mem_F_iff_inter_initSeg hcard hAk).mp hAF
    rcases (Finset.mem_filter.mp hAD).2 with ⟨E, hEg, hEsub⟩
    have hEcard : t ≤ E.card := by
      have := G0_tInter (le_of_lt hkn) h2k hinter E (Finset.mem_filter.mp hEg).1 E (Finset.mem_filter.mp hEg).1
      simpa using this
    have hfilt : A.filter (fun x : Fin n => x.val < t) = A ∩ S := by
      ext x
      simp [S, initSeg, hst']
    unfold frankl
    simp only [Nat.mul_zero, Nat.add_zero, Finset.mem_filter]
    refine ⟨hAk, ?_⟩
    rw [hfilt]
    exact le_trans hEcard (Finset.card_le_card hEsub)
  · intro hts_lt
    let s₁ : Fin n := ⟨s - 1, by omega⟩
    have hexE : ∃ E ∈ genSet k F, s₁ ∈ E := by
      obtain ⟨E, hEg, hEsup⟩ := Finset.exists_mem_eq_sup (genSet k F) hgne
        (fun E => E.sup (fun x : Fin n => x.val + 1))
      have hEne : E.Nonempty := by
        have hEc : t ≤ E.card := by
          have := G0_tInter (le_of_lt hkn) h2k hinter E (Finset.mem_filter.mp hEg).1 E (Finset.mem_filter.mp hEg).1
          simpa using this
        exact Finset.card_pos.mp (by omega)
      obtain ⟨x, hxE, hxsup⟩ := Finset.exists_mem_eq_sup E hEne (fun x : Fin n => x.val + 1)
      have hxval : x.val + 1 = s := by
        rw [← hxsup, ← hEsup]
        exact hs_def.symm
      have hxeq : x = s₁ := by ext; dsimp [s₁]; omega
      exact ⟨E, hEg, hxeq ▸ hxE⟩
    have hBs_ne : (BsFam k F s₁).Nonempty := by
      rcases hexE with ⟨E, hEg, hs₁E⟩
      have hEG0 : E ∈ G0 k F := (Finset.mem_filter.mp hEg).1
      have hES : E ⊆ S := genSet_subset_initSeg hEg
      have hEk : E.card ≤ k := (mem_G0_iff.mp hEG0).1
      have hED : E ∈ D := (mem_Dfam_iff_mem_G0 hES hEk).mpr hEG0
      have herase_not : E.erase s₁ ∉ D := by
        intro hmem
        have herase_G0 : E.erase s₁ ∈ G0 k F :=
          (mem_Dfam_iff_mem_G0 ((Finset.erase_subset s₁ E).trans hES) (le_trans Finset.card_erase_le hEk)).mp hmem
        have hEq := (Finset.mem_filter.mp hEg).2 (E.erase s₁) herase_G0 (Finset.erase_subset s₁ E)
        exact Finset.notMem_erase s₁ E (hEq.symm ▸ hs₁E)
      exact ⟨E, Finset.mem_filter.mpr ⟨hED, hEk, hs₁E, herase_not⟩⟩
    obtain ⟨T₀, hT₀Bs⟩ := hBs_ne
    have h2T₀ := Bs_size_eq ht hkn hn2 hcard hinter hLC hmax hts_lt hT₀Bs
    let i := T₀.card - t
    have hi_pos : 1 ≤ i := by
      have := Bs_card_ge ht hkn h2k hinter hLC hts_lt hT₀Bs
      omega
    have hs_eq : s = t + 2 * i := by omega
    have hBs_eq_ti : ∀ T ∈ BsFam k F s₁, T.card = t + i := by
      intro T hT
      have := Bs_size_eq ht hkn hn2 hcard hinter hLC hmax hts_lt hT
      omega
    have hti_k : t + i ≤ k := by
      have := (Finset.mem_filter.mp hT₀Bs).2.1
      have := hBs_eq_ti T₀ hT₀Bs
      omega
    have hti_slack : k - (t + i) + 1 ≤ n - s := by
      have := Bs_strict_slack hLC (by omega) hT₀Bs
      have := hBs_eq_ti T₀ hT₀Bs
      omega
    have hsn_lt : s < n := by omega
    have hStarPull := Bs_star_pull ht hkn h2k hcard hinter hLC hmax hi_pos hs_eq hti_k hti_slack
      ⟨T₀, hT₀Bs⟩ hBs_eq_ti
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have ht1 : t = 1 := by omega
      subst ht1
      have h1 : i * (n - k - i) ≤ i * (k - i) := by
        have ha : 1 + i - 1 = i := by omega
        have hb : k - 1 - i + 1 = k - i := by omega
        rwa [ha, hb] at hStarPull
      have h2 := Nat.le_of_mul_le_mul_left h1 (by omega : 0 < i)
      omega
    refine ⟨ht2, i, hi_pos, hs_eq, hti_k, hti_slack, hsn_lt, ?_, hStarPull⟩
    rcases Finset.mem_filter.mp hT₀Bs with ⟨hT₀D, _, hs₁0, her0⟩
    exact ⟨T₀, hT₀D, hBs_eq_ti T₀ hT₀Bs, hs₁0, her0⟩

/-! ### Part 3: Reversed-Complement Duality and Finish of the Complete Intersection Theorem -/

def dualSet {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ \ A).image Fin.rev

def dualFam {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.image dualSet

lemma mem_dualSet_iff {n : ℕ} {A : Finset (Fin n)} {x : Fin n} :
    x ∈ dualSet A ↔ Fin.rev x ∉ A := by
  unfold dualSet
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [Fin.rev_rev]
  · intro hx
    exact ⟨Fin.rev x, hx, Fin.rev_rev x⟩

lemma dualSet_involutive {n : ℕ} (A : Finset (Fin n)) : dualSet (dualSet A) = A := by
  ext x
  simp [mem_dualSet_iff, Fin.rev_rev]

lemma dualSet_injective {n : ℕ} : Function.Injective (@dualSet n) := by
  intro A B h
  have := congrArg dualSet h
  rwa [dualSet_involutive, dualSet_involutive] at this

lemma dualSet_card {n : ℕ} (A : Finset (Fin n)) : (dualSet A).card = n - A.card := by
  unfold dualSet
  rw [Finset.card_image_of_injective _ Fin.rev_injective,
    Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]

lemma dualFam_card {n : ℕ} (F : Finset (Finset (Fin n))) : (dualFam F).card = F.card :=
  Finset.card_image_of_injective F dualSet_injective

lemma mem_dualFam_iff {n : ℕ} {F : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    dualSet A ∈ dualFam F ↔ A ∈ F := by
  unfold dualFam
  rw [Finset.mem_image]
  constructor
  · rintro ⟨B, hB, hEq⟩
    rwa [← dualSet_injective hEq]
  · intro hA; exact ⟨A, hA, rfl⟩

lemma dualFam_uniform {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ F, A.card = k) : ∀ B ∈ dualFam F, B.card = n - k := by
  intro B hB
  rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
  rw [dualSet_card, hcard A hA]

lemma dualFam_tInter {n k t : ℕ} {F : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ F, A.card = k) (hinter : TInter t F) :
    TInter (n + t - 2 * k) (dualFam F) := by
  intro B₁ hB₁ B₂ hB₂
  rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
  rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
  have hEq : dualSet A₁ ∩ dualSet A₂ = (Finset.univ \ (A₁ ∪ A₂)).image Fin.rev := by
    ext x
    simp only [Finset.mem_inter, mem_dualSet_iff, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_union, not_or]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨Fin.rev x, ⟨h1, h2⟩, Fin.rev_rev x⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; simpa [Fin.rev_rev] using And.intro h1 h2
  rw [hEq, Finset.card_image_of_injective _ Fin.rev_injective,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hu := Finset.card_union_add_card_inter A₁ A₂
  have h12 := hinter A₁ hA₁ A₂ hA₂
  rw [hcard A₁ hA₁, hcard A₂ hA₂] at hu
  omega

lemma dualFam_leftCompressed {n : ℕ} {F : Finset (Finset (Fin n))}
    (hLC : LeftCompressed F) : LeftCompressed (dualFam F) := by
  intro u v huv B hB
  rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
  by_cases hcond : v ∈ dualSet A ∧ u ∉ dualSet A
  · have hshB : shift u v (dualSet A) = insert u ((dualSet A).erase v) := by
      simp [shift, hcond]
    let u' := Fin.rev v
    let v' := Fin.rev u
    have huv' : u' < v' := Fin.rev_lt_rev.mpr huv
    have hu'A : u' ∉ A := mem_dualSet_iff.mp hcond.1
    have hv'A : v' ∈ A := by
      by_contra hnot
      exact hcond.2 (mem_dualSet_iff.mpr hnot)
    have hA'F : shift u' v' A ∈ F := hLC u' v' huv' A hA
    have hA'eq : shift u' v' A = insert u' (A.erase v') := by simp [shift, hv'A, hu'A]
    have hdual_eq : dualSet (shift u' v' A) = shift u v (dualSet A) := by
      rw [hshB, hA'eq]
      ext x
      simp only [mem_dualSet_iff, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      constructor
      · intro ⟨hne1, hne2⟩
        by_cases hxu : x = u
        · exact Or.inl hxu
        · refine Or.inr ⟨fun hxv => hne1 (by subst x; rfl), ?_⟩
          intro hxA
          exact hne2 (fun h => hxu (by
            have := congrArg Fin.rev h
            simpa [v', Fin.rev_rev] using this)) hxA
      · rintro (hxu | ⟨hxv, hxnot⟩)
        · subst x
          refine ⟨fun h => ne_of_lt huv (Fin.rev_injective h), fun h _ => h rfl⟩
        · refine ⟨fun h => hxv (Fin.rev_injective h), fun _ hxA => hxnot hxA⟩
    rw [← hdual_eq]
    exact mem_dualFam_iff.mpr hA'F
  · have hshB : shift u v (dualSet A) = dualSet A := by simp [shift, hcond]
    rw [hshB]
    exact mem_dualFam_iff.mpr hA

lemma dualFam_max {n k t : ℕ} (hkn : k ≤ n) (h2k : 2 * k ≤ n + t)
    {F : Finset (Finset (Fin n))}
    (hmax : ∀ F' : Finset (Finset (Fin n)), (∀ A ∈ F', A.card = k) → TInter t F' → F'.card ≤ F.card) :
    ∀ G : Finset (Finset (Fin n)), (∀ B ∈ G, B.card = n - k) → TInter (n + t - 2 * k) G →
      G.card ≤ (dualFam F).card := by
  intro G hGunif hGinter
  have hDG_unif : ∀ A ∈ dualFam G, A.card = k := by
    intro A hA
    have := dualFam_uniform hGunif A hA
    omega
  have hDG_inter : TInter t (dualFam G) := by
    have h := dualFam_tInter hGunif hGinter
    have hparam : n + (n + t - 2 * k) - 2 * (n - k) = t := by omega
    rwa [hparam] at h
  have hle := hmax (dualFam G) hDG_unif hDG_inter
  rwa [dualFam_card, ← dualFam_card F] at hle

lemma card_frankl_dual_zero {n k t : ℕ} (_ht : 1 ≤ t) (htk : t < k) (h2k : 2 * k ≤ n + t) :
    (frankl n (n - k) 2 (n + t - 2 * k) 0).card = (frankl n k 2 t (k - t)).card := by
  have hEq : frankl n (n - k) 2 (n + t - 2 * k) 0 = (frankl n k 2 t (k - t)).image dualSet := by
    ext B
    simp only [Finset.mem_image]
    constructor
    · intro hB
      refine ⟨dualSet B, ?_, dualSet_involutive B⟩
      unfold frankl at hB ⊢
      simp only [Nat.mul_zero, Nat.add_zero, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hB ⊢
      rcases hB with ⟨hBcard, hBfilt⟩
      have hsub : B.filter (fun x : Fin n => x.val < n + t - 2 * k) = initSeg n (n + t - 2 * k) := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
        · rw [card_initSeg (by omega)]; exact hBfilt
      refine ⟨by rw [dualSet_card, hBcard]; omega, ?_⟩
      have hti : t + (2 - 1) * (k - t) = k := by omega
      have ht2i : t + 2 * (k - t) = 2 * k - t := by omega
      rw [hti, ht2i]
      have hall : ∀ x ∈ dualSet B, x.val < 2 * k - t := by
        intro x hx
        have hnotB : Fin.rev x ∉ B := mem_dualSet_iff.mp hx
        by_contra hge
        have hlt : (Fin.rev x).val < n + t - 2 * k := by
          rw [Fin.val_rev]; omega
        have hmem : Fin.rev x ∈ initSeg n (n + t - 2 * k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [← hsub] at hmem
        exact hnotB (Finset.mem_filter.mp hmem).1
      have hfilt : (dualSet B).filter (fun x : Fin n => x.val < 2 * k - t) = dualSet B :=
        Finset.filter_eq_self.mpr hall
      rw [hfilt, dualSet_card, hBcard]
      omega
    · rintro ⟨A, hA, rfl⟩
      unfold frankl at hA ⊢
      simp only [Nat.mul_zero, Nat.add_zero, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hA ⊢
      rcases hA with ⟨hAcard, hAfilt⟩
      have hti : t + (2 - 1) * (k - t) = k := by omega
      have ht2i : t + 2 * (k - t) = 2 * k - t := by omega
      rw [hti, ht2i] at hAfilt
      have hAsub : A.filter (fun x : Fin n => x.val < 2 * k - t) = A :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ A) (by omega)
      refine ⟨by rw [dualSet_card, hAcard], ?_⟩
      have hseg : initSeg n (n + t - 2 * k) ⊆ (dualSet A).filter (fun x : Fin n => x.val < n + t - 2 * k) := by
        intro x hx
        have hxlt : x.val < n + t - 2 * k := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨mem_dualSet_iff.mpr ?_, hxlt⟩
        intro hmemA
        rw [← hAsub] at hmemA
        have hrevlt : (Fin.rev x).val < 2 * k - t := (Finset.mem_filter.mp hmemA).2
        rw [Fin.val_rev] at hrevlt
        omega
      have := Finset.card_le_card hseg
      rwa [card_initSeg (by omega)] at this
  rw [hEq, Finset.card_image_of_injective _ dualSet_injective]

lemma mem_F_of_inter_tail_eq {n k : ℕ} {F : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ F, A.card = k) {A₁ A₂ : Finset (Fin n)}
    (hA₁ : A₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard k)
    (hA₂ : A₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard k)
    (heq : A₁ ∩ (Finset.univ.filter (fun x : Fin n => n - supp (n - k) (dualFam F) ≤ x.val)) =
           A₂ ∩ (Finset.univ.filter (fun x : Fin n => n - supp (n - k) (dualFam F) ≤ x.val))) :
    A₁ ∈ F ↔ A₂ ∈ F := by
  set sc := supp (n - k) (dualFam F)
  have hsc_le : sc ≤ n := supp_le_n (dualFam F)
  have hdual_inter : dualSet A₁ ∩ initSeg n sc = dualSet A₂ ∩ initSeg n sc := by
    ext y
    simp only [Finset.mem_inter, mem_dualSet_iff, initSeg, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro ⟨hnot, hylt⟩ <;> refine ⟨?_, hylt⟩
    · intro h2
      have hrev_tail : n - sc ≤ (Fin.rev y).val := by rw [Fin.val_rev]; omega
      have hmem2 : Fin.rev y ∈ A₂ ∩ Finset.univ.filter (fun x : Fin n => n - sc ≤ x.val) :=
        Finset.mem_inter.mpr ⟨h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev_tail⟩⟩
      rw [← heq] at hmem2
      exact hnot (Finset.mem_inter.mp hmem2).1
    · intro h1
      have hrev_tail : n - sc ≤ (Fin.rev y).val := by rw [Fin.val_rev]; omega
      have hmem1 : Fin.rev y ∈ A₁ ∩ Finset.univ.filter (fun x : Fin n => n - sc ≤ x.val) :=
        Finset.mem_inter.mpr ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev_tail⟩⟩
      rw [heq] at hmem1
      exact hnot (Finset.mem_inter.mp hmem1).1
  have h1k : dualSet A₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [dualSet_card, (Finset.mem_powersetCard.mp hA₁).2]⟩
  have h2k : dualSet A₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [dualSet_card, (Finset.mem_powersetCard.mp hA₂).2]⟩
  have hdu := dualFam_uniform hcard
  rw [← mem_dualFam_iff (F := F) (A := A₁), ← mem_dualFam_iff (F := F) (A := A₂),
    mem_F_iff_inter_initSeg hdu h1k, mem_F_iff_inter_initSeg hdu h2k, hdual_inter]

lemma ak_duality_no_small_eq {n k t i : ℕ} (hi : 1 ≤ i)
    {F : Finset (Finset (Fin n))} (hcard : ∀ A ∈ F, A.card = k)
    (hs_eq : supp k F = t + 2 * i) (hssc : supp k F + supp (n - k) (dualFam F) = n)
    (hti_k : t + i ≤ k) (hti_slack : k - (t + i) + 1 ≤ n - supp k F)
    {T₀ : Finset (Fin n)} (hT₀D : T₀ ∈ Dfam k F) (hT₀card : T₀.card = t + i)
    (hs₁T₀ : (⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩ : Fin n) ∈ T₀)
    (hT₀er : T₀.erase ⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩ ∉ Dfam k F) :
    ∀ W ∈ Dfam k F, W.card = t + i - 1 → False := by
  intro W hWD hWcard
  set s := supp k F
  set sc := supp (n - k) (dualFam F)
  set S := initSeg n s
  set D := Dfam k F
  let s₁ : Fin n := ⟨s - 1, by have := supp_le_n (k := k) F; omega⟩
  have hs₁T₀' : s₁ ∈ T₀ := hs₁T₀
  have hT₀er' : T₀.erase s₁ ∉ D := hT₀er
  have hsn : s ≤ n := supp_le_n F
  have hScard : S.card = s := card_initSeg hsn
  let Sc : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => n - sc ≤ x.val)
  have hWS : W ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hWD).1
  have hT₀erS : T₀.erase s₁ ⊆ S :=
    (Finset.erase_subset s₁ T₀).trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₀D).1)
  have hT₀ercard : (T₀.erase s₁).card = t + i - 1 := by
    rw [Finset.card_erase_of_mem hs₁T₀', hT₀card]
  have hSc_eq_sdiff : Sc = Finset.univ \ S := by
    ext x; simp [Sc, S, initSeg]; omega
  have havail : k - (t + i - 1) ≤ Sc.card := by
    rw [hSc_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, hScard]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq havail
  have hDisjR : ∀ U ⊆ S, Disjoint U R := fun U hUS => by
    rw [Finset.disjoint_left]
    intro x hxU hxR
    have hxSc := hRsub hxR
    rw [hSc_eq_sdiff] at hxSc
    exact (Finset.mem_sdiff.mp hxSc).2 (hUS hxU)
  let A₁ := W ∪ R
  let A₂ := T₀.erase s₁ ∪ R
  have hA₁k : A₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_union_of_disjoint (hDisjR W hWS), hWcard, hRcard]; omega⟩
  have hA₂k : A₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_union_of_disjoint (hDisjR _ hT₀erS), hT₀ercard, hRcard]; omega⟩
  have hA₁S : A₁ ∩ S = W := by
    ext x; simp only [A₁, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hxS⟩
      · exact h
      · exfalso; exact Finset.disjoint_left.mp (hDisjR S (Finset.Subset.refl S)) hxS h
    · intro h; exact ⟨Or.inl h, hWS h⟩
  have hA₂S : A₂ ∩ S = T₀.erase s₁ := by
    ext x; simp only [A₂, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hxS⟩
      · exact h
      · exfalso; exact Finset.disjoint_left.mp (hDisjR S (Finset.Subset.refl S)) hxS h
    · intro h; exact ⟨Or.inl h, hT₀erS h⟩
  have hSc_inter : A₁ ∩ Sc = A₂ ∩ Sc := by
    ext x; simp only [A₁, A₂, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hW | hR, hxSc⟩
      · exfalso; rw [hSc_eq_sdiff] at hxSc; exact (Finset.mem_sdiff.mp hxSc).2 (hWS hW)
      · exact ⟨Or.inr hR, hxSc⟩
    · rintro ⟨hT | hR, hxSc⟩
      · exfalso; rw [hSc_eq_sdiff] at hxSc; exact (Finset.mem_sdiff.mp hxSc).2 (hT₀erS hT)
      · exact ⟨Or.inr hR, hxSc⟩
  have hA₁F : A₁ ∈ F := (mem_F_iff_inter_initSeg hcard hA₁k).mpr (hA₁S ▸ hWD)
  have hA₂F : A₂ ∈ F := (mem_F_of_inter_tail_eq hcard hA₁k hA₂k hSc_inter).mp hA₁F
  have hA₂D : A₂ ∩ S ∈ D := (mem_F_iff_inter_initSeg hcard hA₂k).mp hA₂F
  exact hT₀er' (hA₂S ▸ hA₂D)

lemma ak_duality_no_small_succ {n k t i : ℕ} (ht2 : 2 ≤ t) (hi : 1 ≤ i) (hkn : k < n)
    (h2k : 2 * k < n + t)
    {F : Finset (Finset (Fin n))} (hcard : ∀ A ∈ F, A.card = k)
    (hinter : TInter t F) (hLC : LeftCompressed F)
    (hs_eq : supp k F = t + 2 * i) (hssc : supp k F + supp (n - k) (dualFam F) = n + 2)
    (hti_k : t + i ≤ k) (hti_slack : k - (t + i) + 1 ≤ n - supp k F)
    {T₀ : Finset (Fin n)} (hT₀D : T₀ ∈ Dfam k F) (hT₀card : T₀.card = t + i)
    (hs₁T₀ : (⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩ : Fin n) ∈ T₀)
    (hT₀er : T₀.erase ⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩ ∉ Dfam k F) :
    ∀ W ∈ Dfam k F, W.card = t + i - 1 → False := by
  set s := supp k F
  set sc := supp (n - k) (dualFam F)
  set S := initSeg n s
  set D := Dfam k F
  have hsn : s ≤ n := supp_le_n F
  have hScard : S.card = s := card_initSeg hsn
  have hDtInter : TInter t D := Dfam_tInter (le_of_lt hkn) h2k hinter
  let s₁ : Fin n := ⟨s - 1, by omega⟩
  let s₂ : Fin n := ⟨s - 2, by omega⟩
  have hs₁T₀' : s₁ ∈ T₀ := hs₁T₀
  have hT₀er' : T₀.erase s₁ ∉ D := hT₀er
  have hs₂_lt_s₁ : s₂ < s₁ := by change s - 2 < s - 1; omega
  have hs₂S : s₂ ∈ S := by simp [S, initSeg, s₂]; omega
  have hs₁S : s₁ ∈ S := by simp [S, initSeg, s₁]; omega
  let P : Finset (Fin n) := initSeg n (s - 2)
  have hPcard : P.card = s - 2 := card_initSeg (by omega)
  have hPS : P ⊆ S := by
    intro x hx; simp only [P, S, initSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
  let Q : Finset (Fin n) := Finset.univ \ S
  have hQcard : Q.card = n - s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hScard]
  let Sc : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => n - sc ≤ x.val)
  have hSymP : ∀ W₁ W₂ : Finset (Fin n), W₁ ⊆ S → W₂ ⊆ S →
      W₁.card = t + i - 1 → W₂.card = t + i - 1 →
      (s₂ ∈ W₁ ↔ s₂ ∈ W₂) → (s₁ ∈ W₁ ↔ s₁ ∈ W₂) → (W₁ ∈ D ↔ W₂ ∈ D) := by
    intro W₁ W₂ hW₁S hW₂S h1c h2c hs2iff hs1iff
    have havail : k - (t + i - 1) ≤ Q.card := by rw [hQcard]; omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq havail
    have hDisjR : ∀ U ⊆ S, Disjoint U R := fun U hUS => by
      rw [Finset.disjoint_left]; intro x hxU hxR
      exact (Finset.mem_sdiff.mp (hRsub hxR)).2 (hUS hxU)
    let A₁ := W₁ ∪ R
    let A₂ := W₂ ∪ R
    have hA₁k : A₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_union_of_disjoint (hDisjR W₁ hW₁S), h1c, hRcard]; omega⟩
    have hA₂k : A₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_union_of_disjoint (hDisjR W₂ hW₂S), h2c, hRcard]; omega⟩
    have hA₁S : A₁ ∩ S = W₁ := by
      ext x; simp only [A₁, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hxS⟩
        · exact h
        · exfalso; exact (Finset.mem_sdiff.mp (hRsub h)).2 hxS
      · intro h; exact ⟨Or.inl h, hW₁S h⟩
    have hA₂S : A₂ ∩ S = W₂ := by
      ext x; simp only [A₂, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hxS⟩
        · exact h
        · exfalso; exact (Finset.mem_sdiff.mp (hRsub h)).2 hxS
      · intro h; exact ⟨Or.inl h, hW₂S h⟩
    have hSc_inter : A₁ ∩ Sc = A₂ ∩ Sc := by
      ext x
      simp only [A₁, A₂, Sc, Finset.mem_inter, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hW | hR, hxSc⟩
        · have hxS : x.val < s := (Finset.mem_filter.mp (hW₁S hW)).2
          have hx_cases : x = s₂ ∨ x = s₁ := by
            by_cases h1 : x.val = s - 2
            · exact Or.inl (by ext; exact h1)
            · exact Or.inr (by ext; dsimp [s₁]; omega)
          rcases hx_cases with hxs2 | hxs1
          · rw [hxs2] at hW ⊢; exact ⟨Or.inl (hs2iff.mp hW), hxs2 ▸ hxSc⟩
          · rw [hxs1] at hW ⊢; exact ⟨Or.inl (hs1iff.mp hW), hxs1 ▸ hxSc⟩
        · exact ⟨Or.inr hR, hxSc⟩
      · rintro ⟨hW | hR, hxSc⟩
        · have hxS : x.val < s := (Finset.mem_filter.mp (hW₂S hW)).2
          have hx_cases : x = s₂ ∨ x = s₁ := by
            by_cases h1 : x.val = s - 2
            · exact Or.inl (by ext; exact h1)
            · exact Or.inr (by ext; dsimp [s₁]; omega)
          rcases hx_cases with hxs2 | hxs1
          · rw [hxs2] at hW ⊢; exact ⟨Or.inl (hs2iff.mpr hW), hxs2 ▸ hxSc⟩
          · rw [hxs1] at hW ⊢; exact ⟨Or.inl (hs1iff.mpr hW), hxs1 ▸ hxSc⟩
        · exact ⟨Or.inr hR, hxSc⟩
    rw [← hA₁S, ← hA₂S, ← mem_F_iff_inter_initSeg hcard hA₁k, ← mem_F_iff_inter_initSeg hcard hA₂k]
    exact mem_F_of_inter_tail_eq hcard hA₁k hA₂k hSc_inter
  have hNo_empty : ∀ W ∈ D, W.card = t + i - 1 → s₂ ∉ W → s₁ ∉ W → False := by
    intro W hWD hWcard hs2nW hs1nW
    have hWS : W ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hWD).1
    have hT₀S : T₀ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₀D).1
    by_cases hs2T₀ : s₂ ∈ T₀
    · let T₀P := T₀ ∩ P
      have hT₀_part : T₀ = insert s₂ (insert s₁ T₀P) := by
        ext x
        simp only [T₀P, P, initSeg, Finset.mem_insert, Finset.mem_inter,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hxT
          have hxS : x.val < s := (Finset.mem_filter.mp (hT₀S hxT)).2
          by_cases h1 : x.val = s - 2
          · exact Or.inl (by ext; exact h1)
          · by_cases h2 : x.val = s - 1
            · exact Or.inr (Or.inl (by ext; exact h2))
            · exact Or.inr (Or.inr ⟨hxT, by omega⟩)
        · rintro (hxs2 | hxs1 | ⟨hxT, _⟩)
          · rw [hxs2]; exact hs2T₀
          · rw [hxs1]; exact hs₁T₀'
          · exact hxT
      have hT₀P_card : T₀P.card = t + i - 2 := by
        have hs₁nP : s₁ ∉ T₀P := by simp [T₀P, P, initSeg, s₁]; omega
        have hs₂nP : s₂ ∉ insert s₁ T₀P := by
          simp only [T₀P, P, initSeg, Finset.mem_insert, Finset.mem_inter,
            Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
          exact ⟨ne_of_lt hs₂_lt_s₁, fun _ h => by dsimp [s₂] at h; omega⟩
        have hc := congrArg Finset.card hT₀_part
        rw [hT₀card, Finset.card_insert_of_notMem hs₂nP, Finset.card_insert_of_notMem hs₁nP] at hc
        omega
      have hXavail : t - 1 ≤ T₀P.card := by omega
      obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hXavail
      let W' := (P \ T₀P) ∪ X
      have hDisjX : Disjoint (P \ T₀P) X := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (hXsub hx2)
      have hW'P : W' ⊆ P := Finset.union_subset Finset.sdiff_subset (hXsub.trans Finset.inter_subset_right)
      have hW'S : W' ⊆ S := hW'P.trans hPS
      have hW'card : W'.card = t + i - 1 := by
        rw [Finset.card_union_of_disjoint hDisjX,
          Finset.card_sdiff_of_subset Finset.inter_subset_right, hPcard, hT₀P_card, hXcard]
        omega
      have hs2nW' : s₂ ∉ W' := fun h => by
        have := (Finset.mem_filter.mp (hW'P h)).2; dsimp [s₂] at this; omega
      have hs1nW' : s₁ ∉ W' := fun h => by
        have := (Finset.mem_filter.mp (hW'P h)).2; dsimp [s₁] at this; omega
      have hW'D : W' ∈ D := (hSymP W W' hWS hW'S hWcard hW'card
        (by simp [hs2nW, hs2nW']) (by simp [hs1nW, hs1nW'])).mp hWD
      have hinter_eq : W' ∩ T₀ = X := by
        ext x
        simp only [W', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hxP, hxn⟩ | hxX, hxT⟩
          · exact absurd (Finset.mem_inter.mpr ⟨hxT, hxP⟩) hxn
          · exact hxX
        · intro hxX
          exact ⟨Or.inr hxX, (Finset.mem_inter.mp (hXsub hxX)).1⟩
      have h12 := hDtInter W' hW'D T₀ hT₀D
      rw [hinter_eq, hXcard] at h12
      omega
    · have hT₀erS : T₀.erase s₁ ⊆ S := (Finset.erase_subset s₁ T₀).trans hT₀S
      have hT₀ercard : (T₀.erase s₁).card = t + i - 1 := by
        rw [Finset.card_erase_of_mem hs₁T₀', hT₀card]
      have hs2ner : s₂ ∉ T₀.erase s₁ := fun h => hs2T₀ (Finset.mem_of_mem_erase h)
      have hs1ner : s₁ ∉ T₀.erase s₁ := Finset.notMem_erase s₁ T₀
      have hmem := (hSymP W (T₀.erase s₁) hWS hT₀erS hWcard hT₀ercard
        (by simp [hs2nW, hs2ner]) (by simp [hs1nW, hs1ner])).mp hWD
      exact hT₀er' hmem
  have hNo_s2 : ∀ W ∈ D, W.card = t + i - 1 → s₂ ∈ W → s₁ ∉ W → False := by
    intro W hWD hWcard hs2W hs1nW
    have hWP_lt : (W ∩ P).card < P.card := by
      have hsub : W ∩ P ⊆ W.erase s₂ := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxW, hxP⟩
        refine Finset.mem_erase.mpr ⟨?_, hxW⟩
        intro hxs2; rw [hxs2] at hxP
        have := (Finset.mem_filter.mp hxP).2; dsimp [s₂] at this; omega
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hs2W, hWcard] at this
      rw [hPcard]
      omega
    obtain ⟨x, hxP, hxnWP⟩ := Finset.exists_mem_notMem_of_card_lt_card hWP_lt
    have hxnW : x ∉ W := fun h => hxnWP (Finset.mem_inter.mpr ⟨h, hxP⟩)
    have hxs2 : x < s₂ := (Finset.mem_filter.mp hxP).2
    have hshD : shift x s₂ W ∈ D := Dfam_leftCompressed hLC hxs2 hs₂S hWD
    have hshEq : shift x s₂ W = insert x (W.erase s₂) := by simp [shift, hs2W, hxnW]
    have hshc : (shift x s₂ W).card = t + i - 1 := by rw [shift_card, hWcard]
    have hs2n : s₂ ∉ shift x s₂ W := by rw [hshEq]; simp [ne_of_gt hxs2]
    have hs1n : s₁ ∉ shift x s₂ W := by
      rw [hshEq]
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨ne_of_gt (lt_trans hxs2 hs₂_lt_s₁), fun _ h => hs1nW h⟩
    exact hNo_empty _ hshD hshc hs2n hs1n
  intro W hWD hWcard
  by_cases hs1W : s₁ ∈ W
  · by_cases hs2W : s₂ ∈ W
    · have hWP_lt : (W ∩ P).card < P.card := by
        have hsub : W ∩ P ⊆ W.erase s₁ := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxW, hxP⟩
          refine Finset.mem_erase.mpr ⟨?_, hxW⟩
          intro hxs1; rw [hxs1] at hxP
          have := (Finset.mem_filter.mp hxP).2; dsimp [s₁] at this; omega
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hs1W, hWcard] at this
        rw [hPcard]
        omega
      obtain ⟨x, hxP, hxnWP⟩ := Finset.exists_mem_notMem_of_card_lt_card hWP_lt
      have hxnW : x ∉ W := fun h => hxnWP (Finset.mem_inter.mpr ⟨h, hxP⟩)
      have hxs1 : x < s₁ := lt_trans ((Finset.mem_filter.mp hxP).2) hs₂_lt_s₁
      have hshD : shift x s₁ W ∈ D := Dfam_leftCompressed hLC hxs1 hs₁S hWD
      have hshEq : shift x s₁ W = insert x (W.erase s₁) := by simp [shift, hs1W, hxnW]
      have hs2in : s₂ ∈ shift x s₁ W := by
        rw [hshEq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne_of_lt hs₂_lt_s₁, hs2W⟩)
      have hs1n : s₁ ∉ shift x s₁ W := by rw [hshEq]; simp [ne_of_gt hxs1]
      exact hNo_s2 _ hshD (by rw [shift_card, hWcard]) hs2in hs1n
    · have hshD : shift s₂ s₁ W ∈ D := Dfam_leftCompressed hLC hs₂_lt_s₁ hs₁S hWD
      have hshEq : shift s₂ s₁ W = insert s₂ (W.erase s₁) := by simp [shift, hs1W, hs2W]
      have hs2in : s₂ ∈ shift s₂ s₁ W := by rw [hshEq]; exact Finset.mem_insert_self s₂ _
      have hs1n : s₁ ∉ shift s₂ s₁ W := by rw [hshEq]; simp [ne_of_gt hs₂_lt_s₁]
      exact hNo_s2 _ hshD (by rw [shift_card, hWcard]) hs2in hs1n
  · by_cases hs2W : s₂ ∈ W
    · exact hNo_s2 W hWD hWcard hs2W hs1W
    · exact hNo_empty W hWD hWcard hs2W hs1W

lemma ak_s_add_sc_ge_n {n k t i : ℕ}
    {F : Finset (Finset (Fin n))} (hcard : ∀ A ∈ F, A.card = k)
    (hs_eq : supp k F = t + 2 * i) (hsn_lt : supp k F < n)
    (hti_k : t + i ≤ k) (hti_slack : k - (t + i) + 1 ≤ n - supp k F)
    {T₀ : Finset (Fin n)} (hT₀D : T₀ ∈ Dfam k F) (hT₀card : T₀.card = t + i)
    (hs₁T₀ : (⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩ : Fin n) ∈ T₀)
    (hT₀er : T₀.erase ⟨supp k F - 1, by have := supp_le_n (k := k) F; omega⟩ ∉ Dfam k F) :
    n ≤ supp k F + supp (n - k) (dualFam F) := by
  set s := supp k F
  set sc := supp (n - k) (dualFam F)
  set S := initSeg n s
  set D := Dfam k F
  let s₁ : Fin n := ⟨s - 1, by omega⟩
  have hs₁T₀' : s₁ ∈ T₀ := hs₁T₀
  have hT₀er' : T₀.erase s₁ ∉ D := hT₀er
  have hScard : S.card = s := card_initSeg (le_of_lt hsn_lt)
  let Sc : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => n - sc ≤ x.val)
  by_contra hlt
  let z : Fin n := ⟨s, by omega⟩
  have hz_notS : z ∉ S := by simp [S, initSeg, z]
  have hT₀S : T₀ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₀D).1
  have havail : k - T₀.card ≤ ((Finset.univ \ S).erase z).card := by
    have hz_mem : z ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_notS⟩
    rw [Finset.card_erase_of_mem hz_mem, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, hScard]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq havail
  let A := T₀ ∪ R
  have hDisj : Disjoint T₀ R := by
    rw [Finset.disjoint_left]
    intro x hxT hxR
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hRsub hxR))).2 (hT₀S hxT)
  have hAcard : A.card = k := by rw [Finset.card_union_of_disjoint hDisj, hRcard]; omega
  have hAk : A ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard⟩
  have hAS : A ∩ S = T₀ := by
    ext x
    simp only [A, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxT | hxR, hxS⟩
      · exact hxT
      · exfalso; exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hRsub hxR))).2 hxS
    · intro hxT; exact ⟨Or.inl hxT, hT₀S hxT⟩
  have hAF : A ∈ F := (mem_F_iff_inter_initSeg hcard hAk).mpr (hAS ▸ hT₀D)
  have hs₁A : s₁ ∈ A := Finset.mem_union_left R hs₁T₀'
  have hzA : z ∉ A := by
    simp only [A, Finset.mem_union, not_or]
    exact ⟨fun h => hz_notS (hT₀S h), fun h => (Finset.mem_erase.mp (hRsub h)).1 rfl⟩
  let A' := insert z (A.erase s₁)
  have hA'card : A'.card = k := by
    have hz' : z ∉ A.erase s₁ := fun h => hzA (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hz', Finset.card_erase_of_mem hs₁A, hAcard]
    have hpos : 1 ≤ k := by
      have := Finset.one_le_card.mpr ⟨s₁, hs₁A⟩
      omega
    omega
  have hA'k : A' ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA'card⟩
  have hSc_eq : A ∩ Sc = A' ∩ Sc := by
    ext x
    simp only [A', Sc, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxA, hxSc⟩
      refine ⟨Or.inr ⟨?_, hxA⟩, hxSc⟩
      intro hxs₁; rw [hxs₁] at hxSc; dsimp [s₁] at hxSc; omega
    · rintro ⟨hxz | ⟨_, hxA⟩, hxSc⟩
      · rw [hxz] at hxSc; dsimp [z] at hxSc; omega
      · exact ⟨hxA, hxSc⟩
  have hA'F : A' ∈ F := (mem_F_of_inter_tail_eq hcard hAk hA'k hSc_eq).mp hAF
  have hA'S : A' ∩ S = T₀.erase s₁ := by
    ext x
    simp only [A', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hxz | ⟨hxs₁, hxA⟩, hxS⟩
      · rw [hxz] at hxS; exact absurd hxS hz_notS
      · refine ⟨hxs₁, ?_⟩
        have : x ∈ A ∩ S := Finset.mem_inter.mpr ⟨hxA, hxS⟩
        rwa [hAS] at this
    · rintro ⟨hxs₁, hxT⟩
      exact ⟨Or.inr ⟨hxs₁, Finset.mem_union_left R hxT⟩, hT₀S hxT⟩
  have hA'D : A' ∩ S ∈ D := (mem_F_iff_inter_initSeg hcard hA'k).mp hA'F
  exact hT₀er' (hA'S ▸ hA'D)

lemma ak_indices_squeeze {n k t i j : ℕ} (ht2 : 2 ≤ t) (htk : t < k) (hn2 : 2 * k - t + 2 ≤ n)
    (hi_k : t + i ≤ k) (hj_lt : j < k - t)
    (h1 : i * (n - k - i) ≤ (t + i - 1) * (k - t - i + 1))
    (h2 : (k - t - j) * (t + j) ≤ (n - k - j - 1) * (j + 1)) :
    i ≤ j + 1 := by
  have h1Z : (i : ℤ) * ((n : ℤ) - (k : ℤ) - (i : ℤ)) ≤
      ((t : ℤ) + (i : ℤ) - 1) * ((k : ℤ) - (t : ℤ) - (i : ℤ) + 1) := by
    have h := Int.ofNat_le.mpr h1
    push_cast at h
    have c1 : ((n - k - i : ℕ) : ℤ) = (n : ℤ) - k - i := by omega
    have c2 : ((t + i - 1 : ℕ) : ℤ) = (t : ℤ) + i - 1 := by omega
    have c3 : ((k - t - i : ℕ) : ℤ) = (k : ℤ) - t - i := by omega
    rw [c1, c2, c3] at h
    exact h
  have h2Z : ((k : ℤ) - (t : ℤ) - (j : ℤ)) * ((t : ℤ) + (j : ℤ)) ≤
      ((n : ℤ) - (k : ℤ) - (j : ℤ) - 1) * ((j : ℤ) + 1) := by
    have h := Int.ofNat_le.mpr h2
    push_cast at h
    have c1 : ((k - t - j : ℕ) : ℤ) = (k : ℤ) - t - j := by omega
    have c2 : ((n - k - j - 1 : ℕ) : ℤ) = (n : ℤ) - k - j - 1 := by omega
    rw [c1, c2] at h
    exact h
  have hlin1 : (i : ℤ) * ((n : ℤ) - 2 * k + 2 * t - 2) ≤ ((t : ℤ) - 1) * ((k : ℤ) - t + 1) := by
    nlinarith
  have hlin2 : ((t : ℤ) - 1) * ((k : ℤ) - t + 1) ≤ ((j : ℤ) + 1) * ((n : ℤ) - 2 * k + 2 * t - 2) := by
    nlinarith
  have hDZ : (2 : ℤ) ≤ (n : ℤ) - 2 * k + 2 * t - 2 := by omega
  have : (i : ℤ) ≤ (j : ℤ) + 1 := by nlinarith
  omega

lemma ak_strict_case {n k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (hkn : k < n)
    (hn2 : 2 * k - t + 2 ≤ n)
    (F₀ : Finset (Finset (Fin n))) (hF₀ne : F₀.Nonempty)
    (hcard₀ : ∀ A ∈ F₀, A.card = k) (hinter₀ : TInter t F₀) :
    ∃ i : ℕ, t + 2 * i ≤ n ∧ F₀.card ≤ (frankl n k 2 t i).card := by
  let allFam : Finset (Finset (Finset (Fin n))) :=
    (((Finset.univ : Finset (Fin n)).powersetCard k).powerset).filter (fun G => TInter t G)
  have hF₀mem : F₀ ∈ allFam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hinter₀⟩
    intro A hA
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard₀ A hA⟩
  obtain ⟨Fmax, hFmax_mem, hFmax_max⟩ := Finset.exists_max_image allFam Finset.card ⟨F₀, hF₀mem⟩
  have hFmax_unif : ∀ A ∈ Fmax, A.card = k := fun A hA =>
    (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hFmax_mem).1 hA)).2
  have hFmax_inter : TInter t Fmax := (Finset.mem_filter.mp hFmax_mem).2
  obtain ⟨F, hFcard_eq, hcard, hinter, hLC⟩ := exists_leftCompressed Fmax hFmax_unif hFmax_inter
  have hF₀_le_F : F₀.card ≤ F.card := by
    rw [hFcard_eq]; exact hFmax_max F₀ hF₀mem
  have hFne : F.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hF₀ne) hF₀_le_F)
  have hmax : ∀ F' : Finset (Finset (Fin n)), (∀ A ∈ F', A.card = k) → TInter t F' → F'.card ≤ F.card := by
    intro F' hF'u hF'i
    rw [hFcard_eq]
    apply hFmax_max F'
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hF'i⟩
    intro A hA
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF'u A hA⟩
  obtain ⟨hts, hsn, hs_eq_t, hs_gt_t⟩ := ak_support_lemma ht htk hkn hn2 hFne hcard hinter hLC hmax
  by_cases hst : supp k F = t
  · refine ⟨0, by omega, le_trans hF₀_le_F (Finset.card_le_card (hs_eq_t hst))⟩
  · have hts_lt : t < supp k F := by omega
    obtain ⟨ht2, i, hi_pos, hs_eq, hti_k, hti_slack, hsn_lt, ⟨T₀, hT₀D, hT₀card, hs₁T₀, hT₀er⟩, hStarF⟩ :=
      hs_gt_t hts_lt
    clear hs_eq_t hs_gt_t
    -- Dual family parameters: k' = n - k, t' = n + t - 2 * k
    have ht'1 : 1 ≤ n + t - 2 * k := by omega
    have ht'k' : n + t - 2 * k < n - k := by omega
    have hk'n : n - k < n := by omega
    have hn2' : 2 * (n - k) - (n + t - 2 * k) + 2 ≤ n := by omega
    have hFd_ne : (dualFam F).Nonempty := by
      rcases hFne with ⟨A, hA⟩; exact ⟨dualSet A, mem_dualFam_iff.mpr hA⟩
    obtain ⟨ht'sc, hscn, hsc_eq_t', hsc_gt_t'⟩ :=
      ak_support_lemma ht'1 ht'k' hk'n hn2' hFd_ne (dualFam_uniform hcard)
        (dualFam_tInter hcard hinter) (dualFam_leftCompressed hLC)
        (dualFam_max (le_of_lt hkn) (by omega) hmax)
    by_cases hsct' : supp (n - k) (dualFam F) = n + t - 2 * k
    · refine ⟨k - t, by omega, ?_⟩
      have h1 : (dualFam F).card ≤ (frankl n (n - k) 2 (n + t - 2 * k) 0).card :=
        Finset.card_le_card (hsc_eq_t' hsct')
      rw [dualFam_card, card_frankl_dual_zero ht htk (by omega)] at h1
      exact le_trans hF₀_le_F h1
    · have ht'sc_lt : n + t - 2 * k < supp (n - k) (dualFam F) := by omega
      obtain ⟨_, i', hi'_pos, hsc_eq, ht'i'_k', _, _, _, hStarFd⟩ := hsc_gt_t' ht'sc_lt
      clear hsc_eq_t' hsc_gt_t'
      let j := k - t - i'
      have hj_lt : j < k - t := by omega
      have hsc_j : supp (n - k) (dualFam F) = n - (t + 2 * j) := by omega
      have hn_le_ssc : n ≤ supp k F + supp (n - k) (dualFam F) :=
        ak_s_add_sc_ge_n hcard hs_eq hsn_lt hti_k hti_slack hT₀D hT₀card hs₁T₀ hT₀er
      have hji : j ≤ i := by omega
      have hStarFd' : (k - t - j) * (t + j) ≤ (n - k - j - 1) * (j + 1) := by
        have c0 : i' = k - t - j := by omega
        have c1 : n - (n - k) - i' = t + j := by omega
        have c2 : (n + t - 2 * k) + i' - 1 = n - k - j - 1 := by omega
        have c3 : (n - k) - (n + t - 2 * k) - i' + 1 = j + 1 := by omega
        rwa [c1, c2, c3, c0] at hStarFd
      have hij1 : i ≤ j + 1 := ak_indices_squeeze ht2 htk hn2 hti_k hj_lt hStarF hStarFd'
      have hNo_small : ∀ W ∈ Dfam k F, W.card = t + i - 1 → False := by
        by_cases hij_eq : i = j
        · exact ak_duality_no_small_eq hi_pos hcard hs_eq (by omega) hti_k hti_slack hT₀D hT₀card hs₁T₀ hT₀er
        · exact ak_duality_no_small_succ ht2 hi_pos hkn (by omega) hcard hinter hLC hs_eq (by omega)
            hti_k hti_slack hT₀D hT₀card hs₁T₀ hT₀er
      have hF_sub_Fi : F ⊆ frankl n k 2 t i := by
        intro A hAF
        have hAk : A ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard A hAF⟩
        have hAD : A ∩ initSeg n (supp k F) ∈ Dfam k F := (mem_F_iff_inter_initSeg hcard hAk).mp hAF
        unfold frankl
        refine Finset.mem_filter.mpr ⟨hAk, ?_⟩
        have hfilt : A.filter (fun x : Fin n => x.val < t + 2 * i) = A ∩ initSeg n (supp k F) := by
          ext x; simp [initSeg, hs_eq]
        rw [hfilt]
        have hti_eq : t + (2 - 1) * i = t + i := by omega
        rw [hti_eq]
        by_contra hlt
        have hScard : (initSeg n (supp k F)).card = supp k F := card_initSeg hsn
        have havail : (t + i - 1) - (A ∩ initSeg n (supp k F)).card ≤
            (initSeg n (supp k F) \ (A ∩ initSeg n (supp k F))).card := by
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hScard]; omega
        obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq havail
        let W := (A ∩ initSeg n (supp k F)) ∪ U
        have hDisj : Disjoint (A ∩ initSeg n (supp k F)) U := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp (hUsub hx2)).2 hx1
        have hWS : W ⊆ initSeg n (supp k F) :=
          Finset.union_subset Finset.inter_subset_right (hUsub.trans Finset.sdiff_subset)
        have hWcard : W.card = t + i - 1 := by rw [Finset.card_union_of_disjoint hDisj, hUcard]; omega
        exact hNo_small W (Dfam_upward hAD Finset.subset_union_left hWS) hWcard
      exact ⟨i, by omega, le_trans hF₀_le_F (Finset.card_le_card hF_sub_Fi)⟩

theorem ak_complete_intersection :
    ∀ (n k t : ℕ), 1 ≤ t → t < k → k < n → n < t + 2 * (n - k) →
      ∀ F : Finset (Finset (Fin n)), F.Nonempty → (∀ A ∈ F, A.card = k) → multiInter 2 t F →
      ∃ i : ℕ, t + 2 * i ≤ n ∧ F.card ≤ (frankl n k 2 t i).card := by
  intro n k t ht htk hkn hnpig F hFne hcard hinter
  have htinter : TInter t F := multiInter_two_iff_tInter.mp hinter
  by_cases hbd : n = 2 * k - t + 1
  · exact ak_boundary_case ht htk hkn hbd F hcard htinter
  · have hn2 : 2 * k - t + 2 ≤ n := by omega
    exact ak_strict_case ht htk hkn hn2 F hFne hcard htinter

end Mo21520R1H1

theorem OMA.solution : OMA.R_mo_21520_R1.H1 :=
  Mo21520R1H1.ak_complete_intersection
