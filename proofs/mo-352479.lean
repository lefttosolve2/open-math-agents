import OMAStatements.S_mo_352479

open OMA.S_mo_352479
open CategoryTheory

lemma gram_eq_sq (C : Type) [Category C] [Fintype C] [∀ A B : C, Fintype (A ⟶ B)]
    (S : Finset C) (v : C → ℝ) :
    ∑ A ∈ S, ∑ B ∈ S, v A * v B *
        (∑ D : C, (Fintype.card (D ⟶ A) : ℝ) * (Fintype.card (D ⟶ B) : ℝ))
      = ∑ D : C, (∑ A ∈ S, v A * (Fintype.card (D ⟶ A) : ℝ)) ^ 2 := by
  have h : ∀ D : C, (∑ A ∈ S, v A * (Fintype.card (D ⟶ A) : ℝ)) ^ 2
      = ∑ A ∈ S, ∑ B ∈ S, v A * v B *
        ((Fintype.card (D ⟶ A) : ℝ) * (Fintype.card (D ⟶ B) : ℝ)) := by
    intro D
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
    ring
  calc ∑ A ∈ S, ∑ B ∈ S, v A * v B *
        (∑ D : C, (Fintype.card (D ⟶ A) : ℝ) * (Fintype.card (D ⟶ B) : ℝ))
      = ∑ A ∈ S, ∑ B ∈ S, ∑ D : C, v A * v B *
        ((Fintype.card (D ⟶ A) : ℝ) * (Fintype.card (D ⟶ B) : ℝ)) := by
        simp_rw [Finset.mul_sum]
    _ = ∑ A ∈ S, ∑ D : C, ∑ B ∈ S, v A * v B *
        ((Fintype.card (D ⟶ A) : ℝ) * (Fintype.card (D ⟶ B) : ℝ)) :=
        Finset.sum_congr rfl (fun A _ => Finset.sum_comm)
    _ = ∑ D : C, ∑ A ∈ S, ∑ B ∈ S, v A * v B *
        ((Fintype.card (D ⟶ A) : ℝ) * (Fintype.card (D ⟶ B) : ℝ)) := Finset.sum_comm
    _ = _ := by simp_rw [h]

theorem OMA.solution : type_of% @OMA.S_mo_352479.main := by
  intro C _ _ _ hac
  refine ⟨fun A B => Finset.sum_congr rfl (fun D _ => mul_comm _ _), ?_⟩
  intro S v hv
  rw [gram_eq_sq]
  let _ : PartialOrder C :=
    { le := fun A B => Nonempty (A ⟶ B)
      le_refl := fun A => ⟨𝟙 A⟩
      le_trans := fun A B D ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩
      le_antisymm := fun A B h1 h2 => hac A B h1 h2 }
  have hne : (S.filter (fun A => v A ≠ 0)).Nonempty := by
    obtain ⟨A, hA, hvA⟩ := hv
    exact ⟨A, Finset.mem_filter.2 ⟨hA, hvA⟩⟩
  obtain ⟨A0, hmaxl⟩ := Finset.exists_maximal hne
  have hA0 := Finset.mem_filter.1 hmaxl.prop
  have hterm : ∑ A ∈ S, v A * (Fintype.card (A0 ⟶ A) : ℝ)
      = v A0 * (Fintype.card (A0 ⟶ A0) : ℝ) := by
    rw [Finset.sum_eq_single_of_mem A0 hA0.1]
    intro A hA hne'
    by_cases hvA : v A = 0
    · simp [hvA]
    · have : ¬ Nonempty (A0 ⟶ A) := by
        intro hn
        have hle : A ≤ A0 := hmaxl.2 (Finset.mem_filter.2 ⟨hA, hvA⟩) hn
        exact hne' (le_antisymm hn hle).symm
      have h0 : Fintype.card (A0 ⟶ A) = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun f => this ⟨f⟩⟩
      simp [h0]
  have hpos : (0 : ℝ) < (Fintype.card (A0 ⟶ A0) : ℝ) := by
    have : 0 < Fintype.card (A0 ⟶ A0) := Fintype.card_pos_iff.2 ⟨𝟙 A0⟩
    exact_mod_cast this
  have hne0 : ∑ A ∈ S, v A * (Fintype.card (A0 ⟶ A) : ℝ) ≠ 0 := by
    rw [hterm]
    exact mul_ne_zero hA0.2 hpos.ne'
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun D : C =>
    (∑ A ∈ S, v A * (Fintype.card (D ⟶ A) : ℝ)) ^ 2) (fun D _ => sq_nonneg _)
    (Finset.mem_univ A0))
  exact sq_pos_of_ne_zero hne0
