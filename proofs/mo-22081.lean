import OMAStatements.S_mo_22081

open OMA.S_mo_22081

private theorem mem_cluster {α : Type*} [Fintype α] (P : Setoid α) (x y : α) :
    y ∈ cluster P x ↔ P.r x y := by
  classical
  simp [cluster]

private theorem cluster_card_pos {α : Type*} [Fintype α] (P : Setoid α) (x : α) :
    0 < (cluster P x).card :=
  Finset.card_pos.mpr ⟨x, (mem_cluster P x x).mpr (P.refl x)⟩

private theorem overlap_bounds {α : Type*} [Fintype α] (P Q : Setoid α) (x : α) :
    0 ≤ overlap P Q x ∧ overlap P Q x ≤ 1 := by
  classical
  have hp : (0 : ℚ) < (cluster P x).card := by exact_mod_cast cluster_card_pos P x
  unfold overlap
  refine ⟨by positivity, (div_le_one hp).mpr ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.inter_subset_left (s₂ := cluster Q x))

private theorem overlap_eq_one_iff {α : Type*} [Fintype α] (P Q : Setoid α) (x : α) :
    overlap P Q x = 1 ↔ cluster P x ⊆ cluster Q x := by
  classical
  have hp : (0 : ℚ) < (cluster P x).card := by exact_mod_cast cluster_card_pos P x
  constructor
  · intro h
    have hc := (div_eq_iff (ne_of_gt hp)).mp h
    rw [one_mul] at hc
    have hcard : (cluster P x ∩ cluster Q x).card = (cluster P x).card := by
      exact_mod_cast hc
    have hi := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard.ge
    exact hi ▸ Finset.inter_subset_right
  · intro h
    unfold overlap
    rw [Finset.inter_eq_left.mpr h, div_self (ne_of_gt hp)]

theorem OMA.solution : type_of% @OMA.S_mo_22081.main := by
  classical
  intro α _
  let score := fun P Q : Setoid α =>
    if Fintype.card α = 0 then 1 else (∑ x, overlap P Q x) / (Fintype.card α : ℚ)
  refine ⟨score, fun P Q => ⟨rfl, ?_, ?_, ?_⟩⟩
  · unfold score
    split_ifs
    · norm_num
    · exact div_nonneg (Finset.sum_nonneg fun x _ => (overlap_bounds P Q x).1)
        (by positivity)
  · unfold score
    split_ifs with h
    · rfl
    · have hp : (0 : ℚ) < Fintype.card α := by exact_mod_cast Nat.pos_of_ne_zero h
      apply (div_le_one hp).mpr
      calc
        ∑ x, overlap P Q x ≤ ∑ _x : α, (1 : ℚ) :=
          Finset.sum_le_sum fun x _ => (overlap_bounds P Q x).2
        _ = Fintype.card α := by simp
  · have perfect (R S : Setoid α) : score R S = 1 ↔ ∀ x, cluster R x ⊆ cluster S x := by
      by_cases h : Fintype.card α = 0
      · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h
        simp [score]
      have hp : (0 : ℚ) < Fintype.card α := by exact_mod_cast Nat.pos_of_ne_zero h
      rw [show score R S = (∑ x, overlap R S x) / (Fintype.card α : ℚ) by simp [score, h],
        div_eq_iff (ne_of_gt hp), one_mul,
        ← show (∑ _x : α, (1 : ℚ)) = Fintype.card α by simp]
      simp only [← overlap_eq_one_iff]
      constructor
      · intro heq x
        by_contra hne
        exact (ne_of_lt (Finset.sum_lt_sum (f := fun x => overlap R S x)
          (g := fun _ => (1 : ℚ)) (s := Finset.univ)
          (fun y _ => (overlap_bounds R S y).2)
          ⟨x, Finset.mem_univ _, lt_of_le_of_ne (overlap_bounds R S x).2 hne⟩)) heq
      · exact fun hall => Finset.sum_congr rfl fun x _ => hall x
    rw [perfect, perfect]
    constructor
    · rintro ⟨hp, hq⟩
      exact Setoid.ext fun x y => (mem_cluster P x y).symm.trans
        (Iff.trans ⟨fun hy => hp x hy, fun hy => hq x hy⟩ (mem_cluster Q x y))
    · rintro rfl
      exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
