import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1

-- Step HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R1
-- Credit: @ryanchard

lemma OMA_hl_primeCounting_eq (n : ℕ) :
    Nat.primeCounting n = ((Finset.Ioc 0 n).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.pos, by omega⟩, h2⟩
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨by omega, h2⟩

lemma OMA_hl_split (x y : ℕ) :
    Nat.primeCounting (y + x) = Nat.primeCounting y +
      ((Finset.Ioc y (y + x)).filter Nat.Prime).card := by
  rw [OMA_hl_primeCounting_eq, OMA_hl_primeCounting_eq,
    ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le y) (Nat.le_add_right y x),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1.H1 := by
  intro H x y hx hy
  unfold HardyLittlewood.SecondHardyLittlewoodConjectureFor
  rcases le_total x y with hxy | hyx
  · have := H x y hx hxy
    rw [add_comm x y, OMA_hl_split x y, ← OMA_hl_primeCounting_eq x] at *
    omega
  · have := H y x hy hyx
    rw [OMA_hl_split y x, ← OMA_hl_primeCounting_eq y] at *
    omega
