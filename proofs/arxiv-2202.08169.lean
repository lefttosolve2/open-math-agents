import OMAStatements.S_arxiv_2202_08169

open OMA.S_arxiv_2202_08169

private lemma finite_period {G : Type} [Group G] [Finite G] (g : List G) :
    ∃ m : ℤ, 0 < m ∧ ∀ n j : ℤ, powerWord g (n + m * j) = powerWord g n := by
  refine ⟨(Nat.card G : ℤ), by exact_mod_cast Nat.card_pos, ?_⟩
  intro n j
  unfold powerWord
  congr 1
  apply List.map_congr_left
  intro a _
  rw [zpow_add, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow, mul_one]

private lemma map_powerWord {G H : Type} [Group G] [Group H]
    (f : G →* H) (g : List G) (n : ℤ) :
    f (powerWord g n) = powerWord (g.map f) n := by
  simp [powerWord, map_list_prod, List.map_map, Function.comp_def, map_zpow]

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169.main := by
  intro G _ g
  constructor
  · intro hG
    obtain ⟨m, hm, hp⟩ := finite_period g
    exact ⟨m, hm, fun n => by rw [← mul_one m, hp]⟩
  · intro hG n hn
    obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite _ 1 hn
    let f := QuotientGroup.mk' H.toSubgroup
    obtain ⟨m, hm, hp⟩ := finite_period (g.map f)
    refine ⟨m, hm, fun j h => hH ?_⟩
    change f (powerWord g n) = f 1
    rw [map_powerWord, ← hp n j, ← map_powerWord, h]
