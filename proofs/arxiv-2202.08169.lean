import OMAStatements.S_arxiv_2202_08169

open OMA.S_arxiv_2202_08169

namespace OMA.X_arxiv_2202_08169

theorem periodic {G : Type} [Group G] (g : List G) (n j : ℤ) :
    powerWord g (n + (Nat.card G : ℤ) * j) = powerWord g n := by
  unfold powerWord
  congr 1
  apply List.map_congr_left
  intro a _
  rw [zpow_add, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow, mul_one]

theorem mapWord {G H : Type} [Group G] [Group H] (φ : G →* H) (g : List G) (n : ℤ) :
    φ (powerWord g n) = powerWord (g.map φ) n := by
  induction g with
  | nil => simp [powerWord]
  | cons a g ih => simpa [powerWord] using congrArg (fun t => (φ a)^n * t) ih

end OMA.X_arxiv_2202_08169

open OMA.X_arxiv_2202_08169

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169.main := by
  intro G _ g
  constructor
  · intro h
    refine ⟨Nat.card G, by exact_mod_cast (Nat.card_pos (α := G)), fun n => ?_⟩
    simpa using congrArg (· = (1 : G)) (periodic g n 1)
  · intro h n hn
    obtain ⟨N,hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (powerWord g n) hn
    let H := G ⧸ N.toSubgroup
    let q : G →* H := QuotientGroup.mk' N.toSubgroup
    have hq : q (powerWord g n) ≠ 1 := by
      intro e
      exact hN ((QuotientGroup.eq_one_iff _).mp e)
    refine ⟨Nat.card H, by exact_mod_cast (Nat.card_pos (α := H)), fun j he => ?_⟩
    have hh := congrArg q he
    rw [mapWord, periodic, ← mapWord, map_one] at hh
    exact hq hh
