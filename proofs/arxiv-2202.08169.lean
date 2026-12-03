import OMAStatements.S_arxiv_2202_08169
import Mathlib

open OMA.S_arxiv_2202_08169 in
theorem OMA.pw_add_mul {Q : Type} [Group Q] [Finite Q] (q : List Q) (n j : ℤ) :
    powerWord q (n + (Nat.card Q : ℤ) * j) = powerWord q n := by
  unfold powerWord
  congr 1
  apply List.map_congr_left
  intro x _
  rw [zpow_add, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow, mul_one]

open OMA.S_arxiv_2202_08169 in
theorem OMA.pw_map {G Q : Type} [Group G] [Group Q] (f : G →* Q) (g : List G) (n : ℤ) :
    f (powerWord g n) = powerWord (g.map f) n := by
  unfold powerWord
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [map_zpow]

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169.main := by
  intro G _ g
  refine ⟨fun hG => ?_, fun hR n hn => ?_⟩
  · refine ⟨(Nat.card G : ℤ), by exact_mod_cast Nat.card_pos, fun n => ?_⟩
    have := OMA.pw_add_mul g n 1
    rw [mul_one] at this
    rw [this]
  · obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hn
    have : H.toSubgroup.Normal := inferInstance
    have : H.toSubgroup.FiniteIndex := inferInstance
    have : Finite (G ⧸ H.toSubgroup) := inferInstance
    refine ⟨(Nat.card (G ⧸ H.toSubgroup) : ℤ), by exact_mod_cast Nat.card_pos, fun j hj => ?_⟩
    apply hH
    have h1 := OMA.pw_map (QuotientGroup.mk' H.toSubgroup) g (n + (Nat.card (G ⧸ H.toSubgroup) : ℤ) * j)
    rw [OMA.pw_add_mul, hj, map_one, ← OMA.pw_map] at h1
    exact (QuotientGroup.eq_one_iff _).mp h1.symm
