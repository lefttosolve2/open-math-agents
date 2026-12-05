import OMAStatements.S_arxiv_2202_08169
import Mathlib

lemma OMA.pw_map {G Q : Type} [Group G] [Group Q] (f : G →* Q) (g : List G) (k : ℤ) :
    f (OMA.S_arxiv_2202_08169.powerWord g k) =
      OMA.S_arxiv_2202_08169.powerWord (g.map f) k := by
  unfold OMA.S_arxiv_2202_08169.powerWord
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [map_zpow]

lemma OMA.pw_period {Q : Type} [Group Q] [Finite Q] (l : List Q) (n j : ℤ) :
    OMA.S_arxiv_2202_08169.powerWord l (n + (Nat.card Q : ℤ) * j) =
      OMA.S_arxiv_2202_08169.powerWord l n := by
  unfold OMA.S_arxiv_2202_08169.powerWord
  congr 1
  apply List.map_congr_left
  intro x _
  simp [zpow_add, zpow_mul, pow_card_eq_one']

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169.main := by
  intro G _ g
  constructor
  · intro hfin
    refine ⟨(Nat.card G : ℤ), by exact_mod_cast Nat.card_pos, fun n => ?_⟩
    have := OMA.pw_period g n 1
    rw [mul_one] at this
    rw [this]
  · intro hrf n hne
    obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hne
    refine ⟨(Nat.card (G ⧸ H.toSubgroup) : ℤ), by exact_mod_cast Nat.card_pos, fun j hj => ?_⟩
    apply hH
    rw [← FiniteIndexNormalSubgroup.mem_toSubgroup_iff, ← QuotientGroup.eq_one_iff]
    have h1 := OMA.pw_map (QuotientGroup.mk' H.toSubgroup) g n
    have h2 := OMA.pw_map (QuotientGroup.mk' H.toSubgroup) g
      (n + (Nat.card (G ⧸ H.toSubgroup) : ℤ) * j)
    rw [hj, map_one, OMA.pw_period] at h2
    rw [← h2] at h1
    exact h1
