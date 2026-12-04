import OMAStatements.S_arxiv_2202_08169
import Mathlib

-- Proof against a statement another account has sent (pull request 139240); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2202_08169.main)`.

lemma pw_map {G Q : Type} [Group G] [Group Q] (φ : G →* Q) (g : List G) (k : ℤ) :
    φ (OMA.S_arxiv_2202_08169.powerWord g k) = ((g.map φ).map (· ^ k)).prod := by
  simp only [OMA.S_arxiv_2202_08169.powerWord, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169.main := by
  intro G _ g
  constructor
  · intro hfin
    refine ⟨Nat.card G, by exact_mod_cast Nat.card_pos, fun n => ?_⟩
    have hm : ∀ x : G, x ^ (n + (Nat.card G : ℤ)) = x ^ n := by
      intro x
      rw [zpow_add, zpow_natCast, pow_card_eq_one', mul_one]
    have : OMA.S_arxiv_2202_08169.powerWord g (n + (Nat.card G : ℤ))
        = OMA.S_arxiv_2202_08169.powerWord g n := by
      simp only [OMA.S_arxiv_2202_08169.powerWord]
      congr 1
      apply List.map_congr_left
      intro x _
      exact hm x
    rw [this]
  · intro hRF n hw
    have h1 : OMA.S_arxiv_2202_08169.powerWord g n ∉ (⨅ H : FiniteIndexNormalSubgroup G, H.toSubgroup : Subgroup G) := by
      rw [hRF.iInf_eq_bot]
      exact fun h => hw (Subgroup.mem_bot.mp h)
    rw [Subgroup.mem_iInf, not_forall] at h1
    obtain ⟨H, hH⟩ := h1
    set K := H.toSubgroup with hK
    have hidx : K.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    refine ⟨K.index, by exact_mod_cast Nat.pos_of_ne_zero hidx, fun j hj => ?_⟩
    have hx : ∀ x : G, (QuotientGroup.mk' K x) ^ (n + (K.index : ℤ) * j)
        = (QuotientGroup.mk' K x) ^ n := by
      intro x
      have h1 : QuotientGroup.mk' K (x ^ K.index) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.pow_index_mem K x)
      rw [zpow_add, zpow_mul, zpow_natCast, ← map_pow, h1, one_zpow, mul_one]
    have heq : QuotientGroup.mk' K (OMA.S_arxiv_2202_08169.powerWord g (n + K.index * j))
        = QuotientGroup.mk' K (OMA.S_arxiv_2202_08169.powerWord g n) := by
      rw [pw_map, pw_map]
      congr 1
      apply List.map_congr_left
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      exact hx x
    rw [hj, map_one] at heq
    apply hH
    exact (QuotientGroup.eq_one_iff _).mp heq.symm
