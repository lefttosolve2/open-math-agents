import OMAStatements.S_arxiv_2510_01330
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_01330.main := by
  intro q hq
  have : NeZero (2 * q) := ⟨by omega⟩
  have hr1 : orderOf (DihedralGroup.r (1 : ZMod (2 * q))) = 2 * q := DihedralGroup.orderOf_r_one
  have hcard : Nat.card (Subgroup.zpowers (DihedralGroup.r (1 : ZMod (2 * q)))) = 2 * q := by
    rw [Nat.card_zpowers, hr1]
  refine ⟨inferInstance, hcard, ?_⟩
  intro K hK hKc
  obtain ⟨g, hg⟩ := hK.exists_generator
  have hog : orderOf g = 2 * q := by
    have := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [this, hKc]
  have hog' : orderOf (g : DihedralGroup (2 * q)) = 2 * q := by
    rw [Subgroup.orderOf_coe]; exact hog
  have hKeq : K = Subgroup.zpowers (g : DihedralGroup (2 * q)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := hg ⟨x, hx⟩
      refine ⟨k, ?_⟩
      have := congrArg Subtype.val hk
      simpa using this
    · rintro ⟨k, rfl⟩
      exact K.zpow_mem g.2 k
  rw [hKeq]
  rcases hgv : (g : DihedralGroup (2 * q)) with i | i
  · rw [hgv] at hog'
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le]
      have h1 : (DihedralGroup.r (1 : ZMod (2 * q))) ^ i.val = DihedralGroup.r i := by
        rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
      rw [← h1]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers (DihedralGroup.r (1 : ZMod (2 * q)))) _
    · rw [hcard, Nat.card_zpowers, hog']
  · rw [hgv, DihedralGroup.orderOf_sr] at hog'
    omega
