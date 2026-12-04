import OMAStatements.S_mo_161877
import Mathlib

set_option maxRecDepth 100000 in
lemma OMA.perm5_aux :
    ∀ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ = 1 → σ ^ 4 = 1 → σ ^ 2 = 1 := by
  decide +kernel

lemma OMA.zmod2_aux : ∀ a : Multiplicative (ZMod 2), a ^ 2 = 1 := by
  decide

lemma OMA.target_aux :
    ∀ g : Multiplicative (ZMod 2) × alternatingGroup (Fin 5), g ^ 4 = 1 → g ^ 2 = 1 := by
  rintro ⟨a, ⟨σ, hσ⟩⟩ h
  rw [Prod.ext_iff] at h ⊢
  refine ⟨OMA.zmod2_aux a, ?_⟩
  have h' := congrArg Subtype.val h.2
  apply Subtype.ext
  simp only [Prod.pow_snd, Prod.snd_one, SubmonoidClass.mk_pow, OneMemClass.coe_one] at h' ⊢
  exact OMA.perm5_aux σ (Equiv.Perm.mem_alternatingGroup.mp hσ) h'

theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  rintro ⟨f, hf⟩
  have hr4 : (DihedralGroup.r (1 : ZMod 4)) ^ 4 = 1 := DihedralGroup.r_one_pow_n
  have h4 : (f (DihedralGroup.r (1 : ZMod 4))) ^ 4 = 1 := by
    rw [← map_pow, hr4, map_one]
  have h2 : f ((DihedralGroup.r (1 : ZMod 4)) ^ 2) = f 1 := by
    rw [map_pow, map_one]
    exact OMA.target_aux _ h4
  have h3 : (DihedralGroup.r (1 : ZMod 4)) ^ 2 = 1 := hf h2
  revert h3
  decide
