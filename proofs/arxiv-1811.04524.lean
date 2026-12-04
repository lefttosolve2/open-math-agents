import OMAStatements.S_arxiv_1811_04524

open OMA.S_arxiv_1811_04524

private lemma dualAverage_of_inv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H]
    (φ : Module.Dual ℂ V) (v : V) (hv : ∀ g : H, ρ g.1 v = v) :
    dualAverage ρ H φ v = φ v := by
  unfold dualAverage
  have hcard_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨⟨1, H.one_mem⟩⟩
  have hcard_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hterm : ∀ g : H, φ (ρ g.1⁻¹ v) = φ v := fun g => by
    have := hv ⟨g.1⁻¹, H.inv_mem g.2⟩
    dsimp at this
    rw [this]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]

private lemma phi_average_of_inv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H]
    (φ : Module.Dual ℂ V) (hφ : ∀ (g : H) (v : V), φ (ρ g.1 v) = φ v) (v : V) :
    φ (average ρ H v) = φ v := by
  unfold average
  have hcard_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨⟨1, H.one_mem⟩⟩
  have hcard_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  rw [map_smul, map_sum]
  simp_rw [hφ _ v]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hcard_ne]

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_04524.main := by
  intro d V _ _ ρ H Hup Hdown _ _ _ da db φ hφ
  constructor
  · intro _ v hv
    rw [dualAverage_of_inv ρ Hup φ v hv, map_smul, phi_average_of_inv ρ H φ hφ v, smul_eq_mul]
    have hda : (da : ℂ) + 1 ≠ 0 := by
      have : ((da + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero da)
      simpa using this
    field_simp [hda]
  · intro _ v hv
    rw [dualAverage_of_inv ρ Hdown φ v hv, map_smul, phi_average_of_inv ρ H φ hφ v, smul_eq_mul]
    have hdb : (db : ℂ) + 1 ≠ 0 := by
      have : ((db + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero db)
      simpa using this
    field_simp [hdb]
