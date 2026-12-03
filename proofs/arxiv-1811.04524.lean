import OMAStatements.S_arxiv_1811_04524

namespace OMAAux1811

open OMA.S_arxiv_1811_04524

theorem dual_fixed {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : Subgroup G) [Fintype K] (φ : Module.Dual ℂ V) (v : V)
    (hv : ∀ g : K, ρ g.1 v = v) : dualAverage ρ K φ v = φ v := by
  unfold dualAverage
  have h : ∀ g : K, φ (ρ (g.1⁻¹) v) = φ v := fun g => by
    have := hv g⁻¹
    simp only [Subgroup.coe_inv] at this
    rw [this]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

theorem avg_inv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : Subgroup G) [Fintype K] (φ : Module.Dual ℂ V) (v : V)
    (hφ : ∀ (g : K) (v : V), φ (ρ g.1 v) = φ v) : φ (average ρ K v) = φ v := by
  unfold average
  rw [map_smul, map_sum]
  simp only [hφ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  have : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

end OMAAux1811

open OMA.S_arxiv_1811_04524 OMAAux1811 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_04524.main := by
  intro d V _ _ ρ H Hup Hdown _ _ _ da db φ hφ
  have ha : ((da : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero da
  have hb : ((db : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero db
  refine ⟨fun _ v hv => ?_, fun _ v hv => ?_⟩
  · rw [dual_fixed ρ Hup φ v hv, map_smul, smul_eq_mul, avg_inv ρ H φ v hφ]
    field_simp
  · rw [dual_fixed ρ Hdown φ v hv, map_smul, smul_eq_mul, avg_inv ρ H φ v hφ]
    field_simp
