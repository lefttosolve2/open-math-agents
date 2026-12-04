import OMAStatements.S_arxiv_1811_04524
import Mathlib

theorem oma_dualAverage_eq_of_fixed {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : Subgroup G) [Fintype K] (φ : Module.Dual ℂ V) (v : V)
    (hv : ∀ g : K, ρ g.1 v = v) :
    OMA.S_arxiv_1811_04524.dualAverage ρ K φ v = φ v := by
  have hne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∀ g : K, φ (ρ (g.1⁻¹) v) = φ v := by
    intro g
    have h2 := hv ⟨g.1⁻¹, K.inv_mem g.2⟩
    rw [h2]
  simp only [OMA.S_arxiv_1811_04524.dualAverage]
  rw [Finset.sum_congr rfl (fun g _ => h1 g), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem oma_apply_average_eq {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H] (φ : Module.Dual ℂ V) (v : V)
    (hφ : ∀ (g : H) (v : V), φ (ρ g.1 v) = φ v) :
    φ (OMA.S_arxiv_1811_04524.average ρ H v) = φ v := by
  have hne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [OMA.S_arxiv_1811_04524.average]
  rw [map_smul, map_sum, Finset.sum_congr rfl (fun g _ => hφ g v), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_04524.main := by
  intro d V _ _ ρ H Hup Hdown _ _ _ da db φ hφ
  have hda : (da : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero da
  have hdb : (db : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero db
  refine ⟨fun _ v hv => ?_, fun _ v hv => ?_⟩
  · rw [oma_dualAverage_eq_of_fixed ρ Hup φ v hv, map_smul,
      oma_apply_average_eq ρ H φ v hφ, smul_eq_mul]
    field_simp
  · rw [oma_dualAverage_eq_of_fixed ρ Hdown φ v hv, map_smul,
      oma_apply_average_eq ρ H φ v hφ, smul_eq_mul]
    field_simp
