import OMAStatements.S_arxiv_2407_09881
import Mathlib

namespace OMA.Helpers

/-- The pair map `(x, y) ↦ a ^ x * l ^ y` for commuting `a, l`. -/
def a2407Pair {H : Type} [Group H] (a l : H) (hc : Commute a l) :
    Multiplicative (ℤ × ℤ) →* H where
  toFun p := a ^ (Multiplicative.toAdd p).1 * l ^ (Multiplicative.toAdd p).2
  map_one' := by simp
  map_mul' p q := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    have h1 : Commute (l ^ (Multiplicative.toAdd p).2) (a ^ (Multiplicative.toAdd q).1) :=
      (hc.zpow_zpow _ _).symm
    rw [mul_assoc, mul_assoc, ← mul_assoc (l ^ _) (a ^ _), h1.eq, mul_assoc]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_09881.main := by
  intro G H _ _ _ φ χ μ lon hc hμ hlon hl
  set a := φ μ
  set l := φ lon
  have hc' : Commute a l := hc.map φ
  let f := a2407Pair a l hc'
  have hf : ∀ p, f p = a ^ (Multiplicative.toAdd p).1 * l ^ (Multiplicative.toAdd p).2 :=
    fun _ => rfl
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro p hp
    rw [hf] at hp
    have h1 := congrArg χ hp
    rw [map_mul, map_zpow, map_zpow, hlon, one_zpow, mul_one, map_one] at h1
    have hx : (Multiplicative.toAdd p).1 = 0 :=
      (IsMulTorsionFree.zpow_eq_one_iff_right hμ).mp h1
    rw [hx, zpow_zero, one_mul] at hp
    have hy : (Multiplicative.toAdd p).2 = 0 :=
      (IsMulTorsionFree.zpow_eq_one_iff_right hl).mp hp
    apply Multiplicative.toAdd.injective
    exact Prod.ext hx hy
  have hrange : f.range = (Subgroup.closure {μ, lon}).map φ := by
    rw [MonoidHom.map_closure, Set.image_pair]
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      rw [hf]
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [a])) _)
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp [l])) _)
    · rw [Subgroup.closure_le]
      intro z hz
      rcases hz with rfl | rfl
      · exact ⟨Multiplicative.ofAdd (1, 0), by rw [hf]; simp [a, l]⟩
      · exact ⟨Multiplicative.ofAdd (0, 1), by rw [hf]; simp [a, l]⟩
  exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)⟩
