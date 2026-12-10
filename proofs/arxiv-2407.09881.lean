import OMAStatements.S_arxiv_2407_09881
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_09881.main := by
  intro G H _ _ _ φ χ μ lon hc hχ hχl hl
  have hab : Commute (φ μ) (φ lon) := hc.map φ
  let f : Multiplicative (ℤ × ℤ) →* H :=
    { toFun := fun x => φ μ ^ (Multiplicative.toAdd x).1 * φ lon ^ (Multiplicative.toAdd x).2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        simp only [mul_assoc]
        congr 1
        simp only [← mul_assoc]
        congr 1
        exact (hab.zpow_zpow _ _).eq }
  have hf : ∀ m n : ℤ, f (Multiplicative.ofAdd (m, n)) = φ μ ^ m * φ lon ^ n := fun m n => rfl
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨⟨m, n⟩, rfl⟩ : ∃ y, Multiplicative.ofAdd y = x := ⟨Multiplicative.toAdd x, rfl⟩
    rw [hf] at hx
    have h2 := congrArg χ hx
    rw [map_mul, map_zpow, map_zpow, hχl, one_zpow, mul_one, map_one] at h2
    have hm : m = 0 := by
      have h3 := congrArg Multiplicative.toAdd h2
      rw [toAdd_zpow, toAdd_one, smul_eq_mul] at h3
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd (by rw [← ofAdd_toAdd (χ (φ μ)), h, ofAdd_zero]) hχ
    subst hm
    rw [zpow_zero, one_mul] at hx
    have hn : n = 0 := by
      by_contra hn
      exact hl ((zpow_left_injective hn) (by simpa using hx))
    subst hn
    rfl
  refine ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr ?_)⟩
  rw [MonoidHom.map_closure, Set.image_pair]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
      (zpow_mem (Subgroup.subset_closure (by simp)) _)
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨Multiplicative.ofAdd (1, 0), by rw [hf]; simp⟩
    · exact ⟨Multiplicative.ofAdd (0, 1), by rw [hf]; simp⟩
