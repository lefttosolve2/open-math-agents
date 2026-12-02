import OMAStatements.S_mo_194847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194847.main := by
  classical
  intro 𝕜 E ι _ _ _ _ c A v hE hc i j hij z hz
  obtain ⟨h1, h2, h3⟩ := hE
  have ha : ‖inner 𝕜 (v i) (v j)‖ = c := h2 i j hij
  have ha0 : inner 𝕜 (v i) (v j) ≠ 0 := by
    intro h; rw [h, norm_zero] at ha; linarith
  let u : ι → 𝕜 := fun k => if k = j then z / inner 𝕜 (v i) (v j) else 1
  have hu : ∀ k, ‖u k‖ = 1 := by
    intro k
    by_cases hk : k = j
    · simp only [u, if_pos hk, norm_div, hz, ha]; exact div_self hc.ne'
    · simp [u, hk]
  have hu1 : ∀ k, k ≠ j → u k = 1 := fun k hk => by simp [u, hk]
  refine ⟨u, hu, hu1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k; rw [norm_smul, hu, h1, one_mul]
  · intro k l hkl
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hu, hu, one_mul,
      one_mul]
    exact h2 k l hkl
  · intro x
    rw [← h3 x]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu, one_mul]
  · have hui : u i = 1 := hu1 i hij
    have huj : u j = z / inner 𝕜 (v i) (v j) := by simp [u]
    rw [inner_smul_left, inner_smul_right, hui, huj]
    simp only [map_one, one_mul]
    exact div_mul_cancel₀ z ha0
