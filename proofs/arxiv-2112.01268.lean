import OMAStatements.S_arxiv_2112_01268

namespace OMA.P_arxiv_2112_01268

open OMA.S_arxiv_2112_01268

theorem solution : type_of% @OMA.S_arxiv_2112_01268.main := by
  intro H V _ _ _ _ _ ρ ω halt hnd hinv
  dsimp only
  set U : Submodule ℂ V := ρ.invariants
  set W : Submodule ℂ V := ω.orthogonal U
  have hcard_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Reynolds averaging operator P : V →ₗ[ℂ] V
  let P : V →ₗ[ℂ] V := (Fintype.card H : ℂ)⁻¹ • ∑ g : H, ρ g
  have hP_mem_U : ∀ x : V, P x ∈ U := by
    intro x g
    change ρ g (P x) = P x
    dsimp only [P]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    have hmul : ∀ h : H, ρ g (ρ h x) = ρ (g * h) x := fun h => by
      rw [map_mul]; rfl
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
  have hP_on_U : ∀ u ∈ U, P u = u := by
    intro u hu
    dsimp only [P]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    have hfix : ∀ g : H, ρ g u = u := fun g => hu g
    simp_rw [hfix]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]
  have hP_symm : ∀ x y : V, ω (P x) y = ω x (P y) := by
    intro x y
    dsimp only [P]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
      LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    have hstep : ∀ g : H, ω (ρ g x) y = ω x (ρ g⁻¹ y) := fun g => by
      have h := hinv g⁻¹ (ρ g x) y
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h
      exact h.symm
    simp_rw [hstep]
    exact Fintype.sum_equiv (Equiv.inv H) _ _ fun _ => rfl
  have hsub_mem_W : ∀ x : V, x - P x ∈ W := by
    intro x u hu
    change ω u (x - P x) = 0
    rw [map_sub, ← hP_symm, hP_on_U u hu, sub_self]
  have hskew : ∀ a b : V, ω a b = -ω b a := fun a b => by
    rw [← neg_neg (ω a b), halt.neg_eq a b]
  have hdisj : Disjoint U W := by
    rw [Submodule.disjoint_def]
    intro x hxU hxW
    apply hnd.1 x
    intro y
    rw [hskew x y, ← hP_on_U x hxU, ← hP_symm, hxW (P y) (hP_mem_U y), neg_zero]
  have hcodisj : Codisjoint U W := by
    rw [codisjoint_iff]
    rw [eq_top_iff]
    intro x _
    have hx : x = P x + (x - P x) := by abel
    rw [hx]
    exact Submodule.add_mem_sup (hP_mem_U x) (hsub_mem_W x)
  have hcompl : IsCompl U W := ⟨hdisj, hcodisj⟩
  have hU_nd : (ω.restrict U).Nondegenerate := by
    refine ⟨fun ⟨u, huU⟩ hu => ?_, fun ⟨u, huU⟩ hu => ?_⟩
    · ext1
      change u = 0
      have huW : u ∈ W := by
        intro x hxU
        have h1 : ω u x = 0 := hu ⟨x, hxU⟩
        rw [hskew x u, h1, neg_zero]
      exact Submodule.disjoint_def.mp hdisj u huU huW
    · ext1
      change u = 0
      have huW : u ∈ W := fun x hxU => hu ⟨x, hxU⟩
      exact Submodule.disjoint_def.mp hdisj u huU huW
  have hW_nd : (ω.restrict W).Nondegenerate := by
    refine ⟨fun ⟨w, hwW⟩ hw => ?_, fun ⟨w, hwW⟩ hw => ?_⟩
    · ext1
      change w = 0
      apply hnd.1 w
      intro y
      have hy : y = P y + (y - P y) := by abel
      rw [hy, map_add]
      have h1 : ω w (P y) = 0 := by
        rw [hskew w (P y), hwW (P y) (hP_mem_U y), neg_zero]
      have h2 : ω w (y - P y) = 0 := hw ⟨y - P y, hsub_mem_W y⟩
      rw [h1, h2, add_zero]
    · ext1
      change w = 0
      apply hnd.2 w
      intro y
      have hy : y = P y + (y - P y) := by abel
      rw [hy, map_add, LinearMap.add_apply]
      have h1 : ω (P y) w = 0 := hwW (P y) (hP_mem_U y)
      have h2 : ω (y - P y) w = 0 := hw ⟨y - P y, hsub_mem_W y⟩
      rw [h1, h2, add_zero]
  have hW_inv : ∀ (g : H) (x : V), x ∈ W → ρ g x ∈ W := by
    intro g x hxW u huU
    have h1 : ω u (ρ g x) = ω (ρ g⁻¹ u) x := by
      have h := hinv g⁻¹ u (ρ g x)
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h
      exact h.symm
    rw [h1, huU g⁻¹]
    exact hxW u huU
  refine ⟨hU_nd, hW_nd, hcompl, hW_inv, ?_⟩
  intro W' hcompl' hW'_inv
  have hle : W' ≤ W := by
    intro w' hw'
    have hPw'_W' : P w' ∈ W' := by
      dsimp only [P]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply]
      exact W'.smul_mem _ (W'.sum_mem fun g _ => hW'_inv g w' hw')
    have hPw'0 : P w' = 0 :=
      Submodule.disjoint_def.mp hcompl'.disjoint (P w') (hP_mem_U w') hPw'_W'
    intro u huU
    rw [← hP_on_U u huU, hP_symm, hPw'0, map_zero]
  apply le_antisymm hle
  intro w hwW
  -- Write w = u + w' with u ∈ U, w' ∈ W'
  have hw_top : w ∈ U ⊔ W' := by rw [hcompl'.sup_eq_top]; trivial
  obtain ⟨u, huU, w', hw', huw⟩ := Submodule.mem_sup.mp hw_top
  have huW : u ∈ W := by
    have : u = w - w' := eq_sub_of_add_eq huw
    rw [this]
    exact W.sub_mem hwW (hle hw')
  have hu0 : u = 0 := Submodule.disjoint_def.mp hdisj u huU huW
  rw [← huw, hu0, zero_add]
  exact hw'

end OMA.P_arxiv_2112_01268

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01268.main :=
  OMA.P_arxiv_2112_01268.solution
