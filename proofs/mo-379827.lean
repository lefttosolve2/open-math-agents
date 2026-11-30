import OMAStatements.S_mo_379827

open OMA.S_mo_379827 Complex Set Metric
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_379827.main := by
  intro n A coord _ hdiff hjet D K hK
  classical
  let point (i : Fin n) (xz : V n × ℂ) : V n := xz.1 + xz.2 • Pi.single i 1
  let L := ⋃ i, point i '' (K ×ˢ sphere (0 : ℂ) 1)
  have hL : IsCompact L := isCompact_iUnion (fun i =>
    (hK.prod (isCompact_sphere _ _)).image (by unfold point; fun_prop))
  have hB (i : Fin n) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖(D (coord i)).val x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hK.bddAbove_image ((D (coord i)).val.continuous.norm.continuousOn)
    exact ⟨max B 0, le_max_right _ _, fun x hx =>
      (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  choose B hBpos hB using hB
  refine ⟨L, hL, ∑ i, B i, Finset.sum_nonneg fun i _ => hBpos i, ?_⟩
  intro f M hM hsup x hx
  have hcoef (i : Fin n) : ‖slope f x i‖ ≤ M := by
    have hfun : Differentiable ℂ (fun z : ℂ => f.val (point i (x,z))) :=
      (hdiff f).comp (by unfold point; fun_prop)
    have h := norm_deriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (R := 1)
      zero_lt_one hfun.diffContOnCl (fun z hz => hsup _ (mem_iUnion.mpr
        ⟨i, mem_image_of_mem _ ⟨hx, hz⟩⟩))
    simpa [OMA.S_mo_379827.slope, point] using h
  obtain ⟨k, u, v, hvanish, hr⟩ := hjet f x
  let ev : A →ₐ[ℂ] ℂ := (ContinuousMap.evalAlgHom ℂ ℂ x).comp A.val
  have hkill : ev (D (remainder coord f x)) = 0 := by
    rw [hr, map_sum, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      have hu : ev (u j) = 0 := (hvanish j).1
      have hv : ev (v j) = 0 := (hvanish j).2
      rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hu, hv]
      simp
  have hform : (D f).val x = ∑ i, OMA.S_mo_379827.slope f x i * (D (coord i)).val x := by
    let Lx := ev.toLinearMap.comp D.toLinearMap
    change Lx f = ∑ i, OMA.S_mo_379827.slope f x i * Lx (coord i)
    have hscalar (z : ℂ) : Lx (algebraMap ℂ A z) = 0 := by
      change ev (D (algebraMap ℂ A z)) = 0
      rw [D.map_algebraMap, map_zero]
    change Lx (remainder coord f x) = 0 at hkill
    have hcenter (i : Fin n) : Lx (coord i - algebraMap ℂ A (x i)) = Lx (coord i) := by
      have hh := Lx.map_add (coord i - algebraMap ℂ A (x i)) (algebraMap ℂ A (x i))
      have he : (coord i - algebraMap ℂ A (x i)) + algebraMap ℂ A (x i) = coord i := by
        apply Subtype.ext
        ext y
        change ((coord i).val y - x i) + x i = (coord i).val y
        ring
      rwa [he, hscalar, add_zero, eq_comm] at hh
    have hdecomp : f = remainder coord f x + algebraMap ℂ A (f.val x) +
        ∑ i, OMA.S_mo_379827.slope f x i • (coord i - algebraMap ℂ A (x i)) := by
      unfold remainder
      abel
    calc
      Lx f = Lx (remainder coord f x + algebraMap ℂ A (f.val x) +
          ∑ i, OMA.S_mo_379827.slope f x i • (coord i - algebraMap ℂ A (x i))) :=
        congrArg Lx hdecomp
      _ = _ := by
        rw [Lx.map_add, Lx.map_add, hkill, hscalar, zero_add, zero_add, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Lx.map_smul, hcenter, smul_eq_mul]
  rw [hform, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm (B i)]
  exact mul_le_mul (hcoef i) (hB i x hx) (norm_nonneg _) hM
