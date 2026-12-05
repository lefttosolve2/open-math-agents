import OMAStatements.S_mo_377728
import Mathlib

/-!
The statement is false: the flat plane F = linear isometric inclusion of the plane into
three-space, with constant unit normal e₂, has vanishing second fundamental form at every
point, so planar points are not isolated.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377728.main) := by
  intro h
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3), ∀ u,
      L u = u 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        u 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :=
    ⟨(EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)),
      fun _ => rfl⟩
  have hc : ∀ u, (L u) 0 = u 0 ∧ (L u) 1 = u 1 ∧ (L u) 2 = 0 := by
    intro u
    simp [hL]
  have hD : ∀ p, fderiv ℝ (⇑L) p = L := fun _ => L.fderiv
  have hsec : ∀ q u v, OMA.S_mo_377728.second (⇑L)
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) q u v = 0 := by
    intro q u v
    simp [OMA.S_mo_377728.second]
  have hmet : ∀ p u v, inner ℝ (fderiv ℝ (⇑L) p u) (fderiv ℝ (⇑L) p v) = inner ℝ u v := by
    intro p u v
    rw [hD, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      (hc u).1, (hc u).2.1, (hc u).2.2, (hc v).1, (hc v).2.1, (hc v).2.2]
    simp
  have hperp : ∀ p u, inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (fderiv ℝ (⇑L) p u) = 0 := by
    intro p u
    rw [hD, EuclideanSpace.inner_single_left, (hc u).2.2]
    simp
  have hinj : Function.Injective (⇑L) := by
    intro u v huv
    have h0 := (hc u).1
    have h1 := (hc u).2.1
    rw [huv] at h0 h1
    ext i
    fin_cases i
    · exact h0.symm.trans (hc v).1
    · exact h1.symm.trans (hc v).2.1
  obtain ⟨r, hr, hiso⟩ := h (⇑L) (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    L.contDiff contDiff_const hinj hmet (fun _ => by simp) hperp
    (fun p => by simp [hsec]) 0 (hsec 0)
  have hq := hiso (EuclideanSpace.single (0 : Fin 2) (r / 2))
    (by
      rw [dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr)
    (hsec _)
  rw [PiLp.single_eq_zero_iff] at hq
  linarith
