import OMAStatements.S_mo_242894
import Mathlib

/-!
Part 1 is a componentwise check using the bicomplex axioms.  In Parts 2 and 3 the sum of the
two classes is the total differential of an explicit cochain (`f`, resp. `(ℓ, θ, 0)` and `θ`),
so the classes are opposite.  Part 4 uses bicomplexes on `K` whose differentials are the
identity in a few tridegrees and zero elsewhere: for the first one `δ = ∂ = id` in degree
`(0,0,0)`; for the second one `δ = id` in degrees `(1,0,0)` and `(0,1,0)`, `∂ = id` in degree
`(1,0,0)` and `∂̄ = id` in degree `(0,1,0)`.
-/

open OMA.S_mo_242894 in
theorem OMA.solution : type_of% @OMA.S_mo_242894.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ C _ _ B
    refine ⟨?_, ?_, ?_⟩
    · intro f
      have c2 : B.δ 0 1 0 (B.del 0 0 0 f) = B.del 1 0 0 (B.δ 0 0 0 f) := B.δ_del_comm 0 0 0 f
      have c3 : B.δ 0 0 1 (B.dbar 0 0 0 f) = B.dbar 1 0 0 (B.δ 0 0 0 f) :=
        B.δ_dbar_comm 0 0 0 f
      have c5 : B.del 0 0 1 (B.dbar 0 0 0 f) + B.dbar 0 1 0 (B.del 0 0 0 f) = 0 :=
        B.del_dbar_anticomm 0 0 0 f
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
      · exact B.δ_sq 0 0 0 f
      · show -B.del 1 0 0 (B.δ 0 0 0 f) + B.δ 0 1 0 (B.del 0 0 0 f) = 0
        rw [c2]
        exact neg_add_cancel _
      · show -B.dbar 1 0 0 (B.δ 0 0 0 f) + B.δ 0 0 1 (B.dbar 0 0 0 f) = 0
        rw [c3]
        exact neg_add_cancel _
      · exact B.del_sq 0 0 0 f
      · exact (add_comm _ _).trans c5
      · exact B.dbar_sq 0 0 0 f
    · rintro ⟨v1, v2, v3⟩
      have a1 : B.δ 2 0 0 (B.δ 1 0 0 v1) = 0 := B.δ_sq 1 0 0 v1
      have a2 : B.δ 1 1 0 (B.del 1 0 0 v1) = B.del 2 0 0 (B.δ 1 0 0 v1) := B.δ_del_comm 1 0 0 v1
      have a3 : B.δ 1 1 0 (B.δ 0 1 0 v2) = 0 := B.δ_sq 0 1 0 v2
      have a4 : B.δ 1 0 1 (B.dbar 1 0 0 v1) = B.dbar 2 0 0 (B.δ 1 0 0 v1) :=
        B.δ_dbar_comm 1 0 0 v1
      have a5 : B.δ 1 0 1 (B.δ 0 0 1 v3) = 0 := B.δ_sq 0 0 1 v3
      have a6 : B.del 1 1 0 (B.del 1 0 0 v1) = 0 := B.del_sq 1 0 0 v1
      have a7 : B.δ 0 2 0 (B.del 0 1 0 v2) = B.del 1 1 0 (B.δ 0 1 0 v2) := B.δ_del_comm 0 1 0 v2
      have a8 : B.del 1 0 1 (B.dbar 1 0 0 v1) + B.dbar 1 1 0 (B.del 1 0 0 v1) = 0 :=
        B.del_dbar_anticomm 1 0 0 v1
      have a8' : B.dbar 1 1 0 (B.del 1 0 0 v1) = -B.del 1 0 1 (B.dbar 1 0 0 v1) :=
        eq_neg_of_add_eq_zero_right a8
      have a9 : B.δ 0 1 1 (B.dbar 0 1 0 v2) = B.dbar 1 1 0 (B.δ 0 1 0 v2) :=
        B.δ_dbar_comm 0 1 0 v2
      have a10 : B.δ 0 1 1 (B.del 0 0 1 v3) = B.del 1 0 1 (B.δ 0 0 1 v3) :=
        B.δ_del_comm 0 0 1 v3
      have a11 : B.dbar 1 0 1 (B.dbar 1 0 0 v1) = 0 := B.dbar_sq 1 0 0 v1
      have a12 : B.δ 0 0 2 (B.dbar 0 0 1 v3) = B.dbar 1 0 1 (B.δ 0 0 1 v3) :=
        B.δ_dbar_comm 0 0 1 v3
      have a13 : B.del 0 2 0 (B.del 0 1 0 v2) = 0 := B.del_sq 0 1 0 v2
      have a14 : B.del 0 1 1 (B.dbar 0 1 0 v2) + B.dbar 0 2 0 (B.del 0 1 0 v2) = 0 :=
        B.del_dbar_anticomm 0 1 0 v2
      have a14' : B.dbar 0 2 0 (B.del 0 1 0 v2) = -B.del 0 1 1 (B.dbar 0 1 0 v2) :=
        eq_neg_of_add_eq_zero_right a14
      have a15 : B.del 0 1 1 (B.del 0 0 1 v3) = 0 := B.del_sq 0 0 1 v3
      have a16 : B.dbar 0 1 1 (B.dbar 0 1 0 v2) = 0 := B.dbar_sq 0 1 0 v2
      have a17 : B.del 0 0 2 (B.dbar 0 0 1 v3) + B.dbar 0 1 1 (B.del 0 0 1 v3) = 0 :=
        B.del_dbar_anticomm 0 0 1 v3
      have a17' : B.dbar 0 1 1 (B.del 0 0 1 v3) = -B.del 0 0 2 (B.dbar 0 0 1 v3) :=
        eq_neg_of_add_eq_zero_right a17
      have a18 : B.dbar 0 0 2 (B.dbar 0 0 1 v3) = 0 := B.dbar_sq 0 0 1 v3
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
        (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))))))
      · exact a1
      · show B.del 2 0 0 (B.δ 1 0 0 v1) + B.δ 1 1 0 (-B.del 1 0 0 v1 + B.δ 0 1 0 v2) = 0
        simp only [map_add, map_neg, a2, a3]
        abel
      · show B.dbar 2 0 0 (B.δ 1 0 0 v1) + B.δ 1 0 1 (-B.dbar 1 0 0 v1 + B.δ 0 0 1 v3) = 0
        simp only [map_add, map_neg, a4, a5]
        abel
      · show -B.del 1 1 0 (-B.del 1 0 0 v1 + B.δ 0 1 0 v2) + B.δ 0 2 0 (B.del 0 1 0 v2) = 0
        simp only [map_add, map_neg, a6, a7]
        abel
      · show -B.dbar 1 1 0 (-B.del 1 0 0 v1 + B.δ 0 1 0 v2) -
            B.del 1 0 1 (-B.dbar 1 0 0 v1 + B.δ 0 0 1 v3) +
            B.δ 0 1 1 (B.dbar 0 1 0 v2 + B.del 0 0 1 v3) = 0
        simp only [map_add, map_neg, a9, a10, a8']
        abel
      · show -B.dbar 1 0 1 (-B.dbar 1 0 0 v1 + B.δ 0 0 1 v3) + B.δ 0 0 2 (B.dbar 0 0 1 v3) = 0
        simp only [map_add, map_neg, a11, a12]
        abel
      · exact a13
      · show B.dbar 0 2 0 (B.del 0 1 0 v2) + B.del 0 1 1 (B.dbar 0 1 0 v2 + B.del 0 0 1 v3) = 0
        simp only [map_add, a15, a14']
        abel
      · show B.dbar 0 1 1 (B.dbar 0 1 0 v2 + B.del 0 0 1 v3) + B.del 0 0 2 (B.dbar 0 0 1 v3) = 0
        simp only [map_add, a16, a17']
        abel
      · exact a18
    · intro θ
      have d9 : B.δ 0 1 1 (B.dbar 0 1 0 θ) = B.dbar 1 1 0 (B.δ 0 1 0 θ) := B.δ_dbar_comm 0 1 0 θ
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact B.δ_sq 0 1 0 θ
      · show -B.dbar 1 1 0 (B.δ 0 1 0 θ) + B.δ 0 1 1 (B.dbar 0 1 0 θ) = 0
        rw [d9]
        exact neg_add_cancel _
      · exact B.dbar_sq 0 1 0 θ
  · intro R _ C _ _ B f h1 h2
    dsimp only
    have g1 : B.δ 1 0 0 (B.δ 0 0 0 f) = 0 := B.δ_sq 0 0 0 f
    have g2 : B.del 1 0 0 (B.δ 0 0 0 f) = 0 := by
      have h : B.δ 0 1 0 (B.del 0 0 0 f) = B.del 1 0 0 (B.δ 0 0 0 f) := B.δ_del_comm 0 0 0 f
      exact h.symm.trans h2
    have g3 : B.dbar 1 0 0 (B.δ 0 0 0 f) = 0 := by
      have h : B.δ 0 0 1 (B.dbar 0 0 0 f) = B.dbar 1 0 0 (B.δ 0 0 0 f) := B.δ_dbar_comm 0 0 0 f
      rw [h1, map_zero] at h
      exact h.symm
    have g4 : B.del 0 1 0 (B.del 0 0 0 f) = 0 := B.del_sq 0 0 0 f
    have g5 : B.dbar 0 1 0 (B.del 0 0 0 f) = 0 := by
      have h : B.del 0 0 1 (B.dbar 0 0 0 f) + B.dbar 0 1 0 (B.del 0 0 0 f) = 0 :=
        B.del_dbar_anticomm 0 0 0 f
      rw [h1, map_zero] at h
      exact (zero_add _).symm.trans h
    have hc : ((B.δ 0 0 0 f, 0, 0) : TotDR1 C) ∈ LinearMap.ker (totDR12 B) := by
      rw [LinearMap.mem_ker]
      show ((B.δ 1 0 0 (B.δ 0 0 0 f), -B.del 1 0 0 (B.δ 0 0 0 f) + B.δ 0 1 0 0,
        -B.dbar 1 0 0 (B.δ 0 0 0 f) + B.δ 0 0 1 0, B.del 0 1 0 0,
        B.dbar 0 1 0 0 + B.del 0 0 1 0, B.dbar 0 0 1 0) : TotDR2 C) = 0
      simp only [g1, g2, g3, map_zero, neg_zero, add_zero, Prod.mk_zero_zero]
    have hβ : ((0, B.del 0 0 0 f, 0) : TotDR1 C) ∈ LinearMap.ker (totDR12 B) := by
      rw [LinearMap.mem_ker]
      show ((B.δ 1 0 0 0, -B.del 1 0 0 0 + B.δ 0 1 0 (B.del 0 0 0 f),
        -B.dbar 1 0 0 0 + B.δ 0 0 1 0, B.del 0 1 0 (B.del 0 0 0 f),
        B.dbar 0 1 0 (B.del 0 0 0 f) + B.del 0 0 1 0, B.dbar 0 0 1 0) : TotDR2 C) = 0
      simp only [h2, g4, g5, map_zero, neg_zero, add_zero, Prod.mk_zero_zero]
    refine ⟨hc, hβ, ?_⟩
    have e1 : B.δ 0 0 0 f = (0 : C 1 0 0) + B.δ 0 0 0 f := (zero_add _).symm
    have e2 : B.del 0 0 0 f = B.del 0 0 0 f + (0 : C 0 1 0) := (add_zero _).symm
    have e3 : B.dbar 0 0 0 f = (0 : C 0 0 1) + 0 := h1.trans (add_zero 0).symm
    have hsum : (Submodule.Quotient.mk
        ((⟨(0, B.del 0 0 0 f, 0), hβ⟩ + ⟨(B.δ 0 0 0 f, 0, 0), hc⟩ :
          LinearMap.ker (totDR12 B))) : H1TotDR B) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_comap.2
        (LinearMap.mem_range.2 ⟨f, Prod.ext e1 (Prod.ext e2 e3)⟩))
    exact eq_neg_of_add_eq_zero_left hsum
  · intro R _ C _ _ B ℓ θ h1 h2 h3
    dsimp only
    have eA : B.dbar 1 1 0 (B.del 1 0 0 ℓ) = 0 := by
      have h : B.del 1 0 1 (B.dbar 1 0 0 ℓ) + B.dbar 1 1 0 (B.del 1 0 0 ℓ) = 0 :=
        B.del_dbar_anticomm 1 0 0 ℓ
      rw [h1, map_zero] at h
      exact (zero_add _).symm.trans h
    have eΩδ : B.δ 0 1 1 (B.dbar 0 1 0 θ) = 0 := by
      have h : B.δ 0 1 1 (B.dbar 0 1 0 θ) = B.dbar 1 1 0 (B.δ 0 1 0 θ) := B.δ_dbar_comm 0 1 0 θ
      rw [h2] at h
      exact h.trans eA
    have eΩdel : B.del 0 1 1 (B.dbar 0 1 0 θ) = 0 := by
      have h : B.del 0 1 1 (B.dbar 0 1 0 θ) + B.dbar 0 2 0 (B.del 0 1 0 θ) = 0 :=
        B.del_dbar_anticomm 0 1 0 θ
      rw [h3, map_zero, add_zero] at h
      exact h
    have eΩdbar : B.dbar 0 1 1 (B.dbar 0 1 0 θ) = 0 := B.dbar_sq 0 1 0 θ
    have e1 : B.δ 2 0 0 (B.δ 1 0 0 ℓ) = 0 := B.δ_sq 1 0 0 ℓ
    have eD : B.δ 1 1 0 (B.del 1 0 0 ℓ) = 0 := by
      rw [← h2]
      exact B.δ_sq 0 1 0 θ
    have eB : B.del 2 0 0 (B.δ 1 0 0 ℓ) = 0 := by
      have h : B.δ 1 1 0 (B.del 1 0 0 ℓ) = B.del 2 0 0 (B.δ 1 0 0 ℓ) := B.δ_del_comm 1 0 0 ℓ
      exact h.symm.trans eD
    have eC : B.dbar 2 0 0 (B.δ 1 0 0 ℓ) = 0 := by
      have h : B.δ 1 0 1 (B.dbar 1 0 0 ℓ) = B.dbar 2 0 0 (B.δ 1 0 0 ℓ) := B.δ_dbar_comm 1 0 0 ℓ
      rw [h1, map_zero] at h
      exact h.symm
    have hc : ((B.δ 1 0 0 ℓ, 0, 0, 0, 0, 0) : TotDR2 C) ∈ LinearMap.ker (totDR23 B) := by
      rw [LinearMap.mem_ker]
      show ((B.δ 2 0 0 (B.δ 1 0 0 ℓ), B.del 2 0 0 (B.δ 1 0 0 ℓ) + B.δ 1 1 0 0,
        B.dbar 2 0 0 (B.δ 1 0 0 ℓ) + B.δ 1 0 1 0, -B.del 1 1 0 0 + B.δ 0 2 0 0,
        -B.dbar 1 1 0 0 - B.del 1 0 1 0 + B.δ 0 1 1 0, -B.dbar 1 0 1 0 + B.δ 0 0 2 0,
        B.del 0 2 0 0, B.dbar 0 2 0 0 + B.del 0 1 1 0, B.dbar 0 1 1 0 + B.del 0 0 2 0,
        B.dbar 0 0 2 0) : TotDR3 C) = 0
      simp only [e1, eB, eC, map_zero, neg_zero, add_zero, sub_zero, Prod.mk_zero_zero]
    have hΩ : ((0, 0, 0, 0, B.dbar 0 1 0 θ, 0) : TotDR2 C) ∈ LinearMap.ker (totDR23 B) := by
      rw [LinearMap.mem_ker]
      show ((B.δ 2 0 0 0, B.del 2 0 0 0 + B.δ 1 1 0 0,
        B.dbar 2 0 0 0 + B.δ 1 0 1 0, -B.del 1 1 0 0 + B.δ 0 2 0 0,
        -B.dbar 1 1 0 0 - B.del 1 0 1 0 + B.δ 0 1 1 (B.dbar 0 1 0 θ),
        -B.dbar 1 0 1 0 + B.δ 0 0 2 0,
        B.del 0 2 0 0, B.dbar 0 2 0 0 + B.del 0 1 1 (B.dbar 0 1 0 θ),
        B.dbar 0 1 1 (B.dbar 0 1 0 θ) + B.del 0 0 2 0,
        B.dbar 0 0 2 0) : TotDR3 C) = 0
      simp only [eΩδ, eΩdel, eΩdbar, map_zero, neg_zero, add_zero, sub_zero, Prod.mk_zero_zero]
    have hα : ((B.del 1 0 0 ℓ, 0) : TotDbar1 C) ∈ LinearMap.ker (totDbar12 B) := by
      rw [LinearMap.mem_ker]
      show ((B.δ 1 1 0 (B.del 1 0 0 ℓ), -B.dbar 1 1 0 (B.del 1 0 0 ℓ) + B.δ 0 1 1 0,
        B.dbar 0 1 1 0) : TotDbar2 C) = 0
      simp only [eD, eA, map_zero, neg_zero, add_zero, Prod.mk_zero_zero]
    have hΩ' : ((0, B.dbar 0 1 0 θ) : TotDbar1 C) ∈ LinearMap.ker (totDbar12 B) := by
      rw [LinearMap.mem_ker]
      show ((B.δ 1 1 0 0, -B.dbar 1 1 0 0 + B.δ 0 1 1 (B.dbar 0 1 0 θ),
        B.dbar 0 1 1 (B.dbar 0 1 0 θ)) : TotDbar2 C) = 0
      simp only [eΩδ, eΩdbar, map_zero, neg_zero, add_zero, Prod.mk_zero_zero]
    refine ⟨⟨eΩδ, eΩdel, eΩdbar⟩, ⟨hc, hΩ, ?_⟩, ⟨hα, hΩ', ?_⟩⟩
    · have hw : totDR12 B (ℓ, θ, 0) = (LinearMap.ker (totDR23 B)).subtype
          (⟨(B.δ 1 0 0 ℓ, 0, 0, 0, 0, 0), hc⟩ + ⟨(0, 0, 0, 0, B.dbar 0 1 0 θ, 0), hΩ⟩) := by
        show ((B.δ 1 0 0 ℓ, -B.del 1 0 0 ℓ + B.δ 0 1 0 θ, -B.dbar 1 0 0 ℓ + B.δ 0 0 1 0,
          B.del 0 1 0 θ, B.dbar 0 1 0 θ + B.del 0 0 1 0, B.dbar 0 0 1 0) : TotDR2 C) =
          (B.δ 1 0 0 ℓ + 0, 0 + 0, 0 + 0, 0 + 0, 0 + B.dbar 0 1 0 θ, 0 + 0)
        simp only [h1, h2, h3, map_zero, neg_zero, add_zero, zero_add, neg_add_cancel]
      have hsum : (Submodule.Quotient.mk
          ((⟨(B.δ 1 0 0 ℓ, 0, 0, 0, 0, 0), hc⟩ + ⟨(0, 0, 0, 0, B.dbar 0 1 0 θ, 0), hΩ⟩ :
            LinearMap.ker (totDR23 B))) : H2TotDR B) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_comap.2
          (LinearMap.mem_range.2 ⟨(ℓ, θ, 0), hw⟩))
      exact eq_neg_of_add_eq_zero_left hsum
    · have hw : totDbar01 B θ = (LinearMap.ker (totDbar12 B)).subtype
          (⟨(B.del 1 0 0 ℓ, 0), hα⟩ + ⟨(0, B.dbar 0 1 0 θ), hΩ'⟩) := by
        show ((B.δ 0 1 0 θ, B.dbar 0 1 0 θ) : TotDbar1 C) =
          (B.del 1 0 0 ℓ + 0, 0 + B.dbar 0 1 0 θ)
        rw [h2]
        exact Prod.ext (add_zero _).symm (zero_add _).symm
      have hsum : (Submodule.Quotient.mk
          ((⟨(B.del 1 0 0 ℓ, 0), hα⟩ + ⟨(0, B.dbar 0 1 0 θ), hΩ'⟩ :
            LinearMap.ker (totDbar12 B))) : H11TotDbar B) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_comap.2
          (LinearMap.mem_range.2 ⟨θ, hw⟩))
      exact eq_neg_of_add_eq_zero_left hsum
  · intro K _ hK2
    refine ⟨?_, ?_⟩
    · obtain ⟨B1, hδ, hdel, hdbar⟩ : ∃ B1 : CechDolbeaultBicomplex K (fun _ _ _ => K),
          (∀ (p r s : ℕ) (x : K), B1.δ p r s x = if p = 0 ∧ r = 0 ∧ s = 0 then x else 0) ∧
          (∀ (p r s : ℕ) (x : K), B1.del p r s x = if p = 0 ∧ r = 0 ∧ s = 0 then x else 0) ∧
          (∀ (p r s : ℕ) (x : K), B1.dbar p r s x = 0) := by
        refine ⟨{ δ := fun p r s => if p = 0 ∧ r = 0 ∧ s = 0 then LinearMap.id else 0
                  del := fun p r s => if p = 0 ∧ r = 0 ∧ s = 0 then LinearMap.id else 0
                  dbar := fun _ _ _ => 0
                  δ_sq := ?_
                  del_sq := ?_
                  dbar_sq := ?_
                  del_dbar_anticomm := ?_
                  δ_del_comm := ?_
                  δ_dbar_comm := ?_ }, ?_, ?_, ?_⟩
        · intro p r s x
          have h : ¬ (p + 1 = 0 ∧ r = 0 ∧ s = 0) := by omega
          rw [if_neg h, LinearMap.zero_apply]
        · intro p r s x
          have h : ¬ (p = 0 ∧ r + 1 = 0 ∧ s = 0) := by omega
          rw [if_neg h, LinearMap.zero_apply]
        · intro p r s x
          exact LinearMap.zero_apply _
        · intro p r s x
          have h : ¬ (p = 0 ∧ r = 0 ∧ s + 1 = 0) := by omega
          rw [if_neg h]
          simp only [LinearMap.zero_apply, add_zero]
        · intro p r s x
          have h : ¬ (p = 0 ∧ r + 1 = 0 ∧ s = 0) := by omega
          have h' : ¬ (p + 1 = 0 ∧ r = 0 ∧ s = 0) := by omega
          rw [if_neg h, if_neg h']
        · intro p r s x
          have h : ¬ (p = 0 ∧ r = 0 ∧ s + 1 = 0) := by omega
          rw [if_neg h]
          simp only [LinearMap.zero_apply]
        · intro p r s x
          show (if p = 0 ∧ r = 0 ∧ s = 0 then (LinearMap.id : K →ₗ[K] K) else 0) x =
            if p = 0 ∧ r = 0 ∧ s = 0 then x else 0
          split_ifs <;> rfl
        · intro p r s x
          show (if p = 0 ∧ r = 0 ∧ s = 0 then (LinearMap.id : K →ₗ[K] K) else 0) x =
            if p = 0 ∧ r = 0 ∧ s = 0 then x else 0
          split_ifs <;> rfl
        · intro p r s x
          rfl
      have t0 : (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 := ⟨rfl, rfl, rfl⟩
      have m1 : ¬ ((1 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) = 0) := by decide
      have m2 : ¬ ((0 : ℕ) = 0 ∧ (1 : ℕ) = 0 ∧ (0 : ℕ) = 0) := by decide
      have m3 : ¬ ((0 : ℕ) = 0 ∧ (0 : ℕ) = 0 ∧ (1 : ℕ) = 0) := by decide
      have z1 : ∀ y : K, B1.δ 1 0 0 y = 0 := fun y => by rw [hδ, if_neg m1]
      have z2 : ∀ y : K, B1.del 1 0 0 y = 0 := fun y => by rw [hdel, if_neg m1]
      have z3 : ∀ y : K, B1.δ 0 1 0 y = 0 := fun y => by rw [hδ, if_neg m2]
      have z4 : ∀ y : K, B1.δ 0 0 1 y = 0 := fun y => by rw [hδ, if_neg m3]
      have z5 : ∀ y : K, B1.del 0 1 0 y = 0 := fun y => by rw [hdel, if_neg m2]
      have z6 : ∀ y : K, B1.del 0 0 1 y = 0 := fun y => by rw [hdel, if_neg m3]
      have hD12 : ∀ v : TotDR1 (fun _ _ _ => K), totDR12 B1 v = 0 := by
        intro v
        show ((B1.δ 1 0 0 v.1, -B1.del 1 0 0 v.1 + B1.δ 0 1 0 v.2.1,
          -B1.dbar 1 0 0 v.1 + B1.δ 0 0 1 v.2.2, B1.del 0 1 0 v.2.1,
          B1.dbar 0 1 0 v.2.1 + B1.del 0 0 1 v.2.2, B1.dbar 0 0 1 v.2.2) :
          TotDR2 (fun _ _ _ => K)) = 0
        simp only [z1, z2, z3, z4, z5, z6, hdbar, neg_zero, add_zero, Prod.mk_zero_zero]
      have hc : ((B1.δ 0 0 0 1, 0, 0) : TotDR1 (fun _ _ _ => K)) ∈
          LinearMap.ker (totDR12 B1) := LinearMap.mem_ker.2 (hD12 _)
      have hβ : ((0, B1.del 0 0 0 1, 0) : TotDR1 (fun _ _ _ => K)) ∈
          LinearMap.ker (totDR12 B1) := LinearMap.mem_ker.2 (hD12 _)
      refine ⟨B1, 1, hdbar _ _ _ _, z3 _, hc, hβ, ?_⟩
      intro heq
      rw [Submodule.Quotient.eq] at heq
      obtain ⟨g, hg⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 heq)
      have e1 : B1.δ 0 0 0 g = 0 - B1.δ 0 0 0 1 := congrArg Prod.fst hg
      have e2 : B1.del 0 0 0 g = B1.del 0 0 0 1 - 0 := congrArg (fun t => t.2.1) hg
      rw [hδ, hδ, if_pos t0, if_pos t0] at e1
      rw [hdel, hdel, if_pos t0, if_pos t0] at e2
      exact hK2 (by linear_combination e1 - e2)
    · obtain ⟨B2, hδ, hdel, hdbar⟩ : ∃ B2 : CechDolbeaultBicomplex K (fun _ _ _ => K),
          (∀ (p r s : ℕ) (x : K), B2.δ p r s x =
            if (p = 1 ∧ r = 0 ∧ s = 0) ∨ (p = 0 ∧ r = 1 ∧ s = 0) then x else 0) ∧
          (∀ (p r s : ℕ) (x : K), B2.del p r s x = if p = 1 ∧ r = 0 ∧ s = 0 then x else 0) ∧
          (∀ (p r s : ℕ) (x : K), B2.dbar p r s x = if p = 0 ∧ r = 1 ∧ s = 0 then x else 0) := by
        refine ⟨{ δ := fun p r s =>
                    if (p = 1 ∧ r = 0 ∧ s = 0) ∨ (p = 0 ∧ r = 1 ∧ s = 0) then LinearMap.id else 0
                  del := fun p r s => if p = 1 ∧ r = 0 ∧ s = 0 then LinearMap.id else 0
                  dbar := fun p r s => if p = 0 ∧ r = 1 ∧ s = 0 then LinearMap.id else 0
                  δ_sq := ?_
                  del_sq := ?_
                  dbar_sq := ?_
                  del_dbar_anticomm := ?_
                  δ_del_comm := ?_
                  δ_dbar_comm := ?_ }, ?_, ?_, ?_⟩
        · intro p r s x
          have h : ¬ ((p = 1 ∧ r = 0 ∧ s = 0) ∨ (p = 0 ∧ r = 1 ∧ s = 0)) ∨
              ¬ ((p + 1 = 1 ∧ r = 0 ∧ s = 0) ∨ (p + 1 = 0 ∧ r = 1 ∧ s = 0)) := by omega
          rcases h with h | h
          · rw [if_neg h]
            simp only [LinearMap.zero_apply, map_zero]
          · rw [if_neg h]
            simp only [LinearMap.zero_apply]
        · intro p r s x
          have h : ¬ (p = 1 ∧ r + 1 = 0 ∧ s = 0) := by omega
          rw [if_neg h]
          simp only [LinearMap.zero_apply]
        · intro p r s x
          have h : ¬ (p = 0 ∧ r = 1 ∧ s + 1 = 0) := by omega
          rw [if_neg h]
          simp only [LinearMap.zero_apply]
        · intro p r s x
          have h : ¬ (p = 1 ∧ r = 0 ∧ s + 1 = 0) := by omega
          have h' : ¬ (p = 1 ∧ r = 0 ∧ s = 0) ∨ ¬ (p = 0 ∧ r + 1 = 1 ∧ s = 0) := by omega
          rw [if_neg h]
          rcases h' with h' | h'
          · rw [if_neg h']
            simp only [LinearMap.zero_apply, map_zero, add_zero]
          · rw [if_neg h']
            simp only [LinearMap.zero_apply, add_zero]
        · intro p r s x
          have h : ¬ ((p = 1 ∧ r + 1 = 0 ∧ s = 0) ∨ (p = 0 ∧ r + 1 = 1 ∧ s = 0)) ∨
              ¬ (p = 1 ∧ r = 0 ∧ s = 0) := by omega
          have h' : ¬ (p + 1 = 1 ∧ r = 0 ∧ s = 0) ∨
              ¬ ((p = 1 ∧ r = 0 ∧ s = 0) ∨ (p = 0 ∧ r = 1 ∧ s = 0)) := by omega
          rcases h with h | h
          · rcases h' with h' | h'
            · rw [if_neg h, if_neg h']
              simp only [LinearMap.zero_apply]
            · rw [if_neg h, if_neg h']
              simp only [LinearMap.zero_apply, map_zero]
          · rcases h' with h' | h'
            · rw [if_neg h, if_neg h']
              simp only [LinearMap.zero_apply, map_zero]
            · rw [if_neg h, if_neg h']
              simp only [LinearMap.zero_apply, map_zero]
        · intro p r s x
          have h : ¬ ((p = 1 ∧ r = 0 ∧ s + 1 = 0) ∨ (p = 0 ∧ r = 1 ∧ s + 1 = 0)) := by omega
          have h' : ¬ (p + 1 = 0 ∧ r = 1 ∧ s = 0) := by omega
          rw [if_neg h, if_neg h']
          simp only [LinearMap.zero_apply]
        · intro p r s x
          show (if (p = 1 ∧ r = 0 ∧ s = 0) ∨ (p = 0 ∧ r = 1 ∧ s = 0) then
            (LinearMap.id : K →ₗ[K] K) else 0) x =
            if (p = 1 ∧ r = 0 ∧ s = 0) ∨ (p = 0 ∧ r = 1 ∧ s = 0) then x else 0
          split_ifs <;> rfl
        · intro p r s x
          show (if p = 1 ∧ r = 0 ∧ s = 0 then (LinearMap.id : K →ₗ[K] K) else 0) x =
            if p = 1 ∧ r = 0 ∧ s = 0 then x else 0
          split_ifs <;> rfl
        · intro p r s x
          show (if p = 0 ∧ r = 1 ∧ s = 0 then (LinearMap.id : K →ₗ[K] K) else 0) x =
            if p = 0 ∧ r = 1 ∧ s = 0 then x else 0
          split_ifs <;> rfl
      have q1 : ¬ ((1 : ℕ) = 0 ∧ (0 : ℕ) = 1 ∧ (0 : ℕ) = 0) := by decide
      have q2 : ((0 : ℕ) = 1 ∧ (1 : ℕ) = 0 ∧ (0 : ℕ) = 0) ∨
          ((0 : ℕ) = 0 ∧ (1 : ℕ) = 1 ∧ (0 : ℕ) = 0) := Or.inr ⟨rfl, rfl, rfl⟩
      have q3 : (1 : ℕ) = 1 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 := ⟨rfl, rfl, rfl⟩
      have q4 : ¬ ((0 : ℕ) = 1 ∧ (1 : ℕ) = 0 ∧ (0 : ℕ) = 0) := by decide
      have q5 : ((1 : ℕ) = 1 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) = 0) ∨
          ((1 : ℕ) = 0 ∧ (0 : ℕ) = 1 ∧ (0 : ℕ) = 0) := Or.inl ⟨rfl, rfl, rfl⟩
      have q6 : (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 ∧ (0 : ℕ) = 0 := ⟨rfl, rfl, rfl⟩
      have q7 : ¬ ((0 : ℕ) = 1 ∧ (0 : ℕ) = 0 ∧ (1 : ℕ) = 0) := by decide
      have r1 : ¬ (((2 : ℕ) = 1 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) = 0) ∨
          ((2 : ℕ) = 0 ∧ (0 : ℕ) = 1 ∧ (0 : ℕ) = 0)) := by decide
      have r2 : ¬ ((2 : ℕ) = 1 ∧ (0 : ℕ) = 0 ∧ (0 : ℕ) = 0) := by decide
      have r3 : ¬ ((2 : ℕ) = 0 ∧ (0 : ℕ) = 1 ∧ (0 : ℕ) = 0) := by decide
      have r4 : ¬ (((1 : ℕ) = 1 ∧ (1 : ℕ) = 0 ∧ (0 : ℕ) = 0) ∨
          ((1 : ℕ) = 0 ∧ (1 : ℕ) = 1 ∧ (0 : ℕ) = 0)) := by decide
      have r5 : ¬ ((1 : ℕ) = 0 ∧ (1 : ℕ) = 1 ∧ (0 : ℕ) = 0) := by decide
      have a1 : ∀ y : K, B2.δ 2 0 0 y = 0 := fun y => by rw [hδ, if_neg r1]
      have a2 : ∀ y : K, B2.del 2 0 0 y = 0 := fun y => by rw [hdel, if_neg r2]
      have a3 : ∀ y : K, B2.dbar 2 0 0 y = 0 := fun y => by rw [hdbar, if_neg r3]
      have b1 : ∀ y : K, B2.δ 1 1 0 y = 0 := fun y => by rw [hδ, if_neg r4]
      have b2 : ∀ y : K, B2.dbar 1 1 0 y = 0 := fun y => by rw [hdbar, if_neg r5]
      have hc : ((B2.δ 1 0 0 1, 0, 0, 0, 0, 0) : TotDR2 (fun _ _ _ => K)) ∈
          LinearMap.ker (totDR23 B2) := by
        rw [LinearMap.mem_ker]
        show ((B2.δ 2 0 0 (B2.δ 1 0 0 1), B2.del 2 0 0 (B2.δ 1 0 0 1) + B2.δ 1 1 0 0,
          B2.dbar 2 0 0 (B2.δ 1 0 0 1) + B2.δ 1 0 1 0, -B2.del 1 1 0 0 + B2.δ 0 2 0 0,
          -B2.dbar 1 1 0 0 - B2.del 1 0 1 0 + B2.δ 0 1 1 0, -B2.dbar 1 0 1 0 + B2.δ 0 0 2 0,
          B2.del 0 2 0 0, B2.dbar 0 2 0 0 + B2.del 0 1 1 0, B2.dbar 0 1 1 0 + B2.del 0 0 2 0,
          B2.dbar 0 0 2 0) : TotDR3 (fun _ _ _ => K)) = 0
        simp only [a1, a2, a3, map_zero, neg_zero, add_zero, sub_zero, Prod.mk_zero_zero]
      have hα : ((B2.del 1 0 0 1, 0) : TotDbar1 (fun _ _ _ => K)) ∈
          LinearMap.ker (totDbar12 B2) := by
        rw [LinearMap.mem_ker]
        show ((B2.δ 1 1 0 (B2.del 1 0 0 1), -B2.dbar 1 1 0 (B2.del 1 0 0 1) + B2.δ 0 1 1 0,
          B2.dbar 0 1 1 0) : TotDbar2 (fun _ _ _ => K)) = 0
        simp only [b1, b2, map_zero, neg_zero, add_zero, Prod.mk_zero_zero]
      refine ⟨B2, 1, 1, ?_, ?_, ?_, ⟨hc, ?_⟩, ⟨hα, ?_⟩⟩
      · rw [hdbar, if_neg q1]
      · rw [hδ, hdel, if_pos q2, if_pos q3]
      · rw [hdel, if_neg q4]
      · intro heq
        rw [Submodule.Quotient.mk_eq_zero] at heq
        obtain ⟨w, hw⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 heq)
        have e1 : B2.δ 1 0 0 w.1 = B2.δ 1 0 0 1 := congrArg Prod.fst hw
        have e2 : -B2.del 1 0 0 w.1 + B2.δ 0 1 0 w.2.1 = 0 := congrArg (fun t => t.2.1) hw
        have e5 : B2.dbar 0 1 0 w.2.1 + B2.del 0 0 1 w.2.2 = 0 :=
          congrArg (fun t => t.2.2.2.2.1) hw
        rw [hδ, hδ, if_pos q5, if_pos q5] at e1
        rw [hdel, hδ, if_pos q3, if_pos q2] at e2
        rw [hdbar, hdel, if_pos q6, if_neg q7] at e5
        exact one_ne_zero (by linear_combination -e1 - e2 + e5 : (1 : K) = 0)
      · intro heq
        rw [Submodule.Quotient.mk_eq_zero] at heq
        obtain ⟨t, ht⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 heq)
        have f1 : B2.δ 0 1 0 t = B2.del 1 0 0 1 := congrArg Prod.fst ht
        have f2 : B2.dbar 0 1 0 t = 0 := congrArg Prod.snd ht
        rw [hδ, hdel, if_pos q2, if_pos q3] at f1
        rw [hdbar, if_pos q6] at f2
        exact one_ne_zero (by linear_combination f2 - f1 : (1 : K) = 0)
