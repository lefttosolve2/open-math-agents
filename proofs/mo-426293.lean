import OMAStatements.S_mo_426293
import Mathlib

/-!
Part 1: from the quaternion relations one gets `JI = -K`, `IK = -J`, `KJ = -I`, so the
averaged form is invariant under `I, J, K`; the remaining identities follow from invariance,
symmetry and bilinearity. Part 2: the degree is `∑_{i < 2n} (-1) + (-2) = -2n - 2 ≠ 0`.
Part 3: left multiplication by `i, j, k` on the integer quaternions with the dot product.
-/

open OMA.S_mo_426293 in
theorem OMA.solution : type_of% @OMA.S_mo_426293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F V _ _ _ _ _ H g
    have I_neg : ∀ v, H.I (-v) = -H.I v := by
      intro v
      rw [← neg_one_smul F v, H.I_smul, neg_one_smul]
    have J_neg : ∀ v, H.J (-v) = -H.J v := by
      intro v
      rw [← neg_one_smul F v, H.J_smul, neg_one_smul]
    have K_neg : ∀ v, H.K (-v) = -H.K v := by
      intro v
      rw [← neg_one_smul F v, H.K_smul, neg_one_smul]
    have hJI : ∀ v, H.J (H.I v) = -H.K v := by
      intro v
      rw [← H.KI_eq_J (H.I v), H.I_sq, K_neg]
    have hIK : ∀ v, H.I (H.K v) = -H.J v := by
      intro v
      rw [← H.JK_eq_I (H.K v), H.K_sq, J_neg]
    have hKJ : ∀ v, H.K (H.J v) = -H.I v := by
      intro v
      rw [← H.IJ_eq_K (H.J v), H.J_sq, I_neg]
    have gnl : ∀ u v, g.eval (-u) v = -g.eval u v := by
      intro u v
      rw [← neg_one_smul F u, g.smul_left, neg_one_mul]
    have gnr : ∀ u v, g.eval u (-v) = -g.eval u v := by
      intro u v
      rw [g.symm u (-v), gnl, g.symm v u]
    have gnn : ∀ u v, g.eval (-u) (-v) = g.eval u v := by
      intro u v
      rw [gnl, gnr, neg_neg]
    have g00 : g.eval (0 : V) 0 = 0 := by
      have h := g.smul_left 0 (0 : V) 0
      rw [zero_smul, zero_mul] at h
      exact h
    have gnn0 : ∀ v, 0 ≤ g.eval v v := by
      intro v
      by_cases hv : v = 0
      · subst hv
        exact le_of_eq g00.symm
      · exact le_of_lt (g.pos_def v hv)
    have hsymm : ∀ u v, quatAvg H g u v = quatAvg H g v u := by
      intro u v
      show g.eval u v + g.eval (H.I u) (H.I v) + g.eval (H.J u) (H.J v) +
          g.eval (H.K u) (H.K v) =
        g.eval v u + g.eval (H.I v) (H.I u) + g.eval (H.J v) (H.J u) +
          g.eval (H.K v) (H.K u)
      rw [g.symm u v, g.symm (H.I u), g.symm (H.J u), g.symm (H.K u)]
    have hpos : ∀ v, v ≠ 0 → 0 < quatAvg H g v v := by
      intro v hv
      show 0 < g.eval v v + g.eval (H.I v) (H.I v) + g.eval (H.J v) (H.J v) +
          g.eval (H.K v) (H.K v)
      have h0 := g.pos_def v hv
      have h1 := gnn0 (H.I v)
      have h2 := gnn0 (H.J v)
      have h3 := gnn0 (H.K v)
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h0 h1) h2) h3
    have hI : ∀ u v, quatAvg H g (H.I u) (H.I v) = quatAvg H g u v := by
      intro u v
      simp only [quatAvg, H.I_sq, hJI, H.KI_eq_J, gnn]
      ring
    have hJ : ∀ u v, quatAvg H g (H.J u) (H.J v) = quatAvg H g u v := by
      intro u v
      simp only [quatAvg, H.IJ_eq_K, H.J_sq, hKJ, gnn]
      ring
    have hK : ∀ u v, quatAvg H g (H.K u) (H.K v) = quatAvg H g u v := by
      intro u v
      simp only [quatAvg, hIK, H.JK_eq_I, H.K_sq, gnn]
      ring
    have hnl : ∀ u v, quatAvg H g (-u) v = -quatAvg H g u v := by
      intro u v
      simp only [quatAvg, I_neg, J_neg, K_neg, gnl]
      ring
    have hnr : ∀ u v, quatAvg H g u (-v) = -quatAvg H g u v := by
      intro u v
      simp only [quatAvg, I_neg, J_neg, K_neg, gnr]
      ring
    refine ⟨hsymm, hpos, fun u v => ⟨hI u v, hJ u v, hK u v⟩, ?_, ?_, ?_⟩
    · intro u v
      refine ⟨?_, ?_, ?_⟩
      · show quatAvg H g (H.I u) v = -quatAvg H g (H.I v) u
        rw [← hI (H.I u) v, H.I_sq, hnl, hsymm u (H.I v)]
      · show quatAvg H g (H.J u) v = -quatAvg H g (H.J v) u
        rw [← hJ (H.J u) v, H.J_sq, hnl, hsymm u (H.J v)]
      · show quatAvg H g (H.K u) v = -quatAvg H g (H.K v) u
        rw [← hK (H.K u) v, H.K_sq, hnl, hsymm u (H.K v)]
    · intro u v
      refine ⟨?_, ?_, ?_, ?_⟩
      · show quatAvg H g (H.J (H.I u)) v = -quatAvg H g (H.K u) v
        rw [hJI, hnl]
      · show quatAvg H g (H.K (H.I u)) v = quatAvg H g (H.J u) v
        rw [H.KI_eq_J]
      · show quatAvg H g (H.J u) (H.I v) = -quatAvg H g (H.K u) v
        rw [← hI (H.J u) (H.I v), H.IJ_eq_K, H.I_sq, hnr]
      · show quatAvg H g (H.K u) (H.I v) = quatAvg H g (H.J u) v
        rw [← hI (H.K u) (H.I v), hIK, H.I_sq, hnl, hnr, neg_neg]
    · intro u hu
      show 0 < quatAvg H g (H.J u) (H.J u)
      rw [hJ]
      exact hpos u hu
  · intro H _ c₀ n
    have hd : detDeg (dualBundle (twistorNormal n)) = -(2 * (n : ℤ)) := by
      simp [detDeg, dualBundle, twistorNormal]
    have h2 : (twistorCanonicalClass c₀ n).2 = -(2 * (n : ℤ)) - 2 := by
      show detDeg (dualBundle (twistorNormal n)) + (-2) = -(2 * (n : ℤ)) - 2
      omega
    refine ⟨h2, ?_, ?_⟩
    · intro h
      have h3 := congrArg Prod.snd h
      have h4 : -(2 * (n : ℤ)) - 2 = 0 := h2.symm.trans h3
      omega
    · refine Prod.ext (add_zero (0 : H)) ?_
      show detDeg (dualBundle (twistorNormal n)) + (-2) = -(2 * (n : ℤ)) - 2
      omega
  · have hq : ∀ (x y : ℤ × ℤ × ℤ × ℤ), x.1 = y.1 → x.2.1 = y.2.1 → x.2.2.1 = y.2.2.1 →
        x.2.2.2 = y.2.2.2 → x = y :=
      fun x y h1 h2 h3 h4 => Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    exact ⟨⟨({ I := fun v => (-v.2.1, v.1, -v.2.2.2, v.2.2.1)
               J := fun v => (-v.2.2.1, v.2.2.2, v.1, -v.2.1)
               K := fun v => (-v.2.2.2, -v.2.2.1, v.2.1, v.1)
               I_add := fun u v => hq _ _
                 (by show -(u.2.1 + v.2.1) = -u.2.1 + -v.2.1; omega) rfl
                 (by show -(u.2.2.2 + v.2.2.2) = -u.2.2.2 + -v.2.2.2; omega) rfl
               J_add := fun u v => hq _ _
                 (by show -(u.2.2.1 + v.2.2.1) = -u.2.2.1 + -v.2.2.1; omega) rfl rfl
                 (by show -(u.2.1 + v.2.1) = -u.2.1 + -v.2.1; omega)
               K_add := fun u v => hq _ _
                 (by show -(u.2.2.2 + v.2.2.2) = -u.2.2.2 + -v.2.2.2; omega)
                 (by show -(u.2.2.1 + v.2.2.1) = -u.2.2.1 + -v.2.2.1; omega) rfl rfl
               I_smul := fun a v => hq _ _
                 (by show -(a * v.2.1) = a * -v.2.1; ring) rfl
                 (by show -(a * v.2.2.2) = a * -v.2.2.2; ring) rfl
               J_smul := fun a v => hq _ _
                 (by show -(a * v.2.2.1) = a * -v.2.2.1; ring) rfl rfl
                 (by show -(a * v.2.1) = a * -v.2.1; ring)
               K_smul := fun a v => hq _ _
                 (by show -(a * v.2.2.2) = a * -v.2.2.2; ring)
                 (by show -(a * v.2.2.1) = a * -v.2.2.1; ring) rfl rfl
               I_sq := fun v => hq _ _ rfl rfl rfl rfl
               J_sq := fun v => hq _ _ rfl rfl rfl rfl
               K_sq := fun v => hq _ _ rfl rfl rfl rfl
               IJ_eq_K := fun v => hq _ _ rfl rfl
                 (by show - -v.2.1 = v.2.1; omega) rfl
               JK_eq_I := fun v => hq _ _ rfl rfl rfl
                 (by show - -v.2.2.1 = v.2.2.1; omega)
               KI_eq_J := fun v => hq _ _ rfl
                 (by show - -v.2.2.2 = v.2.2.2; omega) rfl rfl } :
              HypercomplexSpace ℤ (ℤ × ℤ × ℤ × ℤ)),
            ({ eval := fun u v =>
                 u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2
               symm := fun u v => by
                 show u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2 =
                   v.1 * u.1 + v.2.1 * u.2.1 + v.2.2.1 * u.2.2.1 + v.2.2.2 * u.2.2.2
                 ring
               add_left := fun u₁ u₂ v => by
                 show (u₁.1 + u₂.1) * v.1 + (u₁.2.1 + u₂.2.1) * v.2.1 +
                     (u₁.2.2.1 + u₂.2.2.1) * v.2.2.1 + (u₁.2.2.2 + u₂.2.2.2) * v.2.2.2 =
                   (u₁.1 * v.1 + u₁.2.1 * v.2.1 + u₁.2.2.1 * v.2.2.1 + u₁.2.2.2 * v.2.2.2) +
                   (u₂.1 * v.1 + u₂.2.1 * v.2.1 + u₂.2.2.1 * v.2.2.1 + u₂.2.2.2 * v.2.2.2)
                 ring
               smul_left := fun a u v => by
                 show a * u.1 * v.1 + a * u.2.1 * v.2.1 + a * u.2.2.1 * v.2.2.1 +
                     a * u.2.2.2 * v.2.2.2 =
                   a * (u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2)
                 ring
               pos_def := fun v hv => by
                 show 0 < v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + v.2.2.2 * v.2.2.2
                 by_contra hneg
                 apply hv
                 have s1 := mul_self_nonneg v.1
                 have s2 := mul_self_nonneg v.2.1
                 have s3 := mul_self_nonneg v.2.2.1
                 have s4 := mul_self_nonneg v.2.2.2
                 have z1 : v.1 * v.1 = 0 := by linarith
                 have z2 : v.2.1 * v.2.1 = 0 := by linarith
                 have z3 : v.2.2.1 * v.2.2.1 = 0 := by linarith
                 have z4 : v.2.2.2 * v.2.2.2 = 0 := by linarith
                 exact hq v 0 (mul_self_eq_zero.mp z1) (mul_self_eq_zero.mp z2)
                   (mul_self_eq_zero.mp z3) (mul_self_eq_zero.mp z4) } :
              PosDefForm ℤ (ℤ × ℤ × ℤ × ℤ))⟩⟩
