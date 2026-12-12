import OMAStatements.S_mo_426293
import Mathlib
namespace OMA.S_mo_426293

section
variable {F V : Type} [CommRing F] [LinearOrder F] [IsOrderedRing F] [AddCommGroup V] [Module F V]
  (H : HypercomplexSpace F V) (g : PosDefForm F V)

theorem g_neg_left (u v : V) : g.eval (-u) v = -g.eval u v := by
  rw [← neg_one_smul F u, g.smul_left]; ring

theorem g_neg_right (u v : V) : g.eval u (-v) = -g.eval u v := by
  rw [g.symm, g_neg_left, g.symm]

theorem g_zero_left (v : V) : g.eval 0 v = 0 := by
  rw [← zero_smul F (0 : V), g.smul_left]; ring

theorem g_self_nonneg (v : V) : 0 ≤ g.eval v v := by
  by_cases hv : v = 0
  · rw [hv, g_zero_left]
  · exact (g.pos_def v hv).le

theorem I_neg (v : V) : H.I (-v) = -H.I v := by
  rw [← neg_one_smul F v, H.I_smul, neg_one_smul]
theorem J_neg (v : V) : H.J (-v) = -H.J v := by
  rw [← neg_one_smul F v, H.J_smul, neg_one_smul]
theorem K_neg (v : V) : H.K (-v) = -H.K v := by
  rw [← neg_one_smul F v, H.K_smul, neg_one_smul]
theorem J_zero : H.J (0 : V) = 0 := by
  have := H.J_smul 0 0
  simpa using this

theorem JI (v : V) : H.J (H.I v) = -H.K v := by
  rw [← H.KI_eq_J, H.I_sq, K_neg]
theorem IK (v : V) : H.I (H.K v) = -H.J v := by
  rw [← H.JK_eq_I, H.K_sq, J_neg]
theorem KJ (v : V) : H.K (H.J v) = -H.I v := by
  rw [← H.IJ_eq_K, H.J_sq, I_neg]

theorem qa_neg_left (u v : V) : quatAvg H g (-u) v = -quatAvg H g u v := by
  simp only [quatAvg, I_neg, J_neg, K_neg, g_neg_left]; ring

theorem qa_neg_right (u v : V) : quatAvg H g u (-v) = -quatAvg H g u v := by
  simp only [quatAvg, I_neg, J_neg, K_neg, g_neg_right]; ring

theorem qa_symm (u v : V) : quatAvg H g u v = quatAvg H g v u := by
  simp only [quatAvg, g.symm u v, g.symm (H.I u), g.symm (H.J u), g.symm (H.K u)]

theorem qa_I (u v : V) : quatAvg H g (H.I u) (H.I v) = quatAvg H g u v := by
  simp only [quatAvg, H.I_sq, JI, H.KI_eq_J, g_neg_left, g_neg_right]; ring
theorem qa_J (u v : V) : quatAvg H g (H.J u) (H.J v) = quatAvg H g u v := by
  simp only [quatAvg, H.IJ_eq_K, H.J_sq, KJ, g_neg_left, g_neg_right]; ring
theorem qa_K (u v : V) : quatAvg H g (H.K u) (H.K v) = quatAvg H g u v := by
  simp only [quatAvg, IK, H.JK_eq_I, H.K_sq, g_neg_left, g_neg_right]; ring
end

end OMA.S_mo_426293

open OMA.S_mo_426293 in
/-- Derive the quaternion relations JI = -K, IK = -J, KJ = -I from the axioms; the averaged form is then symmetric, positive and invariant, and the fundamental forms are skew with the stated I-twisting; the twistor degree is a finite sum; quaternion multiplication on Z^4 gives the example. -/
theorem OMA.solution : type_of% @OMA.S_mo_426293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F V _ _ _ _ _ H g
    refine ⟨qa_symm H g, ?_, fun u v => ⟨qa_I H g u v, qa_J H g u v, qa_K H g u v⟩, ?_, ?_, ?_⟩
    · intro v hv
      simp only [quatAvg]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (g.pos_def v hv) (g_self_nonneg g _)) (g_self_nonneg g _)) (g_self_nonneg g _)
    · intro u v
      simp only [omegaI, omegaJ, omegaK]
      refine ⟨?_, ?_, ?_⟩
      · rw [← qa_I H g (H.I u) v, H.I_sq, qa_neg_left, qa_symm]
      · rw [← qa_J H g (H.J u) v, H.J_sq, qa_neg_left, qa_symm]
      · rw [← qa_K H g (H.K u) v, H.K_sq, qa_neg_left, qa_symm]
    · intro u v
      simp only [omegaJ, omegaK]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [JI, qa_neg_left]
      · rw [H.KI_eq_J]
      · rw [← qa_I H g (H.J u) (H.I v), H.IJ_eq_K, H.I_sq, qa_neg_right]
      · rw [← qa_I H g (H.K u) (H.I v), IK, H.I_sq, qa_neg_left, qa_neg_right, neg_neg]
    · intro u hu
      simp only [omegaJ]
      have hJ : H.J u ≠ 0 := by
        intro h
        have := H.J_sq u
        rw [h, J_zero] at this
        exact hu (neg_eq_zero.mp this.symm)
      simp only [quatAvg]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (g.pos_def _ hJ) (g_self_nonneg g _)) (g_self_nonneg g _)) (g_self_nonneg g _)
  · intro Hh _ c₀ n
    have h2 : ∀ c : Hh, (twistorCanonicalClass c n).2 = -(2 * (n : ℤ)) - 2 := by
      intro c
      simp [twistorCanonicalClass, twistorPullback, detDeg, dualBundle, twistorNormal]
      ring
    refine ⟨h2 c₀, ?_, ?_⟩
    · intro h
      have := congrArg Prod.snd h
      rw [h2 c₀] at this
      simp at this
      omega
    · ext
      · simp [twistorCanonicalClass, twistorPullback]
      · rw [h2 0]; simp [twistorPullback]
  · refine ⟨⟨
      { I := fun v => (-v.2.1, v.1, -v.2.2.2, v.2.2.1)
        J := fun v => (-v.2.2.1, v.2.2.2, v.1, -v.2.1)
        K := fun v => (-v.2.2.2, -v.2.2.1, v.2.1, v.1)
        I_add := by intro u v; simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]
        J_add := by intro u v; simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]
        K_add := by intro u v; simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]
        I_smul := by intro a v; simp
        J_smul := by intro a v; simp
        K_smul := by intro a v; simp
        I_sq := by intro v; ext <;> simp
        J_sq := by intro v; ext <;> simp
        K_sq := by intro v; ext <;> simp
        IJ_eq_K := by intro v; simp
        JK_eq_I := by intro v; simp
        KI_eq_J := by intro v; simp },
      { eval := fun u v => u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2
        symm := by intro u v; ring
        add_left := by intro u₁ u₂ v; simp only [Prod.fst_add, Prod.snd_add]; ring
        smul_left := by intro a u v; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        pos_def := by
          rintro ⟨a, b, c, d⟩ hv
          simp only
          by_contra hle
          rw [not_lt] at hle
          have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
          have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
          have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
          have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
          subst ha hb hc hd
          exact hv rfl }⟩⟩
