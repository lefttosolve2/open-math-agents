import OMAStatements.S_mo_426293

namespace OMA.P_mo_426293

open OMA.S_mo_426293

section QuaternionicAlgebra

variable {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]

private lemma I_neg (H : HypercomplexSpace F V) (v : V) : H.I (-v) = -H.I v := by
  rw [← neg_one_smul F v, H.I_smul, neg_one_smul]

private lemma J_neg (H : HypercomplexSpace F V) (v : V) : H.J (-v) = -H.J v := by
  rw [← neg_one_smul F v, H.J_smul, neg_one_smul]

private lemma K_neg (H : HypercomplexSpace F V) (v : V) : H.K (-v) = -H.K v := by
  rw [← neg_one_smul F v, H.K_smul, neg_one_smul]

private lemma JI_eq_neg_K (H : HypercomplexSpace F V) (v : V) : H.J (H.I v) = -H.K v := by
  rw [← H.JK_eq_I, H.J_sq]

private lemma KJ_eq_neg_I (H : HypercomplexSpace F V) (v : V) : H.K (H.J v) = -H.I v := by
  rw [← H.KI_eq_J, H.K_sq]

private lemma IK_eq_neg_J (H : HypercomplexSpace F V) (v : V) : H.I (H.K v) = -H.J v := by
  rw [← H.IJ_eq_K, H.I_sq]

end QuaternionicAlgebra

section HyperhermitianMetric

variable {F V : Type} [CommRing F] [LinearOrder F] [IsOrderedRing F]
  [AddCommGroup V] [Module F V]

private lemma eval_neg_left (g : PosDefForm F V) (u v : V) :
    g.eval (-u) v = -g.eval u v := by
  rw [← neg_one_smul F u, g.smul_left, neg_one_mul]

private lemma eval_neg_right (g : PosDefForm F V) (u v : V) :
    g.eval u (-v) = -g.eval u v := by
  rw [g.symm, eval_neg_left, g.symm]

private lemma eval_neg_neg (g : PosDefForm F V) (u v : V) :
    g.eval (-u) (-v) = g.eval u v := by
  rw [eval_neg_left, eval_neg_right, neg_neg]

private lemma eval_zero_left (g : PosDefForm F V) (v : V) :
    g.eval 0 v = 0 := by
  rw [← zero_smul F (0 : V), g.smul_left, zero_mul]

private lemma eval_self_nonneg (g : PosDefForm F V) (v : V) :
    0 ≤ g.eval v v := by
  by_cases hv : v = 0
  · subst hv
    rw [eval_zero_left]
  · exact le_of_lt (g.pos_def v hv)

private lemma quatAvg_symm (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    quatAvg H g u v = quatAvg H g v u := by
  unfold quatAvg
  rw [g.symm u v, g.symm (H.I u) (H.I v), g.symm (H.J u) (H.J v), g.symm (H.K u) (H.K v)]

private lemma quatAvg_pos_def (H : HypercomplexSpace F V) (g : PosDefForm F V)
    (v : V) (hv : v ≠ 0) : 0 < quatAvg H g v v := by
  unfold quatAvg
  have h0 : 0 < g.eval v v := g.pos_def v hv
  have hI : 0 ≤ g.eval (H.I v) (H.I v) := eval_self_nonneg g (H.I v)
  have hJ : 0 ≤ g.eval (H.J v) (H.J v) := eval_self_nonneg g (H.J v)
  have hK : 0 ≤ g.eval (H.K v) (H.K v) := eval_self_nonneg g (H.K v)
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h0 hI) hJ) hK

private lemma quatAvg_I_inv (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    quatAvg H g (H.I u) (H.I v) = quatAvg H g u v := by
  unfold quatAvg
  rw [H.I_sq u, H.I_sq v, JI_eq_neg_K H u, JI_eq_neg_K H v, H.KI_eq_J u, H.KI_eq_J v,
    eval_neg_neg, eval_neg_neg]
  ring

private lemma quatAvg_J_inv (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    quatAvg H g (H.J u) (H.J v) = quatAvg H g u v := by
  unfold quatAvg
  rw [H.IJ_eq_K u, H.IJ_eq_K v, H.J_sq u, H.J_sq v, KJ_eq_neg_I H u, KJ_eq_neg_I H v,
    eval_neg_neg, eval_neg_neg]
  ring

private lemma quatAvg_K_inv (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    quatAvg H g (H.K u) (H.K v) = quatAvg H g u v := by
  unfold quatAvg
  rw [IK_eq_neg_J H u, IK_eq_neg_J H v, H.JK_eq_I u, H.JK_eq_I v, H.K_sq u, H.K_sq v,
    eval_neg_neg, eval_neg_neg]
  ring

private lemma quatAvg_neg_left (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    quatAvg H g (-u) v = -quatAvg H g u v := by
  unfold quatAvg
  rw [I_neg, J_neg, K_neg, eval_neg_left, eval_neg_left, eval_neg_left, eval_neg_left]
  ring

private lemma omegaI_skew (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    omegaI H g u v = -omegaI H g v u := by
  unfold omegaI
  rw [← quatAvg_I_inv H g (H.I u) v, H.I_sq u, quatAvg_neg_left, quatAvg_symm]

private lemma omegaJ_skew (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    omegaJ H g u v = -omegaJ H g v u := by
  unfold omegaJ
  rw [← quatAvg_J_inv H g (H.J u) v, H.J_sq u, quatAvg_neg_left, quatAvg_symm]

private lemma omegaK_skew (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    omegaK H g u v = -omegaK H g v u := by
  unfold omegaK
  rw [← quatAvg_K_inv H g (H.K u) v, H.K_sq u, quatAvg_neg_left, quatAvg_symm]

private lemma omegaJ_I_left (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    omegaJ H g (H.I u) v = -omegaK H g u v := by
  unfold omegaJ omegaK
  rw [JI_eq_neg_K, quatAvg_neg_left]

private lemma omegaK_I_left (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    omegaK H g (H.I u) v = omegaJ H g u v := by
  unfold omegaK omegaJ
  rw [H.KI_eq_J]

private lemma omegaJ_I_right (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    omegaJ H g u (H.I v) = -omegaK H g u v := by
  rw [omegaJ_skew, omegaJ_I_left, neg_neg, omegaK_skew]

private lemma omegaK_I_right (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    omegaK H g u (H.I v) = omegaJ H g u v := by
  rw [omegaK_skew, omegaK_I_left, omegaJ_skew, neg_neg]

private lemma omegaJ_nondeg (H : HypercomplexSpace F V) (g : PosDefForm F V)
    (u : V) (hu : u ≠ 0) : 0 < omegaJ H g u (H.J u) := by
  unfold omegaJ
  rw [quatAvg_J_inv]
  exact quatAvg_pos_def H g u hu

end HyperhermitianMetric

section TwistorCanonical

private lemma detDeg_dual_twistorNormal (n : ℕ) :
    detDeg (dualBundle (twistorNormal n)) = -(2 * (n : ℤ)) := by
  unfold detDeg dualBundle twistorNormal
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma twistorCanonicalClass_snd {H : Type} [AddCommGroup H] (c₀ : H) (n : ℕ) :
    (twistorCanonicalClass c₀ n).2 = -(2 * (n : ℤ)) - 2 := by
  unfold twistorCanonicalClass twistorPullback
  change detDeg (dualBundle (twistorNormal n)) + (-2 : ℤ) = -(2 * (n : ℤ)) - 2
  rw [detDeg_dual_twistorNormal]
  ring

private lemma twistorCanonicalClass_ne_zero {H : Type} [AddCommGroup H] (c₀ : H) (n : ℕ) :
    twistorCanonicalClass c₀ n ≠ 0 := by
  intro h
  have h2 : (twistorCanonicalClass c₀ n).2 = 0 := by
    rw [h]
    rfl
  rw [twistorCanonicalClass_snd] at h2
  omega

private lemma twistorCanonicalClass_zero {H : Type} [AddCommGroup H] (n : ℕ) :
    twistorCanonicalClass (0 : H) n = twistorPullback (-(2 * (n : ℤ)) - 2) := by
  apply Prod.ext
  · unfold twistorCanonicalClass twistorPullback
    change (0 : H) + 0 = 0
    exact add_zero 0
  · exact twistorCanonicalClass_snd (0 : H) n

end TwistorCanonical

section QuaternionicWitness

private def quatHypercomplex : HypercomplexSpace ℤ (ℤ × ℤ × ℤ × ℤ) where
  I := fun p => (-p.2.1, p.1, -p.2.2.2, p.2.2.1)
  J := fun p => (-p.2.2.1, p.2.2.2, p.1, -p.2.1)
  K := fun p => (-p.2.2.2, -p.2.2.1, p.2.1, p.1)
  I_add := by
    intro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> ring
  J_add := by
    intro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> ring
  K_add := by
    intro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> ring
  I_smul := by
    intro r ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.smul_mk, smul_eq_mul] <;> ring
  J_smul := by
    intro r ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.smul_mk, smul_eq_mul] <;> ring
  K_smul := by
    intro r ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.smul_mk, smul_eq_mul] <;> ring
  I_sq := by
    intro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.fst_neg, Prod.snd_neg]
  J_sq := by
    intro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.fst_neg, Prod.snd_neg]
  K_sq := by
    intro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.fst_neg, Prod.snd_neg]
  IJ_eq_K := by
    intro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
  JK_eq_I := by
    intro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
  KI_eq_J := by
    intro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring

private def quatPosDefForm : PosDefForm ℤ (ℤ × ℤ × ℤ × ℤ) where
  eval := fun p q =>
    p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2
  symm := by
    intro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩
    ring
  add_left := by
    intro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨a₃, b₃, c₃, d₃⟩
    change (a₁ + a₂) * a₃ + (b₁ + b₂) * b₃ + (c₁ + c₂) * c₃ + (d₁ + d₂) * d₃ =
      (a₁ * a₃ + b₁ * b₃ + c₁ * c₃ + d₁ * d₃) + (a₂ * a₃ + b₂ * b₃ + c₂ * c₃ + d₂ * d₃)
    ring
  smul_left := by
    intro r ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩
    change (r * a₁) * a₂ + (r * b₁) * b₂ + (r * c₁) * c₂ + (r * d₁) * d₂ =
      r * (a₁ * a₂ + b₁ * b₂ + c₁ * c₂ + d₁ * d₂)
    ring
  pos_def := by
    intro ⟨a, b, c, d⟩ hne
    have ha : 0 ≤ a * a := mul_self_nonneg a
    have hb : 0 ≤ b * b := mul_self_nonneg b
    have hc : 0 ≤ c * c := mul_self_nonneg c
    have hd : 0 ≤ d * d := mul_self_nonneg d
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · by_cases hc0 : c = 0
        · by_cases hd0 : d = 0
          · exfalso
            apply hne
            subst ha0; subst hb0; subst hc0; subst hd0
            rfl
          · have hdp : 0 < d * d := mul_self_pos.mpr hd0
            exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg ha hb) hc) hdp
        · have hcp : 0 < c * c := mul_self_pos.mpr hc0
          exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (add_nonneg ha hb) hcp) hd
      · have hbp : 0 < b * b := mul_self_pos.mpr hb0
        exact add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos ha hbp) hc) hd
    · have hap : 0 < a * a := mul_self_pos.mpr ha0
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hap hb) hc) hd

end QuaternionicWitness

end OMA.P_mo_426293

theorem OMA.solution : type_of% @OMA.S_mo_426293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F V _ _ _ _ _ H g
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_426293.quatAvg_symm H g
    · exact OMA.P_mo_426293.quatAvg_pos_def H g
    · intro u v
      exact ⟨OMA.P_mo_426293.quatAvg_I_inv H g u v,
             OMA.P_mo_426293.quatAvg_J_inv H g u v,
             OMA.P_mo_426293.quatAvg_K_inv H g u v⟩
    · intro u v
      exact ⟨OMA.P_mo_426293.omegaI_skew H g u v,
             OMA.P_mo_426293.omegaJ_skew H g u v,
             OMA.P_mo_426293.omegaK_skew H g u v⟩
    · intro u v
      exact ⟨OMA.P_mo_426293.omegaJ_I_left H g u v,
             OMA.P_mo_426293.omegaK_I_left H g u v,
             OMA.P_mo_426293.omegaJ_I_right H g u v,
             OMA.P_mo_426293.omegaK_I_right H g u v⟩
    · exact OMA.P_mo_426293.omegaJ_nondeg H g
  · intro H _ c₀ n
    exact ⟨OMA.P_mo_426293.twistorCanonicalClass_snd c₀ n,
           OMA.P_mo_426293.twistorCanonicalClass_ne_zero c₀ n,
           OMA.P_mo_426293.twistorCanonicalClass_zero n⟩
  · exact ⟨⟨OMA.P_mo_426293.quatHypercomplex, OMA.P_mo_426293.quatPosDefForm⟩⟩
