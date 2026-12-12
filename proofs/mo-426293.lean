import OMAStatements.S_mo_426293
import Mathlib

-- Credit: @pankajarm

namespace OMA.X426293

open OMA.S_mo_426293

section general

variable {F V : Type} [CommRing F] [LinearOrder F] [IsOrderedRing F]
  [AddCommGroup V] [Module F V] (H : HypercomplexSpace F V) (g : PosDefForm F V)

theorem g_zero_left (v : V) : g.eval 0 v = 0 := by
  have := g.add_left 0 0 v
  simp only [add_zero] at this
  linear_combination -this

theorem g_neg_left (u v : V) : g.eval (-u) v = -g.eval u v := by
  have := g.add_left u (-u) v
  rw [add_neg_cancel, g_zero_left] at this
  linear_combination -this

theorem g_neg_right (u v : V) : g.eval u (-v) = -g.eval u v := by
  rw [g.symm, g_neg_left, g.symm]

theorem g_neg_neg (u v : V) : g.eval (-u) (-v) = g.eval u v := by
  rw [g_neg_left, g_neg_right, neg_neg]

theorem g_nonneg (v : V) : 0 ≤ g.eval v v := by
  by_cases h : v = 0
  · rw [h, g_zero_left]
  · exact le_of_lt (g.pos_def v h)

theorem I_neg (v : V) : H.I (-v) = -H.I v := by
  have := H.I_add v (-v)
  have h0 : H.I 0 = 0 := by
    have := H.I_add 0 0
    simp only [add_zero] at this
    exact left_eq_add.mp this
  rw [add_neg_cancel, h0] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem J_neg (v : V) : H.J (-v) = -H.J v := by
  have := H.J_add v (-v)
  have h0 : H.J 0 = 0 := by
    have := H.J_add 0 0
    simp only [add_zero] at this
    exact left_eq_add.mp this
  rw [add_neg_cancel, h0] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem K_neg (v : V) : H.K (-v) = -H.K v := by
  have := H.K_add v (-v)
  have h0 : H.K 0 = 0 := by
    have := H.K_add 0 0
    simp only [add_zero] at this
    exact left_eq_add.mp this
  rw [add_neg_cancel, h0] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem KJ (v : V) : H.K (H.J v) = -H.I v := by
  rw [← H.KI_eq_J, H.K_sq]

theorem JI (v : V) : H.J (H.I v) = -H.K v := by
  rw [← H.JK_eq_I, H.J_sq]

theorem IK (v : V) : H.I (H.K v) = -H.J v := by
  rw [← H.IJ_eq_K, H.I_sq]

theorem h_symm (u v : V) : quatAvg H g u v = quatAvg H g v u := by
  simp only [quatAvg]
  rw [g.symm u, g.symm (H.I u), g.symm (H.J u), g.symm (H.K u)]

theorem h_neg_left (u v : V) : quatAvg H g (-u) v = -quatAvg H g u v := by
  simp only [quatAvg, I_neg, J_neg, K_neg, g_neg_left]
  ring

theorem h_neg_right (u v : V) : quatAvg H g u (-v) = -quatAvg H g u v := by
  rw [h_symm, h_neg_left, h_symm]

theorem h_pos (v : V) (hv : v ≠ 0) : 0 < quatAvg H g v v := by
  simp only [quatAvg]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (g.pos_def v hv) (g_nonneg g (H.I v))) (g_nonneg g (H.J v))) (g_nonneg g (H.K v))

theorem h_I (u v : V) : quatAvg H g (H.I u) (H.I v) = quatAvg H g u v := by
  simp only [quatAvg, H.I_sq, JI, H.KI_eq_J, g_neg_neg]
  ring

theorem h_J (u v : V) : quatAvg H g (H.J u) (H.J v) = quatAvg H g u v := by
  simp only [quatAvg, H.IJ_eq_K, H.J_sq, KJ, g_neg_neg]
  ring

theorem h_K (u v : V) : quatAvg H g (H.K u) (H.K v) = quatAvg H g u v := by
  simp only [quatAvg, IK, H.JK_eq_I, H.K_sq, g_neg_neg]
  ring

theorem oI_skew (u v : V) : omegaI H g u v = -omegaI H g v u := by
  simp only [omegaI]
  rw [← h_I H g (H.I u) v, H.I_sq, h_neg_left, h_symm]

theorem oJ_skew (u v : V) : omegaJ H g u v = -omegaJ H g v u := by
  simp only [omegaJ]
  rw [← h_J H g (H.J u) v, H.J_sq, h_neg_left, h_symm]

theorem oK_skew (u v : V) : omegaK H g u v = -omegaK H g v u := by
  simp only [omegaK]
  rw [← h_K H g (H.K u) v, H.K_sq, h_neg_left, h_symm]

theorem cbil (u v : V) :
    omegaJ H g (H.I u) v = -omegaK H g u v ∧
    omegaK H g (H.I u) v = omegaJ H g u v ∧
    omegaJ H g u (H.I v) = -omegaK H g u v ∧
    omegaK H g u (H.I v) = omegaJ H g u v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [omegaJ, omegaK]
    rw [JI, h_neg_left]
  · simp only [omegaJ, omegaK]
    rw [H.KI_eq_J]
  · simp only [omegaJ, omegaK]
    rw [← h_I H g (H.J u), H.IJ_eq_K, H.I_sq, h_neg_right]
  · simp only [omegaJ, omegaK]
    rw [← h_I H g (H.K u), IK, H.I_sq, h_neg_right, h_neg_left, neg_neg]

theorem nondeg (u : V) (hu : u ≠ 0) : 0 < omegaJ H g u (H.J u) := by
  simp only [omegaJ]
  rw [h_J]
  exact h_pos H g u hu

end general

theorem part2 {H : Type} [AddCommGroup H] (c₀ : H) (n : ℕ) :
    (twistorCanonicalClass c₀ n).2 = -(2 * (n : ℤ)) - 2 ∧
    twistorCanonicalClass c₀ n ≠ 0 ∧
    twistorCanonicalClass (0 : H) n = twistorPullback (-(2 * (n : ℤ)) - 2) := by
  have e : ∀ c : H, (twistorCanonicalClass c n).2 = -(2 * (n : ℤ)) - 2 := by
    intro c
    simp [twistorCanonicalClass, detDeg, dualBundle, twistorNormal, twistorPullback]
    ring
  refine ⟨e c₀, ?_, ?_⟩
  · intro h
    have := e c₀
    rw [h] at this
    simp only [Prod.snd_zero] at this
    omega
  · refine Prod.ext ?_ ?_
    · simp [twistorCanonicalClass, twistorPullback]
    · rw [e 0]
      rfl

def wI (v : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := (-v.2.1, v.1, -v.2.2.2, v.2.2.1)
def wJ (v : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := (-v.2.2.1, v.2.2.2, v.1, -v.2.1)
def wK (v : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ := (-v.2.2.2, -v.2.2.1, v.2.1, v.1)

def wH : HypercomplexSpace ℤ (ℤ × ℤ × ℤ × ℤ) where
  I := wI
  J := wJ
  K := wK
  I_add := by intro u v; simp only [wI, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ext <;> simp <;> ring
  J_add := by intro u v; simp only [wJ, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ext <;> simp <;> ring
  K_add := by intro u v; simp only [wK, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ext <;> simp <;> ring
  I_smul := by intro a v; simp only [wI, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]; ext <;> simp
  J_smul := by intro a v; simp only [wJ, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]; ext <;> simp
  K_smul := by intro a v; simp only [wK, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]; ext <;> simp
  I_sq := by intro v; ext <;> simp [wI]
  J_sq := by intro v; ext <;> simp [wJ]
  K_sq := by intro v; ext <;> simp [wK]
  IJ_eq_K := by intro v; ext <;> simp [wI, wJ, wK]
  JK_eq_I := by intro v; ext <;> simp [wI, wJ, wK]
  KI_eq_J := by intro v; ext <;> simp [wI, wJ, wK]

def wG : PosDefForm ℤ (ℤ × ℤ × ℤ × ℤ) where
  eval u v := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2
  symm := by intro u v; ring
  add_left := by intro u₁ u₂ v; simp only [Prod.fst_add, Prod.snd_add]; ring
  smul_left := by intro a u v; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  pos_def := by
    rintro ⟨a, b, c, d⟩ hv
    simp only
    by_contra h
    push_neg at h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    exact hv (by simp [ha, hb, hc, hd])

end OMA.X426293

theorem OMA.solution : type_of% @OMA.S_mo_426293.main :=
  ⟨fun H g => ⟨OMA.X426293.h_symm H g, OMA.X426293.h_pos H g,
      fun u v => ⟨OMA.X426293.h_I H g u v, OMA.X426293.h_J H g u v, OMA.X426293.h_K H g u v⟩,
      fun u v => ⟨OMA.X426293.oI_skew H g u v, OMA.X426293.oJ_skew H g u v,
        OMA.X426293.oK_skew H g u v⟩,
      OMA.X426293.cbil H g, OMA.X426293.nondeg H g⟩,
    fun c₀ n => OMA.X426293.part2 c₀ n,
    ⟨(OMA.X426293.wH, OMA.X426293.wG)⟩⟩
