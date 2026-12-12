import OMAStatements.S_mo_426293
import Mathlib.Tactic

open OMA.S_mo_426293

namespace OMA.P_mo_426293

section

variable {F V : Type} [CommRing F] [LinearOrder F] [IsOrderedRing F]
  [AddCommGroup V] [Module F V]

lemma map_neg_of_smul (T : V → V) (hT : ∀ (a : F) u, T (a • u) = a • T u)
    (u : V) : T (-u) = -T u := by
  simpa only [neg_one_smul] using hT (-1) u

lemma eval_neg_left (g : PosDefForm F V) (u v : V) : g.eval (-u) v = -g.eval u v := by
  simpa only [neg_one_smul, neg_one_mul] using g.smul_left (-1) u v

lemma eval_neg_neg (g : PosDefForm F V) (u v : V) : g.eval (-u) (-v) = g.eval u v := by
  rw [eval_neg_left, g.symm u (-v), eval_neg_left, neg_neg, g.symm v u]

lemma avg_neg_left (H : HypercomplexSpace F V) (g : PosDefForm F V) (u v : V) :
    quatAvg H g (-u) v = -quatAvg H g u v := by
  simp only [quatAvg, map_neg_of_smul H.I H.I_smul, map_neg_of_smul H.J H.J_smul,
    map_neg_of_smul H.K H.K_smul, eval_neg_left, neg_add_rev]
  ac_rfl

lemma skew_of_invariant (H : HypercomplexSpace F V) (g : PosDefForm F V)
    (T : V → V) (hsq : ∀ u, T (T u) = -u)
    (hs : ∀ u v, quatAvg H g u v = quatAvg H g v u)
    (hinv : ∀ u v, quatAvg H g (T u) (T v) = quatAvg H g u v)
    (u v : V) : quatAvg H g (T u) v = -quatAvg H g (T v) u := by
  calc
    quatAvg H g (T u) v = quatAvg H g (T (T u)) (T v) := (hinv (T u) v).symm
    _ = -quatAvg H g (T v) u := by rw [hsq, avg_neg_left, hs u (T v)]

end

abbrev Z4 := ℤ × ℤ × ℤ × ℤ

def zI (u : Z4) : Z4 := (-u.2.1, u.1, -u.2.2.2, u.2.2.1)
def zJ (u : Z4) : Z4 := (-u.2.2.1, u.2.2.2, u.1, -u.2.1)
def zK (u : Z4) : Z4 := (-u.2.2.2, -u.2.2.1, u.2.1, u.1)
def dot (u v : Z4) : ℤ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

def integerSpace : HypercomplexSpace ℤ Z4 := by
  refine ⟨zI, zJ, zK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals simp [Prod.ext_iff, zI, zJ, zK] <;> ring <;> simp

def integerForm : PosDefForm ℤ Z4 where
  eval := dot
  symm u v := by unfold dot; ring
  add_left u w v := by simp [dot] <;> ring
  smul_left a u v := by simp [dot] <;> ring
  pos_def u hu := by
    rcases u with ⟨a, b, c, d⟩
    change 0 < a * a + b * b + c * c + d * d
    by_contra hn
    have hsum := le_of_not_gt hn
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    apply hu
    simp [ha, hb, hc, hd]

end OMA.P_mo_426293

open OMA.P_mo_426293

theorem OMA.solution : type_of% @OMA.S_mo_426293.main := by
  refine ⟨?_, ?_, ⟨integerSpace, integerForm⟩⟩
  · intro F V _ _ _ _ _ H g
    have hji (u : V) : H.J (H.I u) = -H.K u := by
      simpa only [H.I_sq, map_neg_of_smul H.K H.K_smul] using (H.KI_eq_J (H.I u)).symm
    have hkj (u : V) : H.K (H.J u) = -H.I u := by
      simpa only [H.J_sq, map_neg_of_smul H.I H.I_smul] using (H.IJ_eq_K (H.J u)).symm
    have hik (u : V) : H.I (H.K u) = -H.J u := by
      simpa only [H.K_sq, map_neg_of_smul H.J H.J_smul] using (H.JK_eq_I (H.K u)).symm
    have hs (u v : V) : quatAvg H g u v = quatAvg H g v u := by
      unfold quatAvg
      rw [g.symm u v, g.symm (H.I u) (H.I v), g.symm (H.J u) (H.J v), g.symm (H.K u) (H.K v)]
    have hp (v : V) (hv : v ≠ 0) : 0 < quatAvg H g v v := by
      have nonneg (w : V) : 0 ≤ g.eval w w := by
        by_cases hw : w = 0
        · have hz := g.smul_left 0 w w
          simpa [hw] using hz.ge
        · exact (g.pos_def w hw).le
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (g.pos_def v hv)
          (nonneg (H.I v))) (nonneg (H.J v))) (nonneg (H.K v))
    have hi (u v : V) : quatAvg H g (H.I u) (H.I v) = quatAvg H g u v := by
      simp only [quatAvg, H.I_sq, hji, H.KI_eq_J, eval_neg_neg]
      ac_rfl
    have hj (u v : V) : quatAvg H g (H.J u) (H.J v) = quatAvg H g u v := by
      simp only [quatAvg, H.J_sq, hkj, H.IJ_eq_K, eval_neg_neg]
      ac_rfl
    have hk (u v : V) : quatAvg H g (H.K u) (H.K v) = quatAvg H g u v := by
      simp only [quatAvg, H.K_sq, hik, H.JK_eq_I, eval_neg_neg]
      ac_rfl
    have sj (u v : V) : omegaJ H g u v = -omegaJ H g v u :=
      skew_of_invariant H g H.J H.J_sq hs hj u v
    have sk (u v : V) : omegaK H g u v = -omegaK H g v u :=
      skew_of_invariant H g H.K H.K_sq hs hk u v
    have jI (u v : V) : omegaJ H g (H.I u) v = -omegaK H g u v := by
      simp only [omegaJ, omegaK, hji, avg_neg_left]
    have kI (u v : V) : omegaK H g (H.I u) v = omegaJ H g u v := by
      simp only [omegaK, omegaJ, H.KI_eq_J]
    refine ⟨hs, hp, fun u v => ⟨hi u v, hj u v, hk u v⟩, fun u v =>
      ⟨skew_of_invariant H g H.I H.I_sq hs hi u v, sj u v, sk u v⟩, ?_, ?_⟩
    · intro u v
      refine ⟨jI u v, kI u v, ?_, ?_⟩
      · rw [sj u (H.I v), jI v u, neg_neg, sk v u]
      · rw [sk u (H.I v), kI v u, ← sj u v]
    · intro u hu
      apply hp
      intro hz
      have h0 : H.J 0 = 0 := by simpa only [zero_smul] using H.J_smul 0 u
      have hsq := H.J_sq u
      rw [hz, h0] at hsq
      exact hu (neg_eq_zero.mp hsq.symm)
  · intro H _ c n
    have hdegree : detDeg (dualBundle (twistorNormal n)) = -(2 * (n : ℤ)) := by
      simp [detDeg, dualBundle, twistorNormal]
    have hclass (d : H) : twistorCanonicalClass d n = (d, -(2 * (n : ℤ)) - 2) := by
      simp [twistorCanonicalClass, twistorPullback, hdegree, sub_eq_add_neg]
    refine ⟨congrArg Prod.snd (hclass c), ?_, hclass 0⟩
    intro he
    have hzero : -(2 * (n : ℤ)) - 2 = 0 :=
      (congrArg Prod.snd (hclass c)).symm.trans (congrArg Prod.snd he)
    have hn : 0 ≤ (n : ℤ) := by positivity
    linarith
