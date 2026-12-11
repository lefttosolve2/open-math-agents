-- Upstream: statements/mo-311578.lean (declaration OMA.S_mo_311578.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_311578
import Mathlib

open OMA.S_mo_311578

namespace SB311578

variable (G : AbGroup)

lemma neg_add_self' (a : G.carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

lemma neg_unique' {a b : G.carrier} (h : G.add a b = G.zero) : b = G.neg a := by
  calc b = G.add G.zero b := (G.zero_add b).symm
    _ = G.add (G.add (G.neg a) a) b := by rw [neg_add_self']
    _ = G.add (G.neg a) (G.add a b) := G.add_assoc _ _ _
    _ = G.add (G.neg a) G.zero := by rw [h]
    _ = G.neg a := G.add_zero _

lemma neg_add' (x y : G.carrier) : G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  apply neg_unique'
  have e : G.add (G.add x y) (G.add (G.neg x) (G.neg y)) = G.add (G.add x (G.neg x)) (G.add y (G.neg y)) := by
    conv_lhs => rw [G.add_assoc, ← G.add_assoc y, G.add_comm y (G.neg x), G.add_assoc (G.neg x), ← G.add_assoc x]
  rw [e, G.add_neg, G.add_neg, G.zero_add]

lemma bi_left (I : G.carrier → G.carrier → Int) (h : IsBiadditive G I) (b y : G.carrier) :
    I (G.neg b) y = -I b y := by
  have h0 : I G.zero y = 0 := by
    have := h.1 G.zero G.zero y
    rw [G.zero_add] at this; linarith
  have := h.1 b (G.neg b) y
  rw [G.add_neg, h0] at this; linarith

lemma bi_right (I : G.carrier → G.carrier → Int) (h : IsBiadditive G I) (x b : G.carrier) :
    I x (G.neg b) = -I x b := by
  have h0 : I x G.zero = 0 := by
    have := h.2 x G.zero G.zero
    rw [G.zero_add] at this; linarith
  have := h.2 x b (G.neg b)
  rw [G.add_neg, h0] at this; linarith

lemma bi_expand (I : G.carrier → G.carrier → Int) (h : IsBiadditive G I) (a b c d : G.carrier) :
    I (G.add a (G.neg b)) (G.add c (G.neg d)) = I a c - I a d - I b c + I b d := by
  rw [h.1, h.2, h.2, bi_left G I h, bi_left G I h, bi_right G I h, bi_right G I h]
  ring

end SB311578

open SB311578

theorem OMA.solution : type_of% @OMA.S_mo_311578.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G chi
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [beauvillePair]
      rw [G.add_comm x y]; ring
    · intro x y chiD chiDD' chiInter h1 h2 h3
      simp only [beauvillePair]
      linarith
    · intro hq
      refine ⟨?_, ?_⟩
      · intro x1 x2 y
        simp only [beauvillePair]
        rw [neg_add' G (G.add x1 x2) y, neg_add' G x1 x2, neg_add' G x1 y, neg_add' G x2 y]
        have := hq (G.neg x1) (G.neg x2) (G.neg y)
        linarith
      · intro x y1 y2
        simp only [beauvillePair]
        rw [neg_add' G x (G.add y1 y2), neg_add' G y1 y2, neg_add' G x y1, neg_add' G x y2]
        rw [G.add_comm (G.neg x) (G.add (G.neg y1) (G.neg y2)), G.add_comm (G.neg x) (G.neg y1),
          G.add_comm (G.neg x) (G.neg y2)]
        have := hq (G.neg y1) (G.neg y2) (G.neg x)
        linarith
  · intro G I_alg I_top V ha ht hV hagree x y
    obtain ⟨a, b, hVa, hVb, rfl⟩ := hV x
    obtain ⟨c, d, hVc, hVd, rfl⟩ := hV y
    rw [bi_expand G I_alg ha, bi_expand G I_top ht, hagree a c hVa hVc, hagree a d hVa hVd,
      hagree b c hVb hVc, hagree b d hVb hVd]
  · intro a1 b1 a2 b2 c1 d1 c2 d2
    have e : complexBasisDet4 a1 b1 a2 b2 c1 d1 c2 d2 =
        detCRe a1 b1 a2 b2 c1 d1 c2 d2 * detCRe a1 b1 a2 b2 c1 d1 c2 d2 +
        detCIm a1 b1 a2 b2 c1 d1 c2 d2 * detCIm a1 b1 a2 b2 c1 d1 c2 d2 := by
      simp only [complexBasisDet4, det3, detCRe, detCIm]; ring
    refine ⟨e, fun h => ?_⟩
    rw [e]
    rcases h with h | h
    · have := mul_self_pos.mpr h
      nlinarith [mul_self_nonneg (detCIm a1 b1 a2 b2 c1 d1 c2 d2)]
    · have := mul_self_pos.mpr h
      nlinarith [mul_self_nonneg (detCRe a1 b1 a2 b2 c1 d1 c2 d2)]
  · refine ⟨fun d1 d2 => ?_, fun p1 p2 => ?_⟩
    · show chiP2 0 - chiP2 (-d1) - chiP2 (-d2) + chiP2 (-(d1 + d2)) = d1 * d2
      have e : ∀ x : ℤ, chiP2 x * 2 = (x + 1) * (x + 2) := by
        intro x
        have hd : (2 : ℤ) ∣ (x + 1) * (x + 2) := by
          have := Int.even_mul_succ_self (x + 1)
          rw [show x + 1 + 1 = x + 2 by ring] at this
          exact this.two_dvd
        exact Int.ediv_mul_cancel hd
      have h2 : 2 * (chiP2 0 - chiP2 (-d1) - chiP2 (-d2) + chiP2 (-(d1 + d2))) = 2 * (d1 * d2) := by
        linear_combination e 0 - e (-d1) - e (-d2) + e (-(d1 + d2))
      exact mul_left_cancel₀ two_ne_zero h2
    · show chiP1P1 (0, 0) - chiP1P1 (-p1.1, -p1.2) - chiP1P1 (-p2.1, -p2.2)
          + chiP1P1 (-(p1.1 + p2.1), -(p1.2 + p2.2)) = p1.1 * p2.2 + p1.2 * p2.1
      simp only [chiP1P1]; ring
