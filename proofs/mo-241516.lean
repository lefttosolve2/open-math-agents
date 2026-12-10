import OMAStatements.S_mo_241516
import Mathlib

-- Problem: mo-241516
-- Upstream: https://mathoverflow.net/questions/241516
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_241516
open OMA.S_mo_241516

theorem chiSheaf_curve {A1 A2 : Type} (Y : ThreefoldChow A1 A2) (hY : IsThreefoldChow Y)
    (E : ChernChar A1 A2) (h0 : E.ch0 = 0) (h1 : E.ch1 = Y.zero1) :
    chiSheaf Y E = 1 / 2 * Y.mul12 Y.c1Y E.ch2 + E.ch3 := by
  obtain ⟨a1assoc, a1comm, a1zero, a1neg, s1add, s1add', s1mul, s1one, s1zero, s1z, neg1def,
    a2assoc, a2comm, a2zero, a2neg, s2add, s2add', s2mul, s2one, s2zero, s2z, neg2def,
    m11comm, m11add, m11smul, m11zero, m12addl, m12addr, m12smull, m12smulr, m12zerol,
    m12zeror, m12cyc⟩ := hY
  unfold chiSheaf chMul tdClass
  simp only [h0, h1, m12zerol, m12smull]
  ring

theorem chiPair_curve {A1 A2 : Type} (Y : ThreefoldChow A1 A2) (hY : IsThreefoldChow Y)
    (M N : ChernChar A1 A2) (hN : IsCurveSupported Y N) :
    chiPair Y M N = M.ch0 * chiSheaf Y N - Y.mul12 M.ch1 N.ch2 := by
  obtain ⟨h0, h1⟩ := hN
  have hY' := hY
  obtain ⟨a1assoc, a1comm, a1zero, a1neg, s1add, s1add', s1mul, s1one, s1zero, s1z, neg1def,
    a2assoc, a2comm, a2zero, a2neg, s2add, s2add', s2mul, s2one, s2zero, s2z, neg2def,
    m11comm, m11add, m11smul, m11zero, m12addl, m12addr, m12smull, m12smulr, m12zerol,
    m12zeror, m12cyc⟩ := hY'
  have a2zr : ∀ x : A2, Y.add2 x Y.zero2 = x := fun x => by rw [a2comm, a2zero]
  have m11zr : ∀ x : A1, Y.mul11 x Y.zero1 = Y.zero2 := fun x => by rw [m11comm, m11zero]
  unfold chiPair
  rw [chiSheaf_curve Y hY _ (by simp [chMul, chDual, h0])
    (by simp only [chMul, chDual, h0, h1, s1z, s1zero, a1zero]),
    chiSheaf_curve Y hY N h0 h1]
  simp only [chMul, chDual, h0, h1, m11zr, s2zero, a2zr, m12smulr, m12zerol, neg1def, m12smull]
  ring

theorem chiSheaf_twist {A1 A2 : Type} (Y : ThreefoldChow A1 A2) (hY : IsThreefoldChow Y)
    (N : ChernChar A1 A2) (hN : IsCurveSupported Y N) (L : A1) :
    IsCurveSupported Y (chMul Y N (chLineBundle Y L)) ∧
    (chMul Y N (chLineBundle Y L)).ch2 = N.ch2 ∧
    chiSheaf Y (chMul Y N (chLineBundle Y L)) = chiSheaf Y N + Y.mul12 L N.ch2 := by
  obtain ⟨h0, h1⟩ := hN
  have hY' := hY
  obtain ⟨a1assoc, a1comm, a1zero, a1neg, s1add, s1add', s1mul, s1one, s1zero, s1z, neg1def,
    a2assoc, a2comm, a2zero, a2neg, s2add, s2add', s2mul, s2one, s2zero, s2z, neg2def,
    m11comm, m11add, m11smul, m11zero, m12addl, m12addr, m12smull, m12smulr, m12zerol,
    m12zeror, m12cyc⟩ := hY'
  have hc0 : (chMul Y N (chLineBundle Y L)).ch0 = 0 := by simp [chMul, h0]
  have hc1 : (chMul Y N (chLineBundle Y L)).ch1 = Y.zero1 := by
    simp only [chMul, chLineBundle, h0, h1, s1zero, s1z, a1zero]
  have hc2 : (chMul Y N (chLineBundle Y L)).ch2 = N.ch2 := by
    simp only [chMul, chLineBundle, h0, h1, s2zero, m11zero, a2zero, s2one]
  refine ⟨⟨hc0, hc1⟩, hc2, ?_⟩
  rw [chiSheaf_curve Y hY _ hc0 hc1, chiSheaf_curve Y hY N h0 h1, hc2]
  simp only [chMul, chLineBundle, h0, h1, m12zerol]
  ring

theorem curve_neg {A1 A2 : Type} (Y : ThreefoldChow A1 A2) (hY : IsThreefoldChow Y)
    (N : ChernChar A1 A2) (hN : IsCurveSupported Y N) :
    IsCurveSupported Y (chNeg Y N) ∧ chiSheaf Y (chNeg Y N) = - chiSheaf Y N ∧
    ∀ x : A1, Y.mul12 x (chNeg Y N).ch2 = - Y.mul12 x N.ch2 := by
  obtain ⟨h0, h1⟩ := hN
  have hY' := hY
  obtain ⟨a1assoc, a1comm, a1zero, a1neg, s1add, s1add', s1mul, s1one, s1zero, s1z, neg1def,
    a2assoc, a2comm, a2zero, a2neg, s2add, s2add', s2mul, s2one, s2zero, s2z, neg2def,
    m11comm, m11add, m11smul, m11zero, m12addl, m12addr, m12smull, m12smulr, m12zerol,
    m12zeror, m12cyc⟩ := hY'
  have hc0 : (chNeg Y N).ch0 = 0 := by simp [chNeg, h0]
  have hc1 : (chNeg Y N).ch1 = Y.zero1 := by simp only [chNeg, h1, neg1def, s1z]
  have hx : ∀ x : A1, Y.mul12 x (chNeg Y N).ch2 = - Y.mul12 x N.ch2 := fun x => by
    simp only [chNeg, neg2def, m12smulr]; ring
  refine ⟨⟨hc0, hc1⟩, ?_, hx⟩
  rw [chiSheaf_curve Y hY _ hc0 hc1, chiSheaf_curve Y hY N h0 h1, hx]
  simp only [chNeg]
  ring

end OMA.Aux_mo_241516

open OMA.S_mo_241516 OMA.Aux_mo_241516 in
theorem OMA.solution : type_of% @OMA.S_mo_241516.main := by
  have P1 : ∀ {A1 A2 : Type} (Y : ThreefoldChow A1 A2), IsThreefoldChow Y →
      ∀ (M N : ChernChar A1 A2), IsCurveSupported Y N →
        chiPair Y M (chNeg Y N) = Y.mul12 M.ch1 N.ch2 - M.ch0 * chiSheaf Y N := by
    intro A1 A2 Y hY M N hN
    obtain ⟨hn, hs, hx⟩ := curve_neg Y hY N hN
    rw [chiPair_curve Y hY M _ hn, hs, hx]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro A1 A2 Y hY M N hN
    have hneg := P1 Y hY M N hN
    refine ⟨chiPair_curve Y hY M N hN, hneg, ?_, fun L => chiSheaf_twist Y hY N hN L, ?_⟩
    · rw [hneg]
      constructor <;> intro h <;> linarith
    · rw [chiPair_curve Y hY _ N hN, (chiSheaf_twist Y hY N hN _).2.2]
      have hY' := hY
      obtain ⟨_, _, _, _, _, _, _, _, _, _, neg1def, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, m12smull, _⟩ := hY'
      simp only [chLineBundle, neg1def, m12smull]
      ring
  · intro A1 A2 Y hY M N k g hN hchi
    have hneg := P1 Y hY M N hN
    refine ⟨by rw [hneg, hchi], ?_, ?_⟩
    · intro hk
      have h2 := P1 Y hY (chLineBundle Y M.ch1) N hN
      have e1 : (chLineBundle Y M.ch1).ch0 = 1 := rfl
      have e2 : (chLineBundle Y M.ch1).ch1 = M.ch1 := rfl
      rw [e1, e2, hchi, hk] at h2
      refine ⟨by rw [h2]; ring, ?_⟩
      rw [h2]
      constructor <;> intro h <;> linarith
    · intro hg hk
      have h2 := P1 Y hY (chLineBundle Y M.ch1) N hN
      have e1 : (chLineBundle Y M.ch1).ch0 = 1 := rfl
      have e2 : (chLineBundle Y M.ch1).ch1 = M.ch1 := rfl
      rw [e1, e2, hchi, hk, hg] at h2
      refine ⟨by rw [hchi, hk, hg]; ring, by rw [h2]; ring⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsThreefoldChow P3Chow
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> ring
    · simp only [IsCurveSupported, chLineBundle, chNeg, chAdd, chP3Line, P3Chow]; constructor <;> ring
    · simp only [chLineBundle, chNeg, chAdd, chP3Line, P3Chow]; ring
    · simp only [chiSheaf, chMul, tdClass, chLineBundle, chNeg, chAdd, chP3Line, P3Chow]; ring
    · intro d; simp only [chiPair, chiSheaf, chMul, chDual, tdClass, chLineBundle, chNeg, chAdd, chP3Line, P3Chow]; refine ⟨by ring, ?_⟩; intro h; linarith
    · simp only [IsCurveSupported, chMul, chLineBundle, chNeg, chAdd, chP3Line, chP3LineTwist, P3Chow]; constructor <;> ring
    · simp only [chMul, chLineBundle, chNeg, chAdd, chP3Line, chP3LineTwist, P3Chow]; ring
    · simp only [chiSheaf, chMul, tdClass, chLineBundle, chNeg, chAdd, chP3Line, chP3LineTwist, P3Chow]; ring
    · intro d; simp only [chiPair, chiSheaf, chMul, chDual, tdClass, chLineBundle, chNeg, chAdd, chP3Line, chP3LineTwist, P3Chow]; ring
    · intro e; simp only [IsCurveSupported, chiSheaf, chMul, tdClass, chLineBundle, chNeg, chAdd, chP3PlaneCurve, P3Chow]; refine ⟨⟨by ring, by ring⟩, by ring, by ring⟩
    · intro d; simp only [chiPair, chiSheaf, chMul, chDual, tdClass, chLineBundle, chNeg, chAdd, chP3PlaneCurve, P3Chow]; refine ⟨by ring, by ring, ?_⟩; intro h; linarith
