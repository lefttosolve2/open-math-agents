import OMAStatements.S_mo_122225
import Mathlib

-- Problem: mo-122225
-- Upstream: https://mathoverflow.net/questions/122225
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_122225
namespace OMA.Aux_mo_122225

abbrev ringOf {R : Type} (r : CommRingData R) : CommRing R :=
  letI : Add R := ⟨r.add⟩
  letI : Mul R := ⟨r.mul⟩
  letI : Neg R := ⟨r.neg⟩
  letI : Zero R := ⟨r.zero⟩
  letI : One R := ⟨r.one⟩
  CommRing.ofMinimalAxioms r.add_assoc r.zero_add r.add_left_neg r.mul_assoc
    r.mul_comm r.one_mul r.left_distrib

variable {R : Type} [CommRing R]

def D (R : Type) [CommRing R] : CommRingData R :=
  ⟨0, 1, (· + ·), Neg.neg, (· * ·), add_assoc, add_comm, zero_add, neg_add_cancel,
    mul_assoc, mul_comm, one_mul, mul_add⟩

lemma sums (n : ℕ) (f : ℕ → R) :
    natSum (D R) n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [natSum, D]
  | succ n ih => rw [natSum, ih, Finset.sum_range_succ]; rfl

open PowerSeries
noncomputable def seq (x : PowerSeries R) (n : ℕ) := coeff n x

lemma conv (x y : PowerSeries R) :
    polyMul (D R) (seq x) (seq y) = seq (x*y) := by
  funext n
  unfold polyMul seq
  rw [sums, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i x * coeff j y)]
  rfl

lemma plus (x y : PowerSeries R) :
    polyAdd (D R) (seq x) (seq y) = seq (x+y) := by
  funext n
  simp [polyAdd, seq, D]

lemma oneSeq : polyOne (D R) = seq (1 : PowerSeries R) := by
  funext n
  cases n <;> simp [polyOne, seq, coeff_one, D]

lemma zeroSeq : polyZero (D R) = seq (0 : PowerSeries R) := by
  funext n
  simp [polyZero, seq, D]

lemma gauge : PagodaNormalEquivAtiyah (D R) 1 := by
  let x : PowerSeries R := X
  refine ⟨⟨seq 1, seq 0, seq (-x), seq 1⟩, ⟨seq 0, seq 1, seq (-1), seq x⟩,
    ⟨⟨seq 1, seq 0, seq x, seq 1⟩, ?_⟩, ⟨⟨seq x, seq (-1), seq 1, seq 0⟩, ?_⟩, ?_⟩
  · simp [mat2PolyMul, mat2PolyOne, conv, plus, oneSeq, zeroSeq]
  · simp [mat2PolyMul, mat2PolyOne, conv, plus, oneSeq, zeroSeq]
  · intro m
    simp only [if_true, coeffPos, coeffNeg, seq, x, coeff_X, coeff_one, map_zero, map_neg, D]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

lemma separate (hn : (1:R) ≠ 0) (k : ℕ) (hk : k ≥ 2) :
    ¬ PagodaNormalEquivAtiyah (D R) k := by
  rintro ⟨P,Q,⟨B,h,_⟩,_,e⟩
  have a := (e 2).1
  have b := (e 2).2.1
  norm_num [show k ≠ 1 by omega, coeffPos, coeffNeg, D] at a b
  have c := congrArg (fun M => M.a11 0) h
  exact hn (by simpa [mat2PolyMul, mat2PolyOne, polyAdd, polyMul, polyOne, natSum, D, a,b] using c.symm)

lemma cp (a : R) : constPoly (D R) a = seq (C a) := by
  funext n
  cases n <;> simp [constPoly, seq, coeff_C, D]

lemma powers (a : R) (k : ℕ) :
    polyPow (D R) (constPoly (D R) a) k = constPoly (D R) ((D R).pow a k) := by
  induction k with
  | zero => rw [polyPow, oneSeq, cp, CommRingData.pow]; simp [D]
  | succ k ih =>
    rw [polyPow, ih, cp, cp, conv, cp, CommRingData.pow]
    change _ = seq (C (a * _))
    rw [map_mul]

lemma cz : constPoly (D R) 0 = polyZero (D R) := by rw [cp, zeroSeq, map_zero]

lemma classify {k : ℕ} (s : PagodaSection (D R) k) :
    s.u = polyZero (D R) ∧ s.v = polyZero (D R) ∧
    s.w = constPoly (D R) (s.w 0) ∧ s.wTilde = constPoly (D R) (s.w 0) ∧
    (D R).pow (s.w 0) k = 0 := by
  have hw : s.w = constPoly (D R) (s.w 0) := by
    funext n
    cases n with
    | zero => rfl
    | succ n => simpa (disch := omega) [coeffPos, coeffNeg, constPoly, if_pos (show 0 ≤ (n:ℤ)+1 by omega), if_neg (show ¬ (n:ℤ) < 0 by omega)] using s.w_match (↑(n+1 : ℕ))
  have ht : s.wTilde = constPoly (D R) (s.w 0) := by
    funext n
    cases n with
    | zero => simpa (disch := omega) [coeffPos, coeffNeg, constPoly] using (s.w_match 0).symm
    | succ n => simpa (disch := omega) [coeffPos, coeffNeg, constPoly, if_neg (show ¬ (n:ℤ) ≤ -1 by omega)] using (s.w_match (-↑(n+1 : ℕ))).symm
  have e := s.v_match
  rw [hw, powers] at e
  have h : (D R).pow (s.w 0) k = 0 := by
    simpa (disch := omega) [coeffPos, coeffNeg, constPoly, D] using (e 1).symm
  rw [h, cz] at e
  refine ⟨?_, ?_, hw, ht, h⟩
  · funext n
    simpa (disch := omega) [coeffPos, coeffNeg, polyZero, D, if_neg (show ¬ (n:ℤ)+2 ≤ 0 by omega)] using (e (n+2)).symm
  · funext n
    simpa (disch := omega) [coeffPos, coeffNeg, polyZero, D, if_neg (show ¬ 2 ≤ -(n:ℤ) by omega)] using e (-n)

lemma makeSec {k : ℕ} (a : R) (h : (D R).pow a k = 0) :
    ∃ s : PagodaSection (D R) k, s.w 0 = a := by
  refine ⟨⟨polyZero (D R), polyZero (D R), constPoly (D R) a, constPoly (D R) a, ?_, ?_⟩, rfl⟩
  · intro m
    rw [cp]
    simp only [coeffPos, coeffNeg, seq, coeff_C, D]
    split_ifs <;> first | rfl | omega
  · intro m
    rw [powers,h,cz]
    simp [coeffPos, coeffNeg, polyZero, D]

noncomputable def cut (m : ℕ) (x : PowerSeries R) (i : Fin m) := coeff i.val x

lemma onto (m : ℕ) (f : Fin m → R) : ∃ x : PowerSeries R, cut m x = f := by
  refine ⟨PowerSeries.mk (fun n => if h : n < m then f ⟨n,h⟩ else 0), ?_⟩
  funext i
  simp [cut,i.isLt]

lemma product (m : ℕ) (x y : PowerSeries R) :
    truncMul (D R) m (cut m x) (cut m y) = cut m (x*y) := by
  funext i
  unfold truncMul cut
  rw [sums, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a x * coeff b y)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dif_pos (show j < m by have := Finset.mem_range.mp hj; omega)]
  rfl

lemma cutOne (m : ℕ) : truncOne (D R) m = cut m (1 : PowerSeries R) := by
  funext i
  simp [cut, truncOne, coeff_one, D]

lemma cutAdd (m : ℕ) (x y : PowerSeries R) :
    truncAdd (D R) m (cut m x) (cut m y) = cut m (x+y) := by
  funext i
  simp [cut, truncAdd, D]

lemma existsTr (m : ℕ) :
    ∃ tr : CommRingData (Fin m → R), IsTruncPolyRing (D R) m tr := by
  refine ⟨⟨truncZero (D R) m, truncOne (D R) m, truncAdd (D R) m, truncNeg (D R) m,
    truncMul (D R) m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl,rfl,rfl,rfl,rfl⟩
  · intros; funext i; exact add_assoc _ _ _
  · intros; funext i; exact add_comm _ _
  · intros; funext i; exact zero_add _
  · intros; funext i; exact neg_add_cancel _
  · rintro a b c
    obtain ⟨x,rfl⟩ := onto m a
    obtain ⟨y,rfl⟩ := onto m b
    obtain ⟨z,rfl⟩ := onto m c
    simp only [product, mul_assoc]
  · intro a b
    obtain ⟨x,rfl⟩ := onto m a
    obtain ⟨y,rfl⟩ := onto m b
    rw [product, product, mul_comm]
  · intro a
    obtain ⟨x,rfl⟩ := onto m a
    rw [cutOne, product, one_mul]
  · intro a b c
    obtain ⟨x,rfl⟩ := onto m a
    obtain ⟨y,rfl⟩ := onto m b
    obtain ⟨z,rfl⟩ := onto m c
    simp only [cutAdd, product, mul_add]

lemma cutPow {m : ℕ} {tr : CommRingData (Fin m → R)} (ht : IsTruncPolyRing (D R) m tr)
    (x : PowerSeries R) (k : ℕ) : tr.pow (cut m x) k = cut m (x^k) := by
  induction k with
  | zero => rw [CommRingData.pow, ht.2.1, cutOne, pow_zero]
  | succ k ih => rw [CommRingData.pow, ih, ht.2.2.2.2, product, pow_succ']

lemma nilSec {A : Type} {r : CommRingData A} {k : ℕ} (s : PagodaSection r k) :
    r.pow (s.w 0) k = r.zero :=
  (@classify A (ringOf r) k s).2.2.2.2

lemma firstOrder (hn : (1:R) ≠ 0) (k : ℕ) (hk : k ≥ 2)
    (tr : CommRingData (Fin 2 → R)) (ht : IsTruncPolyRing (D R) 2 tr) :
    ∃ s : PagodaSection tr k, s.w 0 = truncEps (D R) 2 ∧ s.w 0 ≠ tr.zero := by
  have he : truncEps (D R) 2 = cut 2 (X : PowerSeries R) := by
    funext i
    simp [truncEps, cut, coeff_X, D]
  have hp : tr.pow (truncEps (D R) 2) k = tr.zero := by
    rw [he, cutPow ht, ht.1]
    funext i
    simp [cut, coeff_X_pow, show i.val ≠ k by omega, truncZero, D]
  obtain ⟨s,hs⟩ := @makeSec _ (ringOf tr) k _ hp
  refine ⟨s,hs,?_⟩
  rw [hs, ht.1]
  intro e
  exact hn (congrFun e ⟨1,by decide⟩)

lemma obstruct (hn : (1:R) ≠ 0) (k : ℕ) (hk : k ≥ 2)
    (tr : CommRingData (Fin (k+1) → R)) (ht : IsTruncPolyRing (D R) (k+1) tr)
    (s : PagodaSection tr k) (h0 : s.w 0 ⟨0,by omega⟩ = 0)
    (h1 : s.w 0 ⟨1,by omega⟩ = 1) : False := by
  have hp := nilSec s
  obtain ⟨x,hx⟩ := onto (k+1) (s.w 0)
  rw [← hx] at hp h0 h1
  change coeff 0 x = 0 at h0
  change coeff 1 x = 1 at h1
  rw [coeff_zero_eq_constantCoeff] at h0
  obtain ⟨y,rfl⟩ := X_dvd_iff.mpr h0
  rw [mul_comm, ← pow_one (X : PowerSeries R), coeff_mul_X_pow' y 1 1] at h1
  simp at h1
  rw [cutPow ht, ht.1, mul_pow, mul_comm] at hp
  have h := congrFun hp ⟨k,by omega⟩
  change coeff k (y^k * X^k) = 0 at h
  rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff,
    map_pow] at h
  exact hn (by simpa [h1] using h)

lemma chart0 (k : ℕ) :
    (∀ p : ChartPoint R,
        let q := piPlus0 (D R) k p
        OnPagodaHypersurface (D R) k q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  intro p
  simp only [OnPagodaHypersurface, piPlus0, D] at *
  ring

lemma chart1 (k : ℕ) :
    (∀ p : ChartPoint R,
        let q := piPlusInf (D R) k p
        OnPagodaHypersurface (D R) k q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  intro p
  simp only [OnPagodaHypersurface, piPlusInf, CommRingData.sub, D] at *
  ring

lemma chart2 (k : ℕ) :
    (∀ p : ChartPoint R,
        let q := piMinus0 (D R) k p
        OnPagodaHypersurface (D R) k q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  intro p
  simp only [OnPagodaHypersurface, piMinus0, CommRingData.sub, D] at *
  ring

lemma chart3 (k : ℕ) :
    (∀ p : ChartPoint R,
        let q := piMinusInf (D R) k p
        OnPagodaHypersurface (D R) k q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  intro p
  simp only [OnPagodaHypersurface, piMinusInf, D] at *
  ring

lemma chart4 (k : ℕ) :
    (∀ (p : ChartPoint R) (t : R), (D R).mul p.c1 t = (D R).one →
        transPlusInfTo0 (D R) k p.c1 (transPlus0ToInf (D R) k t p) = p ∧
        piPlusInf (D R) k (transPlus0ToInf (D R) k t p) = piPlus0 (D R) k p ∧
        transMinusInfTo0 (D R) k p.c1 (transMinus0ToInf (D R) k t p) = p ∧
        piMinusInf (D R) k (transMinus0ToInf (D R) k t p) = piMinus0 (D R) k p) := by
  rintro ⟨s,u,w⟩ t h
  simp only [piPlus0, piPlusInf, piMinus0, piMinusInf, transPlus0ToInf, transPlusInfTo0, transMinus0ToInf, transMinusInfTo0, CommRingData.sub, D, Prod.mk.injEq, ChartPoint.mk.injEq] at *
  grind

lemma chart5 (k : ℕ) :
    (∀ (q : ChartPoint R) (s : R), (D R).mul s q.c1 = (D R).one →
        transPlus0ToInf (D R) k q.c1 (transPlusInfTo0 (D R) k s q) = q ∧
        transMinus0ToInf (D R) k q.c1 (transMinusInfTo0 (D R) k s q) = q) := by
  rintro ⟨s,u,w⟩ t h
  simp only [transPlus0ToInf, transPlusInfTo0, transMinus0ToInf, transMinusInfTo0, CommRingData.sub, D, ChartPoint.mk.injEq] at *
  grind

lemma chart6 (k : ℕ) (hk : k ≥ 1) :
    (∀ p : ChartPoint R,
        (piPlus0 (D R) k p = ((D R).zero, (D R).zero, (D R).zero, (D R).zero) ↔ p.c2 = (D R).zero ∧ p.c3 = (D R).zero) ∧
        (piPlusInf (D R) k p = ((D R).zero, (D R).zero, (D R).zero, (D R).zero) ↔ p.c2 = (D R).zero ∧ p.c3 = (D R).zero) ∧
        (piMinus0 (D R) k p = ((D R).zero, (D R).zero, (D R).zero, (D R).zero) ↔ p.c2 = (D R).zero ∧ p.c3 = (D R).zero) ∧
        (piMinusInf (D R) k p = ((D R).zero, (D R).zero, (D R).zero, (D R).zero) ↔ p.c2 = (D R).zero ∧ p.c3 = (D R).zero)) := by
  rintro ⟨s,u,w⟩
  have hz : (D R).pow 0 k = 0 := by
    cases k with
    | zero => omega
    | succ n => rw [CommRingData.pow]; exact zero_mul _
  simp only [piPlus0, piPlusInf, piMinus0, piMinusInf, CommRingData.sub, D, Prod.mk.injEq] at *
  grind

lemma chart7 (k : ℕ) :
    (∀ u v z w uInv : R, OnPagodaHypersurface (D R) k u v z w → (D R).mul u uInv = (D R).one →
        (∃ p : ChartPoint R, piPlus0 (D R) k p = (u, v, z, w) ∧
          ∀ p' : ChartPoint R, piPlus0 (D R) k p' = (u, v, z, w) → p' = p) ∧
        (∃ q : ChartPoint R, piMinus0 (D R) k q = (u, v, z, w) ∧
          ∀ q' : ChartPoint R, piMinus0 (D R) k q' = (u, v, z, w) → q' = q)) := by
  intro u v z w t e h
  constructor
  · refine ⟨⟨z * t, u, w⟩, ?_, ?_⟩
    · simp only [OnPagodaHypersurface, piPlus0, D, Prod.mk.injEq] at *
      grind
    · rintro ⟨b,c,d⟩ hp
      simp only [OnPagodaHypersurface, piPlus0, D, Prod.mk.injEq, ChartPoint.mk.injEq] at *
      grind
  · refine ⟨⟨(z + (D R).pow w k) * t, u, w⟩, ?_, ?_⟩
    · simp only [OnPagodaHypersurface, piMinus0, CommRingData.sub, D, Prod.mk.injEq] at *
      grind
    · rintro ⟨b,c,d⟩ hp
      simp only [OnPagodaHypersurface, piMinus0, CommRingData.sub, D, Prod.mk.injEq, ChartPoint.mk.injEq] at *
      grind

lemma chart8 (k : ℕ) :
    (∀ u v z w vInv : R, OnPagodaHypersurface (D R) k u v z w → (D R).mul v vInv = (D R).one →
        ∃ q : ChartPoint R, piPlusInf (D R) k q = (u, v, z, w) ∧
          ∀ q' : ChartPoint R, piPlusInf (D R) k q' = (u, v, z, w) → q' = q) := by
  intro u v z w t e h
  · refine ⟨⟨(z + (D R).pow w k) * t, v, w⟩, ?_, ?_⟩
    · simp only [OnPagodaHypersurface, piPlusInf, CommRingData.sub, D, Prod.mk.injEq] at *
      grind
    · rintro ⟨b,c,d⟩ hp
      simp only [OnPagodaHypersurface, piPlusInf, CommRingData.sub, D, Prod.mk.injEq, ChartPoint.mk.injEq] at *
      grind

lemma chart9 (k : ℕ) :
    (∀ (p : ChartPoint R) (uInv : R), (D R).mul p.c2 uInv = (D R).one →
        piMinus0 (D R) k (flopMap0 (D R) k uInv p) = piPlus0 (D R) k p ∧
        flopMap0Inv (D R) k uInv (flopMap0 (D R) k uInv p) = p ∧
        flopMap0 (D R) k uInv (flopMap0Inv (D R) k uInv p) = p) := by
  rintro ⟨s,u,w⟩ t h
  simp only [piPlus0, piMinus0, flopMap0Inv, flopMap0, CommRingData.sub, D, Prod.mk.injEq, ChartPoint.mk.injEq] at *
  grind

end OMA.Aux_mo_122225

open OMA.Aux_mo_122225

theorem OMA.solution : type_of% @OMA.S_mo_122225.main := by
  refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · intro d
    unfold h1Line h0Line
    split_ifs <;> omega
  · intro g
    unfold cy3NormalDeg
    omega
  · intro a b hab
    unfold h0Split h1Split h0Line h1Line
    split_ifs <;> omega
  · intro R r k hk
    let _ := ringOf r
    exact ⟨chart0 k, chart1 k, chart2 k, chart3 k, chart4 k, chart5 k, chart6 k hk,
      chart7 k, chart8 k, chart9 k⟩
  · intro R r
    let _ := ringOf r
    exact ⟨@gauge R _, @separate R _⟩
  · intro R r k hk
    let _ := ringOf r
    refine ⟨@classify R _ k, @makeSec R _ k, ?_⟩
    intro red s
    obtain ⟨hu,hv,hw,ht,hp⟩ := @classify R _ k s
    have hz := red _ k hk hp
    rw [hz] at hw ht
    exact ⟨hu,hv,hw.trans (@cz R _),ht.trans (@cz R _)⟩
  · intro R r
    let _ := ringOf r
    refine ⟨@existsTr R _, fun hn => ⟨?_, ?_⟩⟩
    · intro tr _ s
      have h := nilSec s
      rw [CommRingData.pow, CommRingData.pow, tr.mul_comm, tr.one_mul] at h
      exact h
    · intro k hk
      refine ⟨@firstOrder R _ hn k hk, ?_⟩
      rintro tr ht ⟨s,h0,h1⟩
      exact @obstruct R _ hn k hk tr ht s h0 h1
