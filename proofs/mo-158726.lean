import OMAStatements.S_mo_158726
import Mathlib

open OMA.S_mo_158726
open scoped BigOperators

namespace OMA.P_mo_158726

lemma dot_sum {n : Nat} (u v : Fin n → Int) :
    intDot u v = ∑ i, u i * v i := by
  induction n with
  | zero => simp [intDot]
  | succ n ih => rw [intDot, Fin.sum_univ_succ, ih]

lemma fin_sum {K : Type} [Field K] {n : Nat} (f : Fin n → K) :
    finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_succ, ih]

lemma simplex_sq (n : Nat) :
    intMatMul (simplexVertexMat n) (simplexVertexMat n) = intMatId n := by
  cases n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n =>
    funext i j
    rw [intMatMul, dot_sum]
    by_cases hi : i = 0
    · subst i
      refine Fin.cases (motive := fun j => (∑ k : Fin (n+1), simplexVertexMat (n+1) 0 k *
        simplexVertexMat (n+1) k j) = intMatId (n+1) 0 j) ?_ ?_ j
      · simp [Fin.sum_univ_succ, simplexVertexMat, intMatId]
      · intro l
        simp [Fin.sum_univ_succ, simplexVertexMat, intMatId, mul_ite, (Fin.succ_ne_zero l).symm]
    · have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
      calc
        (∑ x : Fin (n+1), simplexVertexMat (n+1) i x * simplexVertexMat (n+1) x j) =
            ∑ x : Fin (n+1), if x = i then (if i = j then (1 : Int) else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x = i
          · subst x
            simp [simplexVertexMat, hval]
          · simp [simplexVertexMat, hval, hx, Ne.symm hx]
        _ = intMatId (n+1) i j := by simp [intMatId]

lemma zero_coord (g : Int × Int) (hg : InA1DualMonoid g) (k : Int)
    (h : k * (g.1 + g.2) = 0) : k * g.1 = 0 ∧ k * g.2 = 0 := by
  rcases mul_eq_zero.mp h with hk | hw
  · simp [hk]
  · unfold InA1DualMonoid at hg
    have h1 : g.1 = 0 := by omega
    have h2 : g.2 = 0 := by omega
    simp [h1, h2]

lemma weight_one (g1 g2 u : Int × Int) (h : GeneratedByTwo g1 g2)
    (hu : InA1DualMonoid u) (hw : u.1 + u.2 = 1) : u = g1 ∨ u = g2 := by
  obtain ⟨h1,h2,gen⟩ := h
  obtain ⟨a,b,ha,hb⟩ := gen u hu
  have w1 : 0 ≤ g1.1 + g1.2 := by unfold InA1DualMonoid at h1; omega
  have w2 : 0 ≤ g2.1 + g2.2 := by unfold InA1DualMonoid at h2; omega
  have a0 : 0 ≤ (a : Int) := by positivity
  have b0 : 0 ≤ (b : Int) := by positivity
  have A := mul_nonneg a0 w1
  have B := mul_nonneg b0 w2
  have C : (a : Int) * (g1.1 + g1.2) + (b : Int) * (g2.1 + g2.2) = 1 := by
    rw [mul_add, mul_add]
    omega
  have D : ((a : Int) * (g1.1 + g1.2) = 1 ∧ (b : Int) * (g2.1 + g2.2) = 0) ∨
      ((a : Int) * (g1.1 + g1.2) = 0 ∧ (b : Int) * (g2.1 + g2.2) = 1) := by omega
  rcases D with ⟨da,db⟩ | ⟨da,db⟩
  · have e : (a : Int) = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp da with h | h <;> omega
    obtain ⟨z1,z2⟩ := zero_coord g2 h2 (b : Int) db
    left
    apply Prod.ext <;> simp_all
  · have e : (b : Int) = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp db with h | h <;> omega
    obtain ⟨z1,z2⟩ := zero_coord g1 h1 (a : Int) da
    right
    apply Prod.ext <;> simp_all

lemma no_two : ¬ ∃ g1 g2 : Int × Int, GeneratedByTwo g1 g2 := by
  rintro ⟨g1,g2,h⟩
  have h1 := weight_one g1 g2 (0,1) h (by norm_num [InA1DualMonoid]) (by decide)
  have h2 := weight_one g1 g2 (1,0) h (by norm_num [InA1DualMonoid]) (by decide)
  have h3 := weight_one g1 g2 (2,-1) h (by norm_num [InA1DualMonoid]) (by decide)
  have n12 : ((0,1) : Int × Int) ≠ (1,0) := by decide
  have n13 : ((0,1) : Int × Int) ≠ (2,-1) := by decide
  have n23 : ((1,0) : Int × Int) ≠ (2,-1) := by decide
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> first
    | exact n12 (h1.trans h2.symm)
    | exact n13 (h1.trans h3.symm)
    | exact n23 (h2.trans h3.symm)

lemma cast_dot {K : Type} [Field K] {n : Nat} (u v : Fin n → Int) :
    (intDot u v : K) = ∑ i, (u i : K) * (v i : K) := by
  rw [dot_sum]
  simp

lemma euler {K : Type} [Field K] {n : Nat} (f : LaurentPoly K n)
    (l : Fin n → Int) (d : Int) (z : Fin n → K) :
    (∑ i, (l i : K) * laurentEval (OMA.S_mo_158726.logDeriv i (faceRestrict l d f)) z) =
        (d : K) * laurentEval (faceRestrict l d f) z := by
  induction f with
  | nil => simp [faceRestrict, OMA.S_mo_158726.logDeriv, laurentEval]
  | cons t f ih =>
    obtain ⟨c,m⟩ := t
    by_cases h : intDot l m = d
    · simp only [faceRestrict, if_pos h, OMA.S_mo_158726.logDeriv, laurentEval]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ih]
      have ht : (∑ i : Fin n, (l i : K) * ((m i : K) * c * monomEval m z)) =
        (d : K) * (c * monomEval m z) := by
        rw [← h, cast_dot, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [ht]
    · simpa only [faceRestrict, if_neg h] using ih

lemma trans {K : Type} [Field K] {n : Nat} (I : Fin n → Prop) [DecidablePred I]
    (grad : Fin n → K) :
    TransversalToStratum I grad ↔ ∃ j, ¬ I j ∧ grad j ≠ 0 := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    obtain ⟨hh,_⟩ := h 1 (fun j => -grad j)
      (fun i hi => by rw [hn i hi, neg_zero]) (fun j => by ring)
    exact one_ne_zero hh
  · rintro ⟨j,hj,hg⟩ a b hb he
    have ha : a = 0 := by
      have h := he j
      rw [hb j hj, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hg
    exact ⟨ha, fun i => by simpa [ha] using he i⟩

end OMA.P_mo_158726

open OMA.P_mo_158726

theorem OMA.solution : type_of% @OMA.S_mo_158726.main := by
  refine ⟨⟨fun n => ⟨_, simplex_sq n, simplex_sq n⟩, ?_, no_two⟩, ?_, ?_, ?_⟩
  · rintro ⟨B,h,_⟩
    have e := congrFun (congrFun h 1) 1
    change 0 * B 0 1 + (2 * B 1 1 + 0) = 1 at e
    omega
  · intro K _ n
    exact ⟨fun f l d z => by rw [fin_sum]; exact euler f l d z, fun I _ grad => trans I grad⟩
  · intro K _ h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy h
      exact Or.inr (by simpa [tangentGrad] using hy)
    · simp [tangentF, tangentGrad]
    · intro x y hx hy h
      exact Or.inr (by simpa [sncGrad] using hy)
    · intro x h
      simp only [sncGrad, mul_ne_zero_iff]
      refine ⟨h2, ?_⟩
      intro hx
      subst x
      simpa [sncG] using h
    · simp [sncGrad]
    · simp [sncG]
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun i j => if i = j then 1 else if i = 0 then -1 else 0, ?_, ?_⟩ <;>
        funext i j <;> fin_cases i <;> fin_cases j <;> decide
    · refine ⟨fun i j => if i = 0 ∧ j = 0 then 2 else if i = j then 1 else -1, ?_, ?_⟩ <;>
        funext i j <;> fin_cases i <;> fin_cases j <;> decide
    · intro m
      unfold pullbackExceptionalIntersection
      ring
