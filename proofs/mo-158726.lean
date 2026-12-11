import OMAStatements.S_mo_158726
import Mathlib

open scoped BigOperators

namespace ToricCompactificationProof

open OMA.S_mo_158726

private theorem dot_sum {n : Nat} (u v : Fin n → Int) :
    intDot u v = ∑ i, u i * v i := by
  induction n with
  | zero => simp [intDot]
  | succ n ih => rw [intDot, Fin.sum_univ_succ, ih]

private theorem simplex (n : Nat) : IsUnimodular (simplexVertexMat n) := by
  suffices h : intMatMul (simplexVertexMat n) (simplexVertexMat n) = intMatId n from
    ⟨simplexVertexMat n, h, h⟩
  funext i j
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp [intMatMul, dot_sum, Fin.sum_univ_succ, simplexVertexMat, intMatId]
      · have hne : (0 : Fin (n + 1)) ≠ l.succ :=
          fun h => Nat.succ_ne_zero l.val (congrArg Fin.val h.symm)
        simp [intMatMul, dot_sum, Fin.sum_univ_succ, simplexVertexMat, intMatId, hne]
    · have hrow : simplexVertexMat (n + 1) k.succ =
          fun x => if k.succ = x then 1 else 0 := by
        funext x
        simp [simplexVertexMat]
      rw [intMatMul, dot_sum]
      simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      simp [intMatId]

private theorem ray : ¬ IsUnimodular a1RayMat := by
  rintro ⟨B, h, _⟩
  have he := congrFun (congrFun h 1) 1
  change 0 * B 0 1 + (2 * B 1 1 + 0) = 1 at he
  omega

private def height (u : Int × Int) : Int := u.1 + u.2

private theorem zero_summand (u : Int × Int) (hu : InA1DualMonoid u)
    (k : Int) (h : k * height u = 0) : k * u.1 = 0 ∧ k * u.2 = 0 := by
  rcases mul_eq_zero.mp h with hk | hh
  · simp [hk]
  · obtain ⟨ha, hb⟩ := hu
    unfold height at hh
    have h₁ : u.1 = 0 := by omega
    have h₂ : u.2 = 0 := by omega
    simp [h₁, h₂]

private theorem recover (w u v : Int × Int) (hv : InA1DualMonoid v) (a b : Nat)
    (h₁ : w.1 = (a : Int) * u.1 + (b : Int) * v.1)
    (h₂ : w.2 = (a : Int) * u.2 + (b : Int) * v.2)
    (ha : (a : Int) * height u = 1) (hb : (b : Int) * height v = 0) : w = u := by
  have h : (a : Int) = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp ha with h | h
    · exact h.1
    · omega
  obtain ⟨hz₁, hz₂⟩ := zero_summand v hv b hb
  exact Prod.ext (by simpa [h, hz₁] using h₁) (by simpa [h, hz₂] using h₂)

private theorem monoid : ¬ ∃ g₁ g₂ : Int × Int, GeneratedByTwo g₁ g₂ := by
  rintro ⟨u, v, hu, hv, gen⟩
  have nonneg (p : Int × Int) (hp : InA1DualMonoid p) : 0 ≤ height p := by
    obtain ⟨h₁, h₂⟩ := hp
    unfold height
    omega
  have member (w : Int × Int) (hw : InA1DualMonoid w) (hh : height w = 1) :
      w = u ∨ w = v := by
    obtain ⟨a, b, h₁, h₂⟩ := gen w hw
    have hsum : (a : Int) * height u + (b : Int) * height v = 1 := by
      calc
        _ = height w := by simp only [height, h₁, h₂]; ring
        _ = 1 := hh
    have ha := mul_nonneg (Int.natCast_nonneg a) (nonneg u hu)
    have hb := mul_nonneg (Int.natCast_nonneg b) (nonneg v hv)
    by_cases h : (a : Int) * height u = 1
    · exact Or.inl (recover w u v hv a b h₁ h₂ h (by omega))
    · exact Or.inr (recover w v u hu b a (by simpa [add_comm] using h₁)
        (by simpa [add_comm] using h₂) (by omega) (by omega))
  have p := member (2, -1) (by unfold InA1DualMonoid; decide) (by decide)
  have q := member (1, 0) (by unfold InA1DualMonoid; decide) (by decide)
  have r := member (0, 1) (by unfold InA1DualMonoid; decide) (by decide)
  rcases p with p | p <;> rcases q with q | q <;> rcases r with r | r
  all_goals first
    | exact (by decide : ((2, -1) : Int × Int) ≠ (1, 0)) (p.trans q.symm)
    | exact (by decide : ((2, -1) : Int × Int) ≠ (0, 1)) (p.trans r.symm)
    | exact (by decide : ((1, 0) : Int × Int) ≠ (0, 1)) (q.trans r.symm)

private theorem finSum_eq_sum {K : Type} [Field K] {n : Nat} (f : Fin n → K) :
    finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_succ, ih]

private theorem euler {K : Type} [Field K] {n : Nat}
    (f : LaurentPoly K n) (ℓ : Fin n → Int) (d : Int) (z : Fin n → K) :
    finSum (fun i => (ℓ i : K) *
      laurentEval (OMA.S_mo_158726.logDeriv i (faceRestrict ℓ d f)) z) =
      (d : K) * laurentEval (faceRestrict ℓ d f) z := by
  rw [finSum_eq_sum]
  induction f with
  | nil => simp [faceRestrict, OMA.S_mo_158726.logDeriv, laurentEval]
  | cons p f ih =>
    rcases p with ⟨c, m⟩
    by_cases h : intDot ℓ m = d
    · simp only [faceRestrict, if_pos h, OMA.S_mo_158726.logDeriv, laurentEval, mul_add,
        Finset.sum_add_distrib, ih]
      congr 1
      calc
        _ = (∑ i, (ℓ i : K) * (m i : K)) * (c * monomEval m z) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [← h, dot_sum, Int.cast_sum]; simp only [Int.cast_mul]
    · simpa only [faceRestrict, if_neg h] using ih

private theorem transversal {K : Type} [Field K] {n : Nat}
    (I : Fin n → Prop) (grad : Fin n → K) :
    TransversalToStratum I grad ↔ ∃ j, ¬ I j ∧ grad j ≠ 0 := by
  constructor
  · intro h
    by_contra hn
    have hz (i : Fin n) (hi : ¬ I i) : grad i = 0 := by
      by_contra hne
      exact hn ⟨i, hi, hne⟩
    have hh := h 1 (fun i => -grad i) (fun i hi => by simp [hz i hi])
      (fun j => by simp)
    exact one_ne_zero hh.1
  · rintro ⟨j, hj, hg⟩ α β hs he
    have hm : α * grad j = 0 := by simpa [hs j hj] using he j
    have ha := (mul_eq_zero.mp hm).resolve_right hg
    exact ⟨ha, fun i => by simpa [ha] using he i⟩

private theorem subcone1 : IsUnimodular a1Subcone1 := by
  refine ⟨!![1, -1; 0, 1], ?_, ?_⟩ <;>
    funext i j <;> fin_cases i <;> fin_cases j <;> decide

private theorem subcone2 : IsUnimodular a1Subcone2 := by
  refine ⟨!![2, -1; -1, 1], ?_, ?_⟩ <;>
    funext i j <;> fin_cases i <;> fin_cases j <;> decide

end ToricCompactificationProof

open OMA.S_mo_158726 ToricCompactificationProof in
theorem OMA.solution : type_of% @OMA.S_mo_158726.main := by
  refine ⟨⟨simplex, ray, monoid⟩, ?_, ?_, ⟨subcone1, subcone2, ?_⟩⟩
  · intro K _ n
    exact ⟨euler, fun I _ grad => transversal I grad⟩
  · intro K _ htwo
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z₁ z₂ _ hz₂ _
      exact Or.inr (by simpa [tangentGrad] using hz₂)
    · simp [tangentF, tangentGrad]
    · intro z₁ z₂ _ hz₂ _
      exact Or.inr (by simpa [sncGrad] using hz₂)
    · intro z hz
      have hne : z ≠ 0 := by
        intro he
        simp [sncG, he] at hz
      exact mul_ne_zero htwo hne
    · intro z _
      exact one_ne_zero
    · simp [sncG]
  · intro m
    unfold pullbackExceptionalIntersection
    ring
