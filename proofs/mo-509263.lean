import OMAStatements.S_mo_509263
import Mathlib

-- Problem: mo-509263
-- Upstream: https://mathoverflow.net/questions/509263
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_509263
namespace OMA.Aux_mo_509263

abbrev groupOf (R : CommRingData) : AddCommGroup R.Carrier where
  add := R.add
  zero := R.zero
  neg := R.neg
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_zero := R.add_zero
  neg_add_cancel := R.add_left_neg
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)

lemma jet (R : CommRingData) (I : Type) (K : KillingJetData R I) (i j k : I) :
    R.add (K.T i j k) (K.T i j k) = R.add (K.C k j i) (K.C k j i) := by
  let _ := groupOf R
  have skew (a b c : I) : K.T a b c = -K.T a c b :=
    eq_neg_of_add_eq_zero_left (K.killing_skew a b c)
  have comm (a b c : I) : K.C a b c = K.T a b c + -K.T b a c :=
    (K.ricci_comm a b c).symm
  have h : K.C i j k + K.C j k i + K.C k i j = 0 := K.bianchi1 i j k
  rw [comm, comm, comm, skew j i k, skew k i j, skew i k j] at h
  change K.T i j k + K.T i j k = K.C k j i + K.C k j i
  rw [comm]
  apply sub_eq_zero.mp
  exact Eq.trans (by abel : _ = K.T i j k + -(-K.T j k i) +
    (K.T j k i + -K.T k j i) + (-K.T k j i + -(-K.T i j k))) h

lemma mulZero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  let _ := groupOf R
  apply add_left_cancel (a := R.mul a R.zero)
  change R.add _ _ = R.add _ _
  rw [← R.left_distrib, R.add_zero, R.add_zero]

lemma cancelPair (R : CommRingData) (a b : R.Carrier) :
    R.add (R.add a (R.neg b)) (R.add b (R.neg a)) = R.zero := by
  let _ := groupOf R
  change a + -b + (b + -a) = 0
  abel

lemma cycleSum (R : CommRingData) (a b c : R.Carrier) :
    R.add (R.add (R.add a (R.neg b)) (R.add b (R.neg c))) (R.add c (R.neg a)) = R.zero := by
  let _ := groupOf R
  change a + -b + (b + -c) + (c + -a) = 0
  abel

lemma countPairs (m : ℕ) :
    2 * (upperPairsAux m).length + m = m * m ∧
    (∀ p ∈ upperPairsAux m, p.1 < p.2 ∧ p.2 < m) := by
  induction m with
  | zero => simp [upperPairsAux]
  | succ m ih =>
    constructor
    · simp only [upperPairsAux, List.length_append, List.length_map, List.length_range]
      nlinarith [ih.1]
    · intro p hp
      simp only [upperPairsAux, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with hp | ⟨a, ha, rfl⟩
      · exact ⟨(ih.2 p hp).1, Nat.lt_succ_of_lt (ih.2 p hp).2⟩
      · exact ⟨ha, Nat.lt_succ_self m⟩

lemma deltaSum {m : ℕ} (f : Fin m → ℤ) (j : Fin m) (n : ℕ) (h : n ≤ m) :
    intSumAux (fun t => f t * (if t = j then 1 else 0)) n h =
      if j.val < n then f j else 0 := by
  induction n with
  | zero => simp [intSumAux]
  | succ n ih =>
    rw [intSumAux, ih]
    by_cases e : (⟨n, h⟩ : Fin m) = j
    · subst j
      simp
    · have ne : n ≠ j.val := fun he => e (Fin.ext he)
      simp [e, show j.val < n + 1 ↔ j.val < n by omega]

lemma zeroSum {m : ℕ} (n : ℕ) (h : n ≤ m) :
    intSumAux (fun _ => 0) n h = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [intSumAux, ih]

lemma periodic {m : ℕ} (K : AffineKilling m) :
    IsTorusPeriodic K ↔ ∀ i j, K.rot i j = 0 := by
  constructor
  · intro h i j
    have e := h (fun _ => 0) (fun t => if t = j then 1 else 0) i
    simp only [evalAffineKilling, zero_add, deltaSum, if_pos j.isLt, mul_zero, zeroSum] at e
    exact add_left_cancel e
  · intro h x v i
    simp [evalAffineKilling, h]

end OMA.Aux_mo_509263

open OMA.Aux_mo_509263

theorem OMA.solution : type_of% @OMA.S_mo_509263.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    obtain ⟨h, hp⟩ := countPairs m
    have h₁ : m * (m - 1) = m * m - m := by rw [Nat.mul_sub, Nat.mul_one]
    have h₂ : m * (m + 1) = m * m + m := by ring
    refine ⟨?_, hp, ?_, ?_, ?_⟩
    · unfold skewDim
      omega
    · unfold skewDim maxSymDim
      omega
    · unfold maxSymDim
      omega
    · intro hm
      have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
      unfold maxSymDim
      omega
  · intro R I K i j k
    exact ⟨jet R I K i j k, fun h => h _ _ (jet R I K i j k)⟩
  · intro R I g hg a i j k l
    unfold constCurvRiem
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [R.mul_comm (g j k) (g i l), R.mul_comm (g j l) (g i k),
        ← R.left_distrib, cancelPair, mulZero]
    · rw [← R.left_distrib, cancelPair, mulZero]
    · rw [hg k i, hg l j, hg k j, hg l i, R.mul_comm (g j k) (g i l)]
    · rw [hg k j, hg l k, hg l j, ← R.left_distrib, ← R.left_distrib, cycleSum, mulZero]
    · rw [hg j i]
  · intro m
    refine ⟨periodic, ?_⟩
    intro hm
    let K : AffineKilling m :=
      { trans := fun _ => 0
        rot := fun i j => (i.val : ℤ) - j.val
        rot_skew := by intros; omega }
    refine ⟨K, fun h => ?_⟩
    have e := (periodic K).mp h ⟨0, by omega⟩ ⟨1, hm⟩
    norm_num [K] at e
