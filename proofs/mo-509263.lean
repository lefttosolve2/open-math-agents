import OMAStatements.S_mo_509263
import Mathlib
-- Credit: @pankajarm

namespace OMA.X191w4A
open OMA.S_mo_509263

theorem upper_len (m : Nat) : (upperPairsAux m).length = ∑ i ∈ Finset.range m, i := by
  induction m with
  | zero => rfl
  | succ k ih => simp [upperPairsAux, ih, Finset.sum_range_succ]

theorem upper_mem (m : Nat) : ∀ p : Nat × Nat, p ∈ upperPairsAux m → p.1 < p.2 ∧ p.2 < m := by
  induction m with
  | zero => intro p hp; simp [upperPairsAux] at hp
  | succ k ih =>
    intro p hp
    simp only [upperPairsAux, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with hp | ⟨i, hi, rfl⟩
    · have := ih p hp; omega
    · simp; omega

theorem part1 (m : Nat) :
      (upperPairsAux m).length = skewDim m ∧
      (∀ p : Nat × Nat, p ∈ upperPairsAux m → p.1 < p.2 ∧ p.2 < m) ∧
      m + skewDim m = maxSymDim m ∧
      2 * maxSymDim m = m * (m + 1) ∧
      (2 ≤ m → m < maxSymDim m) := by
  have hs : skewDim m = ∑ i ∈ Finset.range m, i := by
    rw [Finset.sum_range_id]; rfl
  have hM : maxSymDim m = ∑ i ∈ Finset.range (m+1), i := by
    rw [Finset.sum_range_id]; simp [maxSymDim, Nat.mul_comm]
  have h2 : 2 * maxSymDim m = m * (m + 1) := by
    unfold maxSymDim
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  refine ⟨by rw [upper_len, hs], upper_mem m, ?_, h2, ?_⟩
  · rw [hs, hM, Finset.sum_range_succ]; omega
  · intro hm; nlinarith

theorem part2 (R : CommRingData) (Idx : Type) (K : KillingJetData R Idx) (i j k : Idx) :
      R.add (K.T i j k) (K.T i j k) = R.add (K.C k j i) (K.C k j i) ∧
      ((∀ x y : R.Carrier, R.add x x = R.add y y → x = y) → K.T i j k = K.C k j i) := by
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI G : AddCommGroup R.Carrier :=
    { zero := R.zero, add := R.add, neg := R.neg, add_assoc := R.add_assoc,
      zero_add := R.zero_add, add_zero := R.add_zero, add_comm := R.add_comm,
      neg_add_cancel := R.add_left_neg, nsmul := nsmulRec, zsmul := zsmulRec }
  have ha : ∀ a b : R.Carrier, R.add a b = a + b := fun _ _ => rfl
  have hn : ∀ a : R.Carrier, R.neg a = -a := fun _ => rfl
  have hz : R.zero = (0 : R.Carrier) := rfl
  have e1 : K.T i j k + K.T j k i + K.T k i j + (K.T i j k + K.T j k i + K.T k i j) = 0 := by
    have b := K.bianchi1 i j k
    have c1 := K.ricci_comm i j k
    have c2 := K.ricci_comm j k i
    have c3 := K.ricci_comm k i j
    have s1 := K.killing_skew i k j
    have s2 := K.killing_skew j i k
    have s3 := K.killing_skew k j i
    simp only [ha, hn, hz] at *
    rw [← c1, ← c2, ← c3] at b
    have x1 : K.T i k j = -K.T i j k := eq_neg_of_add_eq_zero_left s1
    have x2 : K.T j i k = -K.T j k i := eq_neg_of_add_eq_zero_left s2
    have x3 : K.T k j i = -K.T k i j := eq_neg_of_add_eq_zero_left s3
    rw [x1, x2, x3] at b
    rw [← b]; abel
  have e2 : K.C k j i = K.T i j k - (K.T i j k + K.T j k i + K.T k i j) := by
    have c := K.ricci_comm k j i
    have s3 := K.killing_skew k j i
    simp only [ha, hn, hz] at *
    have x3 : K.T k j i = -K.T k i j := eq_neg_of_add_eq_zero_left s3
    rw [← c, x3]; abel
  have key : R.add (K.T i j k) (K.T i j k) = R.add (K.C k j i) (K.C k j i) := by
    simp only [ha]
    rw [e2]
    have : K.T i j k + K.T i j k
        = (K.T i j k - (K.T i j k + K.T j k i + K.T k i j))
          + (K.T i j k - (K.T i j k + K.T j k i + K.T k i j))
          + (K.T i j k + K.T j k i + K.T k i j + (K.T i j k + K.T j k i + K.T k i j)) := by abel
    rw [this, e1, add_zero]
  exact ⟨key, fun h => h _ _ key⟩

theorem mul_zero' (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (fun t => R.add (R.neg (R.mul a R.zero)) t) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

def toCR (R : CommRingData) : CommRing R.Carrier :=
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : One R.Carrier := ⟨R.one⟩
  { zero := R.zero, one := R.one, add := R.add, neg := R.neg, mul := R.mul,
    add_assoc := R.add_assoc, zero_add := R.zero_add, add_zero := R.add_zero,
    add_comm := R.add_comm, neg_add_cancel := R.add_left_neg, nsmul := nsmulRec,
    zsmul := zsmulRec, mul_assoc := R.mul_assoc, one_mul := R.one_mul, mul_one := R.mul_one,
    mul_comm := R.mul_comm, left_distrib := R.left_distrib,
    right_distrib := fun a b c => by
      show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
      rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]
    zero_mul := fun a => by
      show R.mul R.zero a = R.zero
      rw [R.mul_comm]; exact mul_zero' R a
    mul_zero := fun a => mul_zero' R a }

theorem part3 (R : CommRingData) (Idx : Type) (g : Idx → Idx → R.Carrier)
      (hg : ∀ a b : Idx, g a b = g b a) (k0 : R.Carrier) (i j k l : Idx) :
      R.add (constCurvRiem R g k0 i j k l) (constCurvRiem R g k0 j i k l) = R.zero ∧
      R.add (constCurvRiem R g k0 i j k l) (constCurvRiem R g k0 i j l k) = R.zero ∧
      constCurvRiem R g k0 i j k l = constCurvRiem R g k0 k l i j ∧
      R.add (R.add (constCurvRiem R g k0 i j k l) (constCurvRiem R g k0 i k l j))
        (constCurvRiem R g k0 i l j k) = R.zero ∧
      constCurvRiem R g k0 i j i j =
        R.mul k0 (R.add (R.mul (g i i) (g j j)) (R.neg (R.mul (g i j) (g i j)))) := by
  let _ := toCR R
  have ha : ∀ a b : R.Carrier, R.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R.Carrier, R.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R.Carrier, R.neg a = -a := fun _ => rfl
  have hz : R.zero = (0 : R.Carrier) := rfl
  simp only [constCurvRiem, ha, hm, hn, hz]
  rw [hg k i, hg l i, hg l j, hg k j, hg j i, hg l k]
  refine ⟨by ring, by ring, by ring, by ring, rfl⟩

theorem intSum_eq {n : Nat} (f : Fin n → Int) (m : Nat) (h : m ≤ n) :
    intSumAux f m h = ∑ i ∈ Finset.range m, (if hi : i < n then f ⟨i, hi⟩ else 0) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le h)]
    simp only [intSumAux]
    rw [dif_pos (show k < n from h)]

theorem intSum_full {n : Nat} (f : Fin n → Int) :
    intSumAux f n (Nat.le_refl n) = ∑ i, f i := by
  rw [intSum_eq]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < n then f ⟨i, hi⟩ else 0) n]
  simp

theorem eval_eq {m : Nat} (K : AffineKilling m) (x : Fin m → Int) (i : Fin m) :
    evalAffineKilling K x i = K.trans i + ∑ j, K.rot i j * x j := by
  unfold evalAffineKilling; rw [intSum_full]

theorem part4_iff {m : Nat} (K : AffineKilling m) :
    IsTorusPeriodic K ↔ ∀ i j : Fin m, K.rot i j = 0 := by
  constructor
  · intro h i j
    have := h 0 (Pi.single j 1) i
    rw [eval_eq, eval_eq] at this
    simpa [Pi.single_apply, mul_ite] using this
  · intro h x v i
    rw [eval_eq, eval_eq]
    simp [h]

theorem part4 (m : Nat) :
      (∀ K : AffineKilling m, IsTorusPeriodic K ↔ ∀ i j : Fin m, K.rot i j = 0) ∧
      (2 ≤ m → ∃ K : AffineKilling m, ¬ IsTorusPeriodic K) := by
  refine ⟨part4_iff, fun hm => ?_⟩
  let K : AffineKilling m :=
    { trans := 0,
      rot := fun i j => if i.val = 0 ∧ j.val = 1 then 1 else
        if i.val = 1 ∧ j.val = 0 then -1 else 0,
      rot_skew := fun i j => by split_ifs <;> omega }
  refine ⟨K, fun h => ?_⟩
  have := (part4_iff K).1 h ⟨0, by omega⟩ ⟨1, by omega⟩
  simp [K] at this

end OMA.X191w4A

theorem OMA.solution : type_of% @OMA.S_mo_509263.main :=
  ⟨OMA.X191w4A.part1, OMA.X191w4A.part2, OMA.X191w4A.part3, OMA.X191w4A.part4⟩
