import OMAStatements.S_mo_509263

namespace OMA.P_mo_509263

open OMA.S_mo_509263

/-! ### Elementary commutative ring lemmas -/

private theorem r_add_right_neg (R : CommRingData) (a : R.Carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem r_add_left_cancel (R : CommRingData) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_neg_unique (R : CommRingData) {a b : R.Carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply r_add_left_cancel R (a := a)
  rw [h, r_add_right_neg]

private theorem r_neg_neg (R : CommRingData) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (r_neg_unique R (R.add_left_neg a)).symm

private theorem r_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply r_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, R.add_zero]

private theorem r_neg_add (R : CommRingData) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply r_neg_unique R
  rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc,
    r_add_right_neg, R.add_zero, r_add_right_neg]

private theorem r_add_four_swap (R : CommRingData) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d]

private theorem r_neg_sub (R : CommRingData) (a b : R.Carrier) :
    R.neg (R.add a (R.neg b)) = R.add b (R.neg a) := by
  rw [r_neg_add, r_neg_neg, R.add_comm]

private theorem r_sub_add_sub_rev (R : CommRingData) (a b : R.Carrier) :
    R.add (R.add a (R.neg b)) (R.add b (R.neg a)) = R.zero := by
  rw [R.add_comm b (R.neg a), r_add_four_swap, r_add_right_neg, R.add_left_neg, R.add_zero]

/-! ### Part 1: 1-jet dimension count -/

private theorem mul_succ_even : ∀ m : Nat, ∃ q : Nat, m * (m + 1) = 2 * q
  | 0 => ⟨0, rfl⟩
  | m + 1 => by
    rcases mul_succ_even m with ⟨q, hq⟩
    refine ⟨q + (m + 1), ?_⟩
    rw [Nat.mul_add 2 q (m + 1), ← hq, Nat.mul_comm 2 (m + 1), Nat.mul_comm m (m + 1),
      ← Nat.mul_add (m + 1) m 2]

private theorem two_mul_maxSymDim (m : Nat) : 2 * maxSymDim m = m * (m + 1) := by
  rcases mul_succ_even m with ⟨q, hq⟩
  unfold maxSymDim
  rw [hq, Nat.mul_div_right q (by decide : 0 < 2)]

private theorem two_mul_skewDim (m : Nat) : 2 * skewDim m = m * (m - 1) := by
  cases m with
  | zero => rfl
  | succ k =>
    unfold skewDim
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub, Nat.mul_comm (k + 1) k]
    exact two_mul_maxSymDim k

private theorem add_skewDim_eq_maxSymDim_clean (m : Nat) : m + skewDim m = maxSymDim m := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Nat.mul_add, two_mul_skewDim, two_mul_maxSymDim]
  cases m with
  | zero => rfl
  | succ k =>
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub, Nat.mul_comm 2 (k + 1), ← Nat.mul_add (k + 1) 2 k, Nat.add_comm 2 k]

private theorem upperPairsAux_length : ∀ m : Nat, (upperPairsAux m).length = skewDim m
  | 0 => rfl
  | m + 1 => by
    unfold upperPairsAux
    rw [List.length_append, upperPairsAux_length m, List.length_map, List.length_range,
      Nat.add_comm]
    have h := add_skewDim_eq_maxSymDim_clean m
    unfold skewDim maxSymDim at h
    unfold skewDim
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub, Nat.mul_comm (m + 1) m]
    exact h

private theorem upperPairsAux_mem :
    ∀ (m : Nat) (p : Nat × Nat), p ∈ upperPairsAux m → p.1 < p.2 ∧ p.2 < m
  | 0, _, hp => nomatch hp
  | m + 1, p, hp => by
    unfold upperPairsAux at hp
    cases List.mem_append.mp hp with
    | inl h1 =>
      have ⟨h12, h2m⟩ := upperPairsAux_mem m p h1
      exact ⟨h12, Nat.lt_succ_of_lt h2m⟩
    | inr h2 =>
      rcases List.mem_map.mp h2 with ⟨i, hi, heq⟩
      have him : i < m := List.mem_range.mp hi
      rw [← heq]
      exact ⟨him, Nat.lt_succ_self m⟩

private theorem lt_maxSymDim_of_two_le {m : Nat} (hm : 2 ≤ m) : m < maxSymDim m := by
  rw [← add_skewDim_eq_maxSymDim_clean m]
  cases m with
  | zero => cases hm
  | succ k =>
    cases k with
    | zero => cases Nat.le_of_succ_le_succ hm
    | succ r =>
      have hpos : 0 < skewDim (r + 2) := by
        rw [← upperPairsAux_length (r + 2)]
        unfold upperPairsAux
        rw [List.length_append, List.length_map, List.length_range]
        exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ r) (Nat.le_add_left (r + 1) _)
      exact Nat.lt_add_of_pos_right hpos

theorem part1_dim_count (m : Nat) :
    (upperPairsAux m).length = skewDim m ∧
    (∀ p : Nat × Nat, p ∈ upperPairsAux m → p.1 < p.2 ∧ p.2 < m) ∧
    m + skewDim m = maxSymDim m ∧
    2 * maxSymDim m = m * (m + 1) ∧
    (2 ≤ m → m < maxSymDim m) :=
  ⟨upperPairsAux_length m, upperPairsAux_mem m, add_skewDim_eq_maxSymDim_clean m,
   two_mul_maxSymDim m, fun hm => lt_maxSymDim_of_two_le hm⟩

/-! ### Part 2: Kostant second-order Killing identity -/

theorem part2_kostant_identity (R : CommRingData) (Idx : Type) (K : KillingJetData R Idx)
    (i j k : Idx) :
    R.add (K.T i j k) (K.T i j k) = R.add (K.C k j i) (K.C k j i) ∧
    ((∀ x y : R.Carrier, R.add x x = R.add y y → x = y) → K.T i j k = K.C k j i) := by
  have hTskew : ∀ a b c : Idx, K.T a c b = R.neg (K.T a b c) :=
    fun a b c => r_neg_unique R (K.killing_skew a b c)
  have hCskew : ∀ a b c : Idx, K.C b a c = R.neg (K.C a b c) :=
    fun a b c => r_neg_unique R (K.curv_skew a b c)
  have h1 := K.ricci_comm i j k
  have h2 := K.ricci_comm j k i
  have h3 := K.ricci_comm k i j
  have hsum :
      R.add (R.add (R.add (K.T i j k) (R.neg (K.T j i k)))
        (R.neg (R.add (K.T j k i) (R.neg (K.T k j i)))))
        (R.add (K.T k i j) (R.neg (K.T i k j))) =
      R.add (R.add (K.C i j k) (R.neg (K.C j k i))) (K.C k i j) := by
    rw [h1, h2, h3]
  have hlhs :
      R.add (R.add (R.add (K.T i j k) (R.neg (K.T j i k)))
        (R.neg (R.add (K.T j k i) (R.neg (K.T k j i)))))
        (R.add (K.T k i j) (R.neg (K.T i k j))) =
      R.add (K.T i j k) (K.T i j k) := by
    rw [r_neg_sub, hTskew j i k, r_neg_neg, hTskew k j i, hTskew i j k, r_neg_neg]
    have hmid :
        R.add (R.add (K.T i j k) (R.neg (K.T j i k))) (R.add (K.T k j i) (K.T j i k)) =
        R.add (K.T i j k) (K.T k j i) := by
      rw [r_add_four_swap, R.add_left_neg, R.add_zero]
    rw [hmid, R.add_assoc, ← R.add_assoc (K.T k j i), r_add_right_neg, R.zero_add]
  have hrhs :
      R.add (R.add (K.C i j k) (R.neg (K.C j k i))) (K.C k i j) =
      R.add (K.C k j i) (K.C k j i) := by
    have hbi : R.add (K.C i j k) (K.C k i j) = R.neg (K.C j k i) := by
      have hb := K.bianchi1 i j k
      rw [R.add_comm (K.C i j k) (K.C j k i), R.add_assoc] at hb
      exact r_neg_unique R hb
    rw [R.add_assoc, R.add_comm (R.neg (K.C j k i)) (K.C k i j), ← R.add_assoc, hbi,
      ← hCskew j k i]
  have htwo : R.add (K.T i j k) (K.T i j k) = R.add (K.C k j i) (K.C k j i) :=
    hlhs.symm.trans (hsum.trans hrhs)
  exact ⟨htwo, fun h2c => h2c (K.T i j k) (K.C k j i) htwo⟩

/-! ### Part 3: Constant-curvature Riemann tensor identities -/

theorem part3_const_curv_riem (R : CommRingData) (Idx : Type)
    (g : Idx → Idx → R.Carrier) (hg : ∀ a b : Idx, g a b = g b a)
    (k0 : R.Carrier) (i j k l : Idx) :
    R.add (constCurvRiem R g k0 i j k l) (constCurvRiem R g k0 j i k l) = R.zero ∧
    R.add (constCurvRiem R g k0 i j k l) (constCurvRiem R g k0 i j l k) = R.zero ∧
    constCurvRiem R g k0 i j k l = constCurvRiem R g k0 k l i j ∧
    R.add (R.add (constCurvRiem R g k0 i j k l) (constCurvRiem R g k0 i k l j))
      (constCurvRiem R g k0 i l j k) = R.zero ∧
    constCurvRiem R g k0 i j i j =
      R.mul k0 (R.add (R.mul (g i i) (g j j)) (R.neg (R.mul (g i j) (g i j)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold constCurvRiem
    rw [← R.left_distrib, R.mul_comm (g j k) (g i l), R.mul_comm (g j l) (g i k),
      r_sub_add_sub_rev, r_mul_zero]
  · unfold constCurvRiem
    rw [← R.left_distrib, r_sub_add_sub_rev, r_mul_zero]
  · unfold constCurvRiem
    rw [hg k i, hg l j, hg k j, hg l i, R.mul_comm (g j k) (g i l)]
  · unfold constCurvRiem
    rw [← R.left_distrib, ← R.left_distrib]
    rw [hg k j, hg l k, hg l j]
    -- Terms: (g i k * g j l - g i l * g j k) + (g i l * g j k - g i j * g k l) + (g i j * g k l - g i k * g j l)
    have hstep1 :
        R.add
          (R.add (R.mul (g i k) (g j l)) (R.neg (R.mul (g i l) (g j k))))
          (R.add (R.mul (g i l) (g j k)) (R.neg (R.mul (g i j) (g k l)))) =
        R.add (R.mul (g i k) (g j l)) (R.neg (R.mul (g i j) (g k l))) := by
      rw [R.add_assoc, ← R.add_assoc (R.neg (R.mul (g i l) (g j k))),
        R.add_left_neg, R.zero_add]
    rw [hstep1, r_sub_add_sub_rev, r_mul_zero]
  · unfold constCurvRiem
    rw [hg j i]

/-! ### Part 4: Flat torus monodromy obstruction `(1) ↛ (2)` -/

private theorem intSumAux_zero {n : Nat} (f : Fin n → Int) (hf : ∀ k : Fin n, f k = 0) :
    ∀ (m : Nat) (hm : m ≤ n), intSumAux f m hm = 0
  | 0, _ => rfl
  | m + 1, hm => by
    change intSumAux f m (Nat.le_of_succ_le hm) + f ⟨m, hm⟩ = 0
    rw [intSumAux_zero f hf m (Nat.le_of_succ_le hm), hf ⟨m, hm⟩, Int.add_zero]

private def eVec {n : Nat} (j : Fin n) : Fin n → Int :=
  fun r => if r = j then 1 else 0

private theorem intSumAux_basis {n : Nat} (f : Fin n → Int) (j : Fin n) :
    ∀ (m : Nat) (hm : m ≤ n),
      intSumAux (fun k => f k * eVec j k) m hm = if j.val < m then f j else 0
  | 0, _ => by
    change 0 = if j.val < 0 then f j else 0
    rw [if_neg (Nat.not_lt_zero j.val)]
  | m + 1, hm => by
    change intSumAux (fun k => f k * eVec j k) m (Nat.le_of_succ_le hm) +
        f ⟨m, hm⟩ * eVec j ⟨m, hm⟩ = _
    rw [intSumAux_basis f j m (Nat.le_of_succ_le hm)]
    refine Decidable.byCases (p := j.val < m) (fun hlt => ?_) (fun hlt => ?_)
    · have hne : (⟨m, hm⟩ : Fin n) ≠ j := fun h => by
        have hv : m = j.val := congrArg Fin.val h
        exact Nat.lt_irrefl m (hv ▸ hlt)
      have he0 : eVec j ⟨m, hm⟩ = 0 := if_neg hne
      rw [he0, Int.mul_zero, Int.add_zero, if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
    · refine Decidable.byCases (p := j.val = m) (fun heq => ?_) (fun hne => ?_)
      · have hfeq : (⟨m, hm⟩ : Fin n) = j := Fin.ext heq.symm
        have he1 : eVec j ⟨m, hm⟩ = 1 := if_pos hfeq
        rw [he1, Int.mul_one, hfeq, if_neg hlt, Int.zero_add,
          if_pos (heq ▸ Nat.lt_succ_self m)]
      · have hne' : (⟨m, hm⟩ : Fin n) ≠ j := fun h => hne (congrArg Fin.val h).symm
        have he0 : eVec j ⟨m, hm⟩ = 0 := if_neg hne'
        have hnotlt : ¬ j.val < m + 1 := fun h => by
          cases Nat.lt_succ_iff_lt_or_eq.mp h with
          | inl h1 => exact hlt h1
          | inr h2 => exact hne h2
        rw [he0, Int.mul_zero, Int.add_zero, if_neg hlt, if_neg hnotlt]

private def rot01 (m : Nat) : AffineKilling m where
  trans := fun _ => 0
  rot := fun i j =>
    if i.val = 0 ∧ j.val = 1 then 1
    else if i.val = 1 ∧ j.val = 0 then -1
    else 0
  rot_skew := fun i j => by
    refine Decidable.byCases (p := i.val = 0 ∧ j.val = 1) (fun h01 => ?_) (fun h01 => ?_)
    · have h10 : ¬ (i.val = 1 ∧ j.val = 0) := fun h => Nat.noConfusion (h01.1.symm.trans h.1)
      have h01' : ¬ (j.val = 0 ∧ i.val = 1) := fun h => Nat.noConfusion (h01.2.symm.trans h.1)
      have h10' : j.val = 1 ∧ i.val = 0 := ⟨h01.2, h01.1⟩
      rw [if_pos h01, if_neg h01', if_pos h10']
      rfl
    · refine Decidable.byCases (p := i.val = 1 ∧ j.val = 0) (fun h10 => ?_) (fun h10 => ?_)
      · have h01' : j.val = 0 ∧ i.val = 1 := ⟨h10.2, h10.1⟩
        rw [if_neg h01, if_pos h10, if_pos h01']
        rfl
      · have h01' : ¬ (j.val = 0 ∧ i.val = 1) := fun h => h10 ⟨h.2, h.1⟩
        have h10' : ¬ (j.val = 1 ∧ i.val = 0) := fun h => h01 ⟨h.2, h.1⟩
        rw [if_neg h01, if_neg h10, if_neg h01', if_neg h10']
        rfl

theorem part4_torus_monodromy (m : Nat) :
    (∀ K : AffineKilling m, IsTorusPeriodic K ↔ ∀ i j : Fin m, K.rot i j = 0) ∧
    (2 ≤ m → ∃ K : AffineKilling m, ¬ IsTorusPeriodic K) := by
  have hiff : ∀ K : AffineKilling m, IsTorusPeriodic K ↔ ∀ i j : Fin m, K.rot i j = 0 := by
    intro K
    constructor
    · intro hper i j
      have h := hper (fun _ => 0) (eVec j) i
      unfold evalAffineKilling at h
      have h0 : intSumAux (fun k => K.rot i k * (0 : Int)) m (Nat.le_refl m) = 0 :=
        intSumAux_zero _ (fun k => Int.mul_zero (K.rot i k)) m (Nat.le_refl m)
      have hadd : (fun k => K.rot i k * ((0 : Int) + eVec j k)) =
          (fun k => K.rot i k * eVec j k) := by
        funext k; rw [Int.zero_add]
      rw [hadd, intSumAux_basis (fun k => K.rot i k) j m (Nat.le_refl m),
        if_pos j.isLt, h0, Int.add_zero] at h
      have hsub := congrArg (fun z : Int => -(K.trans i) + z) h
      rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add] at hsub
      exact hsub
    · intro hrot x v i
      unfold evalAffineKilling
      have h1 : intSumAux (fun j => K.rot i j * (x j + v j)) m (Nat.le_refl m) = 0 :=
        intSumAux_zero _ (fun j => by rw [hrot i j, Int.zero_mul]) m (Nat.le_refl m)
      have h2 : intSumAux (fun j => K.rot i j * x j) m (Nat.le_refl m) = 0 :=
        intSumAux_zero _ (fun j => by rw [hrot i j, Int.zero_mul]) m (Nat.le_refl m)
      rw [h1, h2]
  refine ⟨hiff, ?_⟩
  intro hm
  refine ⟨rot01 m, ?_⟩
  intro hper
  have hrot := (hiff (rot01 m)).mp hper
  let i0 : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩
  let j1 : Fin m := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hm⟩
  have hval := hrot i0 j1
  have h1 : (rot01 m).rot i0 j1 = 1 := rfl
  rw [h1] at hval
  exact absurd hval (by decide : (1 : Int) ≠ 0)

end OMA.P_mo_509263

theorem OMA.solution : type_of% @OMA.S_mo_509263.main :=
  ⟨OMA.P_mo_509263.part1_dim_count,
   OMA.P_mo_509263.part2_kostant_identity,
   OMA.P_mo_509263.part3_const_curv_riem,
   OMA.P_mo_509263.part4_torus_monodromy⟩
