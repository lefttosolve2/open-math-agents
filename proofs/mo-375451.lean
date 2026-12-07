import OMAStatements.S_mo_375451
import Mathlib

/-!
# Refutation of the infinite solvable subgroup dichotomy

We refute `OMA.S_mo_375451.main` by constructing an explicit 2-generated,
3-step solvable central extension `CounterEx` of the lamplighter group
`(ZMod 3) wr Z` by an infinite elementary abelian 3-group `Center := ℕ →₀ ZMod 3`.
-/

namespace OMA.P_mo_375451

open OMA.S_mo_375451

abbrev Lamps := ℤ →₀ ZMod 3
abbrev Center := ℕ →₀ ZMod 3

noncomputable def shift (s : ℤ) (u : Lamps) : Lamps :=
  u.equivMapDomain (Equiv.addRight s)

lemma shift_apply (s : ℤ) (u : Lamps) (i : ℤ) : shift s u i = u (i - s) := by
  rw [shift, Finsupp.equivMapDomain_apply]
  congr 1

lemma shift_zero (u : Lamps) : shift 0 u = u := by
  ext i
  rw [shift_apply, sub_zero]

lemma shift_add (s₁ s₂ : ℤ) (u : Lamps) : shift (s₁ + s₂) u = shift s₁ (shift s₂ u) := by
  ext i
  rw [shift_apply, shift_apply, shift_apply]
  congr 1
  omega

lemma shift_map_zero (s : ℤ) : shift s 0 = 0 := by
  ext i
  simp [shift_apply]

lemma shift_map_add (s : ℤ) (u v : Lamps) : shift s (u + v) = shift s u + shift s v := by
  ext i
  simp [shift_apply]

lemma shift_map_neg (s : ℤ) (u : Lamps) : shift s (-u) = -(shift s u) := by
  ext i
  simp [shift_apply]

lemma shift_single (s i : ℤ) (a : ZMod 3) :
    shift s (Finsupp.single i a) = Finsupp.single (i + s) a := by
  ext j
  rw [shift_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : i = j - s
  · have h' : i + s = j := by omega
    rw [if_pos h, if_pos h']
  · have h' : i + s ≠ j := by omega
    rw [if_neg h, if_neg h']

noncomputable def betaTerm (i j : ℤ) (a b : ZMod 3) : Center :=
  if i < j then Finsupp.single (j - i - 1).toNat (a * b) else 0

lemma betaTerm_zero_left (i j : ℤ) (b : ZMod 3) : betaTerm i j 0 b = 0 := by
  simp [betaTerm]

lemma betaTerm_zero_right (i j : ℤ) (a : ZMod 3) : betaTerm i j a 0 = 0 := by
  simp [betaTerm]

lemma betaTerm_add_left (i j : ℤ) (a₁ a₂ b : ZMod 3) :
    betaTerm i j (a₁ + a₂) b = betaTerm i j a₁ b + betaTerm i j a₂ b := by
  by_cases h : i < j
  · simp [betaTerm, h, add_mul, Finsupp.single_add]
  · simp [betaTerm, h]

lemma betaTerm_add_right (i j : ℤ) (a b₁ b₂ : ZMod 3) :
    betaTerm i j a (b₁ + b₂) = betaTerm i j a b₁ + betaTerm i j a b₂ := by
  by_cases h : i < j
  · simp [betaTerm, h, mul_add, Finsupp.single_add]
  · simp [betaTerm, h]

lemma betaTerm_shift (s i j : ℤ) (a b : ZMod 3) :
    betaTerm (i + s) (j + s) a b = betaTerm i j a b := by
  have hij : i + s < j + s ↔ i < j := by omega
  have hdiff : (j + s - (i + s) - 1).toNat = (j - i - 1).toNat := by
    congr 1
    omega
  simp only [betaTerm, hij, hdiff]

noncomputable def beta (u v : Lamps) : Center :=
  u.sum fun i a => v.sum fun j b => betaTerm i j a b

lemma beta_zero_left (v : Lamps) : beta 0 v = 0 := by
  simp [beta]

lemma beta_zero_right (u : Lamps) : beta u 0 = 0 := by
  simp [beta]

lemma beta_single_single (i j : ℤ) (a b : ZMod 3) :
    beta (Finsupp.single i a) (Finsupp.single j b) = betaTerm i j a b := by
  rw [beta, Finsupp.sum_single_index (by simp [betaTerm_zero_left])]
  exact Finsupp.sum_single_index (betaTerm_zero_right i j a)

lemma beta_add_left (u₁ u₂ v : Lamps) : beta (u₁ + u₂) v = beta u₁ v + beta u₂ v := by
  rw [beta, Finsupp.sum_add_index']
  · rfl
  · intro i
    simp [betaTerm_zero_left]
  · intro i a₁ a₂
    simp only [betaTerm_add_left]
    rw [Finsupp.sum_add]

lemma beta_add_right (u v₁ v₂ : Lamps) : beta u (v₁ + v₂) = beta u v₁ + beta u v₂ := by
  rw [beta]
  have h : ∀ i a, (v₁ + v₂).sum (fun j b => betaTerm i j a b) =
      v₁.sum (fun j b => betaTerm i j a b) + v₂.sum (fun j b => betaTerm i j a b) := by
    intro i a
    exact Finsupp.sum_add_index' (fun j => betaTerm_zero_right i j a)
      (fun j b₁ b₂ => betaTerm_add_right i j a b₁ b₂)
  simp_rw [h]
  rw [Finsupp.sum_add]
  rfl

lemma beta_neg_left (u v : Lamps) : beta (-u) v = -(beta u v) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← beta_add_left, neg_add_cancel, beta_zero_left]

lemma beta_neg_right (u v : Lamps) : beta u (-v) = -(beta u v) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← beta_add_right, neg_add_cancel, beta_zero_right]

lemma beta_shift (s : ℤ) (u v : Lamps) : beta (shift s u) (shift s v) = beta u v := by
  induction u using Finsupp.induction_linear with
  | zero =>
    rw [shift_map_zero, beta_zero_left, beta_zero_left]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [shift_map_add, beta_add_left, beta_add_left, ih₁, ih₂]
  | single i a =>
    induction v using Finsupp.induction_linear with
    | zero =>
      rw [shift_map_zero, beta_zero_right, beta_zero_right]
    | add v₁ v₂ ih₁ ih₂ =>
      rw [shift_map_add, beta_add_right, beta_add_right, ih₁, ih₂]
    | single j b =>
      rw [shift_single, shift_single, beta_single_single, beta_single_single, betaTerm_shift]

lemma beta_apply (u v : Lamps) (d : ℕ) :
    beta u v d = ∑ i ∈ u.support, ∑ j ∈ v.support,
      if i < j ∧ (j - i - 1).toNat = d then u i * v j else 0 := by
  rw [beta]
  simp only [Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j
  · by_cases h2 : (j - i - 1).toNat = d
    · rw [betaTerm, if_pos h1, Finsupp.single_apply, if_pos h2, if_pos ⟨h1, h2⟩]
    · rw [betaTerm, if_pos h1, Finsupp.single_apply, if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [betaTerm, if_neg h1, Finsupp.zero_apply, if_neg (fun h => h1 h.1)]

lemma beta_eq_zero_of_all_ge (u v : Lamps) (h : ∀ i ∈ u.support, ∀ j ∈ v.support, j ≤ i) :
    beta u v = 0 := by
  ext d
  rw [beta_apply, Finsupp.zero_apply]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  have hji : j ≤ i := h i hi j hj
  simp [not_lt.mpr hji]

structure CounterEx where
  z : Center
  u : Lamps
  s : ℤ

lemma counterEx_ext {x y : CounterEx} (hz : x.z = y.z) (hu : x.u = y.u) (hs : x.s = y.s) :
    x = y := by
  cases x
  cases y
  simp only [CounterEx.mk.injEq]
  exact ⟨hz, hu, hs⟩

noncomputable instance : Group CounterEx where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.z + y.z + beta x.u (shift x.s y.u), x.u + shift x.s y.u, x.s + y.s⟩
  inv x := ⟨-x.z + beta x.u x.u, -(shift (-x.s) x.u), -x.s⟩
  mul_assoc x y z := by
    apply counterEx_ext
    · change (x.z + y.z + beta x.u (shift x.s y.u)) + z.z +
          beta (x.u + shift x.s y.u) (shift (x.s + y.s) z.u) =
        x.z + (y.z + z.z + beta y.u (shift y.s z.u)) +
          beta x.u (shift x.s (y.u + shift y.s z.u))
      rw [shift_add, shift_map_add, beta_add_left, beta_add_right,
        beta_shift x.s y.u (shift y.s z.u)]
      abel
    · change (x.u + shift x.s y.u) + shift (x.s + y.s) z.u =
        x.u + shift x.s (y.u + shift y.s z.u)
      rw [shift_add, shift_map_add, add_assoc]
    · exact add_assoc x.s y.s z.s
  one_mul x := by
    apply counterEx_ext
    · change 0 + x.z + beta 0 (shift 0 x.u) = x.z
      rw [beta_zero_left, zero_add, add_zero]
    · change 0 + shift 0 x.u = x.u
      rw [shift_zero, zero_add]
    · exact zero_add x.s
  mul_one x := by
    apply counterEx_ext
    · change x.z + 0 + beta x.u (shift x.s 0) = x.z
      rw [shift_map_zero, beta_zero_right, add_zero, add_zero]
    · change x.u + shift x.s 0 = x.u
      rw [shift_map_zero, add_zero]
    · exact add_zero x.s
  inv_mul_cancel x := by
    apply counterEx_ext
    · change (-x.z + beta x.u x.u) + x.z + beta (-(shift (-x.s) x.u)) (shift (-x.s) x.u) = 0
      rw [beta_neg_left, beta_shift]
      abel
    · change -(shift (-x.s) x.u) + shift (-x.s) x.u = 0
      exact neg_add_cancel _
    · exact neg_add_cancel x.s

lemma mul_z (x y : CounterEx) :
    (x * y).z = x.z + y.z + beta x.u (shift x.s y.u) := rfl

lemma mul_u (x y : CounterEx) : (x * y).u = x.u + shift x.s y.u := rfl

lemma mul_s (x y : CounterEx) : (x * y).s = x.s + y.s := rfl

lemma one_z : (1 : CounterEx).z = 0 := rfl

lemma one_u : (1 : CounterEx).u = 0 := rfl

lemma one_s : (1 : CounterEx).s = 0 := rfl

lemma inv_z (x : CounterEx) : (x⁻¹).z = -x.z + beta x.u x.u := rfl

lemma inv_u (x : CounterEx) : (x⁻¹).u = -(shift (-x.s) x.u) := rfl

lemma inv_s (x : CounterEx) : (x⁻¹).s = -x.s := rfl

lemma npow_s (x : CounterEx) : ∀ n : ℕ, (x ^ n).s = (n : ℤ) * x.s
  | 0 => by simp [one_s]
  | n + 1 => by
    rw [pow_succ, mul_s, npow_s x n]
    push_cast
    ring

lemma zpow_s (x : CounterEx) : ∀ n : ℤ, (x ^ n).s = n * x.s
  | Int.ofNat n => by
    rw [Int.ofNat_eq_natCast, zpow_natCast, npow_s]
  | Int.negSucc n => by
    rw [zpow_negSucc, inv_s, npow_s, Int.negSucc_eq]
    push_cast
    ring

lemma three_zmod3 (a : ZMod 3) : a + a + a = 0 := by
  fin_cases a <;> rfl

lemma three_center (z : Center) : z + z + z = 0 := by
  ext k
  simp [three_zmod3]

lemma three_lamps (u : Lamps) : u + u + u = 0 := by
  ext i
  simp [three_zmod3]

lemma ker_cube_eq_one (x : CounterEx) (hs : x.s = 0) : x ^ 3 = 1 := by
  have hx2z : (x * x).z = x.z + x.z + beta x.u x.u := by
    rw [mul_z, hs, shift_zero]
  have hx2u : (x * x).u = x.u + x.u := by
    rw [mul_u, hs, shift_zero]
  have hx2s : (x * x).s = 0 := by
    rw [mul_s, hs, add_zero]
  have hx3 : x ^ 3 = (x * x) * x := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
  rw [hx3]
  apply counterEx_ext
  · rw [mul_z, hx2z, hx2u, hx2s, shift_zero, beta_add_left, one_z]
    calc (x.z + x.z + beta x.u x.u) + x.z + (beta x.u x.u + beta x.u x.u)
        = (x.z + x.z + x.z) + (beta x.u x.u + beta x.u x.u + beta x.u x.u) := by abel
      _ = 0 + 0 := by rw [three_center, three_center]
      _ = 0 := zero_add 0
  · rw [mul_u, hx2u, hx2s, shift_zero, three_lamps, one_u]
  · rw [mul_s, hx2s, hs, add_zero, one_s]

lemma center_mul_center (z₁ z₂ : Center) :
    (⟨z₁, 0, 0⟩ : CounterEx) * ⟨z₂, 0, 0⟩ = ⟨z₁ + z₂, 0, 0⟩ := by
  apply counterEx_ext <;> simp [mul_z, mul_u, mul_s, shift_map_zero, beta_zero_left]

lemma center_comm (z : Center) (x : CounterEx) :
    (⟨z, 0, 0⟩ : CounterEx) * x = x * ⟨z, 0, 0⟩ := by
  apply counterEx_ext
  · simp [mul_z, beta_zero_left, beta_zero_right, shift_map_zero, add_comm]
  · simp [mul_u, shift_zero, shift_map_zero]
  · simp [mul_s]

noncomputable def toLamplighter : CounterEx →* Lamplighter 3 where
  toFun x := ⟨x.u, x.s⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma toLamplighter_u (x : CounterEx) : (toLamplighter x).lamps = x.u := rfl

lemma toLamplighter_s (x : CounterEx) : (toLamplighter x).pos = x.s := rfl

lemma lamplighter_conj_lamps (a b : Lamplighter 3) (hb : b.pos = 0) :
    (a * b * a⁻¹).lamps = shift a.pos b.lamps := by
  have h1 : (a * b * a⁻¹).lamps =
      a.lamps + b.lamps.equivMapDomain (Equiv.addRight a.pos) +
        (-(a.lamps.equivMapDomain (Equiv.addRight (-a.pos)))).equivMapDomain
          (Equiv.addRight (a.pos + b.pos)) := rfl
  rw [h1, hb, add_zero]
  ext i
  simp only [Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply,
    Finsupp.equivMapDomain_apply]
  have hidx : (Equiv.addRight (-a.pos)).symm ((Equiv.addRight a.pos).symm i) = i := by
    show (i + -a.pos) + -(-a.pos) = i
    omega
  rw [hidx, shift, Finsupp.equivMapDomain_apply]
  abel

lemma infinite_counterEx : Infinite CounterEx :=
  Infinite.of_injective (fun s : ℤ => (⟨0, 0, s⟩ : CounterEx)) (fun _ _ h => by
    injection h)

def kerSub : Subgroup CounterEx where
  carrier := {x | x.s = 0}
  mul_mem' {x y} hx hy := by show (x * y).s = 0; rw [mul_s, hx, hy, zero_add]
  one_mem' := one_s
  inv_mem' {x} hx := by show (x⁻¹).s = 0; rw [inv_s, hx, neg_zero]

def centSub : Subgroup CounterEx where
  carrier := {x | x.u = 0 ∧ x.s = 0}
  mul_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · show (x * y).u = 0
      rw [mul_u, hx.1, hy.1, shift_map_zero, zero_add]
    · show (x * y).s = 0
      rw [mul_s, hx.2, hy.2, zero_add]
  one_mem' := ⟨one_u, one_s⟩
  inv_mem' {x} hx := by
    refine ⟨?_, ?_⟩
    · show (x⁻¹).u = 0
      rw [inv_u, hx.1, shift_map_zero, neg_zero]
    · show (x⁻¹).s = 0
      rw [inv_s, hx.2, neg_zero]

lemma solvable_counterEx : Group.IsSolvable CounterEx := by
  rw [Group.isSolvable_def]
  refine ⟨3, ?_⟩
  have h1 : derivedSeries CounterEx 1 ≤ kerSub := by
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
    intro x _ y _
    change (x * y * x⁻¹ * y⁻¹).s = 0
    simp only [mul_s, inv_s]
    ring
  have h2 : derivedSeries CounterEx 2 ≤ centSub := by
    rw [derivedSeries_succ]
    refine le_trans (Subgroup.commutator_mono h1 h1) ?_
    rw [Subgroup.commutator_le]
    intro x hx y hy
    change x.s = 0 at hx
    change y.s = 0 at hy
    refine ⟨?_, ?_⟩
    · change (x * y * x⁻¹ * y⁻¹).u = 0
      simp only [mul_u, mul_s, inv_u, inv_s, hx, hy, neg_zero, add_zero, shift_zero]
      abel
    · change (x * y * x⁻¹ * y⁻¹).s = 0
      simp only [mul_s, inv_s, hx, hy, neg_zero, add_zero]
  have h3 : derivedSeries CounterEx 3 ≤ ⊥ := by
    rw [derivedSeries_succ]
    refine le_trans (Subgroup.commutator_mono h2 h2) ?_
    rw [Subgroup.commutator_le]
    intro x hx y hy
    change x.u = 0 ∧ x.s = 0 at hx
    change y.u = 0 ∧ y.s = 0 at hy
    rw [Subgroup.mem_bot]
    rw [commutatorElement_def]
    apply counterEx_ext
    · simp only [mul_z, mul_u, mul_s, inv_z, inv_u, inv_s, hx.1, hx.2, hy.1, hy.2,
        neg_zero, add_zero, shift_map_zero, beta_zero_right, one_z]
      abel
    · simp only [mul_u, mul_s, inv_u, inv_s, hx.1, hx.2, hy.1, hy.2,
        neg_zero, add_zero, shift_map_zero, one_u, neg_zero]
    · simp only [mul_s, inv_s, hx.2, hy.2, neg_zero, add_zero, one_s]
  exact eq_bot_iff.mpr h3

noncomputable def genT : CounterEx := ⟨0, 0, 1⟩
noncomputable def genX0 : CounterEx := ⟨0, Finsupp.single 0 1, 0⟩
noncomputable def lampElem (i : ℤ) : CounterEx := ⟨0, Finsupp.single i 1, 0⟩
noncomputable def centElem (k : ℕ) : CounterEx := ⟨Finsupp.single k 1, 0, 0⟩

lemma genT_pow : ∀ m : ℕ, genT ^ m = ⟨0, 0, (m : ℤ)⟩
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ, genT_pow m]
    apply counterEx_ext
    · simp [mul_z, genT, beta_zero_left]
    · simp [mul_u, genT, shift_map_zero]
    · simp [mul_s, genT]

lemma genT_zpow (n : ℤ) : genT ^ n = ⟨0, 0, n⟩ := by
  cases n with
  | ofNat m => exact genT_pow m
  | negSucc m =>
    rw [zpow_negSucc, genT_pow (m + 1)]
    apply counterEx_ext
    · simp [inv_z, beta_zero_left]
    · simp [inv_u, shift_map_zero]
    · simp [inv_s, Int.negSucc_eq]

lemma genT_conj_genX0 (i : ℤ) : genT ^ i * genX0 * genT ^ (-i) = lampElem i := by
  rw [genT_zpow i, genT_zpow (-i)]
  apply counterEx_ext
  · simp [mul_z, genX0, lampElem, beta_zero_left, beta_zero_right, shift_map_zero]
  · simp [mul_u, genX0, lampElem, shift_map_zero, shift_single]
  · simp [mul_s, genX0, lampElem]

lemma lampElem_inv (i : ℤ) : (lampElem i)⁻¹ = ⟨0, -(Finsupp.single i 1), 0⟩ := by
  apply counterEx_ext
  · simp [inv_z, lampElem, beta_single_single, betaTerm]
  · simp [inv_u, lampElem, shift_zero]
  · rfl

lemma lampElem_commutator (k : ℕ) :
    lampElem 0 * lampElem (k + 1) * (lampElem 0)⁻¹ * (lampElem (k + 1))⁻¹ = centElem k := by
  have hk : (0 : ℤ) < (k : ℤ) + 1 := by omega
  have hto : ((k : ℤ) + 1 - 0 - 1).toNat = k := by omega
  have hb0k : beta (Finsupp.single 0 (1 : ZMod 3)) (Finsupp.single ((k : ℤ) + 1) 1) =
      Finsupp.single k 1 := by
    rw [beta_single_single, betaTerm, if_pos hk, hto, one_mul]
  have hbk0 : beta (Finsupp.single ((k : ℤ) + 1) (1 : ZMod 3)) (Finsupp.single 0 1) = 0 := by
    rw [beta_single_single, betaTerm, if_neg (by omega)]
  have hb00 : beta (Finsupp.single (0 : ℤ) (1 : ZMod 3)) (Finsupp.single 0 1) = 0 := by
    rw [beta_single_single, betaTerm, if_neg (by omega)]
  have hbkk : beta (Finsupp.single ((k : ℤ) + 1) (1 : ZMod 3)) (Finsupp.single ((k : ℤ) + 1) 1) = 0 := by
    rw [beta_single_single, betaTerm, if_neg (by omega)]
  have h1 : lampElem 0 * lampElem (k + 1) =
      ⟨Finsupp.single k 1, Finsupp.single 0 1 + Finsupp.single ((k : ℤ) + 1) 1, 0⟩ := by
    apply counterEx_ext
    · simp [mul_z, lampElem, shift_zero, hb0k]
    · simp [mul_u, lampElem, shift_zero]
    · rfl
  have h2 : (lampElem 0)⁻¹ * (lampElem (k + 1))⁻¹ =
      ⟨Finsupp.single k 1, -(Finsupp.single 0 1 + Finsupp.single ((k : ℤ) + 1) 1), 0⟩ := by
    rw [lampElem_inv 0, lampElem_inv (k + 1)]
    apply counterEx_ext
    · simp [mul_z, shift_zero, beta_neg_left, beta_neg_right, hb0k]
    · simp [mul_u, shift_zero]
      abel
    · rfl
  rw [mul_assoc (lampElem 0 * lampElem (k + 1)) (lampElem 0)⁻¹ (lampElem (k + 1))⁻¹, h1, h2]
  apply counterEx_ext
  · simp [mul_z, centElem, shift_zero, beta_neg_right, beta_add_left, beta_add_right,
      hb0k, hbk0, hb00, hbkk]
  · simp [mul_u, centElem, shift_zero]
  · rfl

lemma fg_counterEx : Group.FG CounterEx := by
  rw [Group.fg_iff]
  refine ⟨{genT, genX0}, ?_, by simp⟩
  rw [eq_top_iff]
  intro x _
  set H : Subgroup CounterEx := Subgroup.closure ({genT, genX0} : Set CounterEx)
  have ht : genT ∈ H := Subgroup.subset_closure (by simp)
  have hx0 : genX0 ∈ H := Subgroup.subset_closure (by simp)
  have htz : ∀ n : ℤ, genT ^ n ∈ H := fun n => H.zpow_mem ht n
  have htl : ∀ i : ℤ, lampElem i ∈ H := fun i => by
    rw [← genT_conj_genX0 i]
    exact H.mul_mem (H.mul_mem (htz i) hx0) (htz (-i))
  have hcentk : ∀ k : ℕ, centElem k ∈ H := fun k => by
    rw [← lampElem_commutator k]
    exact H.mul_mem (H.mul_mem (H.mul_mem (htl 0) (htl (k + 1))) (H.inv_mem (htl 0)))
      (H.inv_mem (htl (k + 1)))
  have hcent_all : ∀ z : Center, (⟨z, 0, 0⟩ : CounterEx) ∈ H := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => exact H.one_mem
    | add z₁ z₂ ih₁ ih₂ =>
      rw [← center_mul_center]
      exact H.mul_mem ih₁ ih₂
    | single k a =>
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
      rcases ha with rfl | rfl | rfl
      · simp only [Finsupp.single_zero]
        exact H.one_mem
      · exact hcentk k
      · have h2 : (⟨Finsupp.single k (2 : ZMod 3), 0, 0⟩ : CounterEx) =
            centElem k * centElem k := by
          rw [centElem, center_mul_center, ← Finsupp.single_add]
          rfl
        rw [h2]
        exact H.mul_mem (hcentk k) (hcentk k)
  have hlamp_all : ∀ u : Lamps, (⟨0, u, 0⟩ : CounterEx) ∈ H := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => exact H.one_mem
    | add u₁ u₂ ih₁ ih₂ =>
      have hdecomp : (⟨0, u₁ + u₂, 0⟩ : CounterEx) =
          ⟨-(beta u₁ u₂), 0, 0⟩ * ((⟨0, u₁, 0⟩ : CounterEx) * ⟨0, u₂, 0⟩) := by
        apply counterEx_ext
        · simp [mul_z, shift_zero, beta_zero_left]
        · simp [mul_u, shift_zero]
        · rfl
      rw [hdecomp]
      exact H.mul_mem (hcent_all (-(beta u₁ u₂))) (H.mul_mem ih₁ ih₂)
    | single i a =>
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
      rcases ha with rfl | rfl | rfl
      · simp only [Finsupp.single_zero]
        exact H.one_mem
      · exact htl i
      · have h2 : (⟨0, Finsupp.single i (2 : ZMod 3), 0⟩ : CounterEx) =
            lampElem i * lampElem i := by
          apply counterEx_ext
          · simp [mul_z, lampElem, shift_zero, beta_single_single, betaTerm]
          · simp [mul_u, lampElem, shift_zero, ← Finsupp.single_add]
            rfl
          · rfl
        rw [h2]
        exact H.mul_mem (htl i) (htl i)
  have hx_decomp : x = ⟨x.z, 0, 0⟩ * ⟨0, x.u, 0⟩ * genT ^ x.s := by
    rw [genT_zpow x.s]
    apply counterEx_ext
    · simp [mul_z, shift_zero, shift_map_zero, beta_zero_left, beta_zero_right]
    · simp [mul_u, shift_zero, shift_map_zero]
    · simp [mul_s]
  rw [hx_decomp]
  exact H.mul_mem (H.mul_mem (hcent_all x.z) (hlamp_all x.u)) (htz x.s)

lemma not_virtuallyCyclic_counterEx : ¬ IsVirtuallyCyclic CounterEx := by
  rintro ⟨H, hfin, hcyc⟩
  have : Infinite CounterEx := infinite_counterEx
  have : Finite (CounterEx ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have hex : ∃ k₁ k₂ : ℕ, k₁ ≠ k₂ ∧ (centElem k₁ : CounterEx ⧸ H) = centElem k₂ := by
    by_contra h
    have hinj : Function.Injective (fun k : ℕ => (centElem k : CounterEx ⧸ H)) := by
      intro k₁ k₂ heq
      by_contra hne
      exact h ⟨k₁, k₂, hne, heq⟩
    have : Infinite (CounterEx ⧸ H) := Infinite.of_injective _ hinj
    exact not_finite (CounterEx ⧸ H)
  rcases hex with ⟨k₁, k₂, hne, hq⟩
  have hc_mem : (centElem k₁)⁻¹ * centElem k₂ ∈ H := QuotientGroup.eq.mp hq
  set c : CounterEx := (centElem k₁)⁻¹ * centElem k₂
  have hc_ne : c ≠ 1 := by
    intro heq
    have hck : centElem k₁ = centElem k₂ := eq_of_inv_mul_eq_one heq
    have hsingle : Finsupp.single k₁ (1 : ZMod 3) = Finsupp.single k₂ 1 :=
      congrArg CounterEx.z hck
    have heval := congrArg (fun f : Center => f k₁) hsingle
    simp [hne] at heval
  have hcs : c.s = 0 := by
    change ((centElem k₁)⁻¹ * centElem k₂).s = 0
    simp [mul_s, inv_s, centElem]
  have hc3 : c ^ 3 = 1 := ker_cube_eq_one c hcs
  rcases hcyc.exists_generator with ⟨g, hg⟩
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨c, hc_mem⟩)
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zpow_zero] at hr
    exact hc_ne (congrArg Subtype.val hr.symm)
  have hg3r : g ^ (3 * r) = 1 := by
    rw [mul_comm, zpow_mul, hr]
    ext1
    exact hc3
  set m : ℕ := (3 * r).natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr (mul_ne_zero (by omega) hr_ne)
  have hgm : g ^ m = 1 := by
    rcases Int.natAbs_eq (3 * r) with hpos | hneg
    · have hpow : g ^ (m : ℤ) = 1 := by rw [← hpos]; exact hg3r
      simpa using hpow
    · have hpow : g ^ (-(m : ℤ)) = 1 := by rw [← hneg]; exact hg3r
      rw [zpow_neg, zpow_natCast, inv_eq_one] at hpow
      exact hpow
  have hgnat : ∀ n : ℕ, ∃ i : Fin m, g ^ (i : ℕ) = g ^ n := by
    intro n
    refine ⟨⟨n % m, Nat.mod_lt n hm_pos⟩, ?_⟩
    conv_rhs => rw [← Nat.div_add_mod n m]
    rw [pow_add, pow_mul, hgm, one_pow, one_mul]
  have hginv : g⁻¹ = g ^ (m - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hm_pos, hgm]
  have hH_fin : Finite H := by
    refine Finite.of_surjective (fun i : Fin m => g ^ (i : ℕ)) ?_
    intro y
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    rw [← hk]
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact hgnat n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, hginv, ← pow_mul]
      exact hgnat ((m - 1) * (n + 1))
  have hsurj : Function.Surjective
      (fun p : H × (CounterEx ⧸ H) => Quotient.out p.2 * (p.1 : CounterEx)) := by
    intro x
    have hmem : (Quotient.out (x : CounterEx ⧸ H))⁻¹ * x ∈ H := by
      rw [← QuotientGroup.eq]
      exact Quotient.out_eq (x : CounterEx ⧸ H)
    refine ⟨(⟨_, hmem⟩, (x : CounterEx ⧸ H)), ?_⟩
    simp [mul_inv_cancel_left]
  have hCE_fin : Finite CounterEx := Finite.of_surjective _ hsurj
  exact not_finite CounterEx

lemma ratSemidirect_exp_npow {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (u : RatSemidirect m n hm hn) : ∀ k : ℕ, (u ^ k).exp = (k : ℤ) * u.exp
  | 0 => by simp; rfl
  | k + 1 => by
    rw [pow_succ, show ∀ a b : RatSemidirect m n hm hn, (a * b).exp = a.exp + b.exp from fun _ _ => rfl,
      ratSemidirect_exp_npow hm hn u k]
    push_cast
    ring

lemma ratSemidirect_exp_zpow {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (u : RatSemidirect m n hm hn) : ∀ k : ℤ, (u ^ k).exp = k * u.exp
  | Int.ofNat k => by rw [Int.ofNat_eq_natCast, zpow_natCast, ratSemidirect_exp_npow]
  | Int.negSucc k => by
    rw [zpow_negSucc, show ∀ a : RatSemidirect m n hm hn, (a⁻¹).exp = -a.exp from fun _ => rfl,
      ratSemidirect_exp_npow, Int.negSucc_eq]
    push_cast
    ring

lemma no_ratSemidirect (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0)
    (f : RatSemidirect m n hm hn →* CounterEx) (hf : Function.Injective f) : False := by
  let x : RatSemidirect m n hm hn := ⟨1, ⟨1, 0, by simp⟩, 0⟩
  let y : RatSemidirect m n hm hn := ⟨0, ⟨0, 0, by simp⟩, 1⟩
  have hx3_ne : x ^ 3 ≠ 1 := by
    intro h
    have hx2 : (x * x).coeff = 2 := by
      change (1 : ℚ) + ((m : ℚ) / (n : ℚ)) ^ (0 : ℤ) * 1 = 2
      norm_num
    have hx2e : (x * x).exp = 0 := rfl
    have hx3c : (x ^ 3).coeff = 3 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
      change (x * x).coeff + ((m : ℚ) / (n : ℚ)) ^ (x * x).exp * x.coeff = 3
      rw [hx2, hx2e]
      norm_num
    have h1 : (1 : RatSemidirect m n hm hn).coeff = 0 := rfl
    rw [h, h1] at hx3c
    norm_num at hx3c
  set a : ℤ := (f x).s
  set b : ℤ := (f y).s
  have ha : a ≠ 0 := by
    intro ha0
    have hfx3 : (f x) ^ 3 = 1 := ker_cube_eq_one (f x) ha0
    rw [← f.map_pow] at hfx3
    exact hx3_ne (hf (hfx3.trans f.map_one.symm))
  let w : RatSemidirect m n hm hn := x ^ b * y ^ (-a)
  have hws : (f w).s = 0 := by
    change (f (x ^ b * y ^ (-a))).s = 0
    rw [f.map_mul, f.map_zpow, f.map_zpow, mul_s, zpow_s, zpow_s]
    change b * a + (-a) * b = 0
    ring
  have hfw3 : (f w) ^ 3 = 1 := ker_cube_eq_one (f w) hws
  rw [← f.map_pow] at hfw3
  have hw3 : w ^ 3 = 1 := hf (hfw3.trans f.map_one.symm)
  have hw_exp : w.exp = -a := by
    change (x ^ b * y ^ (-a)).exp = -a
    change (x ^ b).exp + (y ^ (-a)).exp = -a
    rw [ratSemidirect_exp_zpow, ratSemidirect_exp_zpow]
    change b * 0 + (-a) * 1 = -a
    ring
  have hw3_exp : (w ^ 3).exp = 3 * (-a) := by
    rw [ratSemidirect_exp_npow, hw_exp]
    rfl
  rw [hw3] at hw3_exp
  change (0 : ℤ) = 3 * (-a) at hw3_exp
  omega

lemma lamplighter_npow_lamps {p : ℕ} (u : ℤ →₀ ZMod p) :
    ∀ k : ℕ, (⟨u, 0⟩ : Lamplighter p) ^ k = ⟨(k : ZMod p) • u, 0⟩
  | 0 => by
    rw [pow_zero, Nat.cast_zero, zero_smul]
    rfl
  | k + 1 => by
    rw [pow_succ, lamplighter_npow_lamps u k]
    have hmul : (⟨(k : ZMod p) • u, 0⟩ : Lamplighter p) * ⟨u, 0⟩ =
        ⟨(k : ZMod p) • u + u.equivMapDomain (Equiv.addRight 0), 0 + 0⟩ := rfl
    rw [hmul]
    congr 1
    · ext i
      have hid : (Equiv.addRight (0 : ℤ)).symm i = i := by show i + -(0 : ℤ) = i; omega
      rw [Finsupp.add_apply, Finsupp.equivMapDomain_apply, hid, Finsupp.smul_apply,
        Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      push_cast
      ring

lemma lamplighter_tL_pow (m : ℕ) : (⟨0, 1⟩ : Lamplighter 3) ^ m = ⟨0, (m : ℤ)⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, ih]
    have hmul : (⟨0, (m : ℤ)⟩ : Lamplighter 3) * ⟨0, 1⟩ =
        ⟨0 + (0 : ℤ →₀ ZMod 3).equivMapDomain (Equiv.addRight (m : ℤ)), (m : ℤ) + 1⟩ := rfl
    rw [hmul]
    congr 1

lemma lamplighter_tL_zpow (n : ℤ) : (⟨0, 1⟩ : Lamplighter 3) ^ n = ⟨0, n⟩ := by
  cases n with
  | ofNat m => exact lamplighter_tL_pow m
  | negSucc m =>
    rw [zpow_negSucc, lamplighter_tL_pow (m + 1)]
    change (⟨-(0 : ℤ →₀ ZMod 3).equivMapDomain _, -((m + 1 : ℕ) : ℤ)⟩ : Lamplighter 3) = _
    congr 1
    ext x
    simp

lemma no_lamplighter (p : ℕ) (hp : Nat.Prime p)
    (f : Lamplighter p →* CounterEx) (hf : Function.Injective f) : False := by
  let tL : Lamplighter p := ⟨0, 1⟩
  let l0 : Lamplighter p := ⟨Finsupp.single 0 1, 0⟩
  have hl0_ord : l0 ^ p = 1 := by
    rw [lamplighter_npow_lamps]
    change (⟨(p : ZMod p) • Finsupp.single 0 1, 0⟩ : Lamplighter p) = ⟨0, 0⟩
    simp
  have hfl0_s : (f l0).s = 0 := by
    have hp0 : (p : ℤ) * (f l0).s = 0 := by
      have h1 : (f l0) ^ p = 1 := by rw [← f.map_pow, hl0_ord, f.map_one]
      have h2 := congrArg CounterEx.s h1
      rw [npow_s, one_s] at h2
      exact h2
    exact (mul_eq_zero.mp hp0).resolve_left (by exact_mod_cast hp.ne_zero)
  have hfl0_cube : (f l0) ^ 3 = 1 := ker_cube_eq_one (f l0) hfl0_s
  have hl0_cube : l0 ^ 3 = 1 := hf (by rw [f.map_pow, hfl0_cube, f.map_one])
  have hp3 : p = 3 := by
    rw [lamplighter_npow_lamps] at hl0_cube
    have h3 : ((3 : ZMod p) • Finsupp.single (0 : ℤ) (1 : ZMod p)) 0 = 0 := by
      have h := congrArg (fun x : Lamplighter p => x.lamps 0) hl0_cube
      change ((3 : ZMod p) • Finsupp.single (0 : ℤ) (1 : ZMod p)) 0 = 0 at h
      exact h
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one] at h3
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    exact (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left hp.ne_one
  subst hp3
  let l0' : Lamplighter 3 := l0
  let tL' : Lamplighter 3 := tL
  set s : ℤ := (f tL').s
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hft3 : (f tL') ^ 3 = 1 := ker_cube_eq_one (f tL') hs0
    have ht3 : tL' ^ 3 = 1 := hf (by rw [f.map_pow, hft3, f.map_one])
    rw [show tL' = ⟨0, 1⟩ from rfl, lamplighter_tL_pow 3] at ht3
    have hpos := congrArg Lamplighter.pos ht3
    change (3 : ℤ) = 0 at hpos
    omega
  let u0 : Lamps := (f l0').u
  by_cases hu0 : u0 = 0
  · have hcomm_f : f (tL' * l0') = f (l0' * tL') := by
      have hfl : f l0' = ⟨(f l0').z, 0, 0⟩ := counterEx_ext rfl hu0 hfl0_s
      rw [f.map_mul, f.map_mul, hfl, center_comm]
    have hcomm : tL' * l0' = l0' * tL' := hf hcomm_f
    have h1 : (tL' * l0').lamps 0 = 0 := by
      have hl : (tL' * l0').lamps =
          (0 : Lamps) + (Finsupp.single 0 (1 : ZMod 3)).equivMapDomain (Equiv.addRight 1) := rfl
      have hid : (Equiv.addRight (1 : ℤ)).symm 0 = -1 := by show (0 : ℤ) + -1 = -1; omega
      rw [hl, Finsupp.add_apply, Finsupp.zero_apply, zero_add, Finsupp.equivMapDomain_apply, hid,
        Finsupp.single_apply]
      norm_num
    have h2 : (l0' * tL').lamps 0 = 1 := by
      have hl : (l0' * tL').lamps =
          Finsupp.single 0 (1 : ZMod 3) + (0 : Lamps).equivMapDomain (Equiv.addRight 0) := rfl
      rw [hl, Finsupp.add_apply, Finsupp.equivMapDomain_apply, Finsupp.zero_apply, add_zero,
        Finsupp.single_eq_same]
    rw [hcomm, h2] at h1
    norm_num at h1
  · have hsupp : u0.support.Nonempty := Finsupp.support_nonempty_iff.mpr hu0
    set m₀ : ℤ := u0.support.min' hsupp
    set M₀ : ℤ := u0.support.max' hsupp
    have hm_mem : m₀ ∈ u0.support := Finset.min'_mem u0.support hsupp
    have hM_mem : M₀ ∈ u0.support := Finset.max'_mem u0.support hsupp
    have hm_le : ∀ x ∈ u0.support, m₀ ≤ x := fun x hx => Finset.min'_le u0.support x hx
    have hM_ge : ∀ x ∈ u0.support, x ≤ M₀ := fun x hx => Finset.le_max' u0.support x hx
    set N : ℤ := M₀ - m₀ + 1
    have hN_pos : 0 < N := by
      have hmM : m₀ ≤ M₀ := hM_ge m₀ hm_mem
      omega
    let i : ℤ := if 0 < s then N else -N
    let k : ℤ := i * s
    have hk_gt : M₀ - m₀ < k := by
      dsimp only [k, i]
      split_ifs with hspos
      · have hs1 : 1 ≤ s := by omega
        nlinarith
      · have hs1 : s ≤ -1 := by omega
        nlinarith
    let li : Lamplighter 3 := tL' ^ i * l0' * tL' ^ (-i)
    have hli_lamps : li.lamps = Finsupp.single i 1 := by
      have hi_add : tL' ^ i * l0' = ⟨Finsupp.single i 1, i⟩ := by
        rw [show tL' = ⟨0, 1⟩ from rfl, lamplighter_tL_zpow i]
        have hmul : (⟨0, i⟩ : Lamplighter 3) * l0' =
            ⟨0 + (Finsupp.single 0 (1 : ZMod 3)).equivMapDomain (Equiv.addRight i), i + 0⟩ := rfl
        rw [hmul]
        congr 1
        · rw [zero_add, ← shift, shift_single, zero_add]
        · omega
      rw [show li = (tL' ^ i * l0') * tL' ^ (-i) from rfl, hi_add,
        show tL' = ⟨0, 1⟩ from rfl, lamplighter_tL_zpow (-i)]
      have hmul : (⟨Finsupp.single i (1 : ZMod 3), i⟩ : Lamplighter 3) * ⟨0, -i⟩ =
          ⟨Finsupp.single i 1 + (0 : Lamps).equivMapDomain (Equiv.addRight i), i + -i⟩ := rfl
      rw [hmul]
      congr 1
      ext x
      simp
    have hli_pos : li.pos = 0 := by
      have : li = tL' ^ i * l0' * tL' ^ (-i) := rfl
      rw [this, show tL' = ⟨0, 1⟩ from rfl, lamplighter_tL_zpow i, lamplighter_tL_zpow (-i)]
      change i + 0 + (-i) = 0
      ring
    have hcomm_L : l0' * li = li * l0' := by
      have hl0p : l0'.pos = 0 := rfl
      show Lamplighter.mk _ _ = Lamplighter.mk _ _
      congr 1
      · change l0'.lamps + li.lamps.equivMapDomain (Equiv.addRight l0'.pos) =
            li.lamps + l0'.lamps.equivMapDomain (Equiv.addRight li.pos)
        rw [hl0p, hli_pos]
        simp only [l0', hli_lamps]
        ext x
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.equivMapDomain_apply]
        have hid : (Equiv.addRight (0 : ℤ)).symm x = x := by show x + -(0 : ℤ) = x; omega
        rw [hid, add_comm]
      · change l0'.pos + li.pos = li.pos + l0'.pos
        rw [hli_pos]
    have hfli_s : (f li).s = 0 := by
      have : li = tL' ^ i * l0' * tL' ^ (-i) := rfl
      rw [this, f.map_mul, f.map_mul, f.map_zpow, f.map_zpow, mul_s, mul_s, zpow_s, zpow_s,
        hfl0_s]
      ring
    have hfli_u : (f li).u = shift k u0 := by
      have : li = tL' ^ i * l0' * tL' ^ (-i) := rfl
      rw [← toLamplighter_u, this, f.map_mul, f.map_mul, f.map_zpow, f.map_zpow,
        toLamplighter.map_mul, toLamplighter.map_mul, toLamplighter.map_zpow,
        toLamplighter.map_zpow, zpow_neg, lamplighter_conj_lamps _ _ hfl0_s,
        ← toLamplighter.map_zpow, toLamplighter_s, zpow_s, toLamplighter_u]
    have hcomm_G : f l0' * f li = f li * f l0' := by
      rw [← f.map_mul, ← f.map_mul, hcomm_L]
    have hbeta_eq : beta u0 (shift k u0) = beta (shift k u0) u0 := by
      have hz := congrArg CounterEx.z hcomm_G
      rw [mul_z, mul_z, hfl0_s, hfli_s, shift_zero, shift_zero, hfli_u] at hz
      change (f l0').z + (f li).z + beta u0 (shift k u0) =
          (f li).z + (f l0').z + beta (shift k u0) u0 at hz
      rw [add_comm (f li).z (f l0').z] at hz
      exact add_left_cancel hz
    have hv_mem : ∀ y, y ∈ (shift k u0).support ↔ y - k ∈ u0.support := by
      intro y
      simp only [Finsupp.mem_support_iff, shift_apply]
    have h_all_lt : ∀ x ∈ u0.support, ∀ y ∈ (shift k u0).support, x < y := by
      intro x hx y hy
      rw [hv_mem] at hy
      have hxM : x ≤ M₀ := hM_ge x hx
      have hmy : m₀ ≤ y - k := hm_le (y - k) hy
      omega
    have hbeta_right_zero : beta (shift k u0) u0 = 0 := by
      apply beta_eq_zero_of_all_ge
      intro y hy x hx
      exact le_of_lt (h_all_lt x hx y hy)
    rw [hbeta_right_zero] at hbeta_eq
    set d₀ : ℕ := (m₀ + k - M₀ - 1).toNat
    have heval : beta u0 (shift k u0) d₀ = u0 M₀ * u0 m₀ := by
      rw [beta_apply]
      have hm_k_mem : m₀ + k ∈ (shift k u0).support := by
        rw [hv_mem]
        simpa using hm_mem
      have hd₀_eq : ((m₀ + k) - M₀ - 1).toNat = d₀ := rfl
      rw [Finset.sum_eq_single M₀]
      · rw [Finset.sum_eq_single (m₀ + k)]
        · have hMlt : M₀ < m₀ + k := h_all_lt M₀ hM_mem (m₀ + k) hm_k_mem
          have hsh : shift k u0 (m₀ + k) = u0 m₀ := by rw [shift_apply]; congr 1; omega
          rw [if_pos ⟨hMlt, hd₀_eq⟩, hsh]
        · intro y hy hyne
          rw [hv_mem] at hy
          have hmy : m₀ ≤ y - k := hm_le (y - k) hy
          have hnot : ¬ (M₀ < y ∧ (y - M₀ - 1).toNat = d₀) := by omega
          exact if_neg hnot
        · intro h
          exact False.elim (h hm_k_mem)
      · intro x hx hxne
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [hv_mem] at hy
        have hxM : x ≤ M₀ := hM_ge x hx
        have hmy : m₀ ≤ y - k := hm_le (y - k) hy
        have hnot : ¬ (x < y ∧ (y - x - 1).toNat = d₀) := by omega
        exact if_neg hnot
      · intro h
        exact False.elim (h hM_mem)
    have hzero : beta u0 (shift k u0) d₀ = 0 := by rw [hbeta_eq, Finsupp.zero_apply]
    rw [heval] at hzero
    have huM : u0 M₀ ≠ 0 := Finsupp.mem_support_iff.mp hM_mem
    have hum : u0 m₀ ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
    exact mul_ne_zero huM hum hzero

end OMA.P_mo_375451

theorem OMA.solution : type_of% @OMA.S_mo_375451.main := by
  intro h
  rcases h OMA.P_mo_375451.CounterEx OMA.P_mo_375451.infinite_counterEx
      OMA.P_mo_375451.solvable_counterEx OMA.P_mo_375451.fg_counterEx
      OMA.P_mo_375451.not_virtuallyCyclic_counterEx with
    ⟨m, n, hm, hn, f, hf⟩ | ⟨p, hp, f, hf⟩
  · exact OMA.P_mo_375451.no_ratSemidirect m n hm hn f hf
  · exact OMA.P_mo_375451.no_lamplighter p hp f hf
