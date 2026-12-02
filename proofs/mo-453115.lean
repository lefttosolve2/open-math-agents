import OMAStatements.S_mo_453115
import Mathlib

namespace Mo453115Proof

/-- Words over `{false, true}` of length at most 8. -/
abbrev W := {w : List Bool // w.length ≤ 8}

instance : Finite W := by
  let f : W → Fin 9 × (Fin 8 → Bool) :=
    fun w => (⟨w.1.length, by omega⟩, fun i => w.1.getD i.1 false)
  refine Finite.of_injective f ?_
  intro a b hab
  apply Subtype.ext
  have hlen : a.1.length = b.1.length := by
    have := congrArg (fun x => x.1.1) hab
    simpa [f] using this
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hget := congrArg (fun x => x.2 ⟨i, by have := a.2; omega⟩) hab
  simp only [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2, Option.getD_some] at hget
  exact hget

/-- The truncated noncommutative algebra `𝔽₂⟨x, y⟩ / (deg ≥ 9)`. -/
structure R where
  coeff : W → ZMod 2

lemma R.ext {a b : R} (h : ∀ w, a.coeff w = b.coeff w) : a = b := by
  cases a; cases b; congr; funext w; exact h w

instance : Finite R := by
  refine Finite.of_injective R.coeff (fun a b h => R.ext (congrFun h))

def wNil : W := ⟨[], by simp⟩
def wX : W := ⟨[false], by simp⟩
def wY : W := ⟨[true], by simp⟩
def wXX : W := ⟨[false, false], by simp⟩
def wYY : W := ⟨[true, true], by simp⟩
def wX4 : W := ⟨[false, false, false, false], by simp⟩
def wY4 : W := ⟨[true, true, true, true], by simp⟩
def w44 : W := ⟨[false, false, false, false, true, true, true, true], by simp⟩
def w62 : W := ⟨[false, false, false, false, false, false, true, true], by simp⟩

def takeW (w : W) (i : ℕ) : W := ⟨w.1.take i, by have := w.2; simp; omega⟩
def dropW (w : W) (i : ℕ) : W := ⟨w.1.drop i, le_trans (by simp) w.2⟩

instance : Zero R := ⟨⟨fun _ => 0⟩⟩
instance : One R := ⟨⟨fun w => if w.1 = [] then 1 else 0⟩⟩
instance : Add R := ⟨fun a b => ⟨fun w => a.coeff w + b.coeff w⟩⟩
instance : Neg R := ⟨fun a => ⟨fun w => -a.coeff w⟩⟩
instance : Sub R := ⟨fun a b => ⟨fun w => a.coeff w - b.coeff w⟩⟩
instance : Mul R := ⟨fun a b => ⟨fun w =>
  ∑ i ∈ Finset.range (w.1.length + 1), a.coeff (takeW w i) * b.coeff (dropW w i)⟩⟩

@[simp] lemma zero_coeff (w : W) : (0 : R).coeff w = 0 := rfl
@[simp] lemma one_coeff (w : W) : (1 : R).coeff w = if w.1 = [] then 1 else 0 := rfl
@[simp] lemma add_coeff (a b : R) (w : W) : (a + b).coeff w = a.coeff w + b.coeff w := rfl
@[simp] lemma neg_coeff (a : R) (w : W) : (-a).coeff w = -a.coeff w := rfl
@[simp] lemma sub_coeff (a b : R) (w : W) : (a - b).coeff w = a.coeff w - b.coeff w := rfl
lemma mul_coeff (a b : R) (w : W) :
    (a * b).coeff w =
      ∑ i ∈ Finset.range (w.1.length + 1), a.coeff (takeW w i) * b.coeff (dropW w i) := rfl

lemma add_self_R (a : R) : a + a = 0 := by
  apply R.ext; intro w
  simp only [add_coeff, zero_coeff]
  have : ∀ z : ZMod 2, z + z = 0 := by decide
  exact this _

lemma mul_assoc_R (a b c : R) : (a * b) * c = a * (b * c) := by
  apply R.ext; intro w
  simp only [mul_coeff]
  let n := w.1.length
  have hL :
      ∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range ((takeW w k).1.length + 1),
          a.coeff (takeW (takeW w k) i) * b.coeff (dropW (takeW w k) i)) *
        c.coeff (dropW w k) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 ≤ p.2),
        a.coeff (takeW w p.1) * b.coeff ⟨(w.1.drop p.1).take (p.2 - p.1),
          by have := w.2; simp; omega⟩ * c.coeff (dropW w p.2) := by
    have h1 :
        ∑ k ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.range ((takeW w k).1.length + 1),
            a.coeff (takeW (takeW w k) i) * b.coeff (dropW (takeW w k) i)) *
          c.coeff (dropW w k) =
        ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
          a.coeff (takeW w i) * b.coeff ⟨(w.1.drop i).take (k - i),
            by have := w.2; simp; omega⟩ * c.coeff (dropW w k) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hlen : (takeW w k).1.length = k := by simp [takeW]; exact hk_le
      rw [hlen, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have ht : takeW (takeW w k) i = takeW w i := by
        apply Subtype.ext; simp [takeW, List.take_take, Nat.min_eq_left hi_le]
      have hd : dropW (takeW w k) i = ⟨(w.1.drop i).take (k - i),
          by have := w.2; simp; omega⟩ := by
        apply Subtype.ext; simp [dropW, takeW, List.drop_take]
      rw [ht, hd]
    rw [h1, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro ⟨k, i⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, hx.1⟩, by omega⟩
    · intro ⟨k1, i1⟩ _ ⟨k2, i2⟩ _ h
      cases h; rfl
    · intro ⟨i, k⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨k, i⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨hp.1.2, by omega⟩
    · intro _ _; rfl
  have hR :
      ∑ i ∈ Finset.range (n + 1),
        a.coeff (takeW w i) *
        ∑ j ∈ Finset.range ((dropW w i).1.length + 1),
          b.coeff (takeW (dropW w i) j) * c.coeff (dropW (dropW w i) j) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 ≤ p.2),
        a.coeff (takeW w p.1) * b.coeff ⟨(w.1.drop p.1).take (p.2 - p.1),
          by have := w.2; simp; omega⟩ * c.coeff (dropW w p.2) := by
    have h1 :
        ∑ i ∈ Finset.range (n + 1),
          a.coeff (takeW w i) *
          ∑ j ∈ Finset.range ((dropW w i).1.length + 1),
            b.coeff (takeW (dropW w i) j) * c.coeff (dropW (dropW w i) j) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
          a.coeff (takeW w i) * b.coeff ⟨(w.1.drop i).take j,
            by have := w.2; simp; omega⟩ * c.coeff (dropW w (i + j)) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hlen : (dropW w i).1.length = n - i := by simp [dropW, n]
      rw [hlen, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have ht : takeW (dropW w i) j = ⟨(w.1.drop i).take j,
          by have := w.2; simp; omega⟩ := rfl
      have hd : dropW (dropW w i) j = dropW w (i + j) := by
        apply Subtype.ext; simp [dropW, List.drop_drop, Nat.add_comm]
      rw [ht, hd, mul_assoc]
    rw [h1, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => (x.1, x.1 + x.2)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hx.1, by omega⟩, by omega⟩
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, hj⟩ := h
      congr 1; omega
    · intro ⟨i, k⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨i, k - i⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨hp.1.1, by omega⟩
      · exact Prod.ext rfl (by dsimp; omega)
    · intro ⟨i, j⟩ _
      simp [Nat.add_sub_cancel_left]
  rw [hL, hR]

lemma one_mul_R (a : R) : 1 * a = a := by
  apply R.ext; intro w
  rw [mul_coeff]
  rw [Finset.sum_eq_single 0]
  · simp [takeW, dropW]
  · intro i _ hi0
    have hne : (takeW w i).1 ≠ [] := by
      intro h
      have hlen : (takeW w i).1.length = 0 := by rw [h]; rfl
      simp only [takeW, List.length_take] at hlen
      have hlt : i < w.1.length + 1 := Finset.mem_range.mp ‹_›
      omega
    simp [hne]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

lemma mul_one_R (a : R) : a * 1 = a := by
  apply R.ext; intro w
  rw [mul_coeff]
  rw [Finset.sum_eq_single w.1.length]
  · have ht : takeW w w.1.length = w := by apply Subtype.ext; simp [takeW]
    have hd : (dropW w w.1.length).1 = [] := by simp [dropW]
    simp [ht, hd]
  · intro i hi hne_i
    have hlt : i < w.1.length := by
      have := Finset.mem_range.mp hi; omega
    have hne : (dropW w i).1 ≠ [] := by
      intro h
      have hlen : (dropW w i).1.length = 0 := by rw [h]; rfl
      simp only [dropW, List.length_drop] at hlen
      omega
    simp [hne]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

lemma left_distrib_R (a b c : R) : a * (b + c) = a * b + a * c := by
  apply R.ext; intro w
  simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]

lemma right_distrib_R (a b c : R) : (a + b) * c = a * c + b * c := by
  apply R.ext; intro w
  simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]

lemma zero_mul_R (a : R) : 0 * a = 0 := by
  apply R.ext; intro w; simp [mul_coeff]

lemma mul_zero_R (a : R) : a * 0 = 0 := by
  apply R.ext; intro w; simp [mul_coeff]

instance : Ring R where
  add := (· + ·)
  add_assoc a b c := by apply R.ext; intro w; exact add_assoc _ _ _
  zero := 0
  zero_add a := by apply R.ext; intro w; exact zero_add _
  add_zero a := by apply R.ext; intro w; exact add_zero _
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by apply R.ext; intro w; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel a := by apply R.ext; intro w; exact neg_add_cancel _
  add_comm a b := by apply R.ext; intro w; exact add_comm _ _
  mul := (· * ·)
  mul_assoc := mul_assoc_R
  one := 1
  one_mul := one_mul_R
  mul_one := mul_one_R
  left_distrib := left_distrib_R
  right_distrib := right_distrib_R
  zero_mul := zero_mul_R
  mul_zero := mul_zero_R

lemma one_add_sq (u : R) : (1 + u) * (1 + u) = 1 + u * u := by
  calc (1 + u) * (1 + u) = 1 + (u + u) + u * u := by
        rw [left_distrib, right_distrib, right_distrib, one_mul, mul_one, one_mul, add_assoc, add_assoc]
        abel
    _ = 1 + u * u := by rw [add_self_R, add_zero]

lemma mul_vanish {k l : ℕ} {u v : R}
    (hu : ∀ w : W, w.1.length < k → u.coeff w = 0)
    (hv : ∀ w : W, w.1.length < l → v.coeff w = 0) :
    ∀ w : W, w.1.length < k + l → (u * v).coeff w = 0 := by
  intro w hw
  rw [mul_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le : i ≤ w.1.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases h1 : i < k
  · have ht : (takeW w i).1.length < k := by simp [takeW, hi_le, h1]
    rw [hu _ ht, zero_mul]
  · have hd : (dropW w i).1.length < l := by simp [dropW]; omega
    rw [hv _ hd, mul_zero]

lemma pow_sixteen_eq_one {u : R} (hu : u.coeff wNil = 0) : (1 + u) ^ 16 = 1 := by
  have hu1 : ∀ w : W, w.1.length < 1 → u.coeff w = 0 := by
    intro w hw
    have h0 : w = wNil := by
      apply Subtype.ext
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [h0]; exact hu
  have hu2 := mul_vanish hu1 hu1
  have hu4 := mul_vanish hu2 hu2
  have hu8 := mul_vanish hu4 hu4
  have hu16 := mul_vanish hu8 hu8
  have h16_zero : (((u * u) * (u * u)) * ((u * u) * (u * u))) *
      (((u * u) * (u * u)) * ((u * u) * (u * u))) = 0 := by
    apply R.ext; intro w
    exact hu16 w (by have := w.2; omega)
  have h2 : (1 + u) ^ 2 = 1 + u * u := by rw [pow_two, one_add_sq]
  have h4 : (1 + u) ^ 4 = 1 + (u * u) * (u * u) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, pow_two, one_add_sq]
  have h8 : (1 + u) ^ 8 = 1 + ((u * u) * (u * u)) * ((u * u) * (u * u)) := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, h4, pow_two, one_add_sq]
  have h16 : (1 + u) ^ 16 = 1 + (((u * u) * (u * u)) * ((u * u) * (u * u))) *
      (((u * u) * (u * u)) * ((u * u) * (u * u))) := by
    rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, h8, pow_two, one_add_sq]
  rw [h16, h16_zero, add_zero]

/-- The finite 2-group `G = 1 + J ⊆ R`. -/
structure G where
  val : R
  val_nil : val.coeff wNil = 1

lemma G.ext {a b : G} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

instance : Finite G :=
  Finite.of_injective G.val (fun a b h => G.ext h)

lemma mul_nil (a b : G) : (a.val * b.val).coeff wNil = 1 := by
  rw [mul_coeff]
  have hlen : wNil.1.length = 0 := rfl
  rw [hlen, Finset.sum_range_one]
  change a.val.coeff wNil * b.val.coeff wNil = 1
  rw [a.val_nil, b.val_nil, mul_one]

lemma pow_val_nil (a : G) (n : ℕ) : (a.val ^ n).coeff wNil = 1 := by
  induction n with
  | zero => simp [wNil]
  | succ n ih =>
    rw [pow_succ]
    exact mul_nil ⟨a.val ^ n, ih⟩ a

lemma val_eq_one_add (a : G) : ∃ u : R, a.val = 1 + u ∧ u.coeff wNil = 0 := by
  refine ⟨a.val - 1, by abel, ?_⟩
  rw [sub_coeff, a.val_nil, one_coeff]; simp [wNil]

lemma val_pow_sixteen (a : G) : a.val ^ 16 = 1 := by
  obtain ⟨u, ha, hu⟩ := val_eq_one_add a
  rw [ha]
  exact pow_sixteen_eq_one hu

instance : Group G where
  one := ⟨1, by simp [wNil]⟩
  mul a b := ⟨a.val * b.val, mul_nil a b⟩
  inv a := ⟨a.val ^ 15, pow_val_nil a 15⟩
  mul_assoc a b c := by apply G.ext; exact mul_assoc a.val b.val c.val
  one_mul a := by apply G.ext; exact one_mul a.val
  mul_one a := by apply G.ext; exact mul_one a.val
  inv_mul_cancel a := by
    apply G.ext
    change a.val ^ 15 * a.val = 1
    rw [← pow_succ]
    exact val_pow_sixteen a

lemma coe_one_G : ((1 : G).val) = 1 := rfl
lemma coe_mul_G (a b : G) : (a * b).val = a.val * b.val := rfl
lemma coe_pow_G (a : G) (n : ℕ) : (a ^ n).val = a.val ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, coe_mul_G, ih]

lemma isPGroup_G : IsPGroup 2 G := by
  intro a
  refine ⟨4, ?_⟩
  apply G.ext
  rw [coe_pow_G, coe_one_G]
  exact val_pow_sixteen a

/-- Subgroup `H2` of elements of `G` with zero degree-1 coefficients (`1 + J^2`). -/
def H2 : Subgroup G where
  carrier := {g : G | ∀ w : W, w.1.length = 1 → g.val.coeff w = 0}
  mul_mem' {a b} ha hb w hw := by
    rw [coe_mul_G, mul_coeff, hw, Finset.sum_range_succ, Finset.sum_range_one]
    have ht0 : takeW w 0 = wNil := by apply Subtype.ext; simp [takeW, wNil]
    have hd0 : dropW w 0 = w := by apply Subtype.ext; simp [dropW]
    have ht1 : takeW w 1 = w := by apply Subtype.ext; simp [takeW, hw]
    have hd1 : dropW w 1 = wNil := by apply Subtype.ext; exact List.drop_eq_nil_of_le (by omega)
    rw [ht0, hd0, ht1, hd1, a.val_nil, b.val_nil, ha w hw, hb w hw]
    simp
  one_mem' w hw := by
    change (1 : R).coeff w = 0
    have hne : w.1 ≠ [] := fun h => by rw [h] at hw; simp at hw
    simp [hne]
  inv_mem' {a} ha := by
    change a ^ 15 ∈ {g : G | ∀ w : W, w.1.length = 1 → g.val.coeff w = 0}
    have hpow : ∀ n : ℕ, ∀ w : W, w.1.length = 1 → (a.val ^ n).coeff w = 0 := by
      intro n
      induction n with
      | zero =>
        intro w hw
        have hne : w.1 ≠ [] := fun h => by rw [h] at hw; simp at hw
        simp [hne]
      | succ n ih =>
        intro w hw
        rw [pow_succ, mul_coeff, hw, Finset.sum_range_succ, Finset.sum_range_one]
        have ht0 : takeW w 0 = wNil := by apply Subtype.ext; simp [takeW, wNil]
        have hd0 : dropW w 0 = w := by apply Subtype.ext; simp [dropW]
        have ht1 : takeW w 1 = w := by apply Subtype.ext; simp [takeW, hw]
        have hd1 : dropW w 1 = wNil := by apply Subtype.ext; exact List.drop_eq_nil_of_le (by omega)
        rw [ht0, hd0, ht1, hd1, pow_val_nil a n, a.val_nil, ih w hw, ha w hw]
        simp
    intro w hw
    exact hpow 15 w hw

lemma agemo1_le_H2 : OMA.S_mo_453115.agemo 2 1 (⊤ : Subgroup G) ≤ H2 := by
  rw [OMA.S_mo_453115.agemo, Subgroup.closure_le]
  rintro x ⟨g, -, rfl⟩
  intro w hw
  obtain ⟨u, hg, hu⟩ := val_eq_one_add g
  rw [pow_one, coe_pow_G, hg, pow_two, one_add_sq]
  have h1 : (1 : R).coeff w = 0 := by
    have hne : w.1 ≠ [] := fun h => by rw [h] at hw; simp at hw
    simp [hne]
  have hu1 : ∀ v : W, v.1.length < 1 → u.coeff v = 0 := by
    intro v hv
    have : v = wNil := Subtype.ext (List.eq_nil_of_length_eq_zero (by omega))
    rw [this]; exact hu
  have hu2 := mul_vanish hu1 hu1 w (by omega)
  rw [add_coeff, h1, hu2, add_zero]

/-- Subgroup `K` of elements in `1 + J^8` satisfying `coeff w44 + coeff w62 = 0`. -/
def K : Subgroup G where
  carrier := {g : G | (∀ w : W, 1 ≤ w.1.length → w.1.length ≤ 7 → g.val.coeff w = 0) ∧
    g.val.coeff w44 + g.val.coeff w62 = 0}
  mul_mem' {a b} ha hb := by
    have hmul8 : ∀ w : W, 1 ≤ w.1.length → (a.val * b.val).coeff w = a.val.coeff w + b.val.coeff w := by
      intro w hw
      rw [mul_coeff]
      have h0 : 0 ∈ Finset.range (w.1.length + 1) := Finset.mem_range.mpr (by omega)
      have hl : w.1.length ∈ Finset.range (w.1.length + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
      have hne0l : (0 : ℕ) ≠ w.1.length := by omega
      have hsum :
          ∑ i ∈ Finset.range (w.1.length + 1), a.val.coeff (takeW w i) * b.val.coeff (dropW w i) =
          a.val.coeff (takeW w 0) * b.val.coeff (dropW w 0) +
          a.val.coeff (takeW w w.1.length) * b.val.coeff (dropW w w.1.length) := by
        rw [← Finset.add_sum_erase _ _ h0]
        have hl' : w.1.length ∈ (Finset.range (w.1.length + 1)).erase 0 :=
          Finset.mem_erase.mpr ⟨hne0l.symm, hl⟩
        rw [← Finset.add_sum_erase _ _ hl', ← add_assoc]
        suffices hzero :
            ∑ i ∈ ((Finset.range (w.1.length + 1)).erase 0).erase w.1.length,
              a.val.coeff (takeW w i) * b.val.coeff (dropW w i) = 0 by
          rw [hzero, add_zero]
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_erase, Finset.mem_range] at hi
        have hlen_t : (takeW w i).1.length = i := by simp [takeW]; omega
        have hwa : 1 ≤ (takeW w i).1.length ∧ (takeW w i).1.length ≤ 7 := by
          have := w.2; omega
        rw [ha.1 (takeW w i) hwa.1 hwa.2, zero_mul]
      rw [hsum]
      have ht0 : takeW w 0 = wNil := Subtype.ext (by simp [takeW, wNil])
      have hd0 : dropW w 0 = w := Subtype.ext (by simp [dropW])
      have htl : takeW w w.1.length = w := Subtype.ext (by simp [takeW])
      have hdl : dropW w w.1.length = wNil := Subtype.ext (by simp [dropW, wNil])
      rw [ht0, hd0, htl, hdl, a.val_nil, b.val_nil, one_mul, mul_one, add_comm]
    refine ⟨fun w hw1 hw7 => ?_, ?_⟩
    · rw [coe_mul_G, hmul8 w hw1, ha.1 w hw1 hw7, hb.1 w hw1 hw7, add_zero]
    · rw [coe_mul_G, hmul8 w44 (by decide), hmul8 w62 (by decide)]
      have h1 := ha.2; have h2 := hb.2
      calc a.val.coeff w44 + b.val.coeff w44 + (a.val.coeff w62 + b.val.coeff w62)
          = (a.val.coeff w44 + a.val.coeff w62) + (b.val.coeff w44 + b.val.coeff w62) := by ring
        _ = 0 := by rw [h1, h2, add_zero]
  one_mem' := by
    refine ⟨fun w hw1 _ => ?_, ?_⟩
    · have hne : w.1 ≠ [] := fun h => by rw [h] at hw1; simp at hw1
      change (1 : R).coeff w = 0; simp [hne]
    · change (1 : R).coeff w44 + (1 : R).coeff w62 = 0
      simp [w44, w62]
  inv_mem' {a} ha := by
    have hsq1 : a * a = 1 := by
      apply G.ext
      obtain ⟨u, ha_eq, hu0⟩ := val_eq_one_add a
      rw [coe_mul_G, coe_one_G, ha_eq, one_add_sq]
      have hu8 : ∀ w : W, w.1.length < 8 → u.coeff w = 0 := by
        intro w hw
        by_cases h0 : w.1.length = 0
        · have : w = wNil := Subtype.ext (List.eq_nil_of_length_eq_zero h0)
          rw [this]; exact hu0
        · have hw1 : 1 ≤ w.1.length := by omega
          have hw7 : w.1.length ≤ 7 := by omega
          have h1 : (1 : R).coeff w = 0 := by
            have hne : w.1 ≠ [] := fun h => by rw [h] at hw1; simp at hw1
            simp [hne]
          have hadd := congrArg (fun r : R => r.coeff w) ha_eq
          simp only [add_coeff, h1, zero_add] at hadd
          rw [← hadd]
          exact ha.1 w hw1 hw7
      have hu16 := mul_vanish hu8 hu8
      have h0 : u * u = 0 := by
        apply R.ext; intro w; exact hu16 w (by have := w.2; omega)
      rw [h0, add_zero]
    have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_right hsq1
    rw [hinv]
    exact ha

/-- For `u` vanishing on length `< 2`, `(u^4)` at a length-8 word splits uniquely into four length-2 slices. -/
lemma pow_four_coeff_len8 (u : R) (hu : ∀ w : W, w.1.length < 2 → u.coeff w = 0)
    (w : W) (hw : w.1.length = 8) :
    ((u * u) * (u * u)).coeff w =
      u.coeff (takeW w 2) *
      u.coeff (takeW (dropW w 2) 2) *
      u.coeff (takeW (dropW w 4) 2) *
      u.coeff (dropW w 6) := by
  have hu2 : ∀ v : W, v.1.length < 4 → (u * u).coeff v = 0 := mul_vanish hu hu
  have hlen4 : ∀ v : W, v.1.length = 4 →
      (u * u).coeff v = u.coeff (takeW v 2) * u.coeff (dropW v 2) := by
    intro v hv
    rw [mul_coeff]
    rw [Finset.sum_eq_single 2]
    · intro i hi hne
      have hi_le : i ≤ 4 := by have := Finset.mem_range.mp hi; omega
      by_cases hlt : i < 2
      · rw [hu (takeW v i) (by simp [takeW, hv]; omega), zero_mul]
      · rw [hu (dropW v i) (by simp [dropW, hv]; omega), mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  rw [mul_coeff]
  rw [Finset.sum_eq_single 4]
  · rw [hlen4 (takeW w 4) (by simp [takeW, hw]), hlen4 (dropW w 4) (by simp [dropW, hw])]
    have h1 : takeW (takeW w 4) 2 = takeW w 2 := Subtype.ext (by simp [takeW, List.take_take])
    have h2 : dropW (takeW w 4) 2 = takeW (dropW w 2) 2 := Subtype.ext (by simp [takeW, dropW, List.drop_take])
    have h3 : dropW (dropW w 4) 2 = dropW w 6 := Subtype.ext (by simp [dropW, List.drop_drop])
    rw [h1, h2, h3]
    ring
  · intro i hi hne
    have hi_le : i ≤ 8 := by have := Finset.mem_range.mp hi; omega
    by_cases hlt : i < 4
    · rw [hu2 (takeW w i) (by simp [takeW, hw]; omega), zero_mul]
    · rw [hu2 (dropW w i) (by simp [dropW, hw]; omega), mul_zero]
  · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim

lemma agemo2_H2_le_K : OMA.S_mo_453115.agemo 2 2 H2 ≤ K := by
  rw [OMA.S_mo_453115.agemo, Subgroup.closure_le]
  rintro x ⟨h, hh, rfl⟩
  obtain ⟨u, hh_eq, hu0⟩ := val_eq_one_add h
  have hu2 : ∀ w : W, w.1.length < 2 → u.coeff w = 0 := by
    intro w hw
    by_cases h0 : w.1.length = 0
    · have : w = wNil := Subtype.ext (List.eq_nil_of_length_eq_zero h0)
      rw [this]; exact hu0
    · have hw1 : w.1.length = 1 := by omega
      have h1 : (1 : R).coeff w = 0 := by
        have hne : w.1 ≠ [] := fun h => by rw [h] at hw1; simp at hw1
        simp [hne]
      have hadd := congrArg (fun r : R => r.coeff w) hh_eq
      simp only [add_coeff, h1, zero_add] at hadd
      rw [← hadd]; exact hh w hw1
  have hval4 : (h ^ (2 ^ 2)).val = 1 + (u * u) * (u * u) := by
    rw [coe_pow_G, hh_eq]
    have h2 : (1 + u) ^ 2 = 1 + u * u := by rw [pow_two, one_add_sq]
    rw [show (2 ^ 2 : ℕ) = 2 * 2 by rfl, pow_mul, h2, pow_two, one_add_sq]
  refine ⟨fun w hw1 hw7 => ?_, ?_⟩
  · rw [hval4, add_coeff]
    have h1 : (1 : R).coeff w = 0 := by
      have hne : w.1 ≠ [] := fun h => by rw [h] at hw1; simp at hw1
      simp [hne]
    have hu4 := mul_vanish (mul_vanish hu2 hu2) (mul_vanish hu2 hu2) w (by omega)
    rw [h1, hu4, add_zero]
  · rw [hval4, add_coeff, add_coeff]
    have h1a : (1 : R).coeff w44 = 0 := by simp [w44]
    have h1b : (1 : R).coeff w62 = 0 := by simp [w62]
    rw [h1a, h1b, zero_add, zero_add]
    rw [pow_four_coeff_len8 u hu2 w44 (by decide), pow_four_coeff_len8 u hu2 w62 (by decide)]
    have h44_1 : takeW w44 2 = wXX := by decide
    have h44_2 : takeW (dropW w44 2) 2 = wXX := by decide
    have h44_3 : takeW (dropW w44 4) 2 = wYY := by decide
    have h44_4 : dropW w44 6 = wYY := by decide
    have h62_1 : takeW w62 2 = wXX := by decide
    have h62_2 : takeW (dropW w62 2) 2 = wXX := by decide
    have h62_3 : takeW (dropW w62 4) 2 = wXX := by decide
    have h62_4 : dropW w62 6 = wYY := by decide
    rw [h44_1, h44_2, h44_3, h44_4, h62_1, h62_2, h62_3, h62_4]
    have hz2 : ∀ a b : ZMod 2, a * a * b * b + a * a * a * b = 0 := by decide
    exact hz2 _ _

/-- Explicit generators `gx = 1 + x` and `gy = 1 + y` of the counterexample witness. -/
def xR : R := ⟨fun w => if w = wX then 1 else 0⟩
def yR : R := ⟨fun w => if w = wY then 1 else 0⟩
def x4R : R := ⟨fun w => if w = wX4 then 1 else 0⟩
def y4R : R := ⟨fun w => if w = wY4 then 1 else 0⟩

def gx : G := ⟨1 + xR, by simp [xR, wNil, wX]⟩
def gy : G := ⟨1 + yR, by simp [yR, wNil, wY]⟩

lemma xR_pow4 : (xR * xR) * (xR * xR) = x4R := by
  have hx2 : xR * xR = ⟨fun w => if w = wXX then 1 else 0⟩ := by
    apply R.ext; intro w
    rw [mul_coeff]
    by_cases hw : w = wXX
    · subst hw; decide
    · simp only [hw, ite_false]
      apply Finset.sum_eq_zero
      intro i hi
      simp only [xR]
      by_cases h1 : takeW w i = wX
      · by_cases h2 : dropW w i = wX
        · exfalso; apply hw; apply Subtype.ext
          have h1' : w.1.take i = [false] := congrArg Subtype.val h1
          have h2' : w.1.drop i = [false] := congrArg Subtype.val h2
          rw [← List.take_append_drop i w.1, h1', h2']; rfl
        · simp [h1, h2]
      · simp [h1]
  rw [hx2]
  apply R.ext; intro w
  rw [mul_coeff]
  by_cases hw : w = wX4
  · subst hw; decide
  · simp only [x4R, hw, ite_false]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h1 : takeW w i = wXX
    · by_cases h2 : dropW w i = wXX
      · exfalso; apply hw; apply Subtype.ext
        have h1' : w.1.take i = [false, false] := congrArg Subtype.val h1
        have h2' : w.1.drop i = [false, false] := congrArg Subtype.val h2
        rw [← List.take_append_drop i w.1, h1', h2']; rfl
      · simp [h1, h2]
    · simp [h1]

lemma yR_pow4 : (yR * yR) * (yR * yR) = y4R := by
  have hy2 : yR * yR = ⟨fun w => if w = wYY then 1 else 0⟩ := by
    apply R.ext; intro w
    rw [mul_coeff]
    by_cases hw : w = wYY
    · subst hw; decide
    · simp only [hw, ite_false]
      apply Finset.sum_eq_zero
      intro i hi
      simp only [yR]
      by_cases h1 : takeW w i = wY
      · by_cases h2 : dropW w i = wY
        · exfalso; apply hw; apply Subtype.ext
          have h1' : w.1.take i = [true] := congrArg Subtype.val h1
          have h2' : w.1.drop i = [true] := congrArg Subtype.val h2
          rw [← List.take_append_drop i w.1, h1', h2']; rfl
        · simp [h1, h2]
      · simp [h1]
  rw [hy2]
  apply R.ext; intro w
  rw [mul_coeff]
  by_cases hw : w = wY4
  · subst hw; decide
  · simp only [y4R, hw, ite_false]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h1 : takeW w i = wYY
    · by_cases h2 : dropW w i = wYY
      · exfalso; apply hw; apply Subtype.ext
        have h1' : w.1.take i = [true, true] := congrArg Subtype.val h1
        have h2' : w.1.drop i = [true, true] := congrArg Subtype.val h2
        rw [← List.take_append_drop i w.1, h1', h2']; rfl
      · simp [h1, h2]
    · simp [h1]

lemma witness_not_mem_K : ((gx ^ 4 * gy ^ 4) ^ 2) ∉ K := by
  have hgx4 : (gx ^ 4).val = 1 + x4R := by
    rw [coe_pow_G]
    change (1 + xR) ^ 4 = 1 + x4R
    have h2 : (1 + xR) ^ 2 = 1 + xR * xR := by rw [pow_two, one_add_sq]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, pow_two, one_add_sq, xR_pow4]
  have hgy4 : (gy ^ 4).val = 1 + y4R := by
    rw [coe_pow_G]
    change (1 + yR) ^ 4 = 1 + y4R
    have h2 : (1 + yR) ^ 2 = 1 + yR * yR := by rw [pow_two, one_add_sq]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, pow_two, one_add_sq, yR_pow4]
  let u : R := x4R + y4R + x4R * y4R
  have hz : (gx ^ 4 * gy ^ 4).val = 1 + u := by
    rw [coe_mul_G, hgx4, hgy4]
    dsimp only [u]
    rw [left_distrib, right_distrib, right_distrib, one_mul, mul_one, one_mul]
    abel
  have hz2 : ((gx ^ 4 * gy ^ 4) ^ 2).val = 1 + u * u := by
    rw [coe_pow_G, hz, pow_two, one_add_sq]
  have hu4 : ∀ w : W, w.1.length < 4 → x4R.coeff w = 0 ∧ y4R.coeff w = 0 := by
    intro w hw
    constructor
    · simp only [x4R]; split_ifs with h
      · subst h; exact absurd hw (by decide)
      · rfl
    · simp only [y4R]; split_ifs with h
      · subst h; exact absurd hw (by decide)
      · rfl
  have hxy8 : ∀ w : W, w.1.length < 8 → (x4R * y4R).coeff w = 0 :=
    mul_vanish (fun w hw => (hu4 w hw).1) (fun w hw => (hu4 w hw).2)
  have hu_at4 : ∀ w : W, w.1.length ≤ 4 → u.coeff w = x4R.coeff w + y4R.coeff w := by
    intro w hw
    dsimp only [u]
    rw [add_coeff, hxy8 w (by omega), add_zero, add_coeff]
  have hu_lt4 : ∀ w : W, w.1.length < 4 → u.coeff w = 0 := by
    intro w hw
    rw [hu_at4 w (by omega), (hu4 w hw).1, (hu4 w hw).2, add_zero]
  have huu_len8 : ∀ w : W, w.1.length = 8 →
      (u * u).coeff w = (x4R.coeff (takeW w 4) + y4R.coeff (takeW w 4)) *
        (x4R.coeff (dropW w 4) + y4R.coeff (dropW w 4)) := by
    intro w hw
    rw [mul_coeff, Finset.sum_eq_single 4]
    · rw [hu_at4 (takeW w 4) (by simp [takeW, hw]), hu_at4 (dropW w 4) (by simp [dropW, hw])]
    · intro i hi hne
      have hi_le : i ≤ 8 := by have := Finset.mem_range.mp hi; omega
      by_cases hlt : i < 4
      · rw [hu_lt4 (takeW w i) (by simp [takeW, hw]; omega), zero_mul]
      · rw [hu_lt4 (dropW w i) (by simp [dropW, hw]; omega), mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  intro hmem
  have hzero := hmem.2
  rw [hz2, add_coeff, add_coeff] at hzero
  have h1a : (1 : R).coeff w44 = 0 := by simp [w44]
  have h1b : (1 : R).coeff w62 = 0 := by simp [w62]
  rw [h1a, h1b, zero_add, zero_add] at hzero
  rw [huu_len8 w44 (by decide), huu_len8 w62 (by decide)] at hzero
  have ht44 : takeW w44 4 = wX4 := by decide
  have hd44 : dropW w44 4 = wY4 := by decide
  have ht62 : takeW w62 4 = wX4 := by decide
  have hd62 : dropW w62 4 ≠ wX4 ∧ dropW w62 4 ≠ wY4 := by decide
  rw [ht44, hd44, ht62] at hzero
  simp only [x4R, y4R, ite_true, hd62.1, hd62.2, ite_false] at hzero
  have hxy_ne : wX4 ≠ wY4 := by decide
  have hyx_ne : wY4 ≠ wX4 := by decide
  simp only [hxy_ne, hyx_ne, ite_false] at hzero
  revert hzero; decide

end Mo453115Proof

open Mo453115Proof OMA.S_mo_453115 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453115.main) := by
  intro H
  have hinc := H 2 Nat.prime_two G isPGroup_G 1 2 (by omega)
  have hgx4 : gx ^ 4 ∈ agemo 2 2 (⊤ : Subgroup G) :=
    Subgroup.subset_closure ⟨gx, Subgroup.mem_top _, rfl⟩
  have hgy4 : gy ^ 4 ∈ agemo 2 2 (⊤ : Subgroup G) :=
    Subgroup.subset_closure ⟨gy, Subgroup.mem_top _, rfl⟩
  have hz : gx ^ 4 * gy ^ 4 ∈ agemo 2 2 (⊤ : Subgroup G) :=
    (agemo 2 2 ⊤).mul_mem hgx4 hgy4
  have hz2 : (gx ^ 4 * gy ^ 4) ^ 2 ∈ agemo 2 1 (agemo 2 2 (⊤ : Subgroup G)) :=
    Subgroup.subset_closure ⟨gx ^ 4 * gy ^ 4, hz, rfl⟩
  have hmem_rhs : (gx ^ 4 * gy ^ 4) ^ 2 ∈ agemo 2 2 (agemo 2 1 (⊤ : Subgroup G)) :=
    hinc hz2
  have hmono : agemo 2 2 (agemo 2 1 (⊤ : Subgroup G)) ≤ agemo 2 2 H2 := by
    rw [agemo, Subgroup.closure_le]
    rintro x ⟨h, hh, rfl⟩
    exact Subgroup.subset_closure ⟨h, agemo1_le_H2 hh, rfl⟩
  exact witness_not_mem_K (agemo2_H2_le_K (hmono hmem_rhs))
