import OMAStatements.S_mo_509182

/-!
# Disproof of MathOverflow 509182

We construct the 8-dimensional lifted Radford-Taft complex Hopf `*-`algebra
`H₈ = ℂ⟨g, x | g⁴ = 1, g x = -x g, x² = 1 - g²⟩`
with comultiplication `Δ(g) = g ⊗ g`, `Δ(x) = x ⊗ 1 + g ⊗ x`, counit `ε(g) = 1`, `ε(x) = 0`,
antipode `S(g) = g³`, `S(x) = -g³ x` (so `S²(x) = -x ≠ x`), and conjugate-linear `*-`involution
`g* = g`, `x* = x`, together with its linear dual Hopf `*-`algebra `A = H₈*` endowed with the
standard dual `*-`structure `(f*)(b) = conj (f (S(b)*))`.

1. The canonical evaluation pairing `⟨f, b⟩ = f(b)` is a nondegenerate dual pairing of `A` and
   `H₈` satisfying the standard compatibility `⟨f*, b⟩ = conj ⟨f, S(b)*⟩`.
2. Any dual pairing `Q : A × H₈ → ℂ` has the form `Q(f, b) = f(θ(b))` for a unique bialgebra
   endomorphism `θ : H₈ → H₈`. Every nondegenerate `Q` yields an injective `θ`, forcing
   `θ(g) = g` and `θ(x) = q • x` with `q² = 1` (hence `q ∈ {1, -1}` and `conj q = q`). The
   alternative condition `⟨f*, b⟩ = conj ⟨f, S(b*)⟩` entails `S(θ(x))* = θ(S(x*))`, which gives
   `q • (g³ x) = (-q) • (g³ x)` and hence `q = 0`, contradicting `q² = 1`.

Universe-lifting `A` to `Type u` and `H₈` to `Type v` disproves `OMA.S_mo_509182.main` across all
universe pairs `(u, v)`. (In fact, we also show that every dual pairing `Q` of `A` and `H₈`
satisfying `IsAltStarPairing Q`—even degenerate—must vanish identically on `x`.)
-/

-- Credit: @shubhamphal

open scoped TensorProduct
open OMA.S_mo_509182

namespace MO509182Disproof

/-- Basis index `ZMod 4 × Bool` for `H₈`, representing `g^a` (`(a, false)`) and `g^a x`
(`(a, true)`). -/
private abbrev Idx : Type := ZMod 4 × Bool

/-- The sign `(-1)^a : ℂ` for `a : ZMod 4`, well-defined since `(-1)^4 = 1`. -/
private lemma zmod4_four : (4 : ZMod 4) = 0 := ZMod.natCast_self 4

private lemma zmod4_two_add_two : (2 : ZMod 4) + 2 = 0 := by
  simpa [show (4 : ZMod 4) = 2 + 2 by norm_num] using zmod4_four

private def sgn (a : ZMod 4) : ℂ := (-1 : ℂ) ^ a.val

@[simp] private lemma sgn_zero : sgn 0 = 1 := by simp [sgn]
private lemma zmod4_ne {a b : ZMod 4} (h : a.val ≠ b.val) : a ≠ b :=
  fun hab => h (congrArg ZMod.val hab)

@[simp] private lemma sgn_one : sgn 1 = -1 := by
  have hv : (1 : ZMod 4).val = 1 := rfl
  simp [sgn, hv]
@[simp] private lemma sgn_two : sgn 2 = 1 := by
  have hv : (2 : ZMod 4).val = 2 := rfl
  simp [sgn, hv]
@[simp] private lemma sgn_three : sgn 3 = -1 := by
  have hv : (3 : ZMod 4).val = 3 := rfl
  rw [sgn, hv]; norm_num

private lemma sgn_add (a b : ZMod 4) : sgn (a + b) = sgn a * sgn b := by
  simp only [sgn, ZMod.val_add, ← pow_add]
  have hdiv : a.val + b.val = 4 * ((a.val + b.val) / 4) + (a.val + b.val) % 4 :=
    (Nat.div_add_mod (a.val + b.val) 4).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul]
  norm_num

private lemma sgn_sq (a : ZMod 4) : sgn a * sgn a = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]; norm_num

private lemma sgn_ne_zero (a : ZMod 4) : sgn a ≠ 0 :=
  fun h => one_ne_zero ((sgn_sq a).symm.trans (by rw [h, zero_mul]))

private lemma sgn_neg (a : ZMod 4) : sgn (-a) = sgn a :=
  mul_left_cancel₀ (sgn_ne_zero a) <| by
    rw [← sgn_add, add_neg_cancel, sgn_zero, sgn_sq]

private lemma sgn_sub (a b : ZMod 4) : sgn (a - b) = sgn a * sgn b := by
  rw [sub_eq_add_neg, sgn_add, sgn_neg]

private lemma star_sgn (a : ZMod 4) : star (sgn a) = sgn a := by
  simp [sgn]

/-- Sign factor `(-1)^(b₁ * a₂)` arising from commuting `x^b₁` past `g^a₂`. -/
private def bSgn (b : Bool) (a : ZMod 4) : ℂ :=
  if b then sgn a else 1

@[simp] private lemma bSgn_false (a : ZMod 4) : bSgn false a = 1 := rfl
@[simp] private lemma bSgn_true (a : ZMod 4) : bSgn true a = sgn a := rfl
@[simp] private lemma bSgn_zero (b : Bool) : bSgn b 0 = 1 := by cases b <;> simp [bSgn]

private lemma bSgn_add (b : Bool) (a₁ a₂ : ZMod 4) :
    bSgn b (a₁ + a₂) = bSgn b a₁ * bSgn b a₂ := by
  cases b <;> simp [sgn_add]

private lemma star_bSgn (b : Bool) (a : ZMod 4) : star (bSgn b a) = bSgn b a := by
  cases b <;> simp [star_sgn]

/-! ### Section 1. The 8-dimensional complex Hopf `*-`algebra `H₈` -/

/-- Underlying 8-dimensional `ℂ`-vector space of `H₈`. -/
private structure H8 : Type where
  c : Idx → ℂ

@[simp] private lemma H8.ext_iff (u v : H8) : u = v ↔ ∀ i, u.c i = v.c i := by
  cases u; cases v; simp [funext_iff]

local instance : AddCommGroup H8 where
  zero := ⟨0⟩
  add u v := ⟨u.c + v.c⟩
  neg u := ⟨-u.c⟩
  sub u v := ⟨u.c - v.c⟩
  nsmul n u := ⟨n • u.c⟩
  zsmul n u := ⟨n • u.c⟩
  add_assoc a b d := H8.ext_iff _ _ |>.mpr fun i => add_assoc (a.c i) (b.c i) (d.c i)
  zero_add a := H8.ext_iff _ _ |>.mpr fun i => zero_add (a.c i)
  add_zero a := H8.ext_iff _ _ |>.mpr fun i => add_zero (a.c i)
  add_comm a b := H8.ext_iff _ _ |>.mpr fun i => add_comm (a.c i) (b.c i)
  neg_add_cancel a := H8.ext_iff _ _ |>.mpr fun i => neg_add_cancel (a.c i)
  sub_eq_add_neg a b := H8.ext_iff _ _ |>.mpr fun i => sub_eq_add_neg (a.c i) (b.c i)
  nsmul_zero a := H8.ext_iff _ _ |>.mpr fun i => zero_nsmul (a.c i)
  nsmul_succ n a := H8.ext_iff _ _ |>.mpr fun i => succ_nsmul (a.c i) n
  zsmul_zero' a := H8.ext_iff _ _ |>.mpr fun i => zero_zsmul (a.c i)
  zsmul_succ' n a := H8.ext_iff _ _ |>.mpr fun i => SubNegMonoid.zsmul_succ' n (a.c i)
  zsmul_neg' n a := H8.ext_iff _ _ |>.mpr fun i => SubNegMonoid.zsmul_neg' n (a.c i)

local instance : Module ℂ H8 where
  smul r u := ⟨r • u.c⟩
  one_smul a := H8.ext_iff _ _ |>.mpr fun i => one_smul ℂ (a.c i)
  mul_smul r s a := H8.ext_iff _ _ |>.mpr fun i => mul_smul r s (a.c i)
  smul_zero r := H8.ext_iff _ _ |>.mpr fun _ => smul_zero r
  smul_add r a b := H8.ext_iff _ _ |>.mpr fun i => smul_add r (a.c i) (b.c i)
  add_smul r s a := H8.ext_iff _ _ |>.mpr fun i => add_smul r s (a.c i)
  zero_smul a := H8.ext_iff _ _ |>.mpr fun i => zero_smul ℂ (a.c i)

@[simp] private lemma H8.zero_c (i : Idx) : (0 : H8).c i = 0 := rfl
@[simp] private lemma H8.add_c (u v : H8) (i : Idx) : (u + v).c i = u.c i + v.c i := rfl
@[simp] private lemma H8.neg_c (u : H8) (i : Idx) : (-u).c i = -u.c i := rfl
@[simp] private lemma H8.sub_c (u v : H8) (i : Idx) : (u - v).c i = u.c i - v.c i := rfl
@[simp] private lemma H8.smul_c (r : ℂ) (u : H8) (i : Idx) : (r • u).c i = r * u.c i := rfl
@[simp] private lemma H8.sum_c {ι : Type*} (s : Finset ι) (f : ι → H8) (i : Idx) :
    (∑ t ∈ s, f t).c i = ∑ t ∈ s, (f t).c i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert t s ht ih => simp [Finset.sum_insert ht, ih]

/-- Standard basis vector `e (a, b) = g^a x^b` of `H₈`. -/
private def eb (i : Idx) : H8 := ⟨fun j => if j = i then 1 else 0⟩

@[simp] private lemma eb_c (i j : Idx) : (eb i).c j = if j = i then 1 else 0 := rfl

private lemma H8.eq_sum (u : H8) : u = ∑ i : Idx, u.c i • eb i := by
  rw [H8.ext_iff]; intro j; simp [eb]

/-- Coordinate functional `coord i : H8 →ₗ[ℂ] ℂ`. -/
private def coord (i : Idx) : H8 →ₗ[ℂ] ℂ where
  toFun u := u.c i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma coord_apply (i : Idx) (u : H8) : coord i u = u.c i := rfl

/-- Product of two basis vectors in `H₈`:
`(g^a₁ x^b₁)(g^a₂ x^b₂) = (-1)^(b₁ a₂) g^(a₁+a₂) x^(b₁+b₂)` with `x² = 1 - g²`. -/
private def mulBasis (i j : Idx) : H8 :=
  match i.2, j.2 with
  | false, false => eb (i.1 + j.1, false)
  | false, true  => eb (i.1 + j.1, true)
  | true,  false => sgn j.1 • eb (i.1 + j.1, true)
  | true,  true  => sgn j.1 • (eb (i.1 + j.1, false) - eb (i.1 + j.1 + 2, false))

/-- Bilinear multiplication on `H₈`. -/
private def h8Mul (u v : H8) : H8 :=
  ∑ i : Idx, ∑ j : Idx, (u.c i * v.c j) • mulBasis i j

private lemma h8Mul_eb (i j : Idx) : h8Mul (eb i) (eb j) = mulBasis i j := by
  rw [H8.ext_iff]; intro k
  simp [h8Mul, eb]

private lemma h8Mul_add_left (u₁ u₂ v : H8) : h8Mul (u₁ + u₂) v = h8Mul u₁ v + h8Mul u₂ v := by
  simp only [h8Mul, H8.add_c, add_mul, add_smul, Finset.sum_add_distrib]

private lemma h8Mul_add_right (u v₁ v₂ : H8) : h8Mul u (v₁ + v₂) = h8Mul u v₁ + h8Mul u v₂ := by
  simp only [h8Mul, H8.add_c, mul_add, add_smul, Finset.sum_add_distrib]

private lemma h8Mul_smul_left (r : ℂ) (u v : H8) : h8Mul (r • u) v = r • h8Mul u v := by
  simp only [h8Mul, H8.smul_c, mul_assoc, Finset.smul_sum, smul_smul]

private lemma h8Mul_smul_right (r : ℂ) (u v : H8) : h8Mul u (r • v) = r • h8Mul u v := by
  simp only [h8Mul, H8.smul_c, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]

private lemma h8Mul_zero_left (v : H8) : h8Mul 0 v = 0 := by
  simpa using h8Mul_smul_left 0 0 v

private lemma h8Mul_zero_right (u : H8) : h8Mul u 0 = 0 := by
  simpa using h8Mul_smul_right 0 u 0

private lemma h8Mul_sum_left (s : Finset Idx) (f : Idx → H8) (y : H8) :
    h8Mul (∑ i ∈ s, f i) y = ∑ i ∈ s, h8Mul (f i) y := by
  induction s using Finset.induction_on with
  | empty => simp [h8Mul_zero_left]
  | @insert i s hi ih => simp [Finset.sum_insert hi, h8Mul_add_left, ih]

private lemma h8Mul_sum_right (x : H8) (s : Finset Idx) (f : Idx → H8) :
    h8Mul x (∑ i ∈ s, f i) = ∑ i ∈ s, h8Mul x (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [h8Mul_zero_right]
  | @insert i s hi ih => simp [Finset.sum_insert hi, h8Mul_add_right, ih]

private lemma h8Mul_one_left (u : H8) : h8Mul (eb (0, false)) u = u := by
  conv_lhs => rw [u.eq_sum]
  rw [h8Mul_sum_right]
  have h1 : ∀ i : Idx, h8Mul (eb (0, false)) (eb i) = eb i := by
    rintro ⟨a, false | true⟩ <;> simp [h8Mul_eb, mulBasis]
  simp_rw [h8Mul_smul_right, h1]
  exact u.eq_sum.symm

private lemma h8Mul_one_right (u : H8) : h8Mul u (eb (0, false)) = u := by
  conv_lhs => rw [u.eq_sum]
  rw [h8Mul_sum_left]
  have h1 : ∀ i : Idx, h8Mul (eb i) (eb (0, false)) = eb i := by
    rintro ⟨a, false | true⟩ <;> simp [h8Mul_eb, mulBasis]
  simp_rw [h8Mul_smul_left, h1]
  exact u.eq_sum.symm

private lemma h8Mul_eb_assoc (i j k : Idx) :
    h8Mul (h8Mul (eb i) (eb j)) (eb k) = h8Mul (eb i) (h8Mul (eb j) (eb k)) := by
  rcases i with ⟨a₁, false | true⟩ <;> rcases j with ⟨a₂, false | true⟩ <;>
    rcases k with ⟨a₃, false | true⟩
  · simp [h8Mul_eb, mulBasis, add_assoc]
  · simp [h8Mul_eb, mulBasis, add_assoc]
  · simp [h8Mul_eb, mulBasis, h8Mul_smul_right, add_assoc]
  · simp only [h8Mul_eb, mulBasis, h8Mul_smul_right, sub_eq_add_neg, h8Mul_add_right,
      show ∀ x y : H8, h8Mul x (-y) = -h8Mul x y from fun x y => by
        simpa using h8Mul_smul_right (-1) x y]
    simp only [add_assoc]
  · simp only [h8Mul_eb, mulBasis, h8Mul_smul_left, sgn_add, add_assoc, smul_smul]
  · simp only [h8Mul_eb, mulBasis, h8Mul_smul_left, sgn_add, add_assoc, smul_smul]
  · simp only [h8Mul_eb, mulBasis, h8Mul_smul_left, h8Mul_smul_right, sub_eq_add_neg,
      h8Mul_add_left,
      show ∀ x y : H8, h8Mul (-x) y = -h8Mul x y from fun x y => by
        simpa using h8Mul_smul_left (-1) x y]
    simp only [sgn_add, smul_smul, add_assoc, add_comm (2 : ZMod 4) a₃]
    rw [mul_left_comm (sgn a₃) (sgn a₂) (sgn a₃), sgn_sq, mul_one]
  · simp only [h8Mul_eb, mulBasis, h8Mul_smul_left, h8Mul_smul_right, sub_eq_add_neg,
      h8Mul_add_left, h8Mul_add_right,
      show ∀ x y : H8, h8Mul (-x) y = -h8Mul x y from fun x y => by
        simpa using h8Mul_smul_left (-1) x y,
      show ∀ x y : H8, h8Mul x (-y) = -h8Mul x y from fun x y => by
        simpa using h8Mul_smul_right (-1) x y]
    simp only [sgn_add, sgn_two, mul_one, add_assoc, add_comm (2 : ZMod 4) a₃, smul_add,
      smul_neg, smul_smul]
    rw [mul_left_comm (sgn a₃) (sgn a₂) (sgn a₃), sgn_sq, mul_one]

private lemma h8Mul_assoc (u v w : H8) : h8Mul (h8Mul u v) w = h8Mul u (h8Mul v w) := by
  have hsum_l : ∀ (s : Finset Idx) (f : Idx → H8) (y : H8),
      h8Mul (∑ i ∈ s, f i) y = ∑ i ∈ s, h8Mul (f i) y := fun s f y => by
    induction s using Finset.induction_on with
    | empty => simp [h8Mul_zero_left]
    | @insert i s hi ih => simp [Finset.sum_insert hi, h8Mul_add_left, ih]
  have hsum_r : ∀ (x : H8) (s : Finset Idx) (f : Idx → H8),
      h8Mul x (∑ i ∈ s, f i) = ∑ i ∈ s, h8Mul x (f i) := fun x s f => by
    induction s using Finset.induction_on with
    | empty => simp [h8Mul_zero_right]
    | @insert i s hi ih => simp [Finset.sum_insert hi, h8Mul_add_right, ih]
  conv_lhs => rw [u.eq_sum, v.eq_sum, w.eq_sum]
  conv_rhs => rw [u.eq_sum, v.eq_sum, w.eq_sum]
  simp only [hsum_l, hsum_r, h8Mul_smul_left, h8Mul_smul_right, smul_smul, h8Mul_eb_assoc,
    mul_assoc]

local instance : Ring H8 where
  one := eb (0, false)
  mul := h8Mul
  one_mul := h8Mul_one_left
  mul_one := h8Mul_one_right
  zero_mul := h8Mul_zero_left
  mul_zero := h8Mul_zero_right
  left_distrib := h8Mul_add_right
  right_distrib := h8Mul_add_left
  mul_assoc := h8Mul_assoc

private lemma H8.one_def : (1 : H8) = eb (0, false) := rfl
private lemma H8.mul_eb (i j : Idx) : eb i * eb j = mulBasis i j := h8Mul_eb i j

local instance : Algebra ℂ H8 :=
  Algebra.ofModule (fun r u v => h8Mul_smul_left r u v) (fun r u v => h8Mul_smul_right r u v)

private lemma H8.algebraMap_eq (r : ℂ) : algebraMap ℂ H8 r = r • eb (0, false) := by
  rw [Algebra.algebraMap_eq_smul_one]; rfl

/-- Linear helper: extend a map on basis vectors `Idx → M` to a `ℂ`-linear map `H8 →ₗ[ℂ] M`. -/
private def liftH8 {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Idx → M) : H8 →ₗ[ℂ] M where
  toFun u := ∑ i : Idx, u.c i • f i
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp [Finset.smul_sum, smul_smul]

@[simp] private lemma liftH8_eb {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Idx → M) (i : Idx) :
    liftH8 f (eb i) = f i := by
  simp [liftH8, eb]

private lemma hom_ext_eb {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : H8 →ₗ[ℂ] M}
    (h : ∀ i : Idx, f (eb i) = g (eb i)) : f = g := by
  ext u; rw [u.eq_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h i]

private lemma hom_ext_eb₂ {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : H8 →ₗ[ℂ] H8 →ₗ[ℂ] M} (h : ∀ i j : Idx, f (eb i) (eb j) = g (eb i) (eb j)) :
    f = g :=
  hom_ext_eb fun i => hom_ext_eb fun j => h i j

/-- Comultiplication on basis elements of `H₈`:
`Δ(g^a) = g^a ⊗ g^a` and `Δ(g^a x) = g^a x ⊗ g^a + g^(a+1) ⊗ g^a x`. -/
private noncomputable def comulBasis (i : Idx) : H8 ⊗[ℂ] H8 :=
  match i.2 with
  | false => eb (i.1, false) ⊗ₜ[ℂ] eb (i.1, false)
  | true  => eb (i.1, true) ⊗ₜ[ℂ] eb (i.1, false) + eb (i.1 + 1, false) ⊗ₜ[ℂ] eb (i.1, true)

private noncomputable def h8Comul : H8 →ₗ[ℂ] H8 ⊗[ℂ] H8 := liftH8 comulBasis

/-- Counit `ε(g^a) = 1`, `ε(g^a x) = 0`. -/
private def h8Counit : H8 →ₗ[ℂ] ℂ :=
  liftH8 fun i => if i.2 then 0 else 1

/-- Antipode `S(g^a) = g^(-a)`, `S(g^a x) = -(-1)^a g^(3 - a) x`. -/
private def antipodeBasis (i : Idx) : H8 :=
  match i.2 with
  | false => eb (-i.1, false)
  | true  => (-sgn i.1) • eb (3 - i.1, true)

private def h8Antipode : H8 →ₗ[ℂ] H8 := liftH8 antipodeBasis

noncomputable local instance : Coalgebra ℂ H8 where
  comul := h8Comul
  counit := h8Counit
  coassoc := hom_ext_eb fun ⟨a, b⟩ => by
    cases b
    · simp [h8Comul, comulBasis]
    · simp [h8Comul, comulBasis, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
  rTensor_counit_comp_comul := hom_ext_eb fun ⟨a, b⟩ => by
    cases b <;> simp [h8Comul, h8Counit, comulBasis]
  lTensor_counit_comp_comul := hom_ext_eb fun ⟨a, b⟩ => by
    cases b <;> simp [h8Comul, h8Counit, comulBasis]

private lemma h8Comul_mul (i j : Idx) :
    h8Comul (eb i * eb j) = h8Comul (eb i) * h8Comul (eb j) := by
  rcases i with ⟨a₁, false | true⟩ <;> rcases j with ⟨a₂, false | true⟩
  · simp [H8.mul_eb, mulBasis, h8Comul, comulBasis]
  · simp [H8.mul_eb, mulBasis, h8Comul, comulBasis, mul_add, add_assoc]
  · simp only [H8.mul_eb, mulBasis, h8Comul, map_smul, liftH8_eb, comulBasis, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_add, add_right_comm a₁ 1 a₂]
  · simp only [H8.mul_eb, mulBasis, h8Comul, map_smul, map_sub, liftH8_eb, comulBasis]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, H8.mul_eb, mulBasis]
    simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    have hs1 : sgn (a₂ + 1) = -sgn a₂ := by rw [sgn_add, sgn_one]; ring
    rw [hs1, neg_smul]
    have ha : a₁ + 1 + (a₂ + 1) = a₁ + a₂ + 2 := by ring
    have hb : a₁ + 1 + a₂ = a₁ + a₂ + 1 := by ring
    rw [ha, hb]
    simp only [← TensorProduct.smul_tmul', TensorProduct.neg_tmul]
    abel_nf

noncomputable local instance : Bialgebra ℂ H8 :=
  Bialgebra.mk' ℂ H8
    (by change h8Counit (eb (0, false)) = 1; simp [h8Counit])
    (fun {u v} => by
      have h : (LinearMap.mul ℂ H8).compr₂ h8Counit =
          (LinearMap.mul ℂ ℂ).compl₁₂ h8Counit h8Counit :=
        hom_ext_eb₂ fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
          cases b₁ <;> cases b₂ <;> simp [H8.mul_eb, mulBasis, h8Counit]
      exact DFunLike.congr_fun (DFunLike.congr_fun h u) v)
    (by change h8Comul (eb (0, false)) = 1; simp [h8Comul, comulBasis]; rfl)
    (fun {u v} => by
      let lhs : H8 →ₗ[ℂ] H8 →ₗ[ℂ] H8 ⊗[ℂ] H8 := (LinearMap.mul ℂ H8).compr₂ h8Comul
      let rhs : H8 →ₗ[ℂ] H8 →ₗ[ℂ] H8 ⊗[ℂ] H8 :=
        (LinearMap.mul ℂ (H8 ⊗[ℂ] H8)).compl₁₂ h8Comul h8Comul
      have h : lhs = rhs := hom_ext_eb₂ h8Comul_mul
      exact DFunLike.congr_fun (DFunLike.congr_fun h u) v)

noncomputable local instance : HopfAlgebra ℂ H8 where
  antipode := h8Antipode
  mul_antipode_rTensor_comul := hom_ext_eb fun ⟨a, b⟩ => by
    cases b
    · simp [Coalgebra.comul, Coalgebra.counit, h8Comul, h8Counit, h8Antipode, comulBasis,
        antipodeBasis, H8.mul_eb, mulBasis, H8.algebraMap_eq]
    · simp only [LinearMap.comp_apply, Coalgebra.comul, Coalgebra.counit, h8Comul, h8Counit,
        h8Antipode, liftH8_eb, comulBasis, map_add, LinearMap.rTensor_tmul, antipodeBasis,
        LinearMap.mul'_apply, smul_mul_assoc, H8.mul_eb, mulBasis, map_zero, ite_true]
      have h1 : 3 - a + a = (3 : ZMod 4) := by ring
      have h2 : -(a + 1) + a = (3 : ZMod 4) := by
        calc -(a + 1) + a = 3 - 4 := by ring
          _ = 3 := by rw [zmod4_four, sub_zero]
      rw [h1, h2, neg_smul, smul_smul, sgn_sq, one_smul, neg_add_cancel]
  mul_antipode_lTensor_comul := hom_ext_eb fun ⟨a, b⟩ => by
    cases b
    · simp [Coalgebra.comul, Coalgebra.counit, h8Comul, h8Counit, h8Antipode, comulBasis,
        antipodeBasis, H8.mul_eb, mulBasis, H8.algebraMap_eq]
    · simp only [LinearMap.comp_apply, Coalgebra.comul, Coalgebra.counit, h8Comul, h8Counit,
        h8Antipode, liftH8_eb, comulBasis, map_add, LinearMap.lTensor_tmul, antipodeBasis,
        LinearMap.mul'_apply, mul_smul_comm, H8.mul_eb, mulBasis, map_zero, ite_true]
      have h1 : a + -a = (0 : ZMod 4) := by ring
      have h2 : a + 1 + (3 - a) = (0 : ZMod 4) := by
        calc a + 1 + (3 - a) = 4 := by ring
          _ = 0 := zmod4_four
      rw [h1, h2, sgn_neg, neg_smul, add_neg_cancel]

/-- Conjugate-linear `*-`involution on `H₈` defined by `g* = g`, `x* = x`, so
`(g^a x)* = x g^a = (-1)^a g^a x`. -/
local instance : Star H8 where
  star u := ⟨fun i => bSgn i.2 i.1 * star (u.c i)⟩

@[simp] private lemma H8.star_c (u : H8) (i : Idx) :
    (star u).c i = bSgn i.2 i.1 * star (u.c i) := rfl

private lemma H8.star_eb (i : Idx) : star (eb i) = bSgn i.2 i.1 • eb i := by
  rw [H8.ext_iff]; intro j; simp [eb]; split_ifs with h <;> simp [h]

private lemma H8.star_involutive (u : H8) : star (star u) = u := by
  rw [H8.ext_iff]; intro ⟨a, b⟩
  cases b <;> simp [star_sgn, ← mul_assoc, sgn_sq]

private lemma H8.star_add' (u v : H8) : star (u + v) = star u + star v := by
  rw [H8.ext_iff]; intro i; simp [mul_add]

private lemma H8.star_smul' (r : ℂ) (u : H8) : star (r • u) = star r • star u := by
  rw [H8.ext_iff]; intro i; simp [mul_left_comm]

private lemma H8.star_mul_eb (i j : Idx) : star (eb i * eb j) = star (eb j) * star (eb i) := by
  rcases i with ⟨a₁, false | true⟩ <;> rcases j with ⟨a₂, false | true⟩
  · simp [H8.star_eb, H8.mul_eb, mulBasis, add_comm]
  · simp [H8.star_eb, H8.mul_eb, mulBasis, sgn_add, add_comm, smul_smul, mul_comm]
  · simp only [H8.star_eb, H8.mul_eb, mulBasis, bSgn_false, bSgn_true, one_smul, H8.star_smul',
      star_sgn, mul_smul_comm, smul_smul, sgn_add, add_comm a₂ a₁]
    congr 1; rw [mul_comm (sgn a₁) (sgn a₂), ← mul_assoc, sgn_sq, one_mul]
  · simp only [H8.star_eb, H8.mul_eb, mulBasis, bSgn_true, H8.star_smul',
      show ∀ x y : H8, star (x - y) = star x - star y from fun x y => by
        rw [H8.ext_iff]; intro k; simp [mul_sub],
      bSgn_false, one_smul, star_sgn, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [show a₂ + a₁ = a₁ + a₂ from add_comm a₂ a₁]
    congr 1; rw [mul_left_comm, sgn_sq, mul_one]

local instance : StarRing H8 where
  star_involutive := H8.star_involutive
  star_add := H8.star_add'
  star_mul u v := by
    have hstar_sum : ∀ (s : Finset Idx) (f : Idx → H8),
        star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := fun s f => by
      induction s using Finset.induction_on with
      | empty => rw [H8.ext_iff]; intro k; simp
      | @insert i s hi ih => simp [Finset.sum_insert hi, H8.star_add', ih]
    conv_lhs => rw [u.eq_sum, v.eq_sum]
    conv_rhs => rw [u.eq_sum, v.eq_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, hstar_sum, smul_mul_assoc, mul_smul_comm,
      H8.star_smul', H8.star_mul_eb, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul]

local instance : StarModule ℂ H8 where
  star_smul := H8.star_smul'

private lemma isHopfStar_H8 : IsHopfStarAlgebra H8 where
  comul_star u := by
    conv_lhs => rw [u.eq_sum]
    conv_rhs => rw [u.eq_sum]
    simp only [star_sum, map_sum]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    simp only [star_smul, map_smul, LinearMap.map_smulₛₗ]
    congr 1
    cases b
    · simp [H8.star_eb, Coalgebra.comul, h8Comul, comulBasis, starSemilinear]
    · simp [H8.star_eb, Coalgebra.comul, h8Comul, comulBasis, starSemilinear,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  counit_star u := by
    conv_lhs => rw [u.eq_sum]
    conv_rhs => rw [u.eq_sum]
    simp only [star_sum, map_sum]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    cases b <;> simp [H8.star_eb, Coalgebra.counit, h8Counit]

/-- The key identity `(S ∘ * ∘ S ∘ *) = id` on `H₈`. -/
private lemma h8_star_antipode_invol (u : H8) :
    star (h8Antipode (star (h8Antipode u))) = u := by
  rw [u.eq_sum]
  have h1 : ∀ i : Idx, star (h8Antipode (star (h8Antipode (eb i)))) = eb i := by
    rintro ⟨a, false | true⟩
    · simp [h8Antipode, antipodeBasis, H8.star_eb]
    · simp only [h8Antipode, liftH8_eb, antipodeBasis, star_smul, star_neg, star_sgn,
        H8.star_eb, bSgn_true, map_smul, smul_smul, mul_neg, neg_mul, neg_neg]
      have hsub : 3 - (3 - a) = a := by ring
      rw [hsub]
      simp only [star_mul, star_sgn]
      have hs : sgn (3 - a) * (sgn (3 - a) * sgn a) * sgn a = 1 := by
        rw [← mul_assoc (sgn (3 - a)), sgn_sq, one_mul, sgn_sq]
      rw [hs, one_smul]
  simp only [map_sum, star_sum, map_smul, star_smul, star_star, h1]

private lemma h8_star_antipode_mul (u v : H8) :
    star (h8Antipode (u * v)) = star (h8Antipode u) * star (h8Antipode v) := by
  suffices h : ∀ i j : Idx,
      star (h8Antipode (eb i * eb j)) = star (h8Antipode (eb i)) * star (h8Antipode (eb j)) by
    conv_lhs => rw [u.eq_sum, v.eq_sum]
    conv_rhs => rw [u.eq_sum, v.eq_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, star_sum, smul_mul_assoc, mul_smul_comm,
      map_smul, star_smul, h]
  rintro ⟨a₁, false | true⟩ ⟨a₂, false | true⟩
  · simp [H8.mul_eb, mulBasis, h8Antipode, antipodeBasis, H8.star_eb, neg_add_rev, add_comm]
  · simp only [H8.mul_eb, mulBasis, h8Antipode, liftH8_eb, antipodeBasis, H8.star_eb,
      bSgn_false, bSgn_true, one_smul, star_smul, star_neg, star_sgn, mul_smul_comm, smul_smul]
    have heq : 3 - (a₁ + a₂) = -a₁ + (3 - a₂) := by ring
    have hs : -sgn (a₁ + a₂) * sgn (3 - (a₁ + a₂)) = -sgn a₂ * sgn (3 - a₂) := by
      simp only [sgn_sub, sgn_three, neg_mul, mul_neg, one_mul, neg_neg, sgn_sq]
    rw [hs, heq]
  · simp only [H8.mul_eb, mulBasis, h8Antipode, liftH8_eb, antipodeBasis, H8.star_eb,
      bSgn_false, bSgn_true, one_smul, map_smul, star_smul, star_neg, star_sgn, smul_mul_assoc,
      smul_smul]
    have heq : 3 - (a₁ + a₂) = 3 - a₁ + -a₂ := by ring
    simp only [star_mul, star_neg, star_sgn]
    have hs : -sgn (a₁ + a₂) * sgn a₂ * sgn (3 - (a₁ + a₂)) =
        -sgn a₁ * sgn (3 - a₁) * sgn (-a₂) := by
      simp only [sgn_sub, sgn_neg, sgn_three, mul_neg, neg_mul, one_mul, neg_neg]
      rw [mul_right_comm (sgn (a₁ + a₂)) (sgn a₂) (sgn (a₁ + a₂)), sgn_sq, sgn_sq]
    rw [hs, heq]
  · simp only [H8.mul_eb, mulBasis, h8Antipode, liftH8_eb, antipodeBasis, H8.star_eb,
      bSgn_false, bSgn_true, one_smul, map_smul, map_sub, star_smul, star_sub, star_neg,
      star_sgn, smul_mul_assoc, mul_smul_comm, smul_smul]
    have h1 : 3 - a₁ + (3 - a₂) = -(a₁ + a₂) + 2 := by
      calc 3 - a₁ + (3 - a₂) = -(a₁ + a₂) + 2 + 4 := by ring
        _ = -(a₁ + a₂) + 2 := by rw [zmod4_four, add_zero]
    have h2 : -(a₁ + a₂) + 2 + 2 = -(a₁ + a₂) := by
      rw [add_assoc, zmod4_two_add_two, add_zero]
    have h3 : -(a₁ + a₂ + 2) = -(a₁ + a₂) + 2 := by
      calc -(a₁ + a₂ + 2) = -(a₁ + a₂) + 2 - 4 := by ring
        _ = -(a₁ + a₂) + 2 := by rw [zmod4_four, sub_zero]
    have hs : -sgn a₂ * sgn (3 - a₂) * (-sgn a₁ * sgn (3 - a₁) * sgn (3 - a₂)) = -sgn a₂ := by
      simp only [sgn_sub, sgn_three, neg_mul, mul_neg, neg_neg, one_mul, sgn_sq]
    rw [h1, h2, h3, hs, neg_smul, ← smul_neg, neg_sub, smul_sub]

private lemma h8_star_antipode_one : star (h8Antipode (1 : H8)) = 1 := by
  simp [H8.one_def, h8Antipode, antipodeBasis, H8.star_eb]

private lemma h8_comul_antipode (u : H8) :
    h8Comul (h8Antipode u) =
      (TensorProduct.comm ℂ H8 H8) (TensorProduct.map h8Antipode h8Antipode (h8Comul u)) := by
  rw [u.eq_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
  simp only [map_smul]; congr 1
  cases b
  · simp [h8Antipode, antipodeBasis, h8Comul, comulBasis]
  · simp only [h8Antipode, liftH8_eb, antipodeBasis, h8Comul, map_smul, comulBasis, map_add,
      TensorProduct.map_tmul, TensorProduct.comm_tmul, smul_add,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    have h1 : 3 - a + 1 = -a := by
      calc 3 - a + 1 = 4 - a := by ring
        _ = -a := by rw [zmod4_four, zero_sub]
    have h2 : -(a + 1) = 3 - a := by
      calc -(a + 1) = 3 - a - 4 := by ring
        _ = 3 - a := by rw [zmod4_four, sub_zero]
    rw [h1, h2, add_comm]

private lemma h8_counit_antipode (u : H8) : h8Counit (h8Antipode u) = h8Counit u := by
  rw [u.eq_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
  cases b <;> simp [h8Antipode, antipodeBasis, h8Counit]

/-! ### Section 2. The dual complex Hopf `*-`algebra `H₈*` and standard pairing -/

/-- The linear dual `H₈*`, wrapped as a one-field structure over `H₈ →ₗ[ℂ] ℂ` and equipped with
its dual Hopf `*-`algebra structure. -/
private structure H8Dual : Type where
  c : Idx → ℂ

private def H8Dual.fn (f : H8Dual) : H8 →ₗ[ℂ] ℂ := liftH8 f.c

private def ofLin (φ : H8 →ₗ[ℂ] ℂ) : H8Dual := ⟨fun i => φ (eb i)⟩

@[simp] private lemma ofLin_fn (φ : H8 →ₗ[ℂ] ℂ) : (ofLin φ).fn = φ :=
  hom_ext_eb fun i => by simp [H8Dual.fn, ofLin]

private lemma dExt_c {f g : H8Dual} (h : ∀ i : Idx, f.c i = g.c i) : f = g := by
  cases f; cases g; exact congrArg H8Dual.mk (funext h)

private lemma dExt_eb {f g : H8Dual} (h : ∀ i : Idx, f.fn (eb i) = g.fn (eb i)) : f = g :=
  dExt_c fun i => by simpa [H8Dual.fn] using h i

private lemma dExt {f g : H8Dual} (h : ∀ u : H8, f.fn u = g.fn u) : f = g :=
  dExt_eb fun i => h (eb i)

local instance : AddCommGroup H8Dual where
  zero := ⟨0⟩
  add f g := ⟨f.c + g.c⟩
  neg f := ⟨-f.c⟩
  sub f g := ⟨f.c - g.c⟩
  nsmul n f := ⟨n • f.c⟩
  zsmul n f := ⟨n • f.c⟩
  add_assoc a b d := dExt_c fun i => add_assoc (a.c i) (b.c i) (d.c i)
  zero_add a := dExt_c fun i => zero_add (a.c i)
  add_zero a := dExt_c fun i => add_zero (a.c i)
  add_comm a b := dExt_c fun i => add_comm (a.c i) (b.c i)
  neg_add_cancel a := dExt_c fun i => neg_add_cancel (a.c i)
  sub_eq_add_neg a b := dExt_c fun i => sub_eq_add_neg (a.c i) (b.c i)
  nsmul_zero a := dExt_c fun i => zero_nsmul (a.c i)
  nsmul_succ n a := dExt_c fun i => succ_nsmul (a.c i) n
  zsmul_zero' a := dExt_c fun i => zero_zsmul (a.c i)
  zsmul_succ' n a := dExt_c fun i => SubNegMonoid.zsmul_succ' n (a.c i)
  zsmul_neg' n a := dExt_c fun i => SubNegMonoid.zsmul_neg' n (a.c i)

@[simp] private lemma H8Dual.zero_fn : (0 : H8Dual).fn = 0 :=
  hom_ext_eb fun _ => by simp [fn]; rfl
@[simp] private lemma H8Dual.add_fn (f g : H8Dual) : (f + g).fn = f.fn + g.fn :=
  hom_ext_eb fun _ => by simp [fn]; rfl
@[simp] private lemma H8Dual.sum_fn {ι : Type*} (s : Finset ι) (f : ι → H8Dual) :
    (∑ t ∈ s, f t).fn = ∑ t ∈ s, (f t).fn := by
  classical
  induction s using Finset.induction_on with
  | empty => exact H8Dual.zero_fn
  | @insert t s ht ih => simp [Finset.sum_insert ht, ih]

/-- Dual basis element `dc i : H8Dual` representing `coord i`. -/
private def dc (i : Idx) : H8Dual := ofLin (coord i)

@[simp] private lemma dc_fn (i : Idx) : (dc i).fn = coord i := ofLin_fn (coord i)

private def dualMul (f g : H8Dual) : H8Dual :=
  ⟨fun k =>
    match k.2 with
    | false => f.c (k.1, false) * g.c (k.1, false)
    | true  => f.c (k.1, true) * g.c (k.1, false) + f.c (k.1 + 1, false) * g.c (k.1, true)⟩

private lemma dualMul_apply (f g : H8Dual) (u : H8) :
    (dualMul f g).fn u = LinearMap.mul' ℂ ℂ (TensorProduct.map f.fn g.fn (h8Comul u)) := by
  let rhs : H8 →ₗ[ℂ] ℂ := (LinearMap.mul' ℂ ℂ).comp ((TensorProduct.map f.fn g.fn).comp h8Comul)
  have heq : (dualMul f g).fn = rhs := hom_ext_eb fun ⟨a, b⟩ => by
    cases b <;> simp [rhs, dualMul, H8Dual.fn, h8Comul, comulBasis]
  exact DFunLike.congr_fun heq u

private lemma dualMul_assoc (f g h : H8Dual) :
    dualMul (dualMul f g) h = dualMul f (dualMul g h) :=
  dExt_eb fun ⟨a, b⟩ => by
    cases b <;> simp [dualMul_apply, h8Comul, comulBasis, mul_assoc, mul_add, add_mul, add_assoc]

private def dualOne : H8Dual := ⟨fun i => if i.2 then 0 else 1⟩

private lemma dualOne_fn : dualOne.fn = h8Counit := rfl

private lemma dualMul_one_l (f : H8Dual) : dualMul dualOne f = f :=
  dExt_c fun ⟨_, b⟩ => by cases b <;> simp [dualMul, dualOne]
private lemma dualMul_one_r (f : H8Dual) : dualMul f dualOne = f :=
  dExt_c fun ⟨_, b⟩ => by cases b <;> simp [dualMul, dualOne]
private lemma dualMul_zero_l (f : H8Dual) : dualMul 0 f = 0 :=
  dExt_c fun ⟨_, b⟩ => by
    cases b <;> simp [dualMul, show ∀ i, (0 : H8Dual).c i = 0 from fun _ => rfl]
private lemma dualMul_zero_r (f : H8Dual) : dualMul f 0 = 0 :=
  dExt_c fun ⟨_, b⟩ => by
    cases b <;> simp [dualMul, show ∀ i, (0 : H8Dual).c i = 0 from fun _ => rfl]
private lemma dualMul_add_r (f g h : H8Dual) :
    dualMul f (g + h) = dualMul f g + dualMul f h :=
  dExt_c fun ⟨_, b⟩ => by
    have hc : ∀ (p q : H8Dual) i, (p + q).c i = p.c i + q.c i := fun _ _ _ => rfl
    cases b <;> simp only [dualMul, hc] <;> ring
private lemma dualMul_add_l (f g h : H8Dual) :
    dualMul (f + g) h = dualMul f h + dualMul g h :=
  dExt_c fun ⟨_, b⟩ => by
    have hc : ∀ (p q : H8Dual) i, (p + q).c i = p.c i + q.c i := fun _ _ _ => rfl
    cases b <;> simp only [dualMul, hc] <;> ring

local instance : Ring H8Dual where
  one := dualOne
  mul := dualMul
  one_mul := dualMul_one_l
  mul_one := dualMul_one_r
  zero_mul := dualMul_zero_l
  mul_zero := dualMul_zero_r
  left_distrib := dualMul_add_r
  right_distrib := dualMul_add_l
  mul_assoc := dualMul_assoc

@[simp] private lemma dual_one_fn : (1 : H8Dual).fn = h8Counit := rfl
@[simp] private lemma dual_mul_fn (f g : H8Dual) (u : H8) :
    (f * g).fn u = LinearMap.mul' ℂ ℂ (TensorProduct.map f.fn g.fn (h8Comul u)) :=
  dualMul_apply f g u

local instance : Algebra ℂ H8Dual where
  smul r f := ⟨r • f.c⟩
  algebraMap :=
    { toFun := fun r => ⟨r • dualOne.c⟩
      map_one' := dExt_c fun i => one_smul ℂ (dualOne.c i)
      map_mul' := fun r s => by
        change (⟨(r * s) • dualOne.c⟩ : H8Dual) = dualMul ⟨r • dualOne.c⟩ ⟨s • dualOne.c⟩
        exact dExt_c fun ⟨_, b⟩ => by cases b <;> simp [dualMul, dualOne]
      map_zero' := dExt_c fun i => zero_smul ℂ (dualOne.c i)
      map_add' := fun r s => dExt_c fun i => add_smul r s (dualOne.c i) }
  commutes' r f := by
    change dualMul ⟨r • dualOne.c⟩ f = dualMul f ⟨r • dualOne.c⟩
    exact dExt_c fun ⟨_, b⟩ => by cases b <;> simp [dualMul, dualOne] <;> ring
  smul_def' r f := by
    change (⟨r • f.c⟩ : H8Dual) = dualMul ⟨r • dualOne.c⟩ f
    exact dExt_c fun ⟨_, b⟩ => by cases b <;> simp [dualMul, dualOne]

@[simp] private lemma H8Dual.smul_fn (r : ℂ) (f : H8Dual) : (r • f).fn = r • f.fn :=
  hom_ext_eb fun _ => by
    have hs : ∀ i : Idx, (r • f).c i = r * f.c i := fun _ => rfl
    simp [fn, hs]

private lemma dual_eq_sum (f : H8Dual) : f = ∑ i : Idx, f.fn (eb i) • dc i :=
  dExt_eb fun j => by simp [eb]

/-- Standard evaluation pairing `evPair : H₈* →ₗ[ℂ] H₈ →ₗ[ℂ] ℂ`. -/
private def evPair : H8Dual →ₗ[ℂ] H8 →ₗ[ℂ] ℂ where
  toFun f := f.fn
  map_add' f g := H8Dual.add_fn f g
  map_smul' r f := H8Dual.smul_fn r f

@[simp] private lemma evPair_apply (f : H8Dual) (u : H8) : evPair f u = f.fn u := rfl

/-- Dual comultiplication `Δ(f) = ∑_{i, j} f(e_i e_j) dc_i ⊗ dc_j`. -/
private noncomputable def dualComul : H8Dual →ₗ[ℂ] H8Dual ⊗[ℂ] H8Dual where
  toFun f := ∑ i : Idx, ∑ j : Idx, f.fn (eb i * eb j) • (dc i ⊗ₜ[ℂ] dc j)
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.smul_sum, smul_smul]

/-- Dual counit `ε(f) = f(1)`. -/
private def dualCounit : H8Dual →ₗ[ℂ] ℂ where
  toFun f := f.fn 1
  map_add' f g := by simp
  map_smul' r f := by simp

/-- Evaluate a tensor `t : H₈* ⊗ H₈*` on `(eb i, eb j)`. -/
private noncomputable def evalDual2 (i j : Idx) : H8Dual ⊗[ℂ] H8Dual →ₗ[ℂ] ℂ :=
  (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map (evPair.flip (eb i)) (evPair.flip (eb j)))

private lemma dual_tensor_ext {t₁ t₂ : H8Dual ⊗[ℂ] H8Dual}
    (h : ∀ i j : Idx, evalDual2 i j t₁ = evalDual2 i j t₂) : t₁ = t₂ := by
  have hdecomp : ∀ t : H8Dual ⊗[ℂ] H8Dual,
      t = ∑ i : Idx, ∑ j : Idx, evalDual2 i j t • (dc i ⊗ₜ[ℂ] dc j) := fun t => by
    refine TensorProduct.induction_on t (by simp) (fun f g => ?_) (fun x y hx hy => ?_)
    · conv_lhs => rw [dual_eq_sum f, dual_eq_sum g]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', Finset.smul_sum, smul_smul, evalDual2, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply, evPair_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_comm (g.fn (eb j)) (f.fn (eb i))]
    · simp only [map_add, add_smul, Finset.sum_add_distrib]
      rw [← hx, ← hy]
  rw [hdecomp t₁, hdecomp t₂]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h i j]

private lemma evalDual2_dualComul (f : H8Dual) (u v : H8) :
    LinearMap.mul' ℂ ℂ (TensorProduct.map (evPair.flip u) (evPair.flip v) (dualComul f)) =
      f.fn (u * v) := by
  simp only [dualComul, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply, evPair_apply, dc_fn,
    coord_apply, smul_eq_mul]
  conv_rhs => rw [u.eq_sum, v.eq_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma evalDual3_ext {t₁ t₂ : H8Dual ⊗[ℂ] (H8Dual ⊗[ℂ] H8Dual)}
    (h : ∀ i j k : Idx,
      LinearMap.mul' ℂ ℂ (TensorProduct.map (evPair.flip (eb i)) (evalDual2 j k) t₁) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (evPair.flip (eb i)) (evalDual2 j k) t₂)) :
    t₁ = t₂ := by
  let ev3 (i j k : Idx) : H8Dual ⊗[ℂ] (H8Dual ⊗[ℂ] H8Dual) →ₗ[ℂ] ℂ :=
    (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map (evPair.flip (eb i)) (evalDual2 j k))
  have hdecomp : ∀ t : H8Dual ⊗[ℂ] (H8Dual ⊗[ℂ] H8Dual),
      t = ∑ i : Idx, ∑ j : Idx, ∑ k : Idx,
        ev3 i j k t • (dc i ⊗ₜ[ℂ] (dc j ⊗ₜ[ℂ] dc k)) := fun t => by
    refine TensorProduct.induction_on t (by simp) (fun f s => ?_) (fun x y hx hy => ?_)
    · refine TensorProduct.induction_on s (by simp) (fun g q => ?_) (fun x y hx hy => ?_)
      · conv_lhs => rw [dual_eq_sum f, dual_eq_sum g, dual_eq_sum q]
        simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
          ← TensorProduct.smul_tmul', Finset.smul_sum, smul_smul, ev3, evalDual2,
          LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
          LinearMap.flip_apply, evPair_apply]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by congr 1; ring
      · simp only [TensorProduct.tmul_add, map_add, add_smul, Finset.sum_add_distrib]
        rw [← hx, ← hy]
    · simp only [map_add, add_smul, Finset.sum_add_distrib]
      rw [← hx, ← hy]
  rw [hdecomp t₁, hdecomp t₂]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by rw [show ev3 i j k t₁ = ev3 i j k t₂ from h i j k]

private lemma dual_coassoc :
    TensorProduct.assoc ℂ H8Dual H8Dual H8Dual ∘ₗ
        LinearMap.rTensor H8Dual dualComul ∘ₗ dualComul =
      LinearMap.lTensor H8Dual dualComul ∘ₗ dualComul := by
  refine LinearMap.ext fun f => evalDual3_ext fun i j k => ?_
  simp only [LinearMap.comp_apply]
  have hL : LinearMap.mul' ℂ ℂ (TensorProduct.map (evPair.flip (eb i)) (evalDual2 j k)
      (TensorProduct.assoc ℂ H8Dual H8Dual H8Dual (dualComul.rTensor H8Dual (dualComul f)))) =
      f.fn (eb i * eb j * eb k) := by
    have ht : ∀ t : H8Dual ⊗[ℂ] H8Dual,
        LinearMap.mul' ℂ ℂ (TensorProduct.map (evPair.flip (eb i)) (evalDual2 j k)
          (TensorProduct.assoc ℂ H8Dual H8Dual H8Dual (dualComul.rTensor H8Dual t))) =
        LinearMap.mul' ℂ ℂ (TensorProduct.map (evPair.flip (eb i * eb j))
          (evPair.flip (eb k)) t) := fun t =>
      TensorProduct.induction_on t (by simp) (fun p q => by
        simp only [LinearMap.rTensor_tmul, dualComul, LinearMap.coe_mk, AddHom.coe_mk,
          TensorProduct.sum_tmul, TensorProduct.smul_tmul', map_sum, map_smul,
          TensorProduct.assoc_tmul, TensorProduct.map_tmul, evalDual2, LinearMap.comp_apply,
          LinearMap.mul'_apply, LinearMap.flip_apply, evPair_apply, dc_fn, coord_apply,
          eb_c, smul_eq_mul]
        rw [Finset.sum_eq_single i
          (fun a _ ha => Finset.sum_eq_zero fun b _ => by rw [if_neg ha]; simp)
          (fun h => False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single j
          (fun b _ hb => by rw [if_neg hb]; simp)
          (fun h => False.elim (h (Finset.mem_univ _)))]
        simp) (fun a b ha hb => by simp only [map_add, ha, hb])
    rw [ht, evalDual2_dualComul]
  have hR : LinearMap.mul' ℂ ℂ (TensorProduct.map (evPair.flip (eb i)) (evalDual2 j k)
      (dualComul.lTensor H8Dual (dualComul f))) =
      f.fn (eb i * (eb j * eb k)) := by
    have ht : ∀ t : H8Dual ⊗[ℂ] H8Dual,
        LinearMap.mul' ℂ ℂ (TensorProduct.map (evPair.flip (eb i)) (evalDual2 j k)
          (dualComul.lTensor H8Dual t)) =
        LinearMap.mul' ℂ ℂ (TensorProduct.map (evPair.flip (eb i))
          (evPair.flip (eb j * eb k)) t) := fun t =>
      TensorProduct.induction_on t (by simp) (fun p q => by
        simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
          evalDual2, LinearMap.comp_apply]
        rw [evalDual2_dualComul]; rfl) (fun a b ha hb => by simp only [map_add, ha, hb])
    rw [ht, evalDual2_dualComul]
  exact hL.trans ((congrArg f.fn (mul_assoc _ _ _)).trans hR.symm)

noncomputable local instance : Coalgebra ℂ H8Dual where
  comul := dualComul
  counit := dualCounit
  coassoc := dual_coassoc
  rTensor_counit_comp_comul := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, dualComul, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, map_smul, LinearMap.rTensor_tmul, dualCounit, dc_fn, coord_apply,
      H8.one_def, eb_c]
    change ∑ i : Idx, ∑ j : Idx,
        f.fn (eb i * eb j) • ((if ((0 : ZMod 4), false) = i then (1 : ℂ) else 0) ⊗ₜ[ℂ] dc j) =
      (1 : ℂ) ⊗ₜ[ℂ] f
    rw [Finset.sum_eq_single (0, false)
      (fun i _ hi => Finset.sum_eq_zero fun j _ => by
        rw [if_neg (Ne.symm hi), TensorProduct.zero_tmul, smul_zero])
      (fun h => False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, ← H8.one_def, one_mul, ← TensorProduct.tmul_smul,
      ← TensorProduct.tmul_sum, ← dual_eq_sum f]
  lTensor_counit_comp_comul := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, dualComul, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, map_smul, LinearMap.lTensor_tmul, dualCounit, dc_fn, coord_apply,
      H8.one_def, eb_c]
    have hinner : ∀ i : Idx, ∑ j : Idx,
        f.fn (eb i * eb j) • (dc i ⊗ₜ[ℂ] (if ((0 : ZMod 4), false) = j then (1 : ℂ) else 0)) =
        (f.fn (eb i) • dc i) ⊗ₜ[ℂ] (1 : ℂ) := fun i => by
      rw [Finset.sum_eq_single (0, false)
        (fun j _ hj => by rw [if_neg (Ne.symm hj), TensorProduct.tmul_zero, smul_zero])
        (fun h => False.elim (h (Finset.mem_univ _)))]
      rw [if_pos rfl, ← H8.one_def, mul_one, TensorProduct.smul_tmul']
    change ∑ i : Idx, ∑ j : Idx,
        f.fn (eb i * eb j) • (dc i ⊗ₜ[ℂ] (if ((0 : ZMod 4), false) = j then (1 : ℂ) else 0)) =
      f ⊗ₜ[ℂ] (1 : ℂ)
    simp_rw [hinner, ← TensorProduct.sum_tmul, ← dual_eq_sum f]

private lemma evalDual2_mul (f g : H8Dual) (i j : Idx) :
    evalDual2 i j (dualComul f * dualComul g) = (f * g).fn (eb i * eb j) := by
  have hbil : ∀ (s₁ s₂ : H8 ⊗[ℂ] H8),
      LinearMap.mul' ℂ ℂ (TensorProduct.map f.fn g.fn (s₁ * s₂)) =
      ∑ p₁ : Idx, ∑ p₂ : Idx, f.fn (eb p₁ * eb p₂) *
        ∑ q₁ : Idx, ∑ q₂ : Idx, g.fn (eb q₁ * eb q₂) *
          (LinearMap.mul' ℂ ℂ (TensorProduct.map (coord p₁) (coord q₁) s₁) *
           LinearMap.mul' ℂ ℂ (TensorProduct.map (coord p₂) (coord q₂) s₂)) := by
    intro s₁ s₂
    refine TensorProduct.induction_on s₁ (by simp) (fun x₁ y₁ => ?_) (fun a b ha hb => by
      simp only [add_mul, map_add, mul_add, Finset.sum_add_distrib, ha, hb])
    refine TensorProduct.induction_on s₂ (by simp) (fun x₂ y₂ => ?_) (fun a b ha hb => by
      simp only [mul_add, map_add, Finset.sum_add_distrib, ha, hb])
    simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, coord_apply]
    have hexp : ∀ (h : H8Dual) (a b : H8),
        h.fn (a * b) = ∑ r₁ : Idx, ∑ r₂ : Idx, h.fn (eb r₁ * eb r₂) * (a.c r₁ * b.c r₂) := by
      intro h a b
      conv_lhs => rw [a.eq_sum, b.eq_sum]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
        map_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
    rw [hexp f x₁ x₂, hexp g y₁ y₂, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₂ _ => by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by ring
  rw [dual_mul_fn, h8Comul_mul, hbil]
  have hmul_sum : dualComul f * dualComul g =
      ∑ p₁ : Idx, ∑ p₂ : Idx, f.fn (eb p₁ * eb p₂) •
        ∑ q₁ : Idx, ∑ q₂ : Idx, g.fn (eb q₁ * eb q₂) •
          ((dc p₁ * dc q₁) ⊗ₜ[ℂ] (dc p₂ * dc q₂)) := by
    change (∑ p₁ : Idx, ∑ p₂ : Idx, f.fn (eb p₁ * eb p₂) • (dc p₁ ⊗ₜ[ℂ] dc p₂)) *
        (∑ q₁ : Idx, ∑ q₂ : Idx, g.fn (eb q₁ * eb q₂) • (dc q₁ ⊗ₜ[ℂ] dc q₂)) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [smul_mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul]
  rw [hmul_sum]
  simp only [map_sum, map_smul, evalDual2, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.mul'_apply, LinearMap.flip_apply, evPair_apply, dual_mul_fn, dc_fn, smul_eq_mul]

private lemma dual_counit_one : dualCounit 1 = 1 := by
  simp [dualCounit, H8.one_def, h8Counit]

private lemma dual_counit_mul (f g : H8Dual) :
    dualCounit (f * g) = dualCounit f * dualCounit g := by
  simp only [dualCounit, LinearMap.coe_mk, AddHom.coe_mk]
  simp [H8.one_def, h8Comul, comulBasis]

private lemma evalDual2_comul_eb (f : H8Dual) (i j : Idx) :
    evalDual2 i j (dualComul f) = f.fn (eb i * eb j) := by
  rw [evalDual2, LinearMap.comp_apply, evalDual2_dualComul]

private lemma dual_comul_one : dualComul 1 = 1 := by
  refine dual_tensor_ext fun i j => ?_
  rw [evalDual2_comul_eb, dual_one_fn, Algebra.TensorProduct.one_def]
  simp only [evalDual2, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    LinearMap.flip_apply, evPair_apply, dual_one_fn]
  exact Bialgebra.counit_mul (R := ℂ) (A := H8) (eb i) (eb j)

private lemma dual_comul_mul (f g : H8Dual) :
    dualComul (f * g) = dualComul f * dualComul g := by
  refine dual_tensor_ext fun i j => ?_
  rw [evalDual2_comul_eb, evalDual2_mul]

noncomputable local instance : Bialgebra ℂ H8Dual :=
  Bialgebra.mk' ℂ H8Dual dual_counit_one (fun {f g} => dual_counit_mul f g)
    dual_comul_one (fun {f g} => dual_comul_mul f g)

private lemma fn_eb_eq_c (q : H8Dual) (i : Idx) : q.fn (eb i) = q.c i := liftH8_eb q.c i

private lemma dual_hterm_r (f : H8Dual) (t : H8 ⊗[ℂ] H8) :
    ∑ p : Idx, ∑ q : Idx, f.fn (eb p * eb q) *
      LinearMap.mul' ℂ ℂ (TensorProduct.map ((coord p).comp h8Antipode) (coord q) t) =
    f.fn (LinearMap.mul' ℂ H8 (h8Antipode.rTensor H8 t)) := by
  refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun a b ha hb => by
    simp only [map_add, mul_add, Finset.sum_add_distrib, ha, hb])
  simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply, coord_apply,
    LinearMap.rTensor_tmul]
  conv_rhs => rw [(h8Antipode x).eq_sum, y.eq_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
    map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private lemma dual_hterm_l (f : H8Dual) (t : H8 ⊗[ℂ] H8) :
    ∑ p : Idx, ∑ q : Idx, f.fn (eb p * eb q) *
      LinearMap.mul' ℂ ℂ (TensorProduct.map (coord p) ((coord q).comp h8Antipode) t) =
    f.fn (LinearMap.mul' ℂ H8 (h8Antipode.lTensor H8 t)) := by
  refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun a b ha hb => by
    simp only [map_add, mul_add, Finset.sum_add_distrib, ha, hb])
  simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply, coord_apply,
    LinearMap.lTensor_tmul]
  conv_rhs => rw [x.eq_sum, (h8Antipode y).eq_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
    map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private lemma dual_antipode_rhs (f : H8Dual) (k : Idx) :
    f.fn 1 * h8Counit (eb k) =
      ((Algebra.linearMap ℂ H8Dual ∘ₗ Coalgebra.counit (R := ℂ)) f).fn (eb k) := by
  rw [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
    H8Dual.smul_fn, LinearMap.smul_apply, dual_one_fn, smul_eq_mul]
  rfl

/-- Dual antipode `S(f) = f ∘ S` on `H₈*`. -/
private def dualAntipode : H8Dual →ₗ[ℂ] H8Dual where
  toFun f := ofLin (f.fn.comp h8Antipode)
  map_add' f g := dExt fun u => by simp
  map_smul' r f := dExt fun u => by simp

@[simp] private lemma dualAntipode_fn (f : H8Dual) :
    (dualAntipode f).fn = f.fn.comp h8Antipode :=
  ofLin_fn _

private lemma dualComul_eq_sum (f : H8Dual) :
    Coalgebra.comul (R := ℂ) f =
      ∑ i : Idx, ∑ j : Idx, f.fn (eb i * eb j) • (dc i ⊗ₜ[ℂ] dc j) := rfl

private lemma dual_antipode_r_mid (f : H8Dual) (k : Idx) :
    f.fn (LinearMap.mul' ℂ H8 (h8Antipode.rTensor H8 (h8Comul (eb k)))) =
      ((Algebra.linearMap ℂ H8Dual ∘ₗ Coalgebra.counit (R := ℂ)) f).fn (eb k) := by
  have hap := DFunLike.congr_fun
    (HopfAlgebra.mul_antipode_rTensor_comul (R := ℂ) (A := H8)) (eb k)
  change LinearMap.mul' ℂ H8 (h8Antipode.rTensor H8 (h8Comul (eb k))) =
    algebraMap ℂ H8 (h8Counit (eb k)) at hap
  rw [hap, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
  exact dual_antipode_rhs f k

private lemma dual_antipode_l_mid (f : H8Dual) (k : Idx) :
    f.fn (LinearMap.mul' ℂ H8 (h8Antipode.lTensor H8 (h8Comul (eb k)))) =
      ((Algebra.linearMap ℂ H8Dual ∘ₗ Coalgebra.counit (R := ℂ)) f).fn (eb k) := by
  have hap := DFunLike.congr_fun
    (HopfAlgebra.mul_antipode_lTensor_comul (R := ℂ) (A := H8)) (eb k)
  change LinearMap.mul' ℂ H8 (h8Antipode.lTensor H8 (h8Comul (eb k))) =
    algebraMap ℂ H8 (h8Counit (eb k)) at hap
  rw [hap, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
  exact dual_antipode_rhs f k

noncomputable local instance : HopfAlgebra ℂ H8Dual where
  antipode := dualAntipode
  mul_antipode_rTensor_comul := by
    refine LinearMap.ext fun f => dExt_eb fun k => ?_
    refine Eq.trans ?_ (dual_antipode_r_mid f k)
    rw [← dual_hterm_r f (h8Comul (eb k)), LinearMap.comp_apply, LinearMap.comp_apply,
      dualComul_eq_sum f]
    simp only [map_sum, map_smul, LinearMap.rTensor_tmul, LinearMap.mul'_apply, H8Dual.sum_fn,
      H8Dual.smul_fn, LinearMap.sum_apply, LinearMap.smul_apply, dual_mul_fn, dualAntipode_fn,
      dc_fn, smul_eq_mul]
  mul_antipode_lTensor_comul := by
    refine LinearMap.ext fun f => dExt_eb fun k => ?_
    refine Eq.trans ?_ (dual_antipode_l_mid f k)
    rw [← dual_hterm_l f (h8Comul (eb k)), LinearMap.comp_apply, LinearMap.comp_apply,
      dualComul_eq_sum f]
    simp only [map_sum, map_smul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, H8Dual.sum_fn,
      H8Dual.smul_fn, LinearMap.sum_apply, LinearMap.smul_apply, dual_mul_fn, dualAntipode_fn,
      dc_fn, smul_eq_mul]

/-- Standard dual `*-`involution `(f*)(u) = conj (f (S(u)*))` on `H₈*`. -/
local instance : Star H8Dual where
  star f := ⟨fun i => star (f.fn (star (h8Antipode (eb i))))⟩

@[simp] private lemma dual_star_apply (f : H8Dual) (u : H8) :
    (star f).fn u = star (f.fn (star (h8Antipode u))) := by
  have hsc : ∀ i : Idx, (star f).c i = star (f.fn (star (h8Antipode (eb i)))) := fun _ => rfl
  have hl : (star f).fn u = ∑ i : Idx, u.c i * star (f.fn (star (h8Antipode (eb i)))) := by
    simp only [H8Dual.fn, liftH8, LinearMap.coe_mk, AddHom.coe_mk, hsc, smul_eq_mul]
  have hr : star (f.fn (star (h8Antipode u))) =
      ∑ i : Idx, u.c i * star (f.fn (star (h8Antipode (eb i)))) := by
    conv_lhs => rw [u.eq_sum]
    simp only [map_sum, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, H8.star_smul', map_smul, smul_eq_mul, star_mul, star_star, mul_comm]
  exact hl.trans hr.symm

noncomputable local instance : StarRing H8Dual where
  star_involutive f := dExt fun u => by simp [h8_star_antipode_invol]
  star_add f g := dExt fun u => by simp
  star_mul f g := dExt fun u => by
    simp only [dual_star_apply, dual_mul_fn]
    have hcs := isHopfStar_H8.comul_star (h8Antipode u)
    change h8Comul (star (h8Antipode u)) =
      TensorProduct.map (starSemilinear H8) (starSemilinear H8) (h8Comul (h8Antipode u)) at hcs
    rw [hcs, h8_comul_antipode]
    have ht : ∀ t : H8 ⊗[ℂ] H8,
        star (LinearMap.mul' ℂ ℂ (TensorProduct.map f.fn g.fn
          (TensorProduct.map (starSemilinear H8) (starSemilinear H8)
            ((TensorProduct.comm ℂ H8 H8) (TensorProduct.map h8Antipode h8Antipode t))))) =
        LinearMap.mul' ℂ ℂ (TensorProduct.map (star g).fn (star f).fn t) := fun t =>
      TensorProduct.induction_on t (by simp) (fun x y => by simp [starSemilinear, mul_comm])
        (fun a b ha hb => by simp only [map_add, star_add, ha, hb])
    exact ht (h8Comul u)

local instance : StarModule ℂ H8Dual where
  star_smul r f := dExt fun u => by simp

private lemma isHopfStar_H8Dual : IsHopfStarAlgebra H8Dual where
  comul_star f := dual_tensor_ext fun i j => by
    simp only [Coalgebra.comul, evalDual2, LinearMap.comp_apply]
    rw [evalDual2_dualComul]
    simp only [dual_star_apply, h8_star_antipode_mul]
    have ht : ∀ t : H8Dual ⊗[ℂ] H8Dual,
        LinearMap.mul' ℂ ℂ (TensorProduct.map (evPair.flip (eb i)) (evPair.flip (eb j))
          (TensorProduct.map (starSemilinear H8Dual) (starSemilinear H8Dual) t)) =
        star (LinearMap.mul' ℂ ℂ (TensorProduct.map
          (evPair.flip (star (h8Antipode (eb i))))
          (evPair.flip (star (h8Antipode (eb j)))) t)) := fun t =>
      TensorProduct.induction_on t (by simp) (fun p q => by simp [starSemilinear])
        (fun a b ha hb => by simp only [map_add, star_add, ha, hb])
    rw [ht, evalDual2_dualComul]
  counit_star f := by
    simp [Coalgebra.counit, dualCounit, h8_star_antipode_one]

private lemma evPair_isDual : IsDualPairing evPair where
  mul_left f g u := dualMul_apply f g u
  one_left _ := rfl
  mul_right f u v := (evalDual2_dualComul f u v).symm
  one_right _ := rfl

private lemma evPair_isNondeg : IsNondegenerate evPair :=
  ⟨fun _ hf => dExt fun u => (hf u).trans (by simp),
   fun _ hu => (H8.ext_iff _ _).mpr fun i => by simpa using hu (dc i)⟩

private lemma evPair_isStandard : IsStandardStarPairing evPair :=
  fun f u => dual_star_apply f u

/-! ### Section 3. Impossibility of any nondegenerate alternative `*-`pairing -/

/-- No nondegenerate dual pairing `Q : H₈* →ₗ[ℂ] H₈ →ₗ[ℂ] ℂ` satisfies `IsAltStarPairing Q`. -/
private lemma no_alt_pairing (Q : H8Dual →ₗ[ℂ] H8 →ₗ[ℂ] ℂ)
    (hQ : IsDualPairing Q) (hN : IsNondegenerate Q) (hAlt : IsAltStarPairing Q) : False := by
  -- Express `Q f u = f (θ u)` via `θ u = ∑ i, Q (coord i) u • eb i`.
  let θ : H8 →ₗ[ℂ] H8 :=
    { toFun := fun u => ∑ i : Idx, Q (dc i) u • eb i
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [Finset.smul_sum, smul_smul] }
  have hQθ : ∀ (f : H8Dual) (u : H8), Q f u = f.fn (θ u) := fun f u => by
    conv_lhs => rw [dual_eq_sum f]
    conv_rhs => rw [(θ u).eq_sum]
    simp only [θ, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hθ_inj : Function.Injective θ := fun u v huv => by
    have h0 : θ (u - v) = 0 := by rw [map_sub, huv, sub_self]
    exact sub_eq_zero.mp (hN.2 (u - v) fun f => by rw [hQθ, h0, map_zero])
  have hθ_one : θ 1 = 1 :=
    (H8.ext_iff _ _).mpr fun i => by
      rw [← coord_apply, ← coord_apply i 1, ← dc_fn, ← hQθ, hQ.one_right]
      simp [Coalgebra.counit, dualCounit, dc_fn]
  have hθ_mul : ∀ u v : H8, θ (u * v) = θ u * θ v := fun u v =>
    (H8.ext_iff _ _).mpr fun k => by
      rw [← coord_apply, ← dc_fn, ← hQθ, hQ.mul_right]
      simp only [Coalgebra.comul, dualComul, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply, smul_eq_mul, hQθ,
        dc_fn, coord_apply]
      conv_rhs => rw [(θ u).eq_sum, (θ v).eq_sum]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, H8.sum_c,
        H8.smul_c, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hθ_counit : ∀ u : H8, h8Counit (θ u) = h8Counit u := fun u => by
    rw [← dual_one_fn, ← hQθ 1 u]; exact hQ.one_left u
  have hθ_comul : ∀ (i j : Idx) (u : H8),
      LinearMap.mul' ℂ ℂ (TensorProduct.map (coord i) (coord j) (h8Comul (θ u))) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (coord i ∘ₗ θ) (coord j ∘ₗ θ) (h8Comul u)) := by
    intro i j u
    rw [← dc_fn i, ← dc_fn j, ← dual_mul_fn, ← hQθ, hQ.mul_left, dc_fn, dc_fn]
    have h1 : Q (dc i) = coord i ∘ₗ θ := LinearMap.ext fun w => by rw [hQθ, dc_fn]; rfl
    have h2 : Q (dc j) = coord j ∘ₗ θ := LinearMap.ext fun w => by rw [hQθ, dc_fn]; rfl
    rw [h1, h2]; rfl
  -- From `IsAltStarPairing Q`: `star (S (θ u)) = θ (S (star u))` for every `u : H₈`.
  have hθ_alt : ∀ u : H8, star (h8Antipode (θ u)) = θ (h8Antipode (star u)) := fun u =>
    (H8.ext_iff _ _).mpr fun i => by
      have h := hAlt (dc i) u
      rw [hQθ, hQθ, dual_star_apply, dc_fn] at h
      exact star_injective h
  -- Helper: evaluate `(coord i ⊗ coord j) (h8Comul w)` explicitly.
  let c2 (i j : Idx) (w : H8) : ℂ :=
    LinearMap.mul' ℂ ℂ (TensorProduct.map (coord i) (coord j) (h8Comul w))
  have hc2_eq : ∀ (i j : Idx) (w : H8),
      c2 i j w = ∑ k : Idx, w.c k * c2 i j (eb k) := fun i j w => by
    conv_lhs => rw [w.eq_sum]
    simp [c2, map_sum, map_smul]
  have hc2_eb : ∀ (i j k : Idx), c2 i j (eb k) =
      match k.2 with
      | false => (if i = (k.1, false) then 1 else 0) * (if j = (k.1, false) then 1 else 0)
      | true  => (if i = (k.1, true) then 1 else 0) * (if j = (k.1, false) then 1 else 0) +
                 (if i = (k.1 + 1, false) then 1 else 0) * (if j = (k.1, true) then 1 else 0) := by
    rintro i j ⟨a, false | true⟩
    · simp only [c2, h8Comul, liftH8_eb, comulBasis, TensorProduct.map_tmul, LinearMap.mul'_apply,
        coord_apply, eb_c]
    · simp only [c2, h8Comul, liftH8_eb, comulBasis, map_add, TensorProduct.map_tmul,
        LinearMap.mul'_apply, coord_apply, eb_c]
  -- Step 1: Classify `g' = θ g` where `g = eb (1, false)` (grouplike of order 4).
  let g : H8 := eb (1, false)
  let x : H8 := eb (0, true)
  have hg'_gl : ∀ i j : Idx, c2 i j (θ g) = (θ g).c i * (θ g).c j := fun i j => by
    simpa [c2, g, h8Comul, comulBasis] using hθ_comul i j g
  have hg'_true : ∀ a : ZMod 4, (θ g).c (a, true) = 0 := fun a => by
    have h := hg'_gl (a, true) (a, true)
    rw [hc2_eq] at h
    have h0 : ∑ k : Idx, (θ g).c k * c2 (a, true) (a, true) (eb k) = 0 :=
      Finset.sum_eq_zero fun ⟨r, b⟩ _ => by cases b <;> simp [hc2_eb]
    rw [h0] at h
    exact mul_self_eq_zero.mp h.symm
  have hg'_idem : ∀ a : ZMod 4, (θ g).c (a, false) * (θ g).c (a, false) = (θ g).c (a, false) := by
    intro a
    have h := (hg'_gl (a, false) (a, false)).symm
    rw [hc2_eq] at h
    rw [h, Fintype.sum_prod_type]
    simp [hg'_true, hc2_eb]
  have hg'_orth : ∀ a b : ZMod 4, a ≠ b → (θ g).c (a, false) * (θ g).c (b, false) = 0 := by
    intro a b hab
    have h := (hg'_gl (a, false) (b, false)).symm
    rw [hc2_eq] at h
    rw [h, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r _ => ?_
    have : ∀ bl : Bool, (θ g).c (r, bl) * c2 (a, false) (b, false) (eb (r, bl)) = 0 := by
      rintro (false | true)
      · simp only [hc2_eb, Prod.mk.injEq, and_true]
        by_cases hra : a = r
        · subst hra; simp [Ne.symm hab]
        · simp [hra]
      · simp [hg'_true]
    exact Finset.sum_eq_zero fun bl _ => this bl
  have hg'_sum : ∑ a : ZMod 4, (θ g).c (a, false) = 1 := by
    have h := hθ_counit g
    have hg1 : h8Counit g = 1 := by simp [g, h8Counit]
    rw [hg1] at h
    rw [← h]
    conv_rhs => rw [(θ g).eq_sum]
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool]; simp [hg'_true, h8Counit]
  obtain ⟨a₀, ha₀_ne⟩ : ∃ a₀ : ZMod 4, (θ g).c (a₀, false) ≠ 0 := by
    by_contra hall; push Not at hall
    simp [hall] at hg'_sum
  have ha₀_one : (θ g).c (a₀, false) = 1 :=
    mul_left_cancel₀ ha₀_ne ((hg'_idem a₀).trans (mul_one _).symm)
  have hθg : θ g = eb (a₀, false) := by
    rw [H8.ext_iff]; rintro ⟨r, false | true⟩
    · by_cases hr : r = a₀
      · subst hr; simp [ha₀_one]
      · have := hg'_orth a₀ r (Ne.symm hr)
        rw [ha₀_one, one_mul] at this
        simp [this, hr]
    · simp [hg'_true]
  -- `a₀` cannot be `0` or `2` because `g² = eb (2, false) ≠ 1`.
  have ha₀_odd : a₀ = 1 ∨ a₀ = 3 := by
    have hg2 : g * g = eb (2, false) := (H8.mul_eb _ _).trans rfl
    have hg2_ne : g * g ≠ 1 := fun h => by
      have hc := (H8.ext_iff _ _).mp (hg2.symm.trans h) (2, false)
      have h20 : (2 : ZMod 4) ≠ 0 := zmod4_ne (by change 2 ≠ 0; norm_num)
      simp [H8.one_def, eb, h20] at hc
    fin_cases a₀
    · exfalso; apply hg2_ne; apply hθ_inj
      rw [hθ_mul, hθg, hθ_one, H8.mul_eb, mulBasis]; rfl
    · exact Or.inl rfl
    · exfalso; apply hg2_ne; apply hθ_inj
      rw [hθ_mul, hθg, hθ_one, H8.mul_eb, H8.one_def]
      exact congrArg (fun a => eb (a, false)) zmod4_two_add_two
    · exact Or.inr rfl
  -- Step 2: Classify `θ x` (skew-primitive `Δ(θ x) = θ x ⊗ 1 + g^a₀ ⊗ θ x`).
  have hθx_sp : ∀ i j : Idx,
      c2 i j (θ x) =
        (θ x).c i * (if j = (0, false) then 1 else 0) +
        (if i = (a₀, false) then 1 else 0) * (θ x).c j := fun i j => by
    have h := hθ_comul i j x
    simp only [x, h8Comul, liftH8_eb, comulBasis, map_add, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.comp_apply, coord_apply, zero_add] at h
    change c2 i j (θ x) = (θ x).c i * (θ 1).c j + (θ g).c i * (θ x).c j at h
    rw [hθ_one, hθg, H8.one_def] at h
    simpa only [eb_c] using h
  have hθx_true : ∀ r : ZMod 4, r ≠ 0 → (θ x).c (r, true) = 0 := fun r hr => by
    have h := hθx_sp (r, true) (0, false)
    simp only [↓reduceIte, mul_one, Prod.mk.injEq, reduceCtorEq, and_false, zero_mul,
      add_zero] at h
    rw [hc2_eq, Fintype.sum_prod_type] at h
    have hlhs : (∑ a : ZMod 4, ∑ b : Bool,
        (θ x).c (a, b) * c2 (r, true) (0, false) (eb (a, b))) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        rw [Fintype.sum_bool]
        simp only [hc2_eb, Prod.mk.injEq, and_true, reduceCtorEq, and_false, ↓reduceIte,
          zero_mul, add_zero, mul_zero]
        by_cases ha : a = 0
        · subst ha; simp [hr]
        · simp [Ne.symm ha]
    exact h.symm.trans hlhs
  -- Compare coefficient of `(1, false) ⊗ (0, true)` in `Δ(θ x)`: forces `a₀ = 1`!
  have h10 : (θ x).c (0, true) = (if (1 : ZMod 4) = a₀ then 1 else 0) * (θ x).c (0, true) := by
    have h := hθx_sp (1, false) (0, true)
    simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte, mul_zero, zero_add,
      and_true] at h
    rw [hc2_eq, Fintype.sum_prod_type] at h
    have hlhs : (∑ a : ZMod 4, ∑ b : Bool,
        (θ x).c (a, b) * c2 (1, false) (0, true) (eb (a, b))) = (θ x).c (0, true) := by
      simp [hc2_eb]
    exact hlhs.symm.trans h
  -- Anticommutation `g * x = -x * g` eliminates all `(r, false)` coordinates of `θ x`.
  have hgx : g * x = -(x * g) := by
    simp [g, x, H8.mul_eb, mulBasis, sgn_one]
  have hθx_false : ∀ r : ZMod 4, (θ x).c (r, false) = 0 := fun r => by
    have hcomm : θ g * θ x = -(θ x * θ g) := by
      rw [← hθ_mul, hgx, map_neg, hθ_mul]
    rw [hθg] at hcomm
    have hc := (H8.ext_iff _ _).mp hcomm (a₀ + r, false)
    have hl : (eb (a₀, false) * θ x).c (a₀ + r, false) = (θ x).c (r, false) := by
      have h1 : eb (a₀, false) * θ x = ∑ i : Idx, (θ x).c i • (eb (a₀, false) * eb i) := by
        conv_lhs => rw [(θ x).eq_sum]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul_comm _ _ _
      rw [h1, H8.sum_c, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, H8.smul_c, H8.mul_eb, mulBasis, eb_c]
      rw [Finset.sum_eq_single r
        (fun s _ hs => by
          have hne : a₀ + r ≠ a₀ + s := fun he => hs (add_left_cancel he).symm
          simp [hne])
        (fun hr0 => False.elim (hr0 (Finset.mem_univ r)))]
      simp
    have hr' : (θ x * eb (a₀, false)).c (a₀ + r, false) = (θ x).c (r, false) := by
      have h1 : θ x * eb (a₀, false) = ∑ i : Idx, (θ x).c i • (eb i * eb (a₀, false)) := by
        conv_lhs => rw [(θ x).eq_sum]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _
      rw [h1, H8.sum_c, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, H8.smul_c, H8.mul_eb, mulBasis, eb_c]
      rw [Finset.sum_eq_single r
        (fun s _ hs => by
          have hne : a₀ + r ≠ s + a₀ :=
            fun he => hs (add_right_cancel (he.symm.trans (add_comm a₀ r)))
          simp [hne])
        (fun hr0 => False.elim (hr0 (Finset.mem_univ r)))]
      simp [add_comm a₀ r]
    rw [hl, H8.neg_c, hr'] at hc
    exact CharZero.eq_neg_self_iff.mp hc
  -- Deduce `θ x = q • x` and `a₀ = 1` with `q² = 1`.
  let q : ℂ := (θ x).c (0, true)
  have hθx : θ x = q • x := by
    rw [H8.ext_iff]; rintro ⟨r, false | true⟩
    · simp [x, hθx_false]
    · by_cases hr : r = 0
      · subst hr; simp [x, q]
      · simp [x, hθx_true r hr, hr]
  have hq_ne : q ≠ 0 := fun hq0 => by
    have hx0 : x = 0 := hθ_inj (by rw [hθx, hq0, zero_smul, map_zero])
    have := (H8.ext_iff _ _).mp hx0 (0, true)
    norm_num [x, eb] at this
  have ha₀_eq1 : a₀ = 1 := by
    rcases ha₀_odd with rfl | rfl
    · rfl
    · exfalso
      have h13 : (1 : ZMod 4) ≠ 3 := zmod4_ne (by change 1 ≠ 3; norm_num)
      simp [h13] at h10
      exact hq_ne h10
  have hx_sq : x * x = eb (0, false) - eb (2, false) := by
    simp [x, H8.mul_eb, mulBasis, sgn_zero]
  have hq_sq : q * q = 1 := by
    have h1 : θ (x * x) = q • (q • (x * x)) := by
      rw [hθ_mul, hθx, smul_mul_assoc, mul_smul_comm]
    have h2 : θ (x * x) = eb (0, false) - eb (2, false) := by
      have hg2 : g * g = eb (2, false) := (H8.mul_eb _ _).trans rfl
      rw [hx_sq, ← H8.one_def, ← hg2, map_sub, hθ_one, hθ_mul, hθg, ha₀_eq1, hg2]
    have hc := (H8.ext_iff _ _).mp (h1.symm.trans h2) (0, false)
    have h02 : (0 : ZMod 4) ≠ 2 := zmod4_ne (by change 0 ≠ 2; norm_num)
    rw [hx_sq] at hc
    simpa [eb, h02] using hc
  have hstar_q : star q = q := by
    rcases mul_self_eq_one_iff.mp hq_sq with hq | hq <;> simp [hq]
  -- Step 3: Evaluate `star (S (θ x)) = θ (S (star x))` at `(3, true)` to get `q = -q`!
  have hstar_x : star x = x := by simp [x, H8.star_eb]
  have hS_x : h8Antipode x = -eb (3, true) := by
    simp [x, h8Antipode, antipodeBasis, sgn_zero]
  have hstar_e3 : star (eb (3, true)) = -eb (3, true) := by
    simp [H8.star_eb, sgn_three]
  have hθ_e3 : θ (eb (3, true)) = q • eb (3, true) := by
    have hg3x : g * (g * g) * x = eb (3, true) := by
      have hg2 : g * g = eb (2, false) := (H8.mul_eb _ _).trans rfl
      have hg3 : g * eb (2, false) = eb (3, false) := (H8.mul_eb _ _).trans rfl
      rw [hg2, hg3]
      exact (H8.mul_eb _ _).trans rfl
    rw [← hg3x, hθ_mul, hθ_mul, hθ_mul, hθg, ha₀_eq1, hθx, mul_smul_comm]
  have hcontra := hθ_alt x
  rw [hθx, hstar_x, map_smul, hS_x, smul_neg, star_neg, star_smul, hstar_q, hstar_e3,
    smul_neg, neg_neg, map_neg, hθ_e3] at hcontra
  have hc := (H8.ext_iff _ _).mp hcontra (3, true)
  have hq0 : q = -q := by simpa [eb] using hc
  exact hq_ne (CharZero.eq_neg_self_iff.mp hq0)

/-! ### Section 4. Universe lifting to arbitrary `(Type u, Type v)` -/

/-- Generic transport of `Ring`, `HopfAlgebra ℂ`, `StarRing`, `StarModule ℂ`, and
`IsHopfStarAlgebra` along `ULift.{w}`. -/
private structure Lifted (X : Type) : Type w where
  val : X

private def liftedEquiv (X : Type) : Lifted.{w} X ≃ X where
  toFun a := a.val
  invFun x := ⟨x⟩
  left_inv a := by cases a; rfl
  right_inv _ := rfl

local instance instLiftedRing (X : Type) [Ring X] : Ring (Lifted.{w} X) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.val + b.val⟩
  mul a b := ⟨a.val * b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  npow n a := ⟨a.val ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc a b d := congrArg Lifted.mk (add_assoc a.val b.val d.val)
  zero_add a := congrArg Lifted.mk (zero_add a.val)
  add_zero a := congrArg Lifted.mk (add_zero a.val)
  add_comm a b := congrArg Lifted.mk (add_comm a.val b.val)
  neg_add_cancel a := congrArg Lifted.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg Lifted.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a := congrArg Lifted.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg Lifted.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg Lifted.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg Lifted.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg Lifted.mk (SubNegMonoid.zsmul_neg' n a.val)
  left_distrib a b d := congrArg Lifted.mk (left_distrib a.val b.val d.val)
  right_distrib a b d := congrArg Lifted.mk (right_distrib a.val b.val d.val)
  zero_mul a := congrArg Lifted.mk (zero_mul a.val)
  mul_zero a := congrArg Lifted.mk (mul_zero a.val)
  mul_assoc a b d := congrArg Lifted.mk (mul_assoc a.val b.val d.val)
  one_mul a := congrArg Lifted.mk (one_mul a.val)
  mul_one a := congrArg Lifted.mk (mul_one a.val)
  npow_zero a := congrArg Lifted.mk (pow_zero a.val)
  npow_succ n a := congrArg Lifted.mk (pow_succ a.val n)
  natCast_zero := congrArg Lifted.mk Nat.cast_zero
  natCast_succ n := congrArg Lifted.mk (Nat.cast_succ n)
  intCast_ofNat n := congrArg Lifted.mk (Int.cast_natCast n)
  intCast_negSucc n := congrArg Lifted.mk (Int.cast_negSucc n)

local instance instLiftedSMul (X : Type) [Ring X] [Algebra ℂ X] : SMul ℂ (Lifted.{w} X) where
  smul r a := ⟨r • a.val⟩

local instance instLiftedModule (X : Type) [Ring X] [Algebra ℂ X] :
    Module ℂ (Lifted.{w} X) :=
  Function.Injective.module ℂ
    { toFun := Lifted.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (liftedEquiv.{w} X).injective (fun _ _ => rfl)

local instance instLiftedAlgebra (X : Type) [Ring X] [Algebra ℂ X] :
    Algebra ℂ (Lifted.{w} X) :=
  Algebra.ofModule (fun r a b => congrArg Lifted.mk (smul_mul_assoc r a.val b.val))
    (fun r a b => congrArg Lifted.mk (mul_smul_comm r a.val b.val))

private def liftedAlgEquiv (X : Type) [Ring X] [Algebra ℂ X] : Lifted.{w} X ≃ₐ[ℂ] X where
  toFun a := a.val
  invFun x := ⟨x⟩
  left_inv a := by cases a; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' r := by change r • (1 : X) = algebraMap ℂ X r; rw [Algebra.algebraMap_eq_smul_one]

private def liftedLinEquiv (X : Type) [Ring X] [Algebra ℂ X] : Lifted.{w} X ≃ₗ[ℂ] X :=
  (liftedAlgEquiv.{w} X).toLinearEquiv

noncomputable local instance instLiftedCoalgebra (X : Type) [Ring X] [HopfAlgebra ℂ X] :
    Coalgebra ℂ (Lifted.{w} X) where
  comul := (TensorProduct.map (liftedLinEquiv.{w} X).symm.toLinearMap
      (liftedLinEquiv.{w} X).symm.toLinearMap).comp
    ((Coalgebra.comul (R := ℂ) (A := X)).comp (liftedLinEquiv.{w} X).toLinearMap)
  counit := (Coalgebra.counit (R := ℂ) (A := X)).comp (liftedLinEquiv.{w} X).toLinearMap
  coassoc := by
    refine LinearMap.ext fun ⟨x⟩ => ?_
    have hc := DFunLike.congr_fun (Coalgebra.coassoc (R := ℂ) (A := X)) x
    simp only [LinearMap.comp_apply] at hc ⊢
    let e := (liftedLinEquiv.{w} X).symm.toLinearMap
    have hL : ∀ t : X ⊗[ℂ] X,
        TensorProduct.assoc ℂ _ _ _
          (((TensorProduct.map e e).comp
            (Coalgebra.comul ∘ₗ (liftedLinEquiv.{w} X).toLinearMap)).rTensor _
            (TensorProduct.map e e t)) =
        TensorProduct.map e (TensorProduct.map e e)
          (TensorProduct.assoc ℂ X X X ((Coalgebra.comul (R := ℂ)).rTensor X t)) := fun t => by
      refine TensorProduct.induction_on t (by simp) (fun a b => ?_) (fun a b ha hb => by
        simp only [map_add, ha, hb])
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
      change TensorProduct.assoc ℂ _ _ _
          (TensorProduct.map e e (Coalgebra.comul (R := ℂ) a) ⊗ₜ[ℂ] e b) = _
      refine TensorProduct.induction_on (Coalgebra.comul (R := ℂ) a) (by simp)
        (fun p q => by simp) (fun p q hp hq => by simp [map_add, TensorProduct.add_tmul, hp, hq])
    have hR : ∀ t : X ⊗[ℂ] X,
        ((TensorProduct.map e e).comp
          (Coalgebra.comul ∘ₗ (liftedLinEquiv.{w} X).toLinearMap)).lTensor _
          (TensorProduct.map e e t) =
        TensorProduct.map e (TensorProduct.map e e)
          ((Coalgebra.comul (R := ℂ)).lTensor X t) := fun t => by
      refine TensorProduct.induction_on t (by simp) (fun a b => ?_) (fun a b ha hb => by
        simp only [map_add, ha, hb])
      simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply]
      rfl
    exact (hL _).trans
      ((congrArg (TensorProduct.map e (TensorProduct.map e e)) hc).trans (hR _).symm)
  rTensor_counit_comp_comul := by
    refine LinearMap.ext fun ⟨x⟩ => ?_
    have h := DFunLike.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := ℂ) (A := X)) x
    simp only [LinearMap.comp_apply] at h ⊢
    have ht : ∀ t : X ⊗[ℂ] X,
        ((Coalgebra.counit (R := ℂ)).comp (liftedLinEquiv.{w} X).toLinearMap).rTensor _
          (TensorProduct.map (liftedLinEquiv.{w} X).symm.toLinearMap
            (liftedLinEquiv.{w} X).symm.toLinearMap t) =
        TensorProduct.map LinearMap.id (liftedLinEquiv.{w} X).symm.toLinearMap
          ((Coalgebra.counit (R := ℂ)).rTensor X t) := fun t => by
      refine TensorProduct.induction_on t (by simp) (fun a b => rfl)
        (fun a b ha hb => by simp only [map_add, ha, hb])
    refine (ht _).trans ?_
    change TensorProduct.map LinearMap.id (liftedLinEquiv.{w} X).symm.toLinearMap
      ((Coalgebra.counit (R := ℂ)).rTensor X (Coalgebra.comul x)) = (1 : ℂ) ⊗ₜ[ℂ] ⟨x⟩
    rw [h]; rfl
  lTensor_counit_comp_comul := by
    refine LinearMap.ext fun ⟨x⟩ => ?_
    have h := DFunLike.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := ℂ) (A := X)) x
    simp only [LinearMap.comp_apply] at h ⊢
    have ht : ∀ t : X ⊗[ℂ] X,
        ((Coalgebra.counit (R := ℂ)).comp (liftedLinEquiv.{w} X).toLinearMap).lTensor _
          (TensorProduct.map (liftedLinEquiv.{w} X).symm.toLinearMap
            (liftedLinEquiv.{w} X).symm.toLinearMap t) =
        TensorProduct.map (liftedLinEquiv.{w} X).symm.toLinearMap LinearMap.id
          ((Coalgebra.counit (R := ℂ)).lTensor X t) := fun t => by
      refine TensorProduct.induction_on t (by simp) (fun a b => rfl)
        (fun a b ha hb => by simp only [map_add, ha, hb])
    refine (ht _).trans ?_
    change TensorProduct.map (liftedLinEquiv.{w} X).symm.toLinearMap LinearMap.id
      ((Coalgebra.counit (R := ℂ)).lTensor X (Coalgebra.comul x)) = ⟨x⟩ ⊗ₜ[ℂ] (1 : ℂ)
    rw [h]; rfl

noncomputable local instance instLiftedBialgebra (X : Type) [Ring X] [HopfAlgebra ℂ X] :
    Bialgebra ℂ (Lifted.{w} X) :=
  Bialgebra.mk' ℂ (Lifted.{w} X)
    (by
      change Coalgebra.counit (R := ℂ) (1 : X) = 1
      exact Bialgebra.counit_one (R := ℂ) (A := X))
    (fun {a b} => Bialgebra.counit_mul (R := ℂ) (A := X) a.val b.val)
    (by
      change TensorProduct.map _ _ (Coalgebra.comul (R := ℂ) (1 : X)) = 1
      rw [Bialgebra.comul_one]; rfl)
    (fun {a b} => by
      let e := (liftedAlgEquiv.{w} X).symm.toAlgHom
      have hmul : ∀ s t : X ⊗[ℂ] X,
          TensorProduct.map e.toLinearMap e.toLinearMap (s * t) =
            TensorProduct.map e.toLinearMap e.toLinearMap s *
            TensorProduct.map e.toLinearMap e.toLinearMap t := fun s t => by
        refine TensorProduct.induction_on s (by simp) (fun x₁ y₁ => ?_)
          (fun p q hp hq => by simp [add_mul, map_add, hp, hq])
        refine TensorProduct.induction_on t (by simp) (fun x₂ y₂ => by
          simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul]; rfl)
          (fun p q hp hq => by simp [mul_add, map_add, hp, hq])
      change TensorProduct.map e.toLinearMap e.toLinearMap (Coalgebra.comul (a.val * b.val)) = _
      rw [Bialgebra.comul_mul, hmul]; rfl)

noncomputable local instance instLiftedHopf (X : Type) [Ring X] [HopfAlgebra ℂ X] :
    HopfAlgebra ℂ (Lifted.{w} X) where
  antipode := (liftedLinEquiv.{w} X).symm.toLinearMap.comp
    ((HopfAlgebra.antipode (R := ℂ) (A := X)).comp (liftedLinEquiv.{w} X).toLinearMap)
  mul_antipode_rTensor_comul := by
    refine LinearMap.ext fun ⟨x⟩ => ?_
    have h := DFunLike.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := ℂ) (A := X)) x
    simp only [LinearMap.comp_apply] at h ⊢
    have ht : ∀ t : X ⊗[ℂ] X,
        LinearMap.mul' ℂ (Lifted.{w} X)
          (((liftedLinEquiv.{w} X).symm.toLinearMap.comp
              ((HopfAlgebra.antipode (R := ℂ)).comp (liftedLinEquiv.{w} X).toLinearMap)).rTensor _
            (TensorProduct.map (liftedLinEquiv.{w} X).symm.toLinearMap
              (liftedLinEquiv.{w} X).symm.toLinearMap t)) =
        (liftedLinEquiv.{w} X).symm (LinearMap.mul' ℂ X
          ((HopfAlgebra.antipode (R := ℂ)).rTensor X t)) := fun t => by
      refine TensorProduct.induction_on t (by simp) (fun a b => rfl)
        (fun a b ha hb => by simp only [map_add, ha, hb])
    refine (ht _).trans ?_
    change (liftedLinEquiv.{w} X).symm
        (LinearMap.mul' ℂ X ((HopfAlgebra.antipode (R := ℂ)).rTensor X (Coalgebra.comul x))) =
      algebraMap ℂ (Lifted.{w} X) (Coalgebra.counit (R := ℂ) x)
    rw [h, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul,
      Algebra.algebraMap_eq_smul_one]; rfl
  mul_antipode_lTensor_comul := by
    refine LinearMap.ext fun ⟨x⟩ => ?_
    have h := DFunLike.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := ℂ) (A := X)) x
    simp only [LinearMap.comp_apply] at h ⊢
    have ht : ∀ t : X ⊗[ℂ] X,
        LinearMap.mul' ℂ (Lifted.{w} X)
          (((liftedLinEquiv.{w} X).symm.toLinearMap.comp
              ((HopfAlgebra.antipode (R := ℂ)).comp (liftedLinEquiv.{w} X).toLinearMap)).lTensor _
            (TensorProduct.map (liftedLinEquiv.{w} X).symm.toLinearMap
              (liftedLinEquiv.{w} X).symm.toLinearMap t)) =
        (liftedLinEquiv.{w} X).symm (LinearMap.mul' ℂ X
          ((HopfAlgebra.antipode (R := ℂ)).lTensor X t)) := fun t => by
      refine TensorProduct.induction_on t (by simp) (fun a b => rfl)
        (fun a b ha hb => by simp only [map_add, ha, hb])
    refine (ht _).trans ?_
    change (liftedLinEquiv.{w} X).symm
        (LinearMap.mul' ℂ X ((HopfAlgebra.antipode (R := ℂ)).lTensor X (Coalgebra.comul x))) =
      algebraMap ℂ (Lifted.{w} X) (Coalgebra.counit (R := ℂ) x)
    rw [h, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul,
      Algebra.algebraMap_eq_smul_one]; rfl

local instance instLiftedStar (X : Type) [Star X] : Star (Lifted.{w} X) where
  star a := ⟨star a.val⟩

local instance instLiftedStarRing (X : Type) [Ring X] [StarRing X] :
    StarRing (Lifted.{w} X) where
  star_involutive a := congrArg Lifted.mk (star_star a.val)
  star_mul a b := congrArg Lifted.mk (star_mul a.val b.val)
  star_add a b := congrArg Lifted.mk (star_add a.val b.val)

local instance instLiftedStarModule (X : Type) [Ring X] [Algebra ℂ X] [StarRing X]
    [StarModule ℂ X] : StarModule ℂ (Lifted.{w} X) where
  star_smul r a := congrArg Lifted.mk (star_smul r a.val)

private lemma lifted_comul.{w} (X : Type) [Ring X] [HopfAlgebra ℂ X] (x : X) :
    Coalgebra.comul (R := ℂ) (⟨x⟩ : Lifted.{w} X) =
      TensorProduct.map (liftedLinEquiv.{w} X).symm.toLinearMap
        (liftedLinEquiv.{w} X).symm.toLinearMap (Coalgebra.comul (R := ℂ) x) := rfl

private lemma lifted_counit.{w} (X : Type) [Ring X] [HopfAlgebra ℂ X] (x : X) :
    Coalgebra.counit (R := ℂ) (⟨x⟩ : Lifted.{w} X) = Coalgebra.counit (R := ℂ) x := rfl

private lemma isHopfStar_lifted.{w} (X : Type) [Ring X] [HopfAlgebra ℂ X] [StarRing X]
    [StarModule ℂ X] (hX : IsHopfStarAlgebra X) : IsHopfStarAlgebra (Lifted.{w} X) where
  comul_star a := by
    let e := (liftedLinEquiv.{w} X).symm.toLinearMap
    change TensorProduct.map e e (Coalgebra.comul (R := ℂ) (star a.val)) =
      TensorProduct.map (starSemilinear _) (starSemilinear _)
        (TensorProduct.map e e (Coalgebra.comul (R := ℂ) a.val))
    rw [hX.comul_star a.val]
    have ht : ∀ t : X ⊗[ℂ] X,
        TensorProduct.map e e (TensorProduct.map (starSemilinear X) (starSemilinear X) t) =
        TensorProduct.map (starSemilinear (Lifted.{w} X)) (starSemilinear (Lifted.{w} X))
          (TensorProduct.map e e t) := fun t => by
      refine TensorProduct.induction_on t (by simp) (fun x y => rfl)
        (fun x y hx hy => by simp [map_add, hx, hy])
    exact ht _
  counit_star a := hX.counit_star a.val

/-- Universe-polymorphic disproof of `OMA.S_mo_509182.main` across all universe pairs `(u, v)`. -/
theorem disproof_all.{u, v} :
    ¬ (∀ (A : Type u) (B : Type v) [Ring A] [HopfAlgebra ℂ A] [StarRing A] [StarModule ℂ A]
        [Ring B] [HopfAlgebra ℂ B] [StarRing B] [StarModule ℂ B],
        IsHopfStarAlgebra A → IsHopfStarAlgebra B →
        (∃ P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ,
          IsDualPairing P ∧ IsNondegenerate P ∧ IsStandardStarPairing P) →
        (∃ Q : A →ₗ[ℂ] B →ₗ[ℂ] ℂ,
          IsDualPairing Q ∧ IsNondegenerate Q ∧ IsAltStarPairing Q)) := by
  intro hmain
  let A : Type u := Lifted.{u} H8Dual
  let B : Type v := Lifted.{v} H8
  let eA : A ≃ₗ[ℂ] H8Dual := liftedLinEquiv.{u} H8Dual
  let eB : B ≃ₗ[ℂ] H8 := liftedLinEquiv.{v} H8
  let P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ :=
    { toFun := fun a => (evPair a.val).comp eB.toLinearMap
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => by
        change (a₁.val + a₂.val).fn b.val = a₁.val.fn b.val + a₂.val.fn b.val; simp
      map_smul' := fun r a => LinearMap.ext fun b => by
        change (r • a.val).fn b.val = r * a.val.fn b.val; simp }
  have hP_dual : IsDualPairing P :=
    { mul_left := fun a₁ a₂ ⟨u⟩ => by
        have ht : ∀ t : H8 ⊗[ℂ] H8,
            LinearMap.mul' ℂ ℂ (TensorProduct.map (P a₁) (P a₂)
              (TensorProduct.map eB.symm.toLinearMap eB.symm.toLinearMap t)) =
            LinearMap.mul' ℂ ℂ (TensorProduct.map (evPair a₁.val) (evPair a₂.val) t) := fun t =>
          TensorProduct.induction_on t (by simp) (fun _ _ => rfl)
            (fun _ _ hx hy => by simp only [map_add, hx, hy])
        rw [lifted_comul.{v} H8 u, ht]
        exact evPair_isDual.mul_left a₁.val a₂.val u
      one_left := fun ⟨u⟩ => by rw [lifted_counit.{v} H8 u]; exact evPair_isDual.one_left u
      mul_right := fun ⟨f⟩ b₁ b₂ => by
        have ht : ∀ t : H8Dual ⊗[ℂ] H8Dual,
            LinearMap.mul' ℂ ℂ (TensorProduct.map (P.flip b₁) (P.flip b₂)
              (TensorProduct.map eA.symm.toLinearMap eA.symm.toLinearMap t)) =
            LinearMap.mul' ℂ ℂ
              (TensorProduct.map (evPair.flip b₁.val) (evPair.flip b₂.val) t) := fun t =>
          TensorProduct.induction_on t (by simp) (fun _ _ => rfl)
            (fun _ _ hx hy => by simp only [map_add, hx, hy])
        rw [lifted_comul.{u} H8Dual f, ht]
        exact evPair_isDual.mul_right f b₁.val b₂.val
      one_right := fun ⟨f⟩ => by rw [lifted_counit.{u} H8Dual f]; exact evPair_isDual.one_right f }
  have hP_nondeg : IsNondegenerate P :=
    ⟨fun a ha => congrArg Lifted.mk (evPair_isNondeg.1 a.val fun b => ha ⟨b⟩),
     fun b hb => congrArg Lifted.mk (evPair_isNondeg.2 b.val fun a => hb ⟨a⟩)⟩
  have hP_std : IsStandardStarPairing P := fun a b => evPair_isStandard a.val b.val
  obtain ⟨Q, hQ_dual, hQ_nondeg, hQ_alt⟩ :=
    hmain A B (isHopfStar_lifted.{u} H8Dual isHopfStar_H8Dual)
      (isHopfStar_lifted.{v} H8 isHopfStar_H8) ⟨P, hP_dual, hP_nondeg, hP_std⟩
  let Q₀ : H8Dual →ₗ[ℂ] H8 →ₗ[ℂ] ℂ :=
    { toFun := fun f => (Q ⟨f⟩).comp eB.symm.toLinearMap
      map_add' := fun a b => by
        change (Q (⟨a⟩ + ⟨b⟩)).comp eB.symm.toLinearMap = _; rw [map_add]; rfl
      map_smul' := fun r a => by
        change (Q (r • ⟨a⟩)).comp eB.symm.toLinearMap = _; rw [map_smul]; rfl }
  have hQ₀_dual : IsDualPairing Q₀ :=
    { mul_left := fun f₁ f₂ u => by
        have ht : ∀ t : H8 ⊗[ℂ] H8,
            LinearMap.mul' ℂ ℂ (TensorProduct.map (Q ⟨f₁⟩) (Q ⟨f₂⟩)
              (TensorProduct.map eB.symm.toLinearMap eB.symm.toLinearMap t)) =
            LinearMap.mul' ℂ ℂ (TensorProduct.map (Q₀ f₁) (Q₀ f₂) t) := fun t =>
          TensorProduct.induction_on t (by simp) (fun _ _ => rfl)
            (fun _ _ hx hy => by simp only [map_add, hx, hy])
        have hm := hQ_dual.mul_left ⟨f₁⟩ ⟨f₂⟩ ⟨u⟩
        rw [lifted_comul.{v} H8 u, ht] at hm
        exact hm
      one_left := fun u => (hQ_dual.one_left ⟨u⟩).trans (lifted_counit.{v} H8 u)
      mul_right := fun f u₁ u₂ => by
        have ht : ∀ t : H8Dual ⊗[ℂ] H8Dual,
            LinearMap.mul' ℂ ℂ (TensorProduct.map (Q.flip ⟨u₁⟩) (Q.flip ⟨u₂⟩)
              (TensorProduct.map eA.symm.toLinearMap eA.symm.toLinearMap t)) =
            LinearMap.mul' ℂ ℂ (TensorProduct.map (Q₀.flip u₁) (Q₀.flip u₂) t) := fun t =>
          TensorProduct.induction_on t (by simp) (fun _ _ => rfl)
            (fun _ _ hx hy => by simp only [map_add, hx, hy])
        have hm := hQ_dual.mul_right ⟨f⟩ ⟨u₁⟩ ⟨u₂⟩
        rw [lifted_comul.{u} H8Dual f, ht] at hm
        exact hm
      one_right := fun f => (hQ_dual.one_right ⟨f⟩).trans (lifted_counit.{u} H8Dual f) }
  have hQ₀_nondeg : IsNondegenerate Q₀ :=
    ⟨fun f hf => congrArg Lifted.val (hQ_nondeg.1 ⟨f⟩ fun b => hf b.val),
     fun u hu => congrArg Lifted.val (hQ_nondeg.2 ⟨u⟩ fun a => hu a.val)⟩
  have hQ₀_alt : IsAltStarPairing Q₀ := fun f u => hQ_alt ⟨f⟩ ⟨u⟩
  exact no_alt_pairing Q₀ hQ₀_dual hQ₀_nondeg hQ₀_alt

end MO509182Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509182.main) :=
  MO509182Disproof.disproof_all
