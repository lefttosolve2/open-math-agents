import OMAStatements.S_mo_323949
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic


/-
Crux. For every G K : Type, [Group G], [Fintype G], [DecidableEq G], [Field K],
k : ℕ, C : Fin k → Finset G, and z : G, the coefficient of z in
(List.ofFn (fun i => classSum K (C i))).prod equals
((Finset.univ.filter (fun t : Fin k → G =>
  (∀ i : Fin k, t i ∈ C i) ∧ (List.ofFn t).prod = z)).card : K).
The induction preserves the full group algebra expansion for every choice of C.
-/

open scoped BigOperators
open OMA.S_mo_323949

section

variable {G K : Type} [Group G] [Fintype G] [DecidableEq G] [Field K]

private theorem class_product_expansion (k : ℕ) (C : Fin k → Finset G) :
    (List.ofFn (fun i => classSum K (C i))).prod =
      ∑ t : Fin k → G, if ∀ i, t i ∈ C i then
        MonoidAlgebra.single (List.ofFn t).prod (1 : K) else 0 := by
  induction k with
  | zero =>
    simp [Fintype.sum_unique, MonoidAlgebra.one_def]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => C i.succ), classSum, Finset.sum_mul]
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => G)) _
      (fun t => if ∀ i, t i ∈ C i then MonoidAlgebra.single (List.ofFn t).prod (1 : K) else 0)
      (fun _ => rfl), Fintype.sum_prod_type]
    have hf : Finset.univ.filter (fun a : G => a ∈ C 0) = C 0 := by ext; simp
    nth_rw 1 [← hf]
    rw [Finset.sum_filter]
    apply Fintype.sum_congr
    intro a
    by_cases ha : a ∈ C 0
    · rw [if_pos ha, Finset.mul_sum]
      apply Fintype.sum_congr
      intro t
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ, ha, true_and, List.ofFn_succ, List.prod_cons]
      split <;> simp [MonoidAlgebra.single_mul_single, *]
    · simp [Fin.consEquiv, Fin.forall_fin_succ, ha]

private theorem class_product_coeff (k : ℕ) (C : Fin k → Finset G) (z : G) :
    ((List.ofFn (fun i => classSum K (C i))).prod).coeff z =
      ((Finset.univ.filter fun t : Fin k → G =>
        (∀ i, t i ∈ C i) ∧ (List.ofFn t).prod = z).card : K) := by
  rw [class_product_expansion, MonoidAlgebra.coeff_sum, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter]
  rw [Finsupp.finset_sum_apply]
  apply Fintype.sum_congr
  intro t
  by_cases ht : ∀ i, t i ∈ C i <;>
    simp [ht, MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]

private theorem mem_conj (a b : G) : a * b * a⁻¹ ∈ conjClass b :=
  Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩

private theorem mem_conj_self (b : G) : b ∈ conjClass b := by
  simpa using mem_conj 1 b

private theorem conjClass_eq_of_mem {a b : G} (h : a ∈ conjClass b) :
    conjClass a = conjClass b := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
  ext x
  constructor
  · intro hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    convert mem_conj (s * t) b using 1 <;> group
  · intro hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    convert mem_conj (s * t⁻¹) (t * b * t⁻¹) using 1 <;> group

private theorem inv_mem_conj {a b : G} (h : a ∈ conjClass b) : a⁻¹ ∈ conjClass b⁻¹ := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
  convert mem_conj t b⁻¹ using 1 <;> group

private theorem conj_card_inv (g : G) : (conjClass g⁻¹).card = (conjClass g).card := by
  have h : (conjClass g⁻¹).map (Equiv.inv G).toEmbedding = conjClass g := by
    ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.inv_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using inv_mem_conj ha
    · intro hx
      exact ⟨x⁻¹, inv_mem_conj hx, inv_inv x⟩
  rw [← h, Finset.card_map]

private theorem conj_card_ne [CharZero K] (g : G) : ((conjClass g).card : K) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨g, mem_conj_self g⟩)

private theorem coeff_classSum (C : Finset G) (z : G) :
    (classSum K C).coeff z = if z ∈ C then 1 else 0 := by
  simp [classSum, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

private theorem coeff_single_mul (a z : G) (x : MonoidAlgebra K G) :
    (MonoidAlgebra.single a (1 : K) * x).coeff z = x.coeff (a⁻¹ * z) := by
  rw [MonoidAlgebra.mul_apply_left]
  simp [Finsupp.sum_single_index]

private theorem coeff_mul_single (a z : G) (x : MonoidAlgebra K G) :
    (x * MonoidAlgebra.single a (1 : K)).coeff z = x.coeff (z * a⁻¹) := by
  rw [MonoidAlgebra.mul_apply_right]
  simp [Finsupp.sum_single_index]

private theorem central_conj_coeff (x : MonoidAlgebra K G)
    (hx : ∀ y, x * y = y * x) (a b : G) :
    x.coeff (a * b * a⁻¹) = x.coeff b := by
  have h := congrArg (fun y : MonoidAlgebra K G => y.coeff (a * b))
    (hx (MonoidAlgebra.single a 1))
  simpa only [coeff_mul_single, coeff_single_mul, inv_mul_cancel_left] using h

private theorem central_of_conj_coeff (x : MonoidAlgebra K G)
    (hx : ∀ a b : G, x.coeff (a * b * a⁻¹) = x.coeff b) (y : MonoidAlgebra K G) :
    x * y = y * x := by
  induction y using MonoidAlgebra.induction_on with
  | of a =>
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro z
    rw [MonoidAlgebra.of_apply, coeff_mul_single, coeff_single_mul]
    simpa only [mul_inv_cancel_left] using hx a (a⁻¹ * z)
  | add y z hy hz => rw [mul_add, add_mul, hy, hz]
  | smul r y hy => rw [mul_smul_comm, smul_mul_assoc, hy]

private theorem class_central (g : G) (x : MonoidAlgebra K G) :
    classSum K (conjClass g) * x = x * classSum K (conjClass g) := by
  apply central_of_conj_coeff
  intro a b
  rw [coeff_classSum, coeff_classSum]
  have mem_iff (x : G) : x ∈ conjClass g ↔ conjClass x = conjClass g :=
    ⟨conjClass_eq_of_mem, fun h => h ▸ mem_conj_self x⟩
  simp only [mem_iff, conjClass_eq_of_mem (mem_conj a b)]

private theorem mul_class_coeff_one (x : MonoidAlgebra K G) (C : Finset G) :
    (x * classSum K C).coeff 1 = ∑ a ∈ C, x.coeff a⁻¹ := by
  simp only [classSum, Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
    coeff_mul_single, one_mul]

private theorem class_mul_coeff_one (x : MonoidAlgebra K G) (C : Finset G) :
    (classSum K C * x).coeff 1 = ∑ a ∈ C, x.coeff a⁻¹ := by
  simp only [classSum, Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
    coeff_single_mul, mul_one]

private theorem class_prod_count (k : ℕ) (C : Fin k → Finset G) :
    ((List.ofFn (fun i => classSum K (C i))).prod).coeff 1 =
      (frobeniusCount C : K) :=
  class_product_coeff k C 1

private theorem triple_count (a b z : G) :
    (classSum K (conjClass a) * classSum K (conjClass b)).coeff z *
        ((conjClass z).card : K) =
      (frobeniusCount ![conjClass a, conjClass b, conjClass z⁻¹] : K) := by
  let x := classSum K (conjClass a) * classSum K (conjClass b)
  have hx (y : MonoidAlgebra K G) : x * y = y * x := by
    dsimp only [x]
    rw [mul_assoc, class_central b y, ← mul_assoc, class_central a y, mul_assoc]
  change x.coeff z * _ = _
  have h := class_prod_count (K := K) 3 ![conjClass a, conjClass b, conjClass z⁻¹]
  change (classSum K (conjClass a) *
    (classSum K (conjClass b) * (classSum K (conjClass z⁻¹) * 1))).coeff 1 = _ at h
  rw [mul_one, ← mul_assoc] at h
  rw [← h, mul_class_coeff_one]
  calc
    _ = ((conjClass z⁻¹).card : K) * x.coeff z := by rw [conj_card_inv, mul_comm]
    _ = _ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      change (∑ _g ∈ conjClass z⁻¹, x.coeff z) = ∑ g ∈ conjClass z⁻¹, x.coeff g⁻¹
      apply Finset.sum_congr rfl
      intro g hg
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (inv_mem_conj hg)
      rw [inv_inv] at ht
      rw [← ht, central_conj_coeff x hx]

private theorem eigen_coeff [CharZero K] (x : MonoidAlgebra K G) (g : G) (w : K)
    (hx : ∀ y, x * y = y * x) (hw : classSum K (conjClass g) * x = w • x) :
    x.coeff g⁻¹ = x.coeff 1 * w / ((conjClass g).card : K) := by
  apply (eq_div_iff (conj_card_ne (K := K) g)).2
  have h := congrArg (fun y : MonoidAlgebra K G => y.coeff 1) hw
  change (classSum K (conjClass g) * x).coeff 1 = (w • x).coeff 1 at h
  rw [class_mul_coeff_one] at h
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h
  have hc : ∑ a ∈ conjClass g, x.coeff a⁻¹ = ∑ _a ∈ conjClass g, x.coeff g⁻¹ := by
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (inv_mem_conj ha)
    rw [← ht, central_conj_coeff x hx]
  rw [hc, Finset.sum_const, nsmul_eq_mul] at h
  simpa only [mul_comm] using h

private theorem eigen_orthog [CharZero K] (x : MonoidAlgebra K G) (w : G → K)
    (hx : x.coeff 1 ≠ 0) (hm : x * x = x)
    (hc : ∀ g, x.coeff g⁻¹ = x.coeff 1 * w g / ((conjClass g).card : K)) :
    x.coeff 1 * (∑ g : G, w g⁻¹ * w g / (((conjClass g).card : K) ^ 2)) = 1 := by
  have h := congrArg (fun y : MonoidAlgebra K G => y.coeff 1) hm
  change (x * x).coeff 1 = x.coeff 1 at h
  rw [MonoidAlgebra.mul_apply_left, Finsupp.sum_fintype] at h
  · apply mul_left_cancel₀ hx
    rw [mul_one]
    conv_rhs => rw [← h]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Fintype.sum_congr
    intro g
    have hg := hc g⁻¹
    rw [inv_inv, conj_card_inv] at hg
    rw [mul_one, hg, hc g, pow_two]
    ring
  · intro g
    simp

private theorem class_prod_eigen (x : MonoidAlgebra K G) (w : G → K)
    (hw : ∀ g, classSum K (conjClass g) * x = w g • x)
    (k : ℕ) (rep : Fin k → G) :
    (List.ofFn (fun r => classSum K (conjClass (rep r)))).prod * x =
      (∏ r : Fin k, w (rep r)) • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, ih, Fin.prod_univ_succ,
      mul_smul_comm, hw, smul_smul, mul_comm (w (rep 0))]

private theorem degree_factor [CharZero K] (c d : K) (hd : d ≠ 0)
    (hs : d ^ 2 = (Fintype.card G : K) * c) (k : ℕ) (rep : Fin k → G) (w : G → K) :
    c * (∏ r : Fin k, w (rep r)) =
      ((∏ r : Fin k, ((conjClass (rep r)).card : K)) / (Fintype.card G : K)) *
        (d ^ (2 - (k : ℤ)) *
          ∏ r : Fin k, (d * w (rep r) / ((conjClass (rep r)).card : K))) := by
  have hG : (Fintype.card G : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hC : (∏ r : Fin k, ((conjClass (rep r)).card : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r _ => conj_card_ne (rep r))
  rw [zpow_sub₀ hd, zpow_natCast, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
    Finset.prod_div_distrib, Finset.prod_mul_distrib, Fin.prod_const, hs]
  field_simp
  <;> ring

private theorem spectral_count [CharZero K] {ι : Type} [Fintype ι]
    (e : ι → MonoidAlgebra K G) (w : ι → G → K) (d : ι → K)
    (he : ∑ i, e i = 1) (hw : ∀ i g, classSum K (conjClass g) * e i = w i g • e i)
    (hd : ∀ i, d i ≠ 0) (hs : ∀ i, d i ^ 2 = (Fintype.card G : K) * (e i).coeff 1)
    (k : ℕ) (rep : Fin k → G) :
    (frobeniusCount (fun r => conjClass (rep r)) : K) =
      ((∏ r : Fin k, ((conjClass (rep r)).card : K)) / (Fintype.card G : K)) *
        ∑ i : ι, (d i) ^ (2 - (k : ℤ)) *
          ∏ r : Fin k, (d i * w i (rep r) / ((conjClass (rep r)).card : K)) := by
  let x := (List.ofFn (fun r => classSum K (conjClass (rep r)))).prod
  rw [← class_prod_count]
  change x.coeff 1 = _
  have hx : x = ∑ i, (∏ r : Fin k, w i (rep r)) • e i := by
    calc
      x = x * ∑ i, e i := by rw [he, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Fintype.sum_congr
        intro i
        exact class_prod_eigen (e i) (w i) (hw i) k rep
  rw [hx, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Finset.mul_sum]
  apply Fintype.sum_congr
  intro i
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [mul_comm (∏ r : Fin k, w i (rep r))]
  exact degree_factor _ _ (hd i) (hs i) k rep (w i)

end

private abbrev S3 := Equiv.Perm (Fin 3)
private abbrev A3 := MonoidAlgebra ℚ S3

private def s : S3 := Equiv.swap 0 1
private def t : S3 := Equiv.swap 0 2
private def u : S3 := Equiv.swap 1 2
private def r : S3 := s * u

private def smallClass : Fin 3 → Finset S3 := ![{1}, {s, t, u}, {r, r⁻¹}]

private theorem smallClass_eq (j : Fin 3) : conjClass (s3ClassReps j) = smallClass j := by
  revert j
  decide

private theorem s3_cover (g : S3) : ∃ j : Fin 3, g ∈ conjClass (s3ClassReps j) := by
  revert g
  decide

private theorem smallClass_cards (j : Fin 3) : (smallClass j).card = (![1, 3, 2] : Fin 3 → ℕ) j := by
  revert j
  decide

private theorem smallClass_one : smallClass 1 = {s, t, u} := rfl
private theorem smallClass_two : smallClass 2 = {r, r⁻¹} := rfl

private noncomputable def B : A3 := classSum ℚ (conjClass (s3ClassReps 1))
private noncomputable def C : A3 := classSum ℚ (conjClass (s3ClassReps 2))

private theorem s3_class_zero : classSum ℚ (conjClass (s3ClassReps 0)) = (1 : A3) := by
  rw [smallClass_eq]
  change classSum ℚ ({1} : Finset S3) = _
  simp [classSum, MonoidAlgebra.one_def]

private theorem s3_ext {x y : A3} (hx : ∀ z, x * z = z * x) (hy : ∀ z, y * z = z * y)
    (h : ∀ j : Fin 3, x.coeff (s3ClassReps j) = y.coeff (s3ClassReps j)) : x = y := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  obtain ⟨j, hj⟩ := s3_cover g
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
  rw [central_conj_coeff x hx, central_conj_coeff y hy, h]

private theorem prod_central {x y : A3} (hx : ∀ z, x * z = z * x)
    (hy : ∀ z, y * z = z * y) (z : A3) : (x * y) * z = z * (x * y) := by
  rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

private theorem coeff_class_mul (D : Finset S3) (x : A3) (z : S3) :
    (classSum ℚ D * x).coeff z = ∑ a ∈ D, x.coeff (a⁻¹ * z) := by
  simp only [classSum, Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
    coeff_single_mul]

private theorem B_central (z : A3) : B * z = z * B := class_central _ _
private theorem C_central (z : A3) : C * z = z * C := class_central _ _

private theorem BB : B * B = (3 : ℚ) • (1 : A3) + (3 : ℚ) • C := by
  apply s3_ext (prod_central B_central B_central)
  · intro z
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, C_central z]
  intro j
  fin_cases j <;>
    simp only [B, C, smallClass_eq, smallClass_one, smallClass_two] <;>
    simp only [s3ClassReps,
      coeff_class_mul, coeff_classSum, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] <;>
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, if_pos, if_neg] <;>
    norm_num

private theorem BC : B * C = (2 : ℚ) • B := by
  apply s3_ext (prod_central B_central C_central)
  · intro z
    simp only [smul_mul_assoc, mul_smul_comm, B_central z]
  intro j
  fin_cases j <;>
    simp only [B, C, smallClass_eq, smallClass_one, smallClass_two] <;>
    simp only [s3ClassReps,
      coeff_class_mul, coeff_classSum,
      MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] <;>
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, if_pos, if_neg] <;>
    norm_num

private theorem CC : C * C = (2 : ℚ) • (1 : A3) + C := by
  apply s3_ext (prod_central C_central C_central)
  · intro z
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, C_central z]
  intro j
  fin_cases j <;>
    simp only [B, C, smallClass_eq, smallClass_one, smallClass_two] <;>
    simp only [s3ClassReps,
      coeff_class_mul, coeff_classSum, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] <;>
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, if_pos, if_neg] <;>
    norm_num

private noncomputable def comb (a b c : ℚ) : A3 := a • (1 : A3) + b • B + c • C

private theorem comb_congr {a b c x y z : ℚ} (ha : a = x) (hb : b = y) (hc : c = z) :
    comb a b c = comb x y z := by rw [ha, hb, hc]

private theorem comb_mul (a b c x y z : ℚ) :
    comb a b c * comb x y z =
      comb (a*x + 3*b*y + 2*c*z) (a*y + b*x + 2*b*z + 2*c*y)
        (a*z + c*x + 3*b*y + c*z) := by
  have CB : C * B = (2 : ℚ) • B := (C_central B).trans BC
  simp only [comb, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    BB, BC, CB, CC]
  module

private theorem comb_smul (q a b c : ℚ) :
    q • comb a b c = comb (q*a) (q*b) (q*c) := by
  simp [comb, smul_add, smul_smul]

private theorem comb_neg (a b c : ℚ) :
    -comb a b c = comb (-a) (-b) (-c) := by
  simpa using comb_smul (-1) a b c

private theorem comb_add (a b c x y z : ℚ) :
    comb a b c + comb x y z = comb (a+x) (b+y) (c+z) := by
  simp only [comb]
  module

private theorem comb_central (a b c : ℚ) (z : A3) :
    comb a b c * z = z * comb a b c := by
  simp only [comb, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    B_central z, C_central z]

private theorem B_coeff_one : B.coeff 1 = 0 := by
  rw [B, smallClass_eq, smallClass_one, coeff_classSum]
  decide

private theorem C_coeff_one : C.coeff 1 = 0 := by
  rw [C, smallClass_eq, smallClass_two, coeff_classSum]
  decide

private theorem comb_coeff_one (a b c : ℚ) : (comb a b c).coeff 1 = a := by
  simp [comb, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, smul_eq_mul,
    B_coeff_one, C_coeff_one, MonoidAlgebra.one_def]

private noncomputable def s3Classes : Fin 3 → A3
  | 0 => comb 1 0 0
  | 1 => comb 0 1 0
  | 2 => comb 0 0 1

private theorem s3Classes_eq (j : Fin 3) :
    classSum ℚ (conjClass (s3ClassReps j)) = s3Classes j := by
  fin_cases j <;> simp [s3Classes, comb, B, C, s3_class_zero]

private noncomputable def s3e : Fin 3 → A3
  | 0 => comb (1/6) (1/6) (1/6)
  | 1 => comb (2/3) 0 (-1/3)
  | 2 => comb (1/6) (-1/6) (1/6)

private def s3eig : Fin 3 → Fin 3 → ℚ :=
  ![![1, 3, 2], ![1, 0, -1], ![1, -3, 2]]

private def s3index (g : S3) : Fin 3 :=
  if g ∈ smallClass 0 then 0 else if g ∈ smallClass 1 then 1 else 2

private theorem s3index_class (g : S3) :
    conjClass g = conjClass (s3ClassReps (s3index g)) := by
  revert g
  decide

private theorem s3index_rep (j : Fin 3) : s3index (s3ClassReps j) = j := by
  revert j
  decide

private def s3w (i : Fin 3) (g : S3) : ℚ := s3eig i (s3index g)

private theorem s3e_central (i : Fin 3) (x : A3) : s3e i * x = x * s3e i := by
  fin_cases i <;> exact comb_central _ _ _ x

private theorem s3e_orthog (i j : Fin 3) : s3e i * s3e j = if i = j then s3e i else 0 := by
  have hz : (0 : A3) = comb 0 0 0 := by simp [comb]
  fin_cases i <;> fin_cases j <;> simp only [s3e]
  all_goals
    rw [comb_mul]
    simp (disch := decide) only [if_pos, if_neg]
    try rw [hz]
    apply comb_congr <;> norm_num

private theorem s3e_sum : (∑ i : Fin 3, s3e i) = 1 := by
  have h : (1 : A3) = comb 1 0 0 := by simp [comb]
  conv_rhs => rw [h]
  rw [Fin.sum_univ_three]
  simp only [s3e]
  rw [comb_add, comb_add]
  apply comb_congr <;> norm_num

private theorem s3e_degree (i : Fin 3) :
    ((![1, 2, 1] : Fin 3 → ℚ) i) ^ 2 = (Fintype.card S3 : ℚ) * (s3e i).coeff 1 := by
  rw [Fintype.card_perm, Fintype.card_fin, show Nat.factorial 3 = 6 by decide]
  fin_cases i <;> norm_num [s3e, comb_coeff_one, Matrix.cons_val_two]

private theorem s3e_eigen (i : Fin 3) (g : S3) :
    classSum ℚ (conjClass g) * s3e i = s3w i g • s3e i := by
  rw [s3index_class g, s3Classes_eq, s3w]
  generalize s3index g = j
  have hz : (0 : A3) = comb 0 0 0 := by simp [comb]
  fin_cases i <;> fin_cases j <;> simp [s3Classes, s3e, s3eig]
  all_goals
    rw [comb_mul]
    try simp only [comb_smul, comb_neg]
    try rw [hz]
    apply comb_congr <;> norm_num

private def charTable : Fin 3 → Fin 3 → ℚ :=
  ![![1, 1, 1], ![2, 0, -1], ![1, -1, 1]]

private noncomputable def exponent (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private noncomputable def powers (a b c : ℕ) : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c

private noncomputable def alternant (a b c : ℕ) : MvPolynomial (Fin 3) ℚ :=
  powers a b c - powers a c b - powers b a c + powers b c a + powers c a b - powers c b a

private theorem coeff_powers (a b c : ℕ) (d : Fin 3 →₀ ℕ) :
    (powers a b c).coeff d = if exponent a b c = d then 1 else 0 := by
  simp [powers, exponent, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    MvPolynomial.coeff_monomial, eq_comm]

private theorem expand111 :
    vandermonde3 * ([1, 1, 1].map powerSum3).prod =
      alternant 5 1 0 + (alternant 4 2 0 + alternant 4 2 0) + alternant 3 2 1 := by
  simp only [vandermonde3, powerSum3, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, alternant, powers]
  ring

private theorem expand21 :
    vandermonde3 * ([2, 1].map powerSum3).prod = alternant 5 1 0 - alternant 3 2 1 := by
  simp only [vandermonde3, powerSum3, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, alternant, powers]
  ring

private theorem expand3 :
    vandermonde3 * ([3].map powerSum3).prod =
      alternant 5 1 0 - alternant 4 2 0 + alternant 3 2 1 := by
  simp only [vandermonde3, powerSum3, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, alternant, powers]
  ring

private theorem exponent_eq {a b c x y z : ℕ} :
    exponent a b c = exponent x y z ↔ a = x ∧ b = y ∧ c = z := by
  simp [exponent, Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.add_apply, Finsupp.single_apply]

private theorem poly_table (i j : Fin 3) :
    frobeniusPolyChar3 (s3Partitions i) (s3CycleTypes j) = charTable i j := by
  change
    (vandermonde3 * ((s3CycleTypes j).map powerSum3).prod).coeff
        (exponent (s3Partitions i 0 + 2) (s3Partitions i 1 + 1) (s3Partitions i 2)) =
      charTable i j
  fin_cases i <;> fin_cases j <;>
    simp only [s3Partitions, s3CycleTypes, charTable, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, expand111, expand21, expand3,
      alternant, MvPolynomial.coeff_add, MvPolynomial.coeff_sub, coeff_powers, exponent_eq] <;>
    norm_num


private theorem s3e_character (i j : Fin 3) :
    ((![1, 2, 1] : Fin 3 → ℚ) i) * s3w i (s3ClassReps j) /
        ((conjClass (s3ClassReps j)).card : ℚ) =
      frobeniusPolyChar3 (s3Partitions i) (s3CycleTypes j) := by
  rw [poly_table, s3w, s3index_rep, smallClass_eq, smallClass_cards]
  fin_cases i <;> fin_cases j <;> norm_num [s3eig, charTable, Matrix.cons_val_two]

theorem OMA.solution : type_of% @OMA.S_mo_323949.main := by
  constructor
  · intro G _ _ _ K _ _
    refine ⟨class_central, triple_count, ?_⟩
    intro ι _ _ e ω hec hei hes hen hew
    have hc i g := eigen_coeff (e i) g (ω i g) (hec i) (hew i g)
    refine ⟨hc, ?_, ?_⟩
    · intro i
      exact eigen_orthog (e i) (ω i) (hen i) (by simpa using hei i i) (hc i)
    · intro d hd hs k rep
      exact spectral_count e ω d hes hew hd hs k rep
  · exact ⟨s3e, s3w, s3e_central, s3e_orthog, s3e_sum, s3e_degree, s3e_eigen, s3e_character⟩
