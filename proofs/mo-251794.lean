import OMAStatements.S_mo_251794
import Mathlib

noncomputable section

namespace OMA.S_mo_251794

private def E : Submodule ℂ (Fin 3 → ℂ) where
  carrier := {u | u 0 + u 1 + u 2 = 0}
  add_mem' {u v} hu hv := by
    change u 0 + u 1 + u 2 = 0 at hu
    change v 0 + v 1 + v 2 = 0 at hv
    change (u 0 + v 0) + (u 1 + v 1) + (u 2 + v 2) = 0
    linear_combination hu + hv
  zero_mem' := by simp
  smul_mem' c {u} hu := by
    change u 0 + u 1 + u 2 = 0 at hu
    change c * u 0 + c * u 1 + c * u 2 = 0
    linear_combination c * hu

private structure AlgA : Type where
  val : (Fin 3 → ℂ) × (Fin 3 → ℂ)

private lemma AlgA.mk_eq {x y : AlgA} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private instance : Zero AlgA := ⟨⟨0⟩⟩
private instance : Add AlgA := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg AlgA := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub AlgA := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul ℂ AlgA := ⟨fun c x => ⟨c • x.val⟩⟩
private instance : Norm AlgA := ⟨fun x => ‖x.val‖⟩
private instance : Mul AlgA :=
  ⟨fun x y => ⟨(0, fun i => (x.val.1 0 / 2) * (y.val.1 i - y.val.1 (i + 1)))⟩⟩

private instance : NormedAddCommGroup AlgA where
  add_assoc x y z := AlgA.mk_eq (add_assoc x.val y.val z.val)
  zero_add x := AlgA.mk_eq (zero_add x.val)
  add_zero x := AlgA.mk_eq (add_zero x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := AlgA.mk_eq (neg_add_cancel x.val)
  add_comm x y := AlgA.mk_eq (add_comm x.val y.val)
  sub_eq_add_neg x y := AlgA.mk_eq (sub_eq_add_neg x.val y.val)
  dist x y := dist x.val y.val
  dist_self x := dist_self x.val
  dist_comm x y := dist_comm x.val y.val
  dist_triangle x y z := dist_triangle x.val y.val z.val
  eq_of_dist_eq_zero h := AlgA.mk_eq (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.val y.val = ‖-x.val + y.val‖
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add]

private instance : NormedSpace ℂ AlgA where
  one_smul x := AlgA.mk_eq (one_smul ℂ x.val)
  mul_smul c₁ c₂ x := AlgA.mk_eq (mul_smul c₁ c₂ x.val)
  smul_zero c := AlgA.mk_eq (smul_zero c)
  smul_add c x y := AlgA.mk_eq (smul_add c x.val y.val)
  add_smul c₁ c₂ x := AlgA.mk_eq (add_smul c₁ c₂ x.val)
  zero_smul x := AlgA.mk_eq (zero_smul ℂ x.val)
  norm_smul_le c x := norm_smul_le c x.val

private def AlgA.iso : AlgA ≃ᵢ ((Fin 3 → ℂ) × (Fin 3 → ℂ)) where
  toFun := AlgA.val
  invFun := AlgA.mk
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ => rfl

private instance : CompleteSpace AlgA :=
  AlgA.iso.completeSpace_iff.mpr inferInstance

private instance : NonUnitalNormedRing AlgA where
  mul_assoc x y z := by
    apply AlgA.mk_eq
    apply Prod.ext
    · rfl
    · funext i
      change (0 / 2 : ℂ) * _ = ((x.val.1 0 / 2) * (0 - 0))
      simp
  left_distrib x y z := by
    apply AlgA.mk_eq
    apply Prod.ext
    · change (0 : Fin 3 → ℂ) = 0 + 0; simp
    · funext i
      change (x.val.1 0 / 2) * ((y.val.1 i + z.val.1 i) - (y.val.1 (i + 1) + z.val.1 (i + 1))) =
        (x.val.1 0 / 2) * (y.val.1 i - y.val.1 (i + 1)) +
          (x.val.1 0 / 2) * (z.val.1 i - z.val.1 (i + 1))
      ring
  right_distrib x y z := by
    apply AlgA.mk_eq
    apply Prod.ext
    · change (0 : Fin 3 → ℂ) = 0 + 0; simp
    · funext i
      change ((x.val.1 0 + y.val.1 0) / 2) * (z.val.1 i - z.val.1 (i + 1)) =
        (x.val.1 0 / 2) * (z.val.1 i - z.val.1 (i + 1)) +
          (y.val.1 0 / 2) * (z.val.1 i - z.val.1 (i + 1))
      ring
  zero_mul x := by
    apply AlgA.mk_eq
    apply Prod.ext
    · rfl
    · funext i
      change (0 / 2 : ℂ) * _ = 0
      simp
  mul_zero x := by
    apply AlgA.mk_eq
    apply Prod.ext
    · rfl
    · funext i
      change (x.val.1 0 / 2) * (0 - 0) = 0
      simp
  dist_eq := NormedAddCommGroup.dist_eq
  norm_mul_le x y := by
    change max ‖(0 : Fin 3 → ℂ)‖ ‖fun i : Fin 3 => (x.val.1 0 / 2) * (y.val.1 i - y.val.1 (i + 1))‖ ≤
      ‖x.val‖ * ‖y.val‖
    rw [norm_zero, max_eq_right (norm_nonneg _), pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro i
    have hx0 : ‖x.val.1 0‖ ≤ ‖x.val‖ := le_trans (norm_le_pi_norm x.val.1 0) (le_max_left _ _)
    have hyi : ‖y.val.1 i‖ ≤ ‖y.val‖ := le_trans (norm_le_pi_norm y.val.1 i) (le_max_left _ _)
    have hyi1 : ‖y.val.1 (i + 1)‖ ≤ ‖y.val‖ := le_trans (norm_le_pi_norm y.val.1 (i + 1)) (le_max_left _ _)
    calc ‖(x.val.1 0 / 2) * (y.val.1 i - y.val.1 (i + 1))‖
        = (‖x.val.1 0‖ / 2) * ‖y.val.1 i - y.val.1 (i + 1)‖ := by
            rw [norm_mul, norm_div, Complex.norm_ofNat]
      _ ≤ (‖x.val‖ / 2) * (‖y.val‖ + ‖y.val‖) := by
            gcongr
            exact le_trans (norm_sub_le _ _) (add_le_add hyi hyi1)
      _ = ‖x.val‖ * ‖y.val‖ := by ring

private instance : IsScalarTower ℂ AlgA AlgA where
  smul_assoc c x y := by
    apply AlgA.mk_eq
    apply Prod.ext
    · change (0 : Fin 3 → ℂ) = c • (0 : Fin 3 → ℂ); simp
    · funext i
      change ((c * x.val.1 0) / 2) * (y.val.1 i - y.val.1 (i + 1)) =
        c * ((x.val.1 0 / 2) * (y.val.1 i - y.val.1 (i + 1)))
      ring

private instance : SMulCommClass ℂ AlgA AlgA where
  smul_comm c x y := by
    apply AlgA.mk_eq
    apply Prod.ext
    · change c • (0 : Fin 3 → ℂ) = 0; simp
    · funext i
      change c * ((x.val.1 0 / 2) * (y.val.1 i - y.val.1 (i + 1))) =
        (x.val.1 0 / 2) * (c * y.val.1 i - c * y.val.1 (i + 1))
      ring

private structure AlgB : Type where
  val : E →L[ℂ] ℂ

private lemma AlgB.mk_eq {x y : AlgB} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private instance : Zero AlgB := ⟨⟨0⟩⟩
private instance : Add AlgB := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg AlgB := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub AlgB := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul ℂ AlgB := ⟨fun c x => ⟨c • x.val⟩⟩
private instance : Norm AlgB := ⟨fun x => ‖x.val‖⟩
private instance : Mul AlgB := ⟨fun _ _ => 0⟩

private instance : NormedAddCommGroup AlgB where
  add_assoc x y z := AlgB.mk_eq (add_assoc x.val y.val z.val)
  zero_add x := AlgB.mk_eq (zero_add x.val)
  add_zero x := AlgB.mk_eq (add_zero x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := AlgB.mk_eq (neg_add_cancel x.val)
  add_comm x y := AlgB.mk_eq (add_comm x.val y.val)
  sub_eq_add_neg x y := AlgB.mk_eq (sub_eq_add_neg x.val y.val)
  dist x y := dist x.val y.val
  dist_self x := dist_self x.val
  dist_comm x y := dist_comm x.val y.val
  dist_triangle x y z := dist_triangle x.val y.val z.val
  eq_of_dist_eq_zero h := AlgB.mk_eq (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.val y.val = ‖-x.val + y.val‖
    exact NormedAddCommGroup.dist_eq x.val y.val

private instance : NormedSpace ℂ AlgB where
  one_smul x := AlgB.mk_eq (one_smul ℂ x.val)
  mul_smul c₁ c₂ x := AlgB.mk_eq (mul_smul c₁ c₂ x.val)
  smul_zero c := AlgB.mk_eq (smul_zero (M := ℂ) (A := E →L[ℂ] ℂ) c)
  smul_add c x y := AlgB.mk_eq (smul_add c x.val y.val)
  add_smul c₁ c₂ x := AlgB.mk_eq (add_smul c₁ c₂ x.val)
  zero_smul x := AlgB.mk_eq (zero_smul ℂ x.val)
  norm_smul_le c x := by
    change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact ContinuousLinearMap.opNorm_smul_le c x.val

private def AlgB.iso : AlgB ≃ᵢ (E →L[ℂ] ℂ) where
  toFun := AlgB.val
  invFun := AlgB.mk
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ => rfl

private instance : CompleteSpace AlgB :=
  AlgB.iso.completeSpace_iff.mpr inferInstance

private instance : NonUnitalNormedRing AlgB where
  mul_assoc _ _ _ := rfl
  left_distrib _ _ _ := (add_zero 0).symm
  right_distrib _ _ _ := (add_zero 0).symm
  zero_mul _ := rfl
  mul_zero _ := rfl
  dist_eq := NormedAddCommGroup.dist_eq
  norm_mul_le x y := by
    change ‖(0 : AlgB)‖ ≤ ‖x‖ * ‖y‖
    rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

private instance : IsScalarTower ℂ AlgB AlgB where
  smul_assoc c _ _ := (smul_zero (M := ℂ) (A := AlgB) c).symm

private instance : SMulCommClass ℂ AlgB AlgB where
  smul_comm c _ _ := smul_zero (M := ℂ) (A := AlgB) c

private def projE : (Fin 3 → ℂ) →ₗ[ℂ] E where
  toFun u := ⟨fun i => u i - (u 0 + u 1 + u 2) / 3, by change _ = 0; ring⟩
  map_add' u v := by
    apply Subtype.ext; funext i
    change (u i + v i) - ((u 0 + v 0) + (u 1 + v 1) + (u 2 + v 2)) / 3 =
      (u i - (u 0 + u 1 + u 2) / 3) + (v i - (v 0 + v 1 + v 2) / 3)
    ring
  map_smul' c u := by
    apply Subtype.ext; funext i
    change c * u i - (c * u 0 + c * u 1 + c * u 2) / 3 = c * (u i - (u 0 + u 1 + u 2) / 3)
    ring

private lemma norm_projE_le (u : Fin 3 → ℂ) : ‖projE u‖ ≤ 2 * ‖u‖ := by
  change ‖(projE u : Fin 3 → ℂ)‖ ≤ 2 * ‖u‖
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h0 : ‖u 0‖ ≤ ‖u‖ := norm_le_pi_norm u 0
  have h1 : ‖u 1‖ ≤ ‖u‖ := norm_le_pi_norm u 1
  have h2 : ‖u 2‖ ≤ ‖u‖ := norm_le_pi_norm u 2
  have hi : ‖u i‖ ≤ ‖u‖ := norm_le_pi_norm u i
  have havg : ‖(u 0 + u 1 + u 2) / 3‖ ≤ ‖u‖ := by
    rw [norm_div, Complex.norm_ofNat]
    have htri : ‖u 0 + u 1 + u 2‖ ≤ 3 * ‖u‖ := by
      calc ‖u 0 + u 1 + u 2‖ ≤ ‖u 0 + u 1‖ + ‖u 2‖ := norm_add_le _ _
        _ ≤ ‖u 0‖ + ‖u 1‖ + ‖u 2‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 3 * ‖u‖ := by linarith
    linarith
  calc ‖u i - (u 0 + u 1 + u 2) / 3‖ ≤ ‖u i‖ + ‖(u 0 + u 1 + u 2) / 3‖ := norm_sub_le _ _
    _ ≤ 2 * ‖u‖ := by linarith

private def traceForm : AlgA →L[ℂ] AlgB →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun x =>
        { toFun := fun y => y.val (projE x.val.2)
          map_add' := fun _ _ => rfl
          map_smul' := fun c y => by
            change (c • (y.val : E →L[ℂ] ℂ)) (projE x.val.2) = c * y.val (projE x.val.2)
            rfl }
      map_add' := fun x₁ x₂ => by ext y; change y.val (projE (x₁.val.2 + x₂.val.2)) = _; simp [map_add]
      map_smul' := fun c x => by ext y; change y.val (projE (c • x.val.2)) = _; simp [map_smul] }
    2
    (fun x y => by
      change ‖y.val (projE x.val.2)‖ ≤ 2 * ‖x‖ * ‖y‖
      calc ‖y.val (projE x.val.2)‖ ≤ ‖y.val‖ * ‖projE x.val.2‖ := y.val.le_opNorm _
        _ ≤ ‖y.val‖ * (2 * ‖x.val.2‖) := by gcongr; exact norm_projE_le _
        _ ≤ ‖y.val‖ * (2 * ‖x.val‖) := by gcongr; exact le_max_right _ _
        _ = 2 * ‖x‖ * ‖y‖ := by change ‖y‖ * (2 * ‖x‖) = 2 * ‖x‖ * ‖y‖; ring)

private def coordDual (i : Fin 3) : AlgB :=
  ⟨LinearMap.mkContinuous
    { toFun := fun u : E => u.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun u => by simpa using norm_le_pi_norm u.1 i)⟩

private lemma norm_coordDual_le (i : Fin 3) : ‖coordDual i‖ ≤ 1 := by
  change ‖(coordDual i).val‖ ≤ 1
  exact LinearMap.mkContinuous_norm_le _ zero_le_one (fun u => by simpa using norm_le_pi_norm u.1 i)

private lemma coordDual_sum : coordDual 0 + coordDual 1 + coordDual 2 = 0 := by
  apply AlgB.mk_eq
  ext u
  exact u.2

private theorem w_disproof :
    ¬ (∀ (A B : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
        [SMulCommClass ℂ A A] [CompleteSpace A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
        [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]
        (a : A) (x : ℕ → A) (y : ℕ → B), IsRep x y →
        projNorm (fun n => a * x n) y = twisted a x y) := by
  intro H
  let a : AlgA := ⟨(![1, 0, 0], 0)⟩
  let x : ℕ → AlgA := fun n =>
    match n with
    | 0 => ⟨(![2, 0, 0], 0)⟩
    | 1 => ⟨(![0, 0, -2], 0)⟩
    | _ => 0
  let y : ℕ → AlgB := fun n =>
    match n with
    | 0 => coordDual 0
    | 1 => coordDual 1
    | _ => 0
  have hrep : IsRep x y := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases hn with ⟨h0, h1⟩
    match n with
    | 0 => exact absurd rfl h0
    | 1 => exact absurd rfl h1
    | _ + 2 => simp [x, y]
  have heq := H AlgA AlgB a x y hrep
  have hax0 : a * x 0 = ⟨(0, ![1, 0, -1])⟩ := by
    apply AlgA.mk_eq; apply Prod.ext
    · rfl
    · funext i; fin_cases i <;>
        (change ((1 : ℂ) / 2) * _ = _; simp [x]; try norm_num)
  have hax1 : a * x 1 = ⟨(0, ![0, 1, -1])⟩ := by
    apply AlgA.mk_eq; apply Prod.ext
    · rfl
    · funext i; fin_cases i <;>
        (change ((1 : ℂ) / 2) * _ = _; simp [x]; try norm_num)
  have hax_ge2 : ∀ n, n ∉ ({0, 1} : Finset ℕ) → a * x n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    match n with
    | 0 => exact absurd rfl hn.1
    | 1 => exact absurd rfl hn.2
    | _ + 2 => simp [x]
  let c' : ℕ → AlgA := fun n =>
    match n with
    | 0 => ⟨(0, ![-1, 1, 1])⟩
    | 1 => ⟨(0, ![1, -1, 1])⟩
    | 2 => ⟨(0, ![1, 1, -1])⟩
    | _ => 0
  let d' : ℕ → AlgB := fun n =>
    match n with
    | 0 => (-(1 / 2 : ℂ)) • coordDual 0
    | 1 => (-(1 / 2 : ℂ)) • coordDual 1
    | 2 => (-(1 / 2 : ℂ)) • coordDual 2
    | _ => 0
  have hrep' : IsRep c' d' := by
    refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun n hn => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    match n with
    | 0 => exact absurd rfl hn.1
    | 1 => exact absurd rfl hn.2.1
    | 2 => exact absurd rfl hn.2.2
    | _ + 3 => simp [c', d']
  have hsame' : SameTensor c' d' (fun n => a * x n) y := by
    intro β
    have hL : ∑' n, β (c' n) (d' n) =
        β (c' 0) (d' 0) + β (c' 1) (d' 1) + β (c' 2) (d' 2) := by
      rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
      · simp [add_assoc]
      · intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        match n with
        | 0 => exact absurd rfl hn.1
        | 1 => exact absurd rfl hn.2.1
        | 2 => exact absurd rfl hn.2.2
        | _ + 3 => simp [c', d']
    have hR : ∑' n, β (a * x n) (y n) = β (a * x 0) (y 0) + β (a * x 1) (y 1) := by
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
      · simp
      · intro n hn; rw [hax_ge2 n hn]; simp
    rw [hL, hR]
    have hcd2 : coordDual 2 = -(coordDual 0 + coordDual 1) :=
      eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact coordDual_sum)
    have h0 : c' 2 - c' 0 = (2 : ℂ) • (a * x 0) := by
      rw [hax0]; apply AlgA.mk_eq; apply Prod.ext
      · change (0 : Fin 3 → ℂ) - 0 = (2 : ℂ) • 0; simp
      · funext i; fin_cases i <;>
          (change _ - _ = (2 : ℂ) * _; simp [c']; try norm_num)
    have h1 : c' 2 - c' 1 = (2 : ℂ) • (a * x 1) := by
      rw [hax1]; apply AlgA.mk_eq; apply Prod.ext
      · change (0 : Fin 3 → ℂ) - 0 = (2 : ℂ) • 0; simp
      · funext i; fin_cases i <;>
          (change _ - _ = (2 : ℂ) * _; simp [c']; try norm_num)
    have hd0 : d' 0 = (-(1 / 2 : ℂ)) • coordDual 0 := rfl
    have hd1 : d' 1 = (-(1 / 2 : ℂ)) • coordDual 1 := rfl
    have hd2 : d' 2 = (1 / 2 : ℂ) • (coordDual 0 + coordDual 1) := by
      change (-(1 / 2 : ℂ)) • coordDual 2 = _
      rw [hcd2, smul_neg, neg_smul, neg_neg]
    have hy0 : y 0 = coordDual 0 := rfl
    have hy1 : y 1 = coordDual 1 := rfl
    rw [hd0, hd1, hd2, hy0, hy1]
    simp only [map_smul, map_add, smul_eq_mul]
    have hb0 : β (c' 2) (coordDual 0) - β (c' 0) (coordDual 0) = 2 * β (a * x 0) (coordDual 0) := by
      have := congrArg (fun u => β u (coordDual 0)) h0
      simpa [map_sub, map_smul, smul_eq_mul] using this
    have hb1 : β (c' 2) (coordDual 1) - β (c' 1) (coordDual 1) = 2 * β (a * x 1) (coordDual 1) := by
      have := congrArg (fun u => β u (coordDual 1)) h1
      simpa [map_sub, map_smul, smul_eq_mul] using this
    linear_combination (1 / 2 : ℂ) * hb0 + (1 / 2 : ℂ) * hb1
  have hnorm_c' : ∀ k ∈ ({0, 1, 2} : Finset ℕ), ‖c' k‖ ≤ 1 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    all_goals
      change max ‖(0 : Fin 3 → ℂ)‖ ‖_‖ ≤ 1
      rw [norm_zero, max_eq_right (norm_nonneg _), pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> simp [c']
  have hnorm_d' : ∀ k ∈ ({0, 1, 2} : Finset ℕ), ‖d' k‖ ≤ 1 / 2 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    all_goals
      change ‖(-(1 / 2 : ℂ)) • coordDual _‖ ≤ 1 / 2
      rw [norm_smul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
      linarith [norm_coordDual_le 0, norm_coordDual_le 1, norm_coordDual_le 2]
  have hproj_le : projNorm (fun n => a * x n) y ≤ 3 / 2 := by
    refine le_trans (csInf_le ⟨0, by rintro r ⟨c, d, -, -, rfl⟩; exact tsum_nonneg fun n => by positivity⟩
      ⟨c', d', hrep', hsame', rfl⟩) ?_
    rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
    · have h0 : ‖c' 0‖ * ‖d' 0‖ ≤ 1 * (1 / 2) :=
        mul_le_mul (hnorm_c' 0 (by simp)) (hnorm_d' 0 (by simp)) (norm_nonneg _) zero_le_one
      have h1 : ‖c' 1‖ * ‖d' 1‖ ≤ 1 * (1 / 2) :=
        mul_le_mul (hnorm_c' 1 (by simp)) (hnorm_d' 1 (by simp)) (norm_nonneg _) zero_le_one
      have h2 : ‖c' 2‖ * ‖d' 2‖ ≤ 1 * (1 / 2) :=
        mul_le_mul (hnorm_c' 2 (by simp)) (hnorm_d' 2 (by simp)) (norm_nonneg _) zero_le_one
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      linarith
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      match n with
      | 0 => exact absurd rfl hn.1
      | 1 => exact absurd rfl hn.2.1
      | 2 => exact absurd rfl hn.2.2
      | _ + 3 => simp [c', d']
  have htw_ge : 2 ≤ twisted a x y := by
    refine le_csInf ⟨∑' n, ‖a * x n‖ * ‖y n‖, x, y, hrep, fun _ => rfl, rfl⟩ ?_
    rintro r ⟨c, d, hcd_rep, hcd_same, rfl⟩
    let βa : AlgA →L[ℂ] AlgB →L[ℂ] ℂ :=
      traceForm.comp
        (LinearMap.mkContinuous
          ({ toFun := fun u => a * u
             map_add' := mul_add a
             map_smul' := fun s u => mul_smul_comm s a u } : AlgA →ₗ[ℂ] AlgA)
          ‖a‖ (fun u => norm_mul_le a u))
    have htsum_eq : ∑' n, traceForm (a * c n) (d n) = ∑' n, traceForm (a * x n) (y n) :=
      hcd_same βa
    have hval_xy : ∑' n, traceForm (a * x n) (y n) = 2 := by
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
      · simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
          Finset.sum_singleton, hax0, hax1]
        have ht0 : traceForm ⟨(0, ![1, 0, -1])⟩ (y 0) = 1 := by
          change ((1 : ℂ) - (1 + 0 + (-1)) / 3) = 1; norm_num
        have ht1 : traceForm ⟨(0, ![0, 1, -1])⟩ (y 1) = 1 := by
          change ((1 : ℂ) - (0 + 1 + (-1)) / 3) = 1; norm_num
        rw [ht0, ht1]
        norm_num
      · intro n hn; rw [hax_ge2 n hn]; simp
    have hbound_term : ∀ n, ‖traceForm (a * c n) (d n)‖ ≤ ‖a * c n‖ * ‖d n‖ := by
      intro n
      have hmemE : (a * c n).val.2 ∈ E := by
        change ((a.val.1 0 / 2) * ((c n).val.1 0 - (c n).val.1 1)) +
          ((a.val.1 0 / 2) * ((c n).val.1 1 - (c n).val.1 2)) +
          ((a.val.1 0 / 2) * ((c n).val.1 2 - (c n).val.1 0)) = 0
        ring
      have hproj_id : projE (a * c n).val.2 = ⟨(a * c n).val.2, hmemE⟩ := by
        apply Subtype.ext
        funext i
        change (a * c n).val.2 i - ((a * c n).val.2 0 + (a * c n).val.2 1 + (a * c n).val.2 2) / 3 =
          (a * c n).val.2 i
        have hsum0 : (a * c n).val.2 0 + (a * c n).val.2 1 + (a * c n).val.2 2 = 0 := hmemE
        rw [hsum0, zero_div, sub_zero]
      change ‖(d n).val (projE (a * c n).val.2)‖ ≤ ‖a * c n‖ * ‖d n‖
      rw [hproj_id]
      calc ‖(d n).val ⟨(a * c n).val.2, hmemE⟩‖
          ≤ ‖(d n).val‖ * ‖(⟨(a * c n).val.2, hmemE⟩ : E)‖ := (d n).val.le_opNorm _
        _ ≤ ‖d n‖ * ‖a * c n‖ :=
            mul_le_mul_of_nonneg_left (le_max_right ‖(a * c n).val.1‖ ‖(a * c n).val.2‖)
              (norm_nonneg (d n))
        _ = ‖a * c n‖ * ‖d n‖ := mul_comm _ _
    have hs_ac : Summable (fun n => ‖a * c n‖ * ‖d n‖) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        (hcd_rep.mul_left ‖a‖)
      calc ‖a * c n‖ * ‖d n‖ ≤ (‖a‖ * ‖c n‖) * ‖d n‖ := by gcongr; exact norm_mul_le a (c n)
        _ = ‖a‖ * (‖c n‖ * ‖d n‖) := mul_assoc _ _ _
    have hs_norm : Summable (fun n => ‖traceForm (a * c n) (d n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound_term hs_ac
    calc (2 : ℝ) = ‖(2 : ℂ)‖ := by simp
      _ = ‖∑' n, traceForm (a * c n) (d n)‖ := by rw [htsum_eq, hval_xy]
      _ ≤ ∑' n, ‖traceForm (a * c n) (d n)‖ := norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' n, ‖a * c n‖ * ‖d n‖ := hs_norm.tsum_le_tsum hbound_term hs_ac
  linarith

end OMA.S_mo_251794

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251794.main) := OMA.S_mo_251794.w_disproof
