import OMAStatements.S_mo_251794

-- Problem: MathOverflow 251794 — Question about norm of projective tensor product
-- Upstream: statements/mo-251794.lean (declaration OMA.S_mo_251794.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

noncomputable section

namespace MO251794Proof

abbrev Y := Fin 3 → ℂ

def sumZero : Submodule ℂ Y where
  carrier := {y | y 0 + y 1 + y 2 = 0}
  add_mem' {a b} ha hb := by
    change a 0 + a 1 + a 2 = 0 at ha
    change b 0 + b 1 + b 2 = 0 at hb
    change (a 0 + b 0) + (a 1 + b 1) + (a 2 + b 2) = 0
    linear_combination ha + hb
  zero_mem' := by change (0 : ℂ) + 0 + 0 = 0; ring
  smul_mem' c {a} ha := by
    change a 0 + a 1 + a 2 = 0 at ha
    change c * a 0 + c * a 1 + c * a 2 = 0
    linear_combination c * ha

abbrev I := sumZero

instance : CompleteSpace I := FiniteDimensional.complete ℂ I

/-- `B` is an opaque alias of `I →L[ℂ] ℂ` equipped with zero multiplication. -/
def B : Type := I →L[ℂ] ℂ

def toDual (f : B) : I →L[ℂ] ℂ := f
def ofDual (f : I →L[ℂ] ℂ) : B := f

local instance instRingB : NonUnitalNormedRing B :=
  { (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup (I →L[ℂ] ℂ)) with
    mul := fun _ _ => (0 : I →L[ℂ] ℂ)
    left_distrib := fun _ _ _ => (add_zero (0 : I →L[ℂ] ℂ)).symm
    right_distrib := fun _ _ _ => (add_zero (0 : I →L[ℂ] ℂ)).symm
    zero_mul := fun _ => rfl
    mul_zero := fun _ => rfl
    mul_assoc := fun _ _ _ => rfl
    norm_mul_le := fun x y => by
      change ‖(0 : I →L[ℂ] ℂ)‖ ≤ ‖toDual x‖ * ‖toDual y‖
      rw [ContinuousLinearMap.opNorm_zero]
      exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _) }

local instance instNSB : NormedSpace ℂ B :=
  { (ContinuousLinearMap.toNormedSpace : NormedSpace ℂ (I →L[ℂ] ℂ)) with }

local instance instCompB : CompleteSpace B :=
  (inferInstance : CompleteSpace (I →L[ℂ] ℂ))

local instance instTowerB : IsScalarTower ℂ B B := ⟨fun _ _ _ => (smul_zero _).symm⟩
local instance instCommB : SMulCommClass ℂ B B := ⟨fun _ _ _ => smul_zero _⟩

/-- `A = ℂ × I × Y` with `(λ₁, u₁, w₁) * (λ₂, u₂, w₂) = (0, 0, λ₁ • u₂)`. -/
def A : Type := ℂ × I × Y

def toProd (p : A) : ℂ × I × Y := p
def ofProd (p : ℂ × I × Y) : A := p

local instance instRingA : NonUnitalNormedRing A :=
  { (inferInstance : NormedAddCommGroup (ℂ × I × Y)) with
    mul := fun (p q : ℂ × I × Y) => (0, 0, p.1 • (q.2.1 : Y))
    left_distrib := fun (p q r : ℂ × I × Y) => by
      show (0, 0, p.1 • ((q.2.1 : Y) + (r.2.1 : Y))) =
        (0 + 0, 0 + 0, p.1 • (q.2.1 : Y) + p.1 • (r.2.1 : Y))
      simp [smul_add]
    right_distrib := fun (p q r : ℂ × I × Y) => by
      show (0, 0, (p.1 + q.1) • (r.2.1 : Y)) =
        (0 + 0, 0 + 0, p.1 • (r.2.1 : Y) + q.1 • (r.2.1 : Y))
      simp [add_smul]
    zero_mul := fun (q : ℂ × I × Y) => by show (0, 0, (0 : ℂ) • (q.2.1 : Y)) = (0, 0, 0); simp
    mul_zero := fun (p : ℂ × I × Y) => by show (0, 0, p.1 • (0 : Y)) = (0, 0, 0); simp
    mul_assoc := fun (p q r : ℂ × I × Y) => by
      show (0, 0, (0 : ℂ) • (r.2.1 : Y)) = (0, 0, p.1 • ((0 : I) : Y))
      simp
    norm_mul_le := fun p q => by
      change ‖((0 : ℂ), (0 : I), (toProd p).1 • ((toProd q).2.1 : Y))‖ ≤ ‖toProd p‖ * ‖toProd q‖
      have h1 : ‖((0 : ℂ), (0 : I), (toProd p).1 • ((toProd q).2.1 : Y))‖ =
          ‖(toProd p).1‖ * ‖(toProd q).2.1‖ := by
        rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_eq_right (norm_nonneg _),
          max_eq_right (norm_nonneg _), norm_smul]
        rfl
      rw [h1]
      have hp : ‖(toProd p).1‖ ≤ ‖toProd p‖ := le_max_left _ _
      have hq : ‖(toProd q).2.1‖ ≤ ‖toProd q‖ := le_trans (le_max_left _ _) (le_max_right _ _)
      exact mul_le_mul hp hq (norm_nonneg _) (norm_nonneg _) }

local instance instNSA : NormedSpace ℂ A :=
  { (inferInstance : NormedSpace ℂ (ℂ × I × Y)) with }

local instance instCompA : CompleteSpace A :=
  (inferInstance : CompleteSpace (ℂ × I × Y))

local instance instTowerA : IsScalarTower ℂ A A := ⟨fun c (p q : ℂ × I × Y) => by
  show (0, 0, (c * p.1) • (q.2.1 : Y)) =
    (c • (0 : ℂ), c • (0 : I), c • (p.1 • (q.2.1 : Y)))
  rw [smul_zero, smul_zero, mul_smul]⟩

local instance instCommA : SMulCommClass ℂ A A := ⟨fun c (p q : ℂ × I × Y) => by
  show (c • (0 : ℂ), c • (0 : I), c • (p.1 • (q.2.1 : Y))) =
    (0, 0, p.1 • (c • (q.2.1 : Y)))
  rw [smul_zero, smul_zero, smul_comm]⟩

def evalBilinAt (p : A) : B →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => (toDual f) (toProd p).2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ‖(toProd p).2.1‖
    (fun f => by
      change ‖(toDual f) (toProd p).2.1‖ ≤ ‖(toProd p).2.1‖ * ‖toDual f‖
      rw [mul_comm]
      exact ContinuousLinearMap.le_opNorm (toDual f) (toProd p).2.1)

def evalBilin : A →L[ℂ] B →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := evalBilinAt
      map_add' := fun p q => by
        ext f
        exact map_add (toDual f) (toProd p).2.1 (toProd q).2.1
      map_smul' := fun c p => by
        ext f
        exact map_smul (toDual f) c (toProd p).2.1 }
    1
    (fun p => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun f => ?_
      change ‖(toDual f) (toProd p).2.1‖ ≤ ‖toProd p‖ * ‖toDual f‖
      have h1 : ‖(toDual f) (toProd p).2.1‖ ≤ ‖toDual f‖ * ‖(toProd p).2.1‖ :=
        ContinuousLinearMap.le_opNorm (toDual f) (toProd p).2.1
      have h2 : ‖(toProd p).2.1‖ ≤ ‖toProd p‖ := le_trans (le_max_left _ _) (le_max_right _ _)
      calc ‖(toDual f) (toProd p).2.1‖ ≤ ‖toDual f‖ * ‖(toProd p).2.1‖ := h1
        _ ≤ ‖toDual f‖ * ‖toProd p‖ :=
          mul_le_mul_of_nonneg_left h2 (ContinuousLinearMap.opNorm_nonneg (toDual f))
        _ = ‖toProd p‖ * ‖toDual f‖ := mul_comm _ _)

def coordFun (j : Fin 3) : B :=
  ofDual <| ContinuousLinearMap.mk
    { toFun := fun u => u.1 j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ((continuous_apply j).comp continuous_subtype_val)

lemma norm_coordFun_le (j : Fin 3) : ‖coordFun j‖ ≤ 1 := by
  change ‖toDual (coordFun j)‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  exact norm_le_pi_norm u.1 j

lemma sum_coordFun : coordFun 0 + coordFun 1 + coordFun 2 = 0 := by
  change toDual (coordFun 0) + toDual (coordFun 1) + toDual (coordFun 2) = 0
  ext u
  exact u.2

def u1 : I := ⟨![1, -1, 0], by change (1 : ℂ) + (-1) + 0 = 0; ring⟩
def u2 : I := ⟨![0, 1, -1], by change (0 : ℂ) + 1 + (-1) = 0; ring⟩

def a0 : A := ofProd (1, 0, 0)

def xSeq : ℕ → A
  | 0 => ofProd (0, u1, 0)
  | 1 => ofProd (0, u2, 0)
  | _ + 2 => 0

def ySeq : ℕ → B
  | 0 => coordFun 0
  | 1 => -coordFun 2
  | _ + 2 => 0

def y0 : Y := ![(1 / 2 : ℂ), -(1 / 2), -(1 / 2)]
def y1 : Y := ![-(1 / 2 : ℂ), (1 / 2), -(1 / 2)]
def y2 : Y := ![-(1 / 2 : ℂ), -(1 / 2), (1 / 2)]

def c'Seq : ℕ → A
  | 0 => ofProd (0, 0, y0)
  | 1 => ofProd (0, 0, y1)
  | 2 => ofProd (0, 0, y2)
  | _ + 3 => 0

def d'Seq : ℕ → B
  | 0 => coordFun 0
  | 1 => coordFun 1
  | 2 => coordFun 2
  | _ + 3 => 0

lemma norm_y0 : ‖y0‖ ≤ (1 / 2 : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; fin_cases i <;> simp [y0]

lemma norm_y1 : ‖y1‖ ≤ (1 / 2 : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; fin_cases i <;> simp [y1]

lemma norm_y2 : ‖y2‖ ≤ (1 / 2 : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; fin_cases i <;> simp [y2]

lemma norm_ofProd_zero_zero (w : Y) : ‖ofProd (0, 0, w)‖ = ‖w‖ := by
  change ‖((0 : ℂ), (0 : I), w)‖ = ‖w‖
  rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_eq_right (norm_nonneg _),
    max_eq_right (norm_nonneg _)]

lemma norm_a0_mul (p : A) : ‖a0 * p‖ = ‖(toProd p).2.1‖ := by
  have h : a0 * p = ofProd (0, 0, ((toProd p).2.1 : Y)) := by
    show ((0 : ℂ), (0 : I), (1 : ℂ) • ((toProd p).2.1 : Y)) = (0, 0, ((toProd p).2.1 : Y))
    simp
  rw [h, norm_ofProd_zero_zero]
  rfl

lemma isRep_xy : OMA.S_mo_251794.IsRep xSeq ySeq := by
  refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn => ?_
  match n with
  | 0 => simp at hn
  | 1 => simp at hn
  | n + 2 => simp [xSeq, ySeq]

lemma isRep_c'd' : OMA.S_mo_251794.IsRep c'Seq d'Seq := by
  refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun n hn => ?_
  match n with
  | 0 => simp at hn
  | 1 => simp at hn
  | 2 => simp at hn
  | n + 3 => simp [c'Seq, d'Seq]

lemma sameTensor_c'd' : OMA.S_mo_251794.SameTensor c'Seq d'Seq (fun n => a0 * xSeq n) ySeq := by
  intro β
  have hL : ∑' n, β (c'Seq n) (d'Seq n) =
      β (ofProd (0, 0, y0)) (coordFun 0) + β (ofProd (0, 0, y1)) (coordFun 1) +
        β (ofProd (0, 0, y2)) (coordFun 2) := by
    rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
    · simp [c'Seq, d'Seq, add_assoc]
    · intro n hn
      match n with
      | 0 => simp at hn
      | 1 => simp at hn
      | 2 => simp at hn
      | n + 3 => simp [c'Seq, d'Seq]
  have hR : ∑' n, β (a0 * xSeq n) (ySeq n) =
      β (ofProd (0, 0, (u1 : Y))) (coordFun 0) + β (ofProd (0, 0, (u2 : Y))) (-coordFun 2) := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · have ha0 : a0 * xSeq 0 = ofProd (0, 0, (u1 : Y)) := by
        show ((0 : ℂ), (0 : I), (1 : ℂ) • (u1 : Y)) = (0, 0, (u1 : Y)); simp
      have ha1 : a0 * xSeq 1 = ofProd (0, 0, (u2 : Y)) := by
        show ((0 : ℂ), (0 : I), (1 : ℂ) • (u2 : Y)) = (0, 0, (u2 : Y)); simp
      simp [ha0, ha1, ySeq]
    · intro n hn
      match n with
      | 0 => simp at hn
      | 1 => simp at hn
      | n + 2 => simp [xSeq, ySeq]
  rw [hL, hR]
  have hf1 : coordFun 1 = -(coordFun 0 + coordFun 2) := by
    have h := sum_coordFun
    exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
  rw [hf1, map_neg, map_add, neg_add]
  have hy01 : ofProd (0, 0, y0) - ofProd (0, 0, y1) = ofProd (0, 0, (u1 : Y)) := by
    change ((0 - 0 : ℂ), (0 - 0 : I), y0 - y1) = (0, 0, (u1 : Y))
    simp only [sub_zero]
    congr 1; congr 1
    ext i; fin_cases i <;> simp [y0, y1, u1] <;> norm_num
  have hy21 : ofProd (0, 0, y2) - ofProd (0, 0, y1) = -ofProd (0, 0, (u2 : Y)) := by
    change ((0 - 0 : ℂ), (0 - 0 : I), y2 - y1) = (-0, -0, -(u2 : Y))
    simp only [sub_zero, neg_zero]
    congr 1; congr 1
    ext i; fin_cases i <;> simp [y2, y1, u2] <;> norm_num
  have hstep1 : β (ofProd (0, 0, y0)) (coordFun 0) - β (ofProd (0, 0, y1)) (coordFun 0) =
      β (ofProd (0, 0, (u1 : Y))) (coordFun 0) := by
    rw [← ContinuousLinearMap.sub_apply, ← map_sub, hy01]
  have hstep2 : β (ofProd (0, 0, y2)) (coordFun 2) - β (ofProd (0, 0, y1)) (coordFun 2) =
      β (ofProd (0, 0, (u2 : Y))) (-coordFun 2) := by
    rw [← ContinuousLinearMap.sub_apply, ← map_sub, hy21, map_neg, ContinuousLinearMap.neg_apply, map_neg]
  linear_combination hstep1 + hstep2

lemma projNorm_le : OMA.S_mo_251794.projNorm (fun n => a0 * xSeq n) ySeq ≤ 3 / 2 := by
  unfold OMA.S_mo_251794.projNorm
  have hbdd : BddBelow {r : ℝ | ∃ (c : ℕ → A) (d : ℕ → B),
      OMA.S_mo_251794.IsRep c d ∧ OMA.S_mo_251794.SameTensor c d (fun n => a0 * xSeq n) ySeq ∧
      r = ∑' n, ‖c n‖ * ‖d n‖} := by
    refine ⟨0, ?_⟩
    rintro r ⟨c, d, _, _, rfl⟩
    exact tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine le_trans (csInf_le hbdd ⟨c'Seq, d'Seq, isRep_c'd', sameTensor_c'd', rfl⟩) ?_
  rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
  · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      c'Seq, d'Seq, norm_ofProd_zero_zero]
    have h0 : ‖y0‖ * ‖coordFun 0‖ ≤ 1 / 2 * 1 :=
      mul_le_mul norm_y0 (norm_coordFun_le 0) (norm_nonneg _) (by positivity)
    have h1 : ‖y1‖ * ‖coordFun 1‖ ≤ 1 / 2 * 1 :=
      mul_le_mul norm_y1 (norm_coordFun_le 1) (norm_nonneg _) (by positivity)
    have h2 : ‖y2‖ * ‖coordFun 2‖ ≤ 1 / 2 * 1 :=
      mul_le_mul norm_y2 (norm_coordFun_le 2) (norm_nonneg _) (by positivity)
    linarith
  · intro n hn
    match n with
    | 0 => simp at hn
    | 1 => simp at hn
    | 2 => simp at hn
    | n + 3 =>
      change ‖(0 : A)‖ * ‖(0 : B)‖ = 0
      rw [norm_zero, zero_mul]

lemma evalBilin_xy_sum : ∑' n : ℕ, evalBilin (xSeq n) (ySeq n) = (2 : ℂ) := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    have h0 : evalBilin (xSeq 0) (ySeq 0) = (1 : ℂ) := by
      change (u1.1 0 : ℂ) = 1
      rfl
    have h1 : evalBilin (xSeq 1) (ySeq 1) = (1 : ℂ) := by
      change (-(u2.1 2) : ℂ) = 1
      show -(-1 : ℂ) = 1
      norm_num
    rw [h0, h1]
    norm_num
  · intro n hn
    match n with
    | 0 => simp at hn
    | 1 => simp at hn
    | n + 2 => simp only [xSeq, ySeq, map_zero]

lemma twisted_ge : (2 : ℝ) ≤ OMA.S_mo_251794.twisted a0 xSeq ySeq := by
  unfold OMA.S_mo_251794.twisted
  have hne : {r : ℝ | ∃ (c : ℕ → A) (d : ℕ → B),
      OMA.S_mo_251794.IsRep c d ∧ OMA.S_mo_251794.SameTensor c d xSeq ySeq ∧
      r = ∑' n, ‖a0 * c n‖ * ‖d n‖}.Nonempty :=
    ⟨∑' n, ‖a0 * xSeq n‖ * ‖ySeq n‖, xSeq, ySeq, isRep_xy, fun _ => rfl, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨c, d, hrep, hsame, rfl⟩
  have hsum_eq : ∑' n, evalBilin (c n) (d n) = (2 : ℂ) := (hsame evalBilin).trans evalBilin_xy_sum
  have hle_term : ∀ n, ‖evalBilin (c n) (d n)‖ ≤ ‖a0 * c n‖ * ‖d n‖ := by
    intro n
    rw [norm_a0_mul]
    change ‖(toDual (d n)) (toProd (c n)).2.1‖ ≤ ‖(toProd (c n)).2.1‖ * ‖toDual (d n)‖
    rw [mul_comm]
    exact ContinuousLinearMap.le_opNorm (toDual (d n)) (toProd (c n)).2.1
  have hsumm_rhs : Summable (fun n => ‖a0 * c n‖ * ‖d n‖) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n => ?_) hrep
    rw [norm_a0_mul]
    have h2 : ‖(toProd (c n)).2.1‖ ≤ ‖toProd (c n)‖ := le_trans (le_max_left _ _) (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hsumm_lhs : Summable (fun n => ‖evalBilin (c n) (d n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term hsumm_rhs
  calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
    _ = ‖∑' n, evalBilin (c n) (d n)‖ := by rw [hsum_eq]
    _ ≤ ∑' n, ‖evalBilin (c n) (d n)‖ := norm_tsum_le_tsum_norm hsumm_lhs
    _ ≤ ∑' n, ‖a0 * c n‖ * ‖d n‖ := hsumm_lhs.tsum_le_tsum hle_term hsumm_rhs

end MO251794Proof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251794.main) := by
  intro h
  have heq := @h MO251794Proof.A MO251794Proof.B
    MO251794Proof.instRingA MO251794Proof.instNSA MO251794Proof.instTowerA
    MO251794Proof.instCommA MO251794Proof.instCompA
    MO251794Proof.instRingB MO251794Proof.instNSB MO251794Proof.instTowerB
    MO251794Proof.instCommB MO251794Proof.instCompB
    MO251794Proof.a0 MO251794Proof.xSeq MO251794Proof.ySeq MO251794Proof.isRep_xy
  have h1 := MO251794Proof.projNorm_le
  have h2 := MO251794Proof.twisted_ge
  linarith
