import OMAStatements.S_mo_440009

namespace MO440009Proof

open OMA.S_mo_440009

private def affA1 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -2, 2]

private theorem affA1_rank : (affA1.map (Int.cast : ℤ → ℂ)).rank = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := affA1.map (Int.cast : ℤ → ℂ)
  let w : Fin 2 → ℂ := ![(1 : ℂ), -1]
  have hrange : LinearMap.range M.mulVecLin = Submodule.span ℂ {w} := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨2 * (v 0 - v 1), funext fun i => ?_⟩
      fin_cases i <;> simp [M, affA1, w, Matrix.mulVec, dotProduct] <;> ring
    · rintro ⟨c, rfl⟩
      refine ⟨![c / 2, 0], funext fun i => ?_⟩
      fin_cases i <;> simp [M, affA1, w, Matrix.mulVec, dotProduct] <;> ring
  have hw : w ≠ 0 := fun h => by
    have h0 := congr_fun h 0
    norm_num [w] at h0
  change Module.finrank ℂ (LinearMap.range M.mulVecLin) = 1
  rw [hrange, finrank_span_singleton hw]

private theorem affA1_isAffineGCM : IsAffineGCM affA1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨by omega, ?_⟩, by rw [affA1_rank], ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [affA1]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [affA1]
  · intro S ⟨i, hi⟩ hne
    have hex : ∃ j : Fin 2, j ∉ S := by
      by_contra hall
      exact hne (Finset.eq_univ_iff_forall.mpr fun j => by_contra fun hj => hall ⟨j, hj⟩)
    rcases hex with ⟨j, hj⟩
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    refine ⟨i, hi, j, hj, ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [affA1]
  · refine ⟨fun _ => 1, fun _ => Nat.zero_lt_one, funext fun i => ?_⟩
    fin_cases i <;> simp [affA1, Matrix.mulVec, dotProduct]

private abbrev Sl2 := Fin 3 → ℂ

private def sb (u v : Sl2) : Sl2 :=
  ![2 * (u 2 * v 0 - u 0 * v 2), 2 * (u 1 * v 2 - u 2 * v 1), u 0 * v 1 - u 1 * v 0]

private def kf (u v : Sl2) : ℂ :=
  u 0 * v 1 + u 1 * v 0 + 2 * (u 2 * v 2)

private theorem sb_zero_left (v : Sl2) : sb 0 v = 0 := by ext i; fin_cases i <;> simp [sb]
private theorem sb_zero_right (u : Sl2) : sb u 0 = 0 := by ext i; fin_cases i <;> simp [sb]
private theorem sb_add_left (u₁ u₂ v : Sl2) : sb (u₁ + u₂) v = sb u₁ v + sb u₂ v := by
  ext i; fin_cases i <;> simp [sb] <;> ring
private theorem sb_add_right (u v₁ v₂ : Sl2) : sb u (v₁ + v₂) = sb u v₁ + sb u v₂ := by
  ext i; fin_cases i <;> simp [sb] <;> ring
private theorem sb_smul_left (c : ℂ) (u v : Sl2) : sb (c • u) v = c • sb u v := by
  ext i; fin_cases i <;> simp [sb] <;> ring
private theorem sb_smul_right (c : ℂ) (u v : Sl2) : sb u (c • v) = c • sb u v := by
  ext i; fin_cases i <;> simp [sb] <;> ring
private theorem sb_swap (u v : Sl2) : sb u v = -sb v u := by
  ext i; fin_cases i <;> simp [sb] <;> ring
private theorem sb_leibniz (u v w : Sl2) :
    sb u (sb v w) = sb (sb u v) w + sb v (sb u w) := by
  ext i; fin_cases i <;> simp [sb] <;> ring

private theorem kf_zero_left (v : Sl2) : kf 0 v = 0 := by simp [kf]
private theorem kf_zero_right (u : Sl2) : kf u 0 = 0 := by simp [kf]
private theorem kf_add_left (u₁ u₂ v : Sl2) : kf (u₁ + u₂) v = kf u₁ v + kf u₂ v := by
  simp [kf]; ring
private theorem kf_add_right (u v₁ v₂ : Sl2) : kf u (v₁ + v₂) = kf u v₁ + kf u v₂ := by
  simp [kf]; ring
private theorem kf_smul_left (c : ℂ) (u v : Sl2) : kf (c • u) v = c * kf u v := by
  simp [kf]; ring
private theorem kf_smul_right (c : ℂ) (u v : Sl2) : kf u (c • v) = c * kf u v := by
  simp [kf]; ring
private theorem kf_comm (u v : Sl2) : kf u v = kf v u := by simp [kf]; ring
private theorem kf_invar (u v w : Sl2) : kf u (sb v w) = kf (sb u v) w := by
  simp [kf, sb]; ring

private noncomputable def lb (p q : ℤ →₀ Sl2) : ℤ →₀ Sl2 :=
  p.sum fun m u => q.sum fun n v => Finsupp.single (m + n) (sb u v)

private noncomputable def dop (p : ℤ →₀ Sl2) : ℤ →₀ Sl2 :=
  p.sum fun m u => Finsupp.single m ((m : ℂ) • u)

private noncomputable def coc (p q : ℤ →₀ Sl2) : ℂ :=
  p.sum fun m u => q.sum fun n v => if m + n = 0 then (m : ℂ) * kf u v else 0

private theorem lb_zero_left (q : ℤ →₀ Sl2) : lb 0 q = 0 := by simp [lb]
private theorem lb_zero_right (p : ℤ →₀ Sl2) : lb p 0 = 0 := by simp [lb]

private theorem lb_single (m n : ℤ) (u v : Sl2) :
    lb (Finsupp.single m u) (Finsupp.single n v) = Finsupp.single (m + n) (sb u v) := by
  unfold lb
  rw [Finsupp.sum_single_index (by simp [sb_zero_left]),
    Finsupp.sum_single_index (by simp [sb_zero_right])]

private theorem lb_add_left (p₁ p₂ q : ℤ →₀ Sl2) : lb (p₁ + p₂) q = lb p₁ q + lb p₂ q := by
  unfold lb
  rw [Finsupp.sum_add_index' (fun _ => by simp [sb_zero_left]) (fun m u₁ u₂ => by
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun n _ => by rw [sb_add_left, Finsupp.single_add])]

private theorem lb_add_right (p q₁ q₂ : ℤ →₀ Sl2) : lb p (q₁ + q₂) = lb p q₁ + lb p q₂ := by
  unfold lb
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by simp [sb_zero_right])
    (fun n v₁ v₂ => by rw [sb_add_right, Finsupp.single_add])]

private theorem lb_smul_left (c : ℂ) (p q : ℤ →₀ Sl2) : lb (c • p) q = c • lb p q := by
  unfold lb
  rw [Finsupp.sum_smul_index' (fun _ => by simp [sb_zero_left]), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun _ _ => ?_
  rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun _ _ => by rw [sb_smul_left, Finsupp.smul_single]

private theorem lb_smul_right (c : ℂ) (p q : ℤ →₀ Sl2) : lb p (c • q) = c • lb p q := by
  unfold lb
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun _ _ => ?_
  rw [Finsupp.sum_smul_index' (fun _ => by simp [sb_zero_right]), Finsupp.smul_sum]
  exact Finsupp.sum_congr fun _ _ => by rw [sb_smul_right, Finsupp.smul_single]

private theorem lb_neg_left (p q : ℤ →₀ Sl2) : lb (-p) q = -lb p q := by
  simpa using lb_smul_left (-1 : ℂ) p q

private theorem lb_neg_right (p q : ℤ →₀ Sl2) : lb p (-q) = -lb p q := by
  simpa using lb_smul_right (-1 : ℂ) p q

private theorem lb_swap (p q : ℤ →₀ Sl2) : lb p q = -lb q p := by
  induction p using Finsupp.induction_linear with
  | zero => simp [lb_zero_left, lb_zero_right]
  | add p₁ p₂ h₁ h₂ => simp only [lb_add_left, lb_add_right, h₁, h₂]; abel
  | single m u =>
    induction q using Finsupp.induction_linear with
    | zero => simp [lb_zero_left, lb_zero_right]
    | add q₁ q₂ h₁ h₂ => simp only [lb_add_left, lb_add_right, h₁, h₂]; abel
    | single n v =>
      rw [lb_single, lb_single, add_comm n m, sb_swap u v, Finsupp.single_neg]

private theorem lb_self (p : ℤ →₀ Sl2) : lb p p = 0 := by
  have h : (2 : ℂ) • lb p p = 0 := by
    rw [two_smul]; conv_lhs => arg 2; rw [lb_swap p p]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

private theorem lb_leibniz (p q r : ℤ →₀ Sl2) :
    lb p (lb q r) = lb (lb p q) r + lb q (lb p r) := by
  induction p using Finsupp.induction_linear with
  | zero => simp [lb_zero_left, lb_zero_right]
  | add p₁ p₂ h₁ h₂ => simp only [lb_add_left, lb_add_right, h₁, h₂]; abel
  | single a u =>
    induction q using Finsupp.induction_linear with
    | zero => simp [lb_zero_left, lb_zero_right]
    | add q₁ q₂ h₁ h₂ => simp only [lb_add_left, lb_add_right, h₁, h₂]; abel
    | single b v =>
      induction r using Finsupp.induction_linear with
      | zero => simp [lb_zero_right]
      | add r₁ r₂ h₁ h₂ => simp only [lb_add_right, h₁, h₂]; abel
      | single c w =>
        simp only [lb_single, show a + (b + c) = a + b + c by ring,
          show b + (a + c) = a + b + c by ring, ← Finsupp.single_add]
        rw [sb_leibniz]

private theorem dop_zero : dop 0 = 0 := by simp [dop]

private theorem dop_single (m : ℤ) (u : Sl2) :
    dop (Finsupp.single m u) = Finsupp.single m ((m : ℂ) • u) := by
  unfold dop; rw [Finsupp.sum_single_index (by simp)]

private theorem dop_add (p q : ℤ →₀ Sl2) : dop (p + q) = dop p + dop q := by
  unfold dop
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add])]

private theorem dop_smul (c : ℂ) (p : ℤ →₀ Sl2) : dop (c • p) = c • dop p := by
  unfold dop
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  exact Finsupp.sum_congr fun _ _ => by rw [smul_comm, Finsupp.smul_single]

private theorem dop_neg (p : ℤ →₀ Sl2) : dop (-p) = -dop p := by
  simpa using dop_smul (-1 : ℂ) p

private theorem dop_lb (p q : ℤ →₀ Sl2) : dop (lb p q) = lb (dop p) q + lb p (dop q) := by
  induction p using Finsupp.induction_linear with
  | zero => simp [dop_zero, lb_zero_left]
  | add p₁ p₂ h₁ h₂ => simp only [lb_add_left, dop_add, h₁, h₂]; abel
  | single m u =>
    induction q using Finsupp.induction_linear with
    | zero => simp [dop_zero, lb_zero_right]
    | add q₁ q₂ h₁ h₂ => simp only [lb_add_right, dop_add, h₁, h₂]; abel
    | single n v =>
      simp only [lb_single, dop_single, sb_smul_left, sb_smul_right, ← Finsupp.single_add,
        Int.cast_add, add_smul]

private theorem coc_zero_left (q : ℤ →₀ Sl2) : coc 0 q = 0 := by simp [coc]
private theorem coc_zero_right (p : ℤ →₀ Sl2) : coc p 0 = 0 := by simp [coc]

private theorem coc_single (m n : ℤ) (u v : Sl2) :
    coc (Finsupp.single m u) (Finsupp.single n v) =
      if m + n = 0 then (m : ℂ) * kf u v else 0 := by
  unfold coc
  rw [Finsupp.sum_single_index (by simp [kf_zero_left]),
    Finsupp.sum_single_index (by simp [kf_zero_right])]

private theorem coc_add_left (p₁ p₂ q : ℤ →₀ Sl2) :
    coc (p₁ + p₂) q = coc p₁ q + coc p₂ q := by
  unfold coc
  rw [Finsupp.sum_add_index' (fun _ => by simp [kf_zero_left]) (fun m u₁ u₂ => by
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun n _ => ?_
    split_ifs <;> simp [kf_add_left, mul_add])]

private theorem coc_add_right (p q₁ q₂ : ℤ →₀ Sl2) :
    coc p (q₁ + q₂) = coc p q₁ + coc p q₂ := by
  unfold coc
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by simp [kf_zero_right]) (fun n v₁ v₂ => by
    split_ifs <;> simp [kf_add_right, mul_add])]

private theorem coc_smul_left (c : ℂ) (p q : ℤ →₀ Sl2) : coc (c • p) q = c * coc p q := by
  induction p using Finsupp.induction_linear with
  | zero => simp [coc_zero_left]
  | add p₁ p₂ h₁ h₂ => simp only [smul_add, coc_add_left, h₁, h₂, mul_add]
  | single m u =>
    induction q using Finsupp.induction_linear with
    | zero => simp [coc_zero_right]
    | add q₁ q₂ h₁ h₂ => simp only [coc_add_right, h₁, h₂, mul_add]
    | single n v =>
      rw [Finsupp.smul_single, coc_single, coc_single]
      split_ifs
      · simp [kf_smul_left]; ring
      · ring

private theorem coc_smul_right (c : ℂ) (p q : ℤ →₀ Sl2) : coc p (c • q) = c * coc p q := by
  induction q using Finsupp.induction_linear with
  | zero => simp [coc_zero_right]
  | add q₁ q₂ h₁ h₂ => simp only [smul_add, coc_add_right, h₁, h₂, mul_add]
  | single n v =>
    induction p using Finsupp.induction_linear with
    | zero => simp [coc_zero_left]
    | add p₁ p₂ h₁ h₂ => simp only [coc_add_left, h₁, h₂, mul_add]
    | single m u =>
      rw [Finsupp.smul_single, coc_single, coc_single]
      split_ifs
      · simp [kf_smul_right]; ring
      · ring

private theorem coc_neg_left (p q : ℤ →₀ Sl2) : coc (-p) q = -coc p q := by
  simpa using coc_smul_left (-1 : ℂ) p q

private theorem coc_neg_right (p q : ℤ →₀ Sl2) : coc p (-q) = -coc p q := by
  simpa using coc_smul_right (-1 : ℂ) p q

private theorem coc_swap (p q : ℤ →₀ Sl2) : coc p q = -coc q p := by
  induction p using Finsupp.induction_linear with
  | zero => simp [coc_zero_left, coc_zero_right]
  | add p₁ p₂ h₁ h₂ => simp only [coc_add_left, coc_add_right, h₁, h₂]; ring
  | single m u =>
    induction q using Finsupp.induction_linear with
    | zero => simp [coc_zero_left, coc_zero_right]
    | add q₁ q₂ h₁ h₂ => simp only [coc_add_left, coc_add_right, h₁, h₂]; ring
    | single n v =>
      rw [coc_single, coc_single, add_comm n m]
      split_ifs with h
      · have hn : n = -m := by omega
        subst hn; rw [kf_comm u v]; push_cast; ring
      · ring

private theorem coc_self (p : ℤ →₀ Sl2) : coc p p = 0 :=
  mul_left_cancel₀ two_ne_zero (by
    rw [mul_zero, two_mul]; conv_lhs => arg 2; rw [coc_swap p p]
    exact add_neg_cancel _)

private theorem coc_leibniz (p q r : ℤ →₀ Sl2) :
    coc p (lb q r) = coc (lb p q) r + coc q (lb p r) := by
  induction p using Finsupp.induction_linear with
  | zero => simp [coc_zero_left, coc_zero_right, lb_zero_left]
  | add p₁ p₂ h₁ h₂ =>
    simp only [coc_add_left, coc_add_right, lb_add_left, h₁, h₂]; ring
  | single a u =>
    induction q using Finsupp.induction_linear with
    | zero => simp [coc_zero_left, coc_zero_right, lb_zero_left, lb_zero_right]
    | add q₁ q₂ h₁ h₂ =>
      simp only [coc_add_left, coc_add_right, lb_add_left, lb_add_right, h₁, h₂]; ring
    | single b v =>
      induction r using Finsupp.induction_linear with
      | zero => simp [coc_zero_right, lb_zero_right]
      | add r₁ r₂ h₁ h₂ =>
        simp only [coc_add_right, lb_add_right, h₁, h₂]; ring
      | single c w =>
        simp only [lb_single, coc_single]
        by_cases h : a + b + c = 0
        · have h1 : a + (b + c) = 0 := by omega
          have h2 : b + (a + c) = 0 := by omega
          have k2 : kf v (sb u w) = -kf (sb u v) w := by
            rw [kf_invar, sb_swap v u]; simp [kf]; ring
          simp only [h, h1, h2, ↓reduceIte, Int.cast_add, kf_invar u v w, k2]; ring
        · have h1 : a + (b + c) ≠ 0 := by omega
          have h2 : b + (a + c) ≠ 0 := by omega
          simp [h, h1, h2]

private theorem coc_dop (p q : ℤ →₀ Sl2) : coc p (dop q) + coc (dop p) q = 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp [dop_zero, coc_zero_left]
  | add p₁ p₂ h₁ h₂ =>
    simp only [dop_add, coc_add_left]
    calc coc p₁ (dop q) + coc p₂ (dop q) + (coc (dop p₁) q + coc (dop p₂) q)
        = (coc p₁ (dop q) + coc (dop p₁) q) + (coc p₂ (dop q) + coc (dop p₂) q) := by ring
      _ = 0 := by rw [h₁, h₂, add_zero]
  | single m u =>
    induction q using Finsupp.induction_linear with
    | zero => simp [dop_zero, coc_zero_right]
    | add q₁ q₂ h₁ h₂ =>
      simp only [dop_add, coc_add_right]
      calc coc _ (dop q₁) + coc _ (dop q₂) + (coc _ q₁ + coc _ q₂)
          = (coc _ (dop q₁) + coc _ q₁) + (coc _ (dop q₂) + coc _ q₂) := by ring
        _ = 0 := by rw [h₁, h₂, add_zero]
    | single n v =>
      simp only [dop_single, coc_single, kf_smul_left, kf_smul_right]
      split_ifs with h
      · have hn : n = -m := by omega
        subst hn; push_cast; ring
      · ring

private structure AffSl2 where
  lp : ℤ →₀ Sl2
  ck : ℂ
  cd : ℂ

private theorem AffSl2.ext {x y : AffSl2} (h1 : x.lp = y.lp) (h2 : x.ck = y.ck)
    (h3 : x.cd = y.cd) : x = y := by
  cases x; cases y; simp_all

private noncomputable instance : AddCommGroup AffSl2 where
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.lp + y.lp, x.ck + y.ck, x.cd + y.cd⟩
  neg x := ⟨-x.lp, -x.ck, -x.cd⟩
  sub x y := ⟨x.lp - y.lp, x.ck - y.ck, x.cd - y.cd⟩
  nsmul n x := ⟨n • x.lp, n • x.ck, n • x.cd⟩
  zsmul n x := ⟨n • x.lp, n • x.ck, n • x.cd⟩
  add_assoc _ _ _ := AffSl2.ext (add_assoc ..) (add_assoc ..) (add_assoc ..)
  zero_add _ := AffSl2.ext (zero_add ..) (zero_add ..) (zero_add ..)
  add_zero _ := AffSl2.ext (add_zero ..) (add_zero ..) (add_zero ..)
  add_comm _ _ := AffSl2.ext (add_comm ..) (add_comm ..) (add_comm ..)
  neg_add_cancel _ := AffSl2.ext (neg_add_cancel ..) (neg_add_cancel ..) (neg_add_cancel ..)
  sub_eq_add_neg _ _ := AffSl2.ext (sub_eq_add_neg ..) (sub_eq_add_neg ..) (sub_eq_add_neg ..)
  nsmul_zero _ := AffSl2.ext (zero_smul ..) (zero_smul ..) (zero_smul ..)
  nsmul_succ n _ := AffSl2.ext (succ_nsmul _ n) (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := AffSl2.ext (zero_smul ..) (zero_smul ..) (zero_smul ..)
  zsmul_succ' n _ := AffSl2.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
    (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := AffSl2.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
    (SubNegMonoid.zsmul_neg' n _)

private noncomputable instance : Module ℂ AffSl2 where
  smul c x := ⟨c • x.lp, c * x.ck, c * x.cd⟩
  one_smul _ := AffSl2.ext (one_smul ..) (one_mul ..) (one_mul ..)
  mul_smul _ _ _ := AffSl2.ext (mul_smul ..) (mul_assoc ..) (mul_assoc ..)
  smul_zero _ := AffSl2.ext (smul_zero ..) (mul_zero ..) (mul_zero ..)
  smul_add _ _ _ := AffSl2.ext (smul_add ..) (mul_add ..) (mul_add ..)
  add_smul _ _ _ := AffSl2.ext (add_smul ..) (add_mul ..) (add_mul ..)
  zero_smul _ := AffSl2.ext (zero_smul ..) (zero_mul ..) (zero_mul ..)

private theorem affSl2_zero_lp : (0 : AffSl2).lp = 0 := rfl
private theorem affSl2_zero_ck : (0 : AffSl2).ck = 0 := rfl
private theorem affSl2_zero_cd : (0 : AffSl2).cd = 0 := rfl
private theorem affSl2_add_lp (x y : AffSl2) : (x + y).lp = x.lp + y.lp := rfl
private theorem affSl2_neg_lp (x : AffSl2) : (-x).lp = -x.lp := rfl
private theorem affSl2_neg_ck (x : AffSl2) : (-x).ck = -x.ck := rfl
private theorem affSl2_neg_cd (x : AffSl2) : (-x).cd = -x.cd := rfl
private theorem affSl2_sub_lp (x y : AffSl2) : (x - y).lp = x.lp - y.lp := rfl
private theorem affSl2_smul_lp (c : ℂ) (x : AffSl2) : (c • x).lp = c • x.lp := rfl
private theorem affSl2_add_ck (x y : AffSl2) : (x + y).ck = x.ck + y.ck := rfl
private theorem affSl2_sub_ck (x y : AffSl2) : (x - y).ck = x.ck - y.ck := rfl
private theorem affSl2_smul_ck (c : ℂ) (x : AffSl2) : (c • x).ck = c * x.ck := rfl
private theorem affSl2_add_cd (x y : AffSl2) : (x + y).cd = x.cd + y.cd := rfl
private theorem affSl2_sub_cd (x y : AffSl2) : (x - y).cd = x.cd - y.cd := rfl
private theorem affSl2_smul_cd (c : ℂ) (x : AffSl2) : (c • x).cd = c * x.cd := rfl

private noncomputable instance : LieRing AffSl2 where
  bracket x y := ⟨lb x.lp y.lp + x.cd • dop y.lp - y.cd • dop x.lp, coc x.lp y.lp, 0⟩
  add_lie x y z := AffSl2.ext
    (by simp only [affSl2_add_lp, affSl2_add_cd, lb_add_left, add_smul, dop_add, smul_add]; abel)
    (coc_add_left x.lp y.lp z.lp) (zero_add 0).symm
  lie_add x y z := AffSl2.ext
    (by simp only [affSl2_add_lp, affSl2_add_cd, lb_add_right, dop_add, smul_add, add_smul]; abel)
    (coc_add_right x.lp y.lp z.lp) (zero_add 0).symm
  lie_self x := AffSl2.ext
    (by simp only [affSl2_zero_lp, lb_self, zero_add, sub_self])
    (coc_self x.lp) rfl
  leibniz_lie x y z := AffSl2.ext
    (by
      change lb x.lp (lb y.lp z.lp + y.cd • dop z.lp - z.cd • dop y.lp) +
          x.cd • dop (lb y.lp z.lp + y.cd • dop z.lp - z.cd • dop y.lp) - (0 : ℂ) • dop x.lp =
        (lb (lb x.lp y.lp + x.cd • dop y.lp - y.cd • dop x.lp) z.lp + (0 : ℂ) • dop z.lp -
          z.cd • dop (lb x.lp y.lp + x.cd • dop y.lp - y.cd • dop x.lp)) +
        (lb y.lp (lb x.lp z.lp + x.cd • dop z.lp - z.cd • dop x.lp) +
          y.cd • dop (lb x.lp z.lp + x.cd • dop z.lp - z.cd • dop x.lp) - (0 : ℂ) • dop y.lp)
      simp only [sub_eq_add_neg, lb_add_left, lb_add_right, lb_neg_left, lb_neg_right,
        lb_smul_left, lb_smul_right, dop_add, dop_neg, dop_smul, dop_lb, smul_add, smul_neg,
        zero_smul, add_zero]
      rw [lb_leibniz x.lp y.lp z.lp, lb_swap y.lp (dop x.lp), smul_neg,
        smul_comm y.cd x.cd, smul_comm z.cd x.cd, smul_comm z.cd y.cd]
      abel)
    (by
      change coc x.lp (lb y.lp z.lp + y.cd • dop z.lp - z.cd • dop y.lp) =
        coc (lb x.lp y.lp + x.cd • dop y.lp - y.cd • dop x.lp) z.lp +
        coc y.lp (lb x.lp z.lp + x.cd • dop z.lp - z.cd • dop x.lp)
      simp only [sub_eq_add_neg, coc_add_left, coc_add_right, coc_neg_left, coc_neg_right,
        coc_smul_left, coc_smul_right]
      rw [coc_leibniz x.lp y.lp z.lp]
      have e1 : coc (dop y.lp) z.lp = -coc y.lp (dop z.lp) :=
        eq_neg_of_add_eq_zero_right (coc_dop y.lp z.lp)
      have e2 : coc x.lp (dop z.lp) = -coc (dop x.lp) z.lp :=
        eq_neg_of_add_eq_zero_left (coc_dop x.lp z.lp)
      have e3 : coc y.lp (dop x.lp) = coc x.lp (dop y.lp) := by
        rw [coc_swap y.lp (dop x.lp)]
        exact (eq_neg_of_add_eq_zero_left (coc_dop x.lp y.lp)).symm
      rw [e1, e2, e3]; ring)
    (zero_add 0).symm

private noncomputable instance : LieAlgebra ℂ AffSl2 where
  lie_smul c x y := AffSl2.ext
    (by change lb x.lp (c • y.lp) + x.cd • dop (c • y.lp) - (c * y.cd) • dop x.lp =
          c • (lb x.lp y.lp + x.cd • dop y.lp - y.cd • dop x.lp)
        rw [lb_smul_right, dop_smul, smul_comm x.cd c, mul_smul, smul_sub, smul_add])
    (coc_smul_right c x.lp y.lp) (mul_zero c).symm

private theorem affSl2_lie_lp (x y : AffSl2) :
    ⁅x, y⁆.lp = lb x.lp y.lp + x.cd • dop y.lp - y.cd • dop x.lp := rfl
private theorem affSl2_lie_ck (x y : AffSl2) : ⁅x, y⁆.ck = coc x.lp y.lp := rfl
private theorem affSl2_lie_cd (x y : AffSl2) : ⁅x, y⁆.cd = 0 := rfl

private noncomputable def gen (a : Fin 3) (m : ℤ) : AffSl2 :=
  ⟨Finsupp.single m (Pi.single a 1), 0, 0⟩

private def gK : AffSl2 := ⟨0, 1, 0⟩
private def gD : AffSl2 := ⟨0, 0, 1⟩
private noncomputable def gH : AffSl2 := gen 2 0

private noncomputable def eGen : Fin 2 → AffSl2
  | 0 => gen 1 1
  | 1 => gen 0 0

private noncomputable def fGen : Fin 2 → AffSl2
  | 0 => gen 0 (-1)
  | 1 => gen 1 0

private def sl2Wt : Fin 3 → ℤ
  | 0 => 2
  | 1 => -2
  | 2 => 0

private theorem isCartan_decomp {x : AffSl2}
    (hx : ∀ (m : ℤ) (a : Fin 3), m ≠ 0 ∨ a ≠ 2 → x.lp m a = 0) :
    x = x.lp 0 2 • gH + x.ck • gK + x.cd • gD := by
  refine AffSl2.ext ?_
    (by simp [affSl2_add_ck, affSl2_smul_ck, gH, gen, gK, gD])
    (by simp [affSl2_add_cd, affSl2_smul_cd, gH, gen, gK, gD])
  ext m a
  simp only [affSl2_add_lp, affSl2_smul_lp, gH, gen, gK, gD, smul_zero, add_zero,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hm : m = 0
  · subst hm
    by_cases ha : a = 2
    · subst ha; simp
    · simp [ha, hx 0 a (Or.inr ha)]
  · simp [hm, hx m a (Or.inl hm)]

private theorem lie_gen_gen (a b : Fin 3) (m n : ℤ) :
    ⁅gen a m, gen b n⁆ =
      ⟨Finsupp.single (m + n) (sb (Pi.single a 1) (Pi.single b 1)),
        if m + n = 0 then (m : ℂ) * kf (Pi.single a 1) (Pi.single b 1) else 0, 0⟩ :=
  AffSl2.ext (by simp [affSl2_lie_lp, gen, lb_single])
    (by simp [affSl2_lie_ck, gen, coc_single]) rfl

private theorem lie_gK_left (x : AffSl2) : ⁅gK, x⁆ = 0 :=
  AffSl2.ext (by simp [affSl2_lie_lp, affSl2_zero_lp, gK, lb_zero_left, dop_zero])
    (coc_zero_left x.lp) rfl

private theorem lie_gD_left (x : AffSl2) : ⁅gD, x⁆ = ⟨dop x.lp, 0, 0⟩ :=
  AffSl2.ext (by simp [affSl2_lie_lp, gD, lb_zero_left, dop_zero])
    (coc_zero_left x.lp) rfl

private theorem lie_gH_left (x : AffSl2) :
    ⁅gH, x⁆ = ⟨x.lp.sum fun n v => Finsupp.single n ![2 * v 0, -2 * v 1, 0], 0, 0⟩ := by
  refine AffSl2.ext ?_ ?_ rfl
  · simp only [affSl2_lie_lp, gH, gen, zero_smul, add_zero, dop_single, Int.cast_zero,
      Finsupp.single_zero, smul_zero, sub_zero]
    unfold lb
    rw [Finsupp.sum_single_index (by simp [sb_zero_left])]
    refine Finsupp.sum_congr fun n _ => ?_
    rw [zero_add]; congr 1; ext i; fin_cases i <;> simp [sb]
  · simp only [affSl2_lie_ck, gH, gen]
    unfold coc
    rw [Finsupp.sum_single_index (by simp [kf_zero_left])]
    exact Finset.sum_eq_zero fun n _ => by simp

private theorem lie_cartan_raw {h : AffSl2}
    (hh : ∀ (m : ℤ) (a : Fin 3), m ≠ 0 ∨ a ≠ 2 → h.lp m a = 0) (x : AffSl2) :
    ⁅h, x⁆ =
      ⟨x.lp.sum fun n v => Finsupp.single n fun a =>
        ((sl2Wt a : ℂ) * h.lp 0 2 + (n : ℂ) * h.cd) * v a, 0, 0⟩ := by
  conv_lhs => arg 1; rw [isCartan_decomp hh]
  simp only [add_lie, smul_lie, lie_gK_left, smul_zero, add_zero, lie_gH_left, lie_gD_left]
  refine AffSl2.ext ?_
    (by simp [affSl2_add_ck, affSl2_smul_ck])
    (by simp [affSl2_add_cd, affSl2_smul_cd])
  simp only [affSl2_add_lp, affSl2_smul_lp]
  unfold dop
  rw [Finsupp.smul_sum, Finsupp.smul_sum, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun n _ => ?_
  rw [Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add]
  congr 1; ext a; fin_cases a <;> simp [sl2Wt] <;> ring

private theorem cartan_abelian_raw {x y : AffSl2}
    (hx : ∀ (m : ℤ) (a : Fin 3), m ≠ 0 ∨ a ≠ 2 → x.lp m a = 0)
    (hy : ∀ (m : ℤ) (a : Fin 3), m ≠ 0 ∨ a ≠ 2 → y.lp m a = 0) : ⁅x, y⁆ = 0 := by
  rw [lie_cartan_raw hx y]
  refine AffSl2.ext ?_ rfl rfl
  refine Finset.sum_eq_zero fun n _ => ?_
  have hz : (fun a : Fin 3 => ((sl2Wt a : ℂ) * x.lp 0 2 + (n : ℂ) * x.cd) * y.lp n a) = 0 := by
    ext a
    by_cases hn : n = 0
    · subst hn
      by_cases ha : a = 2
      · subst ha; simp [sl2Wt]
      · simp [hy 0 a (Or.inr ha)]
    · simp [hy n a (Or.inl hn)]
  simp [hz]

private noncomputable def cartanSub : LieSubalgebra ℂ AffSl2 where
  carrier := {x | ∀ (m : ℤ) (a : Fin 3), m ≠ 0 ∨ a ≠ 2 → x.lp m a = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {x y} hx hy m a h := by
    simp [affSl2_add_lp, hx m a h, hy m a h]
  smul_mem' c {x} hx m a h := by
    simp [affSl2_smul_lp, hx m a h]
  lie_mem' {x y} hx hy _ _ _ := by
    rw [cartan_abelian_raw hx hy]; rfl

private theorem gH_mem_cartan : gH ∈ cartanSub := fun m a h => by
  rcases h with hm | ha
  · simp [gH, gen, hm]
  · by_cases hm : m = 0
    · subst hm; simp [gH, gen, ha]
    · simp [gH, gen, hm]

private theorem gK_mem_cartan : gK ∈ cartanSub := fun _ _ _ => rfl
private theorem gD_mem_cartan : gD ∈ cartanSub := fun _ _ _ => rfl

private theorem lie_cartan_gen (h : cartanSub) (a : Fin 3) (n : ℤ) :
    ⁅(h : AffSl2), gen a n⁆ =
      ((sl2Wt a : ℂ) * h.1.lp 0 2 + (n : ℂ) * h.1.cd) • gen a n := by
  rw [lie_cartan_raw h.2]
  refine AffSl2.ext ?_ (by simp [affSl2_smul_ck, gen]) (by simp [affSl2_smul_cd, gen])
  simp only [affSl2_smul_lp, gen]
  rw [Finsupp.sum_single_index (by
      have hz : (fun b : Fin 3 => ((sl2Wt b : ℂ) * h.1.lp 0 2 + (n : ℂ) * h.1.cd) *
          (0 : Sl2) b) = 0 := by ext b; simp
      rw [hz, Finsupp.single_zero]),
    Finsupp.smul_single]
  congr 1; ext b
  by_cases hb : b = a
  · subst hb; simp
  · simp [hb]

private noncomputable def cartanEquiv : cartanSub ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun h := ![h.1.lp 0 2, h.1.ck, h.1.cd]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun c := ⟨c 0 • gH + c 1 • gK + c 2 • gD,
    cartanSub.add_mem (cartanSub.add_mem (cartanSub.smul_mem _ gH_mem_cartan)
      (cartanSub.smul_mem _ gK_mem_cartan)) (cartanSub.smul_mem _ gD_mem_cartan)⟩
  left_inv h := Subtype.ext (isCartan_decomp h.2).symm
  right_inv c := by
    ext i; fin_cases i <;>
      simp [affSl2_add_lp, affSl2_smul_lp, affSl2_add_ck, affSl2_smul_ck,
        affSl2_add_cd, affSl2_smul_cd, gH, gen, gK, gD]

private noncomputable def wtDual (p q : ℤ) : Module.Dual ℂ cartanSub where
  toFun h := (p : ℂ) * h.1.lp 0 2 + (q : ℂ) * h.1.cd
  map_add' x y := by
    change (p : ℂ) * (x.1.lp 0 2 + y.1.lp 0 2) + (q : ℂ) * (x.1.cd + y.1.cd) = _; ring
  map_smul' c x := by
    change (p : ℂ) * (c * x.1.lp 0 2) + (q : ℂ) * (c * x.1.cd) = c * _; ring

private theorem wtDual_inj {p₁ q₁ p₂ q₂ : ℤ} (h : wtDual p₁ q₁ = wtDual p₂ q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have h1 : (p₁ : ℂ) = (p₂ : ℂ) := by
    simpa [wtDual, gH, gen] using LinearMap.congr_fun h ⟨gH, gH_mem_cartan⟩
  have h2 : (q₁ : ℂ) = (q₂ : ℂ) := by
    simpa [wtDual, gD] using LinearMap.congr_fun h ⟨gD, gD_mem_cartan⟩
  exact ⟨Int.cast_injective h1, Int.cast_injective h2⟩

private noncomputable def sroot : Fin 2 → Module.Dual ℂ cartanSub
  | 0 => wtDual (-2) 1
  | 1 => wtDual 2 0

private noncomputable def scoroot : Fin 2 → cartanSub
  | 0 => ⟨gK - gH, cartanSub.sub_mem gK_mem_cartan gH_mem_cartan⟩
  | 1 => ⟨gH, gH_mem_cartan⟩

private theorem sroot_li : LinearIndependent ℂ sroot := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hD := LinearMap.congr_fun hc ⟨gD, gD_mem_cartan⟩
  have hH := LinearMap.congr_fun hc ⟨gH, gH_mem_cartan⟩
  simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    sroot, wtDual, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at hD hH
  have c0 : c 0 = 0 := by simpa [gD] using hD
  have c1 : c 1 = 0 := by
    have h2 : c 1 * 2 = 0 := by simpa [gH, gen, c0] using hH
    exact (mul_eq_zero.mp h2).resolve_right two_ne_zero
  fin_cases i <;> assumption

private theorem scoroot_li : LinearIndependent ℂ scoroot := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hval : c 0 • (gK - gH) + c 1 • gH = 0 := by
    simpa [Fin.sum_univ_two, scoroot] using congrArg Subtype.val hc
  have c0 : c 0 = 0 := by
    simpa [affSl2_add_ck, affSl2_smul_ck, affSl2_sub_ck, affSl2_zero_ck, gK, gH, gen] using
      congrArg AffSl2.ck hval
  have c1 : c 1 = 0 := by
    simpa [c0, affSl2_add_lp, affSl2_smul_lp, affSl2_zero_lp, gH, gen] using
      congrArg (fun z : AffSl2 => z.lp 0 2) hval
  fin_cases i <;> assumption

private theorem sb_nilp_three (a : Fin 3) (ha : a = 0 ∨ a = 1) (v : Sl2) :
    sb (Pi.single a 1) (sb (Pi.single a 1) (sb (Pi.single a 1) v)) = 0 := by
  rcases ha with rfl | rfl <;> (ext i; fin_cases i <;> simp [sb])

private theorem ad_gen_cube_gen (a b : Fin 3) (ha : a = 0 ∨ a = 1) (m n : ℤ) :
    ((LieAlgebra.ad ℂ AffSl2 (gen a m)) ^ 3) (gen b n) = 0 := by
  have step : ∀ (k : ℤ) (w : Sl2) (c : ℂ),
      ⁅gen a m, (⟨Finsupp.single k w, c, 0⟩ : AffSl2)⁆ =
        ⟨Finsupp.single (m + k) (sb (Pi.single a 1) w),
          if m + k = 0 then (m : ℂ) * kf (Pi.single a 1) w else 0, 0⟩ := fun k w _ =>
    AffSl2.ext (by simp [affSl2_lie_lp, gen, lb_single])
      (by simp [affSl2_lie_ck, gen, coc_single]) rfl
  simp only [pow_succ, pow_zero, Module.End.mul_apply, Module.End.one_apply, LieAlgebra.ad_apply,
    lie_gen_gen, step, sb_nilp_three a ha, Finsupp.single_zero]
  have hkf : kf (Pi.single a 1) (sb (Pi.single a 1) (sb (Pi.single a 1) (Pi.single b 1))) = 0 := by
    rcases ha with rfl | rfl <;> simp [kf, sb]
  exact AffSl2.ext rfl (by simp [hkf, affSl2_zero_ck]) rfl

private theorem affSl2_decomp (x : AffSl2) :
    x = x.ck • gK + x.cd • gD +
      ∑ n ∈ x.lp.support, (x.lp n 0 • gen 0 n + x.lp n 1 • gen 1 n + x.lp n 2 • gen 2 n) := by
  let plp : AffSl2 →+ (ℤ →₀ Sl2) := ⟨⟨AffSl2.lp, rfl⟩, fun _ _ => rfl⟩
  let pck : AffSl2 →+ ℂ := ⟨⟨AffSl2.ck, rfl⟩, fun _ _ => rfl⟩
  let pcd : AffSl2 →+ ℂ := ⟨⟨AffSl2.cd, rfl⟩, fun _ _ => rfl⟩
  refine AffSl2.ext ?_ ?_ ?_
  · change x.lp = plp (x.ck • gK + x.cd • gD) + plp (∑ n ∈ x.lp.support, _)
    rw [map_sum]
    simp only [plp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, affSl2_add_lp, affSl2_smul_lp,
      gK, gD, smul_zero, add_zero, zero_add]
    ext m a
    rw [Finsupp.finsetSum_apply]
    by_cases hm : m ∈ x.lp.support
    · rw [Finset.sum_eq_single m (fun n _ hnm => by simp [gen, hnm.symm]) (fun h => (h hm).elim)]
      fin_cases a <;> simp [gen]
    · rw [Finset.sum_eq_zero fun n hn => by
        have hnm : n ≠ m := fun e => hm (e ▸ hn)
        simp [gen, hnm.symm]]
      rw [Finsupp.notMem_support_iff.mp hm]
  · change x.ck = pck (x.ck • gK + x.cd • gD) + pck (∑ n ∈ x.lp.support, _)
    rw [map_sum, Finset.sum_eq_zero fun _ _ => by
      simp [pck, affSl2_add_ck, affSl2_smul_ck, gen]]
    simp [pck, affSl2_add_ck, affSl2_smul_ck, gK, gD]
  · change x.cd = pcd (x.ck • gK + x.cd • gD) + pcd (∑ n ∈ x.lp.support, _)
    rw [map_sum, Finset.sum_eq_zero fun _ _ => by
      simp [pcd, affSl2_add_cd, affSl2_smul_cd, gen]]
    simp [pcd, affSl2_add_cd, affSl2_smul_cd, gK, gD]

private theorem affSl2_generates :
    LieSubalgebra.lieSpan ℂ AffSl2
      ((cartanSub : Set AffSl2) ∪ Set.range eGen ∪ Set.range fGen) = ⊤ := by
  set L := LieSubalgebra.lieSpan ℂ AffSl2
    ((cartanSub : Set AffSl2) ∪ Set.range eGen ∪ Set.range fGen)
  have sub : ∀ x, x ∈ (cartanSub : Set AffSl2) ∪ Set.range eGen ∪ Set.range fGen → x ∈ L :=
    fun _ hx => LieSubalgebra.subset_lieSpan hx
  have hK_mem : gK ∈ L := sub _ (Or.inl (Or.inl gK_mem_cartan))
  have hD_mem : gD ∈ L := sub _ (Or.inl (Or.inl gD_mem_cartan))
  have hH_mem : gH ∈ L := sub _ (Or.inl (Or.inl gH_mem_cartan))
  have he0 : gen 1 1 ∈ L := sub _ (Or.inl (Or.inr ⟨0, rfl⟩))
  have he1 : gen 0 0 ∈ L := sub _ (Or.inl (Or.inr ⟨1, rfl⟩))
  have hf0 : gen 0 (-1) ∈ L := sub _ (Or.inr ⟨0, rfl⟩)
  have hf1 : gen 1 0 ∈ L := sub _ (Or.inr ⟨1, rfl⟩)
  have sb01 : sb (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [sb]
  have sb20 : sb (Pi.single 2 1) (Pi.single 0 1) = (2 : ℂ) • Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [sb]
  have sb21 : sb (Pi.single 2 1) (Pi.single 1 1) = (-2 : ℂ) • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [sb]
  have from_h : ∀ m : ℤ, gen 2 m ∈ L → gen 0 m ∈ L ∧ gen 1 m ∈ L := fun m hm => by
    have h0 : ⁅gen 2 m, gen 0 0⁆ = (2 : ℂ) • gen 0 m := by
      rw [lie_gen_gen, add_zero, sb20]
      have hk : kf (Pi.single 2 1) (Pi.single 0 1) = 0 := by simp [kf]
      exact AffSl2.ext (by simp [affSl2_smul_lp, gen, Finsupp.smul_single])
        (by simp [affSl2_smul_ck, gen, hk]) (by simp [affSl2_smul_cd, gen])
    have h1 : ⁅gen 2 m, gen 1 0⁆ = (-2 : ℂ) • gen 1 m := by
      rw [lie_gen_gen, add_zero, sb21]
      have hk : kf (Pi.single 2 1) (Pi.single 1 1) = 0 := by simp [kf]
      exact AffSl2.ext (by simp [affSl2_neg_lp, affSl2_smul_lp, gen, Finsupp.smul_single])
        (by simp [affSl2_neg_ck, affSl2_smul_ck, gen, hk])
        (by simp [affSl2_neg_cd, affSl2_smul_cd, gen])
    refine ⟨?_, ?_⟩
    · have := L.smul_mem (2 : ℂ)⁻¹ (L.lie_mem hm he1)
      rwa [h0, inv_smul_smul₀ two_ne_zero] at this
    · have := L.smul_mem (-2 : ℂ)⁻¹ (L.lie_mem hm hf1)
      rwa [h1, inv_smul_smul₀ (by norm_num : (-2 : ℂ) ≠ 0)] at this
  have hpos : ∀ (k : ℕ) (a : Fin 3), gen a (k : ℤ) ∈ L := by
    intro k; induction k with
    | zero => intro a; fin_cases a; exacts [he1, hf1, hH_mem]
    | succ k ih =>
      have hh : ⁅gen 0 (k : ℤ), gen 1 1⁆ = gen 2 ((k + 1 : ℕ) : ℤ) := by
        rw [lie_gen_gen, sb01, if_neg (by omega : (k : ℤ) + 1 ≠ 0), Nat.cast_succ]; rfl
      have h2 : gen 2 ((k + 1 : ℕ) : ℤ) ∈ L := hh ▸ L.lie_mem (ih 0) he0
      intro a; fin_cases a; exacts [(from_h _ h2).1, (from_h _ h2).2, h2]
  have hneg : ∀ (k : ℕ) (a : Fin 3), gen a (-(k : ℤ)) ∈ L := by
    intro k; induction k with
    | zero => intro a; simpa using hpos 0 a
    | succ k ih =>
      have hh : ⁅gen 0 (-1), gen 1 (-(k : ℤ))⁆ = gen 2 (-((k + 1 : ℕ) : ℤ)) := by
        have heq : (-1 : ℤ) + -(k : ℤ) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [lie_gen_gen, sb01, if_neg (by omega : (-1 : ℤ) + -(k : ℤ) ≠ 0), heq]; rfl
      have h2 : gen 2 (-((k + 1 : ℕ) : ℤ)) ∈ L := hh ▸ L.lie_mem hf0 (ih 1)
      intro a; fin_cases a; exacts [(from_h _ h2).1, (from_h _ h2).2, h2]
  have hgen : ∀ (a : Fin 3) (n : ℤ), gen a n ∈ L := fun a n => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    exacts [hpos k a, hneg k a]
  rw [eq_top_iff]
  intro x _
  rw [affSl2_decomp x]
  exact L.add_mem (L.add_mem (L.smul_mem _ hK_mem) (L.smul_mem _ hD_mem))
    (Submodule.sum_mem L.toSubmodule fun n _ =>
      L.add_mem (L.add_mem (L.smul_mem _ (hgen 0 n)) (L.smul_mem _ (hgen 1 n)))
        (L.smul_mem _ (hgen 2 n)))

private theorem ideal_lie_right (I : LieIdeal ℂ AffSl2) {x : AffSl2} (y : AffSl2)
    (hx : x ∈ I) : ⁅x, y⁆ ∈ I := by
  rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx)

private theorem isolate_mode (I : LieIdeal ℂ AffSl2) (a : Fin 3) :
    ∀ (S : Finset ℤ) (c : ℤ → ℂ), (∑ n ∈ S, c n • gen a n) ∈ I →
      ∀ m ∈ S, c m • gen a m ∈ I := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _ _ hm; exact (Finset.notMem_empty _ hm).elim
  | insert k s hks ih =>
    intro c hsum m hm
    have hs : (∑ n ∈ s, (((n : ℂ) - (k : ℂ)) * c n) • gen a n) ∈ I := by
      have hd : ⁅gD, ∑ n ∈ insert k s, c n • gen a n⁆ -
          (k : ℂ) • ∑ n ∈ insert k s, c n • gen a n ∈ I :=
        I.sub_mem (I.lie_mem hsum) (I.smul_mem (k : ℂ) hsum)
      have heq : ⁅gD, ∑ n ∈ insert k s, c n • gen a n⁆ -
          (k : ℂ) • ∑ n ∈ insert k s, c n • gen a n =
          ∑ n ∈ insert k s, (((n : ℂ) - (k : ℂ)) * c n) • gen a n := by
        rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hdn : ⁅gD, c n • gen a n⁆ = (n : ℂ) • (c n • gen a n) := by
          rw [lie_smul, lie_cartan_gen ⟨gD, gD_mem_cartan⟩]
          have hc : (sl2Wt a : ℂ) * gD.lp 0 2 + (n : ℂ) * gD.cd = (n : ℂ) := by simp [gD]
          rw [hc, smul_comm]
        rw [hdn, ← sub_smul, mul_smul]
      rw [heq, Finset.sum_insert hks, sub_self, zero_mul, zero_smul, zero_add] at hd
      exact hd
    have htail : ∀ n ∈ s, c n • gen a n ∈ I := fun n hn => by
      have hmem := ih (fun j => ((j : ℂ) - (k : ℂ)) * c j) hs n hn
      have hne : (n : ℂ) - (k : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Int.cast_injective.ne fun e => hks (e ▸ hn))
      have := I.smul_mem ((n : ℂ) - (k : ℂ))⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel_left₀ hne] at this
    rcases Finset.mem_insert.mp hm with rfl | hms
    · rw [Finset.sum_insert hks] at hsum
      have := I.sub_mem hsum (I.toSubmodule.sum_mem htail)
      rwa [add_sub_cancel_right] at this
    · exact htail m hms

private theorem affSl2_radical_trivial (I : LieIdeal ℂ AffSl2)
    (hI : ∀ h ∈ cartanSub, h ∈ I → h = 0) : I = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hg0 : gH.lp 0 2 = 1 := by simp [gH, gen]
  have hgd : gH.cd = 0 := rfl
  have d1 : ⁅gH, x⁆ = ∑ n ∈ x.lp.support,
      ((2 * x.lp n 0) • gen 0 n + (-2 * x.lp n 1) • gen 1 n) := by
    conv_lhs => arg 2; rw [affSl2_decomp x]
    simp only [lie_add, lie_smul, cartan_abelian_raw gH_mem_cartan gK_mem_cartan,
      cartan_abelian_raw gH_mem_cartan gD_mem_cartan, smul_zero, add_zero, zero_add, lie_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [lie_cartan_gen ⟨gH, gH_mem_cartan⟩, hg0, hgd, sl2Wt,
      mul_one, mul_zero, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_zero,
      zero_smul, smul_zero, smul_smul, mul_comm (x.lp n 0), mul_comm (x.lp n 1)]
  have d2 : ⁅gH, ⁅gH, x⁆⁆ = ∑ n ∈ x.lp.support,
      ((4 * x.lp n 0) • gen 0 n + (4 * x.lp n 1) • gen 1 n) := by
    rw [d1, lie_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [lie_add, lie_smul, lie_cartan_gen ⟨gH, gH_mem_cartan⟩, hg0, hgd, sl2Wt,
      mul_one, mul_zero, add_zero, Int.cast_ofNat, Int.cast_neg, smul_smul]
    exact congrArg₂ (· + ·) (congrArg (· • gen 0 n) (by ring))
      (congrArg (· • gen 1 n) (by ring))
  have m1 : ⁅gH, x⁆ ∈ I := I.lie_mem hx
  have m2 : ⁅gH, ⁅gH, x⁆⁆ ∈ I := I.lie_mem m1
  have s0_mem : (∑ n ∈ x.lp.support, x.lp n 0 • gen 0 n) ∈ I := by
    have h := I.smul_mem (8 : ℂ)⁻¹ (I.add_mem m2 (I.smul_mem 2 m1))
    have heq : (8 : ℂ)⁻¹ • (⁅gH, ⁅gH, x⁆⁆ + (2 : ℂ) • ⁅gH, x⁆) =
        ∑ n ∈ x.lp.support, x.lp n 0 • gen 0 n := by
      rw [d2, d1, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hr : (8 : ℂ)⁻¹ • ((4 * x.lp n 0) • gen 0 n + (4 * x.lp n 1) • gen 1 n +
          (2 : ℂ) • ((2 * x.lp n 0) • gen 0 n + (-2 * x.lp n 1) • gen 1 n)) =
          ((8 : ℂ)⁻¹ * (4 * x.lp n 0 + 2 * (2 * x.lp n 0))) • gen 0 n +
          ((8 : ℂ)⁻¹ * (4 * x.lp n 1 + 2 * (-2 * x.lp n 1))) • gen 1 n := by
        simp only [smul_add, smul_smul, add_smul, mul_add]; abel
      rw [hr, show (8 : ℂ)⁻¹ * (4 * x.lp n 0 + 2 * (2 * x.lp n 0)) = x.lp n 0 by ring,
        show (8 : ℂ)⁻¹ * (4 * x.lp n 1 + 2 * (-2 * x.lp n 1)) = 0 by ring, zero_smul, add_zero]
    rwa [heq] at h
  have s1_mem : (∑ n ∈ x.lp.support, x.lp n 1 • gen 1 n) ∈ I := by
    have h := I.smul_mem (8 : ℂ)⁻¹ (I.sub_mem m2 (I.smul_mem 2 m1))
    have heq : (8 : ℂ)⁻¹ • (⁅gH, ⁅gH, x⁆⁆ - (2 : ℂ) • ⁅gH, x⁆) =
        ∑ n ∈ x.lp.support, x.lp n 1 • gen 1 n := by
      rw [d2, d1, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hr : (8 : ℂ)⁻¹ • ((4 * x.lp n 0) • gen 0 n + (4 * x.lp n 1) • gen 1 n -
          (2 : ℂ) • ((2 * x.lp n 0) • gen 0 n + (-2 * x.lp n 1) • gen 1 n)) =
          ((8 : ℂ)⁻¹ * (4 * x.lp n 0 - 2 * (2 * x.lp n 0))) • gen 0 n +
          ((8 : ℂ)⁻¹ * (4 * x.lp n 1 - 2 * (-2 * x.lp n 1))) • gen 1 n := by
        simp only [smul_sub, smul_add, smul_smul, sub_smul, mul_sub]; abel
      rw [hr, show (8 : ℂ)⁻¹ * (4 * x.lp n 0 - 2 * (2 * x.lp n 0)) = 0 by ring,
        show (8 : ℂ)⁻¹ * (4 * x.lp n 1 - 2 * (-2 * x.lp n 1)) = x.lp n 1 by ring,
        zero_smul, zero_add]
    rwa [heq] at h
  have sb01 : sb (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [sb]
  have kf01 : kf (Pi.single 0 1) (Pi.single 1 1) = 1 := by simp [kf]
  have h0_zero : ∀ n : ℤ, x.lp n 0 = 0 := fun n => by
    by_cases hn : n ∈ x.lp.support
    · have hb := ideal_lie_right I (gen 1 (-n))
        (isolate_mode I 0 x.lp.support (fun k => x.lp k 0) s0_mem n hn)
      have heq : ⁅x.lp n 0 • gen 0 n, gen 1 (-n)⁆ = x.lp n 0 • (gH + (n : ℂ) • gK) := by
        rw [smul_lie, lie_gen_gen, add_neg_cancel, if_pos rfl, sb01, kf01, mul_one]
        exact congrArg (x.lp n 0 • ·) (AffSl2.ext
          (by simp [affSl2_add_lp, affSl2_smul_lp, gH, gen, gK])
          (by simp [affSl2_add_ck, affSl2_smul_ck, gH, gen, gK])
          (by simp [affSl2_add_cd, affSl2_smul_cd, gH, gen, gK]))
      rw [heq] at hb
      have hz := hI _ (cartanSub.smul_mem _ (cartanSub.add_mem gH_mem_cartan
        (cartanSub.smul_mem _ gK_mem_cartan))) hb
      simpa [affSl2_smul_lp, affSl2_add_lp, affSl2_zero_lp, gH, gen, gK] using
        congrArg (fun z : AffSl2 => z.lp 0 2) hz
    · rw [Finsupp.notMem_support_iff.mp hn]; rfl
  have h1_zero : ∀ n : ℤ, x.lp n 1 = 0 := fun n => by
    by_cases hn : n ∈ x.lp.support
    · have hb : ⁅gen 0 (-n), x.lp n 1 • gen 1 n⁆ ∈ I := I.lie_mem
        (isolate_mode I 1 x.lp.support (fun k => x.lp k 1) s1_mem n hn)
      have heq : ⁅gen 0 (-n), x.lp n 1 • gen 1 n⁆ =
          x.lp n 1 • (gH - (n : ℂ) • gK) := by
        rw [lie_smul, lie_gen_gen, neg_add_cancel, if_pos rfl, sb01, kf01, mul_one]
        exact congrArg (x.lp n 1 • ·) (AffSl2.ext
          (by simp [affSl2_sub_lp, affSl2_smul_lp, gH, gen, gK])
          (by simp [affSl2_sub_ck, affSl2_smul_ck, gH, gen, gK])
          (by simp [affSl2_sub_cd, affSl2_smul_cd, gH, gen, gK]))
      rw [heq] at hb
      have hz := hI _ (cartanSub.smul_mem _ (cartanSub.sub_mem gH_mem_cartan
        (cartanSub.smul_mem _ gK_mem_cartan))) hb
      simpa [affSl2_smul_lp, affSl2_sub_lp, affSl2_zero_lp, gH, gen, gK] using
        congrArg (fun z : AffSl2 => z.lp 0 2) hz
    · rw [Finsupp.notMem_support_iff.mp hn]; rfl
  have sd2_mem : (∑ n ∈ x.lp.support, ((n : ℂ) * x.lp n 2) • gen 2 n) ∈ I := by
    have hd : ⁅gD, x⁆ ∈ I := I.lie_mem hx
    have heq : ⁅gD, x⁆ = ∑ n ∈ x.lp.support, ((n : ℂ) * x.lp n 2) • gen 2 n := by
      conv_lhs => arg 2; rw [affSl2_decomp x]
      simp only [h0_zero, h1_zero, zero_smul, add_zero, zero_add, lie_add, lie_smul,
        cartan_abelian_raw gD_mem_cartan gK_mem_cartan, lie_self, smul_zero, lie_sum,
        lie_cartan_gen ⟨gD, gD_mem_cartan⟩]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hc : (sl2Wt 2 : ℂ) * gD.lp 0 2 + (n : ℂ) * gD.cd = (n : ℂ) := by simp [gD, sl2Wt]
      rw [hc, smul_smul, mul_comm]
    rwa [heq] at hd
  have h2_zero : ∀ n : ℤ, n ≠ 0 → x.lp n 2 = 0 := fun n hne => by
    by_cases hn : n ∈ x.lp.support
    · have hm := isolate_mode I 2 x.lp.support (fun k => (k : ℂ) * x.lp k 2) sd2_mem n hn
      have hb1 := ideal_lie_right I (gen 0 (-n)) hm
      have he1 : ⁅((n : ℂ) * x.lp n 2) • gen 2 n, gen 0 (-n)⁆ =
          (2 * (n : ℂ) * x.lp n 2) • gen 0 0 := by
        rw [smul_lie, lie_gen_gen, add_neg_cancel, if_pos rfl]
        have hk : kf (Pi.single 2 1) (Pi.single 0 1) = 0 := by simp [kf]
        have hs : sb (Pi.single 2 1) (Pi.single 0 1) = (2 : ℂ) • Pi.single 0 1 := by
          ext i; fin_cases i <;> simp [sb]
        rw [hk, mul_zero, hs]
        refine AffSl2.ext ?_ (by simp [affSl2_smul_ck, gen]) (by simp [affSl2_smul_cd, gen])
        simp only [affSl2_smul_lp, gen, Finsupp.smul_single, smul_smul]
        congr 2; ring
      rw [he1] at hb1
      have hb2 := ideal_lie_right I (gen 1 0) hb1
      have he2 : ⁅(2 * (n : ℂ) * x.lp n 2) • gen 0 0, gen 1 0⁆ =
          (2 * (n : ℂ) * x.lp n 2) • gH := by
        rw [smul_lie, lie_gen_gen, add_zero, if_pos rfl, Int.cast_zero, zero_mul, sb01]; rfl
      rw [he2] at hb2
      have hz := hI _ (cartanSub.smul_mem _ gH_mem_cartan) hb2
      have hmul : 2 * (n : ℂ) * x.lp n 2 = 0 := by
        simpa [affSl2_smul_lp, affSl2_zero_lp, gH, gen] using
          congrArg (fun z : AffSl2 => z.lp 0 2) hz
      exact (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hne))
    · rw [Finsupp.notMem_support_iff.mp hn]; rfl
  exact hI x (fun m a h => by
    fin_cases a
    · exact h0_zero m
    · exact h1_zero m
    · exact h2_zero m (h.resolve_right fun hc => hc rfl)) hx

private noncomputable def affSl2Real : KacMoodyRealization affA1 AffSl2 where
  cartan := cartanSub
  cartan_abelian _ hx _ hy := cartan_abelian_raw hx hy
  cartan_finite := Module.Finite.equiv cartanEquiv.symm
  cartan_finrank := by rw [cartanEquiv.finrank_eq, Module.finrank_fin_fun, affA1_rank]
  simpleRoot := sroot
  simpleCoroot := scoroot
  simpleRoot_linearIndependent := sroot_li
  simpleCoroot_linearIndependent := scoroot_li
  pairing i j := by
    fin_cases i <;> fin_cases j <;>
      simp [sroot, scoroot, wtDual, affA1, affSl2_sub_lp, affSl2_sub_cd, gK, gH, gen]
  e := eGen
  f := fGen
  bracket_h_e h i := by fin_cases i <;> simp [eGen, sroot, wtDual, lie_cartan_gen, sl2Wt]
  bracket_h_f h i := by
    fin_cases i <;>
      (simp only [fGen, sroot, wtDual, LinearMap.coe_mk, AddHom.coe_mk, lie_cartan_gen, sl2Wt]
       congr 1; push_cast; ring)
  bracket_e_f i j := by
    fin_cases i <;> fin_cases j
    · rw [if_pos rfl]; simp only [eGen, fGen, scoroot, lie_gen_gen]
      refine AffSl2.ext ?_ (by simp [affSl2_sub_ck, kf, gK, gH, gen])
        (by simp [affSl2_sub_cd, gK, gH, gen])
      simp only [affSl2_sub_lp, gK, gH, gen, zero_sub, ← Finsupp.single_neg]
      congr 1; ext a; fin_cases a <;> simp [sb]
    · rw [if_neg (Fin.ne_of_val_ne (by norm_num))]; simp only [eGen, fGen, lie_gen_gen]
      have hs : sb (Pi.single 1 1) (Pi.single 1 1) = 0 := by ext a; fin_cases a <;> simp [sb]
      exact AffSl2.ext (by simp [hs, affSl2_zero_lp]) (by simp [affSl2_zero_ck]) rfl
    · rw [if_neg (Fin.ne_of_val_ne (by norm_num))]; simp only [eGen, fGen, lie_gen_gen]
      have hs : sb (Pi.single 0 1) (Pi.single 0 1) = 0 := by ext a; fin_cases a <;> simp [sb]
      exact AffSl2.ext (by simp [hs, affSl2_zero_lp]) (by simp [affSl2_zero_ck]) rfl
    · rw [if_pos rfl]; simp only [eGen, fGen, scoroot, lie_gen_gen]
      refine AffSl2.ext ?_ (by simp [gH, gen]) rfl
      simp only [gH, gen, add_zero]; congr 1; ext a; fin_cases a <;> simp [sb]
  serre_e i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
    · exact ad_gen_cube_gen 1 0 (Or.inr rfl) 1 0
    · exact ad_gen_cube_gen 0 1 (Or.inl rfl) 0 1
  serre_f i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
    · exact ad_gen_cube_gen 0 1 (Or.inl rfl) (-1) 0
    · exact ad_gen_cube_gen 1 0 (Or.inr rfl) 0 (-1)
  generates := affSl2_generates
  radical_trivial := affSl2_radical_trivial

private structure SemiV where
  val : AffSl2

private noncomputable instance : AddCommGroup SemiV where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg SemiV.mk (add_assoc ..)
  zero_add _ := congrArg SemiV.mk (zero_add ..)
  add_zero _ := congrArg SemiV.mk (add_zero ..)
  add_comm _ _ := congrArg SemiV.mk (add_comm ..)
  neg_add_cancel _ := congrArg SemiV.mk (neg_add_cancel ..)
  sub_eq_add_neg _ _ := congrArg SemiV.mk (sub_eq_add_neg ..)
  nsmul_zero _ := congrArg SemiV.mk (zero_smul ..)
  nsmul_succ n _ := congrArg SemiV.mk (succ_nsmul _ n)
  zsmul_zero' _ := congrArg SemiV.mk (zero_smul ..)
  zsmul_succ' n _ := congrArg SemiV.mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := congrArg SemiV.mk (SubNegMonoid.zsmul_neg' n _)

private noncomputable instance : Module ℂ SemiV where
  smul c x := ⟨c • x.val⟩
  one_smul _ := congrArg SemiV.mk (one_smul ..)
  mul_smul _ _ _ := congrArg SemiV.mk (mul_smul ..)
  smul_zero _ := congrArg SemiV.mk (smul_zero ..)
  smul_add _ _ _ := congrArg SemiV.mk (smul_add ..)
  add_smul _ _ _ := congrArg SemiV.mk (add_smul ..)
  zero_smul _ := congrArg SemiV.mk (zero_smul ..)

private noncomputable instance : LieRingModule AffSl2 SemiV where
  bracket x v := ⟨⟨lb x.lp v.val.lp + x.cd • dop v.val.lp, 0, 0⟩⟩
  add_lie x y v := congrArg SemiV.mk <| AffSl2.ext
    (by simp only [affSl2_add_lp, affSl2_add_cd, lb_add_left, add_smul]; abel)
    (zero_add 0).symm (zero_add 0).symm
  lie_add x v w := congrArg SemiV.mk <| AffSl2.ext
    (by change lb x.lp (v.val.lp + w.val.lp) + x.cd • dop (v.val.lp + w.val.lp) = _
        simp only [affSl2_add_lp, lb_add_right, dop_add, smul_add]; abel)
    (zero_add 0).symm (zero_add 0).symm
  leibniz_lie x y v := congrArg SemiV.mk <| AffSl2.ext
    (by
      change lb x.lp (lb y.lp v.val.lp + y.cd • dop v.val.lp) +
          x.cd • dop (lb y.lp v.val.lp + y.cd • dop v.val.lp) =
        (lb (lb x.lp y.lp + x.cd • dop y.lp - y.cd • dop x.lp) v.val.lp +
          (0 : ℂ) • dop v.val.lp) +
        (lb y.lp (lb x.lp v.val.lp + x.cd • dop v.val.lp) +
          y.cd • dop (lb x.lp v.val.lp + x.cd • dop v.val.lp))
      simp only [sub_eq_add_neg, lb_add_left, lb_add_right, lb_neg_left, lb_smul_left,
        lb_smul_right, dop_add, dop_smul, dop_lb, smul_add, zero_smul, add_zero]
      rw [lb_leibniz x.lp y.lp v.val.lp, smul_comm y.cd x.cd]
      abel)
    (zero_add 0).symm (zero_add 0).symm

private noncomputable instance : LieModule ℂ AffSl2 SemiV where
  smul_lie c x v := congrArg SemiV.mk <| AffSl2.ext
    (by change lb (c • x.lp) v.val.lp + (c * x.cd) • dop v.val.lp =
          c • (lb x.lp v.val.lp + x.cd • dop v.val.lp)
        rw [lb_smul_left, mul_smul, smul_add])
    (mul_zero c).symm (mul_zero c).symm
  lie_smul c x v := congrArg SemiV.mk <| AffSl2.ext
    (by change lb x.lp (c • v.val.lp) + x.cd • dop (c • v.val.lp) =
          c • (lb x.lp v.val.lp + x.cd • dop v.val.lp)
        rw [lb_smul_right, dop_smul, smul_comm x.cd c, smul_add])
    (mul_zero c).symm (mul_zero c).symm

private theorem mem_weightSpace_iff {V : Type} [AddCommGroup V] [Module ℂ V]
    [LieRingModule AffSl2 V] [LieModule ℂ AffSl2 V]
    (μ : Module.Dual ℂ cartanSub) (v : V) :
    v ∈ weightSpace cartanSub V μ ↔ ∀ h : cartanSub, ⁅(h : AffSl2), v⁆ = μ h • v := by
  simp [weightSpace, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

private theorem cartan_action_semi (h : cartanSub) (v : SemiV) :
    ⁅(h : AffSl2), v⁆ = ⟨⁅(h : AffSl2), v.val⁆⟩ := by
  refine congrArg SemiV.mk <| AffSl2.ext ?_ (by rw [lie_cartan_raw h.2]) rfl
  have hd : dop h.1.lp = 0 := by
    conv_lhs => arg 1; rw [congrArg AffSl2.lp (isCartan_decomp h.2)]
    simp [affSl2_add_lp, affSl2_smul_lp, gH, gen, gK, gD, dop_single]
  change lb h.1.lp v.val.lp + h.1.cd • dop v.val.lp =
    lb h.1.lp v.val.lp + h.1.cd • dop v.val.lp - v.val.cd • dop h.1.lp
  simp [hd]

private noncomputable def weightSpaceEquiv (μ : Module.Dual ℂ cartanSub) :
    weightSpace cartanSub SemiV μ ≃ₗ[ℂ] weightSpace cartanSub AffSl2 μ where
  toFun v := ⟨v.1.val, (mem_weightSpace_iff μ v.1.val).mpr fun h => by
    have hv := (mem_weightSpace_iff μ v.1).mp v.2 h
    rw [cartan_action_semi] at hv
    exact congrArg SemiV.val hv⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨SemiV.mk x.1, (mem_weightSpace_iff μ (SemiV.mk x.1)).mpr fun h => by
    rw [cartan_action_semi]
    exact congrArg SemiV.mk ((mem_weightSpace_iff μ x.1).mp x.2 h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem weightSpace_affSl2_finite (μ : Module.Dual ℂ cartanSub) :
    Module.Finite ℂ (weightSpace cartanSub AffSl2 μ) := by
  have hmem : ∀ x ∈ weightSpace cartanSub AffSl2 μ,
      (∀ (n : ℤ) (a : Fin 3), x.lp n a ≠ 0 → μ = wtDual (sl2Wt a) n) ∧
      (x.ck ≠ 0 → μ = 0) ∧ (x.cd ≠ 0 → μ = 0) := by
    intro x hx
    have hall := (mem_weightSpace_iff μ x).mp hx
    refine ⟨fun n a hna => LinearMap.ext fun h => ?_,
      fun hck => LinearMap.ext fun h => ?_, fun hcd => LinearMap.ext fun h => ?_⟩
    · have heq := congrArg (fun z : AffSl2 => z.lp n a) (hall h)
      rw [lie_cartan_raw h.2, affSl2_smul_lp] at heq
      have hlhs : ((x.lp.sum fun m v => Finsupp.single m fun b : Fin 3 =>
          ((sl2Wt b : ℂ) * h.1.lp 0 2 + (m : ℂ) * h.1.cd) * v b) n) a =
          wtDual (sl2Wt a) n h * x.lp n a := by
        rw [Finsupp.sum_apply, Finsupp.sum_eq_single n
          (fun m _ hmn => by simp [hmn.symm])
          (fun hns => (hna (by rw [hns]; rfl)).elim),
          Finsupp.single_eq_same]
        rfl
      exact (mul_right_cancel₀ hna (hlhs.symm.trans heq)).symm
    · have heq := congrArg AffSl2.ck (hall h)
      rw [lie_cartan_raw h.2, affSl2_smul_ck] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_right hck
    · have heq := congrArg AffSl2.cd (hall h)
      rw [lie_cartan_raw h.2, affSl2_smul_cd] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_right hcd
  by_cases h0 : μ = 0
  · subst h0
    have hle : weightSpace cartanSub AffSl2 0 ≤ cartanSub.toSubmodule := by
      intro x hx m a hma
      by_contra hne
      have hz : wtDual 0 0 = wtDual (sl2Wt a) m :=
        (LinearMap.ext fun h => by simp [wtDual]).trans ((hmem x hx).1 m a hne)
      rcases wtDual_inj hz with ⟨hp, hq⟩
      rcases hma with hm | ha
      · exact hm hq.symm
      · fin_cases a <;> simp [sl2Wt] at hp ha
    let _ : Module.Finite ℂ cartanSub.toSubmodule := Module.Finite.equiv cartanEquiv.symm
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · by_cases hex : ∃ (a : Fin 3) (n : ℤ), μ = wtDual (sl2Wt a) n
    · rcases hex with ⟨a, n, rfl⟩
      have hle : weightSpace cartanSub AffSl2 (wtDual (sl2Wt a) n) ≤
          Submodule.span ℂ {gen a n} := by
        intro x hx
        rcases hmem x hx with ⟨hlp, hck, hcd⟩
        have xck : x.ck = 0 := by_contra fun h => h0 (hck h)
        have xcd : x.cd = 0 := by_contra fun h => h0 (hcd h)
        have hxa : x = x.lp n a • gen a n := by
          refine AffSl2.ext ?_ (by simp [affSl2_smul_ck, gen, xck])
            (by simp [affSl2_smul_cd, gen, xcd])
          ext m b
          simp only [affSl2_smul_lp, gen, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          by_cases hmn : m = n
          · subst hmn
            by_cases hba : b = a
            · subst hba; simp
            · have hzero : x.lp m b = 0 := by_contra fun hne => by
                rcases wtDual_inj (hlp m b hne) with ⟨hp, _⟩
                exact hba (by fin_cases a <;> fin_cases b <;> simp_all [sl2Wt])
              simp [hzero, hba]
          · have hzero : x.lp m b = 0 := by_contra fun hne =>
              hmn (wtDual_inj (hlp m b hne)).2.symm
            simp [hzero, Ne.symm hmn]
        rw [hxa]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact Module.Finite.of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective hle)
    · have hbot : weightSpace cartanSub AffSl2 μ = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rcases hmem x hx with ⟨hlp, hck, hcd⟩
        refine AffSl2.ext ?_ (by_contra fun h => h0 (hck h)) (by_contra fun h => h0 (hcd h))
        ext m a
        exact by_contra fun h => hex ⟨a, m, hlp m a h⟩
      rw [hbot]
      infer_instance

private theorem semi_gen_cube_zero (a : Fin 3) (ha : a = 0 ∨ a = 1) (m : ℤ) (v : SemiV) :
    ((LieModule.toEnd ℂ AffSl2 SemiV (gen a m)) ^ 3) v = 0 := by
  have act : ∀ w : SemiV, ⁅gen a m, w⁆ = ⟨⟨lb (gen a m).lp w.val.lp, 0, 0⟩⟩ := fun w =>
    congrArg SemiV.mk <| AffSl2.ext
      (by change lb _ _ + (0 : ℂ) • _ = _; simp) rfl rfl
  simp only [pow_succ, pow_zero, Module.End.mul_apply, Module.End.one_apply,
    LieModule.toEnd_apply_apply, act]
  refine congrArg SemiV.mk <| AffSl2.ext ?_ rfl rfl
  change lb (gen a m).lp (lb (gen a m).lp (lb (gen a m).lp v.val.lp)) = 0
  induction v.val.lp using Finsupp.induction_linear with
  | zero => simp [lb_zero_right]
  | add p q hp hq => simp [lb_add_right, hp, hq]
  | single n u => simp [gen, lb_single, sb_nilp_three a ha]

private theorem semi_integrable : IsIntegrableModule affSl2Real SemiV := by
  refine ⟨?_, fun i v => ⟨3, ?_⟩, fun i v => ⟨3, ?_⟩⟩
  · rw [eq_top_iff]
    intro v _
    have hK0 : SemiV.mk gK ∈ weightSpace cartanSub SemiV 0 :=
      (mem_weightSpace_iff 0 (SemiV.mk gK)).mpr fun h => by
        rw [cartan_action_semi, cartan_abelian_raw h.2 gK_mem_cartan, LinearMap.zero_apply,
          zero_smul]; rfl
    have hD0 : SemiV.mk gD ∈ weightSpace cartanSub SemiV 0 :=
      (mem_weightSpace_iff 0 (SemiV.mk gD)).mpr fun h => by
        rw [cartan_action_semi, cartan_abelian_raw h.2 gD_mem_cartan, LinearMap.zero_apply,
          zero_smul]; rfl
    have hgw : ∀ (a : Fin 3) (n : ℤ),
        SemiV.mk (gen a n) ∈ weightSpace cartanSub SemiV (wtDual (sl2Wt a) n) :=
      fun a n => (mem_weightSpace_iff _ (SemiV.mk (gen a n))).mpr fun h => by
        rw [cartan_action_semi, lie_cartan_gen]; rfl
    let S := ⨆ μ : Module.Dual ℂ cartanSub, weightSpace cartanSub SemiV μ
    let emb : AffSl2 →ₗ[ℂ] SemiV :=
      { toFun := SemiV.mk, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hv : v = emb v.val := rfl
    rw [hv, affSl2_decomp v.val, map_add, map_add, map_smul, map_smul, map_sum]
    refine S.add_mem
      (S.add_mem (S.smul_mem (v.val.ck) (Submodule.mem_iSup_of_mem 0 hK0))
        (S.smul_mem (v.val.cd) (Submodule.mem_iSup_of_mem 0 hD0)))
      (S.sum_mem fun n _ => ?_)
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    exact S.add_mem
      (S.add_mem (S.smul_mem (v.val.lp n 0) (Submodule.mem_iSup_of_mem _ (hgw 0 n)))
        (S.smul_mem (v.val.lp n 1) (Submodule.mem_iSup_of_mem _ (hgw 1 n))))
      (S.smul_mem (v.val.lp n 2) (Submodule.mem_iSup_of_mem _ (hgw 2 n)))
  · fin_cases i
    exacts [semi_gen_cube_zero 1 (Or.inr rfl) 1 v, semi_gen_cube_zero 0 (Or.inl rfl) 0 v]
  · fin_cases i
    exacts [semi_gen_cube_zero 0 (Or.inl rfl) (-1) v, semi_gen_cube_zero 1 (Or.inr rfl) 0 v]

private theorem semi_sameChar : HasSameCharacter affSl2Real SemiV AffSl2 :=
  ⟨fun μ =>
    let _ : Module.Finite ℂ (weightSpace cartanSub AffSl2 μ) := weightSpace_affSl2_finite μ
    Module.Finite.equiv (weightSpaceEquiv μ).symm,
   weightSpace_affSl2_finite,
   fun μ => (weightSpaceEquiv μ).finrank_eq⟩

private theorem affSl2_center_eq (z : AffSl2) (hz : ∀ x : AffSl2, ⁅x, z⁆ = 0) :
    z = z.ck • gK := by
  have hH0 := congrArg AffSl2.lp (hz gH)
  rw [lie_gH_left, affSl2_zero_lp] at hH0
  have h01 : ∀ n : ℤ, z.lp n 0 = 0 ∧ z.lp n 1 = 0 := fun n => by
    by_cases hn : n ∈ z.lp.support
    · have hfn : ((z.lp.sum fun m v => Finsupp.single m ![2 * v 0, -2 * v 1, (0 : ℂ)]) n) =
          ![2 * z.lp n 0, -2 * z.lp n 1, 0] := by
        rw [Finsupp.sum_apply, Finsupp.sum_eq_single n (fun m _ hmn => by simp [hmn.symm])
          (fun h => (Finsupp.mem_support_iff.mp hn h).elim), Finsupp.single_eq_same]
      have h0 : 2 * z.lp n 0 = 0 := by
        have := congr_fun (Finsupp.ext_iff.mp hH0 n) 0; rwa [hfn] at this
      have h1 : -2 * z.lp n 1 = 0 := by
        have := congr_fun (Finsupp.ext_iff.mp hH0 n) 1; rwa [hfn] at this
      exact ⟨(mul_eq_zero.mp h0).resolve_left two_ne_zero,
        (mul_eq_zero.mp h1).resolve_left (by norm_num : (-2 : ℂ) ≠ 0)⟩
    · rw [Finsupp.notMem_support_iff.mp hn]; exact ⟨rfl, rfl⟩
  have h2 : ∀ n : ℤ, z.lp n 2 = 0 := fun n => by
    by_cases hn : n ∈ z.lp.support
    · have he1 := congrArg (fun w : AffSl2 => w.lp n 0) (hz (gen 0 0))
      simp only [affSl2_lie_lp, affSl2_zero_lp, gen, zero_smul, add_zero, dop_single,
        Int.cast_zero, Finsupp.single_zero, smul_zero, sub_zero] at he1
      unfold lb at he1
      rw [Finsupp.sum_single_index (by simp [sb_zero_left]), Finsupp.sum_apply,
        Finsupp.sum_eq_single n (fun m _ hmn => by simp [zero_add, hmn.symm])
          (fun h => (Finsupp.mem_support_iff.mp hn h).elim), zero_add,
          Finsupp.single_eq_same] at he1
      have hmul : -2 * z.lp n 2 = 0 := by simpa [sb] using he1
      exact (mul_eq_zero.mp hmul).resolve_left (by norm_num : (-2 : ℂ) ≠ 0)
    · rw [Finsupp.notMem_support_iff.mp hn]; rfl
  have hlp0 : z.lp = 0 := by
    ext n a; fin_cases a; exacts [(h01 n).1, (h01 n).2, h2 n]
  have hzd : z.cd = 0 := by
    have he0 := congrArg (fun w : AffSl2 => w.lp 1 1) (hz (gen 1 1))
    simp only [affSl2_lie_lp, affSl2_zero_lp, hlp0, lb_zero_right, dop_zero, smul_zero,
      add_zero, zero_sub, gen, dop_single] at he0
    exact neg_eq_zero.mp (by simpa using he0)
  exact AffSl2.ext (by simp [hlp0, affSl2_smul_lp, gK])
    (by simp [affSl2_smul_ck, gK]) (by simp [hzd, affSl2_smul_cd, gK])

private theorem not_iso_semi_affSl2 : ¬ Nonempty (SemiV ≃ₗ⁅ℂ, AffSl2⁆ AffSl2) := by
  rintro ⟨φ⟩
  let vK : SemiV := ⟨gK⟩
  let vD : SemiV := ⟨gD⟩
  have hK_ann : ∀ x : AffSl2, ⁅x, vK⁆ = 0 := fun x =>
    congrArg SemiV.mk <| AffSl2.ext
      (by change lb x.lp 0 + x.cd • dop 0 = 0; simp [lb_zero_right, dop_zero])
      rfl rfl
  have hD_ann : ∀ x : AffSl2, ⁅x, vD⁆ = 0 := fun x =>
    congrArg SemiV.mk <| AffSl2.ext
      (by change lb x.lp 0 + x.cd • dop 0 = 0; simp [lb_zero_right, dop_zero])
      rfl rfl
  have hφK : φ vK = (φ vK).ck • gK :=
    affSl2_center_eq (φ vK) fun x => by
      have h := φ.map_lie (x := x) (m := vK); rw [hK_ann, map_zero] at h; exact h.symm
  have hφD : φ vD = (φ vD).ck • gK :=
    affSl2_center_eq (φ vD) fun x => by
      have h := φ.map_lie (x := x) (m := vD); rw [hD_ann, map_zero] at h; exact h.symm
  set a : ℂ := (φ vK).ck
  set b : ℂ := (φ vD).ck
  have hrel : φ (b • vK - a • vD) = 0 := by
    rw [map_sub, map_smul, map_smul, hφK, hφD, smul_smul, smul_smul, mul_comm b a, sub_self]
  have hvec : b • vK - a • vD = 0 := φ.injective (hrel.trans (map_zero φ).symm)
  have ha0 : a = 0 := by
    have hd : (b • vK - a • vD).val.cd = 0 := congrArg (fun v : SemiV => v.val.cd) hvec
    change b * 0 - a * 1 = 0 at hd
    have : -a = 0 := by simpa using hd
    exact neg_eq_zero.mp this
  have hvK0 : vK = 0 := φ.injective (by rw [hφK, ha0, zero_smul, map_zero])
  exact one_ne_zero (congrArg (fun v : SemiV => v.val.ck) hvK0)

private theorem not_main : ¬ (type_of% @OMA.S_mo_440009.main) := fun h =>
  not_iso_semi_affSl2 (h 2 affA1 affA1_isAffineGCM AffSl2 affSl2Real SemiV
    semi_integrable semi_sameChar)

end MO440009Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440009.main) :=
  MO440009Proof.not_main
