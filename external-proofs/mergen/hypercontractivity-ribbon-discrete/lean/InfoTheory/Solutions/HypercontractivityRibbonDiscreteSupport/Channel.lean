import InfoTheory.Problems.HypercontractivityRibbonDiscrete
import Mathlib.Analysis.MeanInequalities

open scoped BigOperators
open InfoTheory.Problems.HypercontractivityRibbonDiscrete

namespace InfoTheory.HypercontractivityRibbonDiscreteSupport

variable {m : ℕ}
variable (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)

noncomputable def qscJoint [Nonempty (Fin m)] : ProbDist (Fin m × Fin m) :=
  (qarySC m hm α h0 h1).joint ProbDist.uniform

noncomputable def qscApply (f : Fin m → ℝ) (y : Fin m) : ℝ :=
  ∑ x : Fin m, (qarySC m hm α h0 h1).trans x y * f x

theorem qsc_symm (x y : Fin m) :
    (qarySC m hm α h0 h1).trans x y = (qarySC m hm α h0 h1).trans y x := by
  by_cases h : x = y
  · subst y
    rfl
  · simp [qarySC, h, Ne.symm h]

variable [Nonempty (Fin m)]

theorem qscJoint_fst (x : Fin m) :
    (qscJoint hm h0 h1).fst.pmf x = ((ProbDist.uniform : ProbDist (Fin m))).pmf x := by
  change ∑ y, ProbDist.uniform.pmf x * (qarySC m hm α h0 h1).trans x y = _
  rw [← Finset.mul_sum, DMC.sum_one, mul_one]

theorem qscJoint_snd (y : Fin m) :
    (qscJoint hm h0 h1).snd.pmf y = ((ProbDist.uniform : ProbDist (Fin m))).pmf y := by
  change ∑ x, ProbDist.uniform.pmf x * (qarySC m hm α h0 h1).trans x y = _
  simp only [ProbDist.uniform]
  simp_rw [qsc_symm hm h0 h1 _ y]
  rw [← Finset.mul_sum, DMC.sum_one, mul_one]

omit [Nonempty (Fin m)] in
theorem qscApply_nonneg (f : Fin m → ℝ) (hf : ∀ x, 0 ≤ f x) (y : Fin m) :
    0 ≤ qscApply hm h0 h1 f y :=
  Finset.sum_nonneg fun x _ => mul_nonneg ((qarySC m hm α h0 h1).nonneg x y) (hf x)

omit [Nonempty (Fin m)] in
theorem qscApply_eq (f : Fin m → ℝ) (y : Fin m) :
    qscApply hm h0 h1 f y =
      α / ((m : ℝ) - 1) * (∑ x, f x) + (1 - α - α / ((m : ℝ) - 1)) * f y := by
  classical
  unfold qscApply
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
  rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
  have hy : (qarySC m hm α h0 h1).trans y y = 1 - α := by simp [qarySC]
  rw [hy]
  have hs : ∑ x ∈ Finset.univ.erase y, (qarySC m hm α h0 h1).trans x y * f x =
      ∑ x ∈ Finset.univ.erase y, α / ((m : ℝ) - 1) * f x := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [qarySC, Ne.symm (Finset.ne_of_mem_erase hx)]
  rw [hs]
  ring

omit [Nonempty (Fin m)] in
theorem qscApply_twoValued (f : Fin m → ℝ) (hf : IsTwoValued f) :
    IsTwoValued (qscApply hm h0 h1 f) := by
  rcases hf with ⟨a, b, hab⟩
  let c := α / ((m : ℝ) - 1)
  let d := 1 - α - c
  refine ⟨c * (∑ x, f x) + d * a, c * (∑ x, f x) + d * b, ?_⟩
  intro x
  rcases hab x with ha | hb
  · exact Or.inl (by rw [qscApply_eq hm h0 h1, ha])
  · exact Or.inr (by rw [qscApply_eq hm h0 h1, hb])

theorem qscJoint_bilinear (f g : Fin m → ℝ) :
    (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) =
      ∑ y, ProbDist.uniform.pmf y * qscApply hm h0 h1 f y * g y := by
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  unfold qscApply
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  change ProbDist.uniform.pmf x * (qarySC m hm α h0 h1).trans x y * f x * g y =
    ProbDist.uniform.pmf y * ((qarySC m hm α h0 h1).trans x y * f x) * g y
  simp only [ProbDist.uniform]
  ring

noncomputable def uniformNorm (p : ℝ) (f : Fin m → ℝ) : ℝ :=
  (∑ x, ProbDist.uniform.pmf x * (f x) ^ p) ^ (1 / p)

private theorem weightedHolder {ι : Type*} [Fintype ι]
    (w f g : ι → ℝ) {q r : ℝ} (hqr : q.HolderConjugate r)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ i, w i * f i * g i ≤
      (∑ i, w i * (f i) ^ q) ^ (1 / q) * (∑ i, w i * (g i) ^ r) ^ (1 / r) := by
  let F i := (w i) ^ (1 / q) * f i
  let G i := (w i) ^ (1 / r) * g i
  have hi := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := F) (g := G) hqr
    (fun i _ => mul_nonneg (Real.rpow_nonneg (hw i) _) (hf i))
    (fun i _ => mul_nonneg (Real.rpow_nonneg (hw i) _) (hg i))
  have hq : 1 < q := hqr.lt
  have hr : 1 < r := hqr.symm.lt
  have hsum : 1 / q + 1 / r = 1 := by simpa only [one_div] using hqr.inv_add_inv_eq_one
  have heq (i : ι) : F i * G i = w i * f i * g i := by
    dsimp [F, G]
    by_cases h : w i = 0
    · rw [h, Real.zero_rpow (div_ne_zero one_ne_zero (ne_of_gt (lt_trans zero_lt_one hq)))]
      simp
    · calc
        _ = ((w i) ^ (1 / q) * (w i) ^ (1 / r)) * f i * g i := by ring
        _ = _ := by rw [← Real.rpow_add (lt_of_le_of_ne (hw i) (Ne.symm h)), hsum, Real.rpow_one]
  have hF (i : ι) : (F i) ^ q = w i * (f i) ^ q := by
    dsimp [F]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _) (hf i), ← Real.rpow_mul (hw i),
      div_mul_cancel₀ _ (ne_of_gt (lt_trans zero_lt_one hq)), Real.rpow_one]
  have hG (i : ι) : (G i) ^ r = w i * (g i) ^ r := by
    dsimp [G]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _) (hg i), ← Real.rpow_mul (hw i),
      div_mul_cancel₀ _ (ne_of_gt (lt_trans zero_lt_one hr)), Real.rpow_one]
  simpa only [heq, hF, hG] using hi

theorem bilinear_iff (p q : ℝ) (hq : 1 < q)
    (F G : (Fin m → ℝ) → Prop)
    (hDual : ∀ f, F f → G (fun y => (qscApply hm h0 h1 f y) ^ (q - 1))) :
    (∀ f g : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) → F f → G g →
      (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
        (∑ x, (qscJoint hm h0 h1).fst.pmf x * (f x) ^ p) ^ (1 / p) *
        (∑ y, (qscJoint hm h0 h1).snd.pmf y * (g y) ^ (q / (q - 1))) ^
          (1 / (q / (q - 1)))) ↔
      ∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) → F f →
        uniformNorm q (qscApply hm h0 h1 f) ≤ uniformNorm p f := by
  let r := q / (q - 1)
  have hqr : q.HolderConjugate r := (Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hrq : (q - 1) * r = q := by dsimp [r]; field_simp
  have hinv : 1 / q + 1 / r = 1 := by simpa only [one_div] using hqr.inv_add_inv_eq_one
  constructor
  · intro h f hf htwo
    let v := qscApply hm h0 h1 f
    let g y := (v y) ^ (q - 1)
    have hv : ∀ y, 0 ≤ v y := qscApply_nonneg hm h0 h1 f hf
    have hg : ∀ y, 0 ≤ g y := fun y => Real.rpow_nonneg (hv y) _
    have hgtwo : G g := hDual f htwo
    let A := ∑ y, ProbDist.uniform.pmf y * (v y) ^ q
    have hA : 0 ≤ A := Finset.sum_nonneg fun y _ =>
      mul_nonneg (ProbDist.uniform.nonneg y) (Real.rpow_nonneg (hv y) _)
    change A ^ (1 / q) ≤ uniformNorm p f
    rcases hA.eq_or_lt with hzero | hpos
    · rw [← hzero, Real.zero_rpow (div_ne_zero one_ne_zero hq0.ne')]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
        mul_nonneg (ProbDist.uniform.nonneg x) (Real.rpow_nonneg (hf x) _)) _
    have ht := h f g hf hg htwo hgtwo
    have hprod (y : Fin m) :
        ProbDist.uniform.pmf y * (v y) * g y = ProbDist.uniform.pmf y * (v y) ^ q := by
      dsimp [g]
      rw [mul_assoc]
      by_cases hy : v y = 0
      · simp [hy, Real.zero_rpow hq0.ne']
      · congr 1
        conv_lhs => lhs; rw [← Real.rpow_one (v y)]
        rw [← Real.rpow_add (lt_of_le_of_ne (hv y) (Ne.symm hy)), show 1 + (q - 1) = q by ring]
    have hpower (y : Fin m) : (g y) ^ r = (v y) ^ q := by
      dsimp [g]
      rw [← Real.rpow_mul (hv y), hrq]
    change (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
      _ * (∑ y, (qscJoint hm h0 h1).snd.pmf y * (g y) ^ r) ^ (1 / r) at ht
    simp only [qscJoint_bilinear, qscJoint_fst, qscJoint_snd] at ht
    change (∑ y, ProbDist.uniform.pmf y * v y * g y) ≤
      uniformNorm p f * (∑ y, ProbDist.uniform.pmf y * (g y) ^ r) ^ (1 / r) at ht
    simp only [hprod, hpower] at ht
    change A ≤ uniformNorm p f * A ^ (1 / r) at ht
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hpos (1 / r))
    rwa [← Real.rpow_add hpos, hinv, Real.rpow_one]
  · intro h f g hf hg htwo _
    change (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
      _ * (∑ y, (qscJoint hm h0 h1).snd.pmf y * (g y) ^ r) ^ (1 / r)
    simp only [qscJoint_bilinear, qscJoint_fst, qscJoint_snd]
    exact (weightedHolder _ _ _ hqr ProbDist.uniform.nonneg
      (qscApply_nonneg hm h0 h1 f hf) hg).trans <|
      mul_le_mul_of_nonneg_right (h f hf htwo) <|
        Real.rpow_nonneg (Finset.sum_nonneg fun y _ =>
          mul_nonneg (ProbDist.uniform.nonneg y) (Real.rpow_nonneg (hg y) _)) _

/-- Restricted bilinear tests are exactly contraction on the restricted inputs. -/
theorem twoValuedTest_iff (p q : ℝ) (hq : 1 < q) :
    passesTwoValuedHCTest (qscJoint hm h0 h1) p q ↔
      ∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) → IsTwoValued f →
        uniformNorm q (qscApply hm h0 h1 f) ≤ uniformNorm p f := by
  refine bilinear_iff hm h0 h1 p q hq IsTwoValued IsTwoValued ?_
  intro f hf
  rcases qscApply_twoValued hm h0 h1 f hf with ⟨a, b, hab⟩
  exact ⟨a ^ (q - 1), b ^ (q - 1),
    fun y => (hab y).imp (congrArg fun t : ℝ => t ^ (q - 1))
      (congrArg fun t : ℝ => t ^ (q - 1))⟩

/-- Unrestricted bilinear tests are exactly the nonnegative operator norm bound. -/
theorem fullTest_iff (p q : ℝ) (hq : 1 < q) :
    (∀ f g : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
        (∑ x, (qscJoint hm h0 h1).fst.pmf x * (f x) ^ p) ^ (1 / p) *
        (∑ y, (qscJoint hm h0 h1).snd.pmf y * (g y) ^ (q / (q - 1))) ^
          (1 / (q / (q - 1)))) ↔
      ∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) →
        uniformNorm q (qscApply hm h0 h1 f) ≤ uniformNorm p f := by
  simpa only [true_implies] using
    (bilinear_iff hm h0 h1 p q hq (fun _ => True) (fun _ => True) (by simp))

end InfoTheory.HypercontractivityRibbonDiscreteSupport
