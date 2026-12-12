import OMAStatements.S_mo_375916
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open OMA.S_mo_375916 MeasureTheory Finset Real Filter
namespace Noisy
variable {X A B : Type} [MeasurableSpace X] [Fintype A] [Fintype B]
variable {μ : Measure X} [IsProbabilityMeasure μ] {P : A → X → ℝ}
lemma single (p : Channel P) (a : A) (x : X) : P a x ≤ 1 :=
  (single_le_sum (f := fun i => P i x) (fun i _ => p.2.1 i x) (mem_univ a)).trans_eq (p.2.2 x)

lemma intP (p : Channel P) (a : A) : Integrable (P a) μ := by
  apply Integrable.of_bound (p.1 a).aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (p.2.1 a x)]; exact single p a x

lemma intL (p : Channel P) (a : A) : Integrable (fun x => P a x * log (P a x)) μ := by
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 1) Real.continuous_mul_log.continuousOn
  exact Integrable.of_bound (Real.continuous_mul_log.measurable.comp (p.1 a)).aestronglyMeasurable c
    (Eventually.of_forall fun x => hc _ ⟨p.2.1 a x,single p a x⟩)

lemma block {T : X → X} (hT : Measurable T) (p : Channel P) (n : ℕ) : Channel (words T P n) := by
  classical
  refine ⟨fun w => ?_,fun w x => prod_nonneg fun i _ => p.2.1 _ _,fun x => ?_⟩
  · exact Finset.measurable_prod _ fun i _ => (p.1 _).comp (hT.iterate _)
  · unfold words
    rw [← Fintype.prod_sum (fun (i : Fin n) a => P a ((T^[i.val]) x))]
    simp [p.2.2]


lemma avg (p : Channel P) : ∑ a, (∫ x, P a x ∂μ) = 1 := by
  rw [← integral_finsetSum _ (fun a _ => intP p a)]
  simp [p.2.2]

lemma gibbs (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    a * log b - a * log a ≤ b - a := by
  rcases ha.eq_or_lt with h|h
  · simpa [← h] using hb.le
  have e := log_le_sub_one_of_pos (div_pos hb h)
  rw [log_div hb.ne' h.ne'] at e
  have g := mul_le_mul_of_nonneg_left e h.le
  rw [mul_sub a (b/a), mul_div_cancel₀ _ h.ne', mul_one] at g
  linarith

lemma cross (p : Channel P) (r : A → ℝ) (hr : ∀ a, 0 < r a) (hs : ∑ a, r a = 1) :
    info μ P ≤ ∫ x, ∑ a, (P a x * log (P a x) - P a x * log (r a)) ∂μ := by
  have e := sum_le_sum (s := univ) fun a _ =>
    gibbs (∫ x, P a x ∂μ) (r a) (integral_nonneg (p.2.1 a)) (hr a)
  rw [sum_sub_distrib, sum_sub_distrib, hs, avg p] at e
  unfold info
  rw [integral_finsetSum (f := fun a x => P a x * log (P a x) - P a x * log (r a))
    univ (fun a _ => (intL p a).sub ((intP p a).mul_const _))]
  have g (a) := integral_sub (intL (μ := μ) p a) ((intP (μ := μ) p a).mul_const (log (r a)))
  simp only [g, integral_mul_const, sum_sub_distrib]
  linarith

lemma quantBound [DecidableEq B] (F : X → B) (p : Channel P) (q : Channel (deterministic F))
    {U : A → X → ℝ} (u : Channel U) (up : ∀ a x, 0 < U a x)
    {C : ℝ} (hc : 0 < C) (dom : ∀ x y, F x = F y → ∀ a, P a x ≤ C * U a y) :
    info μ P ≤ info μ (deterministic F) + log C := by
  let r (a : A) := ∫ x, U a x ∂μ
  let s (b : B) := ∫ x, deterministic F b x ∂μ
  have hr (a) : 0 < r a := by
    apply lt_of_le_of_ne (integral_nonneg (u.2.1 a))
    intro h
    have h' := (integral_eq_zero_iff_of_nonneg (u.2.1 a) (intP u a)).mp h.symm
    obtain ⟨x,hx⟩ := h'.exists
    exact (up a x).ne' hx
  have hs : ∀ᵐ x ∂μ, 0 < s (F x) := by
    have h : ∀ᵐ x ∂μ, ∀ b, F x = b → 0 < s b := by
      apply eventually_all.mpr
      intro b
      rcases (show 0 ≤ s b from integral_nonneg (q.2.1 b)).eq_or_lt with e|e
      · filter_upwards [(integral_eq_zero_iff_of_nonneg (q.2.1 b) (intP q b)).mp e.symm] with x hx
        intro hxb
        simp [deterministic,hxb] at hx
      exact Eventually.of_forall fun _ _ => e
    exact h.mono fun x hx => hx _ rfl
  let cost := fun x => ∑ b, deterministic F b x * log (s b)
  have ci : Integrable cost μ := integrable_finsetSum _ fun b _ => (intP q b).mul_const _
  have ce : info μ (deterministic F) + log C = ∫ x, log C - cost x ∂μ := by
    have ez (b : B) (x : X) : deterministic F b x * log (deterministic F b x) = 0 := by
      unfold deterministic
      split <;> simp
    rw [integral_sub (integrable_const _) ci]
    unfold cost
    rw [integral_finsetSum _ (fun b _ => (intP q b).mul_const _)]
    simp [info, ez, integral_mul_const, s]
    ring
  rw [ce]
  refine (cross p r hr (avg u)).trans (integral_mono_ae ?_ ((integrable_const _).sub ci) ?_)
  · exact integrable_finsetSum _ fun a _ => (intL p a).sub ((intP p a).mul_const _)
  filter_upwards [hs] with x hx
  have e : cost x = log (s (F x)) := by simp [cost, deterministic, ite_mul]
  rw [e]
  calc
    _ ≤ ∑ a, P a x * (log C - log (s (F x))) := by
      apply sum_le_sum
      intro a _
      rcases (p.2.1 a x).eq_or_lt with h|h
      · simp [← h]
      have le : P a x * s (F x) ≤ C * r a := by
        unfold r s
        rw [← integral_const_mul, ← integral_const_mul]
        apply integral_mono ((intP q _).const_mul _) ((intP u _).const_mul _)
        intro y
        change P a x * deterministic F (F x) y ≤ C * U a y
        unfold deterministic
        split
        · rename_i hy
          simpa using dom x y hy.symm a
        · rw [mul_zero]
          exact mul_nonneg hc.le (u.2.1 a y)
      have l := Real.log_le_log (mul_pos h hx) le
      rw [log_mul h.ne' hx.ne', log_mul hc.ne' (hr a).ne'] at l
      nlinarith only [mul_le_mul_of_nonneg_left l h.le]
    _ = _ := by rw [← sum_mul, p.2.2, one_mul]

lemma crisp [DecidableEq B] {F : X → B} (hf : ∀ b, MeasurableSet {x | F x = b}) :
    Channel (deterministic F) := by
  refine ⟨fun b => Measurable.ite (hf b) measurable_const measurable_const, ?_, ?_⟩
  · intro b x
    unfold deterministic
    split <;> simp
  · intro x
    simp [deterministic]

lemma compare {T : X → X} (hT : Measurable T) (p : Channel P)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (F : X → B),
      (∀ b, MeasurableSet {x | F x = b}) ∧
      ∀ n : ℕ, info μ (words T P n) ≤ info μ (words T (deterministic F) n) + n * ε := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card A : ℝ) / ε)
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  let δ := (N : ℝ)⁻¹
  let c := 1 + Fintype.card A * δ
  have hd : 0 < δ := inv_pos.mpr hn
  have hc : 0 < c := by unfold c; positivity
  have hlog : log c ≤ ε := by
    apply (log_le_sub_one_of_pos hc).trans
    dsimp only [c,δ]
    rw [add_comm, add_sub_cancel_right, ← div_eq_mul_inv]
    exact ((div_lt_iff₀ hn).mpr (by linarith [(div_lt_iff₀ he).mp hN])).le
  let U := fun a x => (P a x + δ) / c
  have up (a x) : 0 < U a x := div_pos (add_pos_of_nonneg_of_pos (p.2.1 _ _) hd) hc
  have u : Channel U := by
    refine ⟨fun a => ((p.1 a).add_const δ).div_const c, fun a x => (up a x).le, ?_⟩
    intro x
    unfold U
    rw [← sum_div, sum_add_distrib, p.2.2, sum_const, card_univ, nsmul_eq_mul]
    exact div_self hc.ne'
  let F (x : X) (a : A) : Fin (N+1) :=
    ⟨⌊P a x * N⌋₊, Nat.lt_succ_of_le (by
      have h := Nat.floor_mono (mul_le_mul_of_nonneg_right (single p a x) hn.le)
      simpa using h)⟩
  have hf (b : A → Fin (N+1)) : MeasurableSet {x | F x = b} := by
    simp only [funext_iff, Fin.ext_iff, F]
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro a
    exact measurableSet_eq_fun (Nat.measurable_floor.comp ((p.1 a).mul_const _)) measurable_const
  have dom (x y) (eq : F x = F y) (a) : P a x ≤ c * U a y := by
    have e : ⌊P a x * N⌋₊ = ⌊P a y * N⌋₊ := congrArg Fin.val (congrFun eq a)
    have t := Nat.lt_floor_add_one (P a x * N)
    rw [e] at t
    unfold U
    rw [mul_div_cancel₀ _ hc.ne']
    apply le_of_mul_le_mul_right _ hn
    rw [add_mul, show δ * (N:ℝ) = 1 from inv_mul_cancel₀ hn.ne']
    linarith [Nat.floor_le (mul_nonneg (p.2.1 a y) hn.le)]
  refine ⟨_,inferInstance,inferInstance,F,hf,fun n => ?_⟩
  let G := fun x (i : Fin n) => F ((T^[i.val]) x)
  have hw : words T (deterministic F) n = deterministic G := by
    funext w x
    by_cases e : G x = w
    · subst w
      simp [words, deterministic, G]
    · rw [deterministic, if_neg e]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp e
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  have q := block hT (crisp hf) n
  rw [hw] at q ⊢
  have du (x y) (e : G x = G y) (w : Fin n → A) : words T P n w x ≤ c^n * words T U n w y := by
    have l := prod_le_prod (s := univ) (fun i _ => p.2.1 (w i) ((T^[i.val]) x))
      (fun i _ => dom _ _ (congrFun e i) (w i))
    simpa [prod_mul_distrib, words] using l
  refine (quantBound G (block hT p n) q (block hT u n)
    (fun a x => prod_pos fun i _ => up _ _) (pow_pos hc n) du).trans ?_
  rw [log_pow]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hlog (by positivity)) _

end Noisy

theorem OMA.solution : type_of% @OMA.S_mo_375916.main := by
  intro X m μ h T hT
  refine ⟨fun A _ P p _ he => Noisy.compare hT p he, ?_⟩
  intro b
  constructor
  · exact fun h B _ _ F hf => h B _ (Noisy.crisp hf)
  intro bound A inst P p ε he
  obtain ⟨B,fb,db,F,hf,hc⟩ := Noisy.compare (μ := μ) hT p (half_pos he)
  obtain ⟨n,hn,h⟩ := bound B F hf (ε/2) (half_pos he)
  refine ⟨n,hn,(hc n).trans ?_⟩
  linarith
