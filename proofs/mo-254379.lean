import OMAStatements.S_mo_254379
import Mathlib

/-!
# A two-coordinate fit with an attained global optimum

Strict convexity of exp detects nonconstant distances without a limit in
the variance parameter. Fit each cluster by least squares in the two
coordinates, then minimize over the finite set of assignments.
-/

namespace OMA.S_mo_254379
open Finset Real

variable {ι : Type} {s : Finset ι}

lemma total (s : Finset ι) (f : ι → ℝ) :
    (s.card : ℝ) * avg s f = ∑ i ∈ s, f i := by
  by_cases h : s.Nonempty
  · have hp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr h
    unfold avg
    field_simp
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma between (hs : s.Nonempty) (f : ι → ℝ) {a b : ℝ}
    (h : ∀ i ∈ s, a ≤ f i ∧ f i ≤ b) : a ≤ avg s f ∧ avg s f ≤ b := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  constructor <;> rw [← mul_le_mul_iff_right₀ hp, total]
  · simpa [nsmul_eq_mul] using sum_le_sum (fun i hi => (h i hi).1)
  · simpa [nsmul_eq_mul] using sum_le_sum (fun i hi => (h i hi).2)

lemma nonnegMean (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) : 0 ≤ avg s f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

lemma jensen (hs : s.Nonempty) (f : ι → ℝ) :
    avg s f ≤ log (avg s fun i => exp (f i)) ∧
    (log (avg s fun i => exp (f i)) = avg s f → ∀ i ∈ s, f i = avg s f) := by
  let m := avg s f
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hx : 0 < avg s (fun i => exp (f i)) := div_pos (sum_pos (fun i _ => exp_pos _) hs) hp
  let z i := (f i - m + 1) * exp m
  have eq : ∑ i ∈ s, z i = s.card * exp m := by
    unfold z
    rw [← sum_mul, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    unfold m
    rw [total]
    ring
  have lo (i : ι) (_ : i ∈ s) : z i ≤ exp (f i) := by
    have H := mul_le_mul_of_nonneg_right (add_one_le_exp (f i - m)) (exp_pos m).le
    rw [← exp_add, sub_add_cancel] at H
    exact H
  constructor
  · rw [← exp_le_exp, exp_log hx, ← mul_le_mul_iff_right₀ hp, total]
    exact eq ▸ sum_le_sum lo
  · intro e i hi
    by_contra h
    have gt : z i < exp (f i) := by
      have H := mul_lt_mul_of_pos_right
        (add_one_lt_exp (sub_ne_zero.mpr h)) (exp_pos m)
      rw [← exp_add, sub_add_cancel] at H
      exact H
    have r := sum_lt_sum lo ⟨i,hi,gt⟩
    rw [eq, ← total, ← exp_log hx, e] at r
    exact (lt_irrefl _ r)

lemma logInterval (hs : s.Nonempty) (f : ι → ℝ) {a b : ℝ}
    (h : ∀ i ∈ s, a ≤ f i ∧ f i ≤ b) :
    a ≤ log (avg s fun i => exp (f i)) ∧ log (avg s fun i => exp (f i)) ≤ b := by
  have H := between hs (fun i => exp (f i))
    (fun i hi => And.intro (exp_le_exp.mpr (h i hi).1) (exp_le_exp.mpr (h i hi).2))
  simpa only [log_exp] using And.intro (log_le_log (exp_pos _) H.1)
    (log_le_log ((exp_pos _).trans_le H.1) H.2)

end OMA.S_mo_254379

namespace OMA.S_mo_254379
open Finset Real

variable {n k : ℕ} {G : Fin n → Fin n → Prop} {L : ℝ}

lemma limits (hr : ∀ v, (roots G v).Nonempty)
    (hd : ∀ v, ∀ x ∈ roots G v, depth G v x ≤ L) (v : Fin n) :
    (0 ≤ (feature G v).1 ∧ (feature G v).1 ≤ L) ∧
    0 ≤ (feature G v).2 ∧
    ((feature G v).2 = 0 ↔ ∃! d : ℝ, ∀ x ∈ roots G v, depth G v x = d) := by
  have h (i) (hi : i ∈ roots G v) : 0 ≤ depth G v i ∧ depth G v i ≤ L :=
    ⟨Nat.cast_nonneg _, hd _ _ hi⟩
  have l := logInterval (hr v) _ h
  have r := logInterval (hr v) (fun i => -depth G v i) (a := -L) (b := 0)
    (fun i hi => ⟨neg_le_neg (h i hi).2, neg_nonpos.mpr (h i hi).1⟩)
  have hj := jensen (hr v) (depth G v)
  have hk := (jensen (hr v) (fun i => -depth G v i)).1
  have en : avg (roots G v) (fun i => -depth G v i) = -avg (roots G v) (depth G v) := by
    simp [avg, sum_neg_distrib, neg_div]
  rw [en] at hk
  simp only [feature]
  refine ⟨⟨by linarith, by linarith⟩, by linarith [hj.1], ?_⟩
  constructor
  · intro e
    have c := hj.2 (by linarith [hj.1])
    refine ⟨_,c,?_⟩
    intro z hz
    obtain ⟨i,hi⟩ := hr v
    exact (hz i hi).symm.trans (c i hi)
  · rintro ⟨d,hc,_⟩
    have const (f : ℝ → ℝ) :
        avg (roots G v) (fun i => f (depth G v i)) = f d := by
      have hp : 0 < ((roots G v).card : ℝ) := by exact_mod_cast card_pos.mpr (hr v)
      rw [← mul_right_inj' hp.ne', total]
      simpa [nsmul_eq_mul] using sum_congr (s₁ := roots G v) rfl
        (fun i hi => congrArg f (hc i hi))
    rw [const exp, const (fun x => exp (-x)), log_exp, log_exp, add_neg_cancel]

lemma leastSq {ι : Type} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    ∑ i ∈ s, (f i - avg s f)^2 ≤ ∑ i ∈ s, (f i - c)^2 := by
  have eq : (∑ i ∈ s, (f i - c)^2) =
      (∑ i ∈ s, (f i - avg s f)^2) + s.card * (avg s f - c)^2 := by
    have e : ∑ i ∈ s, (f i - avg s f) = 0 := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,total,sub_self]
    calc
      _ = ∑ i ∈ s, ((f i - avg s f)^2 + (avg s f - c)^2 +
          2*(avg s f - c)*(f i - avg s f)) := by
        apply sum_congr rfl
        intros
        ring
      _ = _ := by rw [sum_add_distrib,← mul_sum,e,mul_zero,add_zero,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [eq]
  exact le_add_of_nonneg_right (by positivity)

lemma splitLoss (a : Fin n → Fin k) (c : Fin k → ℝ × ℝ) :
    loss G a c = ∑ j, ∑ v ∈ cluster a j,
      (((feature G v).1 - (c j).1)^2 + ((feature G v).2 - (c j).2^2)^2) := by
  unfold loss
  rw [← sum_fiberwise univ a]
  refine sum_congr rfl fun j _ => sum_congr rfl ?_
  intro i hi
  rw [(mem_filter.mp hi).2]

end OMA.S_mo_254379

open OMA.S_mo_254379 Real Finset

theorem OMA.solution : type_of% @OMA.S_mo_254379.main := by
  intro n G L hL hr hd
  have h := limits hr hd
  have best (k) (a : Fin n → Fin k) : valid L (fit G a) ∧
      ∀ c, loss G a (fit G a) ≤ loss G a c := by
    constructor
    · intro j
      unfold fit
      refine ⟨?_, ?_, sqrt_nonneg _⟩
      · exact nonnegMean _ _ (fun v => (h v).1.1)
      · by_cases hv : (cluster a j).Nonempty
        · exact (between hv (fun v => (feature G v).1) (fun v _ => (h v).1)).2
        · simpa [not_nonempty_iff_eq_empty.mp hv,avg] using hL
    · intro c
      rw [splitLoss,splitLoss]
      apply sum_le_sum
      intro j _
      have hv := nonnegMean (cluster a j) (fun v => (feature G v).2) (fun v => (h v).2.1)
      simp only [fit,Real.sq_sqrt hv,sum_add_distrib]
      exact add_le_add (leastSq _ _ _) (leastSq _ _ _)
  refine ⟨best,?_,?_⟩
  · intro k hk
    obtain ⟨a,_,ha⟩ := exists_min_image univ (fun a : Fin n → Fin k => loss G a (fit G a))
      ⟨fun _ => ⟨0,hk⟩, mem_univ _⟩
    exact ⟨a,(best k a).1,fun b c => (ha b (mem_univ b)).trans ((best k b).2 c)⟩
  · constructor
    · intro hs
      refine ⟨id, fun v => ((feature G v).1,0), ?_, fun _ => rfl, ?_⟩
      · intro j
        exact ⟨(h j).1.1,(h j).1.2,le_rfl⟩
      · apply sum_eq_zero
        intro v _
        simp [(h v).2.2.mpr (hs v)]
    · rintro ⟨a,c,_,hz,h0⟩ v
      apply (h v).2.2.mp
      unfold loss at h0
      have e := (sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h0 v (mem_univ v)
      rw [hz, zero_pow (by decide : 2 ≠ 0), sub_zero] at e
      nlinarith [sq_nonneg ((feature G v).1 - (c (a v)).1)]
