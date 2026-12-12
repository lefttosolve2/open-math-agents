import OMAReductions.R_arxiv_2606_30287_R2

/-!
## Mean exceedance with two large weights and a dispersed complement

Let a critical subset have total weight `p`. If it contains two distinct weights
at least `p²+d` and the squared weights outside sum to at most `d²/p`, the
strict tail has probability at least `p`. This works at every `0 < p < 1`.
If either of the two bits is selected, failure requires the independent
outside sum to fall below its mean by at least `d`. The two-bit event has
probability `p(2-p)`. Cantelli bounds the outside failure probability by
`(1-p)/(2-p)`. The residual hypotheses separate the absence of a suitable
pair from excessive variance outside the critical subset.

For the product-moment induction see @Ico-NLE's parent reduction (#42953).
The single-coordinate summation argument is adapted from @pmaster (#170243).
-/

namespace WeightedBernoulliCriticalPair

open Finset

/-- The product Bernoulli law has mass one. A centered linear statistic has
mean zero and variance equal to the sum of its coordinate variances.
The product-space induction is adapted from @Ico-NLE's merged
`arxiv-2606.30287.R2`, theorem `strict_of_coordinate`. -/
theorem bernoulli_moments {m : ℕ} (p : ℝ) (u : Fin m → ℝ) :
    let A := fun (x : Fin m → Bool) => ∏ i, if x i then p else 1-p
    let Z := fun (x : Fin m → Bool) => ∑ i, u i * ((if x i then (1:ℝ) else 0)-p)
    (∑ x, A x) = 1 ∧ (∑ x, A x * Z x) = 0 ∧
      (∑ x, A x * (Z x)^2) = p*(1-p)*(∑ i, (u i)^2) := by
  classical
  let atom {m : ℕ} (r : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
    ∏ i, if x i then r i else 1-r i
  let E {m : ℕ} (r : Fin m → ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, atom r x * f x
  let z {m : ℕ} (w r : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
    ∑ i, w i * ((if x i then 1 else 0) - r i)
  have splitE {m : ℕ} (r : Fin (m+1) → ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      E r f = (1-r 0)*E (fun i => r i.succ) (fun x => f (Fin.cons false x)) +
        r 0*E (fun i => r i.succ) (fun x => f (Fin.cons true x)) := by
    unfold E atom
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc, Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _
  have Ec {m : ℕ} (r : Fin m → ℝ) (c : ℝ) : E r (fun _ => c) = c := by
    induction m with
    | zero => simp [E, atom, Finset.univ_unique]
    | succ m ih => rw [splitE, ih]; ring
  have Ea {m : ℕ} (r : Fin m → ℝ) (f g : (Fin m → Bool) → ℝ) :
      E r (fun x => f x + g x) = E r f + E r g := by simp [E, mul_add, Finset.sum_add_distrib]
  have Em {m : ℕ} (r : Fin m → ℝ) (c : ℝ) (f : (Fin m → Bool) → ℝ) :
      E r (fun x => c*f x) = c*E r f := by
    unfold E
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have zcons {m : ℕ} (w r : Fin (m+1) → ℝ) (v : Bool) (x : Fin m → Bool) :
      z w r (Fin.cons v x) = w 0*((if v then 1 else 0)-r 0) +
        z (fun i => w i.succ) (fun i => r i.succ) x := by simp [z, Fin.sum_univ_succ]
  have moments {m : ℕ} (w r : Fin m → ℝ) :
      E r (z w r) = 0 ∧ E r (fun x => (z w r x)^2) = ∑ i, (w i)^2*r i*(1-r i) := by
    induction m with
    | zero => simp [E, z]
    | succ m ih =>
      let W := fun i : Fin m => w i.succ
      let R := fun i : Fin m => r i.succ
      obtain ⟨mean,var⟩ := ih W R
      have lin (c : ℝ) : E R (fun x => c+z W R x) = c := by rw [Ea, Ec,mean,add_zero]
      have quad (c : ℝ) : E R (fun x => (c+z W R x)^2) = c^2 + ∑ i, (W i)^2*R i*(1-R i) := by
        simp_rw [show ∀ y : ℝ, (c+y)^2 = c^2+(2*c)*y+y^2 by intro; ring]
        rw [Ea, Ea, Ec, Em, mean, var]; ring
      constructor
      · rw [splitE]; simp only [zcons, Bool.false_eq_true, if_false, if_true]
        change (1-r 0)*E R (fun x => _+z W R x) + r 0*E R (fun x => _+z W R x) = 0
        rw [lin,lin]; ring
      · rw [splitE, Fin.sum_univ_succ]; simp only [zcons, Bool.false_eq_true, if_false, if_true]
        change (1-r 0)*E R (fun x => (_+z W R x)^2) + r 0*E R (fun x => (_+z W R x)^2) = _
        rw [quad,quad]; dsimp only [R,W]; ring
  have norm := Ec (fun _ : Fin m => p) 1
  have mv := moments u (fun _ => p)
  refine ⟨?_, mv.1, mv.2.trans ?_⟩
  · simpa only [E, atom, mul_one] using norm
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

end WeightedBernoulliCriticalPair

namespace WeightedBernoulliCriticalPair

open Finset

/-- One-sided Cantelli bound for a finite centered law. The variance certificate
is left in multiplicative form so it also covers zero variance and endpoint bounds. -/
theorem cantelliBound {α : Type*} [Fintype α] (atom Z : α → ℝ)
    {c d : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 < d)
    (hn : ∀ x, 0 ≤ atom x) (mass : ∑ x, atom x = 1)
    (mean : ∑ x, atom x * Z x = 0)
    (var : (1-c)*(∑ x, atom x*(Z x)^2) ≤ c*d^2) :
    (∑ x, atom x*(if Z x ≤ -d then (1:ℝ) else 0)) ≤ c := by
  have hc' : 0 ≤ 1-c := sub_nonneg.mpr hc1
  let P := fun x : α => (c*d - (1-c)*Z x)^2
  have point (x : α) :
      (if Z x ≤ -d then (1:ℝ) else 0)*d^2 ≤ P x := by
    by_cases h : Z x ≤ -d
    · have hz := mul_le_mul_of_nonneg_left h hc'
      have hdist : d ≤ c*d - (1-c)*Z x := by nlinarith only [hz]
      simpa [h, P] using pow_le_pow_left₀ hd.le hdist 2
    · simpa [h, P] using sq_nonneg (c*d-(1-c)*Z x)
  have htotal := sum_le_sum (s := (univ : Finset α))
    (fun x _ => mul_le_mul_of_nonneg_left (point x) (hn x))
  have hleft : (∑ x, atom x * ((if Z x ≤ -d then (1:ℝ) else 0)*d^2)) =
      (∑ x, atom x*(if Z x ≤ -d then (1:ℝ) else 0))*d^2 := by
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    ring
  have hright : (∑ x, atom x * P x) =
      (c*d)^2 + (1-c)^2 * (∑ x, atom x*(Z x)^2) := by
    calc
      _ = ∑ x, ((c*d)^2 * atom x - 2*(c*d)*(1-c) * (atom x*Z x)
          + (1-c)^2 * (atom x*(Z x)^2)) := by
        apply sum_congr rfl
        intro i _
        dsimp [P]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, mass, mean]
        ring
  rw [hleft, hright] at htotal
  have hvar := mul_le_mul_of_nonneg_left var hc'
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd)).mp
  apply htotal.trans
  nlinarith only [hvar]

/-- When either designated weight was selected, a strict-tail failure forces the
centered load outside the designated set down by at least the margin. -/
theorem twoWeightFailure {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m))
    {a b : Fin m} (ha : a ∈ S) (hb : b ∈ S) {p d : ℝ}
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (inside : ∑ i ∈ S, w i = p)
    (hwa : p^2 + d ≤ w a) (hwb : p^2 + d ≤ w b) (x : Fin m → Bool)
    (picked : x a = true ∨ x b = true)
    (failure : ¬(∑ i ∈ S, if x i then 0 else w i) <
        ∑ i ∈ Sᶜ, if x i then w i else 0) :
    (∑ i, (if i ∈ S then 0 else w i)*((if x i then (1:ℝ) else 0)-p)) ≤ -d := by
  classical
  have win : p^2+d ≤ ∑ i ∈ S, if x i then w i else 0 := by
    have single (i : Fin m) (hi : i ∈ S) (hxi : x i = true) :
        w i ≤ ∑ j ∈ S, if x j then w j else 0 := by
      have h := single_le_sum (s := S) (f := fun j => if x j then w j else 0)
        (fun j _ => by split <;> simp [hw]) hi
      simpa [hxi] using h
    rcases picked with h | h
    · exact hwa.trans (single a ha h)
    · exact hwb.trans (single b hb h)
  have splitS : (∑ i ∈ S, if x i then w i else 0) +
      (∑ i ∈ S, if x i then 0 else w i) = p := by
    rw [← sum_add_distrib, ← inside]
    apply sum_congr rfl
    intro i _
    cases x i <;> simp
  have outside : ∑ i ∈ Sᶜ, w i = 1-p := by
    have h := sum_add_sum_compl S w
    rw [total, inside] at h
    linarith
  have center : (∑ i, (if i ∈ S then 0 else w i)*((if x i then (1:ℝ) else 0)-p)) =
      (∑ i ∈ Sᶜ, if x i then w i else 0) - (1-p)*p := by
    rw [← outside, sum_mul, ← sum_sub_distrib]
    rw [← sum_add_sum_compl S (fun i => (if i ∈ S then 0 else w i)*
      ((if x i then (1:ℝ) else 0)-p))]
    have zero : (∑ i ∈ S, (if i ∈ S then 0 else w i)*((if x i then (1:ℝ) else 0)-p)) = 0 :=
      sum_eq_zero (fun _ hi => by simp [hi])
    rw [zero, zero_add]
    apply sum_congr rfl
    intro i hi
    have hn := Finset.mem_compl.mp hi
    cases x i <;> simp [hn]
    ring
  rw [center]
  have h := le_of_not_gt failure
  nlinarith only [win, splitS, h]

end WeightedBernoulliCriticalPair

namespace WeightedBernoulliCriticalPair

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/170243
/-- Coordinate integration from @pmaster, `arxiv-2606.30287.R2.H1.R1`, PR #170243.
The present reduction targets another branch and reproduces this helper locally. -/
private theorem integrate_coord {m : ℕ} (s : ℝ) (c : Fin m)
    (G : (Fin m → Bool) → ℝ)
    (hG : ∀ (x : Fin m → Bool) (v : Bool), G (Function.update x c v) = G x) :
    (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) =
        s * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * G x ∧
    (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x c then 0 else 1) * G x)) =
        (1-s) * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * G x := by
  have hσ : Function.Involutive
      (fun x : Fin m → Bool => Function.update x c (!(x c))) := by
    intro x
    funext i
    by_cases h : i = c <;> simp [h]
  have wt : ∀ x : Fin m → Bool, x c = true →
      s * (∏ i, if Function.update x c (!(x c)) i then s else 1-s) =
        (1-s) * ∏ i, if x i then s else 1-s := by
    intro x hx
    have e1 : (∏ i, if Function.update x c (!(x c)) i then s else 1-s) =
        (if Function.update x c (!(x c)) c then s else 1-s) *
          ∏ i ∈ Finset.univ.erase c, if Function.update x c (!(x c)) i then s else 1-s :=
      (Finset.mul_prod_erase Finset.univ
        (fun i => if Function.update x c (!(x c)) i then s else 1-s) (Finset.mem_univ c)).symm
    have e2 : (∏ i, if x i then s else 1-s) =
        (if x c then s else 1-s) * ∏ i ∈ Finset.univ.erase c, if x i then s else 1-s :=
      (Finset.mul_prod_erase Finset.univ
        (fun i => if x i then s else 1-s) (Finset.mem_univ c)).symm
    have h2 : (∏ i ∈ Finset.univ.erase c, if Function.update x c (!(x c)) i then s else 1-s) =
        ∏ i ∈ Finset.univ.erase c, if x i then s else 1-s := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ c := Finset.ne_of_mem_erase hi
      rw [Function.update_apply, if_neg hne]
    have f1 : (if Function.update x c (!(x c)) c then s else 1-s) = 1-s := by
      simp [hx]
    have f2 : (if x c then s else 1-s) = s := by
      simp [hx]
    rw [e1, e2, h2, f1, f2]
    ring
  have hB : (∑ x : Fin m → Bool,
        s * ((∏ i, if x i then s else 1-s) * ((if x c then 0 else 1) * G x))) =
      ∑ x : Fin m → Bool,
        (1-s) * ((∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) := by
    symm
    apply Fintype.sum_bijective (fun x : Fin m → Bool => Function.update x c (!(x c)))
      hσ.bijective
    intro x
    have hGx : G (Function.update x c (!(x c))) = G x := hG x _
    by_cases hx : x c = true
    · have h1 : Function.update x c (!(x c)) c = false := by simp [hx]
      have e := wt x hx
      show (1-s) * ((∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) =
        s * ((∏ i, if Function.update x c (!(x c)) i then s else 1-s) *
          ((if Function.update x c (!(x c)) c then 0 else 1) *
            G (Function.update x c (!(x c)))))
      rw [hGx, h1, if_pos hx, if_neg Bool.false_ne_true]
      linear_combination (-(G x)) * e
    · have hx0 : x c = false := by simpa using hx
      have h1 : Function.update x c (!(x c)) c = true := by simp [hx0]
      show (1-s) * ((∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) =
        s * ((∏ i, if Function.update x c (!(x c)) i then s else 1-s) *
          ((if Function.update x c (!(x c)) c then 0 else 1) *
            G (Function.update x c (!(x c)))))
      rw [h1, if_neg hx, if_pos rfl]
      ring
  have hsum : (∑ x : Fin m → Bool,
        (∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) +
      (∑ x : Fin m → Bool,
        (∏ i, if x i then s else 1-s) * ((if x c then 0 else 1) * G x)) =
      ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * G x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x c = true
    · rw [if_pos hx, if_pos hx]
      ring
    · rw [if_neg hx, if_neg hx]
      ring
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hB
  constructor
  · linear_combination s * hsum - hB
  · linear_combination (1-s) * hsum + hB


/-- Two selected-coordinate tests are independent of any statistic of the other coordinates. -/
theorem either_factor {m : ℕ} (p : ℝ) (a b : Fin m) (hab : a ≠ b)
    (F : (Fin m → Bool) → ℝ)
    (hA : ∀ x v, F (Function.update x a v) = F x)
    (hB : ∀ x v, F (Function.update x b v) = F x) :
    (∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      ((if x a = true ∨ x b = true then (1:ℝ) else 0) * F x)) =
    p*(2-p) * ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) * F x := by
  have ha := (integrate_coord p a F hA).1
  have hb := (integrate_coord p b F hB).1
  let G := fun x : Fin m → Bool => (if x b then (1:ℝ) else 0) * F x
  have hi : ∀ x v, G (Function.update x a v) = G x := by
    intro x v
    simp only [G, Function.update_of_ne hab.symm, hA]
  have hsecond := (integrate_coord p a G hi).2
  dsimp only [G] at hsecond
  rw [hb] at hsecond
  calc
    _ = (∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) * ((if x a then 1 else 0)*F x)) +
        ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
          ((if x a then 0 else 1) * ((if x b then 1 else 0) * F x)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      by_cases h₁ : x a = true <;> by_cases h₂ : x b = true <;> simp [h₁, h₂]
    _ = _ := by rw [ha,hsecond]; ring

/-- Changing a coordinate with zero weight preserves the centered load. -/
theorem centered_update {m : ℕ} (p : ℝ) (u : Fin m → ℝ) (c : Fin m) (hc : u c = 0)
    (x : Fin m → Bool) (v : Bool) :
    (∑ i, u i * ((if Function.update x c v i then (1:ℝ) else 0)-p)) =
      ∑ i, u i * ((if x i then (1:ℝ) else 0)-p) := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i = c
  · subst i
    simp [hc]
  · rw [Function.update_of_ne hi]

end WeightedBernoulliCriticalPair

namespace WeightedBernoulliCriticalPair

open Finset

/-- A lower bound for the strict Bernoulli tail from two coordinates of a critical
subset and the variance V of the complementary sum. -/
theorem two_weight_lower_bound {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m))
    {a b : Fin m} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) {p d : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (inside : ∑ i ∈ S, w i = p)
    (hwa : p^2 + d ≤ w a) (hwb : p^2 + d ≤ w b) :
    let V := p*(1-p)*(∑ i ∈ Sᶜ, (w i)^2)
    p*(2-p)*(d^2/(d^2+V)) ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) <
        ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  classical
  let u (i : Fin m) : ℝ := if i ∈ S then 0 else w i
  let A (x : Fin m → Bool) : ℝ := ∏ i, if x i then p else 1-p
  let Z (x : Fin m → Bool) : ℝ := ∑ i, u i * ((if x i then (1:ℝ) else 0)-p)
  let B (x : Fin m → Bool) : ℝ := if Z x ≤ -d then 1 else 0
  let V := p*(1-p)*(∑ i ∈ Sᶜ, (w i)^2)
  have hv0 : 0 ≤ V := mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hp1.le))
    (sum_nonneg (fun i _ => sq_nonneg _))
  have hden : 0 < d^2 + V := add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) hv0
  let c := V / (d^2 + V)
  have hcomp : 1-c = d^2/(d^2+V) := by
    dsimp [c]
    field_simp [hden.ne']
    ring
  have h0 : 0 ≤ c := div_nonneg hv0 hden.le
  have h1 : c ≤ 1 := (div_le_iff₀ hden).2 (by linarith [sq_nonneg d])
  have hA (x) : 0 ≤ A x := Finset.prod_nonneg (fun i _ => by
    split <;> linarith)
  obtain ⟨mass, mean, moment⟩ := bernoulli_moments p u
  change (∑ x, A x) = 1 at mass
  change (∑ x, A x * Z x) = 0 at mean
  change (∑ x, A x * (Z x)^2) = p*(1-p)*(∑ i, (u i)^2) at moment
  have hu : (∑ i, (u i)^2) = ∑ i ∈ Sᶜ, (w i)^2 := by
    rw [← sum_add_sum_compl S (fun i => (u i)^2)]
    have inner : (∑ i ∈ S, (u i)^2) = 0 := sum_eq_zero (fun i hi => by simp [u, hi])
    rw [inner, zero_add]
    exact sum_congr rfl (fun i hi => by simp [u, Finset.mem_compl.mp hi])
  have hvar : (1-c)*(∑ x, A x * (Z x)^2) ≤ c*d^2 := by
    rw [moment, hu, hcomp]
    change d^2/(d^2+V) * V ≤ V/(d^2+V) * d^2
    exact le_of_eq (by ring)
  have bad : (∑ x, A x * B x) ≤ c :=
    cantelliBound A Z h0 h1 hd hA mass mean hvar
  have good : 1-c ≤ ∑ x, A x * (1-B x) := by
    simp_rw [mul_sub, mul_one]
    rw [sum_sub_distrib, mass]
    linarith
  have inv (i : Fin m) (hi : i ∈ S) (x : Fin m → Bool) (v : Bool) :
      1 - B (Function.update x i v) = 1 - B x := by
    have hz := centered_update p u i (show u i = 0 by simp [u,hi]) x v
    change Z (Function.update x i v) = Z x at hz
    simp only [B, hz]
  have joint := either_factor p a b hab (fun x => 1-B x) (inv a ha) (inv b hb)
  change (∑ x, A x * ((if x a = true ∨ x b = true then (1:ℝ) else 0) * (1-B x))) =
    p*(2-p)*(∑ x, A x * (1-B x)) at joint
  calc
    p*(2-p)*(d^2/(d^2+V)) = p*(2-p)*(1-c) := by rw [hcomp]
    _ ≤ p*(2-p)*(∑ x, A x*(1-B x)) :=
      mul_le_mul_of_nonneg_left good (mul_nonneg hp.le (by linarith))
    _ = _ := joint.symm
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hA x)
      by_cases e : x a = true ∨ x b = true
      · by_cases win : (∑ i ∈ S, if x i then 0 else w i) <
            ∑ i ∈ Sᶜ, if x i then w i else 0
        · simp [e, win, B]; split <;> norm_num
        · have low : Z x ≤ -d := twoWeightFailure w S ha hb hw total inside hwa hwb x e win
          simp [e, win, B, low]
      · simp only [if_neg e, zero_mul]
        split <;> norm_num

/-- The explicit diffuseness criterion that suffices at the target probability. -/
theorem two_weights_suffice {m : ℕ} (w : Fin m → ℝ) (S : Finset (Fin m))
    {a b : Fin m} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) {p d : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (inside : ∑ i ∈ S, w i = p)
    (hwa : p^2 + d ≤ w a) (hwb : p^2 + d ≤ w b)
    (diffuse : p * (∑ i ∈ Sᶜ, (w i)^2) ≤ d^2) :
    p ≤ ∑ x : Fin m → Bool, (∏ i, if x i then p else 1-p) *
      (if (∑ i ∈ S, if x i then 0 else w i) <
        ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  classical
  have v := two_weight_lower_bound w S ha hb hab hp hp1 hd hw total inside hwa hwb
  apply le_trans _ v
  let Q := ∑ i ∈ Sᶜ, (w i)^2
  have hQ : 0 ≤ Q := sum_nonneg (fun i _ => sq_nonneg _)
  have hden : 0 < d^2 + p*(1-p)*Q :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hd)
      (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hp1.le)) hQ)
  change p ≤ p*(2-p)*(d^2/(d^2+p*(1-p)*Q))
  rw [← mul_div_assoc, le_div_iff₀ hden]
  have scaled := mul_le_mul_of_nonneg_left diffuse (mul_nonneg hp.le (sub_nonneg.mpr hp1.le))
  change p*(1-p)*(p*Q) ≤ p*(1-p)*d^2 at scaled
  linarith only [scaled]

end WeightedBernoulliCriticalPair

namespace OMA.R_arxiv_2606_30287_R2_H2_R1

open Finset

/-- At most one member of the critical set exceeds its squared total weight. -/
def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → min (w a) (w b) ≤ s^2) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

/-- Two exceed that threshold, but their margin is too small relative to the outside variance. -/
def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ s^2 < min (w a) (w b)) →
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → s^2 < min (w a) (w b) →
          (min (w a) (w b) - s^2)^2 < s * (∑ j ∈ Sᶜ, (w j)^2)) →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H2 := by
  classical
  intro single spread m w hm hw ht S
  dsimp only
  intro lo hi far light nodom partners packed size
  let p := ∑ i ∈ S, w i
  by_cases large : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ p^2 < min (w a) (w b)
  · by_cases thin : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ p^2 < min (w a) (w b) ∧
          p * (∑ j ∈ Sᶜ, (w j)^2) ≤ (min (w a) (w b) - p^2)^2
    · obtain ⟨a, ha, b, hb, hab, hpos, hvar⟩ := thin
      apply WeightedBernoulliCriticalPair.two_weights_suffice w S ha hb hab
        (p := p) (d := min (w a) (w b) - p^2)
      · dsimp [p]; linarith
      · dsimp [p]; linarith
      · exact sub_pos.mpr hpos
      · exact fun i => (hw i).le
      · exact ht
      · rfl
      · linarith [min_le_left (w a) (w b)]
      · linarith [min_le_right (w a) (w b)]
      · exact hvar
    · apply spread m w hm hw ht S lo hi far light nodom partners packed size large
      intro a ha b hb hn hpos
      exact lt_of_not_ge (fun v => thin ⟨a,ha,b,hb,hn,hpos,v⟩)
  · apply single m w hm hw ht S lo hi far light nodom partners packed size
    intro a ha b hb hn
    exact le_of_not_gt (fun v => large ⟨a,ha,b,hb,hn,v⟩)

end OMA.R_arxiv_2606_30287_R2_H2_R1
