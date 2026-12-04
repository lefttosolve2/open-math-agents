import OMAStatements.S_mo_210007

namespace OMA.X_mo_210007
open OMA.S_mo_210007
open Filter Finset MeasureTheory ProbabilityTheory AntiPath AntiStream
open scoped Topology ENNReal
noncomputable section

section Stationary

open AntiStationary

private theorem stationary_characterization {l m a v : ℝ}
    (hl : 0 < l) (hm : 0 < m) (ha : 0 < a) (hv : 0 < v) (p : ℕ → ℝ) :
    Stationary l m a v p ↔ l < m + a ∧ p = law l m a v := by
  have hb : 0 < m + a := by positivity
  have hv' : 0 < v + l := by positivity
  have hr : 0 < rho l m a := div_pos hl hb
  have ht : 0 < theta l a v := div_pos ha hv'
  have hrmul : rho l m a * (m + a) = l := div_mul_cancel₀ _ hb.ne'
  have htmul : theta l a v * (v + l) = a := div_mul_cancel₀ _ hv'.ne'
  constructor
  · intro hp
    have base : p 2 * (m + a) = p 1 * l := by
      linarith [hp.balance.at_zero, hp.balance.at_one]
    have step (k : ℕ) : p (k+2) * (m+a) = p (k+1) * l := by
      induction k with
      | zero => exact base
      | succ k ih =>
        have hk := hp.balance.interior k
        change p (k+3) * (m+a) = p (k+2) * l
        linarith
    have tail (k : ℕ) : p (k+1) = p 1 * rho l m a ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        change p (k+2) = p 1 * rho l m a ^ (k+1)
        apply (mul_left_inj' hb.ne').mp
        rw [step k, ih, pow_succ]
        linear_combination -(p 1 * rho l m a ^ k) * hrmul
    have head : p 0 = p 1 * theta l a v := by
      apply (mul_left_inj' hv'.ne').mp
      rw [hp.balance.at_zero]
      linear_combination -(p 1) * htmul
    have hp1 : 0 < p 1 := by
      refine lt_of_le_of_ne (hp.nonneg 1) ?_
      intro hz
      have hh : p = 0 := by
        funext k
        cases k with
        | zero => rw [head, ← hz]; simp
        | succ k => rw [tail k, ← hz]; simp
      have hone : HasSum (0 : ℕ → ℝ) 1 := hh ▸ hp.mass
      simpa using hone.tsum_eq
    have hρ : rho l m a < 1 := by
      by_contra! h
      have hlim : Tendsto (fun k : ℕ => p (k+1)) atTop (𝓝 0) :=
        ((summable_nat_add_iff 1).2 hp.mass.summable).tendsto_atTop_zero
      have hev : ∀ᶠ k : ℕ in atTop, p (k+1) < p 1 :=
        hlim.eventually (gt_mem_nhds hp1)
      rcases hev.exists with ⟨k, hk⟩
      exact (not_lt_of_ge (by
        rw [tail k]
        exact le_mul_of_one_le_right hp1.le (one_le_pow₀ h))) hk
    have hZ : 0 < Z l m a v := add_pos ht (one_div_pos.mpr (sub_pos.mpr hρ))
    have Htail := (hasSum_geometric_of_lt_one hr.le hρ).mul_left (p 1)
    have Htail' : HasSum (fun k : ℕ => p (k+1)) (p 1 * (1 - rho l m a)⁻¹) :=
      Htail.congr_fun tail
    have Hmass := (hasSum_nat_add_iff 1).1 Htail'
    have heq : p 1 * (1 - rho l m a)⁻¹ + p 0 = 1 := by
      simpa using Hmass.unique hp.mass
    rw [head] at heq
    have hp1' : p 1 = 1 / Z l m a v := by
      apply (eq_div_iff hZ.ne').2
      unfold Z
      rw [one_div]
      linarith only [heq]
    refine ⟨(div_lt_one hb).mp hρ, ?_⟩
    funext k
    cases k with
    | zero =>
      rw [head, hp1', law]
      ring
    | succ k =>
      rw [tail k, hp1', law]
      ring
  · rintro ⟨h, rfl⟩
    have hρ : rho l m a < 1 := (div_lt_one hb).mpr h
    have hZ : 0 < Z l m a v := add_pos ht (one_div_pos.mpr (sub_pos.mpr hρ))
    have htail := (hasSum_geometric_of_lt_one hr.le hρ).div_const (Z l m a v)
    have htail' : HasSum (fun k => law l m a v (k+1))
        ((1 - rho l m a)⁻¹ / Z l m a v) := htail
    have hmass := (hasSum_nat_add_iff 1).1 htail'
    have hsum : (1 - rho l m a)⁻¹ / Z l m a v +
        law l m a v 0 = 1 := by
      rw [law, ← add_div, add_comm, ← one_div]
      exact div_self hZ.ne'
    refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩⟩
    · intro k
      cases k with
      | zero => exact div_nonneg ht.le hZ.le
      | succ k => exact div_nonneg (pow_nonneg hr.le _) hZ.le
    · simpa [hsum] using hmass
    · simp only [law, pow_zero]
      field_simp
      linarith
    · simp only [law, pow_zero, pow_one]
      field_simp
      linarith
    · intro k
      change rho l m a ^ (k+1) / Z l m a v * (m+a+l) =
        rho l m a ^ k / Z l m a v * l +
        rho l m a ^ (k+2) / Z l m a v * (m+a)
      simp only [div_mul_eq_mul_div, ← add_div]
      apply congrArg (fun x : ℝ => x / Z l m a v)
      have h1 : rho l m a ^ (k+1) = rho l m a ^ k * rho l m a := pow_succ _ k
      have h2 : rho l m a ^ (k+2) = rho l m a ^ k * rho l m a * rho l m a := by
        rw [pow_succ _ (k+1), h1]
      rw [h2, h1]
      linear_combination (rho l m a ^ k * (1 - rho l m a)) * hrmul

private theorem stationary_flux {l m a v : ℝ}
    (hl : 0 < l) (hm : 0 < m) (ha : 0 < a) (hv : 0 < v) (p : ℕ → ℝ)
    (hp : Stationary l m a v p) :
    AntiFlux.removed l a p + AntiFlux.completed m p = l ∧
    AntiFlux.removed l a p / (AntiFlux.removed l a p + AntiFlux.completed m p) =
      AntiFlux.deletionFraction l m a v := by
  obtain ⟨h, rfl⟩ := (stationary_characterization hl hm ha hv p).mp hp
  have hb : 0 < m+a := by positivity
  have hv' : 0 < v+l := by positivity
  have hr : 0 < rho l m a := div_pos hl hb
  have ht : 0 < theta l a v := div_pos ha hv'
  have hρ : rho l m a < 1 := (div_lt_one hb).mpr h
  have hgap : 0 < 1 - rho l m a := sub_pos.mpr hρ
  have hZ : 0 < Z l m a v := add_pos ht (one_div_pos.mpr hgap)
  let d := (m+a)*(v+a)+m*l
  have hd : 0 < d := by dsimp [d]; positivity
  have hdiff : 0 < m+a-l := sub_pos.mpr h
  have hZ' : Z l m a v = d / ((v+l)*(m+a-l)) := by
    unfold Z rho theta d
    field_simp
    ring
  have h0 : law l m a v 0 = a*(m+a-l)/d := by
    rw [law, hZ']
    unfold theta
    field_simp
  have hbusy₁ : AntiFlux.busy (law l m a v) =
      (rho l m a * (1-rho l m a)⁻¹) / Z l m a v := by
    unfold AntiFlux.busy
    apply HasSum.tsum_eq
    have H := ((hasSum_geometric_of_lt_one hr.le hρ).mul_left (rho l m a)).div_const (Z l m a v)
    exact H.congr_fun (fun k => by
      change rho l m a ^ (k+1) / Z l m a v =
        rho l m a * rho l m a ^ k / Z l m a v
      rw [pow_succ, mul_comm (rho l m a)])
  have hbusy : AntiFlux.busy (law l m a v) = l*(v+l)/d := by
    rw [hbusy₁, hZ']
    unfold rho
    field_simp
  have H : AntiFlux.removed l a (law l m a v) +
      AntiFlux.completed m (law l m a v) = l := by
    rw [AntiFlux.removed, AntiFlux.completed, h0, hbusy]
    field_simp
    unfold d
    ring
  refine ⟨H, ?_⟩
  rw [H, AntiFlux.removed, h0, hbusy, AntiFlux.deletionFraction]
  change (l * (a*(m+a-l)/d) + a*(l*(v+l)/d))/l = a*(m+a+v)/d
  field_simp
  ring

end Stationary
section Words

open Event

private theorem scale_pos {r : Rates} (hr : Positive r) :
    0 < AntiDynamics.scale r.lam r.mu r.a r.v := by
  unfold AntiDynamics.scale
  linarith [hr.lam, hr.mu, hr.a, hr.v]

private theorem probability_nonneg {r : Rates} (hr : Positive r) (e : Event) :
    0 ≤ probability r e := by
  cases e <;> exact div_nonneg (by
    first | exact hr.lam.le | exact hr.mu.le | exact hr.a.le | exact hr.v.le) (scale_pos hr).le

private theorem sum_event (f : Event → ℝ) :
    ∑ e, f e = f arrival + f service + f anti + f leave := by
  have h : (Finset.univ : Finset Event) = {arrival, service, anti, leave} := rfl
  rw [h]
  simp
  ring

private theorem probability_sum {r : Rates} (hr : Positive r) : ∑ e, probability r e = 1 := by
  rw [sum_event]
  simp only [probability]
  rw [← add_div, ← add_div, ← add_div]
  exact div_self (scale_pos hr).ne'

private theorem probability_le_one {r : Rates} (hr : Positive r) (e : Event) :
    probability r e ≤ 1 := by
  rw [← probability_sum hr]
  exact Finset.single_le_sum (fun i _ => probability_nonneg hr i) (mem_univ e)

private theorem tail_snoc {n : ℕ} (w : Word (n+1)) (e : Event) :
    Fin.tail (Fin.snoc w e : Word (n+2)) = (Fin.snoc (Fin.tail w) e : Word (n+1)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (Fin.snoc w e : Word (n+2)) (Fin.last (n+1)) = (Fin.snoc (Fin.tail w) e : Word (n+1)) (Fin.last n)
    simp
  · change (Fin.snoc w e : Word (n+2)) j.succ.castSucc = (Fin.snoc (Fin.tail w) e : Word (n+1)) j.castSucc
    rw [@Fin.snoc_castSucc (n+1) (fun _ => Event) e w j.succ,
      @Fin.snoc_castSucc n (fun _ => Event) e (Fin.tail w) j]
    rfl

private theorem head_snoc {n : ℕ} (w : Word (n+1)) (e : Event) :
    (Fin.snoc w e : Word (n+2)) 0 = w 0 := by
  exact @Fin.snoc_castSucc (n+1) (fun _ => Event) e w 0

private theorem endpoint_snoc {n : ℕ} (s : ℕ) (w : Word n) (e : Event) :
    endpoint (n+1) s (Fin.snoc w e) = move (endpoint n s w) e := by
  induction n generalizing s with
  | zero =>
    simp [endpoint, Fin.snoc_zero]
  | succ n ih =>
    change endpoint (n+1) (move s ((Fin.snoc w e : Word (n+2)) 0)) (Fin.tail (Fin.snoc w e : Word (n+2))) =
      move (endpoint n (move s (w 0)) (Fin.tail w)) e
    rw [head_snoc, tail_snoc, ih]

private theorem count_snoc (f : ℕ → Event → ℝ) {n : ℕ} (s : ℕ) (w : Word n) (e : Event) :
    count f (n+1) s (Fin.snoc w e) =
      count f n s w + f (endpoint n s w) e := by
  induction n generalizing s with
  | zero =>
    simp [count, endpoint, Fin.snoc_zero]
  | succ n ih =>
    change f s ((Fin.snoc w e : Word (n+2)) 0) +
        count f (n+1) (move s ((Fin.snoc w e : Word (n+2)) 0)) (Fin.tail (Fin.snoc w e : Word (n+2))) =
      f s (w 0) + count f n (move s (w 0)) (Fin.tail w) +
        f (endpoint n (move s (w 0)) (Fin.tail w)) e
    rw [head_snoc, tail_snoc, ih]
    ring

private theorem weight_nonneg {r : Rates} (hr : Positive r) {n : ℕ} (w : Word n) :
    0 ≤ weight r w := prod_nonneg fun _ _ => probability_nonneg hr _

private theorem weight_snoc (r : Rates) {n : ℕ} (w : Word n) (e : Event) :
    weight r (Fin.snoc w e) = weight r w * probability r e := by
  simp [weight, Fin.prod_univ_castSucc]

private theorem expectation_zero_time (r : Rates) (f : Word 0 → ℝ) (w : Word 0) :
    expectation r 0 f = f w := by
  simp [expectation, weight, Finset.univ_unique, ← Subsingleton.elim w default]

private theorem expectation_snoc (r : Rates) (n : ℕ) (f : Word (n+1) → ℝ) :
    expectation r (n+1) f =
      expectation r n (fun w => ∑ e, probability r e * f (Fin.snoc w e)) := by
  unfold expectation
  let E : Word n × Event ≃ Word (n+1) :=
    (Equiv.prodComm (Word n) Event).trans (Fin.snocEquiv (fun _ => Event))
  rw [← E.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  change weight r (Fin.snoc w e) * f (Fin.snoc w e) =
    weight r w * (probability r e * f (Fin.snoc w e))
  rw [weight_snoc, mul_assoc]

private theorem expectation_mono {r : Rates} (hr : Positive r) {n : ℕ}
    {f g : Word n → ℝ} (h : ∀ w, f w ≤ g w) :
    expectation r n f ≤ expectation r n g := by
  exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (weight_nonneg hr w)

private theorem expectation_add (r : Rates) {n : ℕ} (f g : Word n → ℝ) :
    expectation r n (fun w => f w + g w) = expectation r n f + expectation r n g := by
  simp [expectation, mul_add, Finset.sum_add_distrib]

private theorem expectation_mul (r : Rates) {n : ℕ} (c : ℝ) (f : Word n → ℝ) :
    expectation r n (fun w => c * f w) = c * expectation r n f := by
  simp only [expectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  ring

private theorem step_const {r : Rates} (hr : Positive r) (c : ℝ) :
    ∑ e, probability r e * c = c := by
  rw [← Finset.sum_mul, probability_sum hr, one_mul]

private theorem expectation_const {r : Rates} (hr : Positive r) (n : ℕ) (c : ℝ) :
    expectation r n (fun _ => c) = c := by
  induction n with
  | zero => exact expectation_zero_time r _ Fin.elim0
  | succ n ih => simpa only [expectation_snoc, step_const hr] using ih

private theorem moment_drift {r : Rates} (hr : Positive r) {n : ℕ}
    (f : Word (n+1) → ℝ) (g h : Word n → ℝ) (c d : ℝ)
    (H : ∀ w, (∑ e, probability r e * f (Fin.snoc w e)) ≤ g w + c*h w+d) :
    expectation r (n+1) f ≤ expectation r n g + c * expectation r n h + d := by
  rw [expectation_snoc]
  refine (expectation_mono hr H).trans_eq ?_
  rw [expectation_add, expectation_add, expectation_mul, expectation_const hr]

private theorem count_telescope (f : ℕ → ℝ) (n s : ℕ) (w : Word n) :
    count (fun t e => f (move t e) - f t) n s w = f (endpoint n s w) - f s := by
  induction n generalizing s with
  | zero => simp [count, endpoint]
  | succ n ih => simp only [count, endpoint, ih]; ring

private theorem count_sub_mul (f g : ℕ → Event → ℝ) (c : ℝ) (n s : ℕ) (w : Word n) :
    count (fun t e => f t e - c * g t e) n s w = count f n s w - c * count g n s w := by
  induction n generalizing s with
  | zero => simp [count]
  | succ n ih => simp only [count, ih]; ring

private theorem count_const (c : ℝ) (n s : ℕ) (w : Word n) :
    count (fun _ _ => c) n s w = (n:ℝ) * c := by
  induction n generalizing s with
  | zero => simp [count]
  | succ n ih => simp only [count, ih, Nat.cast_succ]; ring

end Words

section Moments

private def stepMean (r : Rates) (f : Event → ℝ) : ℝ := ∑ e, probability r e * f e

private theorem step_mean_const {r : Rates} (hr : Positive r) (c : ℝ) :
    stepMean r (fun _ => c) = c := step_const hr c

private theorem step_add (r : Rates) (f g : Event → ℝ) :
    stepMean r (fun e => f e + g e) = stepMean r f + stepMean r g := by
  simp [stepMean, mul_add, Finset.sum_add_distrib]

private theorem step_mul (r : Rates) (a : ℝ) (f : Event → ℝ) :
    stepMean r (fun e => a * f e) = a * stepMean r f := by
  simp only [stepMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  ring

private theorem step_congr (r : Rates) {f g : Event → ℝ} (h : ∀ e, f e = g e) :
    stepMean r f = stepMean r g := congrArg _ (funext h)

private theorem step_mono {r : Rates} (hr : Positive r) {f g : Event → ℝ}
    (h : ∀ e, f e ≤ g e) : stepMean r f ≤ stepMean r g :=
  Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (probability_nonneg hr e)

private theorem step_square {r : Rates} (hr : Positive r) (x B : ℝ) (z : Event → ℝ)
    (hz : ∀ e, |z e| ≤ B) :
    stepMean r (fun e => (x+z e)^2) ≤ x^2 + 2*x*stepMean r z + B^2 := by
  have h (e : Event) : z e ^ 2 ≤ B^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hz e) 2
  calc
    _ ≤ stepMean r (fun e => x^2 + (2*x)*z e + B^2) := by
      apply step_mono hr
      intro e
      nlinarith [h e]
    _ = _ := by simp only [step_add, step_mul, step_mean_const hr]

private theorem fourth_step_point (x z : ℝ) (hz : |z| ≤ 2) :
    (x+z)^4 ≤ x^4 + (4*x^3)*z + 100*(1+x^2) := by
  have hz2 : z^2 ≤ 4 := by
    rw [← sq_abs]
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hz3 : |z^3| ≤ 8 := by
    rw [abs_pow]
    simpa only [show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_left₀ (abs_nonneg z) hz 3
  have hz4 : z^4 ≤ 16 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ z^4), abs_pow]
    simpa only [show (2:ℝ)^4 = 16 by norm_num] using pow_le_pow_left₀ (abs_nonneg z) hz 4
  have h1 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg x)
  have h2 : x * z^3 ≤ 8*|x| := calc
    _ ≤ |x*z^3| := le_abs_self _
    _ = |x| * |z^3| := abs_mul _ _
    _ ≤ _ := by rw [mul_comm 8]; exact mul_le_mul_of_nonneg_left hz3 (abs_nonneg _)
  have h3 : |x| ≤ 1+x^2 := by
    nlinarith [sq_nonneg (|x|-1), sq_abs x]
  nlinarith [sq_nonneg x]

private theorem step_fourth {r : Rates} (hr : Positive r) (x : ℝ) (z : Event → ℝ)
    (hz : ∀ e, |z e| ≤ 2) :
    stepMean r (fun e => (x+z e)^4) ≤ x^4 + 4*x^3*stepMean r z + 100*(1+x^2) := by
  calc
    _ ≤ stepMean r (fun e => x^4 + (4*x^3)*z e + 100*(1+x^2)) :=
      step_mono hr (fun e => fourth_step_point x (z e) (hz e))
    _ = _ := by simp only [step_add, step_mul, step_mean_const hr]

private theorem count_second {r : Rates} (hr : Positive r) (f : ℕ → Event → ℝ)
    (hf : ∀ t e, |f t e| ≤ 2) (hc : ∀ t, stepMean r (f t) = 0)
    (n s : ℕ) : expectation r n (fun w => count f n s w ^ 2) ≤ 4*n := by
  induction n with
  | zero => simp [count, expectation_const hr]
  | succ n ih =>
    have H : ∀ w : Word n, (∑ e, probability r e * count f (n+1) s (Fin.snoc w e)^2)
        ≤ count f n s w ^ 2 + 0 * count f n s w ^ 2 + 4 := by
      intro w
      simp only [count_snoc]
      have h := step_square hr (count f n s w) 2 (f (endpoint n s w)) (hf _)
      rw [hc] at h
      norm_num [stepMean] at h ⊢
      exact h
    have hs := moment_drift hr (fun w => count f (n+1) s w^2)
      (fun w => count f n s w^2) (fun w => count f n s w^2) 0 4 H
    rw [Nat.cast_succ]
    linarith

private theorem count_fourth {r : Rates} (hr : Positive r) (f : ℕ → Event → ℝ)
    (hf : ∀ t e, |f t e| ≤ 2) (hc : ∀ t, stepMean r (f t) = 0)
    (n s : ℕ) : expectation r n (fun w => count f n s w ^ 4) ≤ 500*((n:ℝ)+1)^2 := by
  induction n with
  | zero => norm_num [count, expectation_const hr]
  | succ n ih =>
    have H : ∀ w : Word n, (∑ e, probability r e * count f (n+1) s (Fin.snoc w e)^4)
        ≤ count f n s w ^ 4 + 100 * count f n s w ^ 2 + 100 := by
      intro w
      simp only [count_snoc]
      have h := step_fourth hr (count f n s w) (f (endpoint n s w)) (hf _)
      rw [hc] at h
      have H' : stepMean r (fun e => (count f n s w + f (endpoint n s w) e)^4)
          ≤ count f n s w ^ 4 + 100 * count f n s w ^ 2 + 100 := by
        linarith
      exact H'
    have hs := moment_drift hr (fun w => count f (n+1) s w^4)
      (fun w => count f n s w^4) (fun w => count f n s w^2) 100 100 H
    have h2 := count_second hr f hf hc n s
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_succ]
    nlinarith

private theorem potential_local {r : Rates} (hr : Positive r) (g : ℕ → ℝ)
    (hpos : ∀ s, 0 ≤ g s) (hinc : ∀ s e, |g (move s e)-g s| ≤ 1)
    (hmean : ∀ s, g s ≤ 1 ∨ stepMean r (fun e => g (move s e)-g s) ≤ 0) (s : ℕ) :
    stepMean r (fun e => g (move s e)^2) ≤ g s ^ 2 + 3 ∧
    stepMean r (fun e => g (move s e)^4) ≤ g s ^ 4 + 100*g s ^ 2 + 104 := by
  let z : Event → ℝ := fun e => g (move s e) - g s
  have h1 : ∀ e, |z e| ≤ 1 := hinc s
  have h2 (e : Event) : |z e| ≤ 2 := (h1 e).trans (by norm_num)
  have hdiff (e : Event) : g s + z e = g (move s e) := by dsimp [z]; ring
  have hs := step_square hr (g s) 1 z h1
  have hq := step_fourth hr (g s) z h2
  simp only [hdiff] at hs hq
  have hm : stepMean r z ≤ 1 := calc
    _ ≤ stepMean r (fun _ => 1) := step_mono hr (fun e => (le_abs_self _).trans (h1 e))
    _ = 1 := step_const hr _
  have hx := hpos s
  rcases hmean s with hb | hd
  · have hsq : 2*g s*stepMean r z ≤ 2 :=
      calc
        _ ≤ 2*g s*1 := mul_le_mul_of_nonneg_left hm (by positivity)
        _ ≤ _ := by linarith
    have hcu : g s ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hx hb 3
    have hfour : 4*g s^3*stepMean r z ≤ 4 :=
      calc
        _ ≤ 4*g s^3*1 := mul_le_mul_of_nonneg_left hm (by positivity)
        _ ≤ _ := by linarith
    exact ⟨by linarith, by linarith⟩
  · have hsq : 2*g s*stepMean r z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hd
    have hfour : 4*g s^3*stepMean r z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hd
    exact ⟨by linarith, by linarith⟩

private theorem potential_second {r : Rates} (hr : Positive r) (g : ℕ → ℝ)
    (hpos : ∀ s, 0 ≤ g s) (hinc : ∀ s e, |g (move s e)-g s| ≤ 1)
    (hmean : ∀ s, g s ≤ 1 ∨ stepMean r (fun e => g (move s e)-g s) ≤ 0)
    (n s : ℕ) : expectation r n (fun w => g (endpoint n s w)^2) ≤ g s ^ 2 + 3*n := by
  induction n with
  | zero => simp [endpoint, expectation_const hr]
  | succ n ih =>
    have H : ∀ w : Word n, (∑ e, probability r e * g (endpoint (n+1) s (Fin.snoc w e))^2)
        ≤ g (endpoint n s w)^2 + 0 * g (endpoint n s w)^2 + 3 := by
      intro w
      simp only [endpoint_snoc, zero_mul, add_zero]
      exact (potential_local hr g hpos hinc hmean _).1
    have hs := moment_drift hr (fun w => g (endpoint (n+1) s w)^2)
      (fun w => g (endpoint n s w)^2) (fun w => g (endpoint n s w)^2) 0 3 H
    rw [Nat.cast_succ]
    linarith

private theorem potential_fourth {r : Rates} (hr : Positive r) (g : ℕ → ℝ)
    (hpos : ∀ s, 0 ≤ g s) (hinc : ∀ s e, |g (move s e)-g s| ≤ 1)
    (hmean : ∀ s, g s ≤ 1 ∨ stepMean r (fun e => g (move s e)-g s) ≤ 0)
    (n s : ℕ) : expectation r n (fun w => g (endpoint n s w)^4) ≤
      (g s ^ 4 + 100*g s ^ 2 + 500)*((n:ℝ)+1)^2 := by
  induction n with
  | zero =>
    simp [endpoint, expectation_const hr]
    linarith [sq_nonneg (g s)]
  | succ n ih =>
    have H : ∀ w : Word n, (∑ e, probability r e * g (endpoint (n+1) s (Fin.snoc w e))^4)
        ≤ g (endpoint n s w)^4 + 100 * g (endpoint n s w)^2 + 104 := by
      intro w
      simp only [endpoint_snoc]
      exact (potential_local hr g hpos hinc hmean _).2
    have hs := moment_drift hr (fun w => g (endpoint (n+1) s w)^4)
      (fun w => g (endpoint n s w)^4) (fun w => g (endpoint n s w)^2) 100 104 H
    have h2 := potential_second hr g hpos hinc hmean n s
    rw [Nat.cast_succ]
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hn (sq_nonneg (g s)),
      mul_nonneg hn (by positivity : 0 ≤ g s ^ 4)]

end Moments

section Queue

open Event AntiDynamics

private def customers (s : ℕ) : ℝ := (s-1 : ℕ)

private def den (r : Rates) : ℝ := (r.mu+r.a)*(r.v+r.a)+r.mu*r.lam

private def slope (r : Rates) : ℝ := r.a*r.mu / den r

private def corner (r : Rates) : ℝ := r.mu*r.lam / den r

private def fraction (r : Rates) : ℝ := AntiFlux.deletionFraction r.lam r.mu r.a r.v

private def potential (r : Rates) : ℕ → ℝ
  | 0 => 0
  | k+1 => slope r * (k:ℝ) + corner r

private theorem fraction_eq (r : Rates) :
    fraction r = r.a*(r.mu+r.a+r.v)/den r := rfl

private def mark (j e : Event) : ℝ := if e = j then 1 else 0

private def errorMark (r : Rates) (s : ℕ) (e : Event) : ℝ :=
  deleted s e - fraction r * removed s e

private def centeredError (r : Rates) (s : ℕ) (e : Event) : ℝ :=
  errorMark r s e - (potential r (move s e) - potential r s)

private def centeredMark (r : Rates) (j : Event) (_ : ℕ) (e : Event) : ℝ :=
  mark j e - probability r j

private theorem den_pos {r : Rates} (hr : Positive r) : 0 < den r := by
  unfold den
  have := hr.lam
  have := hr.mu
  have := hr.a
  have := hr.v
  positivity

private theorem slope_nonneg {r : Rates} (hr : Positive r) : 0 ≤ slope r :=
  div_nonneg (mul_nonneg hr.a.le hr.mu.le) (den_pos hr).le

private theorem slope_le {r : Rates} (hr : Positive r) : slope r ≤ 1 := by
  unfold slope
  apply (div_le_one (den_pos hr)).2
  unfold den
  nlinarith [mul_nonneg hr.mu.le hr.v.le, mul_nonneg hr.a.le hr.v.le,
    mul_nonneg hr.lam.le hr.mu.le, sq_nonneg r.a]

private theorem corner_nonneg {r : Rates} (hr : Positive r) : 0 ≤ corner r :=
  div_nonneg (mul_nonneg hr.mu.le hr.lam.le) (den_pos hr).le

private theorem corner_le {r : Rates} (hr : Positive r) : corner r ≤ 1 := by
  unfold corner
  apply (div_le_one (den_pos hr)).2
  unfold den
  linarith only [mul_nonneg (add_nonneg hr.mu.le hr.a.le) (add_nonneg hr.v.le hr.a.le)]

private theorem fraction_nonneg {r : Rates} (hr : Positive r) : 0 ≤ fraction r :=
  div_nonneg (mul_nonneg hr.a.le (add_nonneg (add_nonneg hr.mu.le hr.a.le) hr.v.le))
    (den_pos hr).le

private theorem fraction_le {r : Rates} (hr : Positive r) : fraction r ≤ 1 := by
  change r.a*(r.mu+r.a+r.v)/den r ≤ 1
  apply (div_le_one (den_pos hr)).2
  unfold den
  nlinarith [mul_nonneg hr.mu.le hr.v.le, mul_nonneg hr.mu.le hr.lam.le]

private theorem potential_nonneg {r : Rates} (hr : Positive r) (s : ℕ) : 0 ≤ potential r s := by
  cases s
  · rfl
  · exact add_nonneg (mul_nonneg (slope_nonneg hr) (Nat.cast_nonneg _)) (corner_nonneg hr)

private theorem potential_le {r : Rates} (hr : Positive r) (s : ℕ) : potential r s ≤ (s:ℝ) := by
  cases s with
  | zero => simp [potential]
  | succ k =>
    simp only [potential, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right (slope_le hr) (Nat.cast_nonneg k), corner_le hr]

private theorem customers_nonneg (s : ℕ) : 0 ≤ customers s := Nat.cast_nonneg _

private theorem customers_le (s : ℕ) : customers s ≤ (s:ℝ) := by
  unfold customers
  exact_mod_cast Nat.sub_le s 1

private theorem potential_busy_inc (r : Rates) (k : ℕ) (e : Event) :
    potential r (move (k+2) e) - potential r (k+2) =
      match e with | arrival => slope r | service => -slope r | anti => -slope r | leave => 0 := by
  cases e <;> simp [move, waitMove, serviceMove, potential, Nat.cast_succ] <;> ring

private theorem potential_inc {r : Rates} (hr : Positive r) (s : ℕ) (e : Event) :
    |potential r (move s e) - potential r s| ≤ 1 := by
  have hs : |slope r| ≤ 1 := by simpa [abs_of_nonneg (slope_nonneg hr)] using slope_le hr
  have hc : |corner r| ≤ 1 := by simpa [abs_of_nonneg (corner_nonneg hr)] using corner_le hr
  rcases s with _ | _ | k
  · cases e <;> simp [move, waitMove, serviceMove, potential, hc]
  · cases e <;> simp [move, waitMove, serviceMove, potential, hs, hc]
  · cases e <;> simp [potential_busy_inc, hs]

private theorem customers_busy_inc (k : ℕ) (e : Event) :
    customers (move (k+2) e) - customers (k+2) =
      match e with | arrival => 1 | service => -1 | anti => -1 | leave => 0 := by
  cases e <;> simp [customers, move, serviceMove, waitMove, Nat.cast_succ]

private theorem customers_inc (s : ℕ) (e : Event) :
    |customers (move s e) - customers s| ≤ 1 := by
  rcases s with _ | _ | k
  · cases e <;> norm_num [customers, move, waitMove, serviceMove]
  · cases e <;> norm_num [customers, move, waitMove, serviceMove]
  · cases e <;> norm_num [customers_busy_inc]

private theorem queue_balance (s : ℕ) (e : Event) :
    removed s e = mark arrival e - (customers (move s e) - customers s) := by
  rcases s with _ | _ | k
  · cases e <;> norm_num [removed, deleted, mark, customers, move, waitMove, serviceMove] <;> decide
  · cases e <;> norm_num [removed, deleted, mark, customers, move, waitMove, serviceMove] <;> decide
  · cases e <;> simp [customers_busy_inc, removed, deleted, mark]

private theorem errorMark_abs {r : Rates} (hr : Positive r) (s : ℕ) (e : Event) :
    |errorMark r s e| ≤ 1 := by
  have h1 : |1 - fraction r| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (fraction_le hr))]
    linarith only [fraction_nonneg hr]
  have h2 : |fraction r| ≤ 1 := by simpa [abs_of_nonneg (fraction_nonneg hr)] using fraction_le hr
  rcases s with _ | _ | k <;>
    cases e <;> simp [errorMark, deleted, removed, h1, h2]

private theorem errorMark_mean {r : Rates} (hr : Positive r) (s : ℕ) :
    stepMean r (errorMark r s) = stepMean r (fun e => potential r (move s e) - potential r s) := by
  have hS := (scale_pos hr).ne'
  have hd := (den_pos hr).ne'
  rcases s with _ | _ | k
  · simp only [stepMean, sum_event]
    norm_num [errorMark, removed, deleted, move, serviceMove, waitMove, potential, probability,
      fraction_eq, corner]
    field_simp
    unfold den
    ring
  · simp only [stepMean, sum_event]
    norm_num [errorMark, removed, deleted, move, serviceMove, waitMove, potential, probability,
      slope, corner]
    field_simp
    unfold den
    ring
  · simp only [stepMean, sum_event, potential_busy_inc]
    simp [errorMark, removed, deleted, probability, fraction_eq, slope]
    field_simp
    unfold den
    ring

private theorem centeredError_abs {r : Rates} (hr : Positive r) (s : ℕ) (e : Event) :
    |centeredError r s e| ≤ 2 := by
  unfold centeredError
  exact (abs_sub _ _).trans (by linarith [errorMark_abs hr s e, potential_inc hr s e])

private theorem centeredError_mean {r : Rates} (hr : Positive r) (s : ℕ) :
    stepMean r (centeredError r s) = 0 := by
  rw [show stepMean r (centeredError r s) =
      stepMean r (errorMark r s) - stepMean r (fun e => potential r (move s e) - potential r s) by
    simp [stepMean, centeredError, mul_sub, Finset.sum_sub_distrib]]
  rw [errorMark_mean hr, sub_self]

private theorem mark_mean (r : Rates) (j : Event) : stepMean r (mark j) = probability r j := by
  simp [stepMean, mark, mul_ite]

private theorem centeredMark_abs {r : Rates} (hr : Positive r) (j : Event) (s : ℕ) (e : Event) :
    |centeredMark r j s e| ≤ 2 := by
  have hp₁ := probability_le_one hr j
  have hp₀ := probability_nonneg hr j
  unfold centeredMark mark
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private theorem centeredMark_mean {r : Rates} (hr : Positive r) (j : Event) (s : ℕ) :
    stepMean r (centeredMark r j s) = 0 := by
  rw [show stepMean r (centeredMark r j s) = stepMean r (mark j) - probability r j by
    simp [stepMean, centeredMark, mul_sub, Finset.sum_sub_distrib, step_const hr]]
  rw [mark_mean, sub_self]

private theorem potential_drift {r : Rates} (hr : Positive r) (h : r.lam ≤ r.mu+r.a) (s : ℕ) :
    potential r s ≤ 1 ∨ stepMean r (fun e => potential r (move s e)-potential r s) ≤ 0 := by
  rcases s with _ | _ | k
  · left; simp [potential]
  · left; simpa [potential] using corner_le hr
  · right
    have H : stepMean r (fun e => potential r (move (k+2) e)-potential r (k+2)) =
        slope r * ((r.lam-(r.mu+r.a))/scale r.lam r.mu r.a r.v) := by
      simp only [stepMean, sum_event, potential_busy_inc, probability]
      ring
    rw [H]
    exact mul_nonpos_of_nonneg_of_nonpos (slope_nonneg hr)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (scale_pos hr).le)

private theorem customers_drift {r : Rates} (hr : Positive r) (h : r.lam ≤ r.mu+r.a) (s : ℕ) :
    customers s ≤ 1 ∨ stepMean r (fun e => customers (move s e)-customers s) ≤ 0 := by
  rcases s with _ | _ | k
  · left; norm_num [customers]
  · left; norm_num [customers]
  · right
    have H : stepMean r (fun e => customers (move (k+2) e)-customers (k+2)) =
        (r.lam-(r.mu+r.a))/scale r.lam r.mu r.a r.v := by
      simp only [stepMean, sum_event, customers_busy_inc, probability]
      ring
    rw [H]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (scale_pos hr).le

end Queue

section Measure

private theorem atom_probability {r : Rates} (hr : Positive r) :
    IsProbabilityMeasure (atomMeasure r) := by
  constructor
  rw [atomMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => probability_nonneg hr e), probability_sum hr]
  exact ENNReal.ofReal_one

private theorem atom_singleton (r : Rates) (e : Event) :
    atomMeasure r {e} = ENNReal.ofReal (probability r e) := by
  classical
  simp [atomMeasure, Measure.finsetSum_apply, Measure.smul_apply,
    Set.indicator, smul_eq_mul, mul_ite, eq_comm]

private theorem firstEvents_measurable (n : ℕ) : Measurable (firstEvents n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (i.val : ℕ))

private theorem measure_word {r : Rates} (hr : Positive r) {n : ℕ} (w : Word n) :
    streamLaw r {ω | firstEvents n ω = w} = ENNReal.ofReal (weight r w) := by
  classical
  let t (i : ℕ) : Set Event := if h : i < n then {w ⟨i,h⟩} else Set.univ
  have ht (i : ℕ) : MeasurableSet (t i) := by
    dsimp [t]
    split_ifs <;> measurability
  have H : {ω | firstEvents n ω = w} = Set.pi (↑(Finset.range n)) t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h i hi
      rw [show t i = {w ⟨i,hi⟩} by simp [t, hi]]
      exact congrFun h ⟨i,hi⟩
    · intro h
      funext i
      simpa [t, i.isLt, firstEvents] using h i i.isLt
  rw [H, streamLaw, Measure.infinitePi_pi (fun _ : ℕ => atomMeasure r) (hμ := fun _ => atom_probability hr) (fun i _ => ht i), weight,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => probability_nonneg hr _),
    Finset.prod_fin_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp [t, h, atom_singleton]

private theorem measure_word_set {r : Rates} (hr : Positive r) {n : ℕ}
    (A : Finset (Word n)) :
    streamLaw r {ω | firstEvents n ω ∈ A} = ENNReal.ofReal (∑ w ∈ A, weight r w) := by
  classical
  let C (w : Word n) : Set (ℕ → Event) := {ω | firstEvents n ω = w}
  have H : {ω | firstEvents n ω ∈ A} = ⋃ w ∈ A, C w := by
    ext ω
    simp [C]
  have hd : (↑A : Set (Word n)).PairwiseDisjoint C := by
    intro w hw u hu hwu
    refine Set.disjoint_left.mpr ?_
    intro ω hω hω'
    exact hwu (hω.symm.trans hω')
  have hm (w : Word n) : MeasurableSet (C w) :=
    (measurableSet_singleton w).preimage (firstEvents_measurable n)
  rw [H, measure_biUnion_finset hd (fun w _ => hm w),
    ENNReal.ofReal_sum_of_nonneg (fun w _ => weight_nonneg hr w)]
  exact Finset.sum_congr rfl (fun w _ => measure_word hr w)

private theorem word_markov {r : Rates} (hr : Positive r) {n : ℕ} (f : Word n → ℝ)
    (x : ℝ) (hx : 0 < x) :
    streamLaw r {ω | x ≤ |f (firstEvents n ω)|} ≤
      ENNReal.ofReal (expectation r n (fun w => f w ^ 4) / x^4) := by
  classical
  let A : Finset (Word n) := Finset.univ.filter (fun w => x ≤ |f w|)
  have H : {ω | x ≤ |f (firstEvents n ω)|} = {ω | firstEvents n ω ∈ A} := by
    ext ω
    simp [A]
  rw [H, measure_word_set hr]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (pow_pos hx 4)).2
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ w ∈ A, weight r w * f w ^ 4 := by
      refine Finset.sum_le_sum ?_
      intro w hw
      have h := (Finset.mem_filter.mp hw).2
      have hpow := pow_le_pow_left₀ hx.le h 4
      rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ f w ^ 4)] at hpow
      exact mul_le_mul_of_nonneg_left hpow (weight_nonneg hr w)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun w _ _ => mul_nonneg (weight_nonneg hr w) (by positivity))

private theorem normalized_eventually_lt {r : Rates} (hr : Positive r) (f : (n : ℕ) → Word n → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (H : ∀ n, expectation r n (fun w => f n w ^ 4) ≤ C*((n:ℝ)+1)^2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂streamLaw r, ∀ᶠ n in atTop, |f n (firstEvents n ω) / (n:ℝ)| < ε := by
  let B (n : ℕ) : Set (ℕ → Event) :=
    {ω | ε*((n+1:ℕ):ℝ) ≤ |f (n+1) (firstEvents (n+1) ω)|}
  let K := 4*C/ε^4
  have hsum : Summable (fun n : ℕ => K * (1/((n+1:ℕ):ℝ)^2)) :=
    (((summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)))).mul_left K
  have hbound (n : ℕ) :
      streamLaw r (B n) ≤ ENNReal.ofReal (K * (1/((n+1:ℕ):ℝ)^2)) := by
    let m : ℝ := ((n+1:ℕ):ℝ)
    have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hm₀ : 0 < m := lt_of_lt_of_le zero_lt_one hm
    refine (word_markov hr (f (n+1)) (ε*m) (mul_pos hε hm₀)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (pow_pos (mul_pos hε hm₀) 4)).2
    refine (H (n+1)).trans ?_
    have hK : (K * (1/m^2)) * (ε*m)^4 = C*(2*m)^2 := by
      dsimp [K]
      field_simp
      ring
    change C*(m+1)^2 ≤ (K*(1/m^2))*(ε*m)^4
    rw [hK]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hC
  have hb := ae_eventually_notMem (μ := streamLaw r) (s := B)
    (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hbound))
  filter_upwards [hb] with ω hw
  obtain ⟨N, hN⟩ := eventually_atTop.1 hw
  refine eventually_atTop.2 ⟨N+1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have he := hN n (by omega)
    change ¬ ε*((n+1:ℕ):ℝ) ≤ |f (n+1) (firstEvents (n+1) ω)| at he
    have hn' : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    rw [abs_div, abs_of_pos hn', div_lt_iff₀ hn']
    exact lt_of_not_ge he

private theorem fourth_tendsto {r : Rates} (hr : Positive r) (f : (n : ℕ) → Word n → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (H : ∀ n, expectation r n (fun w => f n w ^ 4) ≤ C*((n:ℝ)+1)^2) :
    ∀ᵐ ω ∂streamLaw r, Tendsto (fun n => f n (firstEvents n ω)/(n:ℝ)) atTop (𝓝 0) := by
  have he := (ae_all_iff (ι := ℕ)).2 (fun k =>
    normalized_eventually_lt hr f C hC H (1/((k:ℝ)+1)) (by positivity))
  filter_upwards [he] with ω hω
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn
  rw [Real.dist_eq, sub_zero]
  exact hn.trans (by simpa [Nat.cast_succ] using hk)

end Measure

section Consequences

open Event AntiDynamics

private theorem centered_error_identity (r : Rates) (n s : ℕ) (w : Word n) :
    deletions n s w - fraction r * removals n s w =
      count (centeredError r) n s w + (potential r (endpoint n s w) - potential r s) := by
  rw [show centeredError r = fun x e => errorMark r x e -
      1*(potential r (move x e) - potential r x) by funext x e; simp [centeredError],
    count_sub_mul, one_mul, count_telescope]
  unfold errorMark
  rw [count_sub_mul]
  ring

private theorem removals_identity (n s : ℕ) (w : Word n) :
    removals n s w = count (fun _ => mark arrival) n s w -
      (customers (endpoint n s w) - customers s) := by
  unfold removals
  rw [show removed = fun x e => mark arrival e -
      1*(customers (move x e) - customers x) by
    funext x e
    simpa using queue_balance x e, count_sub_mul, one_mul, count_telescope]

private theorem centered_mark_identity (r : Rates) (j : Event) (n s : ℕ) (w : Word n) :
    count (centeredMark r j) n s w = count (fun _ => mark j) n s w - (n:ℝ)*probability r j := by
  rw [show centeredMark r j = fun _ e => mark j e - 1*probability r j by
      funext s e; simp [centeredMark], count_sub_mul, one_mul, count_const]

private theorem combined_square (x b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (x+(b-c))^2 ≤ 2*x^2+2*b^2+2*c^2 := by
  nlinarith only [sq_nonneg (x-(b-c)), mul_nonneg hb hc]

private theorem queue_second_bounds {r : Rates} (hr : Positive r) (h : r.lam ≤ r.mu+r.a)
    (n s : ℕ) :
    expectation r n (fun w => (deletions n s w - fraction r*removals n s w)^2) ≤
      21*n+6*(s:ℝ)^2 ∧
    expectation r n (fun w => (removals n s w - (n:ℝ)*probability r arrival)^2) ≤
      21*n+6*(s:ℝ)^2 := by
  have hqn := customers_nonneg
  have hpn := potential_nonneg hr
  have hq := potential_second hr customers hqn customers_inc (customers_drift hr h) n s
  have hp := potential_second hr (potential r) hpn (potential_inc hr) (potential_drift hr h) n s
  have hMq := count_second hr (centeredMark r arrival) (centeredMark_abs hr arrival)
    (centeredMark_mean hr arrival) n s
  have hMp := count_second hr (centeredError r) (centeredError_abs hr) (centeredError_mean hr) n s
  have hs : 0 ≤ (s:ℝ) := Nat.cast_nonneg _
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hq' := pow_le_pow_left₀ (hqn s) (customers_le s) 2
  have hp' := pow_le_pow_left₀ (hpn s) (potential_le hr s) 2
  constructor
  · have H (w : Word n) : (deletions n s w - fraction r * removals n s w)^2 ≤
        2*(count (centeredError r) n s w)^2 + 2*(potential r (endpoint n s w))^2 +
          2*(potential r s)^2 := by
      rw [centered_error_identity]
      exact combined_square _ _ _ (hpn _) (hpn _)
    have hE := expectation_mono hr H
    rw [expectation_add, expectation_add, expectation_mul, expectation_mul, expectation_const hr] at hE
    linarith [sq_nonneg (s:ℝ)]
  · have H (w : Word n) : (removals n s w - (n:ℝ)*probability r arrival)^2 ≤
        2*(count (centeredMark r arrival) n s w)^2 + 2*(customers (endpoint n s w))^2 +
          2*(customers s)^2 := by
      rw [removals_identity, centered_mark_identity]
      have hb := combined_square (count (fun _ => mark arrival) n s w - (n:ℝ)*probability r arrival)
        (customers s) (customers (endpoint n s w)) (hqn _) (hqn _)
      convert hb using 1 <;> ring
    have hE := expectation_mono hr H
    rw [expectation_add, expectation_add, expectation_mul, expectation_mul, expectation_const hr] at hE
    linarith [sq_nonneg (s:ℝ)]

private theorem mark_count_tendsto {r : Rates} (hr : Positive r) (s : ℕ) :
    ∀ᵐ ω ∂streamLaw r, ∀ j : Event,
      Tendsto (fun n => count (fun _ => mark j) n s (firstEvents n ω)/(n:ℝ))
        atTop (𝓝 (probability r j)) := by
  apply ae_all_iff.2
  intro j
  have hz := fourth_tendsto hr (fun n w => count (centeredMark r j) n s w) 500 (by norm_num)
    (fun n => count_fourth hr (centeredMark r j) (centeredMark_abs hr j) (centeredMark_mean hr j) n s)
  filter_upwards [hz] with ω hω
  have hsum := hω.add (tendsto_const_nhds (x := probability r j))
  have H : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_ge_atTop (1:ℕ)
  apply Tendsto.congr' _ (by simpa using hsum)
  filter_upwards [H] with n hn
  simp only [centered_mark_identity]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp
  ring

private theorem div_count_cancel {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto (fun n => f n/(n:ℝ)) atTop (𝓝 a))
    (hg : Tendsto (fun n => g n/(n:ℝ)) atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun n => f n/g n) atTop (𝓝 (a/b)) := by
  apply Tendsto.congr' _ (hf.div hg hb)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  change (f n/(n:ℝ))/(g n/(n:ℝ)) = f n/g n
  rw [div_div_div_cancel_right₀ hn']

private theorem subcritical_tendsto {r : Rates} (hr : Positive r) (h : r.lam ≤ r.mu+r.a) (s : ℕ) :
    ∀ᵐ ω ∂streamLaw r, Tendsto (fun n => deletions n s (firstEvents n ω) /
      removals n s (firstEvents n ω)) atTop (𝓝 (fraction r)) := by
  have hM := fourth_tendsto hr (fun n w => count (centeredError r) n s w) 500 (by norm_num)
    (fun n => count_fourth hr _ (centeredError_abs hr) (centeredError_mean hr) n s)
  have hg := fourth_tendsto hr (fun n w => potential r (endpoint n s w))
    (potential r s ^ 4 + 100*potential r s ^ 2 + 500) (by positivity)
    (fun n => potential_fourth hr (potential r) (potential_nonneg hr) (potential_inc hr)
      (potential_drift hr h) n s)
  have hq := fourth_tendsto hr (fun n w => customers (endpoint n s w))
    (customers s ^ 4 + 100*customers s ^ 2 + 500) (by positivity)
    (fun n => potential_fourth hr customers customers_nonneg customers_inc (customers_drift hr h) n s)
  filter_upwards [hM, hg, hq, mark_count_tendsto hr s] with ω hM hg hq hmark
  have hg0 : Tendsto (fun n : ℕ => potential r s / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hq0 : Tendsto (fun n : ℕ => customers s / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun n => removals n s (firstEvents n ω) / (n:ℝ)) atTop
      (𝓝 (probability r arrival)) := by
    convert (hmark arrival).sub (hq.sub hq0) using 1
    · funext n
      simp only [removals_identity, sub_div]
    · ring
  have hY : Tendsto (fun n => (deletions n s (firstEvents n ω) -
      fraction r * removals n s (firstEvents n ω)) / (n:ℝ)) atTop (𝓝 0) := by
    convert hM.add (hg.sub hg0) using 1
    · funext n
      simp only [centered_error_identity, add_div, sub_div]
    · ring
  have hD : Tendsto (fun n => deletions n s (firstEvents n ω) / (n:ℝ)) atTop
      (𝓝 (fraction r * probability r arrival)) := by
    convert hY.add (tendsto_const_nhds.mul hR :
        Tendsto (fun n => fraction r * (removals n s (firstEvents n ω) / (n:ℝ)))
          atTop (𝓝 (fraction r * probability r arrival))) using 1
    · funext n
      rw [sub_div, mul_div_assoc]
      ring
    · ring
  have hpos : 0 < probability r arrival := div_pos hr.lam (scale_pos hr)
  simpa only [mul_div_cancel_right₀ _ hpos.ne'] using (div_count_cancel hD hR hpos.ne')

end Consequences

section Supercritical

open Event AntiDynamics

private theorem firstEvents_snoc (n : ℕ) (ω : ℕ → Event) :
    firstEvents (n+1) ω = Fin.snoc (firstEvents n ω) (ω n) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [firstEvents]
  · simp [firstEvents]

private theorem state_step_lower (s : ℕ) (e : Event) :
    (s:ℝ) + mark arrival e - (mark service e + mark anti e) ≤ (move s e : ℝ) := by
  rcases s with _ | _ | k <;>
    cases e <;> simp [move, mark, serviceMove, waitMove, Nat.cast_succ] <;> norm_num

private theorem state_lower (n s : ℕ) (w : Word n) :
    (s:ℝ) + count (fun _ => mark arrival) n s w -
        (count (fun _ => mark service) n s w + count (fun _ => mark anti) n s w)
      ≤ (endpoint n s w : ℝ) := by
  induction n generalizing s with
  | zero => simp [count, endpoint]
  | succ n ih =>
    simp only [count, endpoint]
    have hd := state_step_lower s (w 0)
    have hl := ih (move s (w 0)) (Fin.tail w)
    linarith

private theorem eventually_busy {r : Rates} (hr : Positive r) (h : r.mu+r.a < r.lam)
    (s : ℕ) (ω : ℕ → Event) (hmark : ∀ j : Event,
      Tendsto (fun n => count (fun _ => mark j) n s (firstEvents n ω)/(n:ℝ))
        atTop (𝓝 (probability r j))) :
    ∀ᶠ n in atTop, 2 ≤ endpoint n s (firstEvents n ω) := by
  let F (n : ℕ) : ℝ := count (fun _ => mark arrival) n s (firstEvents n ω) -
    (count (fun _ => mark service) n s (firstEvents n ω) +
      count (fun _ => mark anti) n s (firstEvents n ω))
  let d := probability r arrival - (probability r service + probability r anti)
  have hd : 0 < d := by
    dsimp only [d, probability]
    rw [← add_div, ← sub_div]
    exact div_pos (sub_pos.mpr h) (scale_pos hr)
  have hF : Tendsto (fun n => F n/(n:ℝ)) atTop (𝓝 d) := by
    simpa [F, d, sub_div, add_div] using (hmark arrival).sub ((hmark service).add (hmark anti))
  have htrend := hF.pos_mul_atTop hd (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have H : Tendsto F atTop atTop := by
    apply Tendsto.congr' _ htrend
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    exact div_mul_cancel₀ (F n) hn₀
  filter_upwards [H.eventually_ge_atTop 2] with n hn
  have hlo := state_lower n s (firstEvents n ω)
  have hlo' : (s:ℝ) + F n ≤ (endpoint n s (firstEvents n ω):ℝ) := by
    dsimp [F]
    linarith only [hlo]
  have hr' : (2:ℝ) ≤ (endpoint n s (firstEvents n ω):ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) s]
  exact_mod_cast hr'

private theorem eventually_count_diff (f g : ℕ → Event → ℝ) (s : ℕ) (ω : ℕ → Event)
    (hb : ∀ᶠ n in atTop, 2 ≤ endpoint n s (firstEvents n ω))
    (he : ∀ t, 2 ≤ t → ∀ e, f t e = g t e) :
    ∃ c : ℝ, ∀ᶠ n in atTop,
      count f n s (firstEvents n ω) - count g n s (firstEvents n ω) = c := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  refine ⟨count f N s (firstEvents N ω) - count g N s (firstEvents N ω),
    eventually_atTop.2 ⟨N, ?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [firstEvents_snoc, count_snoc, count_snoc, he _ (hN n hn)]
    linarith

private theorem tendsto_of_eventual_count_diff (f g : ℕ → Event → ℝ) (s : ℕ) (ω : ℕ → Event)
    (hb : ∀ᶠ n in atTop, 2 ≤ endpoint n s (firstEvents n ω))
    (he : ∀ t, 2 ≤ t → ∀ e, f t e = g t e)
    {c : ℝ}
    (H : Tendsto (fun n => count g n s (firstEvents n ω)/(n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => count f n s (firstEvents n ω)/(n:ℝ)) atTop (𝓝 c) := by
  obtain ⟨d,hd⟩ := eventually_count_diff f g s ω hb he
  have h0 : Tendsto (fun n : ℕ => d/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply Tendsto.congr' _ (by simpa using H.add h0)
  filter_upwards [hd] with n hn
  rw [← add_div]
  congr 1
  linarith

private theorem count_add_mark (i j : Event) (n s : ℕ) (w : Word n) :
    count (fun _ e => mark i e + mark j e) n s w =
      count (fun _ => mark i) n s w + count (fun _ => mark j) n s w := by
  induction n generalizing s with
  | zero => simp [count]
  | succ n ih => simp only [count, ih]; ring

private theorem supercritical_tendsto {r : Rates} (hr : Positive r) (h : r.mu+r.a < r.lam) (s : ℕ) :
    ∀ᵐ ω ∂streamLaw r, Tendsto (fun n => deletions n s (firstEvents n ω) /
      removals n s (firstEvents n ω)) atTop (𝓝 (r.a/(r.mu+r.a))) := by
  filter_upwards [mark_count_tendsto hr s] with ω hmark
  have hb := eventually_busy hr h s ω hmark
  have hd := tendsto_of_eventual_count_diff deleted (fun _ => mark anti) s ω hb
    (fun t ht e => by cases e <;> simp [deleted, mark, ht, show t ≠ 0 by omega]) (hmark anti)
  have hg : Tendsto (fun n => count (fun _ e => mark service e + mark anti e)
      n s (firstEvents n ω)/(n:ℝ)) atTop
      (𝓝 (probability r service + probability r anti)) := by
    simpa only [count_add_mark, add_div] using (hmark service).add (hmark anti)
  have hR := tendsto_of_eventual_count_diff removed (fun _ e => mark service e + mark anti e) s ω hb
    (fun t ht e => by cases e <;> simp [removed, deleted, mark, ht, show t ≠ 0 by omega]) hg
  have hsum : 0 < probability r service + probability r anti :=
    add_pos (div_pos hr.mu (scale_pos hr)) (div_pos hr.a (scale_pos hr))
  have heq : probability r anti / (probability r service + probability r anti) = r.a/(r.mu+r.a) := by
    simp only [probability, ← add_div]
    exact div_div_div_cancel_right₀ (scale_pos hr).ne' _ _
  rw [← heq]
  exact div_count_cancel hd hR hsum.ne'

end Supercritical

end
end OMA.X_mo_210007

open OMA.S_mo_210007 OMA.X_mo_210007

theorem OMA.solution : type_of% @OMA.S_mo_210007.main := by
  intro r hr
  refine ⟨stationary_characterization hr.lam hr.mu hr.a hr.v,
    fun p => stationary_flux hr.lam hr.mu hr.a hr.v p, ?_, ?_⟩
  · intro s
    by_cases h : r.mu+r.a < r.lam
    · simpa only [if_pos h] using supercritical_tendsto hr h s
    · simpa only [if_neg h, fraction] using subcritical_tendsto hr (le_of_not_gt h) s
  · intro h n s
    exact queue_second_bounds hr h n s
