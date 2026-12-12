import OMAStatements.S_mo_266008
import Mathlib

/-!
Kurisuto Asutora asked for the exact prime-product optimum in 2017.
@Genbox registered a finite inequality, already proved in closed PR 111171.
In addition to that inequality,
the argument below proves the exact supremum with every coefficient
strictly positive, using the closed-form output weights given by the cutoff
and proving nonattainment in the original open feasible set.
-/

namespace PrimeProduct
open Real

/-- The log of the objective factor when the log of the budget factor is x. -/
noncomputable def gain (p x : ℝ) := Real.log p - Real.log (p-1+Real.exp (-x))

/-- The optimal log budget allocation for a given scale T. -/
noncomputable def allocation (p T : ℝ) := max 0 (Real.log (T / (p-1)))

theorem gain_zero (p : ℝ) : gain p 0 = 0 := by simp [gain]
theorem allocation_nonneg (p T : ℝ) : 0 ≤ allocation p T := le_max_left _ _

theorem gain_mono {p : ℝ} (hp : 1 < p) : Monotone (gain p) := by
  intro x y h
  dsimp [gain]
  gcongr

theorem gain_nonneg {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) : 0 ≤ gain p x := by
  simpa [gain_zero] using gain_mono hp hx

private lemma slope_bound {p x a : ℝ} (hp : 1 < p) :
    gain p x ≤ gain p a + (Real.exp (-a)/(p-1+Real.exp (-a))) * (x-a) := by
  let q := Real.exp (-a)/(p-1+Real.exp (-a))
  have hd : 0 < p-1+Real.exp (-a) := by linarith [Real.exp_pos (-a)]
  have hd' : 0 < p-1+Real.exp (-x) := by linarith [Real.exp_pos (-x)]
  have hq : 0 ≤ q := div_nonneg (Real.exp_pos _).le hd.le
  have hq' : 0 ≤ 1-q := by
    have h : q ≤ 1 := (div_le_one hd).mpr (by linarith)
    linarith
  have cv := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (a-x)) hq' hq (show 1-q+q=1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at cv
  have ident : 1-q + q * Real.exp (a-x) = (p-1+Real.exp (-x))/(p-1+Real.exp (-a)) := by
    dsimp [q]
    field_simp [ne_of_gt hd]
    have he : Real.exp (-a) * Real.exp (a-x) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  rw [ident] at cv
  have h := Real.log_le_log (Real.exp_pos _) cv
  rw [Real.log_exp, Real.log_div hd'.ne' hd.ne'] at h
  change gain p x ≤ gain p a + q * (x-a)
  unfold gain
  linarith

theorem gain_le_input {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) : gain p x ≤ x := by
  have h := slope_bound (p:=p) (x:=x) (a:=0) hp
  simp only [gain_zero, neg_zero, Real.exp_zero, sub_add_cancel, zero_add, sub_zero] at h
  exact h.trans (mul_le_of_le_one_left hx ((div_le_one (by linarith)).mpr hp.le))

theorem allocation_zero {p T : ℝ} (hp : 1 < p) (hT : 0 < T) (h : T ≤ p-1) :
    allocation p T = 0 := by
  apply max_eq_left
  exact Real.log_nonpos (by positivity) ((div_le_one (by linarith)).mpr h)

private lemma allocation_active {p T : ℝ} (hp : 1 < p) (h : p-1 ≤ T) :
    allocation p T = Real.log (T/(p-1)) := by
  apply max_eq_right
  exact Real.log_nonneg ((one_le_div (by linarith)).mpr h)

theorem cutoff_support {p T : ℝ} (hp : 1 < p) (hT : 0 < T) {x : ℝ} (hx : 0 ≤ x) :
    gain p x ≤ gain p (allocation p T) + (1/(T+1))*(x-allocation p T) := by
  have h := slope_bound (x:=x) (a:=allocation p T) hp
  by_cases hl : p-1 ≤ T
  · have ha : Real.exp (-allocation p T) = (p-1)/T := by
      rw [allocation_active hp hl, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rwa [ha, show (p-1)/T / (p-1+(p-1)/T) = 1/(T+1) by
      field_simp [ne_of_gt hT, show p-1≠0 by linarith, show T+1≠0 by linarith]
      ] at h
  · have ha := allocation_zero hp hT (le_of_not_ge hl)
    rw [ha, gain_zero, neg_zero, Real.exp_zero, sub_add_cancel, sub_zero, zero_add] at h
    rw [ha, gain_zero, zero_add, sub_zero]
    exact h.trans (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by linarith) (by linarith)) hx)

theorem cutoff_strict {p T x : ℝ} (hp : 1 < p) (hT : 0 < T) (h : T < p-1) (hx : 0 < x) :
    gain p x < gain p (allocation p T) + (1/(T+1))*(x-allocation p T) := by
  rw [allocation_zero hp hT h.le, gain_zero, zero_add, sub_zero]
  have hb := slope_bound (x:=x) (a:=0) hp
  simp only [gain_zero, neg_zero, Real.exp_zero, sub_add_cancel, zero_add, sub_zero] at hb
  exact lt_of_le_of_lt hb (mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt (by linarith) (by linarith)) hx)

theorem gain_loss {p a t z : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    gain p a ≤ gain p ((1-t)*a+t*z) + t*a := by
  let b := (1-t)*a
  have h := slope_bound (p:=p) (x:=a) (a:=b) hp
  have hd : 0 < p-1+Real.exp (-b) := by linarith [Real.exp_pos (-b)]
  have hq : Real.exp (-b)/(p-1+Real.exp (-b)) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hdif : a-b = t*a := by dsimp [b]; ring
  rw [hdif] at h
  have hm := mul_le_mul_of_nonneg_right hq (mul_nonneg ht ha)
  have hg := gain_mono hp (show b ≤ (1-t)*a+t*z from le_add_of_nonneg_right (mul_nonneg ht hz))
  linarith

/-- The coarse registered inequality for finite products. -/
theorem finite_bound : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hf hY
  apply le_trans _ hY
  apply Finset.prod_le_prod
  · intro p h
    obtain ⟨hp,h0,h1⟩ := hf p h
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hr : f p / p ≤ f p := div_le_self h0 hp'
    exact inv_nonneg.mpr (by linarith)
  · intro p h
    obtain ⟨hp,h0,h1⟩ := hf p h
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hr : f p / p ≤ f p := div_le_self h0 hp'
    exact inv_anti₀ (by linarith) (by linarith)

end PrimeProduct

namespace PrimeProduct
open Real Filter
open scoped Topology

abbrev PrimeIndex := {p : ℕ // Nat.Prime p}

private lemma one_lt_prime (p : PrimeIndex) : (1:ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
private lemma two_le_prime (p : PrimeIndex) : (2:ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le

/-- Logarithmic budget allocations for the prime factors. -/
def Feasible (B : ℝ) (x : PrimeIndex → ℝ) :=
  (∀ p, 0 ≤ x p) ∧ Summable x ∧ (∑' p, x p) ≤ B

noncomputable def score (x : PrimeIndex → ℝ) : ℝ := ∑' p, gain (p.val : ℝ) (x p)
noncomputable def profile (T : ℝ) (p : PrimeIndex) := allocation (p.val : ℝ) T

private noncomputable def window (Y : ℝ) : Finset PrimeIndex :=
  (Finset.range (⌈Y⌉₊+2)).subtype Nat.Prime

private lemma profile_off {T Y : ℝ} (hT : 0 < T) (hTY : T ≤ Y) {p : PrimeIndex}
    (hp : p ∉ window Y) : profile T p = 0 := by
  apply allocation_zero (one_lt_prime p) hT
  have h : ⌈Y⌉₊+2 ≤ p.val := by
    simpa [window, Finset.mem_subtype, Finset.mem_range] using hp
  have h' : (⌈Y⌉₊ : ℝ) + 2 ≤ (p.val : ℝ) := by exact_mod_cast h
  linarith [Nat.le_ceil Y]

theorem profile_summable {T : ℝ} (hT : 0 < T) : Summable (profile T) :=
  summable_of_ne_finset_zero (s := window T) (fun _p hp => profile_off hT le_rfl hp)

private lemma gain_summable {x : PrimeIndex → ℝ} (h0 : ∀ p, 0 ≤ x p) (hs : Summable x) :
    Summable (fun p => gain (p.val : ℝ) (x p)) :=
  Summable.of_nonneg_of_le (fun p => gain_nonneg (one_lt_prime p) (h0 p))
    (fun p => gain_le_input (one_lt_prime p) (h0 p)) hs

/-- A cutoff exists at each positive log budget. -/
theorem cutoff_exists {B : ℝ} (hB : 0 < B) :
    ∃ T : ℝ, 1 < T ∧ (∑' p, profile T p) = B := by
  let Y := Real.exp B
  have hY : 1 < Y := (Real.one_lt_exp_iff.mpr hB)
  let S := window Y
  let b := fun T : ℝ => ∑ p ∈ S, profile T p
  have cont : ContinuousOn b (Set.Icc 1 Y) := by
    apply continuousOn_finsetSum
    intro p _
    change ContinuousOn (fun T : ℝ => max 0 (Real.log (T / ((p.val:ℝ)-1)))) _
    apply ContinuousOn.sup continuousOn_const
    apply ContinuousOn.log
    · exact continuousOn_id.div_const _
    · intro x hx
      have hp := one_lt_prime p
      have hx' := hx.1
      exact (div_pos (by linarith) (by linarith)).ne'
  have b1 : b 1 = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    exact allocation_zero (one_lt_prime p) zero_lt_one (by linarith [two_le_prime p])
  let two : PrimeIndex := ⟨2,Nat.prime_two⟩
  have twoS : two ∈ S := by
    change two ∈ window Y
    rw [window, Finset.mem_subtype, Finset.mem_range]
    change 2 < ⌈Y⌉₊ + 2
    have := Nat.ceil_pos.mpr (by linarith : 0 < Y)
    omega
  have btwo : profile Y two = B := by
    change max 0 (Real.log (Real.exp B / ((2:ℝ)-1))) = B
    norm_num [Real.log_exp, max_eq_right hB.le]
  have bY : B ≤ b Y := by
    rw [← btwo]
    exact Finset.single_le_sum (f := profile Y) (fun p _ => allocation_nonneg _ _) twoS
  obtain ⟨T,hTI,hval⟩ := intermediate_value_Icc hY.le cont (show B ∈ Set.Icc (b 1) (b Y) from ⟨b1 ▸ hB.le,bY⟩)
  have ht : 1 < T := lt_of_le_of_ne hTI.1 (fun he => by rw [← he, b1] at hval; linarith)
  exact ⟨T,ht,(tsum_eq_sum (s := S) (fun p hp => profile_off (by linarith) hTI.2 hp)).trans hval⟩

private lemma envelope {T B : ℝ} (hT : 0 < T) (hB : (∑' p, profile T p) = B)
    {x : PrimeIndex → ℝ} (hx : Feasible B x) :
    let e := fun p : PrimeIndex => gain (p.val : ℝ) (profile T p) + (1/(T+1))*(x p-profile T p)
    Summable e ∧ (∑' p, e p) ≤ score (profile T) := by
  dsimp only
  have ha := profile_summable hT
  have hg := gain_summable (x := profile T) (fun p => allocation_nonneg _ _) ha
  have hdiff := (hx.2.1.sub ha).mul_left (1/(T+1))
  refine ⟨hg.add hdiff, ?_⟩
  rw [hg.tsum_add hdiff, tsum_mul_left, hx.2.1.tsum_sub ha, hB]
  change score (profile T) + (1/(T+1))*((∑' p, x p)-B) ≤ _
  have hz : 0 ≤ 1/(T+1) := by positivity
  linarith [mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr hx.2.2)]

theorem relaxed_maximum {T B : ℝ} (hT : 0 < T) (hB : (∑' p, profile T p) = B) :
    Feasible B (profile T) ∧ ∀ x, Feasible B x → score x ≤ score (profile T) := by
  refine ⟨⟨fun _ => allocation_nonneg _ _,profile_summable hT,hB.le⟩,?_⟩
  intro x hx
  have e := envelope hT hB hx
  exact ((gain_summable hx.1 hx.2.1).tsum_le_tsum
    (fun p => cutoff_support (one_lt_prime p) hT (hx.1 p)) e.1).trans e.2

theorem strict_below {T B : ℝ} (hT : 0 < T) (hB : (∑' p, profile T p) = B)
    {x : PrimeIndex → ℝ} (hx : Feasible B x) (hpos : ∀ p, 0 < x p) :
    score x < score (profile T) := by
  obtain ⟨q,hq,qp⟩ := Nat.exists_infinite_primes (⌈T⌉₊+2)
  let Q : PrimeIndex := ⟨q,qp⟩
  have hq' : (⌈T⌉₊ : ℝ)+2 ≤ q := by exact_mod_cast hq
  have big : T < (Q.val : ℝ)-1 := by change T < (q:ℝ)-1; linarith [Nat.le_ceil T]
  have e := envelope hT hB hx
  exact lt_of_lt_of_le ((gain_summable hx.1 hx.2.1).tsum_lt_tsum
    (fun p => cutoff_support (one_lt_prime p) hT (hx.1 p))
    (cutoff_strict (one_lt_prime Q) hT big (hpos Q)) e.1) e.2

end PrimeProduct

namespace PrimeProduct
open Real

private lemma positive_baseline {B : ℝ} (hB : 0 < B) :
    ∃ z : PrimeIndex → ℝ, Feasible B z ∧ ∀ p, 0 < z p := by
  let g := fun n : ℕ => ((1:ℝ)/2)^n
  let c := fun p : PrimeIndex => g p.val
  have hc : Summable c := summable_geometric_two.comp_injective Subtype.val_injective
  have hsum : (∑' p, c p) ≤ 2 := by
    rw [← tsum_geometric_two]
    exact hc.tsum_le_tsum_of_inj (fun p : PrimeIndex => p.val) Subtype.val_injective
      (fun i _ => by positivity) (fun p => le_rfl) summable_geometric_two
  let z := fun p => (B/2) * c p
  have hpos (p : PrimeIndex) : 0 < z p := by dsimp [z,c,g]; positivity
  refine ⟨z,⟨fun p => (hpos p).le, hc.mul_left _,?_⟩,hpos⟩
  change (∑' p, (B/2)*c p) ≤ B
  rw [tsum_mul_left]
  linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ B/2)]

/-- With strictly positive weights on every prime, the same number is the sharp
supremum. Earlier lemmas show that every admissible value lies strictly below it. -/
theorem strict_supremum {T B : ℝ} (hT : 0 < T) (hB : 0 < B) (he : (∑' p, profile T p) = B) :
    IsLUB {v : ℝ | ∃ x, Feasible B x ∧ (∀ p, 0 < x p) ∧ score x = v}
      (score (profile T)) := by
  obtain ⟨z,zf,zpos⟩ := positive_baseline hB
  have opt := (relaxed_maximum hT he).1
  constructor
  · rintro v ⟨x,hx,hpos,rfl⟩
    exact (strict_below hT he hx hpos).le
  · intro L hL
    by_contra! hbad
    let d := score (profile T)-L
    have hd : 0 < d := sub_pos.mpr hbad
    let t := min (1/2 : ℝ) (d/(2*B))
    have ht : 0 < t := lt_min (by norm_num) (by positivity)
    have ht' : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have htb : t * B < d := by
      have h := min_le_right (1/2 : ℝ) (d/(2*B))
      have h' := (le_div_iff₀ (by positivity : 0 < 2*B)).mp h
      change t * (2*B) ≤ d at h'
      nlinarith
    let x := fun p => (1-t)*profile T p + t*z p
    have xpositive p : 0 < x p := by
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') (opt.1 p)) (mul_pos ht (zpos p))
    have xa := opt.2.1.mul_left (1-t)
    have xz := zf.2.1.mul_left t
    have xs : Summable x := xa.add xz
    have xf : Feasible B x := by
      refine ⟨fun p => (xpositive p).le,xs,?_⟩
      change (∑' p, ((1-t)*profile T p+t*z p)) ≤ B
      rw [xa.tsum_add xz, tsum_mul_left, tsum_mul_left, he]
      linarith [mul_le_mul_of_nonneg_left zf.2.2 ht.le]
    have xb : score x ≤ L := hL ⟨x,xf,xpositive,rfl⟩
    have xg := gain_summable xf.1 xs
    have tg := opt.2.1.mul_left t
    have hsum := (gain_summable opt.1 opt.2.1).tsum_le_tsum
      (fun p => gain_loss (one_lt_prime p) (opt.1 p) ht.le (zf.1 p)) (xg.add tg)
    change score (profile T) ≤ ∑' p : PrimeIndex, (gain (p.val : ℝ) (x p) + t * profile T p) at hsum
    rw [xg.tsum_add tg, tsum_mul_left, he] at hsum
    change score (profile T) ≤ score x + t*B at hsum
    dsimp [d] at htb
    linarith

end PrimeProduct

namespace PrimeProduct
open Real Filter
open scoped Topology

noncomputable def weight (x : PrimeIndex → ℝ) (p : PrimeIndex) := 1-Real.exp (-x p)

noncomputable def budgetFactor (f : PrimeIndex → ℝ) (p : PrimeIndex) := (1-f p)⁻¹
noncomputable def objectiveFactor (f : PrimeIndex → ℝ) (p : PrimeIndex) :=
  (1-f p / (p.val:ℝ))⁻¹

/-- Actual values of convergent prime products under the asker's strict positivity convention. -/
def Values (Y : ℝ) : Set ℝ :=
  {v | ∃ (f : PrimeIndex → ℝ) (D : ℝ),
    (∀ p, 0 < f p ∧ f p < 1) ∧ HasProd (budgetFactor f) D ∧ D ≤ Y ∧ HasProd (objectiveFactor f) v}

private lemma budget_weight (x : PrimeIndex → ℝ) (p : PrimeIndex) :
    budgetFactor (weight x) p = Real.exp (x p) := by simp [budgetFactor,weight,Real.exp_neg]

private lemma objective_weight (x : PrimeIndex → ℝ) (p : PrimeIndex) :
    objectiveFactor (weight x) p = Real.exp (gain (p.val:ℝ) (x p)) := by
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hden : 0 < (p.val:ℝ)-1+Real.exp (-x p) := by linarith [Real.exp_pos (-x p)]
  rw [gain, Real.exp_sub, Real.exp_log (by linarith : 0 < (p.val:ℝ)), Real.exp_log hden]
  unfold objectiveFactor weight
  rw [show 1-(1-Real.exp (-x p))/(p.val:ℝ) = ((p.val:ℝ)-1+Real.exp (-x p))/(p.val:ℝ) by
    field_simp [show (p.val:ℝ) ≠ 0 by linarith]
    ring, inv_div]

private lemma gain_sum {x : PrimeIndex → ℝ} {B : ℝ} (hx : Feasible B x) :
    Summable (fun p : PrimeIndex => gain (p.val:ℝ) (x p)) := by
  apply Summable.of_nonneg_of_le _ _ hx.2.1
  · exact fun p => gain_nonneg (by exact_mod_cast p.property.one_lt) (hx.1 p)
  · exact fun p => gain_le_input (by exact_mod_cast p.property.one_lt) (hx.1 p)

private lemma values_image {Y : ℝ} (hY : 1 < Y) :
    Values Y = Real.exp '' {v : ℝ | ∃ x, Feasible (Real.log Y) x ∧ (∀ p, 0 < x p) ∧ score x = v} := by
  ext v
  constructor
  · rintro ⟨f,D,hf,hD,hDY,hv⟩
    let x := fun p => -Real.log (1-f p)
    have x0 (p : PrimeIndex) : 0 < x p :=
      neg_pos.mpr (Real.log_neg (by linarith [(hf p).2]) (by linarith [(hf p).1]))
    have wf : weight x = f := by
      funext p
      simp only [weight,x,neg_neg,Real.exp_log (by linarith [(hf p).2] : 0 < 1-f p)]
      ring
    have Dpos : 0 < D := by
      apply lt_of_lt_of_le zero_lt_one
      apply ge_of_tendsto' hD
      intro s
      apply Finset.one_le_prod
      intro p _
      rw [← wf, budget_weight]
      exact Real.one_le_exp_iff.mpr (x0 p).le
    have sumx : HasSum x (Real.log D) := by
      have ht := (Real.continuousAt_log Dpos.ne').tendsto.comp hD
      apply ht.congr'
      apply Filter.Eventually.of_forall
      intro s
      change Real.log (∏ p ∈ s, budgetFactor f p) = ∑ p ∈ s, x p
      simp only [← wf, budget_weight, Real.log_prod (fun i _ => (Real.exp_pos (x i)).ne'), Real.log_exp]
    have fx : Feasible (Real.log Y) x := ⟨fun p => (x0 p).le,sumx.summable, sumx.tsum_eq ▸ Real.log_le_log Dpos hDY⟩
    refine ⟨score x,⟨x,fx,x0,rfl⟩, ?_⟩
    have hprod := (gain_sum fx).hasSum.rexp
    have hv' : HasProd (objectiveFactor f) (Real.exp (score x)) := by
      apply hprod.congr_fun
      intro p
      rw [← wf, objective_weight]; rfl
    exact hv'.unique hv
  · rintro ⟨v,⟨x,hx,hpos,rfl⟩,rfl⟩
    refine ⟨weight x, Real.exp (∑' p, x p), ?_, ?_, ?_, ?_⟩
    · intro p
      have h : Real.exp (-x p) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hpos p))
      unfold weight
      constructor <;> linarith [Real.exp_pos (-x p)]
    · exact hx.2.1.hasSum.rexp.congr_fun (budget_weight x)
    · exact (Real.le_log_iff_exp_le (by linarith)).mp hx.2.2
    · exact (gain_sum hx).hasSum.rexp.congr_fun (objective_weight x)

/-- The exact supremum for the original infinite products, and strict nonattainment. -/
theorem original_supremum {Y : ℝ} (hY : 1 < Y) :
    ∃ T : ℝ, 1 < T ∧ (∑' p, profile T p) = Real.log Y ∧
      IsLUB (Values Y) (Real.exp (score (profile T))) ∧
      ∀ v ∈ Values Y, v < Real.exp (score (profile T)) := by
  have hB := Real.log_pos hY
  obtain ⟨T,hT,he⟩ := cutoff_exists hB
  have hT' : 0 < T := by linarith
  let S := {v : ℝ | ∃ x, Feasible (Real.log Y) x ∧ (∀ p, 0 < x p) ∧ score x = v}
  have hs : IsLUB S (score (profile T)) := strict_supremum hT' hB he
  have strict (v : ℝ) (hv : v ∈ S) : v < score (profile T) := by
    obtain ⟨x,hx,hpos,rfl⟩ := hv
    exact strict_below hT' he hx hpos
  rw [values_image hY]
  refine ⟨T,hT,he,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (Real.exp_lt_exp.mpr (strict v hv)).le
  · intro L hL
    have ne : S.Nonempty := hs.nonempty
    obtain ⟨v,hv⟩ := ne
    have hLp : 0 < L := (Real.exp_pos _).trans_le (hL ⟨v,hv,rfl⟩)
    apply (Real.le_log_iff_exp_le hLp).mp
    exact hs.2 (fun z hz => (Real.le_log_iff_exp_le hLp).mpr (hL ⟨z,hz,rfl⟩))
  · rintro _ ⟨v,hv,rfl⟩
    exact Real.exp_lt_exp.mpr (strict v hv)

end PrimeProduct

namespace PrimeProduct
open Real

theorem unique_cutoff {T U : ℝ} (hT : 1 < T) (hU : 1 < U)
    (h : (∑' p, profile T p) = ∑' p, profile U p) : T = U := by
  have strict {a b : ℝ} (ha : 1 < a) (hab : a < b) :
      (∑' p, profile a p) < ∑' p, profile b p := by
    let two : PrimeIndex := ⟨2,Nat.prime_two⟩
    have ht (u : ℝ) (hu : 1 < u) : profile u two = Real.log u := by
      change max 0 (Real.log (u/((2:ℝ)-1))) = Real.log u
      norm_num [max_eq_right (Real.log_nonneg hu.le)]
    apply (profile_summable (by linarith : 0<a)).tsum_lt_tsum (i:=two) _
      (show profile a two < profile b two by rw [ht a ha, ht b (ha.trans hab)]; exact Real.log_lt_log (by linarith) hab)
      (profile_summable (by linarith : 0<b))
    intro p
    change max 0 (Real.log (a/((p.val:ℝ)-1))) ≤ max 0 (Real.log (b/((p.val:ℝ)-1)))
    have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
    exact max_le_max_left _ (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hab.le (by linarith)))
  rcases lt_trichotomy T U with hlt | he | hgt
  · exact False.elim ((ne_of_lt (strict hT hlt)) h)
  · exact he
  · exact False.elim ((ne_of_lt (strict hU hgt)) h.symm)

/-- The original coefficients in the relaxed optimizer. -/
theorem weight_profile (p : PrimeIndex) {T : ℝ} (hT : 0 < T) :
    weight (profile T) p = max 0 (1 - ((p.val : ℝ)-1) / T) := by
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  by_cases h : (p.val:ℝ)-1 ≤ T
  · have h' : 0 ≤ Real.log (T/((p.val:ℝ)-1)) := Real.log_nonneg ((one_le_div (by linarith)).mpr h)
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one hT).mpr h))]
    simp [weight,profile,allocation,max_eq_right h',Real.exp_neg,Real.exp_log (by positivity : 0<T/((p.val:ℝ)-1))]
  · have h' := le_of_not_ge h
    rw [max_eq_left (sub_nonpos.mpr ((one_le_div hT).mpr h'))]
    simp [weight,profile,allocation_zero hp hT h']

/-- Finite formula for the optimal product at parameter T. -/
theorem finite_formula {T : ℝ} (hT : 1 < T) :
    Real.exp (score (profile T)) =
      ∏ p ∈ (Finset.range (⌈T⌉₊+2)).subtype Nat.Prime,
        (1 - max 0 (1 - ((p.val:ℝ)-1)/T) / (p.val:ℝ))⁻¹ := by
  let s : Finset PrimeIndex := (Finset.range (⌈T⌉₊+2)).subtype Nat.Prime
  have hpT : 0 < T := by linarith
  rw [score, tsum_eq_sum (s:=s) (fun p hp => ?_), Real.exp_sum]
  · apply Finset.prod_congr rfl
    intro p _
    rw [← objective_weight]
    simp only [objectiveFactor,weight_profile p hpT]
  · have q : T ≤ (p.val:ℝ)-1 := by
      have h : ⌈T⌉₊ + 2 ≤ p.val := by simpa [s,Finset.mem_subtype,Finset.mem_range] using hp
      have h' : (⌈T⌉₊:ℝ)+2 ≤ p.val := by exact_mod_cast h
      linarith [Nat.le_ceil T]
    rw [profile,allocation_zero (by exact_mod_cast p.property.one_lt) hpT q,gain_zero]

end PrimeProduct

namespace PrimeProduct
open Real

/-- The finite set of primes receiving a positive allocation. -/
noncomputable def active (T : ℝ) : Finset PrimeIndex :=
  ((Finset.range (⌈T⌉₊+2)).subtype Nat.Prime).filter (fun p => (p.val:ℝ)-1 < T)

private lemma mem_active {p : PrimeIndex} {T : ℝ} :
    p ∈ active T ↔ (p.val:ℝ)-1 < T := by
  have hr (h : (p.val:ℝ)-1 < T) : p.val < ⌈T⌉₊ + 2 := by
    by_contra! bad
    have hc : (⌈T⌉₊ : ℝ)+2 ≤ p.val := by exact_mod_cast bad
    linarith [Nat.le_ceil T]
  simp only [active,Finset.mem_filter,Finset.mem_subtype,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨hr h,h⟩⟩

/-- Both the budget equation determining T and the optimal objective have explicit finite products. -/
theorem closed_products {T : ℝ} (hT : 1 < T) :
    Real.exp (∑' p, profile T p) = (∏ p ∈ active T, T/((p.val:ℝ)-1)) ∧
    Real.exp (score (profile T)) =
      ∏ p ∈ active T, (p.val:ℝ)*T/(((p.val:ℝ)-1)*(T+1)) := by
  have ht : 0 < T := by linarith
  have off (p : PrimeIndex) (h : p ∉ active T) : profile T p = 0 :=
    allocation_zero (by exact_mod_cast p.property.one_lt) ht (le_of_not_gt (fun hh => h (mem_active.mpr hh)))
  have on (p : PrimeIndex) (h : p ∈ active T) : profile T p = Real.log (T/((p.val:ℝ)-1)) := by
    have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
    have hl := (mem_active.mp h).le
    exact max_eq_right (Real.log_nonneg ((one_le_div (by linarith)).mpr hl))
  constructor
  · rw [tsum_eq_sum off, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p h
    have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
    rw [on p h,Real.exp_log (by positivity)]
  · rw [score,tsum_eq_sum (s:=active T) (fun p hp => by rw [off p hp,gain_zero]),Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p h
    have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
    have e : Real.exp (-profile T p) = ((p.val:ℝ)-1)/T := by
      rw [on p h,Real.exp_neg,Real.exp_log (by positivity),inv_div]
    have hd : 0 < (p.val:ℝ)-1 + ((p.val:ℝ)-1)/T := by positivity
    rw [gain,Real.exp_sub,e,Real.exp_log (by linarith),Real.exp_log hd]
    field_simp [hd.ne',ht.ne',show (p.val:ℝ)-1 ≠ 0 by linarith,show T+1≠0 by linarith]

end PrimeProduct

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := PrimeProduct.finite_bound
