import OMAReductions.R_Erdos50_erdos_50_R3_H4_R2
import Mathlib

-- Step Erdos50.erdos_50.R3.H4.R2.H2
-- Credit: @chaselario
-- The logarithmic estimates and chain rule below adapt the corresponding calculations of
-- @ordinarybob in https://github.com/lefttosolve2/open-math-agents/pull/256208.
-- The new bridge is to condition on the whole omitted prime shift. Local concentration
-- of the truncated law then converts its first moment into a uniform cut error.

open Filter Finset Real Topology
open scoped Classical
noncomputable section
namespace E50Analysis
def jump (p : ℕ) := -Real.log (1-1/(p:ℝ))
def primeSet (T : Finset ℕ) := ∀ p ∈ T, Nat.Prime p
lemma cutoff_increment_bound {p : ℕ} (hp : 2 ≤ p) : jump p ≤ 1/((p:ℝ)-1) := by
  have one : (1 : ℝ) < p := by exact_mod_cast hp
  have pp : 0 < (p:ℝ) := by linarith
  have u : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one pp).mpr one)
  have l := Real.one_sub_inv_le_log_of_pos u
  have e : (1-1/(p:ℝ))⁻¹-1=1/((p:ℝ)-1) := by
    field_simp [pp.ne', u.ne', (sub_pos.mpr one).ne']
    ring
  unfold jump
  linarith

lemma pi_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ c * n := by
  have a := (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have b := Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((log 4 + 1) / c))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually a,
    tendsto_natCast_atTop_atTop.eventually b, eventually_ge_atTop 2] with n h₁ h₂ hn
  rw [Nat.floor_natCast] at h₁
  have pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  apply h₁.trans
  rw [div_le_iff₀ pos, mul_right_comm c]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h₂ |>.trans_eq (mul_comm _ _)) (by positivity)

lemma finite_segment_bound (c : ℝ) (C n : ℕ) (hn : 0 < n)
    (hπ : (Nat.primeCounting (C*n) : ℝ) ≤ c * (C*n:ℕ))
    (T : Finset ℕ) (hT : primeSet T) (above : ∀ q ∈ T,n < q) :
    (∑ q ∈ T with q ≤ C*n, jump q/(q:ℝ)) ≤ c * C / n := by
  have hn' : 0 < (n:ℝ) := by positivity
  have sub : T.filter (fun q => q ≤ C*n) ⊆ Nat.primesLE (C*n) := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2, hT _ (mem_filter.mp hp).1⟩
  have card := Finset.card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at card
  calc
    _ ≤ ∑ _q ∈ T.filter (fun q => q ≤ C*n), (1/(n:ℝ))/n := by
      apply sum_le_sum
      intro q hq
      have h := above q (mem_filter.mp hq).1
      have lo : (n:ℝ) + 1 ≤ q := by exact_mod_cast h
      have h' : (n:ℝ) ≤ q - 1 := by linarith
      have h'' : (n:ℝ) ≤ q := by linarith
      apply (div_le_div_of_nonneg_right (cutoff_increment_bound (hT _ (mem_filter.mp hq).1).two_le)
        (hn'.le.trans h'')).trans
      gcongr
    _ ≤ c * ((C*n:ℕ):ℝ) * (1/(n:ℝ)/n) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr card).trans hπ) (by positivity)
    _ = _ := by push_cast; field_simp
def LargePrimeEstimate : Prop := ∀ (K : ℕ), 0 < K → ∀ T : Finset ℕ, primeSet T →
    (∀ q ∈ T,K < q) → (∑ q ∈ T,jump q/(q:ℝ)) ≤ 1/(K:ℝ)

lemma prime_tail_small (cutoff : LargePrimeEstimate) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Finset ℕ, primeSet T → (∀ p ∈ T,n < p) →
    (∑ p ∈ T, jump p/(p:ℝ)) ≤ ε/n := by
  obtain ⟨C,hC⟩ := exists_nat_gt (2/ε)
  have cp : 0 < (C:ℝ) := lt_trans (by positivity) hC
  have cpn : 0 < C := by exact_mod_cast cp
  let c : ℝ := ε / (2*C)
  have cpos : 0 < c := by unfold c; positivity
  have hl : Tendsto (fun n : ℕ => C * n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_left n cpn) tendsto_id
  filter_upwards [hl.eventually (pi_small c cpos), eventually_ge_atTop 1] with n hn hpos
  intro T hT ha
  change 0 < n at hpos
  have np : 0 < (n:ℝ) := by positivity
  rw [← Finset.sum_filter_add_sum_filter_not T (fun q => q ≤ C*n)]
  have seg := finite_segment_bound c C n hpos hn T hT ha
  have rest := cutoff (C*n) (by positivity) (T.filter (fun q => ¬ q ≤ C*n))
    (fun p hp => hT p (mem_filter.mp hp).1) (fun p hp => lt_of_not_ge (mem_filter.mp hp).2)
  refine (add_le_add seg rest).trans ?_
  push_cast
  unfold c
  have ch := (div_lt_iff₀ hε).mp hC
  field_simp
  nlinarith

def atom (D : Finset ℕ) := ∑ p ∈ D, jump p
def weight (P D : Finset ℕ) :=
  (∏ p ∈ P, (1 - 1 / (p:ℝ))) / (∏ p ∈ D, ((p:ℝ)-1))
def avg (P : Finset ℕ) (f : ℝ → ℝ) :=
  ∑ D ∈ P.powerset, weight P D * f (atom D)

lemma jump_nonneg {p : ℕ} (hp : Nat.Prime p) : 0 ≤ jump p := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.two_le
  have pp : (0:ℝ) < p := by linarith
  apply neg_nonneg.mpr
  exact log_nonpos (sub_nonneg.mpr ((div_le_one pp).mpr hp'.le)) (sub_le_self _ (by positivity))

lemma atom_nonneg {P : Finset ℕ} (hP : primeSet P) : 0 ≤ atom P :=
  Finset.sum_nonneg fun p hp => jump_nonneg (hP p hp)

lemma weight_nonneg {P D : Finset ℕ} (hP : primeSet P) (hD : D ⊆ P) : 0 ≤ weight P D := by
  have gt (p : ℕ) (h : p ∈ P) : (1:ℝ) < p := by exact_mod_cast (hP p h).two_le
  apply div_nonneg
  · apply Finset.prod_nonneg
    intro p hp
    exact sub_nonneg.mpr ((div_le_one (by linarith [gt p hp] : (0:ℝ) < p)).mpr (gt p hp).le)
  · exact Finset.prod_nonneg fun p hp => sub_nonneg.mpr (gt p (hD hp)).le

lemma avg_le {P : Finset ℕ} (hP : primeSet P) {f g : ℝ → ℝ} (h : ∀ r, 0 ≤ r → f r ≤ g r) :
    avg P f ≤ avg P g := by
  apply Finset.sum_le_sum
  intro D hD
  have sub := mem_powerset.mp hD
  exact mul_le_mul_of_nonneg_left (h _ (atom_nonneg fun p hp => hP p (sub hp))) (weight_nonneg hP sub)

def InsertLaw : Prop := ∀ (P : Finset ℕ) (p : ℕ), p ∉ P → Nat.Prime p → ∀ f : ℝ → ℝ,
    avg (insert p P) f = (1-1/(p:ℝ))*avg P f + (1/(p:ℝ))*avg P (fun x => f (x+jump p))

lemma avg_const (law : InsertLaw) {P : Finset ℕ} (hP : primeSet P) (a : ℝ) :
    avg P (fun _ => a) = a := by
  induction P using Finset.induction_on with
  | empty => simp [avg, weight]
  | @insert p P hp ih =>
    have h := ih (fun q hq => hP q (mem_insert_of_mem hq))
    rw [law P p hp (hP _ (mem_insert_self _ _)), h]
    ring

lemma avg_add (P : Finset ℕ) (f g : ℝ → ℝ) :
    avg P (fun x => f x + g x) = avg P f + avg P g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_sub (P : Finset ℕ) (f g : ℝ → ℝ) :
    avg P (fun x => f x - g x) = avg P f - avg P g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_mul (P : Finset ℕ) (a : ℝ) (f : ℝ → ℝ) :
    avg P (fun x => a * f x) = a * avg P f := by
  simp only [avg, mul_sum, mul_left_comm a]

lemma avg_union (law : InsertLaw) {P T : Finset ℕ} (hT : primeSet T) (sep : Disjoint P T)
    (f : ℝ → ℝ) : avg (P ∪ T) f = avg T (fun t => avg P (fun x => f (x+t))) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp [avg,weight,atom]
  | @insert p T hp ih =>
    have pr := hT p (mem_insert_self _ _)
    have h : primeSet T := fun q hq => hT q (mem_insert_of_mem hq)
    have d : Disjoint P T := disjoint_left.mpr fun q hq ht =>
      disjoint_left.mp sep hq (mem_insert_of_mem ht)
    have n : p ∉ P ∪ T := fun e => (mem_union.mp e).elim
      (fun a => disjoint_left.mp sep a (mem_insert_self _ _)) hp
    have e : P ∪ insert p T = insert p (P ∪ T) := by ext; simp
    rw [e, law _ _ n pr, law _ _ hp pr, ih h d, ih h d]
    simp only [add_assoc]
def part (P : Finset ℕ) (n : ℕ) := ∑ p ∈ P, if p ∣ n then jump p else 0

def block (P : Finset ℕ) (M d : ℕ) (f : ℝ → ℝ) :=
  ∑ n ∈ Finset.Ioc 0 M, if d ∣ n then f (part P n) else 0

lemma block_insert {P : Finset ℕ} {p M d : ℕ} (fresh : p ∉ P) (cop : Nat.Coprime d p)
    (f : ℝ → ℝ) : block (insert p P) M d f =
    block P M d f + block P M (d*p) (fun x => f (x+jump p)) - block P M (d*p) f := by
  unfold block
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  have both : d*p ∣ n ↔ d ∣ n ∧ p ∣ n :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have ins : part (insert p P) n = part P n + (if p ∣ n then jump p else 0) := by
    unfold part; rw [sum_insert fresh,add_comm]
  simp only [ins, both]
  by_cases hd : d ∣ n <;> by_cases hp : p ∣ n <;> simp [hd,hp]

lemma block_periodic (law : InsertLaw) (M : ℕ) {P : Finset ℕ} (hP : primeSet P)
    {d : ℕ} (hd : 0 < d) (outside : ∀ q ∈ P, ¬q ∣ d) (full : d * (∏ q ∈ P,q) ∣ M)
    (f : ℝ → ℝ) : block P M d f = (M:ℝ)/d * avg P f := by
  induction P using Finset.induction_on generalizing d f with
  | empty =>
    have hdM : d ∣ M := by simpa using full
    unfold block
    have e : ∀ n : ℕ, part ∅ n = 0 := by simp [part]
    simp only [e]
    rw [← Finset.sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div,
      nsmul_eq_mul, Nat.cast_div hdM (by positivity : (d:ℝ) ≠ 0)]
    simp [avg,weight,atom]
  | @insert p P fresh ih =>
    have hp := hP p (mem_insert_self _ _)
    have dp := hp.coprime_iff_not_dvd.mpr (outside _ (mem_insert_self _ _))
    have h : primeSet P := fun q hq => hP q (mem_insert_of_mem hq)
    have ho : ∀ q ∈ P, ¬ q ∣ d := fun q hq => outside _ (mem_insert_of_mem hq)
    have ho' : ∀ q ∈ P, ¬ q ∣ d*p := by
      intro q hq hv
      refine (h q hq).dvd_mul.mp hv |>.elim (ho q hq) ?_
      intro hqp
      exact fresh (((Nat.prime_dvd_prime_iff_eq (h q hq) hp).mp hqp) ▸ hq)
    rw [prod_insert fresh, ← mul_assoc] at full
    have full' : d * (∏ q ∈ P,q) ∣ M := by
      rw [mul_right_comm] at full
      exact dvd_of_mul_right_dvd full
    have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have dd : 0 < (d:ℝ) := by positivity
    rw [block_insert fresh dp.symm, law _ _ fresh hp, ih h hd ho full',
      ih h (Nat.mul_pos hd hp.pos) ho' full, ih h (Nat.mul_pos hd hp.pos) ho' full, Nat.cast_mul]
    ring

lemma periodic (law : InsertLaw) {M : ℕ} {P : Finset ℕ} (hP : primeSet P)
    (full : (∏ q ∈ P,q) ∣ M) (f : ℝ → ℝ) :
    (∑ n ∈ Finset.Ioc 0 M, f (part P n)) = (M:ℝ) * avg P f := by
  have out : ∀ q ∈ P, ¬ q ∣ 1 := fun q hq => (hP q hq).not_dvd_one
  simpa [block] using block_periodic law M hP Nat.one_pos out (by simpa) f

lemma sample_tail {K M : ℕ} (hk : 0 < K) (cutoff : LargePrimeEstimate)
    {T : Finset ℕ} (hT : primeSet T) (ha : ∀ p ∈ T, K < p) :
    (∑ n ∈ Finset.Ioc 0 M, part T n) ≤ (M:ℝ) * (1/K) := by
  unfold part
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cutoff K hk T hT ha) (Nat.cast_nonneg M))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
  have pp : 0 < (p:ℝ) := by exact_mod_cast (hT p hp).pos
  have bound : ((M/p:ℕ):ℝ) ≤ (M:ℝ)/p := by
    rw [le_div_iff₀ pp]
    exact_mod_cast Nat.div_mul_le_self M p
  exact (mul_le_mul_of_nonneg_right bound (jump_nonneg (hT p hp))).trans_eq (by ring)

def ps (m : ℕ) := Nat.primesLE m

lemma ps_ok (m : ℕ) : primeSet (ps m) := fun _ h => Nat.prime_of_mem_primesLE h

lemma part_as_atom (M n : ℕ) (hn : 0 < n) (bound : n ≤ M) :
    part (ps M) n = atom n.primeFactors := by
  unfold atom part
  rw [← sum_filter]
  have same : (ps M).filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    rw [mem_filter, Nat.mem_primeFactors, ps, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2,hn.ne'⟩,
      fun h => ⟨⟨(Nat.le_of_dvd hn h.2.1).trans bound,h.1⟩,h.2.1⟩⟩
  rw [same]

lemma totient_atom (n : ℕ) : (n.totient : ℝ) = n * Real.exp (-atom n.primeFactors) := by
  have e := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at e
  rw [e, atom, ← sum_neg_distrib, Real.exp_sum]
  congr 1
  apply prod_congr rfl
  intro p hp
  have gt : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  unfold jump
  rw [neg_neg, Real.exp_log (sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr gt)),one_div]

lemma totient_threshold (M n : ℕ) (hn : 0 < n) (bound : n ≤ M) (t : ℝ) :
    (n.totient : ℝ) < Real.exp (-t) * n ↔ t < part (ps M) n := by
  rw [part_as_atom M n hn bound, totient_atom, mul_comm (Real.exp _),
    mul_lt_mul_iff_right₀ (by positivity : 0 < (n:ℝ)), Real.exp_lt_exp, neg_lt_neg_iff]

lemma part_relation {M K : ℕ} (le : K ≤ M) (n : ℕ) :
    part (ps M) n = part (ps K) n + part (ps M \ ps K) n := by
  have sub : ps K ⊆ ps M := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans le, Nat.prime_of_mem_primesLE hp⟩
  unfold part
  rw [add_comm, sum_sdiff sub]

lemma part_nonneg {P : Finset ℕ} (hP : primeSet P) (n : ℕ) : 0 ≤ part P n := by
  apply sum_nonneg
  intro p hp
  split_ifs
  · exact jump_nonneg (hP p hp)
  · exact le_rfl

def below (t x : ℝ) : ℝ := if x ≤ t then 1 else 0
def F (K : ℕ) (t : ℝ) := avg (ps K) (below t)
def empirical (M : ℕ) (t : ℝ) := (∑ n ∈ Finset.Ioc 0 M, below t (part (ps M) n)) / M
def cdf (f : ℝ → ℝ) (t : ℝ) := if t < 0 then 0 else 1 - f (Real.exp (-t))
def IsLaw (f : ℝ → ℝ) : Prop :=
  ∀ c ∈ Set.Icc (0 : ℝ) 1, {n : ℕ | (n.totient : ℝ) < c * n}.HasDensity (f c)

lemma below_mono {x y t : ℝ} (h : x ≤ y) : below t y ≤ below t x := by
  unfold below; split_ifs <;> linarith

lemma below_le (x t : ℝ) : below t x ≤ 1 := by unfold below; split_ifs <;> norm_num

lemma below_nonneg (x t : ℝ) : 0 ≤ below t x := by unfold below; split_ifs <;> norm_num

lemma F_bound (law : InsertLaw) (K : ℕ) (t : ℝ) : 0 ≤ F K t ∧ F K t ≤ 1 := by
  constructor
  · exact (avg_const law (ps_ok K) 0).symm.le.trans (avg_le (ps_ok K) fun x _ => below_nonneg x t)
  · exact (avg_le (ps_ok K) (f := below t) (g := fun _ => 1)
      (fun x _ => below_le x t)).trans_eq (avg_const law (ps_ok K) 1)

lemma empirical_eq (M : ℕ) (hM : 0 < M) (t : ℝ) :
    empirical M t = 1 - (({n : ℕ | (n.totient : ℝ) < Real.exp (-t) * n} ∩ Set.Iio (M+1)).ncard : ℝ)/M := by
  let bad := fun n : ℕ => (n.totient : ℝ) < Real.exp (-t) * n
  have same : {n : ℕ | bad n} ∩ Set.Iio (M+1) =
      ((Finset.Ioc 0 M).filter bad : Finset ℕ) := by
    ext n
    change bad n ∧ n < M+1 ↔ n ∈ (Finset.Ioc 0 M).filter bad
    rw [mem_filter, mem_Ioc]
    have h : bad n → 0 < n := by rintro hb; by_contra! he; simp [bad, Nat.eq_zero_of_le_zero he] at hb
    exact ⟨fun h₁ => ⟨⟨h h₁.1,Nat.le_of_lt_succ h₁.2⟩,h₁.1⟩,
      fun h₁ => ⟨h₁.2,Nat.lt_succ_of_le h₁.1.2⟩⟩
  change empirical M t = 1 - (({n : ℕ | bad n} ∩ Set.Iio (M+1)).ncard:ℝ)/M
  rw [same, Set.ncard_coe_finset]
  have eqsum : (∑ n ∈ Finset.Ioc 0 M, below t (part (ps M) n)) =
      ∑ n ∈ Finset.Ioc 0 M, ((1:ℝ) - if bad n then 1 else 0) := by
    apply sum_congr rfl
    intro n hn
    have iff : bad n ↔ t < part (ps M) n := totient_threshold M n (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2 t
    unfold below
    split_ifs <;> norm_num
    all_goals grind
  unfold empirical
  rw [eqsum,sum_sub_distrib,← sum_filter,sum_const,sum_const,Nat.card_Ioc,Nat.sub_zero,
      nsmul_eq_mul, nsmul_eq_mul, mul_one,mul_one,sub_div,div_self (by positivity : (M:ℝ) ≠ 0)]

lemma empirical_limit {f : ℝ → ℝ} (hf : IsLaw f) (t : ℝ) :
    Tendsto (fun M => empirical M t) atTop (𝓝 (cdf f t)) := by
  unfold cdf
  split_ifs with ht
  · apply tendsto_const_nhds.congr'
    filter_upwards with M
    have e : (∑ n ∈ Finset.Ioc 0 M, below t (part (ps M) n)) = 0 :=
      sum_eq_zero (fun n _ => if_neg (not_le.mpr (ht.trans_le (part_nonneg (ps_ok M) n))))
    simp [empirical,e]
  · have h := hf (Real.exp (-t)) ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    unfold Set.HasDensity Set.partialDensity at h
    simp only [Set.inter_univ,Set.univ_inter, Nat.ncard_Iio] at h
    have h' := h.comp (tendsto_add_atTop_nat 1)
    have hratio : Tendsto (fun M : ℕ => ((M+1:ℕ):ℝ)/M) atTop (𝓝 1) := by
      have z : Tendsto (fun M : ℕ => 1/(M:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h₁ := (tendsto_const_nhds (x := (1:ℝ))).add z
      rw [add_zero] at h₁
      apply h₁.congr'
      filter_upwards [eventually_gt_atTop 0] with M hM
      push_cast
      rw [add_div, div_self (by positivity : (M:ℝ) ≠ 0)]
    have hm := h'.mul hratio
    rw [mul_one] at hm
    apply ((tendsto_const_nhds (x := (1:ℝ))).sub hm).congr'
    filter_upwards [eventually_gt_atTop 0] with M hM
    rw [empirical_eq M hM]
    simp only [Function.comp_apply]
    field_simp

lemma sub_ps (K M : ℕ) (h : K ≤ M) : ps K ⊆ ps M :=
  fun _ hp => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans h, Nat.prime_of_mem_primesLE hp⟩

lemma tail_ok (K M : ℕ) : primeSet (ps M \ ps K) := fun p hp => ps_ok M p (mem_sdiff.mp hp).1
lemma tail_gt (K M : ℕ) : ∀ p ∈ ps M \ ps K, K < p := by
  intro p hp
  exact lt_of_not_ge fun le => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨le,tail_ok K M p hp⟩)

lemma below_shift (x t u h : ℝ) (hu : 0 ≤ u) (hh : 0 < h) :
    below t x ≤ below (t+h) (x+u) + u / h := by
  by_cases lt : h ≤ u
  · exact (below_le _ _).trans (((one_le_div hh).mpr lt).trans (le_add_of_nonneg_left (below_nonneg _ _)))
  · have : 0 ≤ u / h := by positivity
    unfold below; split_ifs <;> linarith

lemma empirical_compare (law : InsertLaw) (cutoff : LargePrimeEstimate) (K M : ℕ)
    (hK : 0 < K) (hKM : K ≤ M) (full : (∏ q ∈ ps K,q) ∣ M) (t h : ℝ) (hh : 0 < h) :
    empirical M t ≤ F K t ∧ F K t ≤ empirical M (t+h) + (1/K)/h := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast hK.trans_le hKM
  unfold empirical F
  constructor
  · rw [div_le_iff₀ mp, mul_comm, ← periodic law (ps_ok K) full]
    apply sum_le_sum
    intro n _
    rw [part_relation hKM]
    exact below_mono (le_add_of_nonneg_right (part_nonneg (tail_ok K M) n))
  · rw [← sub_le_iff_le_add,le_div_iff₀ mp,sub_mul,mul_comm (avg _ _),
      ← periodic law (ps_ok K) full,sub_le_iff_le_add]
    have bound := sample_tail (M := M) hK cutoff (tail_ok K M) (tail_gt K M)
    refine le_trans ?_ (add_le_add_right (show (∑ n ∈ Finset.Ioc 0 M,part (ps M \ ps K) n/h) ≤ (1/(K:ℝ))/h*M from ?_) _)
    · rw [← sum_add_distrib]
      apply sum_le_sum
      intro n _
      rw [part_relation hKM]
      exact below_shift _ _ _ _ (part_nonneg (tail_ok K M) n) hh
    · rw [← sum_div]
      exact (div_le_div_of_nonneg_right bound hh.le).trans_eq (by ring)

lemma coarse (law : InsertLaw) (cutoff : LargePrimeEstimate) {f : ℝ → ℝ}
    (hf : IsLaw f) {K : ℕ} (hK : 0 < K) (t h : ℝ) (hh : 0 < h) :
    cdf f t ≤ F K t ∧ F K t ≤ cdf f (t+h) + (1/K)/h := by
  let d := ∏ q ∈ ps K,q
  have dp : 0 < d := Finset.prod_pos fun p hp => (ps_ok K p hp).pos
  have co : Tendsto (fun M : ℕ => d*M) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun M => Nat.le_mul_of_pos_left M dp) tendsto_id
  have H : ∀ᶠ M : ℕ in atTop, empirical (d*M) t ≤ F K t ∧
      F K t ≤ empirical (d*M) (t+h) + (1/K)/h := by
    filter_upwards [co.eventually (eventually_ge_atTop K)] with M hm
    exact empirical_compare law cutoff K (d*M) hK hm (dvd_mul_right d M) t h hh
  exact ⟨le_of_tendsto ((empirical_limit hf t).comp co) (H.mono fun _ h => h.1),
    ge_of_tendsto (((empirical_limit hf (t+h)).comp co).add tendsto_const_nhds)
      (H.mono fun _ h => h.2)⟩

lemma cdf_unit {f : ℝ → ℝ} (hf : IsLaw f) (t : ℝ) : 0 ≤ cdf f t ∧ cdf f t ≤ 1 := by
  unfold cdf
  split_ifs with ht
  · exact ⟨le_rfl,zero_le_one⟩
  have h := hf (Real.exp (-t)) ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have up : f (Real.exp (-t)) ≤ 1 := by
    apply le_of_tendsto h
    filter_upwards with n
    exact Set.partialDensity_le_one _ _ n
  exact ⟨sub_nonneg.mpr up, sub_le_self _ h.nonneg⟩

lemma F_mono (K : ℕ) : Monotone (F K) := by
  intro x y hxy
  apply avg_le (ps_ok K)
  intro r _
  unfold below
  split_ifs <;> linarith

lemma convolution (law : InsertLaw) {K M : ℕ} (hKM : K ≤ M) (s : ℝ) :
    F M s = avg (ps M \ ps K) (fun u => F K (s-u)) := by
  have e : ps K ∪ (ps M \ ps K) = ps M := Finset.union_sdiff_of_subset (sub_ps K M hKM)
  unfold F
  calc
    _ = avg (ps K ∪ (ps M \ ps K)) (below s) := by rw [e]
    _ = _ := by
      rw [avg_union law (tail_ok K M) (Finset.disjoint_left.mpr fun p hp h => (mem_sdiff.mp h).2 hp)]
      have eq : (fun u x : ℝ => below s (x+u)) = (fun u x : ℝ => below (s-u) x) := by
        funext u x; simp only [below, le_sub_iff_add_le]
      exact congrArg (fun g : ℝ → ℝ → ℝ => avg (ps M \ ps K) (fun u => avg (ps K) (g u))) eq

lemma finite_mean (law : InsertLaw) {T : Finset ℕ} (hT : primeSet T) :
    avg T id = ∑ p ∈ T, jump p/(p:ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp [avg,weight,atom]
  | @insert p T hp ih =>
    have h : primeSet T := fun q hq => hT q (mem_insert_of_mem hq)
    have e : avg T (fun x => id (x+jump p)) = avg T id + jump p := by
      exact (avg_add T id (fun _ => jump p)).trans (by rw [avg_const law h])
    rw [law _ _ hp (hT p (mem_insert_self _ _)), e, ih h, sum_insert hp]
    ring

lemma mass_transfer (law : InsertLaw) {K M : ℕ} (hKM : K ≤ M) {v : ℝ} (hv : 0 < v)
    (low : avg (ps M \ ps K) id ≤ v/2) (s r : ℝ) (hr : 0 ≤ r) :
    F K s - F K (s-r) ≤ 2 * (F M (s+v) - F M (s-r)) := by
  let T := ps M \ ps K
  let d := F K s - F K (s-r)
  have ht := tail_ok K M
  have hd : 0 ≤ d := sub_nonneg.mpr (F_mono K (by linarith))
  have dp : 0 ≤ d / v := by positivity
  have point : ∀ u : ℝ, 0 ≤ u → d ≤ (F K (s+v-u) - F K (s-r-u)) + d/v * id u := by
    intro u hu
    change d ≤ _ + d/v * u
    by_cases le : u ≤ v
    · have b : d ≤ F K (s+v-u) - F K (s-r-u) :=
        sub_le_sub (F_mono K (by linarith)) (F_mono K (by linarith))
      exact b.trans (le_add_of_nonneg_right (by positivity))
    · have b : d ≤ d / v * u := by
        calc
          _ = d/v*v := (div_mul_cancel₀ _ hv.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (not_le.mp le).le dp
      exact b.trans (le_add_of_nonneg_left (sub_nonneg.mpr (F_mono K (by linarith))))
  have e := avg_le ht (f := fun _ => d)
    (g := fun u => (F K (s+v-u) - F K (s-r-u)) + d/v * id u) point
  rw [avg_const law ht,avg_add,avg_sub,avg_mul,← convolution law hKM,← convolution law hKM] at e
  have small := mul_le_mul_of_nonneg_left low dp
  have eq : d / v * (v/2) = d/2 := by field_simp
  change d ≤ _
  linarith

lemma tangent {G : ℝ → ℝ} {L y : ℝ} (d : HasDerivAt G L y) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ s, |s-y| < ρ → |G s - G y - L*(s-y)| ≤ η * |s-y| := by
  obtain ⟨ρ,hρ,loc⟩ := Metric.eventually_nhds_iff.mp (d.isLittleO.bound hη)
  refine ⟨ρ,hρ,?_⟩
  intro s hs
  have h := loc (show dist s y < ρ by rwa [Real.dist_eq])
  simpa only [Real.norm_eq_abs,smul_eq_mul,mul_comm (s-y) L] using h

lemma centered_lipschitz {f : ℝ → ℝ} (hf : IsLaw f) {L y : ℝ} (d : HasDerivAt (cdf f) L y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, |cdf f s - cdf f y| ≤ C * |s-y| := by
  obtain ⟨ρ,hρ,localBound⟩ := tangent d zero_lt_one
  let C := 1 + |L| + 1/ρ
  have e : 1 + |L| ≤ C := le_add_of_nonneg_right (by positivity)
  have e' : 1/ρ ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C, (le_add_of_nonneg_right (abs_nonneg L)).trans e, ?_⟩
  intro s
  by_cases near : |s-y| < ρ
  · have tri := abs_add_le (cdf f s - cdf f y - L*(s-y)) (L*(s-y))
    rw [sub_add_cancel,abs_mul] at tri
    refine tri.trans ((add_le_add_left (localBound s near) _).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right e (abs_nonneg _)
  · have h : |cdf f s - cdf f y| ≤ 1 := by
      obtain ⟨a,b⟩ := cdf_unit hf s
      obtain ⟨c,d'⟩ := cdf_unit hf y
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    refine h.trans ?_
    calc
      _ = 1/ρ*ρ := (div_mul_cancel₀ _ hρ.ne').symm
      _ ≤ _ := mul_le_mul e' (not_lt.mp near) hρ.le ((by positivity : 0 ≤ 1/ρ).trans e')

lemma local_mass (law : InsertLaw) (cutoff : LargePrimeEstimate) {f : ℝ → ℝ}
    (hf : IsLaw f) {C y : ℝ} (hc : 1 ≤ C)
    (Lip : ∀ s, |cdf f s - cdf f y| ≤ C * |s-y|)
    {K M : ℕ} (hM : 0 < M) (hKM : K ≤ M) {v : ℝ} (hv : 0 < v)
    (big : (1:ℝ)/M/v ≤ v) (low : avg (ps M \ ps K) id ≤ v/2)
    {s : ℝ} (near : |s-y| ≤ 24*v) {r : ℝ} (hr : 0 ≤ r) :
    F K s - F K (s-r) ≤ 102*C*(v+r) := by
  have c : 0 < C := by linarith
  have m := mass_transfer law hKM hv low s r hr
  have lo := (coarse law cutoff hf hM (s-r) v hv).1
  have hi := (coarse law cutoff hf hM (s+v) v hv).2
  have sn := abs_le.mp near
  have u : cdf f (s+v+v) - cdf f y ≤ C * (26*v) :=
    (le_abs_self _).trans ((Lip _).trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith,by linarith⟩) c.le))
  have l : cdf f y - cdf f (s-r) ≤ C * (24*v+r) := by
    apply (le_abs_self _).trans
    rw [abs_sub_comm]
    exact (Lip _).trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) c.le)
  nlinarith only [m,lo,hi,big,u,l,mul_nonneg (sub_nonneg.mpr hc) hv.le,mul_nonneg c.le hr]

lemma shifted_upper (law : InsertLaw) {K M : ℕ} (hKM : K ≤ M) {C v s δ : ℝ}
    (hv : 0 < v) (hc : 1 ≤ C) (hδ : 0 < δ)
    (mass : ∀ r, 0 ≤ r → F K s - F K (s-r) ≤ 102*C*(v+r)) :
    F K s ≤ F M (s+δ*v) + (102*C*(1/δ+1)) * avg (ps M \ ps K) id := by
  let B := 102*C*(1/δ+1)
  have cp : 0 < C := by linarith
  have bp : 0 < B := by unfold B; positivity
  have point : ∀ t : ℝ, 0 ≤ t → F K s ≤ F K (s+δ*v-t) + B * id t := by
    intro t ht
    by_cases small : t ≤ δ*v
    · exact (F_mono K (by linarith : s ≤ s+δ*v-t)).trans (le_add_of_nonneg_right (mul_nonneg bp.le ht))
    · rw [add_comm,← sub_le_iff_le_add]
      have hv' : v ≤ 1/δ*t := by
        rw [one_div, ← div_eq_inv_mul]
        exact (le_div_iff₀ hδ).mpr (by linarith)
      have h₁ := F_mono K (show s-t ≤ s+δ*v-t by linarith [mul_pos hδ hv])
      apply (sub_le_sub_left h₁ _).trans
      refine (mass t ht).trans ?_
      unfold B
      rw [id_eq, mul_assoc (102*C), add_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e := avg_le (tail_ok K M) (f := fun _ => F K s)
    (g := fun t => F K (s+δ*v-t) + B * id t) point
  rw [avg_const law (tail_ok K M),avg_add,avg_mul,← convolution law hKM] at e
  exact e

def cut (b : Bool) (s : ℝ) : Set ℝ := if b then Set.Iic s else Set.Iio s
def val (K : ℕ) (b : Bool) (s : ℝ) := avg (ps K) (fun x => if x ∈ cut b s then 1 else 0)

lemma sandwich (K : ℕ) (b : Bool) (s : ℝ) {h : ℝ} (hh : 0 < h) :
    F K (s-h) ≤ val K b s ∧ val K b s ≤ F K s := by
  constructor
  · apply avg_le (ps_ok K)
    intro t _
    cases b <;> simp only [cut, Bool.false_eq_true, if_true, if_false, Set.mem_Iic, Set.mem_Iio, below]
    all_goals split_ifs <;> linarith
  · apply avg_le (ps_ok K)
    intro t _
    cases b <;> simp only [cut, Bool.false_eq_true, if_true, if_false, Set.mem_Iic, Set.mem_Iio, below]
    all_goals split_ifs <;> linarith

lemma cutoff_scale (law : InsertLaw) (cutoff : LargePrimeEstimate) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ v : ℝ, 0 < v → v < r → 0 < ⌊v⁻¹⌋₊ ∧
      ∀ M : ℕ, avg (ps M \ ps ⌊v⁻¹⌋₊) id ≤ ε*v := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (prime_tail_small cutoff (show 0 < ε/2 by positivity))
  refine ⟨1/((n₀:ℝ)+2),by positivity,?_⟩
  intro v hv hr
  have b : (n₀:ℝ)+2 < v⁻¹ := by
    rw [← one_div,lt_div_iff₀ hv,mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hr
  let K := ⌊v⁻¹⌋₊
  have e : v⁻¹ < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have kp : 0 < (K:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have nk : n₀ ≤ K := by exact_mod_cast (show (n₀:ℝ) ≤ K by linarith)
  have e' : 1/v ≤ 2*(K:ℝ) := by rw [one_div]; linarith [Nat.cast_nonneg (α := ℝ) n₀]
  refine ⟨by exact_mod_cast kp,?_⟩
  intro M
  rw [finite_mean law (tail_ok K M)]
  apply (h₀ K nk _ (tail_ok K M) (tail_gt K M)).trans
  have u := (div_le_iff₀ hv).mp e'
  rw [div_le_iff₀ kp]
  nlinarith only [mul_le_mul_of_nonneg_left u hε.le]

lemma choose_M (K : ℕ) {δ v : ℝ} (hd : 0 < δ) (d1 : δ ≤ 1) (hv : 0 < v) :
    ∃ M : ℕ, K ≤ M ∧ 0 < M ∧ (1:ℝ)/M/v ≤ v ∧ (1:ℝ)/M/(δ*v) ≤ δ*v := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max (K:ℝ) (1/((δ*v)*(δ*v))))
  have e := lt_of_le_of_lt (le_max_right _ _) hM
  have h : 0 < (M:ℝ) := lt_trans (by positivity) e
  have e' : 1/(M:ℝ) ≤ (δ*v)*(δ*v) := by
    rw [div_le_iff₀ h, mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp e).le
  have le : δ*v ≤ v := mul_le_of_le_one_left hv.le d1
  refine ⟨M,?_,by exact_mod_cast h,?_,(div_le_iff₀ (by positivity)).mpr e'⟩
  · exact_mod_cast (le_max_left (K:ℝ) _).trans hM.le
  · rw [div_le_iff₀ hv]
    exact e'.trans (mul_self_le_mul_self (by positivity) le)

lemma uniform_sandwich (law : InsertLaw) (cutoff : LargePrimeEstimate) {f : ℝ → ℝ}
    (hf : IsLaw f) {y C : ℝ} (hc : 1 ≤ C)
    (Lip : ∀ s, |cdf f s - cdf f y| ≤ C * |s-y|)
    {k δ : ℝ} (hk : 0 < k) (hd : 0 < δ) (d1 : δ ≤ 1) :
    ∃ r > 0, ∀ v : ℝ, 0 < v → v < r → ∀ s : ℝ, |s-y| ≤ 24*v → ∀ b : Bool,
      cdf f (s-δ*v) ≤ val ⌊v⁻¹⌋₊ b s ∧
      val ⌊v⁻¹⌋₊ b s ≤ cdf f (s+δ*v+δ*v) + δ*v + (k/8)*v := by
  let B := 102*C*(1/δ+1)
  have cp : 0 < C := by linarith
  have bp : 0 < B := by unfold B; positivity
  let ε := min (1/2:ℝ) ((k/8)/B)
  have ep : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨r,hr,small⟩ := cutoff_scale law cutoff ep
  refine ⟨r,hr,?_⟩
  intro v hv vr s near b
  let K := ⌊v⁻¹⌋₊
  obtain ⟨kp,tail⟩ := small v hv vr
  obtain ⟨M,km,mp,big,big'⟩ := choose_M K hd d1 hv
  have low : avg (ps M \ ps K) id ≤ v/2 :=
    (tail M).trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) hv.le).trans_eq (by ring))
  have err : B * avg (ps M \ ps K) id ≤ k/8*v := by
    have sw := (tail M).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hv.le)
    exact (mul_le_mul_of_nonneg_left sw bp.le).trans_eq (by field_simp)
  have shift := shifted_upper law km hv hc hd
    (fun r h => local_mass law cutoff hf hc Lip mp km hv big low near h)
  have sv := sandwich K b s (mul_pos hd hv)
  have a := (coarse law cutoff hf kp (s-δ*v) v hv).1
  have u := (coarse law cutoff hf mp (s+δ*v) (δ*v) (mul_pos hd hv)).2
  exact ⟨a.trans sv.1,sv.2.trans (shift.trans (add_le_add (u.trans (add_le_add_right big' _)) err))⟩

lemma density_derivative {f : ℝ → ℝ} {x D : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (h : HasDerivWithinAt f D (Set.Icc (0:ℝ) 1) x) :
    HasDerivAt (cdf f) (x*D) (-Real.log x) := by
  let y := -Real.log x
  have e : Real.exp (-y) = x := by dsimp [y]; rw [neg_neg,Real.exp_log hx.1]
  have linear : HasDerivAt (fun s : ℝ => -s) (-1) y := (hasDerivAt_id y).neg
  have slope := (Real.hasDerivAt_exp (-y)).comp y linear
  have deriv : HasDerivAt f D (Real.exp (-y)) := by
    rw [e]; exact h.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have eqSlope : -(D*(Real.exp (-y)*(-1)))=x*D := by rw [e]; ring
  rw [← eqSlope]
  apply ((deriv.comp y slope).const_sub 1).congr_of_eventuallyEq
  have yp : 0 < y := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  filter_upwards [lt_mem_nhds yp] with s hs
  simp only [cdf, if_neg (not_lt.mpr (le_of_lt hs)),Function.comp_apply]

set_option maxHeartbeats 800000 in
lemma fine_approx (law : InsertLaw) (cutoff : LargePrimeEstimate) {f : ℝ → ℝ} (hf : IsLaw f)
    {y L : ℝ} (yp : 0 < y) (lp : 0 < L) (d : HasDerivAt (cdf f) L y)
    (k : ℝ) (kp : 0 < k) :
    ∃ v₀ > 0, ∀ v : ℝ, 0 < v → v < v₀ → ∀ s, |s-y| ≤ 24*v → ∀ b : Bool,
      |val ⌊v⁻¹⌋₊ b s - (-f (Real.exp (-s))) - 1| ≤ k/2 * v := by
  obtain ⟨C,hC,Lip⟩ := centered_lipschitz hf d
  let δ := min 1 (k/(16*(L+1)))
  have hd : 0 < δ := lt_min zero_lt_one (by positivity)
  have d1 : δ ≤ 1 := min_le_left _ _
  have dk : δ * (16*(L+1)) ≤ k :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨r,hr,sw⟩ := uniform_sandwich law cutoff hf hC Lip kp hd d1
  obtain ⟨ρ,hρ,approx⟩ := tangent d (show 0 < k/416 by positivity)
  refine ⟨min r (min (ρ/27) (y/25)),by positivity,?_⟩
  intro v hv vr s near b
  obtain ⟨vr,rest⟩ := lt_min_iff.mp vr
  obtain ⟨vρ,vy⟩ := lt_min_iff.mp rest
  obtain ⟨lo,hi⟩ := sw v hv vr s near b
  have dsmall : δ*v ≤ v := mul_le_of_le_one_left hv.le d1
  have dpos : 0 < δ*v := mul_pos hd hv
  have kpos := mul_pos kp hv
  have slope := mul_le_mul_of_nonneg_right dk hv.le
  have sn := abs_le.mp near
  have flat : ∀ t : ℝ, |t-y| ≤ 26*v →
      |cdf f t - cdf f y - L*(t-y)| ≤ k/16*v := by
    intro t ht
    apply (approx t (by linarith)).trans
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ k/416)).trans_eq (by ring)
  have a := abs_le.mp (flat (s-δ*v) (abs_le.mpr ⟨by linarith,by linarith⟩))
  have b' := abs_le.mp (flat (s+δ*v+δ*v) (abs_le.mpr ⟨by linarith,by linarith⟩))
  have c := abs_le.mp (flat s (by linarith))
  have sp : ¬s < 0 := by linarith
  have e : cdf f s = 1-f (Real.exp (-s)) := if_neg sp
  have lpos := mul_pos lp dpos
  apply abs_le.mpr
  constructor
  · linarith only [a.1,c.2,e,lo,kpos,slope,dpos,lpos]
  · linarith only [b'.2,c.1,e,hi,kpos,slope,dpos,lpos]

end E50Analysis

end

open E50Analysis OMA.R_Erdos50_erdos_50_R3_H4_R2

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R3_H4_R2.H2 := by
  have law : InsertLaw := insert_prime
  have cutoff : LargePrimeEstimate := tail_cutoff
  intro f hf x D hx hd d k kp
  let y := -Real.log x
  have yp : 0 < y := neg_pos.mpr (Real.log_neg hx.1 hx.2)
  obtain ⟨r,hr,ap⟩ := fine_approx law cutoff hf yp (mul_pos hx.1 hd) (density_derivative hx d) k kp
  refine ⟨r,hr,?_⟩
  intro v hv vr s b h
  have bounds : |s-y| ≤ 24*v := by
    change (y-24*v < s ∨ (s=y-24*v ∧ b=true)) ∧
      (s < y+24*v ∨ (s=y+24*v ∧ b=false)) at h
    rcases h with ⟨lo|⟨lo,_⟩,hi|⟨hi,_⟩⟩ <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  have a := abs_le.mp (ap v hv vr s bounds b)
  have c := abs_le.mp (ap v hv vr y (by rw [sub_self,abs_zero]; positivity) true)
  rw [measure_as_average, measure_as_average]
  change |(val ⌊v⁻¹⌋₊ b s - (-f (Real.exp (-s)))) -
      (val ⌊v⁻¹⌋₊ true y - (-f (Real.exp (-y))))| ≤ k*v
  exact abs_le.mpr ⟨by linarith only [a.1,c.2],by linarith only [a.2,c.1]⟩
