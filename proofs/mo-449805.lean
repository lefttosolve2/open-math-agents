import OMAStatements.S_mo_449805

open scoped BigOperators Topology
open Filter
namespace OMA.S_mo_449805

lemma sum_mob (f : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, mob f d = f n := by
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := mob f) (g := f)).2 _ n hn
  intro k hk
  rfl

lemma dvd_mul_gcd (q a x : ℕ) : q ∣ a*x ↔ q ∣ a*(q.gcd x) := by
  constructor
  · intro h
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left q a) h
  · intro h
    exact h.trans (Nat.mul_dvd_mul_left a (Nat.gcd_dvd_right q x))

lemma sum_dvd_if {q : ℕ} [NeZero q] (n : ℕ) (f : ℕ → ℂ) :
    (∑ d ∈ q.divisors, f d * (if d ∣ n then 1 else 0)) = ∑ d ∈ (q.gcd n).divisors, f d := by
  classical
  have hq := NeZero.ne q
  have hg : q.gcd n ≠ 0 := fun h => hq (Nat.eq_zero_of_zero_dvd (h ▸ Nat.gcd_dvd_left q n))
  have hfilter : q.divisors.filter (fun d => d ∣ n) = (q.gcd n).divisors := by
    ext d
    simp [Nat.mem_divisors, hq, hg, Nat.dvd_gcd_iff]
  rw [← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs <;> simp

lemma weight_sum {q : ℕ} [NeZero q] (a : ℕ) (i j : ZMod q) :
    (if (a : ZMod q)*i*j = 0 then (1:ℂ) else 0) =
      ∑ d ∈ q.divisors, ∑ e ∈ q.divisors,
        (weight q a d e * (if e ∣ j.val then 1 else 0)) * (if d ∣ i.val then 1 else 0) := by
  classical
  have hq := NeZero.ne q
  let u := q.gcd i.val
  let v := q.gcd j.val
  have hu : 0 < u := Nat.pos_of_ne_zero (fun h => hq (Nat.eq_zero_of_zero_dvd (h ▸ Nat.gcd_dvd_left q i.val)))
  have hv : 0 < v := Nat.pos_of_ne_zero (fun h => hq (Nat.eq_zero_of_zero_dvd (h ▸ Nat.gcd_dvd_left q j.val)))
  have hcast : (a : ZMod q)*i*j = 0 ↔ q ∣ a*u*v := by
    calc
      _ ↔ q ∣ a*i.val*j.val := by
        rw [← ZMod.natCast_eq_zero_iff (a*i.val*j.val) q]
        simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
      _ ↔ q ∣ a*u*j.val := by
        rw [mul_right_comm a i.val j.val, mul_right_comm a u j.val]
        exact dvd_mul_gcd q (a*j.val) i.val
      _ ↔ _ := dvd_mul_gcd q (a*u) j.val
  simp_rw [hcast, ← Finset.sum_mul, sum_dvd_if]
  change (if q ∣ a*u*v then (1:ℂ) else 0) = ∑ d ∈ u.divisors, ∑ e ∈ v.divisors, weight q a d e
  symm
  rw [Finset.sum_comm]
  simp_rw [weight, sum_mob _ hu]
  exact sum_mob _ hv

lemma re_ne_one {s : ℂ} (hs : 1 < s.re) : s ≠ 1 := by
  rintro rfl
  simp at hs

lemma re_ne_zero {s : ℂ} (hs : 1 < s.re) : s ≠ 0 := by
  rintro rfl
  norm_num at hs

lemma reg_an : AnalyticAt ℂ reg 1 := by
  have he : reg =ᶠ[𝓝[≠] (1:ℂ)] (fun s => (s-1)*riemannZeta s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact if_neg hs
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin (a := (1:ℂ)) (s := ({1} : Set ℂ)ᶜ)] with s hs
    have hn : s ≠ 1 := hs
    have hl : reg =ᶠ[𝓝 s] (fun z => (z-1)*riemannZeta z) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
      exact if_neg hz
    exact ((differentiableAt_id.sub (differentiableAt_const _)).mul (differentiableAt_riemannZeta hn)).congr_of_eventuallyEq hl
  · rw [continuousAt_iff_punctured_nhds]
    simpa [reg] using riemannZeta_residue_one.congr' he.symm

lemma prog_sum {q : ℕ} [NeZero q] (f : ZMod q → ℂ) {s : ℂ} (hs : 1 < s.re) :
    ∑ i : ZMod q, f i * progression i s = ZMod.LFunction f s := by
  classical
  simp only [progression, ZMod.LFunction_eq_LSeries _ hs, LSeries, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum]
  · apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn]
    simp only [LSeries.term_of_ne_zero hn, ← mul_div_assoc, ← Finset.sum_div]
    congr 1
    simp [mul_ite]
  · intro i hi
    exact (ZMod.LSeriesSummable_of_one_lt_re (fun j : ZMod q => if j = i then (1:ℂ) else 0) hs).mul_left _

lemma mult_zeta {d : ℕ} (hd : d ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => if d ∣ n then (1:ℂ) else 0) s = (d:ℂ)^(-s)*riemannZeta s := by
  classical
  rw [zeta_eq_tsum_one_div_nat_cpow hs, ← tsum_mul_left]
  let f := LSeries.term (fun n => if d ∣ n then (1:ℂ) else 0) s
  let g := fun n : ℕ => (d:ℂ)^(-s) * (1 / (n:ℂ)^s)
  change (∑' n, f n) = ∑' n, g n
  apply tsum_eq_tsum_of_ne_zero_bij (fun n : Function.support g => d*n.val)
  · intro x y h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h)
  · intro n hn
    have hdvd : d ∣ n := by
      by_contra hh
      exact hn (by simp [f, LSeries.term_def, hh])
    obtain ⟨m, rfl⟩ := hdvd
    have hm : m ≠ 0 := by
      rintro rfl
      exact hn (by simp [f])
    have hnz : (d:ℂ) ≠ 0 := by exact_mod_cast hd
    have hmz : (m:ℂ) ≠ 0 := by exact_mod_cast hm
    exact ⟨⟨m, by simp [g, Function.mem_support, hnz, hmz]⟩, rfl⟩
  · intro n
    have hd' : (d:ℝ) ≥ 0 := Nat.cast_nonneg _
    have hn' : (n.val:ℝ) ≥ 0 := Nat.cast_nonneg _
    rw [show f (d*n.val) = (1:ℂ) / ((d*n.val:ℕ):ℂ)^s by simp [f, LSeries.term_of_ne_zero' (re_ne_zero hs)]]
    rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, Complex.mul_cpow_ofReal_nonneg hd' hn']
    simp [g, Complex.cpow_neg, div_eq_mul_inv, mul_comm]

lemma prog_band {q : ℕ} [NeZero q] {d : ℕ} (hd : d ∈ q.divisors) {s : ℂ} (hs : 1 < s.re) :
    ∑ i : ZMod q, (if d ∣ i.val then 1 else 0) * progression i s = (d:ℂ)^(-s)*riemannZeta s := by
  have hdz : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  rw [prog_sum _ hs, ZMod.LFunction_eq_LSeries _ hs, ← mult_zeta hdz hs]
  congr 1
  ext n
  simp [Nat.dvd_mod_iff (Nat.dvd_of_mem_divisors hd)]

noncomputable def center {q : ℕ} [NeZero q] (r : ZMod q) (s : ℂ) : ℂ :=
  ZMod.LFunction (fun j => (if j = r then 1 else 0) - (1:ℂ)/q) s

lemma center_an {q : ℕ} [NeZero q] (i : ZMod q) : AnalyticAt ℂ (center i) 1 := by
  apply Differentiable.analyticAt
  apply ZMod.differentiable_LFunction_of_sum_zero
  simp [Finset.sum_sub_distrib, ZMod.card, NeZero.ne q]

lemma center_eq {q : ℕ} [NeZero q] (i : ZMod q) {s : ℂ} (hs : 1 < s.re) :
    center i s = progression i s - riemannZeta s / q := by
  have hsum := prog_band (q := q) (Nat.one_mem_divisors.mpr (NeZero.ne q)) hs
  simp at hsum
  unfold center
  rw [← prog_sum _ hs]
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul, ← Finset.mul_sum, hsum, div_eq_mul_inv, mul_comm]

section
variable {q : ℕ} [NeZero q]

lemma rot (a : ℕ) (f g h : ZMod q → ℂ) : triple a f g h = triple a g h f := by
  unfold triple
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (a:ZMod q)*i*j*k = (a:ZMod q)*j*k*i by ring]
  ring

lemma split_triple (a : ℕ) (f c : ZMod q → ℂ) :
    triple a f f f = triple a (f-c) (f-c) (f-c) + 3*triple a f f c - 3*triple a f c c + triple a c c c := by
  have h : triple a (f-c) (f-c) (f-c) =
      triple a f f f - triple a f f c - triple a f c f + triple a f c c -
      triple a c f f + triple a c f c + triple a c c f - triple a c c c := by
    simp only [triple, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [h, ← rot a f f c, rot a c f f, rot a c c f, rot a c f c]
  ring

lemma scale_triple (a : ℕ) (v : ℂ) (f : ZMod q → ℂ) :
    triple a (fun i => v * f i) (fun i => v * f i) (fun i => v * f i) = v^3 * triple a f f f := by
  simp only [triple, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

noncomputable def band (d : ℕ) (f : ZMod q → ℂ) : ℂ :=
  ∑ i : ZMod q, (if d ∣ i.val then 1 else 0) * f i

lemma char_avg (x : ZMod q) (z : ℂ) :
    ∑ k : ZMod q, ZMod.stdAddChar (x*k) * (z/(q:ℂ)) = if x = 0 then z else 0 := by
  rw [← Finset.sum_mul]
  by_cases hx : x = 0
  · subst x
    simp [ZMod.card, div_eq_mul_inv, mul_left_comm, NeZero.ne q]
  · rw [if_neg hx]
    have hchar : (ZMod.stdAddChar.mulShift x) ≠ 1 := ZMod.isPrimitive_stdAddChar q hx
    rw [show (∑ k : ZMod q, ZMod.stdAddChar (x*k)) = 0 from AddChar.sum_eq_zero_of_ne_one hchar, zero_mul]

lemma band_triple (a : ℕ) (z : ℂ) (f g : ZMod q → ℂ) :
    triple a f g (fun _ => z/(q:ℂ)) =
      ∑ d ∈ q.divisors, ∑ e ∈ q.divisors, z * weight q a d e * band d f * band e g := by
  classical
  have hinner (i j : ZMod q) : (∑ k : ZMod q, ZMod.stdAddChar ((a : ZMod q)*i*j*k) * f i * g j * (z/(q:ℂ))) =
      (z * (if (a:ZMod q)*i*j = 0 then (1:ℂ) else 0)) * (f i * g j) := by
    calc
      _ = ∑ k : ZMod q, (ZMod.stdAddChar ((a : ZMod q)*i*j*k) * (z/(q:ℂ))) * (f i * g j) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by rw [← Finset.sum_mul, char_avg]; split_ifs <;> simp
  simp_rw [triple, hinner, weight_sum, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_comm (s := (Finset.univ : Finset (ZMod q))) (t := q.divisors)]
  simp only [band, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_comm]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

lemma band_const {d : ℕ} (hd : d ∈ q.divisors) (z : ℂ) :
    band d (fun _ : ZMod q => z/(q:ℂ)) = z/(d:ℂ) := by
  classical
  obtain ⟨m, hm⟩ := Nat.dvd_of_mem_divisors hd
  have hp := Nat.pos_of_mem_divisors hd
  have hm0 : m ≠ 0 := by
    intro he
    exact NeZero.ne q (by simp [hm, he])
  letI : NeZero m := ⟨hm0⟩
  let f (j : ZMod m) : ZMod q := (d*j.val : ℕ)
  have hf (j : ZMod m) : (f j).val = d*j.val := by
    apply ZMod.val_natCast_of_lt
    rw [hm]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt j) hp
  have hsum : (∑ j : ZMod m, z/(q:ℂ)) = ∑ _i ∈ (Finset.univ : Finset (ZMod q)).filter (fun i => d ∣ i.val), z/(q:ℂ) := by
    apply Finset.sum_bij (fun j _ => f j)
    · intro j hj
      simp [hf]
    · intro i hi j hj he
      apply ZMod.val_injective
      exact Nat.eq_of_mul_eq_mul_left hp (by simpa only [hf] using congrArg ZMod.val he)
    · intro i hi
      obtain ⟨n, hn⟩ := (Finset.mem_filter.mp hi).2
      have hlt : n < m := by
        apply Nat.lt_of_mul_lt_mul_left (a := d)
        simpa only [← hn, ← hm] using ZMod.val_lt i
      refine ⟨(n:ZMod m), Finset.mem_univ _, ?_⟩
      apply ZMod.val_injective
      rw [hf, ZMod.val_natCast_of_lt hlt, hn]
    · intros
      rfl
  calc
    band d (fun _ : ZMod q => z/(q:ℂ)) = ∑ _i ∈ (Finset.univ : Finset (ZMod q)).filter (fun i => d ∣ i.val), z/(q:ℂ) := by
      rw [band, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> simp
    _ = z/(d:ℂ) := by
      have hqm : (q:ℂ) = (d:ℂ)*m := by exact_mod_cast hm
      have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm0
      have hdc : (d:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
      rw [← hsum]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hqm]
      field_simp

end

structure Jet (f : ℂ → ℂ) (a b c : ℂ) : Prop where
  an : AnalyticAt ℂ f 1
  val : f 1 = a
  fst : deriv f 1 = b
  snd : deriv (deriv f) 1 = c

lemma Jet.add {f g : ℂ → ℂ} {a b c x y z : ℂ} (hf : Jet f a b c) (hg : Jet g x y z) :
    Jet (fun s => f s + g s) (a+x) (b+y) (c+z) := by
  refine ⟨hf.an.add hg.an, by rw [hf.val, hg.val], ?_, ?_⟩
  · rw [deriv_fun_add hf.an.differentiableAt hg.an.differentiableAt, hf.fst, hg.fst]
  · have he : deriv (fun s => f s + g s) =ᶠ[𝓝 (1:ℂ)] (fun s => deriv f s + deriv g s) := by
      filter_upwards [hf.an.eventually_analyticAt, hg.an.eventually_analyticAt] with s hfs hgs
      exact deriv_fun_add hfs.differentiableAt hgs.differentiableAt
    rw [he.deriv_eq, deriv_fun_add hf.an.deriv.differentiableAt hg.an.deriv.differentiableAt, hf.snd, hg.snd]

lemma Jet.mul {f g : ℂ → ℂ} {a b c x y z : ℂ} (hf : Jet f a b c) (hg : Jet g x y z) :
    Jet (fun s => f s * g s) (a*x) (b*x+a*y) (c*x+2*b*y+a*z) := by
  refine ⟨hf.an.mul hg.an, by rw [hf.val, hg.val], ?_, ?_⟩
  · rw [deriv_fun_mul hf.an.differentiableAt hg.an.differentiableAt, hf.val, hg.val, hf.fst, hg.fst]
  · have he : deriv (fun s => f s * g s) =ᶠ[𝓝 (1:ℂ)] (fun s => deriv f s * g s + f s * deriv g s) := by
      filter_upwards [hf.an.eventually_analyticAt, hg.an.eventually_analyticAt] with s hfs hgs
      exact deriv_fun_mul hfs.differentiableAt hgs.differentiableAt
    have h₁ : DifferentiableAt ℂ (fun s => deriv f s * g s) 1 := hf.an.deriv.differentiableAt.mul hg.an.differentiableAt
    have h₂ : DifferentiableAt ℂ (fun s => f s * deriv g s) 1 := hf.an.differentiableAt.mul hg.an.deriv.differentiableAt
    rw [he.deriv_eq, deriv_fun_add h₁ h₂,
      deriv_fun_mul hf.an.deriv.differentiableAt hg.an.differentiableAt,
      deriv_fun_mul hf.an.differentiableAt hg.an.deriv.differentiableAt,
      hf.snd, hg.snd, hf.fst, hg.fst, hf.val, hg.val]
    ring

lemma jet_const (z : ℂ) : Jet (fun _ => z) z 0 0 := by
  exact ⟨analyticAt_const, rfl, by simp, by simp⟩

lemma jet_sum {ι : Type} (T : Finset ι) (f : ι → ℂ → ℂ) (a b c : ι → ℂ)
    (h : ∀ i ∈ T, Jet (f i) (a i) (b i) (c i)) :
    Jet (fun s => ∑ i ∈ T, f i s) (∑ i ∈ T, a i) (∑ i ∈ T, b i) (∑ i ∈ T, c i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using jet_const 0
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

noncomputable def ex (z s : ℂ) : ℂ := Complex.exp ((s-1)*z)

lemma ex_jet (z : ℂ) : Jet (ex z) 1 z (z*z) := by
  have hd (s : ℂ) : deriv (ex z) s = ex z s * z := by
    exact ((((hasDerivAt_id s).sub_const 1).mul_const z).cexp).deriv.trans (by simp [ex])
  have hfun : deriv (ex z) = fun s => ex z s * z := funext hd
  have ha : AnalyticAt ℂ (ex z) 1 := by unfold ex; fun_prop
  refine ⟨ha, by simp [ex], by rw [hd]; simp [ex], ?_⟩
  rw [hfun]
  calc
    _ = deriv (ex z) 1 * z := (ha.differentiableAt.hasDerivAt.mul_const z).deriv
    _ = _ := by simp [hd, ex]

lemma inv_jet : Jet (fun s : ℂ => s⁻¹) 1 (-1) 2 := by
  have ha : AnalyticAt ℂ (fun s : ℂ => s⁻¹) 1 := analyticAt_id.inv one_ne_zero
  have he : deriv (fun s : ℂ => s⁻¹) =ᶠ[𝓝 (1:ℂ)] (fun s => -(s⁻¹ * s⁻¹)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show (1:ℂ) ∈ ({0}:Set ℂ)ᶜ from one_ne_zero)] with s hs
    have hh := ((hasDerivAt_id s).inv (show s ≠ 0 from hs)).deriv
    simpa [div_eq_mul_inv, pow_two] using hh
  refine ⟨ha, by simp, by rw [he.eq_of_nhds]; simp, ?_⟩
  rw [he.deriv_eq, deriv.fun_neg, deriv_fun_mul ha.differentiableAt ha.differentiableAt, he.eq_of_nhds]
  norm_num

lemma delta_jet : Jet (fun s : ℂ => s-1) 0 1 0 := by
  refine ⟨by fun_prop, by simp, by simp, ?_⟩
  have he : deriv (fun s : ℂ => s-1) = fun _ => 1 := funext fun s => ((hasDerivAt_id s).sub_const 1).deriv
  rw [he]
  simp

lemma jet_of_an {f : ℂ → ℂ} (h : AnalyticAt ℂ f 1) : Jet f (f 1) (deriv f 1) (deriv (deriv f) 1) := ⟨h, rfl, rfl, rfl⟩

noncomputable def core (z s : ℂ) : ℂ := (ex z s * s⁻¹) * (reg s * reg s * reg s)

lemma core_jet (z : ℂ) : Jet (core z) 1 (z-1+3*gamma0) (2*quadratic z) := by
  have jr : Jet reg 1 gamma0 (-2*gamma1) := by
    refine ⟨reg_an, by simp [reg], rfl, ?_⟩
    unfold gamma1
    ring
  have h := ((ex_jet z).mul inv_jet).mul ((jr.mul jr).mul jr)
  refine ⟨h.an, by simp [core, ex, reg], ?_, ?_⟩
  · rw [show deriv (core z) 1 = _ from h.fst]
    ring
  · rw [show deriv (deriv (core z)) 1 = _ from h.snd]
    unfold quadratic
    ring

lemma ex_add_coeff (u v s : ℂ) : ex (u+v) s = ex u s * ex v s := by
  simp [ex, mul_add, Complex.exp_add]

lemma cpow_ex {d : ℕ} (hd : 0 < d) (s : ℂ) :
    (d:ℂ)^(-s) = (d:ℂ)⁻¹ * ex (-↑(Real.log d)) s := by
  have hc : (d:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  rw [← Complex.cpow_neg_one, ex, Complex.cpow_def_of_ne_zero hc, Complex.cpow_def_of_ne_zero hc, ← Complex.exp_add, Complex.natCast_log]
  congr 1
  ring

noncomputable def termH (q a d e : ℕ) (t : ℝ) (s : ℂ) : ℂ :=
  weight q a d e / ((d:ℂ)*e) *
    (3*core (↑(t-Real.log d-Real.log e : ℝ)) s + (-3)*core (↑(t-Real.log d : ℝ)) s + core (t:ℂ) s)

noncomputable def termQ (q a d e : ℕ) (t : ℝ) : ℂ :=
  weight q a d e / ((d:ℂ)*e) *
    (3*quadratic (↑(t-Real.log d-Real.log e : ℝ)) - 3*quadratic (↑(t-Real.log d : ℝ)) + quadratic (t:ℂ))

lemma term_jet (q a d e : ℕ) (t : ℝ) :
    Jet (termH q a d e t) (termH q a d e t 1) (deriv (termH q a d e t) 1) (2*termQ q a d e t) := by
  have h := (jet_const (weight q a d e / ((d:ℂ)*e))).mul
    ((((jet_const 3).mul (core_jet (↑(t-Real.log d-Real.log e : ℝ)))).add
      ((jet_const (-3)).mul (core_jet (↑(t-Real.log d : ℝ))))).add (core_jet t))
  refine ⟨h.an, rfl, rfl, ?_⟩
  rw [show deriv (deriv (termH q a d e t)) 1 = _ from h.snd]
  unfold termQ
  ring

noncomputable def err {q : ℕ} [NeZero q] (a : ℕ) (t : ℝ) (s : ℂ) : ℂ :=
  ((s-1)*(s-1)*(s-1)) * ((ex t s * s⁻¹) * triple a (center (q := q) · s) (center · s) (center · s))

lemma err_jet {q : ℕ} [NeZero q] (a : ℕ) (t : ℝ) : Jet (err (q := q) a t) 0 0 0 := by
  have ha : AnalyticAt ℂ (fun s => triple a (center (q := q) · s) (center · s) (center · s)) 1 := by
    unfold triple
    repeat' (apply Finset.analyticAt_fun_sum; intro _ _)
    exact (((analyticAt_const.mul (center_an _)).mul (center_an _)).mul (center_an _))
  have hj := ((delta_jet.mul delta_jet).mul delta_jet).mul (((ex_jet t).mul inv_jet).mul (jet_of_an ha))
  simp only [zero_mul, mul_zero, zero_add, add_zero] at hj
  exact hj

set_option maxHeartbeats 1000000 in
lemma verify_point {q : ℕ} [NeZero q] (a : ℕ) (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    err (q := q) a t s + (∑ d ∈ q.divisors, ∑ e ∈ q.divisors, termH q a d e t s) =
      (s-1)^3 * Complex.exp ((s-1)*(t:ℂ)) / s * series (q := q) a s := by
  let f : ZMod q → ℂ := fun i => (s-1)*progression i s
  let c : ZMod q → ℂ := fun _ => reg s/(q:ℂ)
  let base := ex (t:ℂ) s * s⁻¹
  have hbF {d : ℕ} (hd : d ∈ q.divisors) : band d f = reg s * (d:ℂ)^(-s) := by
    calc
      band d f = (s-1) * band d (progression (q := q) · s) := by
        simp only [band, f, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [band, prog_band hd hs, reg, if_neg (re_ne_one hs)]; ring
  have hbC {d : ℕ} (hd : d ∈ q.divisors) : band d c = reg s / (d:ℂ) := band_const hd _
  have ht (d e : ℕ) (hd : d ∈ q.divisors) (he : e ∈ q.divisors) : termH q a d e t s = base *
      (3*(reg s * weight q a d e * band d f * band e f) -
       3*(reg s * weight q a d e * band d f * band e c) +
       (reg s * weight q a d e * band d c * band e c)) := by
    simp only [termH, core, base, hbF hd, hbF he, hbC hd, hbC he, sub_eq_add_neg,
      Complex.ofReal_add, Complex.ofReal_neg, ex_add_coeff,
      cpow_ex (Nat.pos_of_mem_divisors hd), cpow_ex (Nat.pos_of_mem_divisors he), div_eq_mul_inv, mul_inv_rev]
    ring
  have hMain : (∑ d ∈ q.divisors, ∑ e ∈ q.divisors, termH q a d e t s) =
      base * (3*triple a f f c - 3*triple a f c c + triple a c c c) := by
    rw [show triple a f f c = _ from band_triple a (reg s) f f,
        show triple a f c c = _ from band_triple a (reg s) f c,
        show triple a c c c = _ from band_triple a (reg s) c c]
    simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    rw [ht d e hd he, mul_add, mul_sub]
  have hdiff : f-c = fun i => (s-1) * center i s := by
    funext i
    simp only [Pi.sub_apply, f, c, center_eq i hs, reg, if_neg (re_ne_one hs)]
    ring
  rw [hMain]
  calc
    _ = base * (triple a (f-c) (f-c) (f-c) + 3*triple a f f c - 3*triple a f c c + triple a c c c) := by
      rw [hdiff, scale_triple]
      unfold err base
      ring
    _ = base * triple a f f f := by rw [← split_triple]
    _ = _ := by
      dsimp only [f, base]
      rw [scale_triple]
      unfold ex series
      ring

end OMA.S_mo_449805

open OMA.S_mo_449805

theorem OMA.solution : type_of% @OMA.S_mo_449805.main := by
  intro q hq a t
  letI : NeZero q := hq
  have hin (d : ℕ) := jet_sum q.divisors (fun e => termH q a d e t) _ _ _ (fun e _ => term_jet q a d e t)
  have hall := jet_sum q.divisors (fun d s => ∑ e ∈ q.divisors, termH q a d e t s) _ _ _ (fun d _ => hin d)
  have hj := (err_jet (q := q) a t).add hall
  refine ⟨fun s => err (q := q) a t s + ∑ d ∈ q.divisors, ∑ e ∈ q.divisors, termH q a d e t s, hj.an, ?_, ?_⟩
  · intro s hs
    exact verify_point a t hs
  · rw [hj.snd]
    simp only [zero_add, ← Finset.mul_sum]
    change 2 * answer q a t / 2 = answer q a t
    ring
