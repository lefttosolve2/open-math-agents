import OMAStatements.S_mo_286153

open OMA.S_mo_286153
open Polynomial Module
open scoped BigOperators

noncomputable section

namespace OMA.P_mo_286153

def entireFunctions : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  zero_mem' := differentiable_const 0
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c _ hf => hf.const_smul c

abbrev Entire := ↥entireFunctions

def D : Module.End ℂ Entire where
  toFun f := ⟨deriv f.1, f.2.deriv⟩
  map_add' f g := Subtype.ext (funext fun z => deriv_add (f.2 z) (g.2 z))
  map_smul' c f := Subtype.ext (funext fun z => deriv_const_smul c (f.2 z))

@[simp] lemma coe_D (f : Entire) : (D f).1 = deriv f.1 := rfl

@[simp] lemma coe_D_pow (n : ℕ) (f : Entire) :
    ((D ^ n) f).1 = iteratedDeriv n f.1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', End.mul_apply, coe_D, ih, iteratedDeriv_succ]

private lemma polynomial_primitive (p : ℂ[X]) : ∃ q : ℂ[X], q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by rw [Polynomial.derivative_add, hP, hQ]⟩
  | monomial n c =>
    let d : ℂ := (n : ℂ) + 1
    have hd : (↑n + 1 : ℂ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    refine ⟨monomial (n + 1) (c / d), ?_⟩
    rw [Polynomial.derivative_monomial]
    simp [d, hd]

private lemma polynomial_of_iteratedDeriv_zero (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (n : ℕ) (hn : iteratedDeriv n f = 0) : ∃ p : ℂ[X], f = fun z => p.eval z := by
  induction n generalizing f with
  | zero =>
    refine ⟨0, ?_⟩
    simpa only [iteratedDeriv_zero] using hn.trans (by funext z; simp)
  | succ n ih =>
    rw [iteratedDeriv_succ'] at hn
    obtain ⟨p, hp⟩ := ih (deriv f) hf.deriv hn
    obtain ⟨q, hq⟩ := polynomial_primitive p
    let g := fun z => f z - q.eval z
    have hg : Differentiable ℂ g :=
      hf.sub (fun z => (q.hasDerivAt z).differentiableAt)
    have hgz (z : ℂ) : deriv g z = 0 := by
      have h := ((hf z).hasDerivAt.sub (q.hasDerivAt z)).deriv
      change deriv g z = deriv f z - q.derivative.eval z at h
      rw [h, hq, congrFun hp z, sub_self]
    refine ⟨q + C (g 0), funext fun z => ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_C]
    have heq : f z - q.eval z = g 0 := is_const_of_deriv_eq_zero hg hgz z 0
    linear_combination heq

private def twist (a : ℂ) (f : Entire) : Entire :=
  ⟨fun z => Complex.exp (-(a * z)) * f.1 z, by
    exact (Complex.differentiable_exp.comp ((differentiable_const a).mul differentiable_id).neg).mul f.2⟩

private lemma twist_deriv (a : ℂ) (f : Entire) : D (twist a f) = twist a ((D - a • 1) f) := by
  apply Subtype.ext
  funext z
  have hlinear : HasDerivAt (fun w : ℂ => -(a * w)) (-a) z := by
    change HasDerivAt (-fun w : ℂ => a * w) (-a) z
    simpa using ((hasDerivAt_id z).const_mul a).neg
  have h := ((Complex.hasDerivAt_exp (-(a * z))).comp z hlinear).mul (f.2 z).hasDerivAt
  change deriv ((Complex.exp ∘ fun w : ℂ => -(a * w)) * f.1) z = _
  rw [h.deriv]
  change Complex.exp (-(a * z)) * (-a) * f.1 z +
    Complex.exp (-(a * z)) * deriv f.1 z =
    Complex.exp (-(a * z)) * (deriv f.1 z - a * f.1 z)
  ring

private lemma twist_pow (a : ℂ) (f : Entire) (n : ℕ) :
    (D ^ n) (twist a f) = twist a (((D - a • 1) ^ n) f) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, twist_deriv, ih]

private lemma polynomial_times_exp_mem (a : ℂ) (ha : a ≠ 0) (p : ℂ[X]) :
    (fun z => p.eval z * Complex.exp (a * z)) ∈ nonzeroFrequencyPolynomials := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    convert nonzeroFrequencyPolynomials.add_mem hp hq using 1
    funext z
    simp [add_mul]
  | monomial n c =>
    have h : (fun z : ℂ => z ^ n * Complex.exp (a * z)) ∈ nonzeroFrequencyPolynomials :=
      Submodule.subset_span ⟨a, ha, n, rfl⟩
    convert nonzeroFrequencyPolynomials.smul_mem c h using 1
    funext z
    simp [mul_assoc]

private lemma genEigen_mem (a : ℂ) (ha : a ≠ 0) (f : Entire) (n : ℕ)
    (h : ((D - a • 1) ^ n) f = 0) : f.1 ∈ nonzeroFrequencyPolynomials := by
  have hn := congrArg Subtype.val (twist_pow a f n)
  rw [h, coe_D_pow] at hn
  have hzero : iteratedDeriv n (twist a f).1 = 0 := by
    exact hn.trans (by funext z; simp [twist])
  obtain ⟨p, hp⟩ := polynomial_of_iteratedDeriv_zero _ (twist a f).2 _ hzero
  have heq : f.1 = fun z => p.eval z * Complex.exp (a * z) := by
    funext z
    have hz := congrFun hp z
    change Complex.exp (-(a * z)) * f.1 z = p.eval z at hz
    rw [← hz, mul_assoc, mul_comm (f.1 z), ← mul_assoc, ← Complex.exp_add]
    simp
  rw [heq]
  exact polynomial_times_exp_mem a ha p

private def orbit (T : Module.End ℂ Entire) (f : Entire) (n : ℕ) :
    Submodule ℂ Entire :=
  Submodule.span ℂ (Set.range fun k : ℕ => (T ^ (n + k)) f)

private lemma orbit_map (T : Module.End ℂ Entire) (f : Entire) (n : ℕ) :
    (orbit T f n).map T = orbit T f (n + 1) := by
  rw [orbit, orbit, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℂ)
  apply congrArg Set.range
  funext k
  change T ((T ^ (n + k)) f) = (T ^ (n + 1 + k)) f
  rw [show n + 1 + k = (n + k) + 1 by omega, pow_succ', End.mul_apply]

private lemma orbit_map_subtype (f : Entire) (n : ℕ) :
    (orbit D f n).map entireFunctions.subtype = derivativeTail f.1 n := by
  rw [orbit, derivativeTail, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℂ)
  apply congrArg Set.range
  funext k
  exact coe_D_pow (n + k) f

private lemma orbit_one_le (T : Module.End ℂ Entire) (f : Entire) :
    orbit T f 1 ≤ orbit T f 0 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  apply Submodule.subset_span
  exact ⟨1 + n, by simp⟩

private lemma orbit_from_first (T : Module.End ℂ Entire) (f : Entire)
    (h : f ∈ orbit T f 1) : ∀ n, orbit T f n = orbit T f 0 := by
  have hstable : ∀ g ∈ orbit T f 1, T g ∈ orbit T f 1 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      apply Submodule.subset_span
      refine ⟨k + 1, ?_⟩
      change (T ^ (1 + (k + 1))) f = T ((T ^ (1 + k)) f)
      rw [← Nat.add_assoc, pow_succ', End.mul_apply]
    | zero => simp
    | add _ _ _ _ hg hk => simpa only [map_add] using (orbit T f 1).add_mem hg hk
    | smul c _ _ hg => simpa only [map_smul] using (orbit T f 1).smul_mem c hg
  have hstep : orbit T f 1 = orbit T f 0 := le_antisymm (orbit_one_le T f) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    simp only [Nat.zero_add]
    induction k with
    | zero => simpa using h
    | succ k hk =>
      change (T ^ (k + 1)) f ∈ orbit T f 1
      rw [pow_succ', End.mul_apply]
      exact hstable _ hk)
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [← orbit_map, ih, orbit_map, show 0 + 1 = 1 by rfl, hstep]

private lemma finite_orbit (T : Module.End ℂ Entire) (f : Entire)
    (h : f ∈ orbit T f 1) : FiniteDimensional ℂ (orbit T f 0) := by
  classical
  let v : ℕ → Entire := fun k => (T ^ k) f
  have hdep : ¬ LinearIndependent ℂ v := by
    intro hli
    apply hli.notMem_span 0
    change (T ^ 0) f ∈ _
    rw [pow_zero, End.one_apply]
    apply Submodule.span_mono _ h
    rintro _ ⟨k, rfl⟩
    exact ⟨1 + k, by simp, rfl⟩
  rw [linearIndependent_iff'] at hdep
  push Not at hdep
  obtain ⟨s, g, hg, i, hi, hgi⟩ := hdep
  let t := s.filter (fun i => g i ≠ 0)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have htEq : ∑ k ∈ t, g k • v k = 0 := by
    rw [← hg, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split
    · rfl
    · rename_i hj
      simp [not_not.mp hj]
  let m := t.max' ht
  have hm : m ∈ t := Finset.max'_mem t ht
  let U := Submodule.span ℂ (v '' Set.Iio m)
  have hs : (∑ k ∈ t.erase m, g k • v k) ∈ U := by
    apply Submodule.sum_mem
    intro j hj
    have hjt := Finset.mem_of_mem_erase hj
    have hjm : j < m :=
      lt_of_le_of_ne (Finset.le_max' _ _ hjt) (Finset.ne_of_mem_erase hj)
    exact U.smul_mem _ (Submodule.subset_span ⟨j, hjm, rfl⟩)
  have heq : g m • v m + (∑ k ∈ t.erase m, g k • v k) = 0 := by
    exact (Finset.add_sum_erase t (fun j => g j • v j) hm).trans htEq
  have hgm : g m ≠ 0 := (Finset.mem_filter.mp hm).2
  have hvm : v m ∈ U := by
    have hmem : g m • v m ∈ U := by
      rw [eq_neg_of_add_eq_zero_left heq]
      exact U.neg_mem hs
    simpa [smul_smul, inv_mul_cancel₀ hgm] using U.smul_mem (g m)⁻¹ hmem
  have hU : ∀ x ∈ U, T x ∈ U := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      change j < m at hj
      have hv : T (v j) = v (j + 1) := by simp only [v, pow_succ', End.mul_apply]
      rw [hv]
      by_cases he : j + 1 = m
      · simpa [he] using hvm
      · exact Submodule.subset_span ⟨j + 1, by change j + 1 < m; omega, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => simpa only [map_add] using U.add_mem hx hy
    | smul c _ _ hx => simpa only [map_smul] using U.smul_mem c hx
  have hAll (n : ℕ) : v n ∈ U := by
    induction n with
    | zero =>
      by_cases hm0 : m = 0
      · simpa [hm0] using hvm
      · exact Submodule.subset_span ⟨0, Nat.pos_of_ne_zero hm0, rfl⟩
    | succ n hn =>
      simpa only [v, pow_succ', End.mul_apply] using hU (v n) hn
  let _ : FiniteDimensional ℂ U :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_Iio m).image v)
  have hle : orbit T f 0 ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    simpa [v] using hAll n
  exact Submodule.finiteDimensional_of_le hle

private def shift {E : Type} [AddCommGroup E] [Module ℂ E]
    (T : End ℂ E) (a : ℂ) : End ℂ E := T - a • 1

private lemma derivative_restriction_pow
    (V : Submodule ℂ Entire) (hV : ∀ x ∈ V, D x ∈ V)
    (a : ℂ) (n : ℕ) (x : V) :
    ((((shift (E := ↥V) (D.restrict hV) a) ^ n) x : V) : Entire) = ((D - a • 1) ^ n) x.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', End.mul_apply]
    change D ((((shift (E := ↥V) (D.restrict hV) a) ^ n) x : V) : Entire) -
        a • ((((shift (E := ↥V) (D.restrict hV) a) ^ n) x : V) : Entire) = _
    rw [ih]
    rfl

private lemma top_le_of_nonzero_generalized_eigenvectors
    {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (T : End ℂ E) (hsurj : Function.Surjective T) (S : Submodule ℂ E)
    (h : ∀ (a : ℂ) (_ : a ≠ 0) (n : ℕ) (x : E),
      ((shift T a) ^ n) x = 0 → x ∈ S) : ⊤ ≤ S := by
  have hinj : Function.Injective T := LinearMap.injective_iff_surjective.mpr hsurj
  have hpow (n : ℕ) : Function.Injective (T ^ n : End ℂ E) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact fun _ _ h => h
    | succ n ih =>
      rw [pow_succ']
      exact hinj.comp ih
  rw [← T.iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro a x hx
  obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace T a x).mp hx
  by_cases ha : a = 0
  · subst a
    have hz : (T ^ n) x = 0 := by simpa using hn
    have hx0 : x = 0 := hpow n (hz.trans (map_zero _).symm)
    simp [hx0]
  · exact h a ha n x hn

private lemma frequency_of_first_orbit (f : Entire) (h : f ∈ orbit D f 1) :
    f.1 ∈ nonzeroFrequencyPolynomials := by
  let V := orbit D f 0
  have hmap : V.map D = V := (orbit_map D f 0).trans (orbit_from_first D f h 1)
  have hV (x : Entire) (hx : x ∈ V) : D x ∈ V := by
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  let T : End ℂ V := D.restrict hV
  let _ : FiniteDimensional ℂ V := finite_orbit D f h
  have hsurj : Function.Surjective T := by
    intro x
    have hx : (↑x : Entire) ∈ V.map D := hmap.symm ▸ x.2
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  let S : Submodule ℂ V :=
    nonzeroFrequencyPolynomials.comap (entireFunctions.subtype.comp V.subtype)
  have hs : (⊤ : Submodule ℂ V) ≤ S := by
    apply top_le_of_nonzero_generalized_eigenvectors (E := ↥V) T hsurj S
    intro a ha n x hn
    change x.val.val ∈ nonzeroFrequencyPolynomials
    apply genEigen_mem a ha x.val n
    exact (derivative_restriction_pow V hV a n x).symm.trans (congrArg Subtype.val hn)
  have hf : f ∈ V := by
    apply Submodule.subset_span
    exact ⟨0, by simp⟩
  exact hs (show (⟨f, hf⟩ : V) ∈ (⊤ : Submodule ℂ V) from trivial)

private lemma iteratedDeriv_polynomial (p : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => p.eval z) = fun z => ((Polynomial.derivative^[n]) p).eval z := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    rw [show deriv (fun z => p.eval z) = fun z => p.derivative.eval z from
      funext fun z => (p.hasDerivAt z).deriv, ih]

private def unitAnnihilator : Submodule ℂ Entire where
  carrier := {f | ∃ p : ℂ[X], p.coeff 0 ≠ 0 ∧ (aeval D p) f = 0}
  zero_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨p, hp, hpf⟩ ⟨q, hq, hqg⟩
    refine ⟨q * p, by simpa using mul_ne_zero hq hp, ?_⟩
    change (aeval D (q * p)) (f + g) = 0
    rw [map_add]
    have hleft : (aeval D (q * p)) f = 0 := by
      rw [map_mul, End.mul_apply, hpf, map_zero]
    have hright : (aeval D (q * p)) g = 0 := by
      rw [mul_comm q p, map_mul, End.mul_apply, hqg, map_zero]
    rw [hleft, hright, zero_add]
  smul_mem' := by
    rintro c f ⟨p, hp, hpf⟩
    exact ⟨p, hp, by rw [map_smul, hpf, smul_zero]⟩

private lemma monomial_annihilator (a : ℂ) (ha : a ≠ 0) (k : ℕ) (f : Entire)
    (hf : f.1 = fun z => z ^ k * Complex.exp (a * z)) : f ∈ unitAnnihilator := by
  have ht : (twist a f).1 = fun z => (X ^ k : ℂ[X]).eval z := by
    funext z
    change Complex.exp (-(a * z)) * f.1 z = _
    rw [congrFun hf z, mul_left_comm, ← Complex.exp_add]
    simp
  have hpow : iteratedDeriv (k + 1) (twist a f).1 = 0 := by
    rw [ht, iteratedDeriv_polynomial]
    rw [Polynomial.iterate_derivative_eq_zero (by simp)]
    funext z
    simp
  have htw : twist a (((D - a • 1) ^ (k + 1)) f) = 0 := by
    rw [← twist_pow]
    apply Subtype.ext
    rwa [coe_D_pow]
  have hz : ((D - a • 1) ^ (k + 1)) f = 0 := by
    apply Subtype.ext
    funext z
    have hz' : Complex.exp (-(a * z)) * (((D - a • 1) ^ (k + 1)) f).1 z = 0 :=
      congrFun (congrArg Subtype.val htw) z
    exact (mul_eq_zero.mp hz').resolve_left (Complex.exp_ne_zero _)
  refine ⟨(X - C a) ^ (k + 1), ?_, ?_⟩
  · simp [Polynomial.coeff_zero_eq_eval_zero, ha]
  · simpa [Algebra.algebraMap_eq_smul_one] using hz

private lemma eval_derivative_mem (f : Entire) (p : ℂ[X]) :
    (aeval D p) f ∈ orbit D f 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add, LinearMap.add_apply] using (orbit D f 0).add_mem hp hq
  | monomial n c =>
    have h : (D ^ n) f ∈ orbit D f 0 :=
      Submodule.subset_span ⟨n, by simp⟩
    simpa [Polynomial.aeval_monomial] using (orbit D f 0).smul_mem c h

private lemma first_orbit_of_anni (f : Entire) (hf : f ∈ unitAnnihilator) :
    f ∈ orbit D f 1 := by
  obtain ⟨p, hp, hz⟩ := hf
  let c := p.coeff 0
  have hc : c ≠ 0 := hp
  have hdiv : X ∣ p - C c := by
    rw [Polynomial.X_dvd_iff]
    simp [c]
  obtain ⟨q, hq⟩ := hdiv
  have hpeq : p = C c + X * q := by linear_combination hq
  have h := hz
  rw [hpeq, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    LinearMap.add_apply, End.mul_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, End.one_apply] at h
  have hg : D ((aeval D q) f) ∈ orbit D f 1 := by
    rw [← orbit_map D f 0]
    exact ⟨_, eval_derivative_mem f q, rfl⟩
  have hcf : c • f ∈ orbit D f 1 := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact (orbit D f 1).neg_mem hg
  simpa [smul_smul, inv_mul_cancel₀ hc] using (orbit D f 1).smul_mem c⁻¹ hcf

private lemma freq_subtype (f : Entire) (hf : f.1 ∈ nonzeroFrequencyPolynomials) :
    f ∈ unitAnnihilator := by
  let S : Submodule ℂ (ℂ → ℂ) := unitAnnihilator.map entireFunctions.subtype
  have hs : nonzeroFrequencyPolynomials ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, k, rfl⟩
    let u : Entire := ⟨fun z => z ^ k * Complex.exp (a * z), by
      change Differentiable ℂ (fun z : ℂ => z ^ k * Complex.exp (a * z))
      fun_prop⟩
    exact ⟨u, monomial_annihilator a ha k u rfl, rfl⟩
  obtain ⟨g, hg, hge⟩ := hs hf
  exact (Subtype.ext hge : g = f) ▸ hg

theorem assemble : type_of% @OMA.S_mo_286153.main := by
  intro f hf
  let g : Entire := ⟨f, hf⟩
  constructor
  · intro h
    have hg0 : g ∈ orbit D g 0 := Submodule.subset_span ⟨0, by simp⟩
    have hm : f ∈ derivativeTail f 0 := by
      rw [← orbit_map_subtype g 0]
      exact ⟨g, hg0, rfl⟩
    rw [← h 1, ← orbit_map_subtype g 1] at hm
    obtain ⟨j, hj, hjg⟩ := hm
    exact frequency_of_first_orbit g ((Subtype.ext hjg : j = g) ▸ hj)
  · intro h n
    have hg := first_orbit_of_anni g (freq_subtype g h)
    rw [← orbit_map_subtype g n, ← orbit_map_subtype g 0, orbit_from_first D g hg n]

end OMA.P_mo_286153

theorem OMA.solution : type_of% @OMA.S_mo_286153.main :=
  OMA.P_mo_286153.assemble
