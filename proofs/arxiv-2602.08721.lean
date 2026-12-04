import OMAStatements.S_arxiv_2602_08721

namespace OMA.X_arxiv_2602_08721

open Polynomial Filter
open scoped BigOperators

abbrev RF := RatFunc ℚ

noncomputable def shift (s : ℚ) : RF ≃ₐ[ℚ] RF :=
  IsFractionRing.algEquivOfAlgEquiv (Polynomial.taylorEquiv s)

lemma shift_poly (s : ℚ) (p : ℚ[X]) :
    shift s (algebraMap ℚ[X] RF p) = algebraMap ℚ[X] RF (p.taylor s) := by
  rw [shift, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  rfl

lemma shift_C (s c : ℚ) : shift s (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, shift_poly, taylor_C]

lemma shift_div (s : ℚ) (f : RF) :
    shift s f = algebraMap ℚ[X] RF (f.num.taylor s) /
      algebraMap ℚ[X] RF (f.denom.taylor s) := by
  conv_lhs => rw [← f.num_div_denom]
  rw [map_div₀, shift_poly, shift_poly]

lemma shift_undo (s : ℚ) (f : RF) : shift (-s) (shift s f) = f := by
  rw [show shift s f = _ from shift_div s f, map_div₀, shift_poly, shift_poly]
  have h (p : ℚ[X]) : (p.taylor s).taylor (-s) = p :=
    (Polynomial.taylorEquiv s).symm_apply_apply p
  rw [h, h, RatFunc.num_div_denom]

def Regular (a : ℂ) (f : RF) : Prop := f.denom.eval₂ (algebraMap ℚ ℂ) a ≠ 0

lemma regular_of_dvd {f : RF} {a : ℂ} {p : ℚ[X]} (hd : f.denom ∣ p)
    (hp : p.eval₂ (algebraMap ℚ ℂ) a ≠ 0) : Regular a f := by
  obtain ⟨q, rfl⟩ := hd
  exact fun h => hp (by rw [eval₂_mul, h, zero_mul])

lemma regular_add {a : ℂ} {f g : RF} (hf : Regular a f) (hg : Regular a g) :
    Regular a (f+g) := by
  apply regular_of_dvd (RatFunc.denom_add_dvd f g)
  rw [eval₂_mul]
  exact mul_ne_zero hf hg

lemma regular_mul {a : ℂ} {f g : RF} (hf : Regular a f) (hg : Regular a g) :
    Regular a (f*g) := by
  apply regular_of_dvd (RatFunc.denom_mul_dvd f g)
  rw [eval₂_mul]
  exact mul_ne_zero hf hg

lemma regular_neg {a : ℂ} {f : RF} (hf : Regular a f) : Regular a (-f) := by
  have hm : -f = algebraMap ℚ[X] RF (-f.num) / algebraMap ℚ[X] RF f.denom := by
    rw [map_neg, neg_div, RatFunc.num_div_denom]
  rw [hm]
  exact regular_of_dvd (RatFunc.denom_div_dvd _ _) hf

lemma regular_sub {a : ℂ} {f g : RF} (hf : Regular a f) (hg : Regular a g) :
    Regular a (f-g) := by
  rw [sub_eq_add_neg]
  exact regular_add hf (regular_neg hg)

lemma regular_shift_forward {a : ℂ} {f : RF} (s : ℚ)
    (h : Regular (a+(s : ℂ)) f) : Regular a (shift s f) := by
  rw [shift_div]
  apply regular_of_dvd (RatFunc.denom_div_dvd _ _)
  unfold Regular at h
  simpa [taylor_apply, eval₂_comp] using h

lemma regular_shift (a : ℂ) (f : RF) (s : ℚ) :
    Regular a (shift s f) ↔ Regular (a+(s : ℂ)) f := by
  refine ⟨fun h => ?_, regular_shift_forward s⟩
  rw [← shift_undo s f]
  apply regular_shift_forward
  simpa using h

lemma roots_finite (p : ℚ[X]) (hp : p ≠ 0) :
    {a : ℂ | p.eval₂ (algebraMap ℚ ℂ) a = 0}.Finite := by
  have hmap : p.map (algebraMap ℚ ℂ) ≠ 0 := map_ne_zero hp
  simpa [IsRoot, eval_map] using (p.map (algebraMap ℚ ℂ)).finite_setOfPred_isRoot hmap

/-- A rational difference can have no poles if its permitted poles belong to distinct
    translation orbits under addition by integers. -/
lemma regular_of_difference {f : RF}
    (h : ∀ a : ℂ, a ≠ -1 → a ≠ -(1/2) → Regular a (f-shift 1 f)) :
    ∀ a : ℂ, Regular a f := by
  classical
  intro a ha
  let poles : Set ℤ := {k | ¬ Regular (a+(k : ℂ)) f}
  have hfin : poles.Finite := by
    have hi : Function.Injective (fun k : ℤ => a+(k : ℂ)) := by
      intro j k hk
      exact_mod_cast add_left_cancel hk
    have hfin' := (roots_finite f.denom f.denom_ne_zero).preimage hi.injOn
    simpa [poles, Regular, Set.preimage] using hfin'
  have h0 : 0 ∈ poles := by simpa [poles, Regular] using ha
  let mn := hfin.toFinset.min' ⟨0, by simpa using h0⟩
  let mx := hfin.toFinset.max' ⟨0, by simpa using h0⟩
  have hmn : mn ∈ poles := hfin.mem_toFinset.mp (Finset.min'_mem _ _)
  have hmx : mx ∈ poles := hfin.mem_toFinset.mp (Finset.max'_mem _ _)
  have hle : mn ≤ mx := Finset.min'_le _ _ (hfin.mem_toFinset.mpr hmx)
  have hprev : Regular (a+((mn-1 : ℤ) : ℂ)) f := by
    by_contra! hprev
    exact (show ¬ mn ≤ mn-1 by omega)
      (Finset.min'_le _ _ (hfin.mem_toFinset.mpr hprev))
  have hnext : Regular (a+((mx+1 : ℤ) : ℂ)) f := by
    by_contra! hnext
    exact (show ¬ mx+1 ≤ mx by omega)
      (Finset.le_max' _ _ (hfin.mem_toFinset.mpr hnext))
  have hlow : ¬ Regular (a+((mn-1 : ℤ) : ℂ)) (f-shift 1 f) := by
    intro hl
    have ht := regular_sub hprev hl
    rw [sub_sub_cancel, regular_shift] at ht
    apply hmn
    push_cast at ht
    simpa only [sub_add_cancel, add_assoc] using ht
  have hhigh : ¬ Regular (a+(mx : ℂ)) (f-shift 1 f) := by
    intro hh
    have ht : Regular (a+(mx : ℂ)) (shift 1 f) := by
      rw [regular_shift]
      simpa only [Int.cast_add, Int.cast_one, Rat.cast_one, add_assoc] using hnext
    have hadd := regular_add hh ht
    rw [sub_add_cancel] at hadd
    exact hmx hadd
  have he (z : ℂ) (hz : ¬ Regular z (f-shift 1 f)) : z = -1 ∨ z = -(1/2) := by
    by_contra! hn
    exact hz (h z hn.1 hn.2)
  have hler : (mn : ℝ) ≤ mx := by exact_mod_cast hle
  rcases he _ hlow with h1 | h1 <;> rcases he _ hhigh with h2 | h2
  all_goals
    have h1r := congrArg Complex.re h1
    have h2r := congrArg Complex.re h2
    norm_num [Complex.add_re] at h1r h2r
    linarith

lemma polynomial_of_regular {f : RF} (h : ∀ a : ℂ, Regular a f) :
    ∃ p : ℚ[X], f = algebraMap ℚ[X] RF p := by
  have hdeg : f.denom.natDegree = 0 := by
    by_contra hn
    have hm : (f.denom.map (algebraMap ℚ ℂ)).degree ≠ 0 := by
      rw [degree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
      exact fun hm => hn (natDegree_eq_of_degree_eq_some hm)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hm
    exact h a (by simpa [IsRoot, eval_map] using ha)
  have hc : f.denom = 1 := by
    rw [eq_C_of_natDegree_eq_zero hdeg]
    have hmono : f.denom.leadingCoeff = 1 := f.monic_denom
    have hcoef : f.denom.coeff 0 = 1 := by simpa [leadingCoeff, hdeg] using hmono
    rw [hcoef, C_1]
  refine ⟨f.num, ?_⟩
  calc
    f = algebraMap ℚ[X] RF f.num / algebraMap ℚ[X] RF f.denom := f.num_div_denom.symm
    _ = algebraMap ℚ[X] RF f.num := by rw [hc, map_one, div_one]

def Small (f : RF) : Prop := f = 0 ∨ f.intDegree < 0

lemma small_zero : Small (0 : RF) := Or.inl rfl

lemma small_add {f g : RF} (hf : Small f) (hg : Small g) : Small (f+g) := by
  rcases hf with rfl | hf
  · simpa using hg
  rcases hg with rfl | hg
  · rw [add_zero]
    exact Or.inr hf
  by_cases hfg : f+g = 0
  · exact Or.inl hfg
  have hg0 : g ≠ 0 := fun hh => by simp [hh] at hg
  exact Or.inr ((RatFunc.intDegree_add_le hg0 hfg).trans_lt (max_lt hf hg))

lemma small_poly {p : ℚ[X]} (h : Small (algebraMap ℚ[X] RF p)) : p = 0 := by
  rcases h with h | h
  · exact RatFunc.algebraMap_injective ℚ (h.trans (map_zero _).symm)
  · rw [RatFunc.intDegree_polynomial] at h
    exact (not_lt_of_ge (Int.natCast_nonneg _) h).elim

lemma eventually_poly_ne {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) ≠ 0 := by
  have hfin : {n : ℕ | p.eval (n : ℚ) = 0}.Finite :=
    (p.finite_setOfPred_isRoot hp).preimage (fun x _ y _ h => by exact_mod_cast h)
  obtain ⟨N,hN⟩ := hfin.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn hpole
  exact (not_le_of_gt hn) (hN hpole)

lemma poly_eq_zero_of_eventually_eval_zero (p : ℚ[X])
    (h : ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) = 0) : p = 0 := by
  by_contra hp
  exact (h.and (eventually_poly_ne hp)).exists.elim fun _ hn => hn.2 hn.1

lemma shift_no_telescope {f : RF}
    (hreg : ∀ a : ℂ, a ≠ -1 → a ≠ -(1/2) → Regular a (f-shift 1 f))
    (hsmall : Small (f-shift 1 f)) : ∃ c : ℚ, f = RatFunc.C c := by
  obtain ⟨p, rfl⟩ := polynomial_of_regular (regular_of_difference hreg)
  rw [shift_poly, ← map_sub] at hsmall
  have he := sub_eq_zero.mp (small_poly hsmall)
  have hval (n : ℕ) : p.eval (n : ℚ) = p.eval 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← taylor_eval, ← he, ih]
  have hp : p-C (p.eval 0) = 0 := by
    apply poly_eq_zero_of_eventually_eval_zero
    filter_upwards with n
    simpa only [eval_sub, eval_C, sub_eq_zero] using hval n
  exact ⟨p.eval 0, by
    conv_lhs => rw [sub_eq_zero.mp hp, RatFunc.algebraMap_C]⟩

lemma small_mul {f g : RF} (hf : Small f) (hg : Small g) : Small (f*g) := by
  rcases hf with rfl | hf
  · simpa using small_zero
  rcases hg with rfl | hg
  · simpa using small_zero
  have hf0 : f ≠ 0 := fun hh => by simp [hh] at hf
  have hg0 : g ≠ 0 := fun hh => by simp [hh] at hg
  right
  rw [RatFunc.intDegree_mul hf0 hg0]
  omega

lemma small_const_mul {g : RF} (a : ℚ) (hg : Small g) : Small (RatFunc.C a*g) := by
  rcases hg with rfl | hg
  · simpa using small_zero
  by_cases ha : a = 0
  · simpa [ha] using small_zero
  have hg0 : g ≠ 0 := fun hh => by simp [hh] at hg
  right
  rw [RatFunc.intDegree_mul (by simpa using ha) hg0, RatFunc.intDegree_C, zero_add]
  exact hg

lemma small_inv_linear (a : ℚ) : Small ((RatFunc.X + RatFunc.C a : RF)⁻¹) := by
  have hp : (X + C a : ℚ[X]).natDegree = 1 := natDegree_X_add_C a
  have he : (RatFunc.X + RatFunc.C a : RF) = algebraMap ℚ[X] RF (X + C a) := by
    rw [map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  right
  rw [RatFunc.intDegree_inv, he, RatFunc.intDegree_polynomial, hp]
  norm_num

noncomputable def regularRing (a : ℂ) : Subring RF where
  carrier := {f | Regular a f}
  one_mem' := by simp [Regular]
  mul_mem' := regular_mul
  zero_mem' := by simp [Regular]
  add_mem' := regular_add
  neg_mem' := regular_neg

lemma regular_const (a : ℂ) (c : ℚ) : Regular a (RatFunc.C c) := by
  rw [Regular, RatFunc.denom_C, eval₂_one]
  exact one_ne_zero

lemma regular_inv_linear {z : ℂ} {a : ℚ} (h : z ≠ -(a : ℂ)) :
    Regular z ((RatFunc.X+RatFunc.C a : RF)⁻¹) := by
  have he : (RatFunc.X+RatFunc.C a : RF)⁻¹ =
      algebraMap ℚ[X] RF 1 / algebraMap ℚ[X] RF (X+C a) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [he]
  apply regular_of_dvd (RatFunc.denom_div_dvd _ _)
  simp only [eval₂_add, eval₂_X, eval₂_C]
  exact fun he => h (eq_neg_of_add_eq_zero_left he)

noncomputable abbrev atNat (n : ℚ) (f : RF) : ℚ := RatFunc.eval (RingHom.id ℚ) n f

lemma regular_rat (x : ℚ) (f : RF) :
    Regular (x : ℂ) f ↔ f.denom.eval x ≠ 0 := by
  unfold Regular
  change f.denom.eval₂ (algebraMap ℚ ℂ) ((algebraMap ℚ ℂ) x) ≠ 0 ↔ _
  rw [Polynomial.eval₂_at_apply]
  simp

lemma eval_fraction {x : ℚ} {p q : ℚ[X]} (hq : q.eval x ≠ 0) :
    atNat x (algebraMap ℚ[X] RF p / algebraMap ℚ[X] RF q) = p.eval x / q.eval x := by
  let f : RF := algebraMap ℚ[X] RF p / algebraMap ℚ[X] RF q
  have hq0 : q ≠ 0 := fun h => hq (by simp [h])
  have hreg : Regular (x : ℂ) f := by
    apply regular_of_dvd (RatFunc.denom_div_dvd p q)
    change q.eval₂ (algebraMap ℚ ℂ) ((algebraMap ℚ ℂ) x) ≠ 0
    rw [Polynomial.eval₂_at_apply]
    exact (_root_.map_ne_zero (algebraMap ℚ ℂ)).mpr hq
  have hf := (regular_rat x f).mp hreg
  have he : f.num*q = p*f.denom := by
    apply RatFunc.algebraMap_injective ℚ
    simp only [map_mul]
    apply (div_eq_div_iff (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero hq0)).mp
    exact f.num_div_denom
  change f.num.eval x / f.denom.eval x = _
  apply (div_eq_div_iff hf hq).mpr
  simpa only [eval_mul] using congrArg (eval x) he

abbrev SQ := Germ (atTop : Filter ℕ) ℚ

noncomputable def timeEval : RF →+* SQ where
  toFun f := (fun n : ℕ => atNat (n : ℚ) f)
  map_zero' := Germ.coe_eq.mpr (by simp)
  map_one' := Germ.coe_eq.mpr (by simp)
  map_add' f g := by
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_poly_ne f.denom_ne_zero, eventually_poly_ne g.denom_ne_zero] with n hf hg
    exact RatFunc.eval_add (RingHom.id ℚ) (n : ℚ) (by simpa using hf) (by simpa using hg)
  map_mul' f g := by
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_poly_ne f.denom_ne_zero, eventually_poly_ne g.denom_ne_zero] with n hf hg
    exact RatFunc.eval_mul (RingHom.id ℚ) (n : ℚ) (by simpa using hf) (by simpa using hg)

lemma timeEval_injective : Function.Injective timeEval := timeEval.injective

lemma eval_shift_nat_eventually (f : RF) :
    ∀ᶠ n : ℕ in atTop, atNat (n : ℚ) (shift 1 f) = atNat ((n+1 : ℕ) : ℚ) f := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (eventually_poly_ne f.denom_ne_zero)] with n hn
  rw [shift_div, eval_fraction (by simpa [taylor_eval, Nat.cast_add] using hn)]
  simp [taylor_eval, Nat.cast_add, RatFunc.eval]

end OMA.X_arxiv_2602_08721

namespace OMA.X_arxiv_2602_08721

universe u

section CoefficientRows

open MvPowerSeries

variable {σ : Type u} [DecidableEq σ]
variable {A B : Type*} [CommRing A] [CommRing B]

abbrev Exponents (σ : Type*) := σ →₀ ℕ

/-- A finitely supported row selects a linear combination of series coefficients. -/
noncomputable def rowEval (φ : A →+* B) (P : MvPowerSeries σ B) :
    ((Exponents σ) →₀ A) →+ B where
  toFun v := v.sum fun m a => φ a * coeff m P
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun m => by simp)
    (fun m a b => by rw [map_add, add_mul])

lemma rowEval_apply (φ : A →+* B) (P : MvPowerSeries σ B) (v : Exponents σ →₀ A) :
    rowEval φ P v = v.sum fun m a => φ a * coeff m P := rfl

lemma rowEval_single (φ : A →+* B) (P : MvPowerSeries σ B)
    (m : Exponents σ) (a : A) :
    rowEval φ P (Finsupp.single m a) = φ a * coeff m P := by
  rw [rowEval_apply, Finsupp.sum_single_index (by simp [map_zero])]

lemma rowEval_mapRange {A' : Type*} [CommRing A'] (φ : A →+* B) (ψ : A' →+* A)
    (P : MvPowerSeries σ B) (v : Exponents σ →₀ A') :
    rowEval φ P (v.mapRange ψ (map_zero ψ)) = rowEval (φ.comp ψ) P v := by
  rw [rowEval_apply, rowEval_apply, Finsupp.sum_mapRange_index
    (h := fun m a => φ a * coeff m P) (fun _ => by simp)]
  rfl

lemma rowEval_smul (φ : A →+* B) (P : MvPowerSeries σ B) (v : Exponents σ →₀ A)
    (c : A) : rowEval φ P (c • v) = φ c * rowEval φ P v := by
  rw [rowEval_apply, Finsupp.sum_smul_index (fun _ => by simp), rowEval_apply]
  simp only [Finsupp.sum, Finset.mul_sum, map_mul, mul_assoc]

lemma rowEval_series_add (φ : A →+* B) (P Q : MvPowerSeries σ B) (v : Exponents σ →₀ A) :
    rowEval φ (P+Q) v = rowEval φ P v + rowEval φ Q v := by
  simp only [rowEval_apply, Finsupp.sum, map_add, mul_add, Finset.sum_add_distrib]

lemma rowEval_series_map {B' : Type*} [CommRing B'] (φ : A →+* B) (ψ : B →+* B')
    (P : MvPowerSeries σ B) (v : Exponents σ →₀ A) :
    rowEval (ψ.comp φ) (MvPowerSeries.map ψ P) v = ψ (rowEval φ P v) := by
  simp only [rowEval_apply, Finsupp.sum, map_sum, map_mul, coeff_map, RingHom.comp_apply]

lemma rowEval_monomial (φ : A →+* B) (v : Exponents σ →₀ A) (m : Exponents σ) :
    rowEval φ (monomial m 1) v = φ (v m) := by
  rw [rowEval_apply, Finsupp.sum]
  by_cases hm : m ∈ v.support
  · rw [Finset.sum_eq_single_of_mem m hm]
    · simp [coeff_monomial]
    · intro i hi hne
      simp [coeff_monomial, hne, Ne.symm hne]
  · have hz : v m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [hz, map_zero]
    exact Finset.sum_eq_zero fun i hi => by
      have h : i ≠ m := fun h => hm (h ▸ hi)
      simp [coeff_monomial, h, Ne.symm h]

/-- Precomposing a coefficient row with multiplication has finite support. -/
noncomputable def rowAct (P : MvPowerSeries σ A) (v : Exponents σ →₀ A) :
    Exponents σ →₀ A :=
  v.sum fun m a => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
    Finsupp.single ij.2 (a*coeff ij.1 P)

lemma rowEval_rowAct (φ : A →+* B) (P : MvPowerSeries σ A) (Q : MvPowerSeries σ B)
    (v : Exponents σ →₀ A) :
    rowEval φ Q (rowAct P v) = rowEval φ (MvPowerSeries.map φ P * Q) v := by
  simp only [rowAct, Finsupp.sum, map_sum, rowEval_single, map_mul]
  rw [rowEval_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [coeff_mul, coeff_map, Finset.mul_sum, mul_assoc]

lemma rowAct_add (P Q : MvPowerSeries σ A) (v : Exponents σ →₀ A) :
    rowAct (P+Q) v = rowAct P v + rowAct Q v := by
  simp only [rowAct, Finsupp.sum, map_add, mul_add, Finsupp.single_add, Finset.sum_add_distrib]

lemma rowAct_one (v : Exponents σ →₀ A) : rowAct (1 : MvPowerSeries σ A) v = v := by
  ext i
  calc
    _ = rowEval (RingHom.id A) (monomial i 1) (rowAct 1 v) := (rowEval_monomial _ _ _).symm
    _ = _ := by rw [rowEval_rowAct, map_one, one_mul, rowEval_monomial]; rfl

lemma rowAct_coeff (P : MvPowerSeries σ A) (v : Exponents σ →₀ A) (i : Exponents σ) :
    rowAct P v i = ∑ m ∈ v.support, ∑ j ∈ Finset.HasAntidiagonal.antidiagonal m,
      if j.2 = i then v m * coeff j.1 P else 0 := by
  simp only [rowAct, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma rowAct_strict (P : MvPowerSeries σ A) (hP : constantCoeff P = 0)
    (v : Exponents σ →₀ A) (i : Exponents σ)
    (hv : ∀ m, i.degree < m.degree → v m = 0) : rowAct P v i = 0 := by
  rw [rowAct_coeff]
  refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun j hj => ?_
  split
  next hi =>
    rw [Finset.HasAntidiagonal.mem_antidiagonal, hi] at hj
    by_cases hj₀ : j.1 = 0
    · simp only [hj₀, coeff_zero_eq_constantCoeff, hP, mul_zero]
    · have hpos : 0 < j.1.degree := Nat.pos_of_ne_zero (fun h => hj₀ ((Finsupp.degree_eq_zero_iff _).mp h))
      have hd : i.degree < m.degree := by
        rw [← hj, map_add]
        omega
      rw [hv m hd, zero_mul]
  next => rfl

lemma rowAct_scaleSmall (P : MvPowerSeries σ RF) (hP : constantCoeff P = 0)
    (hsmall : ∀ i, Small (coeff i P)) (v : Exponents σ →₀ RF) (i : Exponents σ)
    (hv : ∀ m, i.degree < m.degree → ∃ c : ℚ, v m = RatFunc.C c) :
    Small (rowAct P v i) := by
  rw [rowAct_coeff]
  have hs {ι : Type u} (s : Finset ι) (g : ι → RF) (h : ∀ j ∈ s, Small (g j)) :
      Small (∑ j ∈ s, g j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using small_zero
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact small_add (h j (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
  refine hs _ _ fun m hm => hs _ _ fun j hj => ?_
  split
  next hi =>
    rw [Finset.HasAntidiagonal.mem_antidiagonal, hi] at hj
    by_cases hj₀ : j.1 = 0
    · simpa only [hj₀, coeff_zero_eq_constantCoeff, hP, mul_zero] using small_zero
    · have hpos : 0 < j.1.degree := Nat.pos_of_ne_zero (fun h => hj₀ ((Finsupp.degree_eq_zero_iff _).mp h))
      have hd : i.degree < m.degree := by
        rw [← hj, map_add]
        omega
      obtain ⟨c, hc⟩ := hv m hd
      rw [hc]
      exact small_const_mul c (hsmall j.1)
  next => exact small_zero

lemma rowAct_regular (P : MvPowerSeries σ RF) (hP : constantCoeff P = 0) (a : ℂ)
    (hreg : ∀ i, Regular a (coeff i P)) (v : Exponents σ →₀ RF) (i : Exponents σ)
    (hv : ∀ m, i.degree < m.degree → ∃ c : ℚ, v m = RatFunc.C c) :
    Regular a (rowAct P v i) := by
  rw [rowAct_coeff]
  have hs {ι : Type u} (s : Finset ι) (g : ι → RF) (h : ∀ j ∈ s, Regular a (g j)) :
      Regular a (∑ j ∈ s, g j) :=
    (regularRing a).sum_mem h
  refine hs _ _ fun m hm => hs _ _ fun j hj => ?_
  have hz : Regular a (0 : RF) := (regularRing a).zero_mem
  split
  next hi =>
    rw [Finset.HasAntidiagonal.mem_antidiagonal, hi] at hj
    by_cases hj₀ : j.1 = 0
    · simpa only [hj₀, coeff_zero_eq_constantCoeff, hP, mul_zero] using hz
    · have hpos : 0 < j.1.degree := Nat.pos_of_ne_zero (fun h => hj₀ ((Finsupp.degree_eq_zero_iff _).mp h))
      have hd : i.degree < m.degree := by
        rw [← hj, map_add]
        omega
      obtain ⟨c, hc⟩ := hv m hd
      rw [hc]
      exact regular_mul (regular_const a c) (hreg j.1)
  next => exact hz

end CoefficientRows

section Relations

open MvPowerSeries Filter

variable {σ : Type*} [DecidableEq σ]

noncomputable def advance : SQ →+* SQ where
  toFun g := g.compTendsto (fun n : ℕ => n+1) (tendsto_add_atTop_nat 1)
  map_one' := rfl
  map_zero' := rfl
  map_add' g h := Germ.inductionOn₂ g h fun g h => rfl
  map_mul' g h := Germ.inductionOn₂ g h fun g h => rfl

lemma advance_eval (f : RF) : advance (timeEval f) = timeEval (shift 1 f) := by
  apply Germ.coe_eq.mpr
  filter_upwards [eval_shift_nat_eventually f] with n hn
  exact hn.symm

noncomputable def shiftRow (v : Exponents σ →₀ RF) : Exponents σ →₀ RF :=
  v.mapRange (shift 1) (map_zero (shift 1))

lemma shiftRow_apply (v : Exponents σ →₀ RF) (m : Exponents σ) :
    shiftRow v m = shift 1 (v m) := Finsupp.mapRange_apply

def Relation (G : MvPowerSeries σ SQ) (v : Exponents σ →₀ RF) : Prop :=
  rowEval timeEval G v = 0

lemma relation_step {G : MvPowerSeries σ SQ} {T : MvPowerSeries σ RF}
    (hG : MvPowerSeries.map advance G = MvPowerSeries.map timeEval T * G)
    {v : Exponents σ →₀ RF} (hv : Relation G v) :
    Relation G (rowAct T (shiftRow v)) := by
  rw [Relation, rowEval_rowAct, ← hG]
  change rowEval timeEval (MvPowerSeries.map advance G)
    (v.mapRange (shift 1).toRingHom (map_zero _)) = 0
  rw [rowEval_mapRange]
  have hm : timeEval.comp (shift 1).toRingHom = advance.comp timeEval :=
    RingHom.ext fun f => (advance_eval f).symm
  rw [hm, rowEval_series_map]
  exact (congrArg advance hv).trans (map_zero _)

def BoundedRow (D : ℕ) (v : Exponents σ →₀ RF) : Prop :=
  ∀ i, D < i.degree → v i = 0

noncomputable def topSupport (D : ℕ) (v : Exponents σ →₀ RF) : Finset (Exponents σ) :=
  v.support.filter fun i => i.degree = D

lemma row_bound (v : Exponents σ →₀ RF) :
    BoundedRow (v.support.sup Finsupp.degree) v := by
  intro i hi
  by_contra! h
  exact (not_le_of_gt hi) (Finset.le_sup (f := Finsupp.degree) (Finsupp.mem_support_iff.mpr h))

lemma rowAct_on_top {T : MvPowerSeries σ RF} (hT : constantCoeff T = 1)
    {D : ℕ} {v : Exponents σ →₀ RF} (hv : BoundedRow D v) {i : Exponents σ}
    (hi : D ≤ i.degree) :
    rowAct T (shiftRow v) i = shift 1 (v i) := by
  have hc : constantCoeff (T-1) = 0 := by rw [map_sub, map_one, hT, sub_self]
  have ht := rowAct_strict (T-1) hc (shiftRow v) i (fun m hm => by
    rw [shiftRow_apply, hv m (hi.trans_lt hm), map_zero])
  have hadd : T = (1 : MvPowerSeries σ RF)+(T-1) := by ring
  conv_lhs => rw [hadd, rowAct_add, Finsupp.add_apply, rowAct_one, ht, add_zero]
  exact shiftRow_apply v i

/-- A relation with the least possible top support can be normalized to be invariant under the step. -/
lemma invariant_relation {G : MvPowerSeries σ SQ} {T : MvPowerSeries σ RF}
    (hG : MvPowerSeries.map advance G = MvPowerSeries.map timeEval T * G)
    (hT : constantCoeff T = 1)
    (hn : ∃ v, Relation G v ∧ v ≠ 0) :
    ∃ D v, Relation G v ∧ v ≠ 0 ∧ BoundedRow D v ∧ rowAct T (shiftRow v) = v := by
  classical
  have hex : ∃ D, ∃ v, Relation G v ∧ v ≠ 0 ∧ BoundedRow D v := by
    obtain ⟨v, hv, hne⟩ := hn
    exact ⟨_, v, hv, hne, row_bound v⟩
  let D := Nat.find hex
  have hD : ∃ v, Relation G v ∧ v ≠ 0 ∧ BoundedRow D v := Nat.find_spec hex
  have hek : ∃ K, ∃ v, Relation G v ∧ v ≠ 0 ∧ BoundedRow D v ∧ (topSupport D v).card ≤ K := by
    obtain ⟨v, hv, hne, hb⟩ := hD
    exact ⟨_,v,hv,hne,hb,le_rfl⟩
  let K := Nat.find hek
  obtain ⟨u, hu, hune, hub, huk⟩ := Nat.find_spec hek
  have ht : (topSupport D u).Nonempty := by
    by_contra ht
    have hz (i : Exponents σ) (hd : D ≤ i.degree) : u i = 0 := by
      rcases lt_or_eq_of_le hd with hd | hd
      · exact hub i hd
      · apply Finsupp.notMem_support_iff.mp
        intro hi
        exact ht ⟨i, Finset.mem_filter.mpr ⟨hi,hd.symm⟩⟩
    by_cases hD0 : D = 0
    · exact hune (Finsupp.ext fun i => hz i (hD0 ▸ Nat.zero_le _))
    · have hd : BoundedRow (D-1) u := fun i hi => hz i (by omega)
      have hfind := Nat.find_min' hex ⟨u,hu,hune,hd⟩
      change D ≤ D-1 at hfind
      omega
  obtain ⟨i, hi⟩ := ht
  have hi' := Finset.mem_filter.mp hi
  have hi0 : u i ≠ 0 := Finsupp.mem_support_iff.mp hi'.1
  let v := (u i)⁻¹ • u
  have hsupp : v.support = u.support := Finsupp.support_smul_eq (inv_ne_zero hi0)
  have hv : Relation G v := by
    show rowEval timeEval G ((u i)⁻¹ • u) = 0
    rw [rowEval_smul, hu, mul_zero]
  have hvi : v i = 1 := by
    change (u i)⁻¹*u i = 1
    exact inv_mul_cancel₀ hi0
  have hvb : BoundedRow D v := fun j hj => by
    change (u i)⁻¹*u j = 0
    rw [hub j hj, mul_zero]
  have hvne : v ≠ 0 := by
    intro hz
    have := congrArg (fun w : Exponents σ →₀ RF => w i) hz
    simpa [hvi] using this
  refine ⟨D,v,hv,hvne,hvb,?_⟩
  let w := rowAct T (shiftRow v)-v
  change _ = _
  by_contra! hne
  have hwne : w ≠ 0 := fun h => hne (sub_eq_zero.mp h)
  have hw : Relation G w := by
    show rowEval timeEval G (rowAct T (shiftRow v)-v) = 0
    rw [map_sub, hv, relation_step hG hv, sub_zero]
  have hwb : BoundedRow D w := by
    intro j hj
    change rowAct T (shiftRow v) j - v j = 0
    rw [rowAct_on_top hT hvb hj.le, hvb j hj, map_zero, sub_zero]
  have htop : (topSupport D w) ⊆ (topSupport D u).erase i := by
    intro j hj
    obtain ⟨hjmem,hjd⟩ := Finset.mem_filter.mp hj
    have hj0 : w j ≠ 0 := Finsupp.mem_support_iff.mp hjmem
    have hstep : w j = shift 1 (v j) - v j := by
      change rowAct T (shiftRow v) j - v j = _
      rw [rowAct_on_top hT hvb (hjd ▸ le_rfl)]
    have hji : j ≠ i := by
      rintro rfl
      exact hj0 (by rw [hstep, hvi, map_one, sub_self])
    have hjv : j ∈ v.support := by
      apply Finsupp.mem_support_iff.mpr
      intro hz
      exact hj0 (by rw [hstep, hz, map_zero, sub_zero])
    rw [hsupp] at hjv
    exact Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨hjv,hjd⟩⟩
  have hlt := (Finset.card_le_card htop).trans_lt
    (Finset.card_erase_lt_of_mem hi)
  have hfind := Nat.find_min' hek ⟨w,hw,hwne,hwb,le_rfl⟩
  change K ≤ (topSupport D w).card at hfind
  omega

lemma invariant_constant {T : MvPowerSeries σ RF}
    (hT : constantCoeff T = 1)
    (hsmall : ∀ i, Small (coeff i (T-1)))
    (hreg : ∀ a : ℂ, a ≠ -1 → a ≠ -(1/2) → ∀ i, Regular a (coeff i (T-1)))
    {v : Exponents σ →₀ RF} {D : ℕ} (hb : BoundedRow D v)
    (hinv : rowAct T (shiftRow v) = v) : ∀ i, ∃ c : ℚ, v i = RatFunc.C c := by
  have hc : constantCoeff (T-1) = 0 := by rw [map_sub, map_one, hT, sub_self]
  have hadd : T = (1 : MvPowerSeries σ RF)+(T-1) := by ring
  have hstep (i : Exponents σ) :
      v i - shift 1 (v i) = rowAct (T-1) (shiftRow v) i := by
    conv_lhs => enter [1]; rw [← hinv, hadd, rowAct_add, Finsupp.add_apply, rowAct_one, shiftRow_apply]
    abel
  intro i
  by_cases hi : D < i.degree
  · exact ⟨0, by rw [hb i hi, map_zero]⟩
  have hgo (k : ℕ) (i : Exponents σ) (hi : i.degree ≤ D) (hk : D-i.degree = k) :
      ∃ c : ℚ, v i = RatFunc.C c := by
    induction k using Nat.strong_induction_on generalizing i with
    | h k ih =>
      have hprev (j : Exponents σ) (hj : i.degree < j.degree) :
          ∃ c : ℚ, shiftRow v j = RatFunc.C c := by
        rw [shiftRow_apply]
        rcases le_or_gt j.degree D with hjD | hjD
        · obtain ⟨c,hcf⟩ := ih (D-j.degree) (by omega) j hjD rfl
          exact ⟨c, by rw [hcf, shift_C]⟩
        · exact ⟨0, by rw [hb j hjD, map_zero, map_zero]⟩
      apply shift_no_telescope
      · intro a ha hb
        rw [hstep]
        exact rowAct_regular _ hc a (hreg a ha hb) _ i hprev
      · rw [hstep]
        exact rowAct_scaleSmall _ hc hsmall _ i hprev
  exact hgo _ i (Nat.le_of_not_gt hi) rfl

end Relations

section LastPole

open Filter MvPowerSeries

noncomputable def halfDenom : RF := RatFunc.X + RatFunc.C (1/2)

lemma halfDenom_poly :
    halfDenom = algebraMap (Polynomial ℚ) RF (Polynomial.X + Polynomial.C (1/2)) := by
  rw [halfDenom, map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

lemma halfDenom_ne : halfDenom ≠ 0 := by
  rw [halfDenom_poly]
  apply RatFunc.algebraMap_ne_zero
  intro h
  have := congrArg Polynomial.natDegree h
  simp at this

/-- A polynomial in the inverse of a linear function is regular at its zero
    precisely when its positive-power terms vanish. -/
lemma pole_powers {d : ℕ} (c₀ : ℚ) (c : ℕ → ℚ)
    (h : Regular (-(1/2)) (RatFunc.C c₀ + ∑ k ∈ Finset.range d,
      RatFunc.C (c k) * (halfDenom⁻¹)^ (k+1))) :
    ∀ k < d, c k = 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    let f := RatFunc.C c₀ + ∑ k ∈ Finset.range (d+1),
      RatFunc.C (c k) * (halfDenom⁻¹)^(k+1)
    let y : Polynomial ℚ := Polynomial.X + Polynomial.C (1/2)
    have hy : y.eval (-(1/2)) = 0 := by simp [y]
    have hyRF : (algebraMap (Polynomial ℚ) RF) y = halfDenom := halfDenom_poly.symm
    have he : halfDenom^(d+1) * f =
        algebraMap (Polynomial ℚ) RF
          (Polynomial.C c₀*y^(d+1) +
            ∑ k ∈ Finset.range (d+1), Polynomial.C (c k)*y^(d-k)) := by
      simp only [f, map_add, map_sum, map_mul, map_pow, RatFunc.algebraMap_C, hyRF, mul_add, Finset.mul_sum]
      congr 1
      · exact mul_comm _ _
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hpow : halfDenom^(d+1) * (halfDenom⁻¹)^(k+1) = halfDenom^(d-k) := by
          conv_lhs => enter [1, 2]; rw [show d+1 = (d-k)+(k+1) by omega]
          rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ halfDenom_ne, one_pow, mul_one]
        rw [mul_left_comm, hpow]
    have hr : f.denom.eval (-(1/2)) ≠ 0 := by
      apply (regular_rat _ f).mp
      simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
    have hpow : halfDenom^(d+1) = algebraMap (Polynomial ℚ) RF (y^(d+1)) := by
      rw [map_pow, hyRF]
    have hr' : (halfDenom^(d+1)).denom.eval (-(1/2)) ≠ 0 := by
      rw [hpow, RatFunc.denom_algebraMap, Polynomial.eval_one]
      exact one_ne_zero
    have hval := congrArg (atNat (-(1/2))) he
    unfold atNat at hval
    rw [RatFunc.eval_mul (RingHom.id ℚ) (-(1/2))
        (by simpa using hr') (by simpa using hr), hpow,
      RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at hval
    change Polynomial.eval _ (y^(d+1))*atNat (-(1/2)) f =
      Polynomial.eval _ (Polynomial.C c₀*y^(d+1) +
        ∑ k ∈ Finset.range (d+1), Polynomial.C (c k)*y^(d-k)) at hval
    have hlast : c d = 0 := by
      have hs : (∑ k ∈ Finset.range (d+1), c k * (0 : ℚ)^(d-k)) = c d := by
        rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
        · simp
        · intro k hk hkd
          have hp : d-k ≠ 0 := by have := Finset.mem_range.mp hk; omega
          rw [zero_pow hp, mul_zero]
      simp only [Polynomial.eval₂_id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_finsetSum, hy, zero_pow (Nat.succ_ne_zero _),
        zero_mul, mul_zero, zero_add, hs] at hval
      exact hval.symm
    intro k hk
    by_cases hkd : k = d
    · simpa [hkd] using hlast
    · apply ih _ k (by omega)
      simpa only [Finset.sum_range_succ, hlast, map_zero, zero_mul, add_zero] using h

noncomputable def powSeriesRow {σ : Type*} [DecidableEq σ] {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (v : Exponents σ →₀ A) : MvPowerSeries σ B →ₗ[B] B where
  toFun P := rowEval φ P v
  map_add' P Q := rowEval_series_add φ P Q v
  map_smul' a P := by
    simp only [rowEval_apply, Finsupp.sum, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma powSeriesRow_apply {σ : Type*} [DecidableEq σ] {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (v : Exponents σ →₀ A) (P : MvPowerSeries σ B) :
    powSeriesRow φ v P = rowEval φ P v := rfl

abbrev Exp := Exponents (Fin 5)
abbrev Poly (A : Type*) [CommSemiring A] := MvPolynomial (Fin 5) A
abbrev Series (A : Type*) := MvPowerSeries (Fin 5) A

noncomputable def denomStep {A : Type*} [CommRing A] (z : A) : Series A :=
  1 + ∑ i : Fin 5, C (z^(i.val+1)) * X i

lemma map_denomStep {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (z : A) :
    MvPowerSeries.map φ (denomStep z) = denomStep (φ z) := by
  simp [denomStep]

lemma denomStep_constant {A : Type*} [CommRing A] (z : A) :
    constantCoeff (denomStep z) = 1 := by simp [denomStep]

lemma denomStep_zero {A : Type*} [CommRing A] : denomStep (0 : A) = 1 := by
  simp [denomStep, zero_pow (Nat.succ_ne_zero _)]

noncomputable def singular : Series RF :=
  denomStep (RatFunc.C (1/2)*halfDenom⁻¹)

lemma regular_coeff_mul {a : ℂ} {P Q : Series RF}
    (hP : ∀ i, Regular a (coeff i P)) (hQ : ∀ i, Regular a (coeff i Q)) :
    ∀ i, Regular a (coeff i (P*Q)) := by
  intro i
  rw [coeff_mul]
  exact (regularRing a).sum_mem fun j hj => regular_mul (hP j.1) (hQ j.2)

lemma regular_row {a : ℂ} {P : Series RF} (hP : ∀ i, Regular a (coeff i P))
    (v : Exp →₀ ℚ) : Regular a (rowEval RatFunc.C P v) := by
  rw [rowEval_apply, Finsupp.sum]
  exact (regularRing a).sum_mem fun i hi => regular_mul (regular_const a _) (hP i)

lemma singular_regular_forces {Q : Series ℚ} (v : Exp →₀ ℚ)
    (h : Regular (-(1/2)) (rowEval RatFunc.C (singular * MvPowerSeries.map RatFunc.C Q) v)) :
    ∀ i : Fin 5, rowEval (RingHom.id ℚ) (X i * Q) v = 0 := by
  let d (k : ℕ) := if hk : k < 5 then
    rowEval (RingHom.id ℚ) (X (⟨k,hk⟩ : Fin 5)*Q) v * (1/2 : ℚ)^(k+1) else 0
  let d₀ := rowEval (RingHom.id ℚ) Q v
  have hf :
      rowEval RatFunc.C (singular * MvPowerSeries.map RatFunc.C Q) v =
        RatFunc.C d₀ + ∑ k ∈ Finset.range 5, RatFunc.C (d k)*(halfDenom⁻¹)^(k+1) := by
    have hmap (P : Series ℚ) :
        rowEval RatFunc.C (MvPowerSeries.map RatFunc.C P) v =
          RatFunc.C (rowEval (RingHom.id ℚ) P v) := by
      simpa using rowEval_series_map (RingHom.id ℚ) RatFunc.C P v
    have hFin (f : Fin 5 → RF) :
        (∑ i : Fin 5, f i) = ∑ k ∈ Finset.range 5, if hk : k < 5 then f ⟨k,hk⟩ else 0 := by
      rw [Finset.sum_fin_eq_sum_range]
    change powSeriesRow RatFunc.C v (singular * MvPowerSeries.map RatFunc.C Q) = _
    simp only [singular, denomStep, add_mul, one_mul, Finset.sum_mul,
      map_add, map_sum, powSeriesRow_apply, hmap, d₀]
    apply congrArg (RatFunc.C d₀ + ·)
    rw [hFin]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    dsimp [d]
    rw [dif_pos hk', dif_pos hk']
    rw [mul_assoc]
    have hsm (a : RF) (F : Series RF) : C a * F = a • F := by
      rw [Algebra.smul_def]
      rfl
    rw [hsm, ← powSeriesRow_apply, map_smul, smul_eq_mul, powSeriesRow_apply]
    rw [← MvPowerSeries.map_X RatFunc.C (⟨k,hk'⟩ : Fin 5), ← map_mul, hmap]
    rw [mul_pow, map_mul, map_pow]
    ring
  rw [hf] at h
  intro i
  have hz := pole_powers d₀ d h i.val i.isLt
  dsimp [d] at hz
  rw [if_pos i.isLt] at hz
  exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (by norm_num))

end LastPole

open Filter MvPowerSeries

/-- The half-integer pole isolates every elementary coordinate in an invariant row. -/
lemma no_relation {G : Series SQ} {T : Series RF}
    (hG : MvPowerSeries.map advance G = MvPowerSeries.map timeEval T * G)
    (hG₀ : coeff 0 G = 1)
    (hT : constantCoeff T = 1)
    (hsmall : ∀ i, Small (coeff i (T-1)))
    (hreg : ∀ a : ℂ, a ≠ -1 → a ≠ -(1/2) → ∀ i, Regular a (coeff i (T-1)))
    (hpol : ∀ i, Regular (-(1/2)) (coeff i (T*singular)))
    {v : Exp →₀ RF} (hv : Relation G v) : v = 0 := by
  by_contra hne
  obtain ⟨D,w,hw,hwne,hwb,hwinv⟩ := invariant_relation hG hT ⟨v,hv,hne⟩
  have hconst := invariant_constant hT hsmall hreg hwb hwinv
  let u := w.mapRange (atNat 0) (RatFunc.eval_zero _ _)
  have hlift : u.mapRange RatFunc.C (map_zero _) = w := by
    ext i
    obtain ⟨c,hc⟩ := hconst i
    simp only [u, Finsupp.mapRange_apply, hc, RatFunc.eval_C, RingHom.id_apply]
  have hshift : shiftRow w = w := by
    ext i
    obtain ⟨c,hc⟩ := hconst i
    rw [shiftRow_apply, hc, shift_C]
  rw [hshift] at hwinv
  have hfixed (P : Series RF) : rowEval RatFunc.C (T*P) u = rowEval RatFunc.C P u := by
    have hl (Q : Series RF) : rowEval RatFunc.C Q u = rowEval (RingHom.id RF) Q w := by
      rw [← hlift, rowEval_mapRange]
      rfl
    rw [hl, hl]
    calc
      rowEval (RingHom.id RF) (T*P) w =
          rowEval (RingHom.id RF) P (rowAct T w) := by simp [rowEval_rowAct, MvPowerSeries.map_id]
      _ = _ := by rw [hwinv]
  have hcoord (Q : Series ℚ) (i : Fin 5) : rowEval (RingHom.id ℚ) (X i*Q) u = 0 := by
    apply singular_regular_forces
    rw [← hfixed, ← mul_assoc]
    apply regular_row
    apply regular_coeff_mul hpol
    intro j
    exact regular_const _ _
  have hu (m : Exp) (hm : m ≠ 0) : u m = 0 := by
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hm
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    let I := m - Finsupp.single i 1
    have he : X (R := ℚ) i * monomial I 1 = monomial m 1 := by
      rw [X, monomial_mul_monomial, one_mul, add_comm, tsub_add_cancel_of_le hle]
    have h := hcoord (monomial I 1) i
    rwa [he, rowEval_monomial, RingHom.id_apply] at h
  have hwz (m : Exp) (hm : m ≠ 0) : w m = 0 := by
    rw [← hlift, Finsupp.mapRange_apply, hu m hm, map_zero]
  have heq : w = Finsupp.single 0 (w 0) := by
    ext i
    by_cases h : i = 0
    · subst i; exact (Finsupp.single_eq_same).symm
    · rw [hwz _ h, Finsupp.single_eq_of_ne h]
  have hw0 : w 0 = 0 := by
    refine timeEval_injective ?_
    rw [show timeEval (0 : RF) = 0 from map_zero timeEval]
    change rowEval timeEval G w = 0 at hw
    calc
      timeEval (w 0) = rowEval timeEval G (Finsupp.single 0 (w 0)) := by rw [rowEval_single, hG₀, mul_one]
      _ = rowEval timeEval G w := by rw [← heq]
      _ = 0 := hw
  exact hwne (by rw [heq, hw0, Finsupp.single_zero])

section Steps

open Filter MvPowerSeries

noncomputable def invOne {A : Type*} [CommRing A] (F : Series A) : Series A :=
  F.invOfUnit 1

lemma mul_invOne {A : Type*} [CommRing A] {F : Series A} (hF : constantCoeff F = 1) :
    F*invOne F = 1 := MvPowerSeries.mul_invOfUnit _ _ hF

lemma const_invOne {A : Type*} [CommRing A] (F : Series A) :
    constantCoeff (invOne F) = 1 := by simp [invOne, MvPowerSeries.constantCoeff_invOfUnit]

lemma invOne_unique {A : Type*} [CommRing A] {F G H : Series A}
    (hG : F*G = 1) (hH : F*H = 1) : G = H := by
  calc
    G = G*(F*H) := by rw [hH, mul_one]
    _ = (F*G)*H := by ring
    _ = H := by rw [hG, one_mul]

lemma invOne_mul {A : Type*} [CommRing A] {F G : Series A}
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    invOne (F*G) = invOne F*invOne G := by
  have h₁ := mul_invOne (F := F*G) (by rw [map_mul, hF, hG, mul_one])
  have h₂ : ((F*G)*(invOne F*invOne G)) = 1 := by
    rw [mul_mul_mul_comm, mul_invOne hF, mul_invOne hG, mul_one]
  exact invOne_unique h₁ h₂

lemma invOne_one {A : Type*} [CommRing A] : invOne (1 : Series A) = 1 := by
  simpa only [one_mul] using mul_invOne (F := (1 : Series A)) (map_one _)

lemma image_invOne {A B : Type*} [CommRing A] [CommRing B]
    (φ : Series A →+* Series B) {F : Series A} (h₁ : constantCoeff F = 1)
    (h₂ : constantCoeff (φ F) = 1) : φ (invOne F) = invOne (φ F) := by
  have hl : φ F * φ (invOne F) = 1 := by rw [← map_mul, mul_invOne h₁, map_one]
  exact invOne_unique hl (mul_invOne h₂)

lemma map_invOne {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {F : Series A} (hF : constantCoeff F = 1) :
    MvPowerSeries.map φ (invOne F) = invOne (MvPowerSeries.map φ F) := by
  apply image_invOne _ hF
  simpa [hF]

/-- The symmetric numerator step is a polynomial in the elementary coordinates,
    with one extra variable for the reciprocal of the time parameter. -/
noncomputable def numStep {A : Type*} [CommRing A] (φ : ℚ →+* A)
    (P : Poly (Polynomial ℚ)) (z : A) : Series A :=
  ((MvPolynomial.map (Polynomial.eval₂RingHom φ z) P : Poly A) : Series A)

lemma map_numStep {A B : Type*} [CommRing A] [CommRing B] (φ : ℚ →+* A)
    (ψ : A →+* B) (P : Poly (Polynomial ℚ)) (z : A) :
    MvPowerSeries.map ψ (numStep φ P z) = numStep (ψ.comp φ) P (ψ z) := by
  ext i
  simp only [numStep, coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  exact Polynomial.hom_eval₂ _ φ ψ z

lemma numStep_constant {A : Type*} [CommRing A] (φ : ℚ →+* A)
    {P : Poly (Polynomial ℚ)} (hP : MvPolynomial.constantCoeff P = 1) (z : A) :
    constantCoeff (numStep φ P z) = 1 := by
  rw [numStep, ← coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe, MvPolynomial.coeff_map,
    ← MvPolynomial.constantCoeff_eq, hP, map_one]

lemma numStep_zero {A : Type*} [CommRing A] (φ : ℚ →+* A)
    {P : Poly (Polynomial ℚ)} (hP : MvPolynomial.map (Polynomial.evalRingHom 0) P = 1) :
    numStep φ P 0 = 1 := by
  have he : Polynomial.eval₂RingHom φ 0 = φ.comp (Polynomial.evalRingHom 0) := by
    ext a <;> simp
  rw [numStep, he, ← MvPolynomial.map_map, hP, map_one]
  simp

noncomputable def step {A : Type*} [CommRing A] (φ : ℚ →+* A)
    (P : Poly (Polynomial ℚ)) (a b : A) : Series A :=
  numStep φ P a * invOne (denomStep b * denomStep (φ (1/2)*a))

lemma constStep {A : Type*} [CommRing A] (φ : ℚ →+* A)
    {P : Poly (Polynomial ℚ)} (hP : MvPolynomial.constantCoeff P = 1) (a b : A) :
    constantCoeff (step φ P a b) = 1 := by
  simp [step, numStep_constant φ hP, const_invOne]

lemma map_step {A B : Type*} [CommRing A] [CommRing B] (φ : ℚ →+* A)
    (ψ : A →+* B) (P : Poly (Polynomial ℚ)) (a b : A) :
    MvPowerSeries.map ψ (step φ P a b) = step (ψ.comp φ) P (ψ a) (ψ b) := by
  rw [step, map_mul, map_numStep, map_invOne (hF := by simp [denomStep_constant])]
  simp [step, map_mul, map_denomStep]

abbrev Vars := MvPolynomial (Fin 2) ℚ

noncomputable def universalStep (P : Poly (Polynomial ℚ)) : Series Vars :=
  step MvPolynomial.C P (MvPolynomial.X 0) (MvPolynomial.X 1)

lemma step_from_universal {A : Type*} [CommRing A] (φ : ℚ →+* A)
    (P : Poly (Polynomial ℚ)) (a b : A) :
    MvPowerSeries.map (MvPolynomial.eval₂Hom φ ![a,b]) (universalStep P) = step φ P a b := by
  have he : (MvPolynomial.eval₂Hom φ ![a,b]).comp MvPolynomial.C = φ := by ext; simp
  rw [universalStep, map_step, he]
  simp

lemma step_at_zero {P : Poly (Polynomial ℚ)}
    (hP : MvPolynomial.map (Polynomial.evalRingHom 0) P = 1) :
    step (RingHom.id ℚ) P 0 0 = 1 := by
  simp [step, numStep_zero _ hP, denomStep_zero, invOne_one]

lemma small_sum {α : Type*} (s : Finset α) (g : α → RF) (h : ∀ i ∈ s, Small (g i)) :
    Small (∑ i ∈ s,g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact small_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma small_eval_poly {α : Type*} (p : MvPolynomial α ℚ) (g : α → RF)
    (hp : MvPolynomial.constantCoeff p = 0) (hg : ∀ i, Small (g i)) :
    Small (MvPolynomial.eval₂Hom RatFunc.C g p) := by
  have hzero : 0 ∉ p.support := by
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq, hp]
    simp
  rw [p.as_sum, map_sum]
  refine small_sum _ _ fun m hm => ?_
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  apply small_const_mul
  have hm0 : m ≠ 0 := fun h => hzero (h ▸ hm)
  have hs : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
  rw [Finsupp.prod]
  have hpow (i : α) (hi : m i ≠ 0) : Small (g i ^ m i) := by
    generalize m i = n at hi ⊢
    induction n with
    | zero => contradiction
    | succ n ih =>
      cases n with
      | zero => simpa using hg i
      | succ n => rw [pow_succ]; exact small_mul (ih (Nat.succ_ne_zero n)) (hg i)
  classical
  have hprod (s : Finset α) (hn : s.Nonempty) (hsub : s ⊆ m.support) :
      Small (∏ i ∈ s,g i^m i) := by
    induction hn using Finset.Nonempty.cons_induction with
    | singleton i =>
      rw [Finset.prod_singleton]
      exact hpow i (Finsupp.mem_support_iff.mp (hsub (by simp)))
    | cons i s hi hn ih =>
      rw [Finset.prod_cons]
      exact small_mul (hpow i (Finsupp.mem_support_iff.mp (hsub (by simp))))
        (ih fun j hj => hsub (by simp [hj]))
  exact hprod _ hs (fun _ h => h)

lemma regular_eval_poly {α : Type*} (p : MvPolynomial α ℚ) (g : α → RF)
    (a : ℂ) (hg : ∀ i, Regular a (g i)) : Regular a (MvPolynomial.eval₂Hom RatFunc.C g p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval₂Hom_C] using regular_const a c
  | add p q hp hq => rw [map_add]; exact regular_add hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.eval₂Hom_X']; exact regular_mul hp (hg i)

noncomputable def firstRecip : RF := (RatFunc.X + RatFunc.C 1)⁻¹
noncomputable def secondRecip : RF := RatFunc.C (1/2)*halfDenom⁻¹

noncomputable def rationalStep (P : Poly (Polynomial ℚ)) : Series RF :=
  step RatFunc.C P firstRecip secondRecip

lemma rationalStep_small {P : Poly (Polynomial ℚ)}
    (hP : MvPolynomial.map (Polynomial.evalRingHom 0) P = 1) (i : Exp) :
    Small (coeff i (rationalStep P-1)) := by
  have he : MvPowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℚ) ![0,0])
      (universalStep P - 1) = 0 := by
    rw [map_sub, map_one, step_from_universal, step_at_zero hP, sub_self]
  have hh (m : Exp) : MvPolynomial.constantCoeff (coeff m (universalStep P - 1)) = 0 := by
    have hcoeff := congrArg (coeff m) he
    rw [coeff_map, map_zero] at hcoeff
    have heval : MvPolynomial.eval₂Hom (RingHom.id ℚ) (![0,0] : Fin 2 → ℚ) =
        MvPolynomial.constantCoeff := by
      apply MvPolynomial.ringHom_ext <;> intro p
      · simp
      · fin_cases p <;> simp
    rwa [heval] at hcoeff
  have hmap := step_from_universal RatFunc.C P firstRecip secondRecip
  have he : rationalStep P - 1 =
      MvPowerSeries.map (MvPolynomial.eval₂Hom RatFunc.C ![firstRecip,secondRecip])
        (universalStep P - 1) := by
    rw [map_sub, map_one, hmap, rationalStep]
  rw [he, coeff_map]
  apply small_eval_poly _ _ (hh i)
  intro j
  fin_cases j
  · exact small_inv_linear 1
  · exact small_const_mul _ (small_inv_linear (1/2))

lemma rationalStep_regular {P : Poly (Polynomial ℚ)}
    (a : ℂ) (ha : a ≠ -1) (hb : a ≠ -(1/2)) (i : Exp) :
    Regular a (coeff i (rationalStep P-1)) := by
  have hmap := step_from_universal RatFunc.C P firstRecip secondRecip
  have he : rationalStep P - 1 =
      MvPowerSeries.map (MvPolynomial.eval₂Hom RatFunc.C ![firstRecip,secondRecip])
        (universalStep P - 1) := by
    rw [map_sub, map_one, hmap, rationalStep]
  rw [he, coeff_map]
  apply regular_eval_poly
  intro j
  fin_cases j
  · apply regular_inv_linear
    simpa using ha
  · change Regular a (RatFunc.C (1/2) * (RatFunc.X+RatFunc.C (1/2))⁻¹)
    exact regular_mul (regular_const a _) (regular_inv_linear (by simpa using hb))

lemma rationalStep_cancel_singular (P : Poly (Polynomial ℚ)) :
    rationalStep P * singular = step RatFunc.C P firstRecip 0 := by
  rw [rationalStep, singular, step, step, invOne_mul (denomStep_constant _) (denomStep_constant _),
    denomStep_zero, one_mul]
  have hcancel := mul_invOne (F := denomStep secondRecip) (denomStep_constant _)
  have he : denomStep (RatFunc.C (1/2)*halfDenom⁻¹) = denomStep secondRecip := rfl
  rw [he]
  calc
    _ = (numStep RatFunc.C P firstRecip * invOne (denomStep (RatFunc.C (1/2)*firstRecip))) *
        (denomStep secondRecip * invOne (denomStep secondRecip)) := by ring
    _ = _ := by rw [hcancel, mul_one]

lemma rationalStep_regular_singular (P : Poly (Polynomial ℚ)) (i : Exp) :
    Regular (-(1/2)) (coeff i (rationalStep P*singular)) := by
  rw [rationalStep_cancel_singular, ← step_from_universal, coeff_map]
  apply regular_eval_poly
  intro j
  fin_cases j
  · exact regular_inv_linear (by norm_num : (-(1/2) : ℂ) ≠ -((1 : ℚ) : ℂ))
  · exact (regularRing _).zero_mem

end Steps

section Coordinates

open MvPowerSeries

noncomputable def elementaryPoly {A : Type*} [CommRing A] (n : ℕ) : Poly A :=
  MvPolynomial.esymm (Fin 5) A n

lemma elementary_homogeneous {A : Type*} [CommRing A] (k : ℕ) :
    (elementaryPoly (A := A) k).IsHomogeneous k := by
  unfold elementaryPoly MvPolynomial.esymm
  apply MvPolynomial.IsHomogeneous.sum
  intro S hS
  rw [← (Finset.mem_powersetCard.mp hS).2]
  simpa using MvPolynomial.IsHomogeneous.prod S (MvPolynomial.X (R := A)) (fun _ => 1)
    (fun i _ => MvPolynomial.isHomogeneous_X A i)

noncomputable def elementaryHom (A : Type*) [CommRing A] : Poly A →ₐ[A] Poly A :=
  (MvPolynomial.symmetricSubalgebra (Fin 5) A).val.comp (MvPolynomial.esymmAlgHom (Fin 5) A 5)

lemma elementaryHom_X (A : Type*) [CommRing A] (i : Fin 5) :
    elementaryHom A (MvPolynomial.X i) = elementaryPoly (i.val+1) := by
  simp [elementaryHom, MvPolynomial.esymmAlgHom_apply, elementaryPoly]

lemma elementaryHom_inj (A : Type*) [CommRing A] :
    Function.Injective (elementaryHom A) :=
  Subtype.val_injective.comp (MvPolynomial.esymmAlgHom_injective A (by simp))

lemma map_elementaryHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (p : Poly A) :
    MvPolynomial.map φ (elementaryHom A p) = elementaryHom B (MvPolynomial.map φ p) := by
  have h : (MvPolynomial.map φ).comp (elementaryHom A).toRingHom =
      (elementaryHom B).toRingHom.comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPolynomial.algebraMap_eq]
    · intro i
      simp [elementaryHom_X, elementaryPoly, MvPolynomial.map_esymm]
  exact congrArg (fun f : Poly A →+* Poly B => f p) h

lemma esymmSeries_constant {A : Type*} [CommRing A] (i : Fin 5) :
    constantCoeff ((elementaryPoly (i.val+1) : Poly A) : Series A) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe]
  apply (elementary_homogeneous _).coeff_eq_zero
  simp

noncomputable def elementarySubst (A : Type*) [CommRing A] : Series A →ₐ[A] Series A :=
  substAlgHom (hasSubst_of_constantCoeff_zero esymmSeries_constant)

lemma elementarySubst_poly {A : Type*} [CommRing A] (p : Poly A) :
    elementarySubst A (p : Series A) = (elementaryHom A p : Poly A) := by
  have h : (elementarySubst A).comp (MvPolynomial.coeToMvPowerSeries.algHom (σ := Fin 5) (R := A) A) =
      (MvPolynomial.coeToMvPowerSeries.algHom (σ := Fin 5) (R := A) A).comp (elementaryHom A) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.coeToMvPowerSeries.algHom_apply,
      Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply, MvPolynomial.coe_X,
      elementaryHom_X]
    exact substAlgHom_X (hasSubst_of_constantCoeff_zero esymmSeries_constant) i
  exact congrArg (fun f : Poly A →ₐ[A] Series A => f p) h

lemma elementarySubst_const {A : Type*} [CommRing A] (F : Series A) :
    constantCoeff (elementarySubst A F) = constantCoeff F := by
  unfold elementarySubst
  rw [substAlgHom_apply, constantCoeff_subst (hasSubst_of_constantCoeff_zero esymmSeries_constant)]
  rw [finsum_eq_single _ (0 : Exp)]
  · simp [coeff_zero_eq_constantCoeff]
  · intro d hd
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hd
    rw [map_finsuppProd]
    apply smul_eq_zero_of_right
    apply Finset.prod_eq_zero hi
    change constantCoeff (((elementaryPoly (i.val+1) : Poly A) : Series A)^(d i)) = 0
    rw [map_pow, esymmSeries_constant, zero_pow (Finsupp.mem_support_iff.mp hi)]

lemma elementarySubst_invOne {A : Type*} [CommRing A] {F : Series A}
    (h : constantCoeff F = 1) :
    elementarySubst A (invOne F) = invOne (elementarySubst A F) := by
  refine image_invOne (elementarySubst A).toRingHom h ?_
  change constantCoeff (elementarySubst A F) = 1
  rw [elementarySubst_const, h]

lemma elementarySubst_C {A : Type*} [CommRing A] (a : A) :
    elementarySubst A (C a) = C a :=
  (elementarySubst A).commutes a

noncomputable def pairSet : Finset (Finset (Fin 5)) := Finset.univ.powersetCard 2

noncomputable def pairSlope {A : Type*} [CommRing A] (h : A) (S : Finset (Fin 5)) : Poly A :=
  MvPolynomial.C h * (∑ i : Fin 5, MvPolynomial.X i) -
    ∑ i ∈ S, MvPolynomial.X i

noncomputable def numeratorPoly : Poly (Polynomial ℚ) :=
  ∏ S ∈ pairSet, (1 + MvPolynomial.C Polynomial.X * pairSlope (Polynomial.C (1/2)) S)

lemma rename_pairSlope {A : Type*} [CommRing A] (h : A) (e : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) :
    MvPolynomial.rename e (pairSlope h S) = pairSlope h (S.map e.toEmbedding) := by
  simp only [pairSlope, map_sub, map_mul, MvPolynomial.rename_C, map_sum, MvPolynomial.rename_X,
    Finset.sum_map, Equiv.toEmbedding_apply]
  rw [Equiv.sum_comp e (fun i => MvPolynomial.X (R := A) i)]

lemma numeratorPoly_symm : numeratorPoly.IsSymmetric := by
  intro e
  simp only [numeratorPoly, map_prod, map_add, map_one, map_mul, MvPolynomial.rename_C, rename_pairSlope]
  have hp : pairSet.map (Finset.mapEmbedding e.toEmbedding).toEmbedding = pairSet := by
    unfold pairSet
    rw [← Finset.powersetCard_map, Finset.map_univ_equiv]
  conv_rhs => rw [← hp, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro S hS
  rfl

noncomputable def inElementary : Poly (Polynomial ℚ) :=
  (MvPolynomial.esymmAlgEquiv (Fin 5) (Polynomial ℚ) (Fintype.card_fin 5)).symm
    ⟨numeratorPoly, numeratorPoly_symm⟩

lemma elementary_inElementary : elementaryHom (Polynomial ℚ) inElementary = numeratorPoly := by
  exact congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin 5) (Polynomial ℚ)
    (Fintype.card_fin 5)).apply_symm_apply ⟨numeratorPoly, numeratorPoly_symm⟩)

lemma inElementary_const : MvPolynomial.constantCoeff inElementary = 1 := by
  have hn : MvPolynomial.constantCoeff numeratorPoly = 1 := by
    simp [numeratorPoly, pairSlope]
  have he := congrArg (fun p : Series (Polynomial ℚ) => constantCoeff p)
    (elementarySubst_poly inElementary)
  rw [elementarySubst_const, elementary_inElementary] at he
  exact he.trans hn

lemma inElementary_zero : MvPolynomial.map (Polynomial.evalRingHom 0) inElementary = 1 := by
  apply elementaryHom_inj ℚ
  rw [← map_elementaryHom, elementary_inElementary, map_one]
  simp [numeratorPoly, pairSlope]

end Coordinates

section TimeSequence

open Filter MvPowerSeries

noncomputable def germOfMaps {A : Type*} [CommRing A] (W : ℕ → A →+* ℚ) : A →+* SQ where
  toFun a := Germ.ofFun fun n => W n a
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun n => map_zero (W n))
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun n => map_one (W n))
  map_add' a b := Germ.coe_eq.mpr (Eventually.of_forall fun n => map_add (W n) a b)
  map_mul' a b := Germ.coe_eq.mpr (Eventually.of_forall fun n => map_mul (W n) a b)

noncomputable def seriesOfSequence (G : ℕ → Series ℚ) : Series SQ :=
  fun i => Germ.ofFun (fun n => coeff i (G n))

lemma seriesOfSequence_coeff (G : ℕ → Series ℚ) (i : Exp) :
    coeff i (seriesOfSequence G) = Germ.ofFun (fun n => coeff i (G n)) := rfl

lemma sequence_mul (F G : ℕ → Series ℚ) :
    seriesOfSequence (fun n => F n * G n) = seriesOfSequence F * seriesOfSequence G := by
  ext i
  rw [seriesOfSequence_coeff, coeff_mul]
  simp only [seriesOfSequence_coeff]
  let φ := Germ.coeRingHom (R := ℚ) (atTop : Filter ℕ)
  have he := map_sum φ (fun j : Exp × Exp => fun n => coeff j.1 (F n)*coeff j.2 (G n))
    (Finset.HasAntidiagonal.antidiagonal i)
  apply Eq.trans _ he
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun n => by simpa only [Finset.sum_apply] using coeff_mul i (F n) (G n)

lemma sequence_advance (G : ℕ → Series ℚ) :
    MvPowerSeries.map advance (seriesOfSequence G) = seriesOfSequence (fun n => G (n+1)) := by
  ext i
  rfl

lemma sequence_map {A : Type*} [CommRing A] (W : ℕ → A →+* ℚ) (G : Series A) :
    seriesOfSequence (fun n => MvPowerSeries.map (W n) G) =
      MvPowerSeries.map (germOfMaps W) G := by
  ext i
  rfl

noncomputable def firstAt (n : ℕ) : ℚ := ((n : ℚ)+1)⁻¹
noncomputable def secondAt (n : ℕ) : ℚ := (2*(n : ℚ)+1)⁻¹

lemma firstRecip_at (n : ℕ) : atNat n firstRecip = firstAt n := by
  have he : firstRecip =
      algebraMap (Polynomial ℚ) RF 1 /
        algebraMap (Polynomial ℚ) RF (Polynomial.X+Polynomial.C 1) := by
    simp [firstRecip, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [he, eval_fraction (by simp; positivity)]
  simp [firstAt, one_div]

lemma secondRecip_at (n : ℕ) : atNat n secondRecip = secondAt n := by
  have he : secondRecip =
      algebraMap (Polynomial ℚ) RF (Polynomial.C (1/2)) /
        algebraMap (Polynomial ℚ) RF (Polynomial.X+Polynomial.C (1/2)) := by
    rw [secondRecip, halfDenom_poly, RatFunc.algebraMap_C]
    exact (div_eq_mul_inv _ _).symm
  rw [he, eval_fraction (by simp; positivity)]
  simp only [secondAt, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
  field_simp
  <;> ring

lemma time_step_sequence (P : Poly (Polynomial ℚ)) :
    MvPowerSeries.map timeEval (rationalStep P) =
      seriesOfSequence (fun n => step (RingHom.id ℚ) P (firstAt n) (secondAt n)) := by
  let φ : Vars →+* RF := MvPolynomial.eval₂Hom RatFunc.C ![firstRecip,secondRecip]
  let Ψ (n : ℕ) : Vars →+* ℚ := MvPolynomial.eval₂Hom (RingHom.id ℚ) ![firstAt n,secondAt n]
  have hφ : timeEval.comp φ = germOfMaps Ψ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun n => by
        simp only [φ, Ψ, MvPolynomial.eval₂Hom_C, RatFunc.eval_C, RingHom.id_apply]
    · intro i
      fin_cases i <;> apply Germ.coe_eq.mpr
      · exact Eventually.of_forall fun n => by simpa [φ, Ψ] using firstRecip_at n
      · exact Eventually.of_forall fun n => by simpa [φ, Ψ] using secondRecip_at n
  change MvPowerSeries.map timeEval (step RatFunc.C P firstRecip secondRecip) = _
  rw [← step_from_universal (φ := RatFunc.C), ← RingHom.comp_apply, ← MvPowerSeries.map_comp, hφ]
  rw [← sequence_map]
  congr 1
  funext n
  exact step_from_universal (RingHom.id ℚ) P (firstAt n) (secondAt n)

noncomputable def evolution (P : Poly (Polynomial ℚ)) (n : ℕ) : Series ℚ :=
  ∏ k ∈ Finset.range n, step (RingHom.id ℚ) P (firstAt k) (secondAt k)

lemma evolution_succ (P : Poly (Polynomial ℚ)) (n : ℕ) :
    evolution P (n+1) = step (RingHom.id ℚ) P (firstAt n) (secondAt n) * evolution P n := by
  rw [evolution, Finset.prod_range_succ, mul_comm]
  rfl

lemma evolution_constant {P : Poly (Polynomial ℚ)} (hP : MvPolynomial.constantCoeff P = 1)
    (n : ℕ) : constantCoeff (evolution P n) = 1 := by
  rw [evolution, map_prod]
  simp [constStep _ hP]

lemma evolution_relation {P : Poly (Polynomial ℚ)}
    (hP₀ : MvPolynomial.constantCoeff P = 1)
    (hP₁ : MvPolynomial.map (Polynomial.evalRingHom 0) P = 1)
    {v : Exp →₀ RF} (hv : Relation (seriesOfSequence (evolution P)) v) : v = 0 := by
  apply no_relation (T := rationalStep P) (G := seriesOfSequence (evolution P)) _ _ _
    (rationalStep_small hP₁) (rationalStep_regular) (rationalStep_regular_singular _) hv
  · rw [sequence_advance, time_step_sequence, ← sequence_mul]
    congr 1
    funext n
    exact evolution_succ P n
  · apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun n => evolution_constant hP₀ n
  · exact constStep _ hP₀ _ _

end TimeSequence

section OriginalSummand

open MvPowerSeries
open OMA.S_arxiv_2602_08721

lemma elementary_same (k : ℕ) : ((elementaryPoly k : Poly ℚ) : Series ℚ) = elementary k := by
  change (MvPolynomial.coeToMvPowerSeries.ringHom :
    Poly ℚ →+* Series ℚ) (elementaryPoly k) = elementary k
  simp only [elementaryPoly, MvPolynomial.esymm, elementary, map_sum, map_prod,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

lemma elementarySubst_X (i : Fin 5) :
    elementarySubst ℚ (X i) = elementary (i.val+1) := by
  rw [← elementary_same]
  exact substAlgHom_X (hasSubst_of_constantCoeff_zero esymmSeries_constant) i

lemma pairSet_image : pairSet = pairs.image (fun ij : Fin 5 × Fin 5 => {ij.1,ij.2}) := by decide

lemma pairs_image_inj : Set.InjOn (fun ij : Fin 5 × Fin 5 => ({ij.1,ij.2} : Finset (Fin 5)))
    (pairs : Set (Fin 5 × Fin 5)) := by
  intro i hi j hj h
  have hfinite : ∀ i j : Fin 5 × Fin 5, i ∈ pairs → j ∈ pairs →
      ({i.1,i.2} : Finset (Fin 5)) = {j.1,j.2} → i = j := by decide
  exact hfinite i j hi hj h

noncomputable def origSlope (ij : Fin 5 × Fin 5) : Series ℚ :=
  C (1/2 : ℚ)*elementary 1-X ij.1-X ij.2

lemma numStep_subst (z : ℚ) :
    elementarySubst ℚ (numStep (RingHom.id ℚ) inElementary z) =
      ∏ ij ∈ pairs, (1+C z*origSlope ij) := by
  rw [numStep, elementarySubst_poly, ← map_elementaryHom, elementary_inElementary]
  change (MvPolynomial.coeToMvPowerSeries.ringHom : Poly ℚ →+* Series ℚ)
    (MvPolynomial.map (Polynomial.eval₂RingHom (RingHom.id ℚ) z) numeratorPoly) = _
  simp only [numeratorPoly, pairSlope, map_prod, map_add, map_one, map_mul, map_sub, map_sum,
    MvPolynomial.map_C, MvPolynomial.map_X, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.id_apply,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]
  rw [pairSet_image, Finset.prod_image pairs_image_inj]
  refine Finset.prod_congr rfl fun ij hij => ?_
  have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.mp hij).2
  have h1 : (∑ i : Fin 5, X (R := ℚ) i) = elementary 1 := by
    rw [elementary, Finset.powersetCard_one, Finset.sum_map]
    simp
  have hm : ij.1 ∉ ({ij.2} : Finset (Fin 5)) := by simp [hne]
  simp only [h1, origSlope, Finset.sum_insert hm, Finset.sum_singleton]
  ring

lemma denomStep_subst (z : ℚ) :
    elementarySubst ℚ (denomStep z) = ∏ i : Fin 5, (1+C z*X i) := by
  classical
  rw [denomStep, map_add, map_one, map_sum]
  simp only [map_mul, elementarySubst_C, elementarySubst_X]
  simp_rw [add_comm (1 : Series ℚ)]
  rw [Finset.prod_add_one, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin,
    Finset.sum_range_succ']
  simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, add_comm _ 1]
  congr 1
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [dif_pos (Finset.mem_range.mp hk), elementary]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2, ← map_pow]

noncomputable def numNorm (n : ℕ) : Series ℚ :=
  ∏ j ∈ Finset.range n, numStep (RingHom.id ℚ) inElementary (firstAt j)

noncomputable def denNorm (n : ℕ) : Series ℚ :=
  ∏ j ∈ Finset.range n, denomStep (firstAt j)

lemma denNorm_const (n : ℕ) : constantCoeff (denNorm n) = 1 := by
  simp [denNorm, denomStep_constant]

lemma evolution_norm (n : ℕ) :
    evolution inElementary n = numNorm n * invOne (denNorm (2*n)) := by
  induction n with
  | zero => simp [evolution, numNorm, denNorm, invOne_one]
  | succ n ih =>
    rw [evolution_succ, ih, step]
    have hnum : numNorm (n+1) =
        numNorm n * numStep (RingHom.id ℚ) inElementary (firstAt n) := by
      rw [numNorm, Finset.prod_range_succ]
      rfl
    have hden : denNorm (2*(n+1)) =
        (denNorm (2*n)*denomStep (secondAt n))*denomStep ((1/2:ℚ)*firstAt n) := by
      rw [show 2*(n+1) = (2*n+1)+1 by omega, denNorm, Finset.prod_range_succ, Finset.prod_range_succ]
      have h₁ : firstAt (2*n) = secondAt n := by simp [firstAt, secondAt]
      have h₂ : firstAt (2*n+1) = (1/2:ℚ)*firstAt n := by
        simp only [firstAt, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp
        <;> ring
      rw [h₁, h₂]
      rfl
    rw [hnum, hden]
    have hleft := invOne_mul (denomStep_constant (secondAt n))
      (denomStep_constant ((RingHom.id ℚ) (1/2)*firstAt n))
    have hmid := invOne_mul (denNorm_const (2*n)) (denomStep_constant (secondAt n))
    have hright := invOne_mul (F := denNorm (2*n)*denomStep (secondAt n))
      (by rw [map_mul, denNorm_const, denomStep_constant, mul_one])
      (denomStep_constant ((1/2:ℚ)*firstAt n))
    rw [hleft, hright, hmid]
    simp only [RingHom.id_apply]
    ring

lemma rising_norm (L : Series ℚ) (n : ℕ) :
    rising (1+L) n = C (n.factorial : ℚ) *
      ∏ j ∈ Finset.range n, (1+C (firstAt j)*L) := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    have hstep : rising (1+L) (n+1) =
        rising (1+L) n*(C ((n:ℚ)+1)+L) := by
      unfold rising
      rw [ascPochhammer_succ_right, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_X,
        Polynomial.eval₂_natCast, map_add, map_one]
      simp [map_natCast, add_comm, add_left_comm, add_assoc]
    have hfac : (C (((n+1) : ℕ).factorial : ℚ) : Series ℚ) =
        C (n.factorial : ℚ)*C ((n:ℚ)+1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, map_mul, mul_comm]
    have hratio : C ((n:ℚ)+1)+L = C ((n:ℚ)+1)*(1+C (firstAt n)*L) := by
      have hh : C ((n:ℚ)+1)*C (firstAt n) = (1 : Series ℚ) := by
        rw [← map_mul, firstAt, mul_inv_cancel₀ (by positivity), map_one]
      rw [mul_add, mul_one, ← mul_assoc, hh, one_mul]
    rw [hstep, ih, hfac, hratio, Finset.prod_range_succ]
    ring

lemma numerator_norm (n : ℕ) :
    (∏ ij ∈ pairs, rising (1+origSlope ij) n) =
      C ((n.factorial : ℚ)^pairs.card) * elementarySubst ℚ (numNorm n) := by
  simp only [rising_norm, Finset.prod_mul_distrib, Finset.prod_const, ← map_pow,
    numNorm, map_prod, numStep_subst]
  rw [Finset.prod_comm]

lemma denominator_norm (n : ℕ) :
    (∏ i : Fin 5, rising (1+X i) n) =
      C ((n.factorial : ℚ)^5) * elementarySubst ℚ (denNorm n) := by
  simp only [rising_norm, Finset.prod_mul_distrib, Finset.prod_const, ← map_pow,
    Finset.card_univ, Fintype.card_fin, denNorm, map_prod, denomStep_subst]
  rw [Finset.prod_comm]

lemma inv_scaled {c : ℚ} (hc : c ≠ 0) {F : Series ℚ} (hF : constantCoeff F = 1) :
    (C c*F)⁻¹ = C c⁻¹*invOne F := by
  have h₁ : (C c*F)*(C c*F)⁻¹ = 1 := by
    apply MvPowerSeries.mul_inv_cancel
    rw [map_mul, constantCoeff_C, hF, mul_one]
    exact hc
  have h₂ : (C c*F)*(C c⁻¹*invOne F) = 1 := by
    rw [mul_mul_mul_comm, mul_invOne hF, mul_one, ← map_mul, mul_inv_cancel₀ hc, map_one]
  exact invOne_unique h₁ h₂

noncomputable def paramFactor {A : Type*} [CommRing A] (φ : ℚ →+* A) (t : A) : Series A :=
  (polynomialTerms.map fun (c,p) =>
    C (φ c) * C t^(p 5) * ∏ i : Fin 5, X i^(p i.castSucc)).sum

lemma map_paramFactor {A B : Type*} [CommRing A] [CommRing B] (φ : ℚ →+* A)
    (ψ : A →+* B) (t : A) :
    MvPowerSeries.map ψ (paramFactor φ t) = paramFactor (ψ.comp φ) (ψ t) := by
  simp [paramFactor, map_list_sum, List.map_map, Function.comp_def]

lemma paramFactor_subst (n : ℕ) : elementarySubst ℚ (paramFactor (RingHom.id ℚ) n) =
    factorPolynomial n := by
  rw [paramFactor, factorPolynomial]
  simp only [map_list_sum, List.map_map, Function.comp_def, map_mul, map_pow, map_prod, RingHom.id_apply,
    elementarySubst_C, elementarySubst_X, map_natCast]

noncomputable def scaleFactor (n : ℕ) : ℚ :=
  (-1 : ℚ)^(n-1) * (((n-1).factorial : ℚ)^pairs.card) * ((2*n).factorial : ℚ)⁻¹^5

noncomputable def reduced (n : ℕ) : Series ℚ :=
  paramFactor (RingHom.id ℚ) n * numNorm (n-1) * invOne (denNorm (2*n))

lemma scaleFactor_ne (n : ℕ) : scaleFactor n ≠ 0 := by
  unfold scaleFactor
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero (n-1))))
    (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (2*n))))

lemma summand_reduced (n : ℕ) : summand n = C (scaleFactor n)*elementarySubst ℚ (reduced n) := by
  change (-1 : Series ℚ)^(n-1) * factorPolynomial n * (∏ ij ∈ pairs,
    rising (1+C (1/2 : ℚ)*elementary 1-X ij.1-X ij.2) (n-1)) *
    (∏ i : Fin 5, rising (1+X i) (2*n))⁻¹ = _
  have hf (ij : Fin 5 × Fin 5) :
      1+C (1/2 : ℚ)*elementary 1-X ij.1-X ij.2 = 1+origSlope ij := by unfold origSlope; ring
  simp only [hf, numerator_norm, denominator_norm]
  rw [inv_scaled (by positivity) (by rw [elementarySubst_const, denNorm_const]),
    reduced, map_mul, map_mul, paramFactor_subst, elementarySubst_invOne (denNorm_const _)]
  simp only [scaleFactor, map_mul, map_pow, map_neg, map_one, inv_pow]
  ring

noncomputable def gauge {A : Type*} [CommRing A] (φ : ℚ →+* A) (t u : A) : Series A :=
  paramFactor φ t * invOne (numStep φ inElementary u)

lemma map_gauge {A B : Type*} [CommRing A] [CommRing B] (φ : ℚ →+* A) (ψ : A →+* B)
    (t u : A) : MvPowerSeries.map ψ (gauge φ t u) = gauge (ψ.comp φ) (ψ t) (ψ u) := by
  rw [gauge, map_mul, map_paramFactor,
    map_invOne (hF := numStep_constant φ inElementary_const _), map_numStep, gauge]

lemma reduced_evolution {n : ℕ} (hn : 0 < n) :
    reduced n = gauge (RingHom.id ℚ) n (n : ℚ)⁻¹ * evolution inElementary n := by
  rw [reduced, gauge, evolution_norm]
  have he : numNorm n = numNorm (n-1)*numStep (RingHom.id ℚ) inElementary (n:ℚ)⁻¹ := by
    conv_lhs => rw [show n = (n-1)+1 by omega, numNorm, Finset.prod_range_succ]
    have ht : firstAt (n-1) = (n : ℚ)⁻¹ := by
      simp [firstAt, Nat.cast_sub (by omega : 1 ≤ n)]
    rw [ht]
    rfl
  rw [he]
  have hh := mul_invOne (F := numStep (RingHom.id ℚ) inElementary (n:ℚ)⁻¹)
    (numStep_constant _ inElementary_const _)
  conv_lhs => rw [← mul_one (paramFactor (RingHom.id ℚ) n * numNorm (n-1) *
    invOne (denNorm (2*n))), ← hh]
  ring

end OriginalSummand

section Independence

open MvPowerSeries Filter
open OMA.S_arxiv_2602_08721

noncomputable def rationalGauge : Series RF := gauge RatFunc.C RatFunc.X RatFunc.X⁻¹

lemma inverse_time_eval (n : ℕ) (hn : 0 < n) :
    atNat n (RatFunc.X : RF)⁻¹ = (n : ℚ)⁻¹ := by
  have he : (RatFunc.X : RF)⁻¹ =
      algebraMap (Polynomial ℚ) RF 1 / algebraMap (Polynomial ℚ) RF Polynomial.X := by
    rw [map_one, RatFunc.algebraMap_X, one_div]
  rw [he, eval_fraction (by simpa using (show (n:ℚ) ≠ 0 by positivity))]
  simp [one_div]

lemma gauge_sequence :
    MvPowerSeries.map timeEval rationalGauge = seriesOfSequence (fun n =>
      gauge (RingHom.id ℚ) n (n : ℚ)⁻¹) := by
  let U : Series Vars := gauge MvPolynomial.C (MvPolynomial.X 0) (MvPolynomial.X 1)
  have hspec {A : Type} [CommRing A] (φ : ℚ →+* A) (a b : A) :
      MvPowerSeries.map (MvPolynomial.eval₂Hom φ ![a,b]) U = gauge φ a b := by
    have hf : (MvPolynomial.eval₂Hom φ ![a,b]).comp MvPolynomial.C = φ := by ext; simp
    dsimp only [U]
    rw [map_gauge, hf]
    simp
  let r : Vars →+* RF := MvPolynomial.eval₂Hom RatFunc.C ![RatFunc.X,RatFunc.X⁻¹]
  let q (n : ℕ) : Vars →+* ℚ := MvPolynomial.eval₂Hom (RingHom.id ℚ) ![n,(n : ℚ)⁻¹]
  have hmaps : timeEval.comp r = germOfMaps q := by
    apply MvPolynomial.ringHom_ext
    · intro c
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun n => by
        simp only [r, q, MvPolynomial.eval₂Hom_C, RatFunc.eval_C, RingHom.id_apply]
    · intro i
      fin_cases i
      · apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun n => by
          simpa [r,q] using RatFunc.eval_X (RingHom.id ℚ) (n:ℚ)
      · apply Germ.coe_eq.mpr
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        simpa [r,q] using inverse_time_eval n hn
  have he : MvPowerSeries.map r U = rationalGauge := hspec RatFunc.C RatFunc.X RatFunc.X⁻¹
  rw [← he, ← RingHom.comp_apply, ← MvPowerSeries.map_comp,
    hmaps, ← sequence_map]
  congr 1
  exact funext (fun n => hspec _ _ _)

set_option maxHeartbeats 3000000 in
lemma parameter_factor_constant {A : Type*} [CommRing A] (φ : ℚ →+* A) (t : A) :
    constantCoeff (paramFactor φ t) =
      φ 32*t^5 + φ (-160)*t^6 + φ 205*t^7 := by
  simp only [paramFactor, map_list_sum, List.map_map, Function.comp_def, map_mul, map_pow,
    map_prod, constantCoeff_C, constantCoeff_X]
  simp [polynomialTerms, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  <;> ring

lemma rationalGauge_constant_ne : constantCoeff rationalGauge ≠ 0 := by
  rw [rationalGauge, gauge, map_mul, const_invOne, mul_one, parameter_factor_constant]
  let p : Polynomial ℚ :=
    Polynomial.C 32*Polynomial.X^5 + Polynomial.C (-160)*Polynomial.X^6 + Polynomial.C 205*Polynomial.X^7
  have hp : p ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval (1 : ℚ)) h
    norm_num [p] at this
  change _ ≠ 0
  have hmap := RatFunc.algebraMap_ne_zero hp
  simpa only [p, map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hmap

lemma rowAct_constant (c : RF) (v : Exp →₀ RF) (i : Exp) :
    rowAct (C c) v i = c*v i := by
  calc
    _ = rowEval (RingHom.id RF) (monomial i 1) (rowAct (C c) v) :=
      (rowEval_monomial _ _ _).symm
    _ = rowEval (RingHom.id RF) (C c*monomial i 1) v := by
      rw [rowEval_rowAct, MvPowerSeries.map_id, RingHom.id_apply]
    _ = c*v i := by
      have he : C c*monomial i 1 = c • (monomial i 1 : Series RF) := by
        rw [Algebra.smul_def]
        rfl
      rw [he, ← powSeriesRow_apply, map_smul, smul_eq_mul, powSeriesRow_apply, rowEval_monomial]
      rfl

lemma rowAct_nonzero {F : Series RF} (hF : constantCoeff F ≠ 0) {v : Exp →₀ RF}
    (hv : v ≠ 0) : rowAct F v ≠ 0 := by
  classical
  let D := v.support.sup Finsupp.degree
  obtain ⟨i, hi, hd⟩ := Finset.exists_mem_eq_sup v.support (Finsupp.support_nonempty_iff.mpr hv) Finsupp.degree
  have hbound := row_bound v
  have hsub : constantCoeff (F-C (constantCoeff F)) = 0 := by
    rw [map_sub, constantCoeff_C, sub_self]
  have hz := rowAct_strict (F-C (constantCoeff F)) hsub v i (by
    intro j hj
    apply hbound
    simpa only [← hd] using hj)
  have hdecomp : F = C (constantCoeff F) + (F-C (constantCoeff F)) := by ring
  have hvalue : rowAct F v i = constantCoeff F*v i := by
    conv_lhs => rw [hdecomp, rowAct_add, Finsupp.add_apply, hz, add_zero, rowAct_constant]
  intro h
  have hzero : rowAct F v i = 0 := by rw [h, Finsupp.zero_apply]
  rw [hvalue] at hzero
  exact (mul_ne_zero hF (Finsupp.mem_support_iff.mp hi)) hzero

lemma sequence_relation_of_eventually_zero (G : ℕ → Series ℚ) (v : Exp →₀ ℚ)
    (h : ∀ᶠ n : ℕ in atTop, rowEval (RingHom.id ℚ) (G n) v = 0) :
    rowEval (timeEval.comp RatFunc.C) (seriesOfSequence G) v = 0 := by
  let φ := Germ.coeRingHom (R := ℚ) (atTop : Filter ℕ)
  have hm (c : ℚ) : timeEval (RatFunc.C c) = φ (fun _ => c) := by
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun n => RatFunc.eval_C (RingHom.id ℚ) (n : ℚ) (c := c)
  have hg (i : Exp) : coeff i (seriesOfSequence G) = φ (fun n => coeff i (G n)) := rfl
  simp only [rowEval_apply, Finsupp.sum, RingHom.comp_apply, hm, hg, ← map_mul, ← map_sum]
  apply Germ.coe_eq.mpr
  filter_upwards [h] with n hn
  simpa only [rowEval_apply, Finsupp.sum, RingHom.id_apply, Finset.sum_apply, Pi.mul_apply] using hn

lemma seriesOfSequence_eq_eventually {F G : ℕ → Series ℚ} (h : F =ᶠ[atTop] G) :
    seriesOfSequence F = seriesOfSequence G := by
  ext i
  exact Germ.coe_eq.mpr (h.fun_comp (coeff i))

lemma reduced_rows (v : Exp →₀ ℚ)
    (h : ∀ n, rowEval (RingHom.id ℚ) (reduced (n+1)) v = 0) : v = 0 := by
  let lifted := v.mapRange RatFunc.C (map_zero _)
  have hshift : MvPowerSeries.map timeEval rationalGauge * seriesOfSequence (evolution inElementary) =
      seriesOfSequence reduced := by
    rw [gauge_sequence, ← sequence_mul]
    apply seriesOfSequence_eq_eventually
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (reduced_evolution hn).symm
  have hk : Relation (seriesOfSequence (evolution inElementary)) (rowAct rationalGauge lifted) := by
    rw [Relation, rowEval_rowAct, hshift]
    change rowEval timeEval (seriesOfSequence reduced) (v.mapRange RatFunc.C (map_zero _)) = 0
    rw [rowEval_mapRange]
    apply sequence_relation_of_eventually_zero
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact h n
  have hw := evolution_relation inElementary_const inElementary_zero hk
  have hz : lifted = 0 := by
    by_contra hne
    exact rowAct_nonzero rationalGauge_constant_ne hne hw
  ext i
  apply RatFunc.C_injective
  simpa only [lifted, Finsupp.mapRange_apply, Finsupp.zero_apply, map_zero]
    using congrArg (fun w : Exp →₀ RF => w i) hz

noncomputable def corrected (n : ℕ) : Series ℚ := C (scaleFactor n)*reduced n

lemma corrected_subst (n : ℕ) : elementarySubst ℚ (corrected n) = summand n := by
  rw [corrected, map_mul, elementarySubst_C, summand_reduced]

lemma corrected_independent : LinearIndependent ℚ (fun i : Exp => fun n : ℕ =>
    coeff i (corrected (n+1))) := by
  rw [linearIndependent_iff]
  intro v hv
  apply reduced_rows
  intro n
  have hval := congrFun hv n
  change (v.sum fun i a => a • (fun k : ℕ => coeff i (corrected (k+1)))) n = 0 at hval
  have he : rowEval (RingHom.id ℚ) (corrected (n+1)) v = 0 := by
    simpa [rowEval_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hval
  have hs : corrected (n+1) = scaleFactor (n+1) • reduced (n+1) := by
    rw [Algebra.smul_def]
    rfl
  rw [hs, ← powSeriesRow_apply, map_smul, smul_eq_mul, powSeriesRow_apply] at he
  exact (mul_eq_zero.mp he).resolve_left (scaleFactor_ne _)

end Independence

section Dimension

open MvPowerSeries
open OMA.S_arxiv_2602_08721

def wt (i : Fin 5) : ℕ := i.val+1

noncomputable def wdeg : Exp →+ ℕ := Finsupp.weight wt

noncomputable def weightSet (d : ℕ) : Finset Exp :=
  (Finsupp.finite_of_nat_weight_eq wt (fun i => Nat.succ_ne_zero _) d).toFinset

noncomputable def degreeSet (d : ℕ) : Finset Exp :=
  (Finsupp.finite_of_degree_eq (σ := Fin 5) d).toFinset

lemma mem_weightSet {d : ℕ} {m : Exp} : m ∈ weightSet d ↔ wdeg m = d := by
  simp [weightSet, wdeg]

lemma mem_degreeSet {d : ℕ} {m : Exp} : m ∈ degreeSet d ↔ m.degree = d := by
  simp [degreeSet]

noncomputable def elementaryMonomial (m : Exp) : Poly ℚ :=
  m.prod (fun i k => elementaryPoly (wt i)^k)

lemma elementary_monomial (m : Exp) (a : ℚ) :
    elementaryHom ℚ (MvPolynomial.monomial m a) = MvPolynomial.C a * elementaryMonomial m := by
  change (MvPolynomial.esymmAlgHom (Fin 5) ℚ 5 (MvPolynomial.monomial m a)).val = _
  rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  rfl

lemma elementaryMonomial_homogeneous (m : Exp) :
    (elementaryMonomial m).IsHomogeneous (wdeg m) := by
  have h := MvPolynomial.IsHomogeneous.prod m.support
    (fun i => (elementaryPoly (wt i) : Poly ℚ)^(m i)) (fun i => wt i * m i)
    (fun i _ => (elementary_homogeneous (A := ℚ) (wt i)).pow (m i))
  have he : (∑ i ∈ m.support, wt i*m i) = wdeg m := by
    simp only [wdeg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
  rw [he] at h
  exact h

lemma elementaryMonomial_series (m : Exp) :
    ((elementaryMonomial m : Poly ℚ) : Series ℚ) =
      m.prod (fun i k => ((elementaryPoly (wt i) : Poly ℚ) : Series ℚ)^k) := by
  change (MvPolynomial.coeToMvPowerSeries.ringHom : Poly ℚ →+* Series ℚ)
    (m.prod (fun i k => elementaryPoly (wt i)^k)) = _
  simp only [Finsupp.prod, map_prod, map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply]

lemma coeff_elementarySubst (F : Series ℚ) (m : Exp) :
    coeff m (elementarySubst ℚ F) = ∑ i ∈ weightSet m.degree,
      coeff i F * MvPolynomial.coeff m (elementaryMonomial i) := by
  rw [elementarySubst, substAlgHom_apply,
    coeff_subst (hasSubst_of_constantCoeff_zero esymmSeries_constant)]
  have hs (i : Exp) : (i.prod fun j k => ((elementaryPoly (j.val+1) : Poly ℚ) : Series ℚ)^k) =
      (elementaryMonomial i : Series ℚ) := (elementaryMonomial_series i).symm
  simp_rw [hs, MvPolynomial.coeff_coe, smul_eq_mul]
  apply finsum_eq_finsetSum_of_support_subset
  intro i hi
  rw [Function.mem_support] at hi
  rw [Finset.mem_coe, mem_weightSet]
  by_contra hn
  exact hi (by rw [(elementaryMonomial_homogeneous i).coeff_eq_zero (Ne.symm hn), mul_zero])

noncomputable def weightPoly (d : ℕ) (F : Series ℚ) : Poly ℚ :=
  ∑ i ∈ weightSet d, MvPolynomial.monomial i (coeff i F)

noncomputable def degreePoly (d : ℕ) (F : Series ℚ) : Poly ℚ :=
  ∑ i ∈ degreeSet d, MvPolynomial.monomial i (coeff i F)

lemma coeff_sum_monomials (s : Finset Exp) (a : Exp → ℚ) (m : Exp) :
    MvPolynomial.coeff m (∑ i ∈ s, MvPolynomial.monomial i (a i) : Poly ℚ) =
      if m ∈ s then a m else 0 := by
  classical
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  simpa [eq_comm] using Finset.sum_ite_eq s m (fun i => a i)

lemma homogeneous_transform (d : ℕ) (F : Series ℚ) :
    elementaryHom ℚ (weightPoly d F) = degreePoly d (elementarySubst ℚ F) := by
  classical
  ext m
  rw [degreePoly, coeff_sum_monomials, weightPoly, map_sum, MvPolynomial.coeff_sum]
  simp_rw [elementary_monomial, MvPolynomial.coeff_C_mul]
  by_cases hd : m.degree = d
  · rw [if_pos (mem_degreeSet.mpr hd), coeff_elementarySubst, hd]
  · rw [if_neg (fun h => hd (mem_degreeSet.mp h))]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(elementaryMonomial_homogeneous i).coeff_eq_zero (by
      rwa [mem_weightSet.mp hi]), mul_zero]

noncomputable def coefficientDecode : Poly ℚ →ₗ[ℚ] Poly ℚ :=
  (elementaryHom ℚ).toLinearMap.leftInverse

lemma coefficientDecode_apply (p : Poly ℚ) : coefficientDecode (elementaryHom ℚ p) = p := by
  apply LinearMap.leftInverse_apply_of_inj
  exact LinearMap.ker_eq_bot.mpr (elementaryHom_inj ℚ)

noncomputable def seqCoeff (i : Exp) : ℕ → ℚ := fun n => coeff i (corrected (n+1))

noncomputable def origCoeff (i : Exp) : ℕ → ℚ := fun n => coeff i (summand (n+1))

noncomputable def weightedSpan (d : ℕ) : Submodule ℚ (ℕ → ℚ) :=
  Submodule.span ℚ (Set.range (fun i : weightSet d => seqCoeff i))

lemma origCoeff_eq (m : Exp) :
    origCoeff m = ∑ i ∈ weightSet m.degree,
      MvPolynomial.coeff m (elementaryMonomial i) • seqCoeff i := by
  funext n
  have h := coeff_elementarySubst (corrected (n+1)) m
  rw [corrected_subst] at h
  simpa only [origCoeff, seqCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    using h

lemma seqCoeff_eq {i : Exp} {d : ℕ} (hi : i ∈ weightSet d) :
    seqCoeff i = ∑ m ∈ degreeSet d,
      MvPolynomial.coeff i (coefficientDecode (MvPolynomial.monomial m 1)) • origCoeff m := by
  funext n
  have h := homogeneous_transform d (corrected (n+1))
  rw [corrected_subst] at h
  have he : weightPoly d (corrected (n+1)) = coefficientDecode (degreePoly d (summand (n+1))) := by
    rw [← h, coefficientDecode_apply]
  have hcoe := congrArg (MvPolynomial.coeff i) he
  have hmon (m : Exp) (a : ℚ) :
      MvPolynomial.monomial m a = a • (MvPolynomial.monomial m (1 : ℚ) : Poly ℚ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [weightPoly, coeff_sum_monomials, if_pos hi, degreePoly, map_sum,
    MvPolynomial.coeff_sum] at hcoe
  simp only [seqCoeff, origCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine hcoe.trans (Finset.sum_congr rfl fun m hm => ?_)
  rw [hmon m (coeff m (summand (n+1))), map_smul, MvPolynomial.coeff_smul,
    smul_eq_mul, mul_comm]

lemma span_equality (d : ℕ) : coefficientSpace d = weightedSpan d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨m,hm,rfl⟩
    change origCoeff m ∈ _
    rw [origCoeff_eq, hm]
    exact (weightedSpan d).sum_mem fun i hi =>
      (weightedSpan d).smul_mem _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro f ⟨i,rfl⟩
    change seqCoeff i ∈ _
    rw [seqCoeff_eq i.property]
    exact (coefficientSpace d).sum_mem fun m hm =>
      (coefficientSpace d).smul_mem _ (Submodule.subset_span ⟨m, mem_degreeSet.mp hm, rfl⟩)

lemma finrank_weightSet (d : ℕ) :
    Module.finrank ℚ (coefficientSpace d) = (weightSet d).card := by
  rw [span_equality, weightedSpan]
  have h : LinearIndependent ℚ (fun i : weightSet d => seqCoeff i) :=
    corrected_independent.comp _ Subtype.val_injective
  rw [finrank_span_eq_card h, Fintype.card_coe]

end Dimension

section Count

open MvPowerSeries
open OMA.S_arxiv_2602_08721

def allOnes : Series ℚ := fun _ => 1

lemma allOnes_coeff (m : Exp) : coeff m allOnes = 1 := rfl

noncomputable def variableProduct (S : Finset (Fin 5)) : Series ℚ :=
  ∏ i ∈ S, (1-X i)

lemma variableProduct_coeff (S : Finset (Fin 5)) (m : Exp) :
    coeff m (variableProduct S * allOnes) = if (∀ i ∈ S, m i = 0) then 1 else 0 := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty => simp [variableProduct, allOnes_coeff]
  | insert i S hi ih =>
    rw [variableProduct, Finset.prod_insert hi, mul_assoc, sub_mul, one_mul, map_sub]
    change coeff m (variableProduct S * allOnes) -
      coeff m (X i * (variableProduct S * allOnes)) = _
    rw [ih, X, coeff_monomial_mul]
    simp only [Finsupp.single_le_iff, one_mul, Finset.forall_mem_insert]
    by_cases hmi : m i = 0
    · simp [hmi]
    · have he : (∀ j ∈ S, ((m-Finsupp.single i (1 : ℕ)) : Exp) j = 0) ↔ (∀ j ∈ S, m j = 0) := by
        have hpt (j : Fin 5) (hj : j ∈ S) : ((m-Finsupp.single i (1 : ℕ)) : Exp) j = m j := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hj hi), tsub_zero]
        constructor <;> intro h j hj <;> simpa only [hpt j hj] using h j hj
      rw [if_pos (Nat.one_le_iff_ne_zero.mpr hmi), ih]
      simp only [he, hmi, false_and, if_false, sub_self]

lemma variableProduct_mul_ones : variableProduct Finset.univ * allOnes = 1 := by
  ext m
  rw [variableProduct_coeff, coeff_one]
  have he : (∀ i ∈ (Finset.univ : Finset (Fin 5)), m i = 0) ↔ m = 0 := by
    simp only [Finset.mem_univ, forall_const]
    constructor
    · intro h
      exact Finsupp.ext h
    · rintro rfl
      simp
  simp only [he]

noncomputable def weightVal (i : Fin 5) : PowerSeries ℚ := PowerSeries.X ^ wt i

lemma weightVal_const (i : Fin 5) :
    constantCoeff (weightVal i) = 0 := by
  change PowerSeries.constantCoeff (PowerSeries.X ^ wt i) = 0
  rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (show wt i ≠ 0 from Nat.succ_ne_zero _)]

noncomputable def weightSubst : Series ℚ →ₐ[ℚ] PowerSeries ℚ :=
  substAlgHom (hasSubst_of_constantCoeff_zero weightVal_const)

lemma weight_subst_variableProduct :
    weightSubst (variableProduct Finset.univ) =
      ∏ k ∈ Finset.Icc 1 5, (1-PowerSeries.X^k : PowerSeries ℚ) := by
  have hx (i : Fin 5) : weightSubst (X i) = weightVal i :=
    substAlgHom_X (hasSubst_of_constantCoeff_zero weightVal_const) i
  simp only [variableProduct, map_prod, map_sub, map_one, hx, weightVal]
  refine Finset.prod_bij (fun i _ => wt i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc]
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt i.isLt⟩
  · intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
    exact ⟨⟨k-1, by omega⟩, Finset.mem_univ _, by change k-1+1=k; omega⟩
  · intro i hi
    rfl

lemma weight_prod_monomial (m : Exp) :
    m.prod (fun i k => (weightVal i)^k) = PowerSeries.X ^ wdeg m := by
  simp only [Finsupp.prod, weightVal, ← pow_mul, Finset.prod_pow_eq_pow_sum, wdeg,
    Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _

lemma weightSubst_coeff (d : ℕ) :
    PowerSeries.coeff d (weightSubst allOnes) = ((weightSet d).card : ℚ) := by
  classical
  change coeff (Finsupp.single () d) (weightSubst allOnes) = _
  rw [weightSubst, substAlgHom_apply, coeff_subst (hasSubst_of_constantCoeff_zero weightVal_const)]
  simp only [allOnes_coeff, one_smul, weight_prod_monomial]
  have he (m : Exp) :
      coeff (Finsupp.single () d) ((PowerSeries.X : PowerSeries ℚ)^wdeg m) =
        if wdeg m = d then (1:ℚ) else 0 := by
    change PowerSeries.coeff d ((PowerSeries.X : PowerSeries ℚ)^wdeg m) = _
    rw [PowerSeries.coeff_X_pow]
    by_cases h : wdeg m = d
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  simp_rw [he]
  rw [finsum_eq_finsetSum_of_support_subset _ (s := weightSet d)]
  · simp only [← mem_weightSet, Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  · intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, mem_weightSet]
    exact of_not_not (fun h => hm (if_neg h))

lemma univariate_identity :
    weightSubst allOnes =
      (∏ k ∈ Finset.Icc 1 5, (1-PowerSeries.X^k : PowerSeries ℚ))⁻¹ := by
  let P := ∏ k ∈ Finset.Icc 1 5, (1-PowerSeries.X^k : PowerSeries ℚ)
  have hmul : P*weightSubst allOnes = 1 := by
    unfold P
    rw [← weight_subst_variableProduct]
    rw [← map_mul, variableProduct_mul_ones, map_one]
  have hconst : PowerSeries.constantCoeff P = 1 := by
    unfold P
    rw [map_prod]
    refine Finset.prod_eq_one fun i hi => ?_
    have hine : i ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hi).1
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hine, sub_zero]
  have hinv := PowerSeries.mul_inv_cancel P (by rw [hconst]; exact one_ne_zero)
  calc
    weightSubst allOnes = weightSubst allOnes*(P*P⁻¹) := by rw [hinv, mul_one]
    _ = (P*weightSubst allOnes)*P⁻¹ := by ring
    _ = _ := by rw [hmul, one_mul]

lemma wz_solution : dimensionSeries =
    (∏ k ∈ Finset.Icc 1 5, (1-PowerSeries.X^k : PowerSeries ℚ))⁻¹ := by
  rw [← univariate_identity]
  ext d
  rw [dimensionSeries, PowerSeries.coeff_mk, finrank_weightSet, weightSubst_coeff]

end Count

end OMA.X_arxiv_2602_08721

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_08721.main := by
  exact OMA.X_arxiv_2602_08721.wz_solution
