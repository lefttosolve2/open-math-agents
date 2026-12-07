import OMAStatements.S_mo_444172
import Mathlib

/-!
# Disproof of MathOverflow 444172: Adelic functions of moderate growth

We exhibit the unramified one-dimensional automorphic form `f : GL_2(𝔸_ℚ) → ℂ` given by the adelic
determinant norm `f(g) = |det g|_𝔸 = |det g_∞|_∞ · ∏_p |det g_p|_p`. It is left `GL_2(ℚ)`-invariant
by Artin's product formula, right `K`-invariant (hence right `K`-finite), smooth, and an
eigenfunction of the entire universal enveloping algebra `U(gl_2(ℂ))` via the trace character
(hence `Z(gl_2(ℂ))`-finite). It satisfies Definitions 1 and 3 with exponent `N = 2`, but fails
Definition 2 along diagonal finite-adelic matrices `diag(P_r⁻¹, 1)` where `P_r` is a product of `r`
distinct primes chosen sequentially by Bertrand's postulate so that `sup_v ‖g‖_v ≤ 2^r` while
`|f(g)| = P_r` grows super-exponentially in `r`.
-/

namespace OMA.Mo444172Proof

open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology
open NumberField IsDedekindDomain OMA.S_mo_444172

instance instFactPrimeEquiv (v : HeightOneSpectrum ℤ) :
    Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

noncomputable def pNorm (v : HeightOneSpectrum ℤ) (a : v.adicCompletion ℚ) : ℝ :=
  ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv v a‖

lemma pNorm_one (v : HeightOneSpectrum ℤ) : pNorm v 1 = 1 := by
  simp [pNorm]

lemma pNorm_mul (v : HeightOneSpectrum ℤ) (a b : v.adicCompletion ℚ) :
    pNorm v (a * b) = pNorm v a * pNorm v b := by
  simp [pNorm]

lemma pNorm_nonneg (v : HeightOneSpectrum ℤ) (a : v.adicCompletion ℚ) : 0 ≤ pNorm v a :=
  norm_nonneg _

lemma pNorm_add_le (v : HeightOneSpectrum ℤ) (a b : v.adicCompletion ℚ) :
    pNorm v (a + b) ≤ max (pNorm v a) (pNorm v b) := by
  simpa only [pNorm, map_add] using
    Padic.nonarchimedean
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v a)
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v b)

lemma pNorm_sub_le (v : HeightOneSpectrum ℤ) (a b : v.adicCompletion ℚ) :
    pNorm v (a - b) ≤ max (pNorm v a) (pNorm v b) := by
  rw [sub_eq_add_neg]
  have h := pNorm_add_le v a (-b)
  rwa [show pNorm v (-b) = pNorm v b by simp [pNorm, map_neg]] at h

lemma pNorm_le_one_of_mem_integers (v : HeightOneSpectrum ℤ) {a : v.adicCompletion ℚ}
    (ha : a ∈ v.adicCompletionIntegers ℚ) : pNorm v a ≤ 1 := by
  let z : ℤ_[Rat.HeightOneSpectrum.primesEquiv v] :=
    Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v ⟨a, ha⟩
  have hz : Rat.HeightOneSpectrum.adicCompletion.padicEquiv v a = (z : ℚ_[Rat.HeightOneSpectrum.primesEquiv v]) :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.coe_padicIntEquiv_apply v ⟨a, ha⟩).symm
  dsimp only [pNorm]; rw [hz]
  exact z.2

lemma pNorm_eq_one_of_unit_integers (v : HeightOneSpectrum ℤ) {a b : v.adicCompletion ℚ}
    (hab : a * b = 1) (ha : a ∈ v.adicCompletionIntegers ℚ)
    (hb : b ∈ v.adicCompletionIntegers ℚ) : pNorm v a = 1 := by
  have h1 : pNorm v a ≤ 1 := pNorm_le_one_of_mem_integers v ha
  have h2 : pNorm v b ≤ 1 := pNorm_le_one_of_mem_integers v hb
  have hmul : pNorm v a * pNorm v b = 1 := by rw [← pNorm_mul, hab, pNorm_one]
  have hpa : 0 ≤ pNorm v a := pNorm_nonneg v a
  nlinarith

lemma pNorm_pos_of_mul_eq_one (v : HeightOneSpectrum ℤ) {a b : v.adicCompletion ℚ}
    (hab : a * b = 1) : 0 < pNorm v a := by
  have hmul : pNorm v a * pNorm v b = 1 := by rw [← pNorm_mul, hab, pNorm_one]
  exact lt_of_le_of_ne (pNorm_nonneg v a) fun h0 => by rw [← h0, zero_mul] at hmul; norm_num at hmul

lemma finAdele_eventually_integers (a : FiniteAdeleQ) :
    {v : HeightOneSpectrum ℤ | a v ∉ v.adicCompletionIntegers ℚ}.Finite :=
  a.2

lemma finAdele_unit_mulSupport_finite (u : FiniteAdeleQˣ) :
    (Function.mulSupport fun v : HeightOneSpectrum ℤ => pNorm v (u.1 v)).Finite := by
  refine ((finAdele_eventually_integers u.1).union (finAdele_eventually_integers (u⁻¹).1)).subset ?_
  intro v hv
  simp only [Function.mem_mulSupport] at hv
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
  have hmul : u.1 v * (u⁻¹).1 v = 1 := by
    have := congrArg (fun a : FiniteAdeleQ => a v) u.val_inv
    exact this
  exact hv (pNorm_eq_one_of_unit_integers v hmul hnot.1 hnot.2)

/-- Finite-adelic idèle norm `∏_v |a_v|_v` for `a ∈ 𝔸_fˣ`. -/
noncomputable def finIdeleNorm (u : FiniteAdeleQˣ) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum ℤ, pNorm v (u.1 v)

lemma finIdeleNorm_pos (u : FiniteAdeleQˣ) : 0 < finIdeleNorm u := by
  rw [finIdeleNorm, finprod_eq_prod _ (finAdele_unit_mulSupport_finite u)]
  refine Finset.prod_pos fun v _ => ?_
  have hmul : u.1 v * (u⁻¹).1 v = 1 := congrArg (fun a : FiniteAdeleQ => a v) u.val_inv
  exact pNorm_pos_of_mul_eq_one v hmul

lemma finIdeleNorm_mul (u₁ u₂ : FiniteAdeleQˣ) :
    finIdeleNorm (u₁ * u₂) = finIdeleNorm u₁ * finIdeleNorm u₂ := by
  simp only [finIdeleNorm]
  have hfn : (fun v => pNorm v ((u₁ * u₂).1 v)) = fun v => pNorm v (u₁.1 v) * pNorm v (u₂.1 v) :=
    funext fun v => pNorm_mul v (u₁.1 v) (u₂.1 v)
  rw [hfn, finprod_mul_distrib (finAdele_unit_mulSupport_finite u₁)
    (finAdele_unit_mulSupport_finite u₂)]

lemma finIdeleNorm_one : finIdeleNorm 1 = 1 :=
  finprod_eq_one_of_forall_eq_one fun v => pNorm_one v

/-- Finite-adelic determinant norm `|det x|_f` for `x ∈ GL_2(𝔸_f)`. -/
noncomputable def finDetNorm (x : GL2 FiniteAdeleQ) : ℝ :=
  finIdeleNorm (Matrix.GeneralLinearGroup.det x)

lemma finDetNorm_pos (x : GL2 FiniteAdeleQ) : 0 < finDetNorm x := finIdeleNorm_pos _

lemma finDetNorm_mul (x₁ x₂ : GL2 FiniteAdeleQ) :
    finDetNorm (x₁ * x₂) = finDetNorm x₁ * finDetNorm x₂ := by
  simp only [finDetNorm, map_mul, finIdeleNorm_mul]

lemma finDetNorm_one : finDetNorm 1 = 1 := by
  simp only [finDetNorm, map_one, finIdeleNorm_one]

/-- Adelic determinant norm `|det g|_𝔸 = |det g_∞|_∞ · |det g_f|_f` on `GL_2(𝔸_ℚ)`. -/
noncomputable def adeleDetNorm (g : GL2 AdeleQ) : ℝ :=
  |(gl2AdeleEquiv g).1.1.det| * finDetNorm (gl2AdeleEquiv g).2

lemma adeleDetNorm_pos (g : GL2 AdeleQ) : 0 < adeleDetNorm g := by
  refine mul_pos (abs_pos.mpr ?_) (finDetNorm_pos _)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (gl2AdeleEquiv g).1.isUnit).ne_zero

lemma adeleDetNorm_mul (g₁ g₂ : GL2 AdeleQ) :
    adeleDetNorm (g₁ * g₂) = adeleDetNorm g₁ * adeleDetNorm g₂ := by
  simp only [adeleDetNorm, map_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul,
    Matrix.det_mul, abs_mul, finDetNorm_mul]
  ring

/-- The counterexample function `f(g) = (|det g|_𝔸 : ℂ)`. -/
noncomputable def fCounter (g : GL2 AdeleQ) : ℂ := (adeleDetNorm g : ℂ)

lemma norm_fCounter (g : GL2 AdeleQ) : ‖fCounter g‖ = adeleDetNorm g :=
  Complex.norm_of_nonneg (adeleDetNorm_pos g).le

lemma fCounter_mul (g₁ g₂ : GL2 AdeleQ) :
    fCounter (g₁ * g₂) = fCounter g₁ * fCounter g₂ := by
  simp [fCounter, adeleDetNorm_mul]

/-! ### Elementary Artin product formula on `ℚˣ` -/

lemma pNorm_rat (v : HeightOneSpectrum ℤ) (q : ℚ) :
    pNorm v (algebraMap ℚ (v.adicCompletion ℚ) q) =
      ‖(q : ℚ_[Rat.HeightOneSpectrum.primesEquiv v])‖ := by
  have hc : Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
      (algebraMap ℚ (v.adicCompletion ℚ) q) =
      (q : ℚ_[Rat.HeightOneSpectrum.primesEquiv v]) := by
    rw [eq_ratCast]; exact map_ratCast (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v) q
  exact congrArg Norm.norm hc

lemma pNorm_prime (v : HeightOneSpectrum ℤ) {p : ℕ} (hp : p.Prime) :
    pNorm v (algebraMap ℚ (v.adicCompletion ℚ) (p : ℚ)) =
      if (Rat.HeightOneSpectrum.primesEquiv v).1 = p then (p : ℝ)⁻¹ else 1 := by
  rw [pNorm_rat, Rat.cast_natCast]
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  by_cases hqp : q.1 = p
  · rw [if_pos hqp, ← hqp]; exact Padic.norm_p
  · rw [if_neg hqp]
    have hcop : Nat.Coprime q.1 p :=
      (q.2.coprime_iff_not_dvd).mpr fun hd =>
        hqp ((Nat.dvd_prime hp).mp hd |>.resolve_left q.2.ne_one)
    have hbez : ((q.1 : ℤ) : ℚ_[q]) * (Nat.gcdA q.1 p : ℚ_[q]) +
        ((p : ℤ) : ℚ_[q]) * (Nat.gcdB q.1 p : ℚ_[q]) = 1 := by
      have hz := Nat.gcd_eq_gcd_ab q.1 p
      rw [hcop.gcd_eq_one] at hz
      have hq' : (1 : ℚ_[q]) = (q.1 : ℚ_[q]) * (Nat.gcdA q.1 p : ℚ_[q]) +
          (p : ℚ_[q]) * (Nat.gcdB q.1 p : ℚ_[q]) := by exact_mod_cast hz
      simpa using hq'.symm
    have h1le : (1 : ℝ) ≤ max (‖(q.1 : ℚ_[q])‖ * ‖(Nat.gcdA q.1 p : ℚ_[q])‖)
        (‖(p : ℚ_[q])‖ * ‖(Nat.gcdB q.1 p : ℚ_[q])‖) := by
      have h := Padic.nonarchimedean
        (((q.1 : ℤ) : ℚ_[q]) * (Nat.gcdA q.1 p : ℚ_[q]))
        (((p : ℤ) : ℚ_[q]) * (Nat.gcdB q.1 p : ℚ_[q]))
      rw [hbez] at h; simpa [norm_mul] using h
    have hq_lt : ‖(q.1 : ℚ_[q])‖ * ‖(Nat.gcdA q.1 p : ℚ_[q])‖ < 1 := by
      rw [Padic.norm_p]
      have hinv : (q.1 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt)
      have ha : ‖(Nat.gcdA q.1 p : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one _
      have hqpos : (0 : ℝ) < (q.1 : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr q.2.pos)
      nlinarith
    have hpb : (1 : ℝ) ≤ ‖(p : ℚ_[q])‖ * ‖(Nat.gcdB q.1 p : ℚ_[q])‖ :=
      (le_max_iff.mp h1le).resolve_left (not_le.mpr hq_lt)
    have hb : ‖(Nat.gcdB q.1 p : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one _
    have hp_le : ‖(p : ℚ_[q])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p : ℤ)
    have hp_nn : 0 ≤ ‖(p : ℚ_[q])‖ := norm_nonneg _
    nlinarith

lemma finIdeleNorm_prime {p : ℕ} (hp : p.Prime) :
    finIdeleNorm (Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom
      (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))) = (p : ℝ)⁻¹ := by
  let pN : Nat.Primes := ⟨p, hp⟩
  let v₀ : HeightOneSpectrum ℤ := Rat.HeightOneSpectrum.primesEquiv.symm pN
  have hv₀ : Rat.HeightOneSpectrum.primesEquiv v₀ = pN :=
    Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply pN
  rw [finIdeleNorm, finprod_eq_single _ v₀]
  · change pNorm v₀ (algebraMap ℚ (v₀.adicCompletion ℚ) (p : ℚ)) = (p : ℝ)⁻¹
    rw [pNorm_prime v₀ hp, if_pos (congrArg Subtype.val hv₀)]
  · intro v hv
    change pNorm v (algebraMap ℚ (v.adicCompletion ℚ) (p : ℚ)) = 1
    rw [pNorm_prime v hp, if_neg]
    intro heq
    exact hv (Rat.HeightOneSpectrum.primesEquiv.injective ((Subtype.ext heq).trans hv₀.symm))

lemma finIdeleNorm_nat : ∀ (n : ℕ) (hn : n ≠ 0),
    finIdeleNorm (Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom
      (Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn))) = (n : ℝ)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      have hu : Units.mk0 ((1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr one_ne_zero) = 1 := by ext; simp
      rw [hu, map_one, finIdeleNorm_one]; simp
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
      rcases hpdvd with ⟨m, rfl⟩
      have hm0 : m ≠ 0 := fun h => by simp [h] at hn
      have hmlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      have hsplit : Units.mk0 ((p * m : ℕ) : ℚ) (Nat.cast_ne_zero.mpr hn) =
          Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero) *
          Units.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm0) := by ext; push_cast; rfl
      rw [hsplit, map_mul, finIdeleNorm_mul, finIdeleNorm_prime hp, ih m hmlt hm0]
      push_cast; rw [mul_inv]

lemma product_formula_rat (q : ℚˣ) :
    |((q.1 : ℚ) : ℝ)| *
      finIdeleNorm (Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom q) = 1 := by
  have hnum0 : q.1.num ≠ 0 := Rat.num_ne_zero.mpr q.ne_zero
  have hna0 : q.1.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum0
  have hden0 : q.1.den ≠ 0 := q.1.den_nz
  let uNum : ℚˣ := Units.mk0 (q.1.num.natAbs : ℚ) (Nat.cast_ne_zero.mpr hna0)
  let uDen : ℚˣ := Units.mk0 (q.1.den : ℚ) (Nat.cast_ne_zero.mpr hden0)
  have hsign : q * uDen = uNum ∨ q * uDen = (-1 : ℚˣ) * uNum := by
    rcases Int.natAbs_eq q.1.num with h | h
    · left; refine Units.ext ?_
      change q.1 * (q.1.den : ℚ) = (q.1.num.natAbs : ℚ)
      rw [q.1.mul_den_eq_num]
      exact (congrArg (Int.cast (R := ℚ)) h).trans (Int.cast_natCast _)
    · right; refine Units.ext ?_
      change q.1 * (q.1.den : ℚ) = (-1 : ℚ) * (q.1.num.natAbs : ℚ)
      rw [q.1.mul_den_eq_num]
      refine (congrArg (Int.cast (R := ℚ)) h).trans ?_
      rw [Int.cast_neg, Int.cast_natCast]; ring
  have hneg1 : finIdeleNorm (Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom (-1 : ℚˣ)) = 1 := by
    rw [finIdeleNorm]
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    change pNorm v (algebraMap ℚ (v.adicCompletion ℚ) (-1 : ℚ)) = 1
    rw [pNorm_rat]; simp
  have hf_eq : finIdeleNorm (Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom q) *
      (q.1.den : ℝ)⁻¹ = (q.1.num.natAbs : ℝ)⁻¹ := by
    have hd : finIdeleNorm (Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom uDen) =
        (q.1.den : ℝ)⁻¹ := finIdeleNorm_nat q.1.den hden0
    have hn : finIdeleNorm (Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom uNum) =
        (q.1.num.natAbs : ℝ)⁻¹ := finIdeleNorm_nat q.1.num.natAbs hna0
    rw [← hd, ← hn, ← finIdeleNorm_mul, ← map_mul]
    rcases hsign with h | h
    · rw [h]
    · rw [h, map_mul, finIdeleNorm_mul, hneg1, one_mul]
  have habs : |((q.1 : ℚ) : ℝ)| = (q.1.num.natAbs : ℝ) / (q.1.den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.1.den)]
    congr 1
    rcases Int.natAbs_eq q.1.num with h | h
    · rw [congrArg (Int.cast (R := ℝ)) h, Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg _)
    · rw [congrArg (Int.cast (R := ℝ)) h, Int.cast_neg, Int.cast_natCast, abs_neg]
      exact abs_of_nonneg (Nat.cast_nonneg _)
  have hden_pos : (0 : ℝ) < (q.1.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden0)
  have hna_pos : (0 : ℝ) < (q.1.num.natAbs : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hna0)
  have hf_val : finIdeleNorm (Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom q) =
      (q.1.den : ℝ) / (q.1.num.natAbs : ℝ) := by
    have := congrArg (· * (q.1.den : ℝ)) hf_eq
    simp only [mul_assoc, inv_mul_cancel₀ hden_pos.ne', mul_one] at this
    rw [this, div_eq_inv_mul]
  rw [habs, hf_val]
  field_simp

/-! ### Verification of the four automorphic-form conditions -/

lemma infAdeleEquivReal_rat (q : ℚ) :
    infAdeleEquivReal (algebraMap ℚ (InfiniteAdeleRing ℚ) q) = (q : ℝ) := by
  change InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
    (algebraMap ℚ Rat.infinitePlace.Completion q) = (q : ℝ)
  rw [eq_ratCast]
  exact map_ratCast (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) q

lemma gl2AdeleEquiv_rat (γ : GL2 ℚ) :
    gl2AdeleEquiv (gl2RatToAdele γ) =
      (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) γ,
       Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeleQ) γ) := by
  refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => rfl))
  exact infAdeleEquivReal_rat (γ.1 i j)

lemma fCounter_leftInvariant : IsLeftGL2QInvariant fCounter := by
  intro γ g
  rw [fCounter_mul]
  suffices h : adeleDetNorm (gl2RatToAdele γ) = 1 by simp [fCounter, h]
  simp only [adeleDetNorm, gl2AdeleEquiv_rat, finDetNorm]
  let q : ℚˣ := Matrix.GeneralLinearGroup.det γ
  have h1 : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) γ).1.det = ((q.1 : ℚ) : ℝ) := by
    simpa [q] using (RingHom.map_det (Rat.castHom ℝ) γ.1).symm
  have h2 : Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeleQ) γ) =
      Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom q :=
    Units.ext (by
      change ((algebraMap ℚ FiniteAdeleQ).mapMatrix γ.1).det = algebraMap ℚ FiniteAdeleQ γ.1.det
      exact (RingHom.map_det (algebraMap ℚ FiniteAdeleQ) γ.1).symm)
  rw [h1, h2]
  exact product_formula_rat q

lemma adeleDetNorm_eq_one_of_compact {k : GL2 AdeleQ} (hk : IsInMaximalCompact k) :
    adeleDetNorm k = 1 := by
  rcases hk with ⟨hk_inf, hk_fin⟩
  have h1 : |(gl2AdeleEquiv k).1.1.det| = 1 := by
    have horth : star (gl2AdeleEquiv k).1.1 * (gl2AdeleEquiv k).1.1 = 1 :=
      (Matrix.mem_unitaryGroup_iff'.mp hk_inf)
    have hdet := congrArg Matrix.det horth
    simp only [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.det_transpose, Matrix.det_one] at hdet
    exact (sq_eq_one_iff.mp (by rw [sq, abs_mul_abs_self]; exact hdet)).resolve_right
      (by linarith [abs_nonneg (gl2AdeleEquiv k).1.1.det])
  have h2 : finDetNorm (gl2AdeleEquiv k).2 = 1 := by
    rw [finDetNorm, finIdeleNorm]
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    let M := (gl2AdeleEquiv k).2.1
    let N := ((gl2AdeleEquiv k).2⁻¹).1
    have hdet_int : ∀ (A : Matrix (Fin 2) (Fin 2) FiniteAdeleQ),
        (∀ i j, A i j v ∈ v.adicCompletionIntegers ℚ) →
        A.det v ∈ v.adicCompletionIntegers ℚ := fun A hA => by
      rw [Matrix.det_fin_two]
      change A 0 0 v * A 1 1 v - A 0 1 v * A 1 0 v ∈ v.adicCompletionIntegers ℚ
      exact sub_mem (mul_mem (hA 0 0) (hA 1 1)) (mul_mem (hA 0 1) (hA 1 0))
    have hmul : M.det v * N.det v = 1 := by
      have := congrArg (fun a : FiniteAdeleQ => a v)
        (Matrix.GeneralLinearGroup.det (gl2AdeleEquiv k).2).val_inv
      exact this
    exact pNorm_eq_one_of_unit_integers v hmul
      (hdet_int M fun i j => (hk_fin v i j).1)
      (hdet_int N fun i j => (hk_fin v i j).2)
  rw [adeleDetNorm, h1, h2, mul_one]

lemma fCounter_rightKFinite : IsRightKFinite fCounter := by
  have hle : Submodule.span ℂ
      {h : GL2 AdeleQ → ℂ | ∃ k, IsInMaximalCompact k ∧ h = fun g => fCounter (g * k)} ≤
      Submodule.span ℂ ({fCounter} : Set (GL2 AdeleQ → ℂ)) := by
    refine Submodule.span_le.mpr ?_
    rintro h ⟨k, hk, rfl⟩
    have heq : (fun g => fCounter (g * k)) = fCounter := funext fun g => by
      rw [fCounter_mul]; simp [fCounter, adeleDetNorm_eq_one_of_compact hk]
    rw [heq]; exact Submodule.subset_span (Set.mem_singleton fCounter)
  have : Module.Finite ℂ (Submodule.span ℂ ({fCounter} : Set (GL2 AdeleQ → ℂ))) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_singleton fCounter))
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

lemma gl2AdeleEquiv_fin_mul_real (x : GL2 FiniteAdeleQ) (y : GL2 ℝ) :
    gl2AdeleEquiv (gl2FiniteToAdele x * gl2RealToAdele y) = (y, x) := by
  simp [gl2FiniteToAdele, gl2RealToAdele]

lemma gl2AdeleEquiv_fin (x : GL2 FiniteAdeleQ) :
    gl2AdeleEquiv (gl2FiniteToAdele x) = (1, x) := by
  simp [gl2FiniteToAdele]

lemma gl2AdeleEquiv_real (y : GL2 ℝ) :
    gl2AdeleEquiv (gl2RealToAdele y) = (y, 1) := by
  simp [gl2RealToAdele]

lemma contDiff_det_fin2 : ContDiff ℝ ∞ (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.det) := by
  have hproj : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) :=
    fun i j => (LinearMap.toContinuousLinearMap
      ({ toFun := fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ)).contDiff
  have h : (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.det) =
      fun M => M 0 0 * M 1 1 - M 0 1 * M 1 0 := funext fun M => Matrix.det_fin_two M
  rw [h]
  exact ((hproj 0 0).mul (hproj 1 1)).sub ((hproj 0 1).mul (hproj 1 0))

lemma isOpen_det_isUnit : IsOpen {M : Matrix (Fin 2) (Fin 2) ℝ | IsUnit M.det} := by
  have heq : {M : Matrix (Fin 2) (Fin 2) ℝ | IsUnit M.det} =
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.det) ⁻¹' ({0}ᶜ : Set ℝ) := by
    ext M; simp [isUnit_iff_ne_zero]
  rw [heq]; exact isOpen_compl_singleton.preimage contDiff_det_fin2.continuous

lemma contDiffAt_abs_of_ne_zero {r : ℝ} (hr : r ≠ 0) : ContDiffAt ℝ ∞ (fun t : ℝ => |t|) r := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · exact contDiff_neg.contDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_gt' 0 |>.mem_nhds hlt) fun t ht => abs_of_neg ht)
  · exact contDiff_id.contDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_lt' 0 |>.mem_nhds hgt) fun t ht => abs_of_pos ht)

def maximalCompactFin : Subgroup (GL2 FiniteAdeleQ) where
  carrier := {u | ∀ (v : HeightOneSpectrum ℤ) (i j : Fin 2),
    u.1 i j v ∈ v.adicCompletionIntegers ℚ ∧ (u⁻¹).1 i j v ∈ v.adicCompletionIntegers ℚ}
  one_mem' v i j := by
    constructor <;>
    · change ((1 : Matrix (Fin 2) (Fin 2) FiniteAdeleQ) i j) v ∈ v.adicCompletionIntegers ℚ
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq]; exact one_mem _
      · rw [Matrix.one_apply_ne hij]; exact zero_mem _
  mul_mem' {a b} ha hb v i j := by
    refine ⟨?_, ?_⟩
    · change (∑ l : Fin 2, a.1 i l v * b.1 l j v) ∈ v.adicCompletionIntegers ℚ
      exact sum_mem fun l _ => mul_mem (ha v i l).1 (hb v l j).1
    · rw [mul_inv_rev]
      change (∑ l : Fin 2, (b⁻¹).1 i l v * (a⁻¹).1 l j v) ∈ v.adicCompletionIntegers ℚ
      exact sum_mem fun l _ => mul_mem (hb v i l).2 (ha v l j).2
  inv_mem' {a} ha v i j := by simpa only [inv_inv] using ⟨(ha v i j).2, (ha v i j).1⟩

lemma isOpen_maximalCompactFin : IsOpen (maximalCompactFin : Set (GL2 FiniteAdeleQ)) := by
  let O_ring : Set FiniteAdeleQ := {a | ∀ v, a v ∈ v.adicCompletionIntegers ℚ}
  have hO_ring : IsOpen O_ring :=
    RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_valuationSubring (v.adicCompletion ℚ)
  let O_mat : Set (Matrix (Fin 2) (Fin 2) FiniteAdeleQ) := {M | ∀ i j, M i j ∈ O_ring}
  have hO_mat : IsOpen O_mat := by
    have heq : O_mat = ⋂ i : Fin 2, ⋂ j : Fin 2, (fun M : Matrix (Fin 2) (Fin 2) FiniteAdeleQ => M i j) ⁻¹' O_ring := by
      ext M; simp [O_mat]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hO_ring.preimage ((continuous_apply j).comp (continuous_apply i))
  have hU : (maximalCompactFin : Set (GL2 FiniteAdeleQ)) =
      (Units.val ⁻¹' O_mat) ∩ ((fun u : GL2 FiniteAdeleQ => (u⁻¹).1) ⁻¹' O_mat) := by
    ext u; simp [maximalCompactFin, O_mat, O_ring, forall_and]
  rw [hU]
  exact (hO_mat.preimage Units.continuous_val).inter
    (hO_mat.preimage (Units.continuous_val.comp continuous_inv))

lemma fCounter_smooth : IsAdelicSmooth fCounter := by
  refine ⟨fun x => ?_, ⟨maximalCompactFin, isOpen_maximalCompactFin, fun g u => ?_⟩⟩
  · refine ⟨fun M => ((|M.det| * finDetNorm x : ℝ) : ℂ), ?_, fun y => ?_⟩
    · intro M hM
      have hne : M.det ≠ 0 := isUnit_iff_ne_zero.mp hM
      have hc : ContDiffAt ℝ ∞ (fun N : Matrix (Fin 2) (Fin 2) ℝ =>
          ((|N.det| * finDetNorm x : ℝ) : ℂ)) M :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp M
          (((contDiffAt_abs_of_ne_zero hne).comp M contDiff_det_fin2.contDiffAt).mul
            contDiffAt_const)
      exact hc.contDiffWithinAt
    · simp [fCounter, adeleDetNorm, gl2AdeleEquiv_fin_mul_real]
  · have hc : IsInMaximalCompact (gl2FiniteToAdele u.1) := by
      simp only [IsInMaximalCompact, gl2AdeleEquiv_fin]
      exact ⟨one_mem _, u.2⟩
    rw [fCounter_mul]; simp [fCounter, adeleDetNorm_eq_one_of_compact hc]

/-! ### Universal enveloping algebra action on smooth adelic functions and `Z(g)`-finiteness -/

abbrev MatR := Matrix (Fin 2) (Fin 2) ℝ
abbrev MatC := Matrix (Fin 2) (Fin 2) ℂ

lemma isAdelicSmooth_zero : IsAdelicSmooth (0 : GL2 AdeleQ → ℂ) :=
  ⟨fun _ => ⟨0, contDiffOn_const, fun _ => rfl⟩,
   ⟨⊤, isOpen_univ, fun _ _ => rfl⟩⟩

lemma isAdelicSmooth_add {f₁ f₂ : GL2 AdeleQ → ℂ}
    (h₁ : IsAdelicSmooth f₁) (h₂ : IsAdelicSmooth f₂) : IsAdelicSmooth (f₁ + f₂) := by
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨F₁, hF₁, he₁⟩ := h₁.1 x
    obtain ⟨F₂, hF₂, he₂⟩ := h₂.1 x
    exact ⟨F₁ + F₂, hF₁.add hF₂, fun y => by simp [he₁ y, he₂ y]⟩
  · obtain ⟨U₁, hU₁, hi₁⟩ := h₁.2
    obtain ⟨U₂, hU₂, hi₂⟩ := h₂.2
    exact ⟨U₁ ⊓ U₂, hU₁.inter hU₂, fun g u => by
      simp [Pi.add_apply, hi₁ g ⟨u.1, u.2.1⟩, hi₂ g ⟨u.1, u.2.2⟩]⟩

lemma isAdelicSmooth_smul (c : ℂ) {f : GL2 AdeleQ → ℂ} (hf : IsAdelicSmooth f) :
    IsAdelicSmooth (c • f) := by
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨F, hF, he⟩ := hf.1 x
    exact ⟨fun M => c * F M, contDiffOn_const.mul hF, fun y => by simp [he y]⟩
  · obtain ⟨U, hU, hi⟩ := hf.2
    exact ⟨U, hU, fun g u => by simp [Pi.smul_apply, hi g u]⟩

def smoothSubmodule : Submodule ℂ (GL2 AdeleQ → ℂ) where
  carrier := {f | IsAdelicSmooth f}
  zero_mem' := isAdelicSmooth_zero
  add_mem' := isAdelicSmooth_add
  smul_mem' := isAdelicSmooth_smul

lemma hasDerivAt_exp_mat (X : MatR) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const X (0 : ℝ)
  rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h

lemma hasDerivAt_mul_exp (M X : MatR) :
    HasDerivAt (fun t : ℝ => M * NormedSpace.exp (t • X)) (M * X) 0 := by
  let lm : MatR →L[ℝ] MatR := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ M)
  exact lm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_mat X)

lemma lieDerivReal_eq_fderiv {f : GL2 AdeleQ → ℂ} {x : GL2 FiniteAdeleQ}
    {F : MatR → ℂ} (hF_cd : ContDiffOn ℝ ∞ F {M | IsUnit M.det})
    (hF_eq : ∀ y : GL2 ℝ, F y.1 = f (gl2FiniteToAdele x * gl2RealToAdele y))
    (X : MatR) (y : GL2 ℝ) :
    lieDerivReal X f (gl2FiniteToAdele x * gl2RealToAdele y) = fderiv ℝ F y.1 (y.1 * X) := by
  have hy_mem : y.1 ∈ {M : MatR | IsUnit M.det} :=
    (Matrix.isUnit_iff_isUnit_det y.1).mp y.isUnit
  have hF_fd : HasFDerivAt F (fderiv ℝ F y.1) y.1 :=
    ((hF_cd.contDiffAt (isOpen_det_isUnit.mem_nhds hy_mem)).differentiableAt
      (by simp)).hasFDerivAt
  have hcomp : (fun t : ℝ => f (gl2FiniteToAdele x * gl2RealToAdele y *
        gl2RealToAdele (gl2RealExp (t • X)))) =
      fun t : ℝ => F (y.1 * NormedSpace.exp (t • X)) := funext fun t => by
    rw [mul_assoc, ← map_mul, ← hF_eq]; rfl
  dsimp only [lieDerivReal]; rw [hcomp]
  have h0 : y.1 * NormedSpace.exp ((0 : ℝ) • X) = y.1 := by simp [NormedSpace.exp_zero]
  have hF_fd' : HasFDerivAt F (fderiv ℝ F y.1) (y.1 * NormedSpace.exp ((0 : ℝ) • X)) := by
    rwa [h0]
  exact (hF_fd'.comp_hasDerivAt 0 (hasDerivAt_mul_exp y.1 X)).deriv

lemma contDiffOn_matDeriv (X : MatR) {F : MatR → ℂ}
    (hF : ContDiffOn ℝ ∞ F {M | IsUnit M.det}) :
    ContDiffOn ℝ ∞ (fun M => fderiv ℝ F M (M * X)) {M | IsUnit M.det} := by
  have hmul : ContDiff ℝ ∞ (fun M : MatR => M * X) :=
    (LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ X)).contDiff
  exact (hF.fderiv_of_isOpen isOpen_det_isUnit (by simp : ∞ + 1 ≤ ∞)).clm_apply hmul.contDiffOn

lemma matDeriv_bracket (X Y : Matrix (Fin 2) (Fin 2) ℝ) {F : Matrix (Fin 2) (Fin 2) ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ F {M | IsUnit M.det})
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsUnit M.det) :
    fderiv ℝ (fun N => fderiv ℝ F N (N * Y)) M (M * X) -
      fderiv ℝ (fun N => fderiv ℝ F N (N * X)) M (M * Y) =
    fderiv ℝ F M (M * (X * Y - Y * X)) := by
  have hF_at : ContDiffAt ℝ ∞ F M := hF.contDiffAt (isOpen_det_isUnit.mem_nhds hM)
  have ha : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) M) M :=
    (((hF.fderiv_of_isOpen isOpen_det_isUnit (by simp : ∞ + 1 ≤ ∞)).differentiableOn
      (by simp)).differentiableAt (isOpen_det_isUnit.mem_nhds hM)).hasFDerivAt
  have h1 : ∀ Z W : Matrix (Fin 2) (Fin 2) ℝ,
      fderiv ℝ (fun N => fderiv ℝ F N (N * W)) M (M * Z) =
      (fderiv ℝ (fderiv ℝ F) M (M * Z)) (M * W) + fderiv ℝ F M (M * Z * W) := fun Z W => by
    let mW : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ W)
    have hb : HasFDerivAt (fun N : Matrix (Fin 2) (Fin 2) ℝ => N * W) mW M := mW.hasFDerivAt
    have hc := DFunLike.congr_fun (ha.clm_apply hb).fderiv (M * Z)
    change fderiv ℝ (fun N => fderiv ℝ F N (N * W)) M (M * Z) =
      fderiv ℝ F M (M * Z * W) + (fderiv ℝ (fderiv ℝ F) M (M * Z)) (M * W) at hc
    rw [hc, add_comm]
  rw [h1 X Y, h1 Y X]
  have hsym : (fderiv ℝ (fderiv ℝ F) M (M * X)) (M * Y) =
      (fderiv ℝ (fderiv ℝ F) M (M * Y)) (M * X) :=
    (hF_at.isSymmSndFDerivAt (n := ∞) (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq
      (M * X) (M * Y)
  rw [hsym, add_sub_add_left_eq_sub, ← map_sub, mul_assoc, mul_assoc, ← mul_sub]

lemma decomp_adele (g : GL2 AdeleQ) :
    g = gl2FiniteToAdele (gl2AdeleEquiv g).2 * gl2RealToAdele (gl2AdeleEquiv g).1 := by
  apply gl2AdeleEquiv.injective
  rw [gl2AdeleEquiv_fin_mul_real]

lemma lieDerivReal_smooth (X : MatR) {f : GL2 AdeleQ → ℂ} (hf : IsAdelicSmooth f) :
    IsAdelicSmooth (lieDerivReal X f) := by
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨F, hF_cd, hF_eq⟩ := hf.1 x
    exact ⟨fun M => fderiv ℝ F M (M * X), contDiffOn_matDeriv X hF_cd,
      fun y => (lieDerivReal_eq_fderiv hF_cd hF_eq X y).symm⟩
  · obtain ⟨U, hU_open, hU_inv⟩ := hf.2
    refine ⟨U, hU_open, fun g u => ?_⟩
    dsimp only [lieDerivReal]
    have hcomm : ∀ y : GL2 ℝ, gl2FiniteToAdele u.1 * gl2RealToAdele y =
        gl2RealToAdele y * gl2FiniteToAdele u.1 := fun y =>
      gl2AdeleEquiv.injective (by simp [gl2FiniteToAdele, gl2RealToAdele])
    congr 1; ext t
    rw [mul_assoc, hcomm, ← mul_assoc, hU_inv]

lemma lieDerivReal_add_X (X Y : MatR) (h : smoothSubmodule) (g : GL2 AdeleQ) :
    lieDerivReal (X + Y) h.1 g = lieDerivReal X h.1 g + lieDerivReal Y h.1 g := by
  rw [decomp_adele g]
  obtain ⟨F, hF_cd, hF_eq⟩ := h.2.1 (gl2AdeleEquiv g).2
  rw [lieDerivReal_eq_fderiv hF_cd hF_eq, lieDerivReal_eq_fderiv hF_cd hF_eq,
    lieDerivReal_eq_fderiv hF_cd hF_eq, mul_add, map_add]

lemma lieDerivReal_smul_X (r : ℝ) (X : MatR) (h : smoothSubmodule) (g : GL2 AdeleQ) :
    lieDerivReal (r • X) h.1 g = (r : ℂ) * lieDerivReal X h.1 g := by
  rw [decomp_adele g]
  obtain ⟨F, hF_cd, hF_eq⟩ := h.2.1 (gl2AdeleEquiv g).2
  rw [lieDerivReal_eq_fderiv hF_cd hF_eq, lieDerivReal_eq_fderiv hF_cd hF_eq,
    mul_smul_comm, map_smul, Complex.real_smul]

noncomputable def lieEndReal (X : MatR) : Module.End ℂ smoothSubmodule where
  toFun h := ⟨lieDerivReal X h.1, lieDerivReal_smooth X h.2⟩
  map_add' h₁ h₂ := Subtype.ext <| funext fun g => by
    rw [decomp_adele g]
    obtain ⟨F₁, hF₁, he₁⟩ := h₁.2.1 (gl2AdeleEquiv g).2
    obtain ⟨F₂, hF₂, he₂⟩ := h₂.2.1 (gl2AdeleEquiv g).2
    have h12 : ∀ y : GL2 ℝ, (F₁ + F₂) y.1 = (h₁.1 + h₂.1)
        (gl2FiniteToAdele (gl2AdeleEquiv g).2 * gl2RealToAdele y) :=
      fun y => by simp [he₁ y, he₂ y]
    change lieDerivReal X (h₁.1 + h₂.1) _ = lieDerivReal X h₁.1 _ + lieDerivReal X h₂.1 _
    rw [lieDerivReal_eq_fderiv (hF₁.add hF₂) h12, lieDerivReal_eq_fderiv hF₁ he₁,
      lieDerivReal_eq_fderiv hF₂ he₂]
    have hy : (gl2AdeleEquiv g).1.1 ∈ {M : MatR | IsUnit M.det} :=
      (Matrix.isUnit_iff_isUnit_det _).mp (gl2AdeleEquiv g).1.isUnit
    have hd1 := (hF₁.contDiffAt (isOpen_det_isUnit.mem_nhds hy)).differentiableAt (by simp)
    have hd2 := (hF₂.contDiffAt (isOpen_det_isUnit.mem_nhds hy)).differentiableAt (by simp)
    exact DFunLike.congr_fun (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv _
  map_smul' c h := Subtype.ext <| funext fun g => by
    rw [decomp_adele g]
    obtain ⟨F, hF, he⟩ := h.2.1 (gl2AdeleEquiv g).2
    have hc : ∀ y : GL2 ℝ, (c • F) y.1 = (c • h.1)
        (gl2FiniteToAdele (gl2AdeleEquiv g).2 * gl2RealToAdele y) :=
      fun y => by simp [he y]
    change lieDerivReal X (c • h.1) _ = c * lieDerivReal X h.1 _
    rw [lieDerivReal_eq_fderiv (contDiffOn_const.smul hF) hc, lieDerivReal_eq_fderiv hF he]
    have hy : (gl2AdeleEquiv g).1.1 ∈ {M : MatR | IsUnit M.det} :=
      (Matrix.isUnit_iff_isUnit_det _).mp (gl2AdeleEquiv g).1.isUnit
    have hd := (hF.contDiffAt (isOpen_det_isUnit.mem_nhds hy)).differentiableAt (by simp)
    have hmul : HasFDerivAt (c • F)
        (((ContinuousLinearMap.mul ℝ ℂ) c).comp (fderiv ℝ F (gl2AdeleEquiv g).1.1))
        (gl2AdeleEquiv g).1.1 :=
      ((ContinuousLinearMap.mul ℝ ℂ) c).hasFDerivAt.comp _ hd.hasFDerivAt
    exact DFunLike.congr_fun hmul.fderiv _

lemma lieEndReal_bracket (X Y : MatR) (h : smoothSubmodule) :
    (lieEndReal X (lieEndReal Y h) - lieEndReal Y (lieEndReal X h)) =
      lieEndReal (X * Y - Y * X) h := by
  refine Subtype.ext <| funext fun g => ?_
  change lieDerivReal X (lieDerivReal Y h.1) g - lieDerivReal Y (lieDerivReal X h.1) g =
    lieDerivReal (X * Y - Y * X) h.1 g
  rw [decomp_adele g]
  obtain ⟨F, hF_cd, hF_eq⟩ := h.2.1 (gl2AdeleEquiv g).2
  have hFY : ∀ y : GL2 ℝ, fderiv ℝ F y.1 (y.1 * Y) =
      lieDerivReal Y h.1 (gl2FiniteToAdele (gl2AdeleEquiv g).2 * gl2RealToAdele y) :=
    fun y => (lieDerivReal_eq_fderiv hF_cd hF_eq Y y).symm
  have hFX : ∀ y : GL2 ℝ, fderiv ℝ F y.1 (y.1 * X) =
      lieDerivReal X h.1 (gl2FiniteToAdele (gl2AdeleEquiv g).2 * gl2RealToAdele y) :=
    fun y => (lieDerivReal_eq_fderiv hF_cd hF_eq X y).symm
  rw [lieDerivReal_eq_fderiv (F := fun M => fderiv ℝ F M (M * Y)) (contDiffOn_matDeriv Y hF_cd) hFY X,
    lieDerivReal_eq_fderiv (F := fun M => fderiv ℝ F M (M * X)) (contDiffOn_matDeriv X hF_cd) hFX Y,
    lieDerivReal_eq_fderiv hF_cd hF_eq (X * Y - Y * X)]
  exact matDeriv_bracket X Y hF_cd
    ((Matrix.isUnit_iff_isUnit_det _).mp (gl2AdeleEquiv g).1.isUnit)

def reMat (Z : MatC) : MatR := Matrix.of fun i j => (Z i j).re
def imMat (Z : MatC) : MatR := Matrix.of fun i j => (Z i j).im

lemma reMat_add (Z W : MatC) : reMat (Z + W) = reMat Z + reMat W := by ext i j; rfl
lemma imMat_add (Z W : MatC) : imMat (Z + W) = imMat Z + imMat W := by ext i j; rfl

lemma reMat_smul (c : ℂ) (Z : MatC) : reMat (c • Z) = c.re • reMat Z - c.im • imMat Z := by
  ext i j; simp [reMat, imMat, Complex.mul_re]

lemma imMat_smul (c : ℂ) (Z : MatC) : imMat (c • Z) = c.re • imMat Z + c.im • reMat Z := by
  ext i j; simp [reMat, imMat, Complex.mul_im]

lemma reMat_mul (Z W : MatC) :
    reMat (Z * W) = reMat Z * reMat W - imMat Z * imMat W := by
  ext i j
  simp [reMat, imMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re]
  ring

lemma imMat_mul (Z W : MatC) :
    imMat (Z * W) = reMat Z * imMat W + imMat Z * reMat W := by
  ext i j
  simp [reMat, imMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_im]
  ring

noncomputable def lieEndComplex (Z : MatC) : Module.End ℂ smoothSubmodule :=
  lieEndReal (reMat Z) + Complex.I • lieEndReal (imMat Z)

lemma lieEndComplex_apply (Z : MatC) (h : smoothSubmodule) (g : GL2 AdeleQ) :
    (lieEndComplex Z h).1 g = lieDerivComplex Z h.1 g := rfl

lemma lieEndReal_add (X Y : MatR) : lieEndReal (X + Y) = lieEndReal X + lieEndReal Y :=
  LinearMap.ext fun h => Subtype.ext <| funext fun g => lieDerivReal_add_X X Y h g

lemma lieEndReal_sub (X Y : MatR) : lieEndReal (X - Y) = lieEndReal X - lieEndReal Y := by
  have h1 := lieEndReal_add (X - Y) Y
  rw [sub_add_cancel] at h1
  exact eq_sub_of_add_eq (a := lieEndReal (X - Y)) h1.symm

lemma lieEndReal_smul (r : ℝ) (X : MatR) :
    lieEndReal (r • X) = (r : ℂ) • lieEndReal X :=
  LinearMap.ext fun h => Subtype.ext <| funext fun g => lieDerivReal_smul_X r X h g

instance instLieRingEndSmooth : LieRing (Module.End ℂ smoothSubmodule) :=
  LieRing.ofAssociativeRing
noncomputable instance instLieAlgEndSmooth : LieAlgebra ℂ (Module.End ℂ smoothSubmodule) :=
  LieAlgebra.ofAssociativeAlgebra

noncomputable def lieHomComplex : Gl2C →ₗ⁅ℂ⁆ Module.End ℂ smoothSubmodule where
  toFun := lieEndComplex
  map_add' (Z W : MatC) := by
    change lieEndComplex (Z + W) = lieEndComplex Z + lieEndComplex W
    simp only [lieEndComplex, reMat_add, imMat_add, lieEndReal_add, smul_add]
    abel
  map_smul' c (Z : MatC) := by
    change lieEndComplex (c • Z) = c • lieEndComplex Z
    simp only [lieEndComplex, reMat_smul, imMat_smul, lieEndReal_sub, lieEndReal_add,
      lieEndReal_smul]
    ext h : 1
    apply Subtype.ext; ext g
    change ((c.re : ℂ) * (lieEndReal (reMat Z) h).1 g -
        (c.im : ℂ) * (lieEndReal (imMat Z) h).1 g) +
      Complex.I * ((c.re : ℂ) * (lieEndReal (imMat Z) h).1 g +
        (c.im : ℂ) * (lieEndReal (reMat Z) h).1 g) =
      c * ((lieEndReal (reMat Z) h).1 g + Complex.I * (lieEndReal (imMat Z) h).1 g)
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    conv_rhs => rw [hc]
    ring_nf; simp [Complex.I_sq]; ring
  map_lie' {Z0 W0} := by
    let Z : MatC := Z0
    let W : MatC := W0
    change lieEndComplex (Z * W - W * Z) =
      lieEndComplex Z * lieEndComplex W - lieEndComplex W * lieEndComplex Z
    have hre : reMat (Z * W - W * Z) =
        (reMat Z * reMat W - reMat W * reMat Z) - (imMat Z * imMat W - imMat W * imMat Z) := by
      have : reMat (Z * W - W * Z) = reMat (Z * W) - reMat (W * Z) := by ext i j; rfl
      rw [this, reMat_mul, reMat_mul]; abel
    have him : imMat (Z * W - W * Z) =
        (reMat Z * imMat W - imMat W * reMat Z) + (imMat Z * reMat W - reMat W * imMat Z) := by
      have : imMat (Z * W - W * Z) = imMat (Z * W) - imMat (W * Z) := by ext i j; rfl
      rw [this, imMat_mul, imMat_mul]; abel
    ext h : 1
    have hL : (lieEndComplex (Z * W - W * Z)) h =
        (lieEndReal (reMat Z * reMat W - reMat W * reMat Z) h -
          lieEndReal (imMat Z * imMat W - imMat W * imMat Z) h) +
        Complex.I • (lieEndReal (reMat Z * imMat W - imMat W * reMat Z) h +
          lieEndReal (imMat Z * reMat W - reMat W * imMat Z) h) := by
      dsimp only [lieEndComplex]
      rw [hre, him, lieEndReal_sub, lieEndReal_add]
      rfl
    rw [hL, ← lieEndReal_bracket, ← lieEndReal_bracket, ← lieEndReal_bracket,
      ← lieEndReal_bracket]
    simp only [lieEndComplex, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, map_add, map_smul, smul_add, smul_sub, smul_smul,
      Complex.I_mul_I, neg_one_smul]
    abel

noncomputable def ueaAction :
    UniversalEnvelopingAlgebra ℂ Gl2C →ₐ[ℂ] Module.End ℂ smoothSubmodule :=
  UniversalEnvelopingAlgebra.lift ℂ lieHomComplex

lemma ueaAction_isInfinitesimal : IsInfinitesimalAction smoothSubmodule ueaAction :=
  ⟨fun _ => Iff.rfl, fun Z h g => by
    have heq : ueaAction (UniversalEnvelopingAlgebra.ι ℂ Z) = lieHomComplex Z :=
      UniversalEnvelopingAlgebra.lift_ι_apply (R := ℂ) lieHomComplex Z
    rw [heq]; rfl⟩

lemma lieDerivReal_fCounter (X : MatR) (g : GL2 AdeleQ) :
    lieDerivReal X fCounter g = (X.trace : ℂ) * fCounter g := by
  let E : ℝ → MatR := fun t => NormedSpace.exp (t • X)
  have hE0 : E 0 = 1 := by dsimp only [E]; rw [zero_smul, NormedSpace.exp_zero]
  have hEd : HasDerivAt E X 0 := hasDerivAt_exp_mat X
  have hentry : ∀ i j : Fin 2, HasDerivAt (fun t => E t i j) (X i j) 0 := fun i j => by
    let pl : MatR →ₗ[ℝ] ℝ :=
      { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (LinearMap.toContinuousLinearMap pl).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hEd
  have hdet : HasDerivAt (fun t => (E t).det) X.trace 0 := by
    have hfn : (fun t => (E t).det) = fun t => E t 0 0 * E t 1 1 - E t 0 1 * E t 1 0 :=
      funext fun t => Matrix.det_fin_two (E t)
    rw [hfn]
    have hd := ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
    have hval : X 0 0 * E 0 1 1 + E 0 0 0 * X 1 1 - (X 0 1 * E 0 1 0 + E 0 0 1 * X 1 0) =
        X.trace := by simp [hE0, Matrix.trace_fin_two]
    rwa [hval] at hd
  have hdet0 : (0 : ℝ) < (E 0).det := by simp [hE0]
  have habs_ev : (fun t => |(E t).det|) =ᶠ[𝓝 (0 : ℝ)] fun t => (E t).det :=
    Filter.Eventually.mono (hdet.continuousAt.preimage_mem_nhds (isOpen_lt' 0 |>.mem_nhds hdet0))
      fun t ht => abs_of_pos ht
  have habs : HasDerivAt (fun t => |(E t).det|) X.trace 0 := hdet.congr_of_eventuallyEq habs_ev
  have hfn : (fun t : ℝ => fCounter (g * gl2RealToAdele (gl2RealExp (t • X)))) =
      fun t : ℝ => (((adeleDetNorm g * |(E t).det|) : ℝ) : ℂ) := funext fun t => by
    rw [fCounter_mul]
    simp [fCounter, adeleDetNorm, gl2AdeleEquiv_real, finDetNorm_one, gl2RealExp, E]
  dsimp only [lieDerivReal]; rw [hfn]
  have hreal : HasDerivAt (fun t : ℝ => adeleDetNorm g * |(E t).det|)
      (adeleDetNorm g * X.trace) 0 := habs.const_mul (adeleDetNorm g)
  have hcx : HasDerivAt (fun t : ℝ => (((adeleDetNorm g * |(E t).det|) : ℝ) : ℂ))
      (((adeleDetNorm g * X.trace) : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal
  rw [hcx.deriv]; simp [fCounter, mul_comm]

lemma lieDerivComplex_fCounter (Z : MatC) (g : GL2 AdeleQ) :
    lieDerivComplex Z fCounter g = Z.trace * fCounter g := by
  simp only [lieDerivComplex, lieDerivReal_fCounter]
  have htr : ((reMat Z).trace : ℂ) + Complex.I * ((imMat Z).trace : ℂ) = Z.trace := by
    simp only [Matrix.trace_fin_two, reMat, imMat, Matrix.of_apply, Complex.ofReal_add]
    have h0 := (Complex.re_add_im (Z 0 0)).symm
    have h1 := (Complex.re_add_im (Z 1 1)).symm
    calc ((Z 0 0).re : ℂ) + ((Z 1 1).re : ℂ) +
          Complex.I * (((Z 0 0).im : ℂ) + ((Z 1 1).im : ℂ))
        = (((Z 0 0).re : ℂ) + ((Z 0 0).im : ℂ) * Complex.I) +
          (((Z 1 1).re : ℂ) + ((Z 1 1).im : ℂ) * Complex.I) := by ring
      _ = Z 0 0 + Z 1 1 := by rw [← h0, ← h1]
  change ((reMat Z).trace : ℂ) * fCounter g +
    Complex.I * (((imMat Z).trace : ℂ) * fCounter g) = Z.trace * fCounter g
  rw [← htr]; ring

noncomputable instance instLieRingC : LieRing ℂ := LieRing.ofAssociativeRing
noncomputable instance instLieAlgC : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra

noncomputable def traceLieHom : Gl2C →ₗ⁅ℂ⁆ ℂ where
  toFun (Z : Matrix (Fin 2) (Fin 2) ℂ) := Z.trace
  map_add' (A B : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.trace_add A B
  map_smul' c (A : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.trace_smul c A
  map_lie' {A B} := by
    let A' : MatC := A; let B' : MatC := B
    change (A' * B' - B' * A').trace = A'.trace * B'.trace - B'.trace * A'.trace
    rw [Matrix.trace_sub, Matrix.trace_mul_comm A' B', sub_self, mul_comm A'.trace, sub_self]

lemma fCounter_zFinite : IsZFinite fCounter := by
  refine ⟨smoothSubmodule, ueaAction, fCounter_smooth, ueaAction_isInfinitesimal, ?_⟩
  let fS : smoothSubmodule := ⟨fCounter, fCounter_smooth⟩
  let χ : UniversalEnvelopingAlgebra ℂ Gl2C →ₐ[ℂ] ℂ :=
    UniversalEnvelopingAlgebra.lift ℂ traceLieHom
  let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ Gl2C) :=
    { carrier := {u | ueaAction u fS = χ u • fS}
      mul_mem' := fun {a b} ha hb => by
        change ueaAction (a * b) fS = χ (a * b) • fS
        rw [map_mul, map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, mul_comm]
      one_mem' := by change ueaAction 1 fS = χ 1 • fS; simp
      add_mem' := fun {a b} ha hb => by
        change ueaAction (a + b) fS = χ (a + b) • fS
        rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_smul]
      algebraMap_mem' := fun c => by
        change ueaAction (algebraMap ℂ _ c) fS = χ (algebraMap ℂ _ c) • fS
        rw [AlgHom.commutes, AlgHom.commutes]; rfl }
  have hι : ∀ Z : Gl2C, UniversalEnvelopingAlgebra.ι ℂ Z ∈ S := fun Z => by
    apply Subtype.ext; ext g
    have h1 : (ueaAction (UniversalEnvelopingAlgebra.ι ℂ Z) fS).1 g =
        lieDerivComplex Z fCounter g := ueaAction_isInfinitesimal.2 Z fS g
    have h2 : χ (UniversalEnvelopingAlgebra.ι ℂ Z) = (show MatC from Z).trace :=
      UniversalEnvelopingAlgebra.lift_ι_apply (R := ℂ) traceLieHom Z
    change (ueaAction (UniversalEnvelopingAlgebra.ι ℂ Z) fS).1 g =
      χ (UniversalEnvelopingAlgebra.ι ℂ Z) * fCounter g
    rw [h1, h2]; exact lieDerivComplex_fCounter Z g
  have htop : S = ⊤ := by
    let inc : S →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ Gl2C := S.val
    let _ : LieRing S := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℂ S := LieAlgebra.ofAssociativeAlgebra
    let _ : LieRing (UniversalEnvelopingAlgebra ℂ Gl2C) := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ Gl2C) := LieAlgebra.ofAssociativeAlgebra
    let lft : UniversalEnvelopingAlgebra ℂ Gl2C →ₐ[ℂ] S :=
      UniversalEnvelopingAlgebra.lift ℂ
        { toFun := fun Z => ⟨UniversalEnvelopingAlgebra.ι ℂ Z, hι Z⟩
          map_add' := fun A B => Subtype.ext (map_add _ A B)
          map_smul' := fun c A => Subtype.ext (map_smul _ c A)
          map_lie' := fun {A B} => Subtype.ext (LieHom.map_lie (UniversalEnvelopingAlgebra.ι ℂ) A B) }
    have hcomp : inc.comp lft = AlgHom.id ℂ (UniversalEnvelopingAlgebra ℂ Gl2C) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      refine LieHom.ext fun Z => ?_
      change (lft (UniversalEnvelopingAlgebra.ι ℂ Z)).1 = UniversalEnvelopingAlgebra.ι ℂ Z
      simp [lft]
    rw [eq_top_iff]
    intro u _
    have hu : (lft u).1 = u := AlgHom.congr_fun hcomp u
    rw [← hu]; exact (lft u).2
  have hle : Submodule.span ℂ
      {h : GL2 AdeleQ → ℂ |
        ∃ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Gl2C),
        h = (ueaAction z fS).1} ≤
      Submodule.span ℂ ({fCounter} : Set (GL2 AdeleQ → ℂ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, _, rfl⟩
    have hz : ueaAction z fS = χ z • fS := by
      have : z ∈ S := htop.symm ▸ Algebra.mem_top
      exact this
    rw [hz]
    exact Submodule.smul_mem _ (χ z) (Submodule.subset_span (Set.mem_singleton fCounter))
  have : Module.Finite ℂ (Submodule.span ℂ ({fCounter} : Set (GL2 AdeleQ → ℂ))) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_singleton fCounter))
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-! ### `fCounter` satisfies Definitions 1 and 3, but fails Definition 2 -/

lemma entry_le_archNorm (y : GL2 ℝ) (i j : Fin 2) : |y.1 i j| ≤ archNorm y :=
  le_trans (le_max_left _ _)
    (Finset.le_sup' (fun p : Fin 2 × Fin 2 => max |y.1 p.1 p.2| |(y⁻¹).1 p.1 p.2|)
      (Finset.mem_univ (i, j)))

lemma inv_entry_le_archNorm (y : GL2 ℝ) (i j : Fin 2) : |(y⁻¹).1 i j| ≤ archNorm y :=
  le_trans (le_max_right _ _)
    (Finset.le_sup' (fun p : Fin 2 × Fin 2 => max |y.1 p.1 p.2| |(y⁻¹).1 p.1 p.2|)
      (Finset.mem_univ (i, j)))

lemma archNorm_nonneg (y : GL2 ℝ) : 0 ≤ archNorm y :=
  le_trans (abs_nonneg _) (entry_le_archNorm y 0 0)

lemma abs_det_le_archNorm_sq (y : GL2 ℝ) : |y.1.det| ≤ 2 * archNorm y ^ (2 : ℝ) := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Matrix.det_fin_two]
  have h00 := entry_le_archNorm y 0 0
  have h11 := entry_le_archNorm y 1 1
  have h01 := entry_le_archNorm y 0 1
  have h10 := entry_le_archNorm y 1 0
  have h1 : |y.1 0 0 * y.1 1 1| ≤ archNorm y ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul h00 h11 (abs_nonneg _) (archNorm_nonneg y)
  have h2 : |y.1 0 1 * y.1 1 0| ≤ archNorm y ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul h01 h10 (abs_nonneg _) (archNorm_nonneg y)
  have h3 : |y.1 0 0 * y.1 1 1 - y.1 0 1 * y.1 1 0| ≤
      |y.1 0 0 * y.1 1 1| + |y.1 0 1 * y.1 1 0| := abs_sub _ _
  norm_num; linarith

lemma fCounter_slowlyIncreasing1 : SlowlyIncreasing1 fCounter := by
  intro x
  refine ⟨2 * finDetNorm x, 2, mul_pos two_pos (finDetNorm_pos x), two_pos, fun y => ?_⟩
  rw [norm_fCounter, adeleDetNorm, gl2AdeleEquiv_fin_mul_real]
  have h := mul_le_mul_of_nonneg_right (abs_det_le_archNorm_sq y) (finDetNorm_pos x).le
  linarith

lemma entry_le_finPlaceNorm (v : HeightOneSpectrum ℤ) (x : GL2 FiniteAdeleQ) (i j : Fin 2) :
    pNorm v (x.1 i j v) ≤ finPlaceNorm v x :=
  le_trans (le_max_left _ _)
    (Finset.le_sup' (fun p : Fin 2 × Fin 2 =>
      max (pNorm v (x.1 p.1 p.2 v)) (pNorm v ((x⁻¹).1 p.1 p.2 v)))
      (Finset.mem_univ (i, j)))

lemma inv_entry_le_finPlaceNorm (v : HeightOneSpectrum ℤ) (x : GL2 FiniteAdeleQ) (i j : Fin 2) :
    pNorm v ((x⁻¹).1 i j v) ≤ finPlaceNorm v x :=
  le_trans (le_max_right _ _)
    (Finset.le_sup' (fun p : Fin 2 × Fin 2 =>
      max (pNorm v (x.1 p.1 p.2 v)) (pNorm v ((x⁻¹).1 p.1 p.2 v)))
      (Finset.mem_univ (i, j)))

lemma one_le_finPlaceNorm (v : HeightOneSpectrum ℤ) (x : GL2 FiniteAdeleQ) :
    1 ≤ finPlaceNorm v x := by
  have h1 : (x.1 * (x⁻¹).1) 0 0 v = 1 := by
    have hm : x.1 * (x⁻¹).1 = 1 := Units.mul_inv x
    rw [hm]; rfl
  have hexp : (x.1 * (x⁻¹).1) 0 0 v = x.1 0 0 v * (x⁻¹).1 0 0 v + x.1 0 1 v * (x⁻¹).1 1 0 v := by
    have hm : (x.1 * (x⁻¹).1) 0 0 = x.1 0 0 * (x⁻¹).1 0 0 + x.1 0 1 * (x⁻¹).1 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hm]; rfl
  have hle : (1 : ℝ) ≤ finPlaceNorm v x ^ 2 := by
    have hp : pNorm v ((x.1 * (x⁻¹).1) 0 0 v) = 1 := by rw [h1, pNorm_one]
    rw [← hp, hexp]
    refine le_trans (pNorm_add_le v _ _) (max_le ?_ ?_)
    · rw [pNorm_mul, sq]
      exact mul_le_mul (entry_le_finPlaceNorm v x 0 0) (inv_entry_le_finPlaceNorm v x 0 0)
        (pNorm_nonneg _ _) (le_trans (pNorm_nonneg _ _) (entry_le_finPlaceNorm v x 0 0))
    · rw [pNorm_mul, sq]
      exact mul_le_mul (entry_le_finPlaceNorm v x 0 1) (inv_entry_le_finPlaceNorm v x 1 0)
        (pNorm_nonneg _ _) (le_trans (pNorm_nonneg _ _) (entry_le_finPlaceNorm v x 0 1))
  have hnn : 0 ≤ finPlaceNorm v x := le_trans (pNorm_nonneg _ _) (entry_le_finPlaceNorm v x 0 0)
  nlinarith

lemma finPlaceNorm_mulSupport_finite (x : GL2 FiniteAdeleQ) :
    (Function.mulSupport fun v : HeightOneSpectrum ℤ => finPlaceNorm v x).Finite := by
  let bad : Set (HeightOneSpectrum ℤ) :=
    ⋃ p : Fin 2 × Fin 2,
      {v | x.1 p.1 p.2 v ∉ v.adicCompletionIntegers ℚ} ∪
      {v | (x⁻¹).1 p.1 p.2 v ∉ v.adicCompletionIntegers ℚ}
  have hbad : bad.Finite := Set.finite_iUnion fun p =>
    (finAdele_eventually_integers (x.1 p.1 p.2)).union
      (finAdele_eventually_integers ((x⁻¹).1 p.1 p.2))
  refine hbad.subset fun v hv => ?_
  simp only [Function.mem_mulSupport] at hv
  by_contra hnot
  simp only [bad, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or,
    not_not] at hnot
  have hle : finPlaceNorm v x ≤ 1 := Finset.sup'_le _ _ fun p _ =>
    max_le (pNorm_le_one_of_mem_integers v (hnot p).1)
      (pNorm_le_one_of_mem_integers v (hnot p).2)
  exact hv (le_antisymm hle (one_le_finPlaceNorm v x))

lemma pNorm_det_le_finPlaceNorm_sq (v : HeightOneSpectrum ℤ) (x : GL2 FiniteAdeleQ) :
    pNorm v (x.1.det v) ≤ finPlaceNorm v x ^ 2 := by
  have hdet : x.1.det v = x.1 0 0 v * x.1 1 1 v - x.1 0 1 v * x.1 1 0 v := by
    rw [Matrix.det_fin_two]; rfl
  rw [hdet]
  have hnn : 0 ≤ finPlaceNorm v x := le_trans zero_le_one (one_le_finPlaceNorm v x)
  refine le_trans (pNorm_sub_le v _ _) (max_le ?_ ?_)
  · rw [pNorm_mul, sq]
    exact mul_le_mul (entry_le_finPlaceNorm v x 0 0) (entry_le_finPlaceNorm v x 1 1)
      (pNorm_nonneg _ _) hnn
  · rw [pNorm_mul, sq]
    exact mul_le_mul (entry_le_finPlaceNorm v x 0 1) (entry_le_finPlaceNorm v x 1 0)
      (pNorm_nonneg _ _) hnn

lemma finDetNorm_le_finprod_sq (x : GL2 FiniteAdeleQ) :
    finDetNorm x ≤ (∏ᶠ v : HeightOneSpectrum ℤ, finPlaceNorm v x) ^ 2 := by
  classical
  have hS1 := finAdele_unit_mulSupport_finite (Matrix.GeneralLinearGroup.det x)
  have hS2 := finPlaceNorm_mulSupport_finite x
  let S : Finset (HeightOneSpectrum ℤ) := (hS1.union hS2).toFinset
  have hsub1 : (Function.mulSupport fun v => pNorm v (x.1.det v)) ⊆ (S : Set _) := fun v hv =>
    (Set.Finite.mem_toFinset _).mpr (Or.inl hv)
  have hsub2 : (Function.mulSupport fun v => finPlaceNorm v x) ⊆ (S : Set _) := fun v hv =>
    (Set.Finite.mem_toFinset _).mpr (Or.inr hv)
  change (∏ᶠ v, pNorm v (x.1.det v)) ≤ _
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub1,
    finprod_eq_prod_of_mulSupport_subset _ hsub2, ← Finset.prod_pow]
  exact Finset.prod_le_prod (fun v _ => pNorm_nonneg v _)
    fun v _ => pNorm_det_le_finPlaceNorm_sq v x

lemma finprod_placeNorm (g : GL2 AdeleQ) :
    (∏ᶠ w : PlaceQ, placeNorm w g) =
      archNorm (gl2AdeleEquiv g).1 *
        ∏ᶠ v : HeightOneSpectrum ℤ, finPlaceNorm v (gl2AdeleEquiv g).2 := by
  classical
  have hfin := finPlaceNorm_mulSupport_finite (gl2AdeleEquiv g).2
  let S : Finset PlaceQ := insert none (hfin.toFinset.image some)
  have hsub : (Function.mulSupport fun w : PlaceQ => placeNorm w g) ⊆ (S : Set PlaceQ) := by
    intro w hw
    cases w with
    | none => exact Finset.mem_insert_self none _
    | some v =>
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
      exact (Set.Finite.mem_toFinset hfin).mpr hw
  have hnot : (none : PlaceQ) ∉ hfin.toFinset.image some := by simp
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_insert hnot,
    Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]
  congr 1
  exact (finprod_eq_prod_of_mulSupport_subset _
    (fun v hv => (Set.Finite.mem_toFinset hfin).mpr hv)).symm

lemma fCounter_slowlyIncreasing3 : SlowlyIncreasing3 fCounter := by
  refine ⟨2, 2, two_pos, two_pos, fun g => ?_⟩
  rw [norm_fCounter, adeleDetNorm, finprod_placeNorm,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, ← mul_assoc]
  have h1 : |(gl2AdeleEquiv g).1.1.det| ≤ 2 * archNorm (gl2AdeleEquiv g).1 ^ 2 := by
    have := abs_det_le_archNorm_sq (gl2AdeleEquiv g).1
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have h2 := finDetNorm_le_finprod_sq (gl2AdeleEquiv g).2
  exact mul_le_mul h1 h2 (finDetNorm_pos _).le (by positivity)

/-! ### Refutation of `SlowlyIncreasing2 fCounter` via Bertrand primes -/

noncomputable def bPrime : ℕ → ℕ
  | 0 => 2
  | k + 1 =>
    have hspec : ∃ p, (bPrime k).max 2 < p ∧ p.Prime ∧ p ≤ 2 * ((bPrime k).max 2) := by
      obtain ⟨p, hp, hlt, hle⟩ :=
        Nat.exists_prime_lt_and_le_two_mul ((bPrime k).max 2) (by positivity)
      exact ⟨p, hlt, hp, hle⟩
    Nat.find hspec

lemma bPrime_spec (k : ℕ) :
    (bPrime k).max 2 < bPrime (k + 1) ∧ (bPrime (k + 1)).Prime ∧
      bPrime (k + 1) ≤ 2 * ((bPrime k).max 2) := by
  classical
  have hspec : ∃ p, (bPrime k).max 2 < p ∧ p.Prime ∧ p ≤ 2 * ((bPrime k).max 2) := by
    obtain ⟨p, hp, hlt, hle⟩ :=
      Nat.exists_prime_lt_and_le_two_mul ((bPrime k).max 2) (by positivity)
    exact ⟨p, hlt, hp, hle⟩
  exact Nat.find_spec hspec

lemma bPrime_prime : ∀ k : ℕ, (bPrime k).Prime
  | 0 => Nat.prime_two
  | k + 1 => (bPrime_spec k).2.1

lemma bPrime_two_le (k : ℕ) : 2 ≤ bPrime k := (bPrime_prime k).two_le

lemma bPrime_strictMono : StrictMono bPrime :=
  strictMono_nat_of_lt_succ fun k =>
    lt_of_le_of_lt (le_max_left _ _) (bPrime_spec k).1

lemma bPrime_ge (k : ℕ) : k + 2 ≤ bPrime k := by
  induction k with
  | zero => simp [bPrime]
  | succ k ih =>
    have hlt : bPrime k < bPrime (k + 1) := bPrime_strictMono (Nat.lt_succ_self k)
    omega

lemma bPrime_le_pow : ∀ k : ℕ, bPrime k ≤ 2 ^ (k + 1)
  | 0 => by simp [bPrime]
  | k + 1 => by
    have h := (bPrime_spec k).2.2
    have hmx : (bPrime k).max 2 = bPrime k := max_eq_left (bPrime_two_le k)
    rw [hmx] at h
    have ih := bPrime_le_pow k
    calc bPrime (k + 1) ≤ 2 * bPrime k := h
      _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 2) := by ring

noncomputable def diagInvGL2 (P : ℕ) (hP : P ≠ 0) : GL2 ℚ where
  val := Matrix.diagonal ![((P : ℚ))⁻¹, 1]
  inv := Matrix.diagonal ![(P : ℚ), 1]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Nat.cast_ne_zero.mpr hP]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Nat.cast_ne_zero.mpr hP]

lemma pNorm_bPrime_prod (v : HeightOneSpectrum ℤ) (r : ℕ) :
    let P : ℕ := ∏ k ∈ Finset.range r, bPrime k
    pNorm v (algebraMap ℚ (v.adicCompletion ℚ) (P : ℚ)) ≤ 1 ∧
      pNorm v (algebraMap ℚ (v.adicCompletion ℚ) ((P : ℚ))⁻¹) ≤ (2 : ℝ) ^ r := by
  classical
  intro P
  have hprod : pNorm v (algebraMap ℚ (v.adicCompletion ℚ) (P : ℚ)) =
      ∏ k ∈ Finset.range r, pNorm v (algebraMap ℚ (v.adicCompletion ℚ) (bPrime k : ℚ)) := by
    dsimp only [P]; push_cast
    induction r with
    | zero => simp [pNorm_one]
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, pNorm_mul, ih]
  have hle1 : pNorm v (algebraMap ℚ (v.adicCompletion ℚ) (P : ℚ)) ≤ 1 := by
    rw [hprod]
    refine Finset.prod_le_one (fun k _ => pNorm_nonneg v _) fun k _ => ?_
    rw [pNorm_prime v (bPrime_prime k)]
    split_ifs
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast (bPrime_prime k).one_lt.le)
    · exact le_rfl
  have hP0 : (P : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => (bPrime_prime k).ne_zero)
  have hmul : pNorm v (algebraMap ℚ (v.adicCompletion ℚ) (P : ℚ)) *
      pNorm v (algebraMap ℚ (v.adicCompletion ℚ) ((P : ℚ))⁻¹) = 1 := by
    rw [← pNorm_mul, ← map_mul, mul_inv_cancel₀ hP0, map_one, pNorm_one]
  refine ⟨hle1, ?_⟩
  by_cases hex : ∃ k ∈ Finset.range r, (Rat.HeightOneSpectrum.primesEquiv v).1 = bPrime k
  · rcases hex with ⟨k₀, hk₀, hvk₀⟩
    have hval : pNorm v (algebraMap ℚ (v.adicCompletion ℚ) (P : ℚ)) = (bPrime k₀ : ℝ)⁻¹ := by
      rw [hprod, Finset.prod_eq_single k₀]
      · rw [pNorm_prime v (bPrime_prime k₀), if_pos hvk₀]
      · intro k _ hne
        rw [pNorm_prime v (bPrime_prime k), if_neg]
        intro heq; exact hne (bPrime_strictMono.injective (heq.symm.trans hvk₀))
      · intro h; exact absurd hk₀ h
    rw [hval] at hmul
    have hpos : (0 : ℝ) < (bPrime k₀ : ℝ) := Nat.cast_pos.mpr (bPrime_prime k₀).pos
    have hinv : pNorm v (algebraMap ℚ (v.adicCompletion ℚ) ((P : ℚ))⁻¹) = (bPrime k₀ : ℝ) := by
      have := congrArg ((bPrime k₀ : ℝ) * ·) hmul
      simpa [← mul_assoc, mul_inv_cancel₀ hpos.ne'] using this
    rw [hinv]
    have hpow : bPrime k₀ ≤ 2 ^ r :=
      le_trans (bPrime_le_pow k₀)
        (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt (Finset.mem_range.mp hk₀)))
    exact_mod_cast hpow
  · push Not at hex
    have hval : pNorm v (algebraMap ℚ (v.adicCompletion ℚ) (P : ℚ)) = 1 := by
      rw [hprod]
      refine Finset.prod_eq_one fun k hk => ?_
      rw [pNorm_prime v (bPrime_prime k), if_neg (hex k hk)]
    rw [hval, one_mul] at hmul
    rw [hmul]
    exact one_le_pow₀ (by norm_num)

lemma archNorm_one : archNorm 1 = 1 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun p _ => ?_
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp
  · have h := entry_le_archNorm 1 0 0
    simpa using h

lemma fCounter_not_slowlyIncreasing2 : ¬ SlowlyIncreasing2 fCounter := by
  rintro ⟨C, N, hC, hN, hbound⟩
  have hpow_bound : ∀ r : ℕ,
      ((∏ k ∈ Finset.range r, bPrime k : ℕ) : ℝ) ≤ C * ((2 : ℝ) ^ N) ^ r := by
    intro r
    let P : ℕ := ∏ k ∈ Finset.range r, bPrime k
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => (bPrime_prime k).ne_zero
    let x : GL2 FiniteAdeleQ :=
      Matrix.GeneralLinearGroup.map (algebraMap ℚ FiniteAdeleQ) (diagInvGL2 P hP0)
    let g : GL2 AdeleQ := gl2FiniteToAdele x
    have hpw : ∀ w : PlaceQ, placeNorm w g ≤ (2 : ℝ) ^ r := fun w => by
      cases w with
      | none =>
        simp only [placeNorm, g, gl2AdeleEquiv_fin, archNorm_one]
        exact one_le_pow₀ (by norm_num)
      | some v =>
        simp only [placeNorm, g, gl2AdeleEquiv_fin]
        have ⟨ha, hb⟩ := pNorm_bPrime_prod v r
        have h1r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        refine Finset.sup'_le _ _ fun p _ => ?_
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j
        · exact max_le hb (le_trans ha h1r)
        · change max (pNorm v 0) (pNorm v 0) ≤ _; simp [pNorm]
        · change max (pNorm v 0) (pNorm v 0) ≤ _; simp [pNorm]
        · change max (pNorm v 1) (pNorm v 1) ≤ _; simp [pNorm_one, h1r]
    have hsup_le : (⨆ w : PlaceQ, placeNorm w g) ≤ (2 : ℝ) ^ r := ciSup_le hpw
    have hbdd : BddAbove (Set.range fun w : PlaceQ => placeNorm w g) := by
      refine ⟨(2 : ℝ) ^ r, ?_⟩; rintro _ ⟨w, rfl⟩; exact hpw w
    have hsup_nn : 0 ≤ ⨆ w : PlaceQ, placeNorm w g :=
      le_trans (by simp [placeNorm, g, gl2AdeleEquiv_fin, archNorm_one])
        (le_ciSup hbdd (none : PlaceQ))
    have hfg : ‖fCounter g‖ = (P : ℝ) := by
      rw [norm_fCounter, adeleDetNorm, gl2AdeleEquiv_fin]
      simp only [Units.val_one, Matrix.det_one, abs_one, one_mul, finDetNorm]
      let uP : ℚˣ := Units.mk0 (P : ℚ) (Nat.cast_ne_zero.mpr hP0)
      have hdet : Matrix.GeneralLinearGroup.det x =
          (Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom uP)⁻¹ :=
        Units.ext (by
          change x.1.det = algebraMap ℚ FiniteAdeleQ ((P : ℚ))⁻¹
          simp [x, diagInvGL2])
      rw [hdet]
      have hmul := finIdeleNorm_mul
        (Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom uP)
        (Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom uP)⁻¹
      rw [mul_inv_cancel, finIdeleNorm_one, finIdeleNorm_nat P hP0] at hmul
      have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP0)
      have := congrArg ((P : ℝ) * ·) hmul
      have h' : (P : ℝ) = finIdeleNorm ((Units.map (algebraMap ℚ FiniteAdeleQ).toMonoidHom uP)⁻¹) := by
        simpa [← mul_assoc, mul_inv_cancel₀ hPpos.ne'] using this
      exact h'.symm
    have hb := hbound g
    rw [hfg] at hb
    refine le_trans hb ?_
    have hrpow : (⨆ w : PlaceQ, placeNorm w g) ^ N ≤ ((2 : ℝ) ^ r) ^ N :=
      Real.rpow_le_rpow hsup_nn hsup_le hN.le
    have heq : ((2 : ℝ) ^ r) ^ N = ((2 : ℝ) ^ N) ^ r := by
      rw [← Real.rpow_natCast 2 r, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hrpow hC.le
  let M : ℕ := max 1 (Nat.ceil ((2 : ℝ) ^ N))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have h2N_le : (2 : ℝ) ^ N ≤ (M : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil ((2 : ℝ) ^ N)))
  let K : ℝ := C * (M : ℝ) ^ (2 * M)
  let m : ℕ := Nat.ceil K + 1
  have hprod_ge : ((2 * M : ℕ) : ℝ) ^ m ≤
      ((∏ k ∈ Finset.range (2 * M + m), bPrime k : ℕ) : ℝ) := by
    have hnat : (2 * M) ^ m ≤ ∏ k ∈ Finset.range (2 * M + m), bPrime k := by
      rw [Finset.prod_range_add]
      have h1 : 1 ≤ ∏ k ∈ Finset.range (2 * M), bPrime k :=
        Nat.one_le_iff_ne_zero.mpr
          (Finset.prod_ne_zero_iff.mpr fun k _ => (bPrime_prime k).ne_zero)
      have h2 : (2 * M) ^ m ≤ ∏ k ∈ Finset.range m, bPrime (2 * M + k) := by
        calc (2 * M) ^ m = ∏ _k ∈ Finset.range m, (2 * M) := by simp
          _ ≤ ∏ k ∈ Finset.range m, bPrime (2 * M + k) :=
            Finset.prod_le_prod' fun k _ => le_trans (by omega) (bPrime_ge (2 * M + k))
      calc (2 * M) ^ m = 1 * (2 * M) ^ m := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul h1 h2
    exact_mod_cast hnat
  have hup : ((∏ k ∈ Finset.range (2 * M + m), bPrime k : ℕ) : ℝ) ≤ K * (M : ℝ) ^ m := by
    refine le_trans (hpow_bound (2 * M + m)) ?_
    have hp : ((2 : ℝ) ^ N) ^ (2 * M + m) ≤ (M : ℝ) ^ (2 * M + m) :=
      pow_le_pow_left₀ (by positivity) h2N_le _
    calc C * ((2 : ℝ) ^ N) ^ (2 * M + m) ≤ C * (M : ℝ) ^ (2 * M + m) :=
          mul_le_mul_of_nonneg_left hp hC.le
      _ = K * (M : ℝ) ^ m := by simp only [K, pow_add]; ring
  have hcomb : (2 : ℝ) ^ m * (M : ℝ) ^ m ≤ K * (M : ℝ) ^ m := by
    have : ((2 * M : ℕ) : ℝ) ^ m = (2 : ℝ) ^ m * (M : ℝ) ^ m := by push_cast; rw [mul_pow]
    rw [← this]; exact le_trans hprod_ge hup
  have h2m_le : (2 : ℝ) ^ m ≤ K := le_of_mul_le_mul_right hcomb (pow_pos hM_pos m)
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hK_lt : K < (m : ℝ) := by
    dsimp only [m]; push_cast; linarith [Nat.le_ceil K]
  linarith

theorem disproof_main :
    ¬ (∀ f : GL2 AdeleQ → ℂ,
        IsLeftGL2QInvariant f →
        IsRightKFinite f →
        IsAdelicSmooth f →
        IsZFinite f →
        ((SlowlyIncreasing1 f ↔ SlowlyIncreasing2 f) ∧
         (SlowlyIncreasing2 f ↔ SlowlyIncreasing3 f))) := by
  intro h
  have heq := h fCounter fCounter_leftInvariant fCounter_rightKFinite fCounter_smooth
    fCounter_zFinite
  exact fCounter_not_slowlyIncreasing2 (heq.1.mp fCounter_slowlyIncreasing1)

end OMA.Mo444172Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444172.main) :=
  OMA.Mo444172Proof.disproof_main
