import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Spence’s positive projective pair for odd prime powers. Square representatives make the projective quadratic character periodic. -/

open scoped BigOperators
namespace HadamardResearch.GoethalsSeidel
variable {G : Type*} [AddCommGroup G] [Fintype G]

def pacf (a : G → ℝ) (t : G) : ℝ := ∑ z, a z * a (z + t)

end HadamardResearch.GoethalsSeidel

namespace HadamardResearch.SpenceRDS
section Character

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

def character (x : F) : ℝ := (quadraticChar F x : ℝ)

def delta (x : F) : ℝ := if x = 0 then 1 else 0

end Character
end HadamardResearch.SpenceRDS

/-
# Linear forms for Spence's relative difference sets

A scalar multiple of the argument preserves the kernel of an `F`-linear
functional. A nonscalar multiplier gives an independent functional, so every
pair of values has exactly `|F|` preimages in a cubic extension.
-/

open scoped BigOperators

namespace HadamardResearch.SpenceRDS

section LinearFibers

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

private def fiberEquiv (L : V →ₗ[F] W) (x : V) (y : W) (hx : L x = y) :
    L.ker ≃ {v : V // L v = y} where
  toFun v := ⟨(v : V) + x, by simp [LinearMap.mem_ker.mp v.property, hx]⟩
  invFun v := ⟨(v : V) - x, by simp [LinearMap.mem_ker, v.property, hx]⟩
  left_inv v := Subtype.ext (add_sub_cancel_right (v : V) x)
  right_inv v := Subtype.ext (sub_add_cancel (v : V) x)

/-- Sum any function after composition with a surjective linear map on finite spaces. -/
theorem sum_linear_fibers [Fintype V] [Fintype W] (L : V →ₗ[F] W)
    (surj : Function.Surjective L) (f : W → ℝ) :
    (∑ v : V, f (L v)) = (Nat.card L.ker : ℝ) * ∑ w : W, f w := by
  classical
  let e := Equiv.sigmaFiberEquiv (fun v : V => L v)
  have count (w : W) : Fintype.card {v : V // L v = w} = Nat.card L.ker := by
    obtain ⟨v, hv⟩ := surj w
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (fiberEquiv L v w hv)).symm
  rw [← e.sum_comp (fun v => f (L v)), Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hf (v : {v : V // L v = w}) : f (L (e ⟨w,v⟩)) = f w := congrArg f v.property
  rw [Finset.sum_congr rfl (fun v _ => hf v), Finset.sum_const, Finset.card_univ,
    count, nsmul_eq_mul]

end LinearFibers

section Cubic

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The two linear functionals whose fibers determine the relative differences. -/
def linearPair (L : K →ₗ[F] F) (u : K) : K →ₗ[F] F × F :=
  L.prod (L.comp (LinearMap.mulLeft F u))

/-- Multiplication by a nonscalar element makes the two forms independent. -/
theorem linearPair_surjective (L : K →ₗ[F] F) (hL : L ≠ 0) (u : K)
    (hu : ∀ c : F, u ≠ algebraMap F K c) : Function.Surjective (linearPair L u) := by
  obtain ⟨x, hx⟩ : ∃ x : K, L x ≠ 0 := by
    by_contra! h
    apply hL
    ext v
    simpa using h v
  let x₀ : K := (L x)⁻¹ • x
  have h₀ : L x₀ = 1 := by simp [x₀, hx]
  let c : F := L (u*x₀)
  obtain ⟨y, hy, hyu⟩ : ∃ y : K, L y = 0 ∧ L (u*y) ≠ 0 := by
    by_contra! hn
    have hdep (v : K) : L (u*v) = L v * c := by
      have hd := hn (v - L v • x₀) (by simp [h₀])
      rwa [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hd
    have hz (v : K) : L ((u - algebraMap F K c) * v) = 0 := by
      rw [sub_mul, map_sub, ← Algebra.smul_def, map_smul, smul_eq_mul, hdep, mul_comm c, sub_self]
    have hbad := hz ((u - algebraMap F K c)⁻¹ * x)
    rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (hu c)), one_mul] at hbad
    exact hx hbad
  rintro ⟨a,b⟩
  refine ⟨a • x₀ + ((b - a*c) / L (u*y)) • y, ?_⟩
  change (L _, L (u * _)) = (a,b)
  apply Prod.ext
  · simp [h₀, hy]
  · simp only [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul,
      div_mul_cancel₀ _ hyu]
    change a*c + (b - a*c) = b
    ring

variable [Fintype F] [Fintype K] [FiniteDimensional F K]

/-- A function of the two values of a nonscalar pair sums with multiplicity `|F|`
in a degree-three extension. -/
theorem sum_cubic_linear_pair (L : K →ₗ[F] F) (hL : L ≠ 0) (u : K)
    (hu : ∀ c : F, u ≠ algebraMap F K c) (dim : Module.finrank F K = 3)
    (f : F × F → ℝ) :
    (∑ x : K, f (L x, L (u*x))) = (Fintype.card F : ℝ) * ∑ p : F × F, f p := by
  classical
  let P := linearPair L u
  have hs : Function.Surjective P := linearPair_surjective L hL u hu
  change (∑ x, f (P x)) = _
  rw [sum_linear_fibers P hs]
  have hdim := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_prod, Module.finrank_self,
    dim] at hdim
  have hd : Module.finrank F P.ker = 1 := by omega
  have hc : Nat.card P.ker = Fintype.card F := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hd, pow_one]
  rw [hc]

end Cubic

end HadamardResearch.SpenceRDS

/-
# The two projective sign rows in Spence's construction

Choose multiplicative representatives of the lines over the base field. A
nonzero linear form gives a ternary character row and a disjoint indicator of
its zeros. Their sum and difference are signs. For a nontrivial shift, joint
linear fibers give correlations `0` and `1`, respectively.
-/

open scoped BigOperators

namespace HadamardResearch.SpenceRDS

open GoethalsSeidel

section ProjectiveCoordinates

variable {F K G : Type} [Field F] [Field K] [Algebra F K] [AddCommGroup G]

/-- A subgroup of unit representatives for the projective lines over `F`. -/
structure ProjectiveCoordinates where
  units : Multiplicative G →* Kˣ
  bijective : Function.Bijective fun p : Fˣ × G =>
    Units.map (algebraMap F K).toMonoidHom p.1 * units (Multiplicative.ofAdd p.2)

/-- Representatives that multiply up to scalar squares. This does not require
the scalar subgroup to have a group complement. -/
structure ProjectiveSection where
  units : G → Kˣ
  zero : units 0 = 1
  product : ∀ x t, ∃ s : Fˣ, units t * units x =
    Units.map (algebraMap F K).toMonoidHom (s^2) * units (x+t)
  bijective : Function.Bijective fun p : Fˣ × G =>
    Units.map (algebraMap F K).toMonoidHom p.1 * units p.2

def ProjectiveCoordinates.toSection
    (r : ProjectiveCoordinates (F := F) (K := K) (G := G)) :
    ProjectiveSection (F := F) (K := K) (G := G) where
  units x := r.units (Multiplicative.ofAdd x)
  zero := map_one r.units
  product x t := ⟨1, by
    change r.units (Multiplicative.ofAdd t) * r.units (Multiplicative.ofAdd x) =
      Units.map (algebraMap F K).toMonoidHom ((1 : Fˣ)^2) *
        r.units (Multiplicative.ofAdd x * Multiplicative.ofAdd t)
    simp [map_mul, mul_comm]⟩
  bijective := r.bijective

variable (r : ProjectiveSection (F := F) (K := K) (G := G))

def ProjectiveSection.point (x : G) : K := r.units x

theorem ProjectiveSection.nonscalar {t : G} (ht : t ≠ 0) (a : F) :
    r.point t ≠ algebraMap F K a := by
  intro h
  have ha : a ≠ 0 := by
    rintro rfl
    exact (r.units t).ne_zero (h.trans (map_zero _))
  have e : (1, t) = ((Units.mk0 a ha : Fˣ), (0 : G)) := r.bijective.injective (by
    apply Units.ext
    simpa [ProjectiveSection.point, r.zero] using h)
  exact ht (congrArg Prod.snd e)

private noncomputable def unitsOptionEquiv : Option Kˣ ≃ K :=
  Equiv.ofBijective (fun | none => 0 | some u => (u : K)) (by
    constructor
    · rintro (_ | u) (_ | v) h
      · rfl
      · exact (v.ne_zero h.symm).elim
      · exact (u.ne_zero h).elim
      · exact congrArg some (Units.ext h)
    · intro x
      by_cases hx : x = 0
      · exact ⟨none, hx.symm⟩
      · exact ⟨some (Units.mk0 x hx), rfl⟩)

variable [Fintype F] [Fintype K] [Fintype G]

private theorem sum_projective_section (L : K →ₗ[F] F) (t : G) (f : F → F → ℝ)
    (hf : ∀ a : F, a ≠ 0 → ∀ x y : F, f (a*x) (a*y) = f x y)
    (hs : ∀ (s : Fˣ) (x y : F), f x ((s : F)^2*y) = f x y) :
    (∑ v : K, f (L v) (L (r.point t * v))) = f 0 0 +
      ((Fintype.card F - 1 : ℕ) : ℝ) * ∑ x : G, f (L (r.point x)) (L (r.point (x+t))) := by
  classical
  let e : Fˣ × G ≃ Kˣ := Equiv.ofBijective _ r.bijective
  have scale (a : Fˣ) (x : G) :
      f (L (e (a,x))) (L (r.point t * (e (a,x) : K))) =
        f (L (r.point x)) (L (r.point (x+t))) := by
    change f (L (algebraMap F K (a : F) * r.point x))
      (L (r.point t * (algebraMap F K (a : F) * r.point x))) = _
    obtain ⟨s, hs₀⟩ := r.product x t
    have hh : r.point t * r.point x = algebraMap F K ((s : F)^2) * r.point (x+t) :=
      congrArg Units.val hs₀
    rw [show r.point t * (algebraMap F K (a : F) * r.point x) =
      algebraMap F K (a : F) * (algebraMap F K ((s : F)^2) * r.point (x+t)) by
        rw [← hh]; ring]
    rw [← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hf _ a.ne_zero, hs]
  rw [← (unitsOptionEquiv (K := K)).sum_comp (fun v => f (L v) (L (r.point t * v))),
    Fintype.sum_option]
  change f (L 0) (L (r.point t * 0)) + (∑ u : Kˣ, f (L u) (L (r.point t * u))) = _
  rw [mul_zero, map_zero, ← e.sum_comp (fun u : Kˣ => f (L u) (L (r.point t * u))),
    Fintype.sum_prod_type]
  simp only [scale, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_units]

variable [DecidableEq F] [DecidableEq G] [FiniteDimensional F K]

include r in
/-- The two signs obtained from projective quadratic-character values have
constant combined off-peak autocorrelation `2`. -/
theorem projective_rows_of_section (L : K →ₗ[F] F) (hL : L ≠ 0)
    (dim : Module.finrank F K = 3)
    (hF : ringChar F ≠ 2) :
    ∃ a b : G → ℝ, (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
      ∀ t, pacf a t + pacf b t = if t = 0 then 2 * (Fintype.card G : ℝ) else 2 := by
  let c (x : G) : ℝ := character F (L (r.point x))
  let z (x : G) : ℝ := delta F (L (r.point x))
  have signs (x : G) : (c x = 0 ∧ z x = 1) ∨ ((c x = 1 ∨ c x = -1) ∧ z x = 0) := by
    by_cases hx : L (r.point x) = 0
    · exact Or.inl (by simp [c, z, character, delta, hx])
    · refine Or.inr ⟨?_, by simp [z, delta, hx]⟩
      rcases quadraticChar_dichotomy hx with h | h
      · left
        unfold c character
        exact_mod_cast h
      · right
        unfold c character
        exact_mod_cast h
  refine ⟨fun x => c x + z x, fun x => c x - z x, ?_, ?_, ?_⟩
  · intro x
    rcases signs x with ⟨h₁,h₂⟩ | ⟨h₁ | h₁,h₂⟩ <;> simp [h₁,h₂]
  · intro x
    rcases signs x with ⟨h₁,h₂⟩ | ⟨h₁ | h₁,h₂⟩ <;> simp [h₁,h₂]
  intro t
  have polar : pacf (fun x => c x + z x) t + pacf (fun x => c x - z x) t =
      2 * (pacf c t + pacf z t) := by
    simp only [pacf, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [polar]
  by_cases ht : t = 0
  · subst t
    have hs (x : G) : c x * c x + z x * z x = 1 := by
      rcases signs x with ⟨h₁,h₂⟩ | ⟨h₁ | h₁,h₂⟩ <;> simp [h₁,h₂]
    simp [pacf, ← Finset.sum_add_distrib, hs]
  have sumχ : (∑ x : F, character F x) = 0 := by
    unfold character
    exact_mod_cast quadraticChar_sum_zero hF
  have sumδ : (∑ x : F, delta F x) = 1 := by simp [delta]
  have weightedχ (a : F) (ha : a ≠ 0) (x y : F) :
      character F (a*x) * character F (a*y) = character F x * character F y := by
    have hs : (character F a)^2 = 1 := by
      unfold character
      exact_mod_cast quadraticChar_sq_one ha
    have hm (t : F) : character F (a*t) = character F a * character F t := by
      simp [character, map_mul]
    rw [hm, hm]
    calc
      _ = (character F a)^2 * (character F x * character F y) := by ring
      _ = _ := by rw [hs, one_mul]
  have weightedδ (a : F) (ha : a ≠ 0) (x y : F) :
      delta F (a*x) * delta F (a*y) = delta F x * delta F y := by
    simp [delta, mul_eq_zero, ha]
  have sqχ (s : Fˣ) (x y : F) :
      character F x * character F ((s : F)^2*y) = character F x * character F y := by
    unfold character
    rw [map_mul, quadraticChar_sq_one' s.ne_zero, one_mul]
  have sqδ (s : Fˣ) (x y : F) :
      delta F x * delta F ((s : F)^2*y) = delta F x * delta F y := by
    simp [delta, mul_eq_zero, s.ne_zero]
  have hc₁ := sum_projective_section r L t (fun x y => character F x * character F y) weightedχ sqχ
  have hz₁ := sum_projective_section r L t (fun x y => delta F x * delta F y) weightedδ sqδ
  have hc₂ := sum_cubic_linear_pair L hL (r.point t) (r.nonscalar ht) dim
    (fun p => character F p.1 * character F p.2)
  have hz₂ := sum_cubic_linear_pair L hL (r.point t) (r.nonscalar ht) dim
    (fun p => delta F p.1 * delta F p.2)
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, sumχ, sumδ,
    mul_zero, mul_one] at hc₂ hz₂
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hcardReal : (1 : ℝ) < Fintype.card F := by exact_mod_cast hcard
  have hcoef : (Fintype.card F : ℝ) - 1 ≠ 0 := (sub_pos.mpr hcardReal).ne'
  have hχ : pacf c t = 0 := by
    rw [hc₂] at hc₁
    have hz : character F 0 = 0 := by simp [character]
    simp only [hz, zero_add, Nat.cast_sub hcard.le, Nat.cast_one,
      Finset.sum_const_zero, mul_zero] at hc₁
    exact (mul_eq_zero.mp hc₁.symm).resolve_left hcoef
  have hδ : pacf z t = 1 := by
    rw [hz₂] at hz₁
    have hzero : delta F 0 = 1 := by simp [delta]
    simp only [hzero, one_mul, Nat.cast_sub hcard.le, Nat.cast_one] at hz₁
    change (Fintype.card F : ℝ) = 1 + ((Fintype.card F : ℝ) - 1) * pacf z t at hz₁
    apply mul_left_cancel₀ hcoef
    rw [mul_one]
    linarith
  simp [hχ, hδ, ht]

omit r in
theorem projective_rows (p : ProjectiveCoordinates (F := F) (K := K) (G := G))
    (L : K →ₗ[F] F) (hL : L ≠ 0) (dim : Module.finrank F K = 3) (hF : ringChar F ≠ 2) :
    ∃ a b : G → ℝ, (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
      ∀ t, pacf a t + pacf b t = if t = 0 then 2 * (Fintype.card G : ℝ) else 2 :=
  projective_rows_of_section p.toSection L hL dim hF

end ProjectiveCoordinates

end HadamardResearch.SpenceRDS

namespace HadamardResearch.SpenceRDS

section Cubic

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [FiniteDimensional F K]

omit [Fintype K] in
theorem cubic_units_card {k : ℕ}
    (hk : k = (Fintype.card F)^2 + Fintype.card F + 1)
    (dim : Module.finrank F K = 3) : Nat.card Kˣ = (Fintype.card F - 1)*k := by
  rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := F), dim,
    Nat.card_eq_fintype_card, hk]
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  change q^3 - 1 = (q-1)*(q^2+q+1)
  rw [Nat.sub_mul, one_mul]
  have h : q*(q^2+q+1) = q^3+(q^2+q) := by ring
  rw [h]
  omega

end Cubic

/-- Instantiate a cubic finite-field extension with the specified odd base-field size. -/
theorem with_odd_cubic_extension {q : ℕ} {P : Prop} (power : IsPrimePow q) (odd : Odd q)
    (h : ∀ (F K : Type) [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]
      [FiniteDimensional F K], Fintype.card F = q → Module.finrank F K = 3 →
      ringChar F ≠ 2 → P) : P := by
  obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff _).mp power
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p a
  let K := GaloisField p (a * 3)
  have dimF : Module.finrank (ZMod p) F = a := GaloisField.finrank p ha.ne'
  have dimK : Module.finrank (ZMod p) K = a*3 := GaloisField.finrank p (by omega)
  obtain ⟨emb⟩ : Nonempty (F →ₐ[ZMod p] K) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by rw [dimF, dimK]; exact dvd_mul_right a 3)
  algebraize [emb.toRingHom]
  classical
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  let : FiniteDimensional F K := inferInstance
  have dim : Module.finrank F K = 3 := by
    have ht := Module.finrank_mul_finrank (ZMod p) F K
    rw [dimF, dimK] at ht
    exact Nat.eq_of_mul_eq_mul_left ha ht
  have card : Fintype.card F = p^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p a ha.ne'
  have oddChar : ringChar F ≠ 2 := by
    intro h
    have he := FiniteField.even_card_of_char_two h
    rw [card] at he
    exact (Nat.not_odd_iff.mpr he) odd
  exact h F K card dim oddChar

end HadamardResearch.SpenceRDS

/-
# Spence's positive projective pair at composite indices

The projective unit quotient has odd order. Lift the unique square root of
each quotient element, then square the lift. The resulting representatives
multiply up to squares of base-field units, which preserve the trace signs.
This supplies the positive pair in Spence's construction even if the scalar
units have no group complement.
-/

namespace HadamardResearch.SpenceRDS

open GoethalsSeidel

section Representatives

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [FiniteDimensional F K]

/-- Select square representatives for all lines in an odd-order projective quotient. -/
noncomputable def cubicSquareSection {k : ℕ}
    (hk : k = (Fintype.card F)^2 + Fintype.card F + 1) (odd : Odd k)
    (dim : Module.finrank F K = 3) : ProjectiveSection (F := F) (K := K) (G := ZMod k) := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hqsub : 0 < q-1 := by omega
  let scalar : Fˣ →* Kˣ := Units.map (algebraMap F K).toMonoidHom
  have scalar_inj : Function.Injective scalar := by
    intro a b h
    exact Units.ext ((algebraMap F K).injective (congrArg Units.val h))
  have scalar_card : Nat.card scalar.range = q-1 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective scalar_inj).toEquiv, Nat.card_units,
      Nat.card_eq_fintype_card]
  let Q := Kˣ ⧸ scalar.range
  let π : Kˣ →* Q := QuotientGroup.mk' scalar.range
  have surj : Function.Surjective π := QuotientGroup.mk'_surjective scalar.range
  have cardK : Nat.card Kˣ = (q-1)*k := cubic_units_card hk dim
  have cardQ : Nat.card Q = k := by
    have h := scalar.range.card_mul_index
    rw [scalar_card, cardK] at h
    exact Nat.eq_of_mul_eq_mul_left hqsub h
  let : IsCyclic Q := isCyclic_of_surjective π surj
  have cyclic := IsCyclic.exists_generator (α := Q)
  let e : Multiplicative (ZMod k) ≃* Q :=
    zmodMulEquivOfGenerator (Classical.choose_spec cyclic) cardQ
  have coprime : (Nat.card Q).Coprime 2 := by
    rw [cardQ, Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    exact fun h => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr h)
  have squareBij : Function.Bijective (fun y : Q => y^2) :=
    Nat.Coprime.pow_left_bijective coprime
  let lift₀ (y : Q) : Kˣ := Classical.choose (surj y)
  have lift₀_apply (y : Q) : π (lift₀ y) = y := Classical.choose_spec (surj y)
  let lift (y : Q) : Kˣ := lift₀ y / lift₀ 1
  have lift_apply (y : Q) : π (lift y) = y := by simp [lift, lift₀_apply]
  let root (x : ZMod k) : Q := Classical.choose (squareBij.surjective (e (Multiplicative.ofAdd x)))
  have root_sq (x : ZMod k) : root x^2 = e (Multiplicative.ofAdd x) :=
    Classical.choose_spec (squareBij.surjective (e (Multiplicative.ofAdd x)))
  let u (x : ZMod k) : Kˣ := lift (root x)
  have u_image (x : ZMod k) : π (u x ^ 2) = e (Multiplicative.ofAdd x) := by
    simpa only [map_pow, u, lift_apply] using root_sq x
  have scalar_image (a : Fˣ) : π (scalar a) = 1 :=
    (QuotientGroup.eq_one_iff (scalar a)).mpr ⟨a,rfl⟩
  refine ⟨fun x => u x ^ 2, ?_, ?_, ?_⟩
  · have root_zero : root 0 = 1 := squareBij.injective (by rw [root_sq]; simp)
    simp [u, root_zero, lift]
  · intro x t
    let w := u t * u x / u (x+t)
    have w_sq : π (w^2) = 1 := by
      simp only [w, div_pow, mul_pow, map_div, map_mul, u_image]
      rw [← map_mul]
      change e (Multiplicative.ofAdd (t+x)) / e (Multiplicative.ofAdd (x+t)) = 1
      simp [add_comm t x]
    have w_image : π w = 1 := squareBij.injective (by rw [← map_pow, one_pow]; exact w_sq)
    have w_scalar := (QuotientGroup.eq_one_iff w).mp w_image
    obtain ⟨a, ha⟩ := w_scalar
    refine ⟨a, ?_⟩
    change u t^2 * u x^2 = scalar (a^2) * u (x+t)^2
    calc
      _ = (u t * u x)^2 := (mul_pow _ _ _).symm
      _ = (w * u (x+t))^2 := by
        change (u t * u x)^2 = (u t * u x / u (x+t) * u (x+t))^2
        simp
      _ = _ := by rw [mul_pow, map_pow, ha]
  · apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨a,x⟩ ⟨b,y⟩ h
      change scalar a * u x^2 = scalar b * u y^2 at h
      have hxy := congrArg π h
      simp only [map_mul, scalar_image, one_mul, u_image] at hxy
      have h' := Multiplicative.ofAdd.injective (e.injective hxy)
      subst y
      exact Prod.ext (scalar_inj (mul_right_cancel h)) rfl
    · rw [Nat.card_prod, Nat.card_units, Nat.card_eq_fintype_card (α := F), Nat.card_zmod,
        cardK]

end Representatives

/-- The positive Spence pair is available for every odd prime power, with no
primality condition on its projective index. -/
theorem positive_projective_pair {q : ℕ} (power : IsPrimePow q) (odd : Odd q) :
    let k := q^2+q+1
    ∃ a b : ZMod k → ℝ,
      (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
      ∀ t, pacf a t + pacf b t = if t = 0 then 2 * (k : ℝ) else 2 := by
  let k := q^2+q+1
  have : NeZero k := ⟨by dsimp [k]; omega⟩
  have oddk : Odd k := by
    have h := Nat.odd_iff.mp odd
    exact Nat.odd_iff.mpr (by simp [k, Nat.add_mod, Nat.pow_mod, h])
  apply with_odd_cubic_extension power odd
  intro F K _ _ _ _ _ _ card dim oddChar
  classical
  let r := cubicSquareSection (K := K) (k := k) (by rw [card]) oddk dim
  obtain ⟨a,b,ha,hb,h⟩ := projective_rows_of_section r (Algebra.trace F K)
    (Algebra.trace_ne_zero F K) dim oddChar
  refine ⟨a,b,ha,hb,?_⟩
  simpa only [ZMod.card] using h

end HadamardResearch.SpenceRDS

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q power odd
  exact HadamardResearch.SpenceRDS.positive_projective_pair power odd
