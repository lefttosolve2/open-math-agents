import OMAStatements.S_mo_321792
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Disproof of MathOverflow 321792

We construct a counterexample showing that the category of finite-dimensional continuous semilinear
`K`-representations of a profinite group `G` acting faithfully and continuously on a complete
discrete valuation ring `R` with finite residue field (and fraction field `K = Frac(R)`) need not
be semisimple:

* `G = ℤ₂` is the profinite group of `2`-adic integers `lim_n (ℤ / 2^n ℤ)`.
* `R = 𝔽₂⟦X⟧` is the complete discrete valuation ring of formal power series over `𝔽₂`, with finite
  residue field `𝔽₂` and `(X)`-adic topology, and `K = 𝔽₂((X))` is its local fraction field.
* The topological generator `γ` of `ℤ₂` acts by the continuous substitution automorphism
  `γ(X) = X + X^2`. In characteristic `2`, `γ^(2^k)(X) = X + X^(2^(2^k))` for every `k ≥ 0`, so the
  action extends faithfully and continuously to `ℤ₂` on `R` and on `K`.
* There is a unique continuous additive `1`-cocycle `c : ℤ₂ → K` with `c(γ) = X⁻¹`, because
  `c(γ^2) = X⁻¹ + (X + X^2)⁻¹ = (1 + X)⁻¹ ∈ R` and `c(γ^(2^k)) ∈ X^(2^(2^(k-1))) R` for all `k ≥ 2`.
* Since `d(X + X^2) = dX` in characteristic `2`, the formal residue `coeff (-1)` satisfies
  `coeff (-1) (γ(u) + u) = 0` for every `u ∈ K` (as `choose(2m, m) ≡ 0 (mod 2)` for all `m ≥ 1`),
  whereas `coeff (-1) (X⁻¹) = 1`; thus `c` is not a coboundary.
* The resulting `2`-dimensional continuous semilinear representation `V = K × K` with
  `g • (x, y) = (g(x) + c(g) g(y), g(y))` has an invariant line `W = K × {0}` admitting no
  `G`-stable `K`-linear complement.
-/

namespace Mo321792

open PowerSeries WithZero

/-! ### Part 1: The profinite group `Z2Grp` (multiplicative `2`-adic integers) -/

private lemma neZero_two_pow (k : ℕ) : NeZero (2 ^ k) :=
  ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩

private def z2Trans (n : ℕ) : ZMod (2 ^ (n + 1)) →+* ZMod (2 ^ n) :=
  ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))

/-- Multiplicative model of the profinite group `ℤ₂ = lim_n ℤ / 2^n ℤ`. -/
private structure Z2Grp : Type where
  toSeq : ∀ n : ℕ, ZMod (2 ^ n)
  compat : ∀ n : ℕ, z2Trans n (toSeq (n + 1)) = toSeq n

private lemma z2Grp_ext {a b : Z2Grp} (h : ∀ n, a.toSeq n = b.toSeq n) : a = b := by
  cases a; cases b
  simp only [Z2Grp.mk.injEq]
  exact funext h

private instance : Group Z2Grp where
  one := ⟨fun _ => 0, fun _ => map_zero _⟩
  mul a b := ⟨fun n => a.toSeq n + b.toSeq n, fun n => by
    rw [map_add, a.compat n, b.compat n]⟩
  inv a := ⟨fun n => -a.toSeq n, fun n => by
    rw [map_neg, a.compat n]⟩
  mul_assoc a b c := z2Grp_ext (fun n => add_assoc (a.toSeq n) (b.toSeq n) (c.toSeq n))
  one_mul a := z2Grp_ext (fun n => zero_add (a.toSeq n))
  mul_one a := z2Grp_ext (fun n => add_zero (a.toSeq n))
  inv_mul_cancel a := z2Grp_ext (fun n => neg_add_cancel (a.toSeq n))

private structure DiscZMod (n : ℕ) : Type where
  val : ZMod (2 ^ n)

private instance (n : ℕ) : TopologicalSpace (DiscZMod n) := ⊥
private instance (n : ℕ) : DiscreteTopology (DiscZMod n) := ⟨rfl⟩

private instance (n : ℕ) : Finite (DiscZMod n) :=
  let _ : NeZero (2 ^ n) := neZero_two_pow n
  Finite.of_injective DiscZMod.val (fun a b h => by cases a; cases b; exact congrArg _ h)

private def toDiscSeq (a : Z2Grp) : ∀ n : ℕ, DiscZMod n := fun n => ⟨a.toSeq n⟩

private instance : TopologicalSpace Z2Grp :=
  TopologicalSpace.induced toDiscSeq Pi.topologicalSpace

private lemma isInducing_toSeq : Topology.IsInducing toDiscSeq := ⟨rfl⟩

private lemma isEmbedding_toSeq : Topology.IsEmbedding toDiscSeq :=
  ⟨isInducing_toSeq, fun _ _ h => z2Grp_ext (fun n => congrArg DiscZMod.val (congrFun h n))⟩

private lemma continuous_toDiscSeq (n : ℕ) : Continuous (fun a : Z2Grp => toDiscSeq a n) :=
  (continuous_apply n).comp isInducing_toSeq.continuous

private instance : IsTopologicalGroup Z2Grp where
  continuous_mul := by
    rw [isInducing_toSeq.continuous_iff]
    refine continuous_pi (fun n => ?_)
    let addD : DiscZMod n × DiscZMod n → DiscZMod n := fun p => ⟨p.1.val + p.2.val⟩
    have hadd : Continuous addD := continuous_of_discreteTopology
    exact hadd.comp
      (Continuous.prodMk ((continuous_toDiscSeq n).comp continuous_fst)
        ((continuous_toDiscSeq n).comp continuous_snd))
  continuous_inv := by
    rw [isInducing_toSeq.continuous_iff]
    exact continuous_pi (fun n =>
      (continuous_of_discreteTopology (f := fun x : DiscZMod n => (⟨-x.val⟩ : DiscZMod n))).comp
        (continuous_toDiscSeq n))

private instance : T2Space Z2Grp :=
  isEmbedding_toSeq.t2Space

private instance : TotallyDisconnectedSpace Z2Grp :=
  ⟨fun s _ hsconn x hx y hy => by
    apply z2Grp_ext
    intro n
    have hsub : IsPreconnected ((fun a : Z2Grp => toDiscSeq a n) '' s) :=
      hsconn.image _ (continuous_toDiscSeq n).continuousOn
    exact congrArg DiscZMod.val
      (hsub.subsingleton ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)⟩

private instance : CompactSpace Z2Grp := by
  have hclosed : IsClosed (Set.range toDiscSeq) := by
    have heq : Set.range toDiscSeq =
        ⋂ n : ℕ, { s : ∀ k, DiscZMod k | z2Trans n (s (n + 1)).val = (s n).val } := by
      ext s
      simp only [Set.mem_range, Set.mem_iInter]
      refine ⟨fun ⟨a, ha⟩ n => ha ▸ a.compat n, fun h => ⟨⟨fun n => (s n).val, h⟩, ?_⟩⟩
      funext n
      change (⟨(s n).val⟩ : DiscZMod n) = s n
      cases s n
      rfl
    rw [heq]
    refine isClosed_iInter (fun n => ?_)
    have h1 : Continuous (fun s : ∀ k, DiscZMod k => (⟨z2Trans n (s (n + 1)).val⟩ : DiscZMod n)) :=
      (continuous_of_discreteTopology
        (f := fun x : DiscZMod (n + 1) => (⟨z2Trans n x.val⟩ : DiscZMod n))).comp
        (continuous_apply (n + 1))
    have heqset : { s : ∀ k, DiscZMod k | z2Trans n (s (n + 1)).val = (s n).val } =
        { s : ∀ k, DiscZMod k | (⟨z2Trans n (s (n + 1)).val⟩ : DiscZMod n) = s n } := by
      ext s
      exact ⟨fun h => (match s n, h with | ⟨_⟩, h => congrArg DiscZMod.mk h),
        fun h => congrArg DiscZMod.val h⟩
    rw [heqset]
    exact isClosed_eq h1 (continuous_apply n)
  have hce : Topology.IsClosedEmbedding toDiscSeq := ⟨isEmbedding_toSeq, hclosed⟩
  exact hce.compactSpace

private def z2OfNat (m : ℕ) : Z2Grp where
  toSeq n := (m : ZMod (2 ^ n))
  compat n := map_natCast (z2Trans n) m

private def z2Trunc (k : ℕ) (a : Z2Grp) : ℕ :=
  (a.toSeq k).val

private lemma z2Trunc_lt (k : ℕ) (a : Z2Grp) : z2Trunc k a < 2 ^ k := by
  let _ : NeZero (2 ^ k) := neZero_two_pow k
  exact ZMod.val_lt (a.toSeq k)

private lemma z2Trunc_compat {k m : ℕ} (hkm : k ≤ m) (a : Z2Grp) :
    ∃ q : ℕ, z2Trunc m a = z2Trunc k a + q * 2 ^ k := by
  have hmod_step : ∀ n : ℕ, z2Trunc (n + 1) a % 2 ^ n = z2Trunc n a := by
    intro n
    let _ : NeZero (2 ^ n) := neZero_two_pow n
    have hc := a.compat n
    rw [← ZMod.natCast_zmod_val (a.toSeq (n + 1)), map_natCast] at hc
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast (2 ^ n)] at hv
    exact hv
  have hmod : ∀ d : ℕ, z2Trunc (k + d) a % 2 ^ k = z2Trunc k a := by
    intro d
    induction d with
    | zero =>
      exact Nat.mod_eq_of_lt (z2Trunc_lt k a)
    | succ d ih =>
      rw [← Nat.add_assoc, ← ih, ← hmod_step (k + d),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_add_right k d))]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  refine ⟨z2Trunc (k + d) a / 2 ^ k, ?_⟩
  have hdm := Nat.mod_add_div (z2Trunc (k + d) a) (2 ^ k)
  rw [hmod d, mul_comm (2 ^ k)] at hdm
  exact hdm.symm

private lemma z2Trunc_mul (k : ℕ) (a b : Z2Grp) :
    ∃ q : ℕ, z2Trunc k a + z2Trunc k b = z2Trunc k (a * b) + q * 2 ^ k := by
  let _ : NeZero (2 ^ k) := neZero_two_pow k
  change ∃ q : ℕ, (a.toSeq k).val + (b.toSeq k).val =
    (a.toSeq k + b.toSeq k).val + q * 2 ^ k
  have hmod : (a.toSeq k + b.toSeq k).val = ((a.toSeq k).val + (b.toSeq k).val) % 2 ^ k :=
    ZMod.val_add (a.toSeq k) (b.toSeq k)
  refine ⟨((a.toSeq k).val + (b.toSeq k).val) / 2 ^ k, ?_⟩
  have hdm := Nat.mod_add_div ((a.toSeq k).val + (b.toSeq k).val) (2 ^ k)
  rw [← hmod, mul_comm (2 ^ k)] at hdm
  exact hdm.symm

private lemma z2Trunc_one (k : ℕ) : z2Trunc k (1 : Z2Grp) = 0 :=
  ZMod.val_zero

private lemma z2Trunc_ofNat_mod (k m : ℕ) : z2Trunc k (z2OfNat m) = m % 2 ^ k := by
  let _ : NeZero (2 ^ k) := neZero_two_pow k
  exact ZMod.val_natCast (2 ^ k) m

private lemma z2Trunc_ofNat_one {k : ℕ} (hk : 1 ≤ k) : z2Trunc k (z2OfNat 1) = 1 := by
  rw [z2Trunc_ofNat_mod]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hk))

private lemma isOpen_toSeq_eq (k : ℕ) (a : Z2Grp) :
    IsOpen { b : Z2Grp | b.toSeq k = a.toSeq k } := by
  have h : IsOpen ((fun b : Z2Grp => toDiscSeq b k) ⁻¹' ({toDiscSeq a k} : Set (DiscZMod k))) :=
    (isOpen_discrete _).preimage (continuous_toDiscSeq k)
  convert h using 1
  ext b
  simp [toDiscSeq]

/-! ### Part 2: Complete DVR `F2PS ≃ (ZMod 2)⟦X⟧` and fraction field `F2LS ≃ (ZMod 2)⸨X⸩` -/

private abbrev F2 : Type := ZMod 2

/-- Wrapper around `F2⟦X⟧` carrying the `(X)`-adic topology. -/
private structure F2PS : Type where
  val : PowerSeries F2

private lemma f2ps_ext {f g : F2PS} (h : f.val = g.val) : f = g := by
  cases f; cases g; exact congrArg F2PS.mk h

private def f2psEquiv : F2PS ≃ PowerSeries F2 where
  toFun f := f.val
  invFun f := ⟨f⟩
  left_inv f := by cases f; rfl
  right_inv _ := rfl

private noncomputable instance : CommRing F2PS := f2psEquiv.commRing

private noncomputable def f2psRingEquiv : F2PS ≃+* PowerSeries F2 := f2psEquiv.ringEquiv

private instance : IsDomain F2PS :=
  f2psRingEquiv.toMulEquiv.isDomain (PowerSeries F2)

private instance f2ps_dvr : IsDiscreteValuationRing F2PS :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing f2psRingEquiv.symm

private lemma f2ps_maxIdeal :
    IsLocalRing.maximalIdeal F2PS =
      Ideal.comap f2psRingEquiv.toRingHom (IsLocalRing.maximalIdeal (PowerSeries F2)) := by
  ext f
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_comap]
  exact not_congr (MulEquiv.isUnit_map f2psRingEquiv.toMulEquiv (x := f)).symm

private lemma mem_maxIdeal_pow_ps (n : ℕ) (f : PowerSeries F2) :
    f ∈ IsLocalRing.maximalIdeal (PowerSeries F2) ^ n ↔
      ∀ i < n, PowerSeries.coeff i f = 0 := by
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff]

private lemma mem_maxIdeal_pow_f2ps (n : ℕ) (f : F2PS) :
    f ∈ IsLocalRing.maximalIdeal F2PS ^ n ↔ ∀ i < n, PowerSeries.coeff i f.val = 0 := by
  rw [← mem_maxIdeal_pow_ps n f.val]
  have hpow : IsLocalRing.maximalIdeal F2PS ^ n =
      Ideal.comap f2psRingEquiv.toRingHom (IsLocalRing.maximalIdeal (PowerSeries F2) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      ext x
      rw [pow_succ, pow_succ, Ideal.mem_comap]
      have heq : Ideal.map f2psRingEquiv.toRingHom (IsLocalRing.maximalIdeal F2PS ^ n *
          IsLocalRing.maximalIdeal F2PS) =
          IsLocalRing.maximalIdeal (PowerSeries F2) ^ n *
            IsLocalRing.maximalIdeal (PowerSeries F2) := by
        rw [Ideal.map_mul, ih, f2ps_maxIdeal,
          Ideal.map_comap_of_surjective f2psRingEquiv.toRingHom f2psRingEquiv.surjective,
          Ideal.map_comap_of_surjective f2psRingEquiv.toRingHom f2psRingEquiv.surjective]
      rw [← heq]
      exact ⟨fun hx => Ideal.mem_map_of_mem _ hx, fun hx => by
        rcases (Ideal.mem_map_iff_of_surjective _ f2psRingEquiv.surjective).mp hx with ⟨y, hy, hyx⟩
        exact f2psRingEquiv.injective hyx ▸ hy⟩
  rw [hpow]
  rfl

private noncomputable instance : TopologicalSpace F2PS :=
  (IsLocalRing.maximalIdeal F2PS).adicTopology

private instance : IsTopologicalRing F2PS :=
  (IsLocalRing.maximalIdeal F2PS).nonarchimedean.toIsTopologicalRing

private lemma f2ps_isAdic : IsAdic (IsLocalRing.maximalIdeal F2PS) := rfl

private lemma f2ps_residue_finite : Finite (IsLocalRing.ResidueField F2PS) := by
  let φ : F2PS →+* F2 := (PowerSeries.constantCoeff (R := F2)).comp f2psRingEquiv.toRingHom
  have hφ : ∀ x : F2PS, φ x = PowerSeries.constantCoeff x.val := fun _ => rfl
  have hker : ∀ x ∈ IsLocalRing.maximalIdeal F2PS, φ x = 0 := by
    intro x hx
    have hx1 : x ∈ IsLocalRing.maximalIdeal F2PS ^ 1 := by rwa [pow_one]
    rw [hφ, ← PowerSeries.coeff_zero_eq_constantCoeff]
    exact (mem_maxIdeal_pow_f2ps 1 x).mp hx1 0 (by omega)
  let ψ : F2PS ⧸ IsLocalRing.maximalIdeal F2PS →+* F2 :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal F2PS) φ hker
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have h1 : x ∈ IsLocalRing.maximalIdeal F2PS ^ 1 := by
      rw [mem_maxIdeal_pow_f2ps]
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, ← hφ]
      exact hq
    rwa [pow_one] at h1
  exact Finite.of_injective ψ hinj

private lemma f2ps_isAdicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal F2PS) F2PS := by
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    apply f2ps_ext
    ext i
    have h1 : x ∈ IsLocalRing.maximalIdeal F2PS ^ (i + 1) := by
      simpa [SModEq.zero] using hx (i + 1)
    change PowerSeries.coeff i x.val = PowerSeries.coeff i 0
    rw [map_zero]
    exact (mem_maxIdeal_pow_f2ps (i + 1) x).mp h1 i (by omega)
  · intro f hf
    refine ⟨⟨PowerSeries.mk (fun i => PowerSeries.coeff i (f (i + 1)).val)⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, mem_maxIdeal_pow_f2ps]
    intro i hi
    have hsub : f n - f (i + 1) ∈ IsLocalRing.maximalIdeal F2PS ^ (i + 1) := by
      have h1 := SModEq.sub_mem.mp (hf (show i + 1 ≤ n by omega)).symm
      rwa [Ideal.smul_eq_mul, Ideal.mul_top] at h1
    have hci := (mem_maxIdeal_pow_f2ps (i + 1) (f n - f (i + 1))).mp hsub i (by omega)
    have hval : (f n - f (i + 1)).val = (f n).val - (f (i + 1)).val := rfl
    rw [hval, map_sub, sub_eq_zero] at hci
    change PowerSeries.coeff i ((f n).val -
      PowerSeries.mk (fun j => PowerSeries.coeff j (f (j + 1)).val)) = 0
    rw [map_sub, PowerSeries.coeff_mk, hci, sub_self]

/-! ### Part 3: Faithful continuous `Z2Grp`-action on `F2PS` via `X ↦ X + X ^ 2` -/

private lemma hasSubst_gamma : PowerSeries.HasSubst ((X : PowerSeries F2) + X ^ 2) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)

/-- The continuous `F2`-algebra endomorphism `γ(f)(X) = f(X + X ^ 2)` of `F2⟦X⟧`. -/
private noncomputable def gamma : PowerSeries F2 →+* PowerSeries F2 :=
  (PowerSeries.substAlgHom hasSubst_gamma).toRingHom

private lemma gamma_X : gamma (X : PowerSeries F2) = X + X ^ 2 :=
  PowerSeries.substAlgHom_X hasSubst_gamma

private lemma gamma_C (c : F2) : gamma (PowerSeries.C c) = PowerSeries.C c := by
  change (PowerSeries.substAlgHom hasSubst_gamma) (algebraMap F2 (PowerSeries F2) c) = _
  exact AlgHom.commutes (PowerSeries.substAlgHom hasSubst_gamma) c

private noncomputable def gammaIter (m : ℕ) : PowerSeries F2 →+* PowerSeries F2 :=
  Nat.rec (RingHom.id (PowerSeries F2)) (fun _ ih => gamma.comp ih) m

private lemma gammaIter_zero (f : PowerSeries F2) : gammaIter 0 f = f := rfl

private lemma gammaIter_succ (m : ℕ) (f : PowerSeries F2) :
    gammaIter (m + 1) f = gamma (gammaIter m f) := rfl

private lemma gammaIter_add (m n : ℕ) (f : PowerSeries F2) :
    gammaIter (m + n) f = gammaIter m (gammaIter n f) := by
  induction m with
  | zero => rw [zero_add, gammaIter_zero]
  | succ m ih =>
    rw [Nat.succ_add, gammaIter_succ, ih, gammaIter_succ]

private lemma gammaIter_C (m : ℕ) (c : F2) : gammaIter m (PowerSeries.C c) = PowerSeries.C c := by
  induction m with
  | zero => rfl
  | succ m ih => rw [gammaIter_succ, ih, gamma_C]

private lemma charTwo_add_self (f : PowerSeries F2) : f + f = 0 := by
  ext i
  rw [map_add, map_zero]
  exact CharTwo.add_self_eq_zero _

private lemma charTwo_pow_two_pow (a b : PowerSeries F2) (e : ℕ) :
    (a + b) ^ (2 ^ e) = a ^ (2 ^ e) + b ^ (2 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hsq : ∀ u v : PowerSeries F2, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v => by
      have h : (u + v) ^ 2 = u ^ 2 + v ^ 2 + (u * v + u * v) := by ring
      rw [h, charTwo_add_self, add_zero]
    rw [Nat.pow_succ, pow_mul, ih, hsq, ← pow_mul, ← pow_mul]

/-- Exact Frobenius iteration formula: `γ^(2^k)(X) = X + X^(2^(2^k))` in `F2⟦X⟧`. -/
private lemma gammaIter_two_pow_X (k : ℕ) :
    gammaIter (2 ^ k) (X : PowerSeries F2) = X + X ^ (2 ^ (2 ^ k)) := by
  induction k with
  | zero =>
    exact gamma_X
  | succ k ih =>
    have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, mul_two]
    rw [hsplit, gammaIter_add, ih, map_add, map_pow, ih,
      charTwo_pow_two_pow, ← add_assoc, add_assoc X,
      charTwo_add_self, add_zero, ← pow_mul, ← Nat.pow_add, ← mul_two, ← Nat.pow_succ]

private lemma lt_two_pow_two_pow (k : ℕ) : k < 2 ^ (2 ^ k) :=
  lt_trans (Nat.lt_two_pow_self) (Nat.lt_two_pow_self)

private lemma trunc_decomp (N : ℕ) (f : PowerSeries F2) :
    ∃ g : PowerSeries F2,
      f = (∑ j ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff j f) * X ^ j) + X ^ N * g := by
  let s := ∑ j ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff j f) * (X : PowerSeries F2) ^ j
  have hdvd : (X : PowerSeries F2) ^ N ∣ f - s := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    simp [s, PowerSeries.coeff_X_pow, hi]
  obtain ⟨g, hg⟩ := hdvd
  exact ⟨g, eq_add_of_sub_eq' hg⟩

private lemma X_dvd_gammaIter_X (m : ℕ) : (X : PowerSeries F2) ∣ gammaIter m X := by
  induction m with
  | zero => exact dvd_rfl
  | succ m ih =>
    obtain ⟨h, hh⟩ := ih
    rw [gammaIter_succ, hh, map_mul, gamma_X]
    refine dvd_mul_of_dvd_left ?_ _
    exact ⟨1 + X, by ring⟩

private lemma gammaIter_preserves_X_pow (m N : ℕ) {f : PowerSeries F2}
    (hf : (X : PowerSeries F2) ^ N ∣ f) : (X : PowerSeries F2) ^ N ∣ gammaIter m f := by
  obtain ⟨g, rfl⟩ := hf
  rw [map_mul, map_pow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_gammaIter_X m) N) _

private lemma gammaIter_congr_coeff (m N : ℕ) {f g : PowerSeries F2}
    (h : ∀ i < N, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    ∀ i < N, PowerSeries.coeff i (gammaIter m f) = PowerSeries.coeff i (gammaIter m g) := by
  have hdvd : (X : PowerSeries F2) ^ N ∣ f - g := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, h i hi, sub_self]
  have hdvd' := gammaIter_preserves_X_pow m N hdvd
  rw [map_sub, PowerSeries.X_pow_dvd_iff] at hdvd'
  intro i hi
  exact sub_eq_zero.mp (by simpa [map_sub] using hdvd' i hi)

/-- `γ^(2^k)` acts trivially modulo `X^(2^(2^k))`. -/
private lemma gammaIter_two_pow_sub_dvd (k : ℕ) (f : PowerSeries F2) :
    (X : PowerSeries F2) ^ (2 ^ (2 ^ k)) ∣ gammaIter (2 ^ k) f - f := by
  set N := 2 ^ (2 ^ k)
  obtain ⟨g, hfg⟩ := trunc_decomp N f
  have hpow : ∀ j : ℕ, (X : PowerSeries F2) ^ N ∣ (X + X ^ N) ^ j - X ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hsplit : (X + X ^ N : PowerSeries F2) ^ (j + 1) - X ^ (j + 1) =
          ((X + X ^ N) ^ j - X ^ j) * (X + X ^ N) + X ^ j * X ^ N := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left (X ^ N) (X ^ j))
  rw [hfg, map_add, map_sum]
  have h1 : (X : PowerSeries F2) ^ N ∣
      (∑ j ∈ Finset.range N, gammaIter (2 ^ k) (PowerSeries.C (PowerSeries.coeff j f) * X ^ j)) -
      (∑ j ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff j f) * X ^ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun j _ => ?_)
    rw [map_mul, gammaIter_C, map_pow, gammaIter_two_pow_X, ← mul_sub]
    exact dvd_mul_of_dvd_right (hpow j) _
  have h2 : (X : PowerSeries F2) ^ N ∣ gammaIter (2 ^ k) (X ^ N * g) - X ^ N * g :=
    dvd_sub (gammaIter_preserves_X_pow (2 ^ k) N (dvd_mul_right _ _)) (dvd_mul_right _ _)
  convert dvd_add h1 h2 using 1
  ring

private lemma gammaIter_period (k m q : ℕ) (f : PowerSeries F2) :
    ∀ i < 2 ^ (2 ^ k),
      PowerSeries.coeff i (gammaIter (m + q * 2 ^ k) f) =
        PowerSeries.coeff i (gammaIter m f) := by
  have hq : (X : PowerSeries F2) ^ (2 ^ (2 ^ k)) ∣ gammaIter (q * 2 ^ k) f - f := by
    induction q with
    | zero =>
      rw [zero_mul, gammaIter_zero, sub_self]
      exact dvd_zero _
    | succ q ih =>
      rw [Nat.succ_mul, add_comm (q * 2 ^ k), gammaIter_add]
      have hstep := gammaIter_two_pow_sub_dvd k (gammaIter (q * 2 ^ k) f)
      convert dvd_add hstep ih using 1
      ring
  have hm := gammaIter_preserves_X_pow m (2 ^ (2 ^ k)) hq
  rw [map_sub, ← gammaIter_add, PowerSeries.X_pow_dvd_iff] at hm
  intro i hi
  exact sub_eq_zero.mp (by simpa [map_sub] using hm i hi)

/-- Action of `Z2Grp` on `PowerSeries F2`. -/
private noncomputable def z2ActPS (a : Z2Grp) (f : PowerSeries F2) : PowerSeries F2 :=
  PowerSeries.mk (fun i => PowerSeries.coeff i (gammaIter (z2Trunc i a) f))

private lemma coeff_z2ActPS (a : Z2Grp) (f : PowerSeries F2) {i k : ℕ}
    (hik : i < 2 ^ (2 ^ k)) :
    PowerSeries.coeff i (z2ActPS a f) = PowerSeries.coeff i (gammaIter (z2Trunc k a) f) := by
  rw [z2ActPS, PowerSeries.coeff_mk]
  rcases le_total i k with hle | hle
  · obtain ⟨q, hq⟩ := z2Trunc_compat hle a
    rw [hq]
    exact (gammaIter_period i (z2Trunc i a) q f i (lt_two_pow_two_pow i)).symm
  · obtain ⟨q, hq⟩ := z2Trunc_compat hle a
    rw [hq]
    exact gammaIter_period k (z2Trunc k a) q f i hik

private noncomputable def z2ActRingHom (a : Z2Grp) : PowerSeries F2 →+* PowerSeries F2 where
  toFun := z2ActPS a
  map_one' := by
    ext i
    rw [coeff_z2ActPS a 1 (lt_two_pow_two_pow i), map_one]
  map_mul' f g := by
    ext i
    rw [coeff_z2ActPS a (f * g) (lt_two_pow_two_pow i), map_mul,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : j < 2 ^ (2 ^ i) := lt_of_le_of_lt hji (lt_two_pow_two_pow i)
    have h2 : i - j < 2 ^ (2 ^ i) := lt_of_le_of_lt (Nat.sub_le i j) (lt_two_pow_two_pow i)
    rw [coeff_z2ActPS a f h1, coeff_z2ActPS a g h2]
  map_zero' := by
    ext i
    rw [coeff_z2ActPS a 0 (lt_two_pow_two_pow i), map_zero]
  map_add' f g := by
    ext i
    rw [coeff_z2ActPS a (f + g) (lt_two_pow_two_pow i), map_add, map_add, map_add,
      coeff_z2ActPS a f (lt_two_pow_two_pow i), coeff_z2ActPS a g (lt_two_pow_two_pow i)]

private lemma z2ActPS_one (f : PowerSeries F2) : z2ActPS 1 f = f := by
  ext i
  rw [coeff_z2ActPS 1 f (lt_two_pow_two_pow i), z2Trunc_one, gammaIter_zero]

private lemma z2ActPS_mul (a b : Z2Grp) (f : PowerSeries F2) :
    z2ActPS (a * b) f = z2ActPS a (z2ActPS b f) := by
  ext i
  have hi := lt_two_pow_two_pow i
  obtain ⟨q, hq⟩ := z2Trunc_mul i a b
  rw [coeff_z2ActPS (a * b) f hi,
    ← gammaIter_period i (z2Trunc i (a * b)) q f i hi, ← hq, gammaIter_add,
    coeff_z2ActPS a (z2ActPS b f) hi]
  refine (gammaIter_congr_coeff (z2Trunc i a) (2 ^ (2 ^ i)) ?_ i hi).symm
  intro j hj
  exact coeff_z2ActPS b f hj

private lemma z2ActPS_ofNat (m : ℕ) (f : PowerSeries F2) :
    z2ActPS (z2OfNat m) f = gammaIter m f := by
  ext i
  have hm : m = z2Trunc (i + m) (z2OfNat m) := by
    rw [z2Trunc_ofNat_mod]
    refine (Nat.mod_eq_of_lt ?_).symm
    exact lt_of_le_of_lt (Nat.le_add_left m i) Nat.lt_two_pow_self
  have hi : i < 2 ^ (2 ^ (i + m)) :=
    lt_of_le_of_lt (Nat.le_add_right i m) (lt_two_pow_two_pow (i + m))
  rw [coeff_z2ActPS (z2OfNat m) f hi, ← hm]

private noncomputable instance : MulSemiringAction Z2Grp F2PS where
  smul a f := ⟨z2ActPS a f.val⟩
  one_smul f := f2ps_ext (z2ActPS_one f.val)
  mul_smul a b f := f2ps_ext (z2ActPS_mul a b f.val)
  smul_zero a := f2ps_ext (z2ActRingHom a).map_zero
  smul_add a f g := f2ps_ext ((z2ActRingHom a).map_add f.val g.val)
  smul_one a := f2ps_ext (z2ActRingHom a).map_one
  smul_mul a f g := f2ps_ext ((z2ActRingHom a).map_mul f.val g.val)

private lemma f2ps_hasBasis_nhds (f : F2PS) :
    (nhds f).HasBasis (fun _ : ℕ => True)
      (fun n => (fun x => f + x) ''
        ((IsLocalRing.maximalIdeal F2PS ^ n : Ideal F2PS) : Set F2PS)) :=
  (IsLocalRing.maximalIdeal F2PS).hasBasis_nhds_adic f

private instance : ContinuousSMul Z2Grp F2PS where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a, f⟩
    rw [ContinuousAt, (f2ps_hasBasis_nhds (a • f)).tendsto_right_iff]
    intro n _
    have hU : { b : Z2Grp | b.toSeq n = a.toSeq n } ∈ nhds a :=
      (isOpen_toSeq_eq n a).mem_nhds rfl
    have hV : (fun x => f + x) ''
        ((IsLocalRing.maximalIdeal F2PS ^ n : Ideal F2PS) : Set F2PS) ∈ nhds f :=
      (f2ps_hasBasis_nhds f).mem_of_mem trivial
    filter_upwards [prod_mem_nhds hU hV] with ⟨b, g⟩ ⟨hb, hg⟩
    obtain ⟨d, hd, hdg⟩ := hg
    subst hdg
    refine ⟨b • (f + d) - a • f, ?_, add_sub_cancel _ _⟩
    change b • (f + d) - a • f ∈ IsLocalRing.maximalIdeal F2PS ^ n
    rw [mem_maxIdeal_pow_f2ps]
    intro i hi
    have hin : i < 2 ^ (2 ^ n) := lt_trans hi (lt_two_pow_two_pow n)
    have htr : z2Trunc n b = z2Trunc n a := congrArg ZMod.val hb
    change PowerSeries.coeff i (z2ActPS b (f.val + d.val) - z2ActPS a f.val) = 0
    rw [map_sub, coeff_z2ActPS b _ hin, coeff_z2ActPS a _ hin, htr]
    have hfd : ∀ j < n, PowerSeries.coeff j (f.val + d.val) = PowerSeries.coeff j f.val := by
      intro j hj
      rw [map_add, (mem_maxIdeal_pow_f2ps n d).mp hd j hj, add_zero]
    rw [gammaIter_congr_coeff (z2Trunc n a) n hfd i hi, sub_self]

private instance : FaithfulSMul Z2Grp F2PS where
  eq_of_smul_eq_smul {a₁ a₂} h := by
    suffices ∀ a : Z2Grp, (∀ f : F2PS, a • f = f) → a = 1 by
      have ha : a₂⁻¹ * a₁ = 1 := this (a₂⁻¹ * a₁) (fun f => by
        rw [mul_smul, h f, inv_smul_smul])
      exact (inv_mul_eq_one.mp ha).symm
    intro a ha
    have hX : z2ActPS a X = X := congrArg F2PS.val (ha ⟨X⟩)
    have hk : ∀ k : ℕ, z2Trunc k a = 0 := by
      intro k
      induction k with
      | zero =>
        have := z2Trunc_lt 0 a
        omega
      | succ k ih =>
        obtain ⟨q, hq⟩ := z2Trunc_compat (Nat.le_succ k) a
        rw [ih, zero_add] at hq
        have hlt := z2Trunc_lt (k + 1) a
        rw [hq, Nat.pow_succ] at hlt
        have hq01 : q = 0 ∨ q = 1 := by
          have : q < 2 :=
            lt_of_mul_lt_mul_right (by rwa [mul_comm (2 ^ k) 2] at hlt) (Nat.zero_le _)
          omega
        rcases hq01 with rfl | rfl
        · simp [hq]
        · exfalso
          rw [one_mul] at hq
          set N := 2 ^ (2 ^ k)
          have hNlt : N < 2 ^ (2 ^ (k + 1)) :=
            Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))
          have hc := congrArg (PowerSeries.coeff N) hX
          rw [coeff_z2ActPS a X hNlt, hq, gammaIter_two_pow_X, map_add] at hc
          have hNgt : 1 < N := by
            have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
            exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) this)
          have hcX : PowerSeries.coeff N (X : PowerSeries F2) = 0 := by
            rw [PowerSeries.coeff_X, if_neg (by omega)]
          have hcXN : PowerSeries.coeff N ((X : PowerSeries F2) ^ N) = 1 := by
            rw [PowerSeries.coeff_X_pow, if_pos rfl]
          rw [hcX, hcXN, zero_add] at hc
          exact one_ne_zero hc
    apply z2Grp_ext
    intro k
    let _ : NeZero (2 ^ k) := neZero_two_pow k
    apply ZMod.val_injective (2 ^ k)
    change z2Trunc k a = (0 : ZMod (2 ^ k)).val
    rw [ZMod.val_zero]
    exact hk k

/-! ### Part 4: Fraction field `F2LS = LaurentSeries F2` and extended continuous action -/

private abbrev F2LS : Type := LaurentSeries F2

private noncomputable instance : Algebra F2PS F2LS :=
  RingHom.toAlgebra ((algebraMap (PowerSeries F2) F2LS).comp f2psRingEquiv.toRingHom)

private lemma f2ls_algebraMap_apply (f : F2PS) :
    algebraMap F2PS F2LS f = (f.val : F2LS) := rfl

private instance f2ls_isFractionRing : IsFractionRing F2PS F2LS where
  map_units y :=
    IsUnit.mk0 (algebraMap F2PS F2LS y.1) (fun h =>
      mem_nonZeroDivisors_iff_ne_zero.mp y.2
        (f2ps_ext (HahnSeries.ofPowerSeries_injective (by
          change (HahnSeries.ofPowerSeries ℤ F2) y.1.val = (HahnSeries.ofPowerSeries ℤ F2) 0
          rwa [map_zero]))))
  surj z := by
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries F2)) z
    have hs0 : (⟨s.1⟩ : F2PS) ≠ 0 := fun h =>
      mem_nonZeroDivisors_iff_ne_zero.mp s.2 (congrArg F2PS.val h)
    exact ⟨(⟨r⟩, ⟨⟨s.1⟩, mem_nonZeroDivisors_iff_ne_zero.mpr hs0⟩), hrs⟩
  exists_of_eq {x y} h :=
    ⟨1, by
      simp only [Submonoid.coe_one, one_mul]
      exact f2ps_ext (HahnSeries.ofPowerSeries_injective h)⟩

private lemma coeff_coe_neg (f : PowerSeries F2) {j : ℤ} (hj : j < 0) :
    ((f : F2LS)).coeff j = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_of_notMem_range (fun ⟨n, hn⟩ => by
    have hnj : (n : ℤ) = j := hn
    omega)

private lemma neg_natAbs_le_self (m : ℤ) : -(Int.natAbs m : ℤ) ≤ m := by
  cases m with
  | ofNat k =>
    have : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    change -(k : ℤ) ≤ (k : ℤ)
    omega
  | negSucc k =>
    exact le_refl _

private lemma f2ls_val_le_exp_iff (f : F2LS) (D : ℤ) :
    Valued.v f ≤ exp (-D) ↔ ∀ j : ℤ, j < D → f.coeff j = 0 :=
  LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (K := F2)

private lemma f2ls_nhds_zero_basis :
    (nhds (0 : F2LS)).HasBasis (fun _ : ℕ => True)
      (fun n => { x : F2LS | Valued.v x ≤ exp (-(n : ℤ)) }) := by
  refine ⟨fun s => ?_⟩
  rw [Valued.mem_nhds_zero]
  simp only [true_and]
  constructor
  · rintro ⟨γ, hγ⟩
    have hg0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ (0 : ℤᵐ⁰) :=
      Units.ne_zero (Units.map MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom γ)
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hg0
    let k : ℤ := Multiplicative.toAdd m
    refine ⟨Int.natAbs k + 1, fun x hx => hγ ?_⟩
    change Valued.v.restrict x < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have hmk : (exp k : ℤᵐ⁰) = MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := hm
    rw [← hmk]
    refine lt_of_le_of_lt hx (exp_lt_exp.mpr ?_)
    have := neg_natAbs_le_self k
    omega
  · rintro ⟨n, hn⟩
    let y : F2LS := HahnSeries.single ((n : ℤ) - 1) (1 : F2)
    have hy0 : y ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have hry : Valued.v.restrict y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy0
    refine ⟨Units.mk0 (Valued.v.restrict y) hry, fun x hx => hn ?_⟩
    change Valued.v.restrict x < Valued.v.restrict y at hx
    rw [Valuation.restrict_lt_iff] at hx
    have hvy : Valued.v y = exp (-((n : ℤ) - 1)) := by
      simpa [y] using LaurentSeries.valuation_single_zpow (K := F2) ((n : ℤ) - 1)
    rw [hvy] at hx
    change Valued.v x ≤ exp (-(n : ℤ))
    by_cases h0 : Valued.v x = 0
    · simp [h0]
    · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp h0
      let k : ℤ := Multiplicative.toAdd m
      have hmk : (exp k : ℤᵐ⁰) = Valued.v x := hm
      rw [← hmk] at hx ⊢
      rw [exp_lt_exp] at hx
      rw [exp_le_exp]
      omega

private lemma f2ls_image_maxIdeal_pow (n : ℕ) :
    algebraMap F2PS F2LS '' ((IsLocalRing.maximalIdeal F2PS ^ n : Ideal F2PS) : Set F2PS) =
      { x : F2LS | Valued.v x ≤ exp (-(n : ℤ)) } := by
  ext x
  constructor
  · rintro ⟨f, hf, rfl⟩
    change Valued.v (f.val : F2LS) ≤ exp (-(n : ℤ))
    rw [f2ls_val_le_exp_iff]
    intro j hj
    by_cases hj0 : 0 ≤ j
    · lift j to ℕ using hj0
      rw [LaurentSeries.coeff_coe_powerSeries]
      exact (mem_maxIdeal_pow_f2ps n f).mp hf j (Int.lt_of_ofNat_lt_ofNat hj)
    · exact coeff_coe_neg f.val (lt_of_not_ge hj0)
  · intro hx
    change Valued.v x ≤ exp (-(n : ℤ)) at hx
    have hx1 : Valued.v x ≤ (1 : ℤᵐ⁰) :=
      le_trans hx (by rw [← exp_zero]; exact exp_le_exp.mpr (by omega))
    obtain ⟨r, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe (K := F2) x).mp hx1
    refine ⟨⟨r⟩, (mem_maxIdeal_pow_f2ps n ⟨r⟩).mpr ?_, rfl⟩
    intro i hi
    rw [← LaurentSeries.coeff_coe_powerSeries]
    exact (f2ls_val_le_exp_iff (r : F2LS) n).mp hx i (Int.ofNat_lt.mpr hi)

private lemma f2ls_ball_mem_nhds (x₀ : F2LS) (n : ℕ) :
    { y : F2LS | Valued.v (y - x₀) ≤ exp (-(n : ℤ)) } ∈ nhds x₀ := by
  rw [Valued.mem_nhds]
  let w : F2LS := HahnSeries.single ((n : ℤ) - 1) (1 : F2)
  have hrw : Valued.v.restrict w ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (HahnSeries.single_ne_zero one_ne_zero)
  refine ⟨Units.mk0 (Valued.v.restrict w) hrw, fun y hy => ?_⟩
  change Valued.v.restrict (y - x₀) < Valued.v.restrict w at hy
  rw [Valuation.restrict_lt_iff] at hy
  have hvw : Valued.v w = exp (-((n : ℤ) - 1)) := by
    simpa [w] using LaurentSeries.valuation_single_zpow (K := F2) ((n : ℤ) - 1)
  rw [hvw] at hy
  change Valued.v (y - x₀) ≤ exp (-(n : ℤ))
  by_cases h0 : Valued.v (y - x₀) = 0
  · simp [h0]
  · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp h0
    let k : ℤ := Multiplicative.toAdd m
    have hmk : (exp k : ℤᵐ⁰) = Valued.v (y - x₀) := hm
    rw [← hmk] at hy ⊢
    rw [exp_lt_exp] at hy
    rw [exp_le_exp]
    omega

private lemma f2ls_exists_ball_subset_nhds {x₀ : F2LS} {T : Set F2LS} (hT : T ∈ nhds x₀) :
    ∃ n : ℕ, { y : F2LS | Valued.v (y - x₀) ≤ exp (-(n : ℤ)) } ⊆ T := by
  rw [Valued.mem_nhds] at hT
  obtain ⟨γ, hγ⟩ := hT
  have hg0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ (0 : ℤᵐ⁰) :=
    Units.ne_zero (Units.map MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom γ)
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hg0
  let k : ℤ := Multiplicative.toAdd m
  refine ⟨Int.natAbs k + 1, fun y hy => hγ ?_⟩
  change Valued.v.restrict (y - x₀) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  have hmk : (exp k : ℤᵐ⁰) = MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := hm
  rw [← hmk]
  refine lt_of_le_of_lt hy (exp_lt_exp.mpr ?_)
  have := neg_natAbs_le_self k
  omega

private lemma f2ls_isInducing : Topology.IsInducing (algebraMap F2PS F2LS) := by
  have hinj : Function.Injective (algebraMap F2PS F2LS) := fun f g h =>
    f2ps_ext (HahnSeries.ofPowerSeries_injective h)
  rw [Topology.isInducing_iff_nhds]
  intro f
  apply Filter.ext
  intro S
  rw [(f2ps_hasBasis_nhds f).mem_iff, Filter.mem_comap]
  constructor
  · rintro ⟨n, -, hS⟩
    refine ⟨_, f2ls_ball_mem_nhds (algebraMap F2PS F2LS f) n, fun g hg => hS ?_⟩
    have hmem : algebraMap F2PS F2LS (g - f) ∈
        algebraMap F2PS F2LS '' ((IsLocalRing.maximalIdeal F2PS ^ n : Ideal F2PS) : Set F2PS) := by
      rw [f2ls_image_maxIdeal_pow n, map_sub]
      exact hg
    obtain ⟨d, hd, hdg⟩ := hmem
    exact ⟨d, hd, by change f + d = g; rw [hinj hdg, add_sub_cancel]⟩
  · rintro ⟨T, hT, hTS⟩
    obtain ⟨n, hn⟩ := f2ls_exists_ball_subset_nhds hT
    refine ⟨n, trivial, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    apply hTS
    apply hn
    change Valued.v (algebraMap F2PS F2LS (f + d) - algebraMap F2PS F2LS f) ≤ exp (-(n : ℤ))
    have hsub : algebraMap F2PS F2LS (f + d) - algebraMap F2PS F2LS f = algebraMap F2PS F2LS d := by
      rw [map_add, add_sub_cancel_left]
    rw [hsub]
    have hdmem : algebraMap F2PS F2LS d ∈
        algebraMap F2PS F2LS '' ((IsLocalRing.maximalIdeal F2PS ^ n : Ideal F2PS) : Set F2PS) :=
      ⟨d, hd, rfl⟩
    rwa [f2ls_image_maxIdeal_pow n] at hdmem

private lemma f2ls_isOpen_range : IsOpen (Set.range (algebraMap F2PS F2LS)) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨f, rfl⟩
  filter_upwards [f2ls_ball_mem_nhds (algebraMap F2PS F2LS f) 0] with y hy
  have hy1 : Valued.v (y - algebraMap F2PS F2LS f) ≤ 1 := by
    change Valued.v (y - algebraMap F2PS F2LS f) ≤ exp (-((0 : ℕ) : ℤ)) at hy
    rwa [Nat.cast_zero, neg_zero, exp_zero] at hy
  have hf1 : Valued.v (algebraMap F2PS F2LS f) ≤ 1 :=
    (LaurentSeries.val_le_one_iff_eq_coe (K := F2) _).mpr ⟨f.val, rfl⟩
  have h1 : Valued.v y ≤ 1 := by
    calc
      Valued.v y = Valued.v ((y - algebraMap F2PS F2LS f) + algebraMap F2PS F2LS f) :=
        congrArg Valued.v (sub_add_cancel y _).symm
      _ ≤ max (Valued.v (y - algebraMap F2PS F2LS f)) (Valued.v (algebraMap F2PS F2LS f)) :=
        Valuation.map_add Valued.v _ _
      _ ≤ 1 := max_le hy1 hf1
  obtain ⟨r, hr⟩ := (LaurentSeries.val_le_one_iff_eq_coe (K := F2) y).mp h1
  exact ⟨⟨r⟩, hr⟩

private lemma f2ls_openEmbedding : Topology.IsOpenEmbedding (algebraMap F2PS F2LS) where
  toIsEmbedding := ⟨f2ls_isInducing, fun _ _ h => f2ps_ext (HahnSeries.ofPowerSeries_injective h)⟩
  isOpen_range := f2ls_isOpen_range

private lemma z2ActRingHom_comap_nzd (a : Z2Grp) :
    nonZeroDivisors (PowerSeries F2) ≤
      (nonZeroDivisors (PowerSeries F2)).comap (z2ActRingHom a) := by
  intro s hs
  change z2ActPS a s ∈ nonZeroDivisors (PowerSeries F2)
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ⊢
  intro h0
  apply hs
  have h1 := congrArg (z2ActPS a⁻¹) h0
  rw [← z2ActPS_mul, inv_mul_cancel, z2ActPS_one] at h1
  exact h1.trans (z2ActRingHom a⁻¹).map_zero

private noncomputable def z2ActLSRingHom (a : Z2Grp) : F2LS →+* F2LS :=
  IsLocalization.map (M := nonZeroDivisors (PowerSeries F2))
    (T := nonZeroDivisors (PowerSeries F2)) F2LS (z2ActRingHom a) (z2ActRingHom_comap_nzd a)

private lemma z2ActLS_coe (a : Z2Grp) (f : PowerSeries F2) :
    z2ActLSRingHom a (f : F2LS) = (z2ActPS a f : F2LS) :=
  IsLocalization.map_eq (z2ActRingHom_comap_nzd a) f

private lemma z2ActLS_one : z2ActLSRingHom 1 = RingHom.id F2LS := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (PowerSeries F2))
  refine RingHom.ext (fun f => ?_)
  change z2ActLSRingHom 1 (f : F2LS) = (f : F2LS)
  rw [z2ActLS_coe, z2ActPS_one]

private lemma z2ActLS_mul (a b : Z2Grp) :
    z2ActLSRingHom (a * b) = (z2ActLSRingHom a).comp (z2ActLSRingHom b) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (PowerSeries F2))
  refine RingHom.ext (fun f => ?_)
  change z2ActLSRingHom (a * b) (f : F2LS) = z2ActLSRingHom a (z2ActLSRingHom b (f : F2LS))
  rw [z2ActLS_coe, z2ActLS_coe, z2ActLS_coe, z2ActPS_mul]

private noncomputable instance : MulSemiringAction Z2Grp F2LS where
  smul a x := z2ActLSRingHom a x
  one_smul x := RingHom.congr_fun z2ActLS_one x
  mul_smul a b x := RingHom.congr_fun (z2ActLS_mul a b) x
  smul_zero a := (z2ActLSRingHom a).map_zero
  smul_add a x y := (z2ActLSRingHom a).map_add x y
  smul_one a := (z2ActLSRingHom a).map_one
  smul_mul a x y := (z2ActLSRingHom a).map_mul x y

private lemma z2ActLS_compat (a : Z2Grp) (r : F2PS) :
    a • algebraMap F2PS F2LS r = algebraMap F2PS F2LS (a • r) :=
  z2ActLS_coe a r.val

private noncomputable def tLS : F2LS := ((X : PowerSeries F2) : F2LS)

private lemma tLS_eq_single : tLS = HahnSeries.single 1 (1 : F2) := by
  ext j
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    rw [tLS, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_X, HahnSeries.coeff_single]
    by_cases h1 : j = 1
    · subst h1; simp
    · have h1' : (j : ℤ) ≠ 1 := by omega
      rw [if_neg h1, if_neg h1']
  · rw [tLS, coeff_coe_neg X (lt_of_not_ge hj),
      HahnSeries.coeff_single, if_neg (by omega)]

private lemma tLS_ne_zero : tLS ≠ 0 := by
  rw [tLS_eq_single]
  exact HahnSeries.single_ne_zero one_ne_zero

private lemma tLS_zpow_eq_single (m : ℤ) : tLS ^ m = HahnSeries.single m (1 : F2) := by
  rw [tLS_eq_single]
  have hpos : ∀ n : ℕ, (HahnSeries.single 1 (1 : F2) : F2LS) ^ n = HahnSeries.single (n : ℤ) 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
      push_cast
      rfl
  cases m with
  | ofNat n => exact hpos n
  | negSucc n =>
    rw [zpow_negSucc, hpos (n + 1)]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, one_mul]
    have : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
    rw [this]
    rfl

/-- `a • X = X * u_a` in `F2⟦X⟧` where `u_a` has constant term `1` (hence is a unit) and depends
continuously on `a : Z2Grp`. -/
private noncomputable def z2UnitPS (a : Z2Grp) : PowerSeries F2 :=
  PowerSeries.mk (fun i => PowerSeries.coeff (i + 1) (z2ActPS a X))

private lemma z2ActPS_X_eq (a : Z2Grp) : z2ActPS a X = X * z2UnitPS a := by
  ext i
  cases i with
  | zero =>
    rw [coeff_z2ActPS a X (lt_two_pow_two_pow 0), PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, zero_mul]
    obtain ⟨h, hh⟩ := X_dvd_gammaIter_X (z2Trunc 0 a)
    rw [hh, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  | succ i =>
    rw [PowerSeries.coeff_succ_X_mul, z2UnitPS, PowerSeries.coeff_mk]

private lemma z2UnitPS_const (a : Z2Grp) : PowerSeries.constantCoeff (z2UnitPS a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, z2UnitPS, PowerSeries.coeff_mk, zero_add,
    coeff_z2ActPS a X (show 1 < 2 ^ (2 ^ 1) by omega)]
  have h1 : ∀ m : ℕ, PowerSeries.coeff 1 (gammaIter m X) = 1 := by
    intro m
    induction m with
    | zero => rw [gammaIter_zero, PowerSeries.coeff_X, if_pos rfl]
    | succ m ih =>
      obtain ⟨g, hg⟩ := trunc_decomp 2 (gammaIter m X)
      have hc0 : PowerSeries.coeff 0 (gammaIter m X) = 0 := by
        obtain ⟨h, hh⟩ := X_dvd_gammaIter_X m
        rw [hh, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
          zero_mul]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        hc0, ih, map_zero, zero_mul, zero_add, map_one, one_mul, pow_one] at hg
      rw [gammaIter_succ, hg, map_add, gamma_X, map_mul, map_pow, gamma_X]
      have hdvd : (X : PowerSeries F2) ^ 2 ∣ X ^ 2 + (X + X ^ 2) ^ 2 * gamma g :=
        dvd_add dvd_rfl (dvd_mul_of_dvd_left ⟨(1 + X) ^ 2, by ring⟩ _)
      rw [add_assoc, map_add, PowerSeries.coeff_X, if_pos rfl,
        (PowerSeries.X_pow_dvd_iff.mp hdvd) 1 (by omega), add_zero]
  exact h1 (z2Trunc 1 a)

private lemma z2UnitPS_isUnit (a : Z2Grp) : IsUnit (⟨z2UnitPS a⟩ : F2PS) := by
  rw [← MulEquiv.isUnit_map f2psRingEquiv.toMulEquiv]
  change IsUnit (z2UnitPS a)
  rw [PowerSeries.isUnit_iff_constantCoeff, z2UnitPS_const]
  exact isUnit_one

private lemma continuous_z2UnitPS_coe : Continuous (fun a : Z2Grp => (z2UnitPS a : F2LS)) := by
  have hcontR : Continuous (fun a : Z2Grp => (⟨z2UnitPS a⟩ : F2PS)) := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [ContinuousAt, (f2ps_hasBasis_nhds ⟨z2UnitPS a⟩).tendsto_right_iff]
    intro n _
    have hact : Continuous (fun b : Z2Grp => b • (⟨X⟩ : F2PS)) :=
      continuous_id.smul continuous_const
    have hmem := (f2ps_hasBasis_nhds (a • (⟨X⟩ : F2PS))).mem_of_mem (i := n + 1) trivial
    filter_upwards [hact.continuousAt hmem] with b hb
    obtain ⟨d, hd, hbd⟩ := hb
    refine ⟨⟨z2UnitPS b - z2UnitPS a⟩, ?_, f2ps_ext (add_sub_cancel _ _)⟩
    change _ ∈ IsLocalRing.maximalIdeal F2PS ^ n
    rw [mem_maxIdeal_pow_f2ps]
    intro i hi
    have hci := (mem_maxIdeal_pow_f2ps (n + 1) d).mp hd (i + 1) (by omega)
    have hdval : d.val = z2ActPS b X - z2ActPS a X := by
      have := congrArg F2PS.val hbd
      change z2ActPS a X + d.val = z2ActPS b X at this
      exact eq_sub_of_add_eq' this
    rw [hdval, map_sub] at hci
    simpa [z2UnitPS, map_sub] using hci
  exact f2ls_openEmbedding.continuous.comp hcontR

private lemma z2UnitPS_coe_ne_zero (a : Z2Grp) : (z2UnitPS a : F2LS) ≠ 0 := by
  intro h
  have h0 : (HahnSeries.ofPowerSeries ℤ F2) (z2UnitPS a) = (HahnSeries.ofPowerSeries ℤ F2) 0 := by
    rwa [map_zero]
  have := congrArg (PowerSeries.constantCoeff (R := F2)) (HahnSeries.ofPowerSeries_injective h0)
  rw [z2UnitPS_const, map_zero] at this
  exact one_ne_zero this

private lemma f2ls_val_z2UnitPS (a : Z2Grp) : Valued.v (z2UnitPS a : F2LS) = (1 : ℤᵐ⁰) := by
  apply le_antisymm
  · exact (LaurentSeries.val_le_one_iff_eq_coe (K := F2) _).mpr ⟨z2UnitPS a, rfl⟩
  · by_contra hlt
    have hlt' : Valued.v (z2UnitPS a : F2LS) < exp (0 : ℤ) := by
      rw [exp_zero]; exact lt_of_not_ge hlt
    have hle : Valued.v (z2UnitPS a : F2LS) ≤ exp (-((1 : ℕ) : ℤ)) := by
      by_cases h0 : Valued.v (z2UnitPS a : F2LS) = 0
      · simp [h0]
      · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp h0
        let k : ℤ := Multiplicative.toAdd m
        have hmk : (exp k : ℤᵐ⁰) = Valued.v (z2UnitPS a : F2LS) := hm
        rw [← hmk] at hlt' ⊢
        rw [exp_lt_exp] at hlt'
        rw [exp_le_exp]
        omega
    have hc0 := (f2ls_val_le_exp_iff (z2UnitPS a : F2LS) 1).mp hle 0 (by omega)
    have hc1 : ((z2UnitPS a : F2LS).coeff (0 : ℤ)) = 1 := by
      change ((z2UnitPS a : F2LS).coeff ((0 : ℕ) : ℤ)) = 1
      rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff]
      exact z2UnitPS_const a
    exact one_ne_zero (hc1.symm.trans hc0)

private lemma f2ls_val_tLS : Valued.v tLS = exp (-1 : ℤ) := by
  simpa [tLS_eq_single] using LaurentSeries.valuation_single_zpow (K := F2) 1

private lemma f2ls_smul_tLS (a : Z2Grp) : a • tLS = tLS * (z2UnitPS a : F2LS) := by
  change z2ActLSRingHom a ((X : PowerSeries F2) : F2LS) = _
  rw [z2ActLS_coe, z2ActPS_X_eq, map_mul]
  rfl

private lemma f2ls_exists_tLS_pow_mul_coe (z : F2LS) :
    ∃ (d : ℕ) (r : F2PS), tLS ^ d * z = algebraMap F2PS F2LS r := by
  by_cases hz : z = 0
  · exact ⟨0, 0, by simp [hz]⟩
  · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff Valued.v).mpr hz)
    let k : ℤ := Multiplicative.toAdd m
    have hmk : Valued.v z = exp k := hm.symm
    let d : ℕ := Int.natAbs k
    have hle : Valued.v (tLS ^ d * z) ≤ 1 := by
      rw [map_mul, map_pow, f2ls_val_tLS, hmk, ← exp_nsmul, ← exp_add, ← exp_zero, exp_le_exp]
      simp only [nsmul_eq_mul, mul_neg, mul_one]
      have := Int.le_natAbs (a := k)
      omega
    obtain ⟨r, hr⟩ := (LaurentSeries.val_le_one_iff_eq_coe (K := F2) _).mp hle
    exact ⟨d, ⟨r⟩, hr.symm⟩

private lemma f2ls_val_smul_le (a : Z2Grp) (z : F2LS) : Valued.v (a • z) ≤ Valued.v z := by
  by_cases hz : z = 0
  · simp [hz]
  · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff Valued.v).mpr hz)
    let k : ℤ := Multiplicative.toAdd m
    have hmk : Valued.v z = exp k := hm.symm
    by_cases hk : 0 ≤ k
    · let d : ℕ := k.toNat
      have hkd : (d : ℤ) = k := Int.toNat_of_nonneg hk
      have h1 : Valued.v (tLS ^ d * z) ≤ 1 := by
        rw [map_mul, map_pow, f2ls_val_tLS, hmk, ← exp_nsmul, ← exp_add, ← exp_zero, exp_le_exp]
        simp only [nsmul_eq_mul, mul_neg, mul_one]
        omega
      obtain ⟨r, hr⟩ := (LaurentSeries.val_le_one_iff_eq_coe (K := F2) _).mp h1
      have hsr : a • (tLS ^ d * z) = ((z2ActPS a r : PowerSeries F2) : F2LS) := by
        rw [← hr]; exact z2ActLS_coe a r
      have hvs : Valued.v (a • (tLS ^ d * z)) ≤ 1 :=
        (LaurentSeries.val_le_one_iff_eq_coe (K := F2) _).mpr ⟨z2ActPS a r, hsr.symm⟩
      have hexp : a • (tLS ^ d * z) = tLS ^ d * (z2UnitPS a : F2LS) ^ d * (a • z) := by
        change z2ActLSRingHom a (tLS ^ d * z) = _
        rw [map_mul, map_pow]
        change (a • tLS) ^ d * (a • z) = _
        rw [f2ls_smul_tLS, mul_pow]
      rw [hexp, map_mul, map_mul, map_pow, map_pow, f2ls_val_tLS, f2ls_val_z2UnitPS,
        one_pow, mul_one, ← exp_nsmul] at hvs
      have hmul := mul_le_mul_right hvs (exp (d : ℤ))
      rw [← mul_assoc, ← exp_add] at hmul
      have hzero : (d : ℤ) + d • (-1 : ℤ) = 0 := by
        simp only [nsmul_eq_mul, mul_neg, mul_one]; omega
      rw [hzero, exp_zero, one_mul, mul_one, hkd, ← hmk] at hmul
      exact hmul
    · let n : ℕ := Int.natAbs k
      have hkn : k = -(n : ℤ) := by omega
      have hmem : z ∈ algebraMap F2PS F2LS ''
          ((IsLocalRing.maximalIdeal F2PS ^ n : Ideal F2PS) : Set F2PS) := by
        rw [f2ls_image_maxIdeal_pow n]
        change Valued.v z ≤ exp (-(n : ℤ))
        rw [← hkn, hmk]
      obtain ⟨f, hf, rfl⟩ := hmem
      change f ∈ IsLocalRing.maximalIdeal F2PS ^ n at hf
      rw [z2ActLS_compat, hmk, hkn]
      have haf : a • f ∈ IsLocalRing.maximalIdeal F2PS ^ n := by
        rw [mem_maxIdeal_pow_f2ps] at hf ⊢
        obtain ⟨g, hg⟩ := PowerSeries.X_pow_dvd_iff.mpr hf
        apply PowerSeries.X_pow_dvd_iff.mp
        refine ⟨z2UnitPS a ^ n * z2ActPS a g, ?_⟩
        change z2ActRingHom a f.val = X ^ n * (z2UnitPS a ^ n * z2ActPS a g)
        rw [hg, map_mul, map_pow]
        change z2ActPS a X ^ n * z2ActPS a g = _
        rw [z2ActPS_X_eq, mul_pow, mul_assoc]
      have himg : algebraMap F2PS F2LS (a • f) ∈
          algebraMap F2PS F2LS ''
            ((IsLocalRing.maximalIdeal F2PS ^ n : Ideal F2PS) : Set F2PS) :=
        ⟨a • f, haf, rfl⟩
      rwa [f2ls_image_maxIdeal_pow n] at himg

private lemma f2ls_tendsto_smul_left (a₀ : Z2Grp) (x₀ : F2LS) (n : ℕ) :
    ∀ᶠ a : Z2Grp in nhds a₀, Valued.v (a • x₀ - a₀ • x₀) ≤ exp (-(n : ℤ)) := by
  obtain ⟨d, r, hdr⟩ := f2ls_exists_tLS_pow_mul_coe x₀
  have hcont_r : ContinuousAt (fun a : Z2Grp => algebraMap F2PS F2LS (a • r)) a₀ :=
    (f2ls_openEmbedding.continuous.comp (continuous_id.smul continuous_const)).continuousAt
  have h1 : ∀ᶠ a : Z2Grp in nhds a₀,
      Valued.v (algebraMap F2PS F2LS (a • r) - algebraMap F2PS F2LS (a₀ • r)) ≤
        exp (-((n + d : ℕ) : ℤ)) :=
    hcont_r (f2ls_ball_mem_nhds (algebraMap F2PS F2LS (a₀ • r)) (n + d))
  have hm_ex : ∃ m : ℕ, Valued.v (a₀ • x₀) ≤ exp (m : ℤ) := by
    by_cases h0 : a₀ • x₀ = 0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff Valued.v).mpr h0)
      let k : ℤ := Multiplicative.toAdd u
      have hmk : (exp k : ℤᵐ⁰) = Valued.v (a₀ • x₀) := hu
      refine ⟨Int.natAbs k, ?_⟩
      rw [← hmk, exp_le_exp]
      exact Int.le_natAbs
  obtain ⟨m, hm⟩ := hm_ex
  have h2 : ∀ᶠ a : Z2Grp in nhds a₀,
      Valued.v ((z2UnitPS a : F2LS) ^ d - (z2UnitPS a₀ : F2LS) ^ d) ≤
        exp (-((n + m : ℕ) : ℤ)) := by
    let uR : Z2Grp → F2PS := fun a => ⟨z2UnitPS a⟩
    have huR : Continuous uR := by
      rw [f2ls_openEmbedding.isInducing.continuous_iff]
      exact continuous_z2UnitPS_coe
    have hud : Continuous (fun a : Z2Grp => uR a ^ d) := huR.pow d
    have hev := (hud.continuousAt (x := a₀))
      ((f2ps_hasBasis_nhds (uR a₀ ^ d)).mem_of_mem (i := n + m) trivial)
    filter_upwards [hev] with a ha
    obtain ⟨w, hw, hwa⟩ := ha
    have hdiff : algebraMap F2PS F2LS w =
        (z2UnitPS a : F2LS) ^ d - (z2UnitPS a₀ : F2LS) ^ d := by
      have h1 : algebraMap F2PS F2LS (uR a₀ ^ d + w) = algebraMap F2PS F2LS (uR a ^ d) :=
        congrArg (algebraMap F2PS F2LS) hwa
      rw [map_add, map_pow, map_pow] at h1
      exact eq_sub_of_add_eq' h1
    have hwimg : algebraMap F2PS F2LS w ∈
        algebraMap F2PS F2LS ''
          ((IsLocalRing.maximalIdeal F2PS ^ (n + m) : Ideal F2PS) : Set F2PS) :=
      ⟨w, hw, rfl⟩
    rw [f2ls_image_maxIdeal_pow (n + m), hdiff] at hwimg
    exact hwimg
  filter_upwards [h1, h2] with a ha1 ha2
  have hform : ∀ b : Z2Grp,
      tLS ^ d * (z2UnitPS b : F2LS) ^ d * (b • x₀) = algebraMap F2PS F2LS (b • r) := by
    intro b
    rw [← z2ActLS_compat, ← hdr]
    symm
    change z2ActLSRingHom b (tLS ^ d * x₀) = _
    rw [map_mul, map_pow]
    change (b • tLS) ^ d * (b • x₀) = _
    rw [f2ls_smul_tLS, mul_pow]
  have hid : tLS ^ d * (z2UnitPS a : F2LS) ^ d * (a • x₀ - a₀ • x₀) =
      (algebraMap F2PS F2LS (a • r) - algebraMap F2PS F2LS (a₀ • r)) -
        tLS ^ d * ((z2UnitPS a : F2LS) ^ d - (z2UnitPS a₀ : F2LS) ^ d) * (a₀ • x₀) := by
    rw [← hform a, ← hform a₀]
    ring
  have hv_lhs : Valued.v (tLS ^ d * (z2UnitPS a : F2LS) ^ d * (a • x₀ - a₀ • x₀)) =
      exp (-(d : ℤ)) * Valued.v (a • x₀ - a₀ • x₀) := by
    rw [map_mul, map_mul, map_pow, map_pow, f2ls_val_tLS, f2ls_val_z2UnitPS,
      one_pow, mul_one, ← exp_nsmul]
    simp only [nsmul_eq_mul, mul_neg, mul_one]
  have hv_t2 : Valued.v
      (tLS ^ d * ((z2UnitPS a : F2LS) ^ d - (z2UnitPS a₀ : F2LS) ^ d) * (a₀ • x₀)) ≤
        exp (-((n + d : ℕ) : ℤ)) := by
    rw [map_mul, map_mul, map_pow, f2ls_val_tLS, ← exp_nsmul]
    have hstep1 : exp (d • (-1 : ℤ)) *
        Valued.v ((z2UnitPS a : F2LS) ^ d - (z2UnitPS a₀ : F2LS) ^ d) ≤
          exp (d • (-1 : ℤ)) * exp (-((n + m : ℕ) : ℤ)) :=
      mul_le_mul_right ha2 _
    have hstep2 : exp (d • (-1 : ℤ)) *
        Valued.v ((z2UnitPS a : F2LS) ^ d - (z2UnitPS a₀ : F2LS) ^ d) * Valued.v (a₀ • x₀) ≤
          (exp (d • (-1 : ℤ)) * exp (-((n + m : ℕ) : ℤ))) * exp (m : ℤ) :=
      mul_le_mul' hstep1 hm
    refine le_trans hstep2 ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    simp only [nsmul_eq_mul, mul_neg, mul_one, Nat.cast_add]
    omega
  have hv_rhs : Valued.v (tLS ^ d * (z2UnitPS a : F2LS) ^ d * (a • x₀ - a₀ • x₀)) ≤
      exp (-((n + d : ℕ) : ℤ)) := by
    rw [hid]
    exact le_trans (Valuation.map_sub Valued.v _ _) (max_le ha1 hv_t2)
  rw [hv_lhs] at hv_rhs
  have hmul := mul_le_mul_right hv_rhs (exp (d : ℤ))
  rw [← mul_assoc, ← exp_add, ← exp_add] at hmul
  have hz1 : (d : ℤ) + -(d : ℤ) = 0 := by omega
  have hz2 : (d : ℤ) + -((n + d : ℕ) : ℤ) = -(n : ℤ) := by push_cast; omega
  rw [hz1, hz2, exp_zero, one_mul] at hmul
  exact hmul

private instance : ContinuousSMul Z2Grp F2LS where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a₀, x₀⟩
    intro T hT
    obtain ⟨n, hn⟩ := f2ls_exists_ball_subset_nhds hT
    rw [Filter.mem_map]
    filter_upwards [prod_mem_nhds (f2ls_tendsto_smul_left a₀ x₀ n)
      (f2ls_ball_mem_nhds x₀ n)] with p hp
    apply hn
    have hdecomp : p.1 • p.2 - a₀ • x₀ = p.1 • (p.2 - x₀) + (p.1 • x₀ - a₀ • x₀) := by
      rw [smul_sub, sub_add_sub_cancel]
    change Valued.v (p.1 • p.2 - a₀ • x₀) ≤ exp (-(n : ℤ))
    rw [hdecomp]
    exact le_trans (Valuation.map_add Valued.v _ _)
      (max_le (le_trans (f2ls_val_smul_le p.1 (p.2 - x₀)) hp.2) hp.1)

/-! ### Part 5: Non-coboundary continuous `1`-cocycle `cocycle : Z2Grp → F2LS` -/

private noncomputable def cNat : ℕ → F2LS
  | 0 => 0
  | m + 1 => cNat m + z2OfNat m • tLS⁻¹

private lemma cNat_add (m n : ℕ) : cNat (m + n) = cNat m + z2OfNat m • cNat n := by
  induction n with
  | zero => simp [cNat]
  | succ n ih =>
    have hof : z2OfNat (m + n) = z2OfNat m * z2OfNat n :=
      z2Grp_ext (fun k => by change ((m + n : ℕ) : ZMod (2 ^ k)) = m + n; push_cast; rfl)
    rw [Nat.add_succ, cNat, ih, cNat, smul_add, add_assoc, hof, mul_smul]

private lemma one_add_X_isUnit : IsUnit (1 + X : PowerSeries F2) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

private noncomputable def invOneAddX : PowerSeries F2 :=
  PowerSeries.mk (fun _ => 1)

private lemma mul_invOneAddX : (1 + X : PowerSeries F2) * invOneAddX = 1 := by
  ext i
  cases i with
  | zero => simp [invOneAddX]
  | succ i =>
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, invOneAddX,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      if_neg (Nat.succ_ne_zero i)]
    exact CharTwo.add_self_eq_zero (1 : F2)

private lemma charTwo_ls_add_self (x : F2LS) : x + x = 0 := by
  ext j; exact CharTwo.add_self_eq_zero (x.coeff j)

private lemma cNat_two : cNat 2 = (invOneAddX : F2LS) := by
  simp only [cNat, zero_add]
  have h0 : z2OfNat 0 = 1 := z2Grp_ext (fun k => Nat.cast_zero (R := ZMod (2 ^ k)))
  rw [h0, one_smul]
  have h1t : z2OfNat 1 • tLS = tLS * (1 + tLS) := by
    change z2ActLSRingHom (z2OfNat 1) ((X : PowerSeries F2) : F2LS) = _
    rw [z2ActLS_coe, z2ActPS_ofNat, show gammaIter 1 X = gamma X from rfl, gamma_X]
    have hring : (X + X ^ 2 : PowerSeries F2) = X * (1 + X) := by ring
    rw [hring, map_mul, map_add, map_one]
    rfl
  have h1inv : z2OfNat 1 • tLS⁻¹ = (tLS * (1 + tLS))⁻¹ := by
    change z2ActLSRingHom (z2OfNat 1) tLS⁻¹ = _
    rw [map_inv₀]
    exact congrArg Inv.inv h1t
  rw [h1inv]
  have h1p : (1 + tLS) * (invOneAddX : F2LS) = 1 := by
    have := congrArg (fun f : PowerSeries F2 => (f : F2LS)) mul_invOneAddX
    simpa [tLS] using this
  have h1p_ne : (1 + tLS : F2LS) ≠ 0 := fun h => by simp [h] at h1p
  have ht_ne : tLS ≠ 0 := tLS_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero ht_ne h1p_ne)
  calc
    tLS * (1 + tLS) * (tLS⁻¹ + (tLS * (1 + tLS))⁻¹)
        = (1 + tLS) + 1 := by
          rw [mul_add, mul_inv_cancel₀ (mul_ne_zero ht_ne h1p_ne),
            mul_comm tLS (1 + tLS), mul_assoc, mul_inv_cancel₀ ht_ne, mul_one]
    _ = tLS := by
          rw [add_comm (1 : F2LS) tLS, add_assoc, charTwo_ls_add_self, add_zero]
    _ = tLS * ((1 + tLS) * (invOneAddX : F2LS)) := by rw [h1p, mul_one]
    _ = tLS * (1 + tLS) * (invOneAddX : F2LS) := (mul_assoc _ _ _).symm

private noncomputable def dSeq : ℕ → PowerSeries F2
  | 0 => invOneAddX
  | k + 1 => dSeq k + gammaIter (2 ^ (k + 1)) (dSeq k)

private lemma cNat_two_pow_succ (k : ℕ) : cNat (2 ^ (k + 1)) = (dSeq k : F2LS) := by
  induction k with
  | zero => exact cNat_two
  | succ k ih =>
    have hsplit : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ, mul_two]
    rw [hsplit, cNat_add, ih]
    change (dSeq k : F2LS) + z2ActLSRingHom (z2OfNat (2 ^ (k + 1))) (dSeq k : F2LS) = _
    rw [z2ActLS_coe, z2ActPS_ofNat, ← map_add]
    rfl

private lemma cNat_period {k : ℕ} (hk : 2 ≤ k) (m q : ℕ) :
    ∀ j : ℤ, j < (2 ^ (2 ^ (k - 1)) : ℕ) →
      (cNat (m + q * 2 ^ k)).coeff j = (cNat m).coeff j := by
  set N : ℕ := 2 ^ (2 ^ (k - 1))
  have hdvd_base : (X : PowerSeries F2) ^ N ∣ dSeq (k - 1) := by
    obtain ⟨r, hr⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    subst hr
    change (X : PowerSeries F2) ^ (2 ^ (2 ^ (r + 1))) ∣
      dSeq r + gammaIter (2 ^ (r + 1)) (dSeq r)
    have hsub := gammaIter_two_pow_sub_dvd (r + 1) (dSeq r)
    have heq : dSeq r + gammaIter (2 ^ (r + 1)) (dSeq r) =
        gammaIter (2 ^ (r + 1)) (dSeq r) - dSeq r := by
      have h2 := charTwo_add_self (dSeq r)
      exact eq_sub_of_add_eq (by rw [add_comm (dSeq r), add_assoc, h2, add_zero])
    rwa [heq]
  have hck : cNat (2 ^ k) = (dSeq (k - 1) : F2LS) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1]
    exact cNat_two_pow_succ (k - 1)
  have hq : ∃ f : PowerSeries F2, cNat (q * 2 ^ k) = (f : F2LS) ∧ (X : PowerSeries F2) ^ N ∣ f := by
    induction q with
    | zero => exact ⟨0, by simp [cNat], dvd_zero _⟩
    | succ q ih =>
      obtain ⟨f, hf, hfd⟩ := ih
      rw [Nat.succ_mul, cNat_add, hf, hck]
      refine ⟨f + gammaIter (q * 2 ^ k) (dSeq (k - 1)), ?_,
        dvd_add hfd (gammaIter_preserves_X_pow _ N hdvd_base)⟩
      change (f : F2LS) + z2ActLSRingHom (z2OfNat (q * 2 ^ k)) (dSeq (k - 1) : F2LS) = _
      rw [z2ActLS_coe, z2ActPS_ofNat, map_add]
  obtain ⟨f, hf, hfd⟩ := hq
  rw [cNat_add, hf]
  have hmf : z2OfNat m • (f : F2LS) = (gammaIter m f : F2LS) := by
    change z2ActLSRingHom (z2OfNat m) (f : F2LS) = _
    rw [z2ActLS_coe, z2ActPS_ofNat]
  rw [hmf]
  have hmd := gammaIter_preserves_X_pow m N hfd
  intro j hj
  rw [HahnSeries.coeff_add]
  suffices ((gammaIter m f : F2LS)).coeff j = 0 by rw [this, add_zero]
  by_cases hj0 : 0 ≤ j
  · lift j to ℕ using hj0
    rw [LaurentSeries.coeff_coe_powerSeries]
    exact (PowerSeries.X_pow_dvd_iff.mp hmd) j (Int.lt_of_ofNat_lt_ofNat hj)
  · exact coeff_coe_neg _ (lt_of_not_ge hj0)

private lemma cNat_coeff_lt_neg_one (m : ℕ) {j : ℤ} (hj : j < -1) : (cNat m).coeff j = 0 := by
  induction m with
  | zero => simp [cNat]
  | succ m ih =>
    rw [cNat, HahnSeries.coeff_add, ih, zero_add]
    have hact : z2OfNat m • tLS⁻¹ = tLS⁻¹ * ((z2UnitPS (z2OfNat m) : F2LS))⁻¹ := by
      have hat : z2OfNat m • tLS = tLS * (z2UnitPS (z2OfNat m) : F2LS) := by
        change z2ActLSRingHom (z2OfNat m) ((X : PowerSeries F2) : F2LS) = _
        rw [z2ActLS_coe, z2ActPS_X_eq, map_mul]; rfl
      change z2ActLSRingHom (z2OfNat m) tLS⁻¹ = _
      rw [map_inv₀]
      change (z2OfNat m • tLS)⁻¹ = _
      rw [hat, mul_inv]
    obtain ⟨u, hu⟩ := z2UnitPS_isUnit (z2OfNat m)
    have huinv : ((z2UnitPS (z2OfNat m) : F2LS))⁻¹ = ((↑u⁻¹ : F2PS).val : F2LS) := by
      apply inv_eq_of_mul_eq_one_right
      have : (⟨z2UnitPS (z2OfNat m)⟩ : F2PS) * ↑u⁻¹ = 1 := by rw [← hu, Units.mul_inv]
      have h2 := congrArg (algebraMap F2PS F2LS) this
      rwa [map_mul, map_one] at h2
    rw [hact, huinv, show tLS⁻¹ = tLS ^ (-1 : ℤ) from (zpow_neg_one tLS).symm,
      tLS_zpow_eq_single (-1)]
    have hval : Valued.v (HahnSeries.single (-1 : ℤ) (1 : F2) * ((↑u⁻¹ : F2PS).val : F2LS)) ≤
        exp (-(-1 : ℤ)) := by
      rw [map_mul, LaurentSeries.valuation_single_zpow (K := F2)]
      have hle : Valued.v (((↑u⁻¹ : F2PS).val : F2LS)) ≤ 1 :=
        (LaurentSeries.val_le_one_iff_eq_coe (K := F2) _).mpr ⟨_, rfl⟩
      simpa using mul_le_mul_right hle (exp (-(-1 : ℤ)))
    exact (f2ls_val_le_exp_iff _ (-1)).mp hval j hj

/-- Continuous `1`-cocycle `cocycle : Z2Grp → F2LS` with `cocycle (z2OfNat 1) = X⁻¹`. -/
private noncomputable def cocycle (a : Z2Grp) : F2LS where
  coeff j :=
    if j < -1 then 0
    else (cNat (z2Trunc (Int.natAbs j + 2) a)).coeff j
  isPWO_support' := by
    refine Set.IsWF.isPWO ?_
    refine Set.IsWF.mono (t := Set.Ici (-1 : ℤ))
      (Set.isWF_iff_no_descending_seq.mpr (fun f hf hmem => by
      have hk : ∀ k : ℕ, f k ≤ f 0 - k := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : f (k + 1) < f k := hf (Nat.lt_succ_self k)
          omega
      let N : ℕ := Int.natAbs (f 0 + 1) + 1
      have hge : (-1 : ℤ) ≤ f N := hmem N
      have hle := hk N
      have habs := Int.le_natAbs (a := f 0 + 1)
      omega)) ?_
    intro j hj
    simp only [Function.mem_support, ne_eq, Set.mem_Ici] at hj ⊢
    by_contra hlt
    exact hj (if_pos (lt_of_not_ge hlt))

private lemma cocycle_coeff (a : Z2Grp) {k : ℕ} (hk : 2 ≤ k) {j : ℤ}
    (hj : j < (2 ^ (2 ^ (k - 1)) : ℕ)) :
    (cocycle a).coeff j = (cNat (z2Trunc k a)).coeff j := by
  change (if j < -1 then 0 else (cNat (z2Trunc (Int.natAbs j + 2) a)).coeff j) = _
  by_cases hlt : j < -1
  · rw [if_pos hlt, cNat_coeff_lt_neg_one _ hlt]
  · rw [if_neg hlt]
    set k' := Int.natAbs j + 2
    have hk' : 2 ≤ k' := by omega
    have hj' : j < (2 ^ (2 ^ (k' - 1)) : ℕ) := by
      have h1 : Int.natAbs j < 2 ^ (2 ^ (Int.natAbs j + 1)) :=
        lt_trans (Nat.lt_succ_self _) (lt_two_pow_two_pow (Int.natAbs j + 1))
      have h2 : j ≤ (Int.natAbs j : ℤ) := Int.le_natAbs
      exact lt_of_le_of_lt h2 (Int.ofNat_lt.mpr h1)
    rcases le_total k k' with hle | hle
    · obtain ⟨q, hq⟩ := z2Trunc_compat hle a
      rw [hq]
      exact cNat_period hk (z2Trunc k a) q j hj
    · obtain ⟨q, hq⟩ := z2Trunc_compat hle a
      rw [hq]
      exact (cNat_period hk' (z2Trunc k' a) q j hj').symm

private lemma cocycle_one : cocycle 1 = 0 := by
  ext j
  let k := Int.natAbs j + 2
  have hj : j < (2 ^ (2 ^ (k - 1)) : ℕ) :=
    lt_of_le_of_lt Int.le_natAbs
      (Int.ofNat_lt.mpr (lt_trans (Nat.lt_succ_self _) (lt_two_pow_two_pow (Int.natAbs j + 1))))
  rw [cocycle_coeff 1 (by omega) hj, z2Trunc_one]
  simp [cNat]

private lemma cocycle_ofNat_one : cocycle (z2OfNat 1) = tLS⁻¹ := by
  ext j
  let k := Int.natAbs j + 2
  have hj : j < (2 ^ (2 ^ (k - 1)) : ℕ) :=
    lt_of_le_of_lt Int.le_natAbs
      (Int.ofNat_lt.mpr (lt_trans (Nat.lt_succ_self _) (lt_two_pow_two_pow (Int.natAbs j + 1))))
  rw [cocycle_coeff (z2OfNat 1) (by omega) hj, z2Trunc_ofNat_one (by omega)]
  have h0 : z2OfNat 0 = 1 := z2Grp_ext (fun k => Nat.cast_zero (R := ZMod (2 ^ k)))
  simp [cNat, h0]

private lemma z2ActLS_preserves_val_nonneg (a : Z2Grp) {x : F2LS} (n : ℕ)
    (hx : Valued.v x ≤ exp (-(n : ℤ))) : Valued.v (a • x) ≤ exp (-(n : ℤ)) := by
  have hx1 : Valued.v x ≤ 1 :=
    le_trans hx (by rw [← exp_zero]; exact exp_le_exp.mpr (by omega))
  obtain ⟨r, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe (K := F2) x).mp hx1
  have hr : (X : PowerSeries F2) ^ n ∣ r := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [← LaurentSeries.coeff_coe_powerSeries]
    exact (f2ls_val_le_exp_iff (r : F2LS) n).mp hx i (Int.ofNat_lt.mpr hi)
  obtain ⟨g, rfl⟩ := hr
  change Valued.v (z2ActLSRingHom a ((X ^ n * g : PowerSeries F2) : F2LS)) ≤ _
  rw [z2ActLS_coe]
  change Valued.v (((z2ActRingHom a (X ^ n * g)) : F2LS)) ≤ _
  rw [map_mul, map_pow]
  change Valued.v (((z2ActPS a X ^ n * z2ActPS a g : PowerSeries F2) : F2LS)) ≤ _
  rw [z2ActPS_X_eq, mul_pow,
    mul_assoc]
  rw [f2ls_val_le_exp_iff]
  intro j hj
  by_cases hj0 : 0 ≤ j
  · lift j to ℕ using hj0
    rw [LaurentSeries.coeff_coe_powerSeries]
    exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right (X ^ n) _)) j
      (Int.lt_of_ofNat_lt_ofNat hj)
  · exact coeff_coe_neg _ (lt_of_not_ge hj0)

private lemma continuous_cocycle : Continuous cocycle := by
  rw [continuous_iff_continuousAt]
  intro a
  have hsub : Filter.Tendsto (fun b : Z2Grp => cocycle b - cocycle a) (nhds a) (nhds 0) := by
    rw [f2ls_nhds_zero_basis.tendsto_right_iff]
    intro m _
    let k : ℕ := m + 2
    filter_upwards [(isOpen_toSeq_eq k a).mem_nhds rfl] with b hb
    have htr : z2Trunc k b = z2Trunc k a := congrArg ZMod.val hb
    set N : ℕ := 2 ^ (2 ^ (k - 1))
    have hle : Valued.v (cocycle b - cocycle a) ≤ exp (-(N : ℤ)) := by
      rw [f2ls_val_le_exp_iff]
      intro j hj
      rw [HahnSeries.coeff_sub, cocycle_coeff b (by omega) hj,
        cocycle_coeff a (by omega) hj, htr, sub_self]
    refine le_trans hle (exp_le_exp.mpr ?_)
    have h1 : m < N := lt_trans (Nat.lt_succ_self m) (lt_two_pow_two_pow (m + 1))
    omega
  have hadd := hsub.add_const (cocycle a)
  rw [zero_add] at hadd
  exact hadd.congr (fun b => sub_add_cancel (cocycle b) (cocycle a))

private lemma cocycle_mul (a b : Z2Grp) :
    cocycle (a * b) = cocycle a + a • cocycle b := by
  -- Both sides are continuous in `(a, b)` and agree on the dense set `(z2OfNat m, z2OfNat n)`!
  have hdense : ∀ (m n : ℕ),
      cocycle (z2OfNat m * z2OfNat n) = cocycle (z2OfNat m) + z2OfNat m • cocycle (z2OfNat n) := by
    have hcof : ∀ r : ℕ, cocycle (z2OfNat r) = cNat r := by
      intro r
      ext j
      let k := Int.natAbs j + r + 2
      have hj : j < (2 ^ (2 ^ (k - 1)) : ℕ) :=
        lt_of_le_of_lt Int.le_natAbs
          (Int.ofNat_lt.mpr (lt_of_le_of_lt (by omega) (lt_two_pow_two_pow (k - 1))))
      have htr : z2Trunc k (z2OfNat r) = r := by
        rw [z2Trunc_ofNat_mod]
        exact Nat.mod_eq_of_lt (lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := k)))
      rw [cocycle_coeff (z2OfNat r) (by omega) hj, htr]
    intro m n
    have hof : z2OfNat m * z2OfNat n = z2OfNat (m + n) :=
      z2Grp_ext (fun k => by exact (Nat.cast_add (R := ZMod (2 ^ k)) m n).symm)
    rw [hof, hcof, hcof, hcof, cNat_add]
  -- Approximate `(a, b)` by `(z2OfNat (z2Trunc k a), z2OfNat (z2Trunc k b))` as `k → ∞`
  have htend : ∀ x : Z2Grp,
      Filter.Tendsto (fun k : ℕ => z2OfNat (z2Trunc k x)) Filter.atTop (nhds x) := by
    intro x
    rw [isInducing_toSeq.tendsto_nhds_iff, tendsto_pi_nhds]
    intro n
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Filter.eventually_ge_atTop n] with k hk
    apply congrArg DiscZMod.mk
    obtain ⟨q, hq⟩ := z2Trunc_compat hk x
    change ((z2Trunc k x : ℕ) : ZMod (2 ^ n)) = x.toSeq n
    rw [hq]
    push_cast
    have h2 : ((2 : ZMod (2 ^ n)) ^ n) = 0 := by
      have hz : ((2 ^ n : ℕ) : ZMod (2 ^ n)) = 0 := ZMod.natCast_self (2 ^ n)
      push_cast at hz
      exact hz
    rw [h2, mul_zero, add_zero]
    exact ZMod.natCast_zmod_val (x.toSeq n)
  have hL : Filter.Tendsto (fun k : ℕ =>
      cocycle (z2OfNat (z2Trunc k a) * z2OfNat (z2Trunc k b))) Filter.atTop
      (nhds (cocycle (a * b))) :=
    continuous_cocycle.continuousAt.tendsto.comp ((htend a).mul (htend b))
  have hR : Filter.Tendsto (fun k : ℕ =>
      cocycle (z2OfNat (z2Trunc k a)) + z2OfNat (z2Trunc k a) • cocycle (z2OfNat (z2Trunc k b)))
      Filter.atTop (nhds (cocycle a + a • cocycle b)) :=
    (continuous_cocycle.continuousAt.tendsto.comp (htend a)).add
      ((htend a).smul (continuous_cocycle.continuousAt.tendsto.comp (htend b)))
  have heq : (fun k : ℕ => cocycle (z2OfNat (z2Trunc k a) * z2OfNat (z2Trunc k b))) =
      (fun k : ℕ => cocycle (z2OfNat (z2Trunc k a)) +
        z2OfNat (z2Trunc k a) • cocycle (z2OfNat (z2Trunc k b))) :=
    funext (fun k => hdense (z2Trunc k a) (z2Trunc k b))
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-! ### Part 6: Cauchy residue obstruction `z2OfNat 1 • u + u ≠ X⁻¹` in `F2⸨X⸩` -/

private lemma choose_two_mul_cast_f2 {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.choose (2 * n) n : ℕ) : F2) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h2m : 2 * (1 + m) = (2 * m + 1) + 1 := by omega
  have h1m : 1 + m = m + 1 := by omega
  rw [h2m, h1m, Nat.choose_succ_succ]
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hsym, Nat.cast_add]
  exact CharTwo.add_self_eq_zero _

private lemma coeff_invOneAddX_pow :
    ∀ (k : ℕ), 1 ≤ k → ∀ (j : ℕ),
      PowerSeries.coeff j (invOneAddX ^ k) = ((Nat.choose (k - 1 + j) j : ℕ) : F2) := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero =>
    intro j
    simp [invOneAddX]
  | succ r ih =>
    intro j
    have hpow : invOneAddX ^ (1 + (r + 1)) = invOneAddX ^ (1 + r) * invOneAddX := by
      rw [show 1 + (r + 1) = (1 + r) + 1 by omega, pow_succ]
    rw [hpow, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∀ m : ℕ,
        (∑ i ∈ Finset.range (m + 1), ((Nat.choose (r + i) i : ℕ) : F2)) =
          ((Nat.choose (r + 1 + m) m : ℕ) : F2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, ← Nat.cast_add]
        congr 1
        have harg : r + 1 + (m + 1) = (r + 1 + m) + 1 := by omega
        have harg2 : r + (m + 1) = r + 1 + m := by omega
        rw [harg, harg2, Nat.choose_succ_succ, add_comm]
    have hsimp : (∑ i ∈ Finset.range (j + 1),
        PowerSeries.coeff i (invOneAddX ^ (1 + r)) * PowerSeries.coeff (j - i) invOneAddX) =
        ∑ i ∈ Finset.range (j + 1), ((Nat.choose (r + i) i : ℕ) : F2) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ih (by omega) i, invOneAddX, PowerSeries.coeff_mk, mul_one]
      simp
    rw [hsimp, hsum j]
    simp [add_assoc]

/-- The residue `coeff (-1)` is invariant under `z2OfNat 1` (`d(X + X^2) = dX` in char `2`). -/
private lemma coeff_neg_one_act_one (u : F2LS) :
    (z2OfNat 1 • u).coeff (-1) = u.coeff (-1) := by
  have hrep' : ∃ (d : ℕ) (r : PowerSeries F2), u = tLS ^ (-(d : ℤ)) * (r : F2LS) := by
    by_cases hu : u = 0
    · exact ⟨0, 0, by simp [hu]⟩
    · let d : ℕ := Int.natAbs u.order
      have hval : Valued.v (tLS ^ (d : ℤ) * u) ≤ 1 := by
        rw [← LaurentSeries.single_order_mul_powerSeriesPart u, ← mul_assoc,
          tLS_zpow_eq_single, HahnSeries.single_mul_single, one_mul, map_mul,
          LaurentSeries.valuation_single_zpow (K := F2)]
        have hp : Valued.v (u.powerSeriesPart : F2LS) ≤ 1 :=
          (LaurentSeries.val_le_one_iff_eq_coe (K := F2) _).mpr ⟨_, rfl⟩
        refine le_trans (mul_le_mul_right hp _) ?_
        rw [mul_one, ← exp_zero, exp_le_exp]
        have := neg_natAbs_le_self u.order
        omega
      obtain ⟨r, hr⟩ := (LaurentSeries.val_le_one_iff_eq_coe (K := F2) _).mp hval
      refine ⟨d, r, ?_⟩
      rw [hr, ← mul_assoc, ← zpow_add₀ tLS_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  obtain ⟨d, r, rfl⟩ := hrep'
  obtain ⟨g, hrg⟩ := trunc_decomp d r
  have hsplit : tLS ^ (-(d : ℤ)) * (r : F2LS) =
      (∑ i ∈ Finset.range d,
        ((PowerSeries.C (PowerSeries.coeff i r) : PowerSeries F2) : F2LS) *
          tLS ^ (-(d - i : ℕ) : ℤ)) + (g : F2LS) := by
    conv_lhs => rw [hrg]
    rw [map_add, mul_add, map_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have hid : i < d := Finset.mem_range.mp hi
      rw [map_mul, map_pow]
      change tLS ^ (-(d : ℤ)) * (_ * tLS ^ i) = _
      rw [← mul_assoc, mul_comm (tLS ^ (-(d : ℤ))), mul_assoc, ← zpow_natCast tLS i,
        ← zpow_add₀ tLS_ne_zero]
      have hexp : -(d : ℤ) + (i : ℤ) = -((d - i : ℕ) : ℤ) := by omega
      rw [hexp]
    · rw [map_mul, map_pow]
      change tLS ^ (-(d : ℤ)) * (tLS ^ d * (g : F2LS)) = (g : F2LS)
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ tLS_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  have hterm : ∀ (k : ℕ), 1 ≤ k →
      (z2OfNat 1 • (tLS ^ (-(k : ℤ)))).coeff (-1) = (tLS ^ (-(k : ℤ))).coeff (-1) := by
    intro k hk
    have h1inv : z2OfNat 1 • tLS⁻¹ = tLS⁻¹ * (invOneAddX : F2LS) := by
      have h1t : z2OfNat 1 • tLS = tLS * (1 + tLS) := by
        change z2ActLSRingHom (z2OfNat 1) ((X : PowerSeries F2) : F2LS) = _
        rw [z2ActLS_coe, z2ActPS_ofNat, show gammaIter 1 X = gamma X from rfl, gamma_X]
        have hring : (X + X ^ 2 : PowerSeries F2) = X * (1 + X) := by ring
        rw [hring, map_mul, map_add, map_one]; rfl
      have h1p : (1 + tLS) * (invOneAddX : F2LS) = 1 := by
        have := congrArg (fun f : PowerSeries F2 => (f : F2LS)) mul_invOneAddX
        simpa [tLS] using this
      change z2ActLSRingHom (z2OfNat 1) tLS⁻¹ = _
      rw [map_inv₀]
      change (z2OfNat 1 • tLS)⁻¹ = _
      rw [h1t, mul_inv, inv_eq_of_mul_eq_one_right h1p]
    have hzk : tLS ^ (-(k : ℤ)) = (tLS⁻¹) ^ k := by
      rw [← zpow_natCast (tLS⁻¹) k, ← zpow_neg_one, ← zpow_mul, neg_one_mul]
    have hactk : z2OfNat 1 • (tLS ^ (-(k : ℤ))) =
        tLS ^ (-(k : ℤ)) * ((invOneAddX ^ k : PowerSeries F2) : F2LS) := by
      rw [hzk]
      change z2ActLSRingHom (z2OfNat 1) (tLS⁻¹ ^ k) = _
      rw [map_pow]
      change (z2OfNat 1 • tLS⁻¹) ^ k = _
      rw [h1inv, mul_pow, map_pow]
    rw [hactk, tLS_zpow_eq_single (-(k : ℤ))]
    have hmulc : (HahnSeries.single (-(k : ℤ)) (1 : F2) *
        ((invOneAddX ^ k : PowerSeries F2) : F2LS)).coeff (-1) =
        PowerSeries.coeff (k - 1) (invOneAddX ^ k) := by
      have hidx : (-1 : ℤ) = ((k - 1 : ℕ) : ℤ) + (-(k : ℤ)) := by omega
      conv_lhs => rw [hidx]
      rw [HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries]
    rw [hmulc, coeff_invOneAddX_pow k hk, HahnSeries.coeff_single]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · have hk2 : 1 ≤ k - 1 := by omega
      have h2k : k - 1 + (k - 1) = 2 * (k - 1) := by omega
      rw [h2k, choose_two_mul_cast_f2 hk2, if_neg (by omega)]
  have hconst : ∀ (c : F2) (y : F2LS),
      z2OfNat 1 • (((PowerSeries.C c : PowerSeries F2) : F2LS) * y) =
        ((PowerSeries.C c : PowerSeries F2) : F2LS) * (z2OfNat 1 • y) := by
    intro c y
    rw [smul_mul']
    congr 1
    change z2ActLSRingHom (z2OfNat 1) ((PowerSeries.C c : PowerSeries F2) : F2LS) = _
    rw [z2ActLS_coe, z2ActPS_ofNat, gammaIter_C]
  have hcmul : ∀ (c : F2) (y : F2LS),
      (((PowerSeries.C c : PowerSeries F2) : F2LS) * y).coeff (-1) = c * y.coeff (-1) := by
    intro c y
    have hC : ((PowerSeries.C c : PowerSeries F2) : F2LS) = HahnSeries.single 0 c := by
      ext j
      by_cases hj : 0 ≤ j
      · lift j to ℕ using hj
        rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_C, HahnSeries.coeff_single]
        by_cases h0 : j = 0
        · subst h0; simp
        · rw [if_neg h0, if_neg (by omega)]
      · rw [coeff_coe_neg _ (lt_of_not_ge hj),
          HahnSeries.coeff_single, if_neg (by omega)]
    rw [hC, show (-1 : ℤ) = (-1) + 0 by omega, HahnSeries.coeff_single_mul_add, add_zero]
  rw [hsplit, smul_add, HahnSeries.coeff_add, HahnSeries.coeff_add]
  have hg1 : (z2OfNat 1 • (g : F2LS)).coeff (-1) = 0 := by
    change (z2ActLSRingHom (z2OfNat 1) (g : F2LS)).coeff (-1) = 0
    rw [z2ActLS_coe]
    exact coeff_coe_neg _ (by omega)
  have hg2 : ((g : F2LS)).coeff (-1) = 0 :=
    coeff_coe_neg _ (by omega)
  rw [hg1, hg2, add_zero, add_zero]
  have hsum_smul : z2OfNat 1 •
      (∑ i ∈ Finset.range d,
        ((PowerSeries.C (PowerSeries.coeff i r) : PowerSeries F2) : F2LS) *
          tLS ^ (-(d - i : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range d,
        ((PowerSeries.C (PowerSeries.coeff i r) : PowerSeries F2) : F2LS) *
          (z2OfNat 1 • tLS ^ (-(d - i : ℕ) : ℤ)) := by
    change z2ActLSRingHom (z2OfNat 1) _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => hconst _ _)
  rw [hsum_smul, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hid : i < d := Finset.mem_range.mp hi
  rw [hcmul, hcmul, hterm (d - i) (by omega)]

private lemma not_coboundary (u : F2LS) : z2OfNat 1 • u + u ≠ tLS⁻¹ := by
  intro h
  have hc := congrArg (fun x : F2LS => x.coeff (-1)) h
  rw [HahnSeries.coeff_add, coeff_neg_one_act_one, CharTwo.add_self_eq_zero,
    show tLS⁻¹ = tLS ^ (-1 : ℤ) from (zpow_neg_one tLS).symm, tLS_zpow_eq_single (-1),
    HahnSeries.coeff_single_same] at hc
  exact zero_ne_one hc

/-! ### Part 7: Non-semisimple `2`-dimensional continuous semilinear representation `V = K × K` -/

/-- Wrapper for the `2`-dimensional `F2LS`-vector space `F2LS × F2LS`. -/
private structure Rep2 : Type where
  val : F2LS × F2LS

private def rep2Equiv : Rep2 ≃ F2LS × F2LS where
  toFun v := v.val
  invFun v := ⟨v⟩
  left_inv v := by cases v; rfl
  right_inv _ := rfl

private instance : AddCommGroup Rep2 := rep2Equiv.addCommGroup

private noncomputable instance : Module F2LS Rep2 := rep2Equiv.module F2LS

private noncomputable def rep2LinEquiv : Rep2 ≃ₗ[F2LS] F2LS × F2LS :=
  rep2Equiv.linearEquiv F2LS

private instance : Module.Finite F2LS Rep2 :=
  Module.Finite.equiv rep2LinEquiv.symm

private noncomputable instance : TopologicalSpace Rep2 :=
  TopologicalSpace.induced Rep2.val instTopologicalSpaceProd

private lemma isInducing_rep2 : Topology.IsInducing Rep2.val := ⟨rfl⟩

private instance : IsModuleTopology F2LS Rep2 := by
  let cle : Rep2 ≃L[F2LS] F2LS × F2LS :=
    { toLinearEquiv := rep2LinEquiv
      continuous_toFun := isInducing_rep2.continuous
      continuous_invFun := by
        rw [isInducing_rep2.continuous_iff]
        exact continuous_id }
  exact IsModuleTopology.iso cle.symm

private noncomputable instance : DistribMulAction Z2Grp Rep2 where
  smul a v := ⟨(a • v.val.1 + cocycle a * (a • v.val.2), a • v.val.2)⟩
  one_smul v := by
    cases v with
    | mk p =>
      apply congrArg Rep2.mk
      apply Prod.ext
      · change (1 : Z2Grp) • p.1 + cocycle 1 * ((1 : Z2Grp) • p.2) = p.1
        rw [cocycle_one, one_smul, zero_mul, add_zero]
      · exact one_smul Z2Grp p.2
  mul_smul a b v := by
    cases v with
    | mk p =>
      apply congrArg Rep2.mk
      apply Prod.ext
      · change (a * b) • p.1 + cocycle (a * b) * ((a * b) • p.2) =
          a • (b • p.1 + cocycle b * (b • p.2)) + cocycle a * (a • (b • p.2))
        rw [cocycle_mul, mul_smul, mul_smul, smul_add, smul_mul', add_mul]
        ring
      · exact mul_smul a b p.2
  smul_zero a := by
    apply congrArg Rep2.mk
    apply Prod.ext
    · change a • (0 : F2LS) + cocycle a * (a • (0 : F2LS)) = 0
      rw [smul_zero, mul_zero, add_zero]
    · exact smul_zero a
  smul_add a u v := by
    apply congrArg Rep2.mk
    apply Prod.ext
    · change a • (u.val.1 + v.val.1) + cocycle a * (a • (u.val.2 + v.val.2)) =
        (a • u.val.1 + cocycle a * (a • u.val.2)) + (a • v.val.1 + cocycle a * (a • v.val.2))
      rw [smul_add, smul_add, mul_add]
      ring
    · exact smul_add a u.val.2 v.val.2

private instance : ContinuousSMul Z2Grp Rep2 where
  continuous_smul := by
    rw [isInducing_rep2.continuous_iff]
    have h1 : Continuous (fun p : Z2Grp × Rep2 => p.2.val.1) :=
      continuous_fst.comp (isInducing_rep2.continuous.comp continuous_snd)
    have h2 : Continuous (fun p : Z2Grp × Rep2 => p.2.val.2) :=
      continuous_snd.comp (isInducing_rep2.continuous.comp continuous_snd)
    exact Continuous.prodMk
      ((continuous_fst.smul h1).add
        ((continuous_cocycle.comp continuous_fst).mul (continuous_fst.smul h2)))
      (continuous_fst.smul h2)

private lemma rep2_semilinear (a : Z2Grp) (c : F2LS) (v : Rep2) :
    a • (c • v) = (a • c) • (a • v) := by
  apply congrArg Rep2.mk
  apply Prod.ext
  · change a • (c * v.val.1) + cocycle a * (a • (c * v.val.2)) =
      (a • c) * (a • v.val.1 + cocycle a * (a • v.val.2))
    rw [smul_mul', smul_mul']
    ring
  · exact smul_mul' a c v.val.2

/-- The `1`-dimensional `Z2Grp`-stable subspace `W = F2LS × {0}` of `Rep2`. -/
private noncomputable def subW : Submodule F2LS Rep2 where
  carrier := { v : Rep2 | v.val.2 = 0 }
  add_mem' {u v} hu hv := by
    change u.val.2 + v.val.2 = 0
    rw [hu, hv, add_zero]
  zero_mem' := rfl
  smul_mem' c {v} hv := by
    change c * v.val.2 = 0
    rw [hv, mul_zero]

private lemma subW_stable (a : Z2Grp) (w : Rep2) (hw : w ∈ subW) : a • w ∈ subW := by
  change a • w.val.2 = 0
  have hw0 : w.val.2 = 0 := hw
  rw [hw0, smul_zero]

private theorem subW_no_complement :
    ¬ ∃ W' : Submodule F2LS Rep2,
      (∀ (a : Z2Grp), ∀ w ∈ W', a • w ∈ W') ∧ IsCompl subW W' := by
  rintro ⟨W', hW', hcompl⟩
  have htop : (⟨(0, 1)⟩ : Rep2) ∈ subW ⊔ W' := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨w, hw, w', hw', hsum⟩ := Submodule.mem_sup.mp htop
  have hw2 : w.val.2 = 0 := hw
  have hw'2 : w'.val.2 = 1 := by
    have := congrArg (fun v : Rep2 => v.val.2) hsum
    change w.val.2 + w'.val.2 = 1 at this
    rwa [hw2, zero_add] at this
  let diff : Rep2 := z2OfNat 1 • w' - w'
  have hdiffW' : diff ∈ W' := W'.sub_mem (hW' (z2OfNat 1) w' hw') hw'
  have hdiffW : diff ∈ subW := by
    change z2OfNat 1 • w'.val.2 - w'.val.2 = 0
    rw [hw'2, smul_one, sub_self]
  have hdiff0 : diff = 0 := by
    have hbot : diff ∈ (⊥ : Submodule F2LS Rep2) := hcompl.inf_eq_bot ▸ ⟨hdiffW, hdiffW'⟩
    exact (Submodule.mem_bot F2LS).mp hbot
  have hfst : z2OfNat 1 • w'.val.1 + cocycle (z2OfNat 1) * (z2OfNat 1 • w'.val.2) - w'.val.1 = 0 :=
    congrArg (fun v : Rep2 => v.val.1) hdiff0
  rw [hw'2, smul_one, mul_one, cocycle_ofNat_one] at hfst
  have hcobo : z2OfNat 1 • w'.val.1 + w'.val.1 = tLS⁻¹ := by
    have h1 : z2OfNat 1 • w'.val.1 + tLS⁻¹ = w'.val.1 := sub_eq_zero.mp hfst
    calc
      z2OfNat 1 • w'.val.1 + w'.val.1
          = z2OfNat 1 • w'.val.1 + (z2OfNat 1 • w'.val.1 + tLS⁻¹) := by rw [h1]
      _ = (z2OfNat 1 • w'.val.1 + z2OfNat 1 • w'.val.1) + tLS⁻¹ := (add_assoc _ _ _).symm
      _ = tLS⁻¹ := by rw [charTwo_ls_add_self, zero_add]
  exact not_coboundary w'.val.1 hcobo

end Mo321792

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321792.main) := by
  intro hmain
  exact Mo321792.subW_no_complement <|
    hmain Mo321792.Z2Grp Mo321792.F2PS Mo321792.f2ps_dvr
      Mo321792.f2ps_residue_finite Mo321792.f2ps_isAdic Mo321792.f2ps_isAdicComplete
      Mo321792.F2LS Mo321792.f2ls_openEmbedding Mo321792.z2ActLS_compat
      Mo321792.Rep2 Mo321792.rep2_semilinear Mo321792.subW Mo321792.subW_stable
