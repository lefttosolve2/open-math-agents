import FormalConjectures.Millennium.BSD
import Mathlib.Algebra.Field.Shrink

/-!
# A 2-primary descent reduction of weak BSD over number fields

H1 gives finite generation of the Mordell–Weil group. H2 and H3 force the
orders of the 2-power torsion layers of the Tate–Shafarevich group to stabilize.
H4 compares the remaining growth with the order of a meromorphic continuation.
The hypotheses range over small number fields. Transport of the local Euler
factors and the Mordell–Weil rank gives the conclusion in every universe.

Credit: @samuelkahessay. The group-theoretic proofs are adapted from
@carterleffen’s rational-field reductions.
-/
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.Finite ℤ E.Point

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // 2 • x = 0}

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ ∃ x : ℕ → E.tateShafarevich, x 0 ≠ 0 ∧ 2 • x 0 = 0 ∧ ∀ n, 2 • x (n + 1) = x n

def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧
      ∃ N, ∀ n, N ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

/-- `2ⁿ⁺¹ A ≤ 2ⁿ A`, for any base `m`. -/
lemma range_nsmul_pow_succ_le {A : Type*} [AddCommGroup A] (m n : ℕ) :
    (nsmulAddMonoidHom (α := A) (m ^ (n + 1))).range ≤
      (nsmulAddMonoidHom (α := A) (m ^ n)).range := by
  rintro x ⟨y, rfl⟩
  refine ⟨m • y, ?_⟩
  show m ^ n • m • y = m ^ (n + 1) • y
  rw [pow_succ, mul_smul]

/-- `[A : m A] = [A_tors : m A ∩ A_tors] * m ^ rank A` for a finitely generated abelian group. -/
lemma index_range_nsmul_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (m : ℕ) :
    (nsmulAddMonoidHom (α := A) m).range.index =
      (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup *
        m ^ Module.finrank ℤ A := by
  set T := Submodule.torsion ℤ A with hT
  have hr : Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  have hsurj : Function.Surjective T.mkQ := T.mkQ_surjective
  set H := (nsmulAddMonoidHom (α := A) m).range with hH
  set f : A →+ A ⧸ T := T.mkQ.toAddMonoidHom with hf
  have hmap : H.map f = (nsmulAddMonoidHom (α := A ⧸ T) m).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨f z, (map_nsmul f m z).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨m • z, ⟨z, rfl⟩, map_nsmul f m z⟩
  have hfree : (H.map f).index = m ^ Module.finrank ℤ A := by
    rw [hmap, AddSubgroup.index_range_nsmul (A ⧸ T) m, hr]
  have hker : f.ker = T.toAddSubgroup := by
    ext x
    simp [hf, AddMonoidHom.mem_ker]
  have hrange : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr hsurj
  have h1 : (H.map f).index = (H ⊔ f.ker).index := by
    rw [AddSubgroup.index_map, hrange, AddSubgroup.index_top, mul_one]
  have h2 : H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index = H.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  have h3 : H.relIndex (H ⊔ f.ker) = H.relIndex f.ker := by
    rw [sup_comm]
    exact AddSubgroup.relIndex_sup_right (K := H) (H := f.ker)
  rw [← h2, h3, ← h1, hfree, hker]

/-- The torsion index is nonzero and bounded by the order of the torsion subgroup. -/
lemma relIndex_torsion_bound {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (H : AddSubgroup A) :
    H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ≠ 0 ∧
      H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ≤
        Nat.card (Submodule.torsion ℤ A).toAddSubgroup := by
  have hfin0 : Finite (Submodule.torsion ℤ A) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  have hfin : Finite (Submodule.torsion ℤ A).toAddSubgroup := hfin0
  have hdvd : H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ∣
      Nat.card (Submodule.torsion ℤ A).toAddSubgroup := AddSubgroup.relIndex_dvd_card _ _
  have hpos : 0 < Nat.card (Submodule.torsion ℤ A).toAddSubgroup := Nat.card_pos
  refine ⟨?_, Nat.le_of_dvd hpos hdvd⟩
  intro h0
  rw [h0, zero_dvd_iff] at hdvd
  exact hpos.ne' hdvd

/-- A bounded monotone sequence of natural numbers is eventually constant. -/
lemma eventually_const_of_monotone_of_le (τ : ℕ → ℕ) (hmono : Monotone τ) (B : ℕ)
    (hB : ∀ n, τ n ≤ B) : ∃ N, ∀ n, N ≤ n → τ n = τ N := by
  have hbdd : BddAbove (Set.range τ) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hB n
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty τ) hbdd
  refine ⟨N, fun n hn ↦ le_antisymm ?_ (hmono hn)⟩
  have hle : τ n ≤ sSup (Set.range τ) := le_csSup hbdd ⟨n, rfl⟩
  exact hle.trans (le_of_eq hN.symm)

/-- **Descent growth for finitely generated abelian groups** (no arithmetic input):
`#(A / 2ⁿ⁺¹ A) = 2 ^ rank A * #(A / 2ⁿ A)` for all sufficiently large `n`. -/
theorem card_quotient_range_nsmul_pow_succ {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ N, ∀ n, N ≤ n →
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : A →+ A).range) =
        2 ^ Module.finrank ℤ A * Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) := by
  obtain ⟨N, hN⟩ := eventually_const_of_monotone_of_le
    (fun n ↦ (nsmulAddMonoidHom (α := A) (2 ^ n)).range.relIndex
      (Submodule.torsion ℤ A).toAddSubgroup)
    (monotone_nat_of_le_succ fun n ↦ Nat.le_of_dvd
      (Nat.pos_of_ne_zero (relIndex_torsion_bound _).1)
      (AddSubgroup.relIndex_dvd_of_le_left _ (range_nsmul_pow_succ_le 2 n)))
    (Nat.card (Submodule.torsion ℤ A).toAddSubgroup) (fun n ↦ (relIndex_torsion_bound _).2)
  refine ⟨N, fun n hn ↦ ?_⟩
  have e1 := index_range_nsmul_eq (A := A) (2 ^ (n + 1))
  have e2 := index_range_nsmul_eq (A := A) (2 ^ n)
  rw [hN (n + 1) (by omega)] at e1
  rw [hN n hn] at e2
  show (nsmulAddMonoidHom (α := A) (2 ^ (n + 1))).range.index =
    2 ^ Module.finrank ℤ A * (nsmulAddMonoidHom (α := A) (2 ^ n)).range.index
  rw [e1, e2]
  ring

theorem pow_smul_of_le {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m ≤ n) (y : A) :
    2 ^ m • 2 ^ (n - m) • y = 2 ^ n • y := by
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

/-- `A[2 ^ m] ⊆ A[2 ^ n]` for `m ≤ n`. -/
theorem pow_smul_eq_zero_of_le {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m ≤ n) {a : A}
    (ha : 2 ^ m • a = 0) : 2 ^ n • a = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul, ha, smul_zero]

/-- If `A[2]` is finite, every fibre of doubling is finite. -/
theorem fiber_finite {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite) (z : A) :
    {w : A | 2 • w = z}.Finite := by
  by_cases h : ∃ w₀ : A, 2 • w₀ = z
  · obtain ⟨w₀, h₀⟩ := h
    refine (hK.image (w₀ + ·)).subset fun w hw ↦ ⟨w - w₀, ?_, show w₀ + (w - w₀) = w by abel⟩
    change 2 • (w - w₀) = 0
    rw [nsmul_sub, show 2 • w = z from hw, h₀, sub_self]
  · exact Set.finite_empty.subset fun w hw ↦ absurd ⟨w, hw⟩ h

/-- If `A[2]` is finite, every layer `A[2 ^ n]` is finite. -/
theorem layer_finite {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite) (n : ℕ) :
    {a : A | 2 ^ n • a = 0}.Finite := by
  induction n with
  | zero => exact (Set.finite_singleton (0 : A)).subset fun a ha ↦ by simpa using ha
  | succ n ih =>
    refine (ih.preimage' (f := fun a : A ↦ 2 • a) fun b _ ↦ fiber_finite hK b).subset fun a ha ↦ ?_
    change 2 ^ n • 2 • a = 0
    rw [smul_smul, ← pow_succ]
    exact ha

/-- Pigeonhole: a finite set containing, for every `N`, an element divisible by `2 ^ N` contains
an element divisible by every power of `2`. -/
theorem exists_mem_divisible {A : Type*} [AddCommGroup A] {F : Set A} (hF : F.Finite)
    (h : ∀ N : ℕ, ∃ u ∈ F, ∃ y : A, 2 ^ N • y = u) :
    ∃ u ∈ F, ∀ n : ℕ, ∃ y : A, 2 ^ n • y = u := by
  by_contra hc
  have hc' : ∀ u ∈ F, ∃ n : ℕ, ∀ y : A, 2 ^ n • y ≠ u := by
    intro u hu
    by_contra hn
    refine hc ⟨u, hu, fun n ↦ ?_⟩
    by_contra hy
    exact hn ⟨n, fun y hyu ↦ hy ⟨y, hyu⟩⟩
  choose! m hm using hc'
  obtain ⟨M, hM⟩ := (hF.image m).bddAbove
  obtain ⟨u, hu, y, rfl⟩ := h M
  have hle : m (2 ^ M • y) ≤ M := hM ⟨_, hu, rfl⟩
  exact hm _ hu (2 ^ (M - m (2 ^ M • y)) • y) (pow_smul_of_le hle y)

/-- Finite branching: if `A[2]` is finite, every element divisible by all powers of `2` has a
half with the same property. -/
theorem exists_divisible_half {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    {z : A} (hz : ∀ n : ℕ, ∃ y : A, 2 ^ n • y = z) :
    ∃ w : A, (∀ n : ℕ, ∃ y : A, 2 ^ n • y = w) ∧ 2 • w = z := by
  obtain ⟨w, hw, hd⟩ := exists_mem_divisible (fiber_finite hK z) fun N ↦ by
    obtain ⟨y, hy⟩ := hz (N + 1)
    refine ⟨2 ^ N • y, ?_, y, rfl⟩
    change 2 • 2 ^ N • y = z
    rw [smul_smul, ← pow_succ']
    exact hy
  exact ⟨w, hd, hw⟩

/-- If `A[2]` is finite, a nonzero element of `A[2]` divisible by every power of `2` starts a
compatible tower. -/
theorem tower_of_divisible {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    {x : A} (hx0 : x ≠ 0) (hx2 : 2 • x = 0) (hx : ∀ n : ℕ, ∃ y : A, 2 ^ n • y = x) :
    ∃ t : ℕ → A, t 0 ≠ 0 ∧ 2 • t 0 = 0 ∧ ∀ n, 2 • t (n + 1) = t n := by
  choose half hhalf using fun z : {z : A // ∀ n : ℕ, ∃ y : A, 2 ^ n • y = z} ↦
    exists_divisible_half hK z.2
  let t : ℕ → {z : A // ∀ n : ℕ, ∃ y : A, 2 ^ n • y = z} :=
    fun n ↦ Nat.rec ⟨x, hx⟩ (fun _ z ↦ ⟨half z, (hhalf z).1⟩) n
  exact ⟨fun n ↦ (t n).1, hx0, hx2, fun n ↦ (hhalf (t n)).2⟩

/-- **Stationarity from finite `A[2]` and no tower.** For every abelian group `A`: if `A[2]` is
finite and `A` has no compatible `2`-division tower, the counts `#A[2 ^ n]` are eventually
nonzero and constant. -/
theorem stationary_of_finite_of_no_tower {A : Type*} [AddCommGroup A]
    (hK : {a : A | 2 • a = 0}.Finite)
    (hT : ¬ ∃ x : ℕ → A, x 0 ≠ 0 ∧ 2 • x 0 = 0 ∧ ∀ n, 2 • x (n + 1) = x n) :
    ∃ N : ℕ, ∀ n, N ≤ n → Nat.card {a : A // 2 ^ n • a = 0} ≠ 0 ∧
      Nat.card {a : A // 2 ^ (n + 1) • a = 0} = Nat.card {a : A // 2 ^ n • a = 0} := by
  have hstab : ∃ N : ℕ, ∀ n ≥ N, {a : A | 2 ^ (n + 1) • a = 0} ⊆ {a : A | 2 ^ n • a = 0} := by
    by_contra hc
    refine hT ?_
    have hc' : ∀ N : ℕ, ∃ n ≥ N,
        ¬ {a : A | 2 ^ (n + 1) • a = 0} ⊆ {a : A | 2 ^ n • a = 0} := by
      intro N
      by_contra hn
      exact hc ⟨N, fun n hn' ↦ by
        by_contra hs
        exact hn ⟨n, hn', hs⟩⟩
    obtain ⟨u, ⟨hu2, hu0⟩, hud⟩ := exists_mem_divisible
      (F := {a : A | 2 • a = 0} \ {0}) (hK.subset Set.sdiff_subset) fun N ↦ by
        obtain ⟨n, hn, hs⟩ := hc' N
        obtain ⟨y, hy1, hy0⟩ := Set.not_subset.mp hs
        refine ⟨2 ^ n • y, ⟨?_, hy0⟩, 2 ^ (n - N) • y, pow_smul_of_le hn y⟩
        change 2 • 2 ^ n • y = 0
        rw [smul_smul, ← pow_succ']
        exact hy1
    exact tower_of_divisible hK hu0 hu2 hud
  obtain ⟨N, hN⟩ := hstab
  refine ⟨N, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hfin : Finite {a : A // 2 ^ n • a = 0} := Set.finite_coe_iff.mpr (layer_finite hK n)
    have hne : Nonempty {a : A // 2 ^ n • a = 0} := ⟨⟨0, smul_zero _⟩⟩
    exact Nat.card_pos.ne'
  · have he : {a : A | 2 ^ (n + 1) • a = 0} = {a : A | 2 ^ n • a = 0} :=
      (hN n hn).antisymm fun a ha ↦ pow_smul_eq_zero_of_le n.le_succ ha
    change Nat.card {a : A | 2 ^ (n + 1) • a = 0} = Nat.card {a : A | 2 ^ n • a = 0}
    rw [he]

theorem weakBSD_small (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  haveI := h1 K E
  obtain ⟨N1, hN1⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  obtain ⟨N2, hN2⟩ := stationary_of_finite_of_no_tower
    (Set.finite_coe_iff.mp (h2 K E)) (h3 K E)
  obtain ⟨L, a, hL, ha, N3, hN3⟩ := h4 K E
  have e1 := hN1 (max N1 (max N2 N3)) (le_max_left _ _)
  have e2 := (hN2 (max N1 (max N2 N3)) (le_trans (le_max_left _ _) (le_max_right _ _))).2
  obtain ⟨e3, e4⟩ := hN3 (max N1 (max N2 N3)) (le_trans (le_max_right _ _) (le_max_right _ _))
  beta_reduce at e2 e3 e4
  rw [e1, e2] at e4
  have hpow : 2 ^ Module.finrank ℤ E.Point = 2 ^ a :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero e3) ((mul_assoc _ _ _).symm.trans e4)
  have key : Module.finrank ℤ E.Point = a := Nat.pow_right_injective (le_refl 2) hpow
  subst key
  exact ⟨L, hL, ha⟩

-- Local arithmetic and change of number field presentation.

section
open WeierstrassCurve WeierstrassCurve.Affine
private theorem points_map_equiv {K F : Type*} [Field K] [Field F] [DecidableEq K] [DecidableEq F]
    (e : K ≃+* F) (E : Affine K) :
    Nonempty (E.Point ≃+ (E.map e.toRingHom).toAffine.Point) := by
  letI : Algebra K F := e.toRingHom.toAlgebra
  let f := Point.map (W' := E) (Algebra.ofId K F)
  have hb : Function.Bijective f := by
    refine ⟨Point.map_injective _, ?_⟩
    rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, rfl⟩
    · obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      exact ⟨.some x y ((E.baseChange_nonsingular (Algebra.ofId K F).injective ..).mp h), rfl⟩
  exact ⟨AddEquiv.ofBijective f hb⟩
end

section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
section
variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
private lemma heightOneEquiv_exists (e : R ≃+* S) :
    ∃ p : HeightOneSpectrum R ≃ HeightOneSpectrum S, ∀ v, (p v).asIdeal = v.asIdeal.map e := by
  let f (v : HeightOneSpectrum R) : HeightOneSpectrum S :=
    .ofPrime (Ideal.map_prime_of_equiv e v.prime v.ne_bot)
  let g (w : HeightOneSpectrum S) : HeightOneSpectrum R :=
    .ofPrime (Ideal.map_prime_of_equiv e.symm w.prime w.ne_bot)
  refine ⟨⟨f, g, ?_, ?_⟩, fun _ ↦ rfl⟩
  · intro v
    apply HeightOneSpectrum.ext
    change (v.asIdeal.map e).map e.symm = _
    rw [Ideal.map_symm, Ideal.comap_map_of_bijective _ e.bijective]
  · intro v
    apply HeightOneSpectrum.ext
    change (v.asIdeal.map e.symm).map e = _
    rw [Ideal.map_symm, Ideal.map_comap_of_surjective _ e.surjective]

private lemma intValuation_equiv (e : R ≃+* S) {v : HeightOneSpectrum R} {w : HeightOneSpectrum S}
    (hw : w.asIdeal = v.asIdeal.map e) (a : R) : w.intValuation (e a) = v.intValuation a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  let g : Ideal R ≃* Ideal S :=
    { (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.toEquiv with
      map_mul' := fun I J ↦ Ideal.map_mul _ _ _ }
  have h := multiplicity_map_eq g (a := v.asIdeal) (b := Ideal.span {a})
  change multiplicity (v.asIdeal.map e) ((Ideal.span {a}).map e) = _ at h
  rw [Ideal.map_span, Set.image_singleton] at h
  rw [w.intValuation_eq_exp_neg_multiplicity (by simpa using ha),
    v.intValuation_eq_exp_neg_multiplicity ha, hw, h]

private lemma valuation_equiv {K F : Type*} [Field K] [Field F]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    {v : HeightOneSpectrum R} {w : HeightOneSpectrum S} (hw : w.asIdeal = v.asIdeal.map d)
    (a : K) : w.valuation F (e a) = v.valuation K a := by
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective R a
  simp only [map_div₀, hc, valuation_of_algebraMap, intValuation_equiv d hw]
end
end

section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MonoidWithZeroHom
open scoped WithZero Topology WithZeroTopology
private lemma continuous_of_val_eq {A B : Type*} [Field A] [Field B]
    [va : Valued A ℤᵐ⁰] [vb : Valued B ℤᵐ⁰] (f : A ≃+* B)
    (hf : ∀ x, vb.v (f x) = va.v x) : Continuous f := by
  apply (uniformContinuous_of_continuousAt_zero f.toRingHom ?_).continuous
  simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _), true_and, forall_const]
  intro γ
  obtain ⟨y, hy⟩ := ValueGroup₀.restrict₀_surjective (.ofClass vb.v) γ.val
  change vb.v.restrict y = _ at hy
  have hy0 : y ≠ 0 := by intro h; subst y; exact γ.ne_zero (by simpa using hy.symm)
  use Units.mk0 (va.v.restrict (f.symm y)) (by simp [hy0])
  intro x hx
  change va.v.restrict x < va.v.restrict (f.symm y) at hx
  change vb.v.restrict (f x) < γ.val
  rw [← hy, Valuation.restrict_lt_iff, hf]
  simpa [Valuation.restrict_lt_iff, ← hf (f.symm y)] using hx

private lemma completions_equiv {R S K F : Type*}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [IsDedekindDomain S] [Field F] [Algebra S F] [IsFractionRing S F]
    (e : K ≃+* F) (v : HeightOneSpectrum R) (w : HeightOneSpectrum S)
    (hv : ∀ x, w.valuation F (e x) = v.valuation K x) :
    ∃ g : v.adicCompletion K ≃+* w.adicCompletion F,
      (∀ x, g (algebraMap K _ x) = algebraMap F _ (e x)) ∧
      ∃ d : v.adicCompletionIntegers K ≃+* w.adicCompletionIntegers F,
        ∀ x, g (algebraMap _ _ x) = algebraMap _ _ (d x) := by
  let f := WithVal.congr (v.valuation K) (w.valuation F) e
  have h : ∀ x, Valued.v (f x) = Valued.v x := fun x ↦ hv x.ofVal
  have hf := continuous_of_val_eq f h
  have hi := continuous_of_val_eq f.symm (fun x ↦ by simpa using (h (f.symm x)).symm)
  let c := UniformSpace.Completion.mapRingEquiv f hf hi
  let g := ((adicCompletion.equiv K v).trans c).trans (adicCompletion.equiv F w).symm
  have hg (x : K) : g (algebraMap K _ x) = algebraMap F _ (e x) := by
    apply adicCompletion.ext
    exact UniformSpace.Completion.mapRingHom_coe (f := f.toRingHom) hf (WithVal.toVal _ x)
  have hcont : Continuous g :=
    (adicCompletion.continuous_ofCompletion F w).comp
      (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion K v))
  have hval (x : v.adicCompletion K) : Valued.v (g x) = Valued.v x := by
    refine (denseRange_algebraMap K v).induction_on (p := fun z ↦ Valued.v (g z) = Valued.v z) x ?_ ?_
    · exact isClosed_eq ((Valued.continuous_valuation_of_surjective
        (valuedAdicCompletion_surjective F w)).comp hcont)
        (Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective K v))
    · intro a
      rw [hg]
      exact (valuedAdicCompletion_eq_valuation' _ _).trans
        ((hv a).trans (valuedAdicCompletion_eq_valuation' _ _).symm)
  let d : v.adicCompletionIntegers K ≃+* w.adicCompletionIntegers F :=
    { toFun := fun x ↦ ⟨g x, (hval x).le.trans x.property⟩
      invFun := fun y ↦ ⟨g.symm y, by
        change Valued.v (g.symm y) ≤ 1
        rw [← hval (g.symm y), g.apply_symm_apply]
        exact y.property⟩
      left_inv := fun _ ↦ Subtype.ext (g.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (g.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (g.map_add _ _)
      map_mul' := fun _ _ ↦ Subtype.ext (g.map_mul _ _) }
  exact ⟨g, hg, d, fun _ ↦ rfl⟩
end

section
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative Polynomial

section

section DVRMinimal

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_le_one_of_isIntegral (W : WeierstrassCurve K) [IsIntegral R W] :
    valuation K (maximalIdeal R) W.a₁ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₂ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₃ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₄ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₆ ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← integralModel_a₁_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₂_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₃_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₄_eq R W]; exact valuation_le_one _ _
  · rw [← integralModel_a₆_eq R W]; exact valuation_le_one _ _

private lemma withZero_mul_lt_mul_left {a b c : ℤᵐ⁰} (ha : 0 < a) (hbc : b < c) :
    a * b < a * c := by
  obtain ⟨ua, hua⟩ := WithZero.ne_zero_iff_exists.mp ha.ne'
  obtain ⟨uc, huc⟩ := WithZero.ne_zero_iff_exists.mp (lt_of_le_of_lt zero_le' hbc).ne'
  rw [← hua, ← huc]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, ← WithZero.coe_mul]; exact WithZero.zero_lt_coe _
  · obtain ⟨ub, hub⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← huc, ← hub] at hbc
    rw [← hub]
    rw [← WithZero.coe_mul, ← WithZero.coe_mul]
    exact WithZero.coe_lt_coe.mpr (mul_lt_mul_right (WithZero.coe_lt_coe.mp hbc) ua)

private lemma withZero_mul_lt_mul_right {a b c : ℤᵐ⁰} (hc : 0 < c) (hab : a < b) :
    a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact withZero_mul_lt_mul_left hc hab

private lemma withZero_pow_lt_pow {a : ℤᵐ⁰} (ha : 1 < a) {m n : ℕ} (hmn : m < n) :
    a ^ m < a ^ n := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep : a ^ n < a ^ (n + 1) := by
      rw [pow_succ]
      simpa using withZero_mul_lt_mul_left (pow_pos ha0 n) ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with h | rfl
    · exact lt_trans (ih h) hstep
    · exact hstep

private lemma val_add_eq_of_lt_left {v : Valuation K ℤᵐ⁰} {x y : K} (h : v x < v y) :
    v (x + y) = v y := by
  rw [add_comm]; exact v.map_add_eq_of_lt_left h

private lemma val_sub_eq_of_lt_left {v : Valuation K ℤᵐ⁰} {x y : K} (h : v x < v y) :
    v (x - y) = v y := by
  rw [sub_eq_add_neg, val_add_eq_of_lt_left (by simpa using h), v.map_neg]

private lemma val_sub_eq_of_lt_right {v : Valuation K ℤᵐ⁰} {x y : K} (h : v y < v x) :
    v (x - y) = v x := by
  rw [sub_eq_add_neg]; exact v.map_add_eq_of_lt_left (by simpa using h)

private lemma withZero_ofAdd_pow (z : ℤ) (n : ℕ) :
    (WithZero.coe (Multiplicative.ofAdd z) : ℤᵐ⁰) ^ n =
      WithZero.coe (Multiplicative.ofAdd ((n : ℤ) * z)) := by
  rw [← WithZero.coe_pow, ← ofAdd_nsmul, nsmul_eq_mul]

private lemma withZero_ofAdd_mul (a b : ℤ) :
    (WithZero.coe (Multiplicative.ofAdd a) : ℤᵐ⁰) * WithZero.coe (Multiplicative.ofAdd b) =
      WithZero.coe (Multiplicative.ofAdd (a + b)) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]

/-- If `W` and `⟨1, r, s, t⟩ • W` are both integral over a DVR `R`, then `r, s, t` have
valuation `≤ 1` (Silverman VII.1.3(b), unit-scale part, valid in every residue characteristic). -/
private lemma val_rst_le_one {W : WeierstrassCurve K} [IsIntegral R W]
    {r s t : K} (hInt : IsIntegral R (VariableChange.mk 1 r s t • W)) :
    valuation K (maximalIdeal R) r ≤ 1 ∧
    valuation K (maximalIdeal R) s ≤ 1 ∧
    valuation K (maximalIdeal R) t ≤ 1 := by
  set v := valuation K (maximalIdeal R)
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := val_le_one_of_isIntegral (R := R) W
  obtain ⟨hb1, hb2, hb3, hb4, hb6⟩ := val_le_one_of_isIntegral (R := R) (VariableChange.mk 1 r s t • W)
  have hb2' : v (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) ≤ 1 := by
    simpa [variableChange_a₂] using hb2
  have hb3' : v (W.a₃ + r * W.a₁ + 2 * t) ≤ 1 := by
    simpa [variableChange_a₃] using hb3
  have hb4' : v (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t) ≤ 1 := by
    simpa [variableChange_a₄] using hb4
  have hb6' : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁) ≤ 1 := by
    simpa [variableChange_a₆] using hb6
  have hv2_le : v (2 : K) ≤ 1 := by
    have := valuation_le_one (K := K) (maximalIdeal R) (2 : R)
    simpa [map_ofNat] using this
  have hv3_le : v (3 : K) ≤ 1 := by
    have := valuation_le_one (K := K) (maximalIdeal R) (3 : R)
    simpa [map_ofNat] using this
  have hmul_le_left {x y : K} (hy : v y ≤ 1) : v (x * y) ≤ v x := by
    rw [map_mul]; exact mul_le_of_le_one_right' hy
  have hmul_le_right {x y : K} (hx : v x ≤ 1) : v (x * y) ≤ v y := by
    rw [map_mul]; exact mul_le_of_le_one_left' hx
  have hr : v r ≤ 1 := by
    by_contra hr_gt
    push Not at hr_gt
    set M := max (v r ^ 3) (v t ^ 2)
    have hM1 : (1 : ℤᵐ⁰) < M :=
      lt_of_lt_of_le (by simpa using withZero_pow_lt_pow hr_gt (by decide : 0 < 3)) (le_max_left _ _)
    have hr3_le : v r ^ 3 ≤ M := le_max_left _ _
    have ht2_le : v t ^ 2 ≤ M := le_max_right _ _
    have hr_lt_r3 : v r < v r ^ 3 := by simpa using withZero_pow_lt_pow hr_gt (by decide : 1 < 3)
    have hr2_lt_r3 : v r ^ 2 < v r ^ 3 := withZero_pow_lt_pow hr_gt (by decide : 2 < 3)
    have ht_lt_M : v t < M := by
      rcases le_or_gt (v t) 1 with ht1 | ht1
      · exact lt_of_le_of_lt ht1 hM1
      · exact lt_of_lt_of_le (by simpa using withZero_pow_lt_pow ht1 (by decide : 1 < 2)) ht2_le
    have hrt_lt_M : v r * v t < M := by
      by_contra hge
      push Not at hge
      have h6 : M ^ 6 ≤ (v r * v t) ^ 6 := pow_le_pow_left' hge 6
      have hpow : (v r * v t) ^ 6 = (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      have h5 : (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3 ≤ M ^ 5 := by
        calc (v r ^ 3) ^ 2 * (v t ^ 2) ^ 3
            ≤ M ^ 2 * M ^ 3 := mul_le_mul' (pow_le_pow_left' hr3_le 2) (pow_le_pow_left' ht2_le 3)
          _ = M ^ 5 := by rw [← pow_add]
      exact not_lt_of_ge (h6.trans (hpow ▸ h5)) (withZero_pow_lt_pow hM1 (by decide : 5 < 6))
    have hrest : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃ - r * t * W.a₁) < M := by
      have t1 : v W.a₆ < M := lt_of_le_of_lt ha6 hM1
      have t2 : v (r * W.a₄) < M := lt_of_le_of_lt (hmul_le_left ha4) (lt_of_lt_of_le hr_lt_r3 hr3_le)
      have t3 : v (r ^ 2 * W.a₂) < M := by
        calc v (r ^ 2 * W.a₂) ≤ v (r ^ 2) := hmul_le_left ha2
          _ = v r ^ 2 := map_pow v r 2
          _ < M := lt_of_lt_of_le hr2_lt_r3 hr3_le
      have t4 : v (t * W.a₃) < M := lt_of_le_of_lt (hmul_le_left ha3) ht_lt_M
      have t5 : v (r * t * W.a₁) < M := by
        calc v (r * t * W.a₁) ≤ v (r * t) := hmul_le_left ha1
          _ = v r * v t := map_mul v r t
          _ < M := hrt_lt_M
      have h12 : v (W.a₆ + r * W.a₄) < M := lt_of_le_of_lt (v.map_add _ _) (max_lt t1 t2)
      have h123 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂) < M := lt_of_le_of_lt (v.map_add _ _) (max_lt h12 t3)
      have h1234 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃) < M :=
        lt_of_le_of_lt (v.map_sub _ _) (max_lt h123 t4)
      exact lt_of_le_of_lt (v.map_sub _ _) (max_lt h1234 t5)
    have hr3_eq_t2 : v r ^ 3 = v t ^ 2 := by
      by_contra hne
      have hdom : v (r ^ 3 - t ^ 2) = M := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · dsimp only [M]; rw [max_eq_right hlt.le]
          rw [← map_pow v t 2]
          exact val_sub_eq_of_lt_left (v := v) (x := r ^ 3) (y := t ^ 2) (by simpa [map_pow] using hlt)
        · dsimp only [M]; rw [max_eq_left hgt.le]
          rw [← map_pow v r 3]
          exact val_sub_eq_of_lt_right (v := v) (x := r ^ 3) (y := t ^ 2) (by simpa [map_pow] using hgt)
      have heq_a6 : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ =
          (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ - t * W.a₃ - r * t * W.a₁) + (r ^ 3 - t ^ 2) := by ring
      rw [heq_a6] at hb6'
      rw [val_add_eq_of_lt_left (hdom.symm ▸ hrest), hdom] at hb6'
      exact not_lt_of_ge hb6' hM1
    have hr_ne0 : v r ≠ 0 := (lt_trans zero_lt_one hr_gt).ne'
    have ht_ne0 : v t ≠ 0 := by
      intro ht0
      rw [ht0, zero_pow (by decide : 2 ≠ 0)] at hr3_eq_t2
      exact pow_ne_zero 3 hr_ne0 hr3_eq_t2
    obtain ⟨mr, hmr⟩ := WithZero.ne_zero_iff_exists.mp hr_ne0
    obtain ⟨mt, hmt⟩ := WithZero.ne_zero_iff_exists.mp ht_ne0
    set a : ℤ := Multiplicative.toAdd mr
    set b : ℤ := Multiplicative.toAdd mt
    have hvr : v r = WithZero.coe (Multiplicative.ofAdd a) := by simp [a, ← hmr]
    have hvt : v t = WithZero.coe (Multiplicative.ofAdd b) := by simp [b, ← hmt]
    have ha_pos : 0 < a := by
      have : (WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) : ℤᵐ⁰) <
          WithZero.coe (Multiplicative.ofAdd a) := by simpa [← hvr] using hr_gt
      exact WithZero.coe_lt_coe.mp this
    have h3a2b : 3 * a = 2 * b := by
      rw [hvr, hvt, withZero_ofAdd_pow, withZero_ofAdd_pow] at hr3_eq_t2
      have h := Multiplicative.ofAdd.injective (WithZero.coe_inj.mp hr3_eq_t2)
      norm_num at h
      exact h
    set d : ℤ := b - a
    have hd_pos : 0 < d := by omega
    have ha_eq : a = 2 * d := by omega
    have hb_eq : b = 3 * d := by omega
    have hlt_ofAdd {x y : ℤ} (hxy : x < y) :
        (WithZero.coe (Multiplicative.ofAdd x) : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd y) :=
      WithZero.coe_lt_coe.mpr hxy
    have hs_le : v s ≤ WithZero.coe (Multiplicative.ofAdd d) := by
      by_contra hs_gt
      push Not at hs_gt
      have hs1 : (1 : ℤᵐ⁰) < v s := lt_trans (by simpa using hlt_ofAdd hd_pos) hs_gt
      have hs_lt_s2 : v s < v s ^ 2 := by simpa using withZero_pow_lt_pow hs1 (by decide : 1 < 2)
      have hr_lt_s2 : v r < v s ^ 2 := by
        have hpow_d : (WithZero.coe (Multiplicative.ofAdd d) : ℤᵐ⁰) ^ 2 =
            WithZero.coe (Multiplicative.ofAdd (2 * d)) := by
          rw [withZero_ofAdd_pow]; norm_num
        rw [hvr, ha_eq, ← hpow_d]
        exact pow_lt_pow_left₀ hs_gt zero_le' (by decide : 2 ≠ 0)
      have h1_lt_s2 : (1 : ℤᵐ⁰) < v s ^ 2 := lt_trans hs1 hs_lt_s2
      have hrest2 : v (W.a₂ - s * W.a₁ + 3 * r) < v (s ^ 2) := by
        rw [map_pow]
        have c1 : v W.a₂ < v s ^ 2 := lt_of_le_of_lt ha2 h1_lt_s2
        have c2 : v (s * W.a₁) < v s ^ 2 := lt_of_le_of_lt (hmul_le_left ha1) hs_lt_s2
        have c3 : v (3 * r) < v s ^ 2 := lt_of_le_of_lt (hmul_le_right hv3_le) hr_lt_s2
        exact lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)) c3)
      rw [val_sub_eq_of_lt_left hrest2, map_pow] at hb2'
      exact not_lt_of_ge hb2' h1_lt_s2
    rcases eq_or_lt_of_le hv2_le with hv2_eq | hv2_lt
    · have h2t : v (2 * t) = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
        rw [map_mul, hv2_eq, one_mul, hvt, hb_eq]
      have h1_lt_3d : (1 : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
        simpa using hlt_ofAdd (show (0 : ℤ) < 3 * d by omega)
      have hrest3 : v (W.a₃ + r * W.a₁) < v (2 * t) := by
        rw [h2t]
        refine lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt ha3 h1_lt_3d) ?_)
        calc v (r * W.a₁) ≤ v r := hmul_le_left ha1
          _ = WithZero.coe (Multiplicative.ofAdd (2 * d)) := by rw [hvr, ha_eq]
          _ < WithZero.coe (Multiplicative.ofAdd (3 * d)) := hlt_ofAdd (by omega)
      rw [val_add_eq_of_lt_left hrest3, h2t] at hb3'
      exact not_lt_of_ge hb3' h1_lt_3d
    · have hv3_eq : v (3 : K) = 1 := by
        have h3 : (3 : K) = 2 + 1 := by norm_num
        rw [h3, val_add_eq_of_lt_left (by simpa using hv2_lt), map_one]
      have h3r2 : v (3 * r ^ 2) = WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        rw [map_mul, hv3_eq, one_mul, map_pow, hvr, ha_eq, withZero_ofAdd_pow]
        congr 2; ring
      have h1_lt_4d : (1 : ℤᵐ⁰) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        simpa using hlt_ofAdd (show (0 : ℤ) < 4 * d by omega)
      have h2st_lt : v (2 * s * t) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        rw [map_mul, map_mul]
        calc v 2 * v s * v t
            ≤ v 2 * WithZero.coe (Multiplicative.ofAdd d) * WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
              rw [hvt, hb_eq]; exact mul_le_mul_left (mul_le_mul_right hs_le _) _
          _ = v 2 * WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
              rw [mul_assoc, withZero_ofAdd_mul]; congr 3; ring
          _ < 1 * WithZero.coe (Multiplicative.ofAdd (4 * d)) :=
              withZero_mul_lt_mul_right (WithZero.zero_lt_coe _) hv2_lt
          _ = WithZero.coe (Multiplicative.ofAdd (4 * d)) := one_mul _
      have c1 : v W.a₄ < WithZero.coe (Multiplicative.ofAdd (4 * d)) := lt_of_le_of_lt ha4 h1_lt_4d
      have c2 : v (s * W.a₃) < WithZero.coe (Multiplicative.ofAdd (4 * d)) :=
        lt_of_le_of_lt (hmul_le_left ha3) (lt_of_le_of_lt hs_le (hlt_ofAdd (by omega)))
      have c3 : v (2 * r * W.a₂) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (2 * r * W.a₂) ≤ v (2 * r) := hmul_le_left ha2
          _ ≤ v r := hmul_le_right hv2_le
          _ = WithZero.coe (Multiplicative.ofAdd (2 * d)) := by rw [hvr, ha_eq]
          _ < _ := hlt_ofAdd (by omega)
      have c4 : v (t * W.a₁) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (t * W.a₁) ≤ v t := hmul_le_left ha1
          _ = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by rw [hvt, hb_eq]
          _ < _ := hlt_ofAdd (by omega)
      have c5 : v (r * s * W.a₁) < WithZero.coe (Multiplicative.ofAdd (4 * d)) := by
        calc v (r * s * W.a₁) ≤ v (r * s) := hmul_le_left ha1
          _ = v r * v s := map_mul _ _ _
          _ ≤ WithZero.coe (Multiplicative.ofAdd (2 * d)) * WithZero.coe (Multiplicative.ofAdd d) := by
              rw [hvr, ha_eq]; exact mul_le_mul_right hs_le _
          _ = WithZero.coe (Multiplicative.ofAdd (3 * d)) := by
              rw [withZero_ofAdd_mul]; congr 2; ring
          _ < _ := hlt_ofAdd (by omega)
      have heq_a4 : W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t =
          (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - t * W.a₁ - r * s * W.a₁ - 2 * s * t) + 3 * r ^ 2 := by ring
      rw [heq_a4] at hb4'
      have hrest4 : v (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - t * W.a₁ - r * s * W.a₁ - 2 * s * t) < v (3 * r ^ 2) := by
        rw [h3r2]
        have u1 := lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)
        have u2 := lt_of_le_of_lt (v.map_add _ _) (max_lt u1 c3)
        have u3 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u2 c4)
        have u4 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u3 c5)
        exact lt_of_le_of_lt (v.map_sub _ _) (max_lt u4 h2st_lt)
      rw [val_add_eq_of_lt_left hrest4, h3r2] at hb4'
      exact not_lt_of_ge hb4' h1_lt_4d
  have ht : v t ≤ 1 := by
    by_contra ht_gt
    push Not at ht_gt
    have ht_lt_t2 : v t < v t ^ 2 := by simpa using withZero_pow_lt_pow ht_gt (by decide : 1 < 2)
    have h1_lt_t2 : (1 : ℤᵐ⁰) < v t ^ 2 := lt_trans ht_gt ht_lt_t2
    have hr2_le : v (r ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hr 2
    have hr3_le : v (r ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hr 3
    have hrest6 : v (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - r * t * W.a₁) < v (t ^ 2) := by
      rw [map_pow]
      have c1 : v W.a₆ < v t ^ 2 := lt_of_le_of_lt ha6 h1_lt_t2
      have c2 : v (r * W.a₄) < v t ^ 2 := lt_of_le_of_lt ((hmul_le_left ha4).trans hr) h1_lt_t2
      have c3 : v (r ^ 2 * W.a₂) < v t ^ 2 := lt_of_le_of_lt ((hmul_le_left ha2).trans hr2_le) h1_lt_t2
      have c4 : v (r ^ 3) < v t ^ 2 := lt_of_le_of_lt hr3_le h1_lt_t2
      have c5 : v (t * W.a₃) < v t ^ 2 := lt_of_le_of_lt (hmul_le_left ha3) ht_lt_t2
      have c6 : v (r * t * W.a₁) < v t ^ 2 :=
        lt_of_le_of_lt ((hmul_le_left ha1).trans (hmul_le_right hr)) ht_lt_t2
      have u1 := lt_of_le_of_lt (v.map_add _ _) (max_lt c1 c2)
      have u2 := lt_of_le_of_lt (v.map_add _ _) (max_lt u1 c3)
      have u3 := lt_of_le_of_lt (v.map_add _ _) (max_lt u2 c4)
      have u4 := lt_of_le_of_lt (v.map_sub _ _) (max_lt u3 c5)
      exact lt_of_le_of_lt (v.map_sub _ _) (max_lt u4 c6)
    have heq6 : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ =
        (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - r * t * W.a₁) - t ^ 2 := by ring
    rw [heq6] at hb6'
    rw [val_sub_eq_of_lt_left hrest6, map_pow] at hb6'
    exact not_lt_of_ge hb6' h1_lt_t2
  have hs : v s ≤ 1 := by
    by_contra hs_gt
    push Not at hs_gt
    have hs_lt_s2 : v s < v s ^ 2 := by simpa using withZero_pow_lt_pow hs_gt (by decide : 1 < 2)
    have h1_lt_s2 : (1 : ℤᵐ⁰) < v s ^ 2 := lt_trans hs_gt hs_lt_s2
    have hrest2 : v (W.a₂ - s * W.a₁ + 3 * r) < v (s ^ 2) := by
      rw [map_pow]
      have c1 : v W.a₂ < v s ^ 2 := lt_of_le_of_lt ha2 h1_lt_s2
      have c2 : v (s * W.a₁) < v s ^ 2 := lt_of_le_of_lt (hmul_le_left ha1) hs_lt_s2
      have c3 : v (3 * r) < v s ^ 2 := lt_of_le_of_lt ((hmul_le_right hv3_le).trans hr) h1_lt_s2
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _) (max_lt c1 c2)) c3)
    rw [val_sub_eq_of_lt_left hrest2, map_pow] at hb2'
    exact not_lt_of_ge hb2' h1_lt_s2
  exact ⟨hr, hs, ht⟩

end DVRMinimal
end
end

section
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
private lemma dominating_disc {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [IsMinimal R W]
    (C : VariableChange K) [IsIntegral R (C • W)] :
    valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ := by
  have h := (maximalFor_iff_forall_gt.mp (IsMinimal.val_Δ_maximal (R := R) (W := W))).2
  have hle : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) :=
    le_of_not_gt (fun hh ↦ h hh inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) ≤
    (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma minimal_of_dominating_disc {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [IsIntegral R W]
    (h : ∀ (C : VariableChange K) [IsIntegral R (C • W)],
      valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ) :
    IsMinimal R W := by
  constructor
  apply maximalFor_iff_forall_gt.mpr
  simp only [one_smul]
  refine ⟨inferInstance, fun C hc hi ↦ ?_⟩
  haveI := hi
  apply (h C).not_gt
  change (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) <
    (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) at hc
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hc

private lemma integral_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [Algebra R K] [Algebra S F] (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (W : WeierstrassCurve K) [IsIntegral R W] : IsIntegral S (W.map e.toRingHom) := by
  obtain ⟨I, rfl⟩ := IsIntegral.integral (R := R) (W := W)
  refine ⟨I.map d.toRingHom, ?_⟩
  change I.map (e.toRingHom.comp (algebraMap R K)) = I.map ((algebraMap S F).comp d.toRingHom)
  congr 1
  exact RingHom.ext hc

private lemma minimal_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (hv : ∀ x, valuation F (maximalIdeal S) (e x) = valuation K (maximalIdeal R) x)
    (W : WeierstrassCurve K) [IsMinimal R W] : IsMinimal S (W.map e.toRingHom) := by
  haveI := integral_map d e hc W
  apply minimal_of_dominating_disc
  intro C hI
  let B := C.map e.symm.toRingHom
  have hB : B.map e.toRingHom = C := by simp [B, VariableChange.map_map]
  have hh : (B • W).map e.toRingHom = C • W.map e.toRingHom := by
    rw [← map_variableChange, hB]
  have hci (x : S) : e.symm (algebraMap S F x) = algebraMap R K (d.symm x) :=
    e.injective (by simp [hc])
  haveI : IsIntegral R (B • W) := by
    have hh' := integral_map d.symm e.symm hci (C • W.map e.toRingHom)
    rw [← hh, WeierstrassCurve.map_map] at hh'
    simpa using hh'
  rw [← hh, map_Δ, map_Δ]
  exact (hv _).le.trans ((dominating_disc W B).trans (hv _).symm.le)
end

section
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WithZero
/-- Two minimal equations for an elliptic curve differ by an integral change of variables. -/
private lemma lift_minimal_change {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal R W] (C : VariableChange K) [IsMinimal R (C • W)] :
    ∃ B : VariableChange R, B.map (algebraMap R K) = C := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hle := dominating_disc (R := R) W C
  haveI : IsIntegral R (C⁻¹ • (C • W)) := by simpa using (inferInstance : IsIntegral R W)
  have hge := dominating_disc (R := R) (C • W) C⁻¹
  have he : v (C • W).Δ = v W.Δ := le_antisymm hle (by simpa using hge)
  have hz : v W.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr W.Δ'.ne_zero
  rw [variableChange_Δ, map_mul, map_pow] at he
  have hp : v (↑C.u⁻¹ : K) ^ 12 = 1 := mul_right_cancel₀ hz (he.trans (one_mul _).symm)
  have hu : v (↑C.u : K) = 1 := by
    have := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
    simpa [Units.val_inv_eq_inv_val] using this
  have hu' : (↑C.u : K) ∈ MonoidHom.mker v := hu
  rw [show MonoidHom.mker v = _ from mker_valuation_eq_isUnitSubmonoid] at hu'
  obtain ⟨a, ha, h⟩ := hu'
  let b := (show IsUnit a from ha).unit
  have hb : Units.map (algebraMap R K).toMonoidHom b = C.u := Units.ext h
  have hbval : algebraMap R K (b : R) = (C.u : K) := h
  let B := VariableChange.mk b⁻¹ 0 0 0
  let C₀ := VariableChange.mk 1 C.r C.s C.t
  have hmul : B.map (algebraMap R K) * C = C₀ := by
    ext <;> simp [B, C₀, VariableChange.mul_def, hbval]
  have hI : IsIntegral R (C₀ • W) := by
    use B • (C • W).integralModel R
    rw [← hmul, mul_smul]
    exact (congrArg ((B.map (algebraMap R K)) • ·) (baseChange_integralModel_eq R (C • W)).symm).trans
      (map_variableChange _ _ _)
  obtain ⟨hr, hs, ht⟩ := val_rst_le_one hI
  obtain ⟨r, hr⟩ := exists_lift_of_le_one hr
  obtain ⟨s, hs⟩ := exists_lift_of_le_one hs
  obtain ⟨t, ht⟩ := exists_lift_of_le_one ht
  exact ⟨⟨b,r,s,t⟩, VariableChange.ext hb hr hs ht⟩
end

section
open WeierstrassCurve WeierstrassCurve.VariableChange
/-- The affine coordinate bijection, adapted from atlas-lean’s VariableChangePoint
(at commit 805f71dcbadd), preserves the point count in good reduction. -/
private lemma card_change {F : Type*} [Field F] (D : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] : Nat.card (D • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let f (C : VariableChange F) (p : F × F) : F × F :=
    (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.u ^ 2 * C.s * p.1 + C.t)
  have mul (A B : VariableChange F) (p) : f (A * B) p = f B (f A p) := by
    ext <;> simp only [f, mul_def, Units.val_mul] <;> ring
  have one (p) : f 1 p = p := by ext <;> simp [f, one_def]
  let g : F × F ≃ F × F := ⟨f D, f D⁻¹,
    fun p ↦ by rw [← mul, mul_inv_cancel, one],
    fun p ↦ by rw [← mul, inv_mul_cancel, one]⟩
  have he (p : F × F) : (D • W).toAffine.Equation p.1 p.2 ↔
      W.toAffine.Equation (g p).1 (g p).2 := by
    rcases p with ⟨x, y⟩
    change (D • W).toAffine.Equation x y ↔ W.toAffine.Equation
      (D.u ^ 2 * x + D.r) (D.u ^ 3 * y + D.u ^ 2 * D.s * x + D.t)
    rw [(D • W).toAffine.equation_iff_variableChange, W.toAffine.equation_iff_variableChange,
      ← mul_smul]
    simp only [Affine.equation_zero, variableChange_a₆, mul_def, one_mul, mul_zero, zero_add,
      Units.val_inv_eq_inv_val, inv_pow, mul_eq_zero, inv_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff, Units.ne_zero, false_or, inv_one, Units.val_one, one_pow]
    constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h
  exact Nat.card_congr ((D • W).toAffine.pointEquiv.trans
    ((g.subtypeEquiv he).optionCongr.trans W.toAffine.pointEquiv.symm))
end

section
open WeierstrassCurve Polynomial
private lemma split_change {F : Type*} [Field F] (V : VariableChange F) (W : WeierstrassCurve F) :
    let Q := fun I : WeierstrassCurve F ↦ C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
      C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)
    (Q W).Splits → (Q (V • W)).Splits := by
  intro Q h
  let u : F := V.u
  let j : F := ↑V.u⁻¹
  have hju : j * u = 1 := V.u.inv_mul
  let T := C u * X + C V.s
  have ht : T.natDegree ≤ 1 := by
    dsimp [T]; compute_degree
  have hconst : 54 * (V • W).b₆ - 3 * (V • W).b₂ * (V • W).b₄ + (V • W).a₂ * (V • W).c₄ =
      j ^ 6 * (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄ - V.s * W.a₁ * W.c₄ - V.s ^ 2 * W.c₄) := by
    simp only [variableChange_b₆, variableChange_b₂, variableChange_b₄, variableChange_a₂,
      variableChange_c₄, c₄, j]
    ring
  have hEq : Q (V • W) = C (j ^ 6) * (Q W).comp T := by
    dsimp only [Q]
    rw [hconst]
    simp only [ofNat_comp, map_ofNat, variableChange_c₄, variableChange_a₁, ← show j = (↑V.u⁻¹ : F) from rfl,
      add_comp, mul_comp, sub_comp, pow_comp, C_comp, X_comp, T, map_pow, map_sub, map_mul, map_add]
    have hj : (C j : F[X]) * C u = 1 := by rw [← map_mul, hju, map_one]
    linear_combination (norm := ring) -(C j ^ 4 * C W.c₄ * X ^ 2 *
      (C j * C u + 1) + C j ^ 5 * (C W.a₁ + 2 * C V.s) * C W.c₄ * X) * hj
  rw [hEq]
  exact (h.comp_of_natDegree_le_one ht).C_mul _
end

section
open WeierstrassCurve IsLocalRing Polynomial
section
variable {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
private lemma reduction_eq_change (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (A : WeierstrassCurve K) (T : WeierstrassCurve F) [IsMinimal R A] [IsMinimal S T]
    (B : VariableChange S) (hB : B.map (algebraMap S F) • A.map e.toRingHom = T) :
    T.reduction S = B.map (residue S) • (A.reduction R).map (ResidueField.mapEquiv d).toRingHom := by
  have hI : T.integralModel S = B • (A.integralModel R).map d.toRingHom := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective S F)
    change (T.integralModel S).baseChange F = (B • (A.integralModel R).map d.toRingHom).map (algebraMap S F)
    rw [baseChange_integralModel_eq, ← hB, ← map_variableChange]
    congr 1
    calc A.map e.toRingHom = ((A.integralModel R).baseChange K).map e.toRingHom := by
          rw [baseChange_integralModel_eq]
      _ = _ := congrArg (A.integralModel R).map
          (show e.toRingHom.comp (algebraMap R K) = (algebraMap S F).comp d.toRingHom from RingHom.ext hc)
  unfold reduction
  rw [hI, ← map_variableChange]
  rfl

private lemma mult_iff_red (A : WeierstrassCurve K) [IsMinimal R A] :
    HasMultiplicativeReduction R A ↔ (A.reduction R).Δ = 0 ∧ (A.reduction R).c₄ ≠ 0 := by
  rw [hasMultiplicativeReduction_iff]
  simp only [show IsMinimal R A from inferInstance, true_and, reduction, map_Δ, map_c₄,
    residue_eq_zero_iff, ← integralModel_Δ_eq R A, ← integralModel_c₄_eq R A,
    IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem,
    IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  rw [ne_eq, residue_eq_zero_iff]
  rfl

private lemma split_iff_red (A : WeierstrassCurve K) [IsMinimal R A] :
    let I := A.reduction R
    HasSplitMultiplicativeReduction R A ↔ HasMultiplicativeReduction R A ∧
      (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X - C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)).Splits := by
  dsimp only
  rw [hasSplitMultiplicativeReduction_iff]
  simp only [reduction, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_pow, Polynomial.map_C, map_Δ, map_a₁, map_a₂, map_c₄, map_b₂, map_b₄,
    map_b₆, map_sub, map_mul, map_add, map_ofNat, Polynomial.map_ofNat]
  constructor <;> rintro ⟨h, hs⟩ <;> exact ⟨h, hs⟩
end
end

section
open WeierstrassCurve IsLocalRing Polynomial
private lemma split_map_forward {k l : Type*} [Field k] [Field l] (U : WeierstrassCurve k) (f : k ≃+* l) :
    let Qk (U : WeierstrassCurve k) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
    let Ql (U : WeierstrassCurve l) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
    (Qk U).Splits → (Ql (U.map f.toRingHom)).Splits := by
  intro Qk Ql h
  have hmap := h.map f.toRingHom
  simpa only [Qk, Ql, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_a₁, map_a₂, map_c₄, map_b₂,
    map_b₄, map_b₆, map_pow, map_add, map_mul, map_sub, map_ofNat, Polynomial.map_ofNat] using hmap

private lemma factor_of_reduction {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (W : WeierstrassCurve K) (Y : WeierstrassCurve F)
    (d : ResidueField R ≃+* ResidueField S) (B : VariableChange (ResidueField S))
    (hred : (Y.minimal S).reduction S = B • ((W.minimal R).reduction R).map d.toRingHom) :
    Y.localEulerFactor S = W.localEulerFactor R := by
  classical
  let A := W.minimal R
  let T := Y.minimal S
  let I := A.reduction R
  let J := T.reduction S
  change J = B • I.map d.toRingHom at hred
  have hg : HasGoodReduction S T ↔ HasGoodReduction R A := by
    rw [hasGoodReduction_iff_isElliptic_reduction, hasGoodReduction_iff_isElliptic_reduction]
    change J.IsElliptic ↔ I.IsElliptic
    simp [hred, isElliptic_iff, variableChange_Δ]
  have hm : HasMultiplicativeReduction S T ↔ HasMultiplicativeReduction R A := by
    rw [mult_iff_red, mult_iff_red]
    change J.Δ = 0 ∧ J.c₄ ≠ 0 ↔ I.Δ = 0 ∧ I.c₄ ≠ 0
    simp [hred, variableChange_Δ, variableChange_c₄]
  let QI (U : WeierstrassCurve (ResidueField R)) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
  let QJ (U : WeierstrassCurve (ResidueField S)) := C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
      C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)
  have hs : HasSplitMultiplicativeReduction S T ↔ HasSplitMultiplicativeReduction R A := by
    have ht : HasSplitMultiplicativeReduction S T ↔ HasMultiplicativeReduction S T ∧ (QJ J).Splits := split_iff_red T
    have ha : HasSplitMultiplicativeReduction R A ↔ HasMultiplicativeReduction R A ∧ (QI I).Splits := split_iff_red A
    rw [ht, ha, hm]
    apply and_congr_right
    intro _
    change (QJ J).Splits ↔ (QI I).Splits
    rw [hred]
    constructor
    · intro h
      have hh := split_change B⁻¹ (B • I.map d.toRingHom) h
      rw [inv_smul_smul] at hh
      have ht := split_map_forward _ d.symm hh
      simpa [WeierstrassCurve.map_map, QI] using ht
    · intro h
      exact split_change B _ (split_map_forward I d h)
  have hc (h : HasGoodReduction R A) : Nat.card J.toAffine.Point = Nat.card I.toAffine.Point := by
    haveI : I.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp h
    obtain ⟨g⟩ := points_map_equiv d I.toAffine
    rw [hred, card_change]
    exact Nat.card_congr g.symm.toEquiv
  have hn : Nat.card (ResidueField S) = Nat.card (ResidueField R) := Nat.card_congr d.symm.toEquiv
  unfold localEulerFactor localPowerSeries localPolynomial
  by_cases h : HasGoodReduction R A
  · simp only [← show A = W.minimal R from rfl, ← show T = Y.minimal S from rfl,
      if_pos h, if_pos (hg.mpr h), hn]
    rw [show Nat.card (T.reduction S).toAffine.Point = Nat.card (A.reduction R).toAffine.Point from hc h]
  · simp only [← show A = W.minimal R from rfl, ← show T = Y.minimal S from rfl,
      if_neg h, if_neg (hg.not.mpr h), hn, hs, hm]
end

open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
private lemma local_factor_map {R S K F : Type*} [CommRing R] [CommRing S] [Field K] [Field F]
    [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    (d : R ≃+* S) (e : K ≃+* F)
    (hc : ∀ x, e (algebraMap R K x) = algebraMap S F (d x))
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map e.toRingHom).localEulerFactor S = W.localEulerFactor R := by
  let A := W.minimal R
  let Y := W.map e.toRingHom
  let T := Y.minimal S
  have hv := valuation_equiv d e hc (v := maximalIdeal R) (w := maximalIdeal S)
    (IsLocalRing.map_ringEquiv_maximalIdeal d).symm
  haveI : A.IsElliptic := by dsimp [A, minimal]; infer_instance
  haveI := minimal_map d e hc hv A
  let C := (Y.exists_isMinimal S).choose * ((W.exists_isMinimal R).choose.map e.toRingHom)⁻¹
  have hC : C • A.map e.toRingHom = T := by
    dsimp only [C, A, T, minimal]
    rw [← map_variableChange, mul_smul, inv_smul_smul]
  haveI : IsMinimal S (C • A.map e.toRingHom) := hC ▸ inferInstanceAs (IsMinimal S T)
  obtain ⟨B, hb⟩ := lift_minimal_change (R := S) (A.map e.toRingHom) C
  apply factor_of_reduction W Y (IsLocalRing.ResidueField.mapEquiv d) (B.map (IsLocalRing.residue S))
  exact reduction_eq_change d e hc A T B (hb ▸ hC)

open NumberField IsDedekindDomain.HeightOneSpectrum
/-- A field isomorphism reindexes the Euler product and preserves its factors. -/
private lemma LFunction_map {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
    (e : K ≃+* F) (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map e.toRingHom).LFunction = W.LFunction := by
  let d := RingOfIntegers.mapRingEquiv e
  obtain ⟨p, hp⟩ := heightOneEquiv_exists d
  let f (v : HeightOneSpectrum (𝓞 F)) := ((W.map e.toRingHom).baseChange (v.adicCompletion F)).localEulerFactor
    (v.adicCompletionIntegers F)
  letI : UniformSpace (ArithmeticFunction ℤ) := ArithmeticFunction.uniformSpace
  unfold LFunction ArithmeticFunction.eulerProduct
  rw [← p.tprod_eq f]
  apply tprod_congr
  intro v
  obtain ⟨g, hg, D, hD⟩ := completions_equiv e v (p v)
    (valuation_equiv d e (fun _ ↦ rfl) (hp v))
  have hY : (W.map e.toRingHom).baseChange ((p v).adicCompletion F) =
      (W.baseChange (v.adicCompletion K)).map g.toRingHom :=
    congrArg W.map (show ((algebraMap F _).comp e.toRingHom) = g.toRingHom.comp (algebraMap K _) from
      RingHom.ext (fun x ↦ (hg x).symm))
  dsimp only [f]
  rw [hY]
  haveI : (W.baseChange (v.adicCompletion K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (v.adicCompletion K))).IsElliptic
  exact local_factor_map D g hD _

theorem main : H1 → H2 → H3 → H4 → type_of% @WeierstrassCurve.Affine.NumberField.weakBSD := by
  intro h1 h2 h3 h4 K _ _ _ E hE
  classical
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let e : K ≃+* Shrink.{0} K := (Shrink.ringEquiv.{0} K).symm
  letI : NumberField (Shrink.{0} K) := NumberField.of_ringEquiv K _ e
  obtain ⟨L, hL, ha⟩ := weakBSD_small h1 h2 h3 h4 (Shrink.{0} K) (E.map e.toRingHom)
  obtain ⟨g⟩ := points_map_equiv e E
  have he := LFunction_map e E
  refine ⟨L, ⟨hL.1, fun s hs ↦ ?_⟩, ?_⟩
  · simpa only [WeierstrassCurve.LSeries, he] using hL.2 s hs
  · rw [g.toIntLinearEquiv.finrank_eq]
    exact ha

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1
