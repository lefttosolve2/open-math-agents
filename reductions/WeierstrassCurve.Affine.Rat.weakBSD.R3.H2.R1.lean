import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2
-- Credit: @KimChi-1226

/-!
# Splitting Kolyvagin's rank-0 theorem via single-integer descent and analytic continuation

Splits `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2` (analytic rank `0` implies algebraic rank `0`
for every elliptic curve `E` over `ℚ`) into three genuine mathematical ingredients:

* `H1`: Hasse-Weil analytic continuation over `ℚ` (`HasAnalyticContinuation E L`, i.e. modularity).
* `H2`: Mordell-Weil finite generation over `ℚ` (`Module.Finite ℤ E.Point`, already proved upstream
  as `WeierstrassCurve.Affine.Rat.weakBSD.R1.H1`).
* `H3`: Kolyvagin's single-modulus descent bound: whenever an analytic continuation `L` of `E`
  satisfies `L 1 ≠ 0`, there is an integer `m ≥ 2` with `|E(ℚ) / m E(ℚ)| < m * |E(ℚ)[m]|`
  (equivalently `|E(ℚ) / m E(ℚ)| = |E(ℚ)[m]|`, e.g. at any good prime `p` where `Ш(E)[p] = 0`).

Inside `main`, we prove without `sorry`:
1. The exact structure identity `|A / m A| = m ^ (Module.finrank ℤ A) * |A[m]|` for every finitely
   generated abelian group `A` and `m > 0`, using projectivity of the free quotient `A ⧸ A_tors`
   to split `A_tors ∩ m A = m A_tors`, combined with the first isomorphism theorem on finite `A_tors`.
   Notice that `H2` (finite generation) is genuinely essential: `ℚ` satisfies `|ℚ / 2ℚ| = 1 < 2 * |ℚ[2]|`
   yet has rank `1`.
2. Uniqueness of meromorphic continuation (`HasseWeil.HasMeromorphicContinuation.unique`) transfers
   `meromorphicOrderAt L 1 = 0` to `L_an 1 ≠ 0` on the analytic continuation from `H1`.
3. Combining the structure identity with `H3` forces `m ^ (Module.finrank ℤ E.Point) < m`, hence
   `Module.finrank ℤ E.Point = 0`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1

open Filter
open scoped Topology

/-- Hasse-Weil analytic continuation over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Mordell-Weil theorem over `ℚ`: `E(ℚ)` is finitely generated. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Single-modulus descent bound at non-vanishing central value `L(E, 1) ≠ 0`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → L 1 ≠ 0 →
    ∃ m : ℕ, 2 ≤ m ∧
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom m : E.Point →+ E.Point).range) <
        m * Nat.card {P : E.Point // m • P = 0}

lemma index_range_nsmul_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (m : ℕ) :
    (nsmulAddMonoidHom (α := A) m).range.index =
      (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup *
        m ^ Module.finrank ℤ A := by
  set T := Submodule.torsion ℤ A
  have hr : Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  have hsurj : Function.Surjective T.mkQ := T.mkQ_surjective
  set H := (nsmulAddMonoidHom (α := A) m).range
  set f : A →+ A ⧸ T := T.mkQ.toAddMonoidHom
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
    simp [f, AddMonoidHom.mem_ker]
  have hrange : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr hsurj
  have h1 : (H.map f).index = (H ⊔ f.ker).index := by
    rw [AddSubgroup.index_map, hrange, AddSubgroup.index_top, mul_one]
  have h2 : H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index = H.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  have h3 : H.relIndex (H ⊔ f.ker) = H.relIndex f.ker := by
    rw [sup_comm]
    exact AddSubgroup.relIndex_sup_right (K := H) (H := f.ker)
  rw [← h2, h3, ← h1, hfree, hker]

lemma relIndex_torsion_eq_card_torsion {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    {m : ℕ} (hm : 0 < m) :
    (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup =
      Nat.card {a : A // m • a = 0} := by
  set T := Submodule.torsion ℤ A
  have hfinT : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have hproj : Module.Projective ℤ (A ⧸ T) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  set ψ : T →+ T := nsmulAddMonoidHom m
  have hsub : (nsmulAddMonoidHom (α := A) m).range.addSubgroupOf T.toAddSubgroup = ψ.range := by
    ext t
    constructor
    · rintro ⟨a, ha⟩
      have hma : m • a = (t : A) := ha
      have hb_mem : a - s (T.mkQ a) ∈ T := by
        have hker : a - s (T.mkQ a) ∈ LinearMap.ker T.mkQ := by
          rw [LinearMap.mem_ker, map_sub]
          have hcomp : T.mkQ (s (T.mkQ a)) = T.mkQ a :=
            congrFun (congrArg DFunLike.coe hs) (T.mkQ a)
          rw [hcomp, sub_self]
        exact (SetLike.ext_iff.mp (Submodule.ker_mkQ T) (a - s (T.mkQ a))).mp hker
      refine ⟨⟨a - s (T.mkQ a), hb_mem⟩, Subtype.ext ?_⟩
      change m • (a - s (T.mkQ a)) = (t : A)
      have hs0 : m • s (T.mkQ a) = 0 := by
        have h1 : m • s (T.mkQ a) = s (T.mkQ (m • a)) := by
          rw [← map_nsmul, ← map_nsmul]
        have ht0 : T.mkQ (t : A) = 0 := LinearMap.mem_ker.mp ((Submodule.ker_mkQ T).symm ▸ t.2)
        rw [h1, hma, ht0, map_zero]
      rw [smul_sub, hs0, sub_zero, hma]
    · rintro ⟨u, rfl⟩
      exact ⟨(u : A), rfl⟩
  have hrel : (nsmulAddMonoidHom (α := A) m).range.relIndex T.toAddSubgroup = ψ.range.index := by
    change ((nsmulAddMonoidHom (α := A) m).range.addSubgroupOf T.toAddSubgroup).index = ψ.range.index
    rw [hsub]
  rw [hrel]
  have h1 : ψ.range.index * Nat.card ψ.range = Nat.card T := AddSubgroup.index_mul_card ψ.range
  have h2 : ψ.ker.index * Nat.card ψ.ker = Nat.card T := AddSubgroup.index_mul_card ψ.ker
  have hiso : ψ.ker.index = Nat.card ψ.range := by
    change Nat.card (T ⧸ ψ.ker) = Nat.card ψ.range
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv
  have hpos : 0 < Nat.card ψ.range := by
    have : Finite ψ.range := Subtype.finite
    have : Nonempty ψ.range := ⟨⟨0, ψ.range.zero_mem⟩⟩
    exact Nat.card_pos
  have hind : ψ.range.index = Nat.card ψ.ker := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h1, ← h2, hiso, mul_comm]
  rw [hind]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, by
        have hx : m • x.1 = 0 := x.2
        exact congrArg Subtype.val hx⟩
      invFun := fun y ↦ ⟨⟨y.1, by
        rw [Submodule.mem_torsion_iff]
        refine ⟨⟨(m : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hm.ne')⟩, ?_⟩
        change (m : ℤ) • y.1 = 0
        rw [natCast_zsmul]
        exact y.2⟩, Subtype.ext y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

lemma card_quotient_nsmul_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    {m : ℕ} (hm : 0 < m) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) m).range) =
      m ^ Module.finrank ℤ A * Nat.card {a : A // m • a = 0} := by
  change (nsmulAddMonoidHom (α := A) m).range.index = _
  rw [index_range_nsmul_eq m, relIndex_torsion_eq_card_torsion hm, mul_comm]

lemma analytic_apply_one_ne_zero_of_meromorphicOrderAt_zero
    {E : WeierstrassCurve ℚ} {L L_an : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hL_an : HasseWeil.HasAnalyticContinuation E L_an)
    (hord : meromorphicOrderAt L 1 = 0) : L_an 1 ≠ 0 := by
  have heq : L =ᶠ[𝓝[≠] 1] L_an :=
    HasseWeil.HasMeromorphicContinuation.unique hL hL_an.hasMeromorphicContinuation 1
  have hord_an : meromorphicOrderAt L_an 1 = 0 :=
    (meromorphicOrderAt_congr heq).symm.trans hord
  have han0 : analyticOrderAt L_an 1 = 0 := by
    rw [(hL_an.1 1).meromorphicOrderAt_eq] at hord_an
    cases h : analyticOrderAt L_an 1 with
    | top => simp [h] at hord_an
    | coe n =>
      simp [h] at hord_an
      exact_mod_cast hord_an
  exact (hL_an.1 1).analyticOrderAt_eq_zero.mp han0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H2 := by
  intro hcont hmw hkoly E _ L hL hord
  obtain ⟨L_an, hL_an⟩ := hcont E
  have hne : L_an 1 ≠ 0 :=
    analytic_apply_one_ne_zero_of_meromorphicOrderAt_zero hL hL_an hord
  obtain ⟨m, hm2, hlt⟩ := hkoly E L_an hL_an hne
  have hm0 : 0 < m := by omega
  have : Module.Finite ℤ E.Point := hmw E
  rw [card_quotient_nsmul_eq hm0] at hlt
  have hpow : m ^ Module.finrank ℤ E.Point < m := Nat.lt_of_mul_lt_mul_right hlt
  by_contra hrank
  have h1 : 1 ≤ Module.finrank ℤ E.Point := Nat.pos_of_ne_zero hrank
  have hge : m ≤ m ^ Module.finrank ℤ E.Point := by
    simpa only [pow_one] using Nat.pow_le_pow_right hm0 h1
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1
