import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1
-- Credit: @KimChi-1226

/-!
# Bounding 2^n-torsion layer counts of Sha(E/ℚ) via 2-torsion finiteness and no 2-division tower

Splits `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1` (existence of a uniform bound `B` on
`#Ш(E)[2ⁿ]` for all `n`) into two orthogonal mathematical hypotheses:

* `H1`: finiteness of the 2-torsion subgroup `Ш(E)[2]` (already proved upstream as
  `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1`).
* `H2`: absence of a compatible infinite 2-division tower `x 0, x 1, ...` in `Ш(E)` starting from
  a nonzero element of `Ш(E)[2]`.

`main` uses pure abelian group theory (following the finite-branching pigeonhole argument of
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1` by `@carterleffen`): finiteness of `A[2]` makes
every doubling fiber and hence every layer `A[2ⁿ]` finite; ruling out an infinite 2-division tower
forces `A[2ⁿ] ⊆ A[2ᴺ]` for some `N` and all `n ≥ N` (and hence for all `n` by monotonicity), so
`B = #A[2ᴺ]` uniformly bounds `#A[2ⁿ]` for every `n : ℕ`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1

/-- Finiteness of the 2-torsion subgroup `Ш(E)[2]` over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // 2 • x = 0}

/-- Absence of a compatible 2-division tower in `Ш(E)` over `ℚ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ¬ ∃ x : ℕ → E.tateShafarevich, x 0 ≠ 0 ∧ 2 • x 0 = 0 ∧ ∀ n, 2 • x (n + 1) = x n

lemma pow_two_smul_sub {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m ≤ n) (y : A) :
    2 ^ m • 2 ^ (n - m) • y = 2 ^ n • y := by
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

lemma pow_two_torsion_mono {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m ≤ n) {a : A}
    (ha : 2 ^ m • a = 0) : 2 ^ n • a = 0 := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_smul, ha, smul_zero]

lemma doubling_fiber_finite {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    (z : A) : {w : A | 2 • w = z}.Finite := by
  by_cases h : ∃ w₀ : A, 2 • w₀ = z
  · obtain ⟨w₀, hw₀⟩ := h
    refine (hK.image (w₀ + ·)).subset fun w hw ↦ ⟨w - w₀, ?_, by abel⟩
    change 2 • (w - w₀) = 0
    rw [nsmul_sub, show 2 • w = z from hw, hw₀, sub_self]
  · exact Set.finite_empty.subset fun w hw ↦ absurd ⟨w, hw⟩ h

lemma torsion_layer_finite {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    (n : ℕ) : {a : A | 2 ^ n • a = 0}.Finite := by
  induction n with
  | zero =>
    exact (Set.finite_singleton (0 : A)).subset fun a ha ↦ by simpa using ha
  | succ n ih =>
    refine (ih.preimage' (f := fun a : A ↦ 2 • a) fun b _ ↦ doubling_fiber_finite hK b).subset
      fun a ha ↦ ?_
    change 2 ^ n • 2 • a = 0
    rw [smul_smul, ← pow_succ]
    exact ha

lemma exists_infinitely_two_divisible {A : Type*} [AddCommGroup A] {F : Set A} (hF : F.Finite)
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
  exact hm _ hu (2 ^ (M - m (2 ^ M • y)) • y) (pow_two_smul_sub hle y)

lemma exists_divisible_preimage {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    {z : A} (hz : ∀ n : ℕ, ∃ y : A, 2 ^ n • y = z) :
    ∃ w : A, (∀ n : ℕ, ∃ y : A, 2 ^ n • y = w) ∧ 2 • w = z := by
  obtain ⟨w, hw, hd⟩ := exists_infinitely_two_divisible (doubling_fiber_finite hK z) fun N ↦ by
    obtain ⟨y, hy⟩ := hz (N + 1)
    refine ⟨2 ^ N • y, ?_, y, rfl⟩
    change 2 • 2 ^ N • y = z
    rw [smul_smul, ← pow_succ']
    exact hy
  exact ⟨w, hd, hw⟩

lemma build_two_tower {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    {x : A} (hx0 : x ≠ 0) (hx2 : 2 • x = 0) (hx : ∀ n : ℕ, ∃ y : A, 2 ^ n • y = x) :
    ∃ t : ℕ → A, t 0 ≠ 0 ∧ 2 • t 0 = 0 ∧ ∀ n, 2 • t (n + 1) = t n := by
  choose half hhalf using fun z : {z : A // ∀ n : ℕ, ∃ y : A, 2 ^ n • y = z} ↦
    exists_divisible_preimage hK z.2
  let t : ℕ → {z : A // ∀ n : ℕ, ∃ y : A, 2 ^ n • y = z} :=
    fun n ↦ Nat.rec ⟨x, hx⟩ (fun _ z ↦ ⟨half z, (hhalf z).1⟩) n
  exact ⟨fun n ↦ (t n).1, hx0, hx2, fun n ↦ (hhalf (t n)).2⟩

lemma two_torsion_bounded {A : Type*} [AddCommGroup A] (hK : {a : A | 2 • a = 0}.Finite)
    (hT : ¬ ∃ x : ℕ → A, x 0 ≠ 0 ∧ 2 • x 0 = 0 ∧ ∀ n, 2 • x (n + 1) = x n) :
    ∃ B : ℕ, ∀ n : ℕ, Nat.card {a : A // (2 ^ n : ℕ) • a = 0} ≤ B := by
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
    obtain ⟨u, ⟨hu2, hu0⟩, hud⟩ := exists_infinitely_two_divisible
      (F := {a : A | 2 • a = 0} \ {0}) (hK.subset Set.sdiff_subset) fun N ↦ by
        obtain ⟨n, hn, hs⟩ := hc' N
        obtain ⟨y, hy1, hy0⟩ := Set.not_subset.mp hs
        refine ⟨2 ^ n • y, ⟨?_, hy0⟩, 2 ^ (n - N) • y, pow_two_smul_sub hn y⟩
        change 2 • 2 ^ n • y = 0
        rw [smul_smul, ← pow_succ']
        exact hy1
    exact build_two_tower hK hu0 hu2 hud
  obtain ⟨N, hN⟩ := hstab
  have hsub_all : ∀ n : ℕ, {a : A | 2 ^ n • a = 0} ⊆ {a : A | 2 ^ N • a = 0} := by
    intro n
    rcases le_total n N with hle | hle
    · exact fun a ha ↦ pow_two_torsion_mono hle ha
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction k with
      | zero => exact Set.Subset.rfl
      | succ k ih =>
        exact (hN (N + k) (Nat.le_add_right N k)).trans ih
  refine ⟨Nat.card {a : A // (2 ^ N : ℕ) • a = 0}, fun n ↦ ?_⟩
  have : Finite {a : A // (2 ^ N : ℕ) • a = 0} :=
    Set.finite_coe_iff.mpr (torsion_layer_finite hK N)
  refine Nat.card_le_card_of_injective
    (fun x : {a : A // (2 ^ n : ℕ) • a = 0} ↦ (⟨x.1, hsub_all n x.2⟩ : {a : A // (2 ^ N : ℕ) • a = 0}))
    (fun a b hab ↦ Subtype.ext (congrArg (fun z : {a : A // (2 ^ N : ℕ) • a = 0} ↦ z.1) hab))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2.H1 := by
  intro h1 h2 E _
  exact two_torsion_bounded (Set.finite_coe_iff.mp (h1 E)) (h2 E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1
