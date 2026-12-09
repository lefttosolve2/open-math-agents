import OMAStatements.S_mo_258659
import Mathlib

/-!
# Proof of MO 258659: A generalization of the notion of induced representation

Source: https://mathoverflow.net/questions/258659

We establish all four parts of `OMA.S_mo_258659.main`:
1. The standard induced dual-numbers representation on `L₂(F, X)` is a (unital) dual-numbers
   representation and satisfies the OP's shifted commutativity identity whenever `π` has
   commuting components.
2. For any group `G` and any commuting dual-numbers representation `ρ = (ρ₀, ρ₁)` in any
   complex algebra `A` (here `ℬ(Y)`), we prove `ρ₁(1) = 0`, `ρ₁(b^m) = m · ρ₀(b)^{m-1} · ρ₁(b)`,
   the antisymmetric commutator identity `[ρ₀(a), ρ₀(b)] · ρ₁(c) + [ρ₀(a), ρ₀(c)] · ρ₁(b) = 0`,
   and `ρ₁([a, b]) = 0` for every commutator `[a, b]`. Thus `{g | ρ₁(g) = 0}` is a subgroup
   containing `[G, G]`, forcing `ρ₁(b) = 0` whenever `b^m ∈ [G, G]` for some `m ≥ 1` (hence
   `ρ₁ = 0` on every finite group) and `[ρ₀(a), ρ₀(u)] · ρ₁(b) = 0` for every torsion element `u`.
3. For the 1-dimensional Lie group `Isom(ℝ) = ℝ ⋊ ℤ/2ℤ`, every translation `(t, false)` is a
   commutator `[(t/2, false), (0, true)]` and every reflection `(t, true)` satisfies `a² = 1`,
   so every commuting dual-numbers representation `ρ` on any complex Hilbert space `Y` has
   `ρ₁ = 0` identically, even though `N ≅ ℝ` admits the smooth unitary-`π₀` commuting
   representation `t ↦ (1, t • 1)` on `ℂ` whose standard induced representation fails
   commutativity.
4. For the direct product `ℝ × S₃`, the same representation `t ↦ (1, t • 1)` on `N ≅ ℝ` yields
   a non-commuting standard induced representation on `L₂(S₃, ℂ)` and every commuting `ρ` must
   have `ρ₀|_{S₃}` acting abelianly on `im(ρ₁)`, yet `(t, s) ↦ (1, t • 1)` provides a
   norm-continuous unital commuting extension to `ℝ × S₃` on `ℂ`.
-/

open scoped Manifold ContDiff

namespace OMA_Helpers_mo_258659

open OMA.S_mo_258659

section Part1

private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : E →L[ℂ] E) (x : E) : (A * B) x = A (B x) := rfl

private lemma clm_add_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : E →L[ℂ] E) (x : E) : (A + B) x = A x + B x := rfl

private lemma clm_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (A : E →L[ℂ] E) (x : E) : (c • A) x = c • A x := rfl

private lemma clm_one_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) : (1 : E →L[ℂ] E) x = x := rfl

private lemma clm_zero_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) : (0 : E →L[ℂ] E) x = 0 := rfl

private lemma weightedShift_apply {F X : Type*} [Fintype F]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (T : F → (X →L[ℂ] X)) (idx : F → F) (ξ : PiLp 2 (fun _ : F => X)) (t : F) :
    (weightedShift T idx ξ).ofLp t = T t (ξ.ofLp (idx t)) := rfl

private lemma rightShift_apply {F X : Type*} [Group F] [Fintype F]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (s : F) (ξ : PiLp 2 (fun _ : F => X)) (t : F) :
    (rightShift s ξ).ofLp t = ξ.ofLp (t * s) := rfl

private lemma cocycle_mul {G F : Type*} [Group G] [Group F]
    (φ : G →* F) (σ : F → G) (hσ : ∀ t : F, φ (σ t) = t) (t : F) (a b : G) :
    cocycle φ σ hσ t a * cocycle φ σ hσ (t * φ a) b = cocycle φ σ hσ t (a * b) := by
  apply Subtype.ext
  change (σ t * a * (σ (t * φ a))⁻¹) * (σ (t * φ a) * b * (σ (t * φ a * φ b))⁻¹) =
    σ t * (a * b) * (σ (t * φ (a * b)))⁻¹
  rw [map_mul, ← mul_assoc t (φ a) (φ b)]
  group

private lemma cocycle_one {G F : Type*} [Group G] [Group F]
    (φ : G →* F) (σ : F → G) (hσ : ∀ t : F, φ (σ t) = t) (t : F) :
    cocycle φ σ hσ t 1 = 1 := by
  apply Subtype.ext
  change σ t * 1 * (σ (t * φ 1))⁻¹ = 1
  simp

private lemma part1 {G F X : Type*} [Group G] [Group F] [Fintype F]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (φ : G →* F) (σ : F → G) (hσ : ∀ t : F, φ (σ t) = t)
    (π : φ.ker → (X →L[ℂ] X) × (X →L[ℂ] X)) (hπ : IsDualRep π) :
    IsDualRep (inducedDualRep φ σ hσ π) ∧
    (IsUnitalDualRep π → IsUnitalDualRep (inducedDualRep φ σ hσ π)) ∧
    (HasCommutingComponents π →
      ∀ a b : G,
        (inducedDualRep φ σ hσ π a).1 * (inducedDualRep φ σ hσ π b).2 =
          rightShift (φ a) * (inducedDualRep φ σ hσ π b).2 *
            rightShift (φ (a * b))⁻¹ * (inducedDualRep φ σ hσ π a).1 *
            rightShift (φ b)) := by
  have hrep : IsDualRep (inducedDualRep φ σ hσ π) := by
    intro a b
    apply Prod.ext
    · ext ξ t
      dsimp only [inducedDualRep, dualMul]
      rw [clm_mul_apply, weightedShift_apply, weightedShift_apply, weightedShift_apply,
        ← cocycle_mul φ σ hσ t a b, hπ]
      simp [dualMul, map_mul, mul_assoc]
    · ext ξ t
      dsimp only [inducedDualRep, dualMul]
      rw [clm_add_apply, PiLp.add_apply, clm_mul_apply, clm_mul_apply,
        weightedShift_apply, weightedShift_apply, weightedShift_apply, weightedShift_apply,
        weightedShift_apply, ← cocycle_mul φ σ hσ t a b, hπ]
      simp [dualMul, map_mul, mul_assoc]
  refine ⟨hrep, ?_, ?_⟩
  · intro hunital
    refine ⟨hrep, ?_⟩
    apply Prod.ext
    · ext ξ t
      dsimp only [inducedDualRep]
      rw [weightedShift_apply, cocycle_one, hunital.2]
      simp
    · ext ξ t
      dsimp only [inducedDualRep]
      rw [weightedShift_apply, cocycle_one, hunital.2]
      simp
  · intro hcomm a b
    ext ξ t
    dsimp only [inducedDualRep]
    simp only [clm_mul_apply, weightedShift_apply, rightShift_apply]
    have ht : t * φ a * φ b * (φ (a * b))⁻¹ = t := by
      rw [map_mul, mul_inv_rev]
      group
    rw [ht]
    have hc := congrArg (fun T : X →L[ℂ] X => T (ξ.ofLp (t * φ a * φ b)))
      (hcomm (cocycle φ σ hσ t a) (cocycle φ σ hσ (t * φ a) b))
    simpa [clm_mul_apply] using hc

end Part1

section Part2

variable {G A : Type*} [Group G] [Ring A] [Algebra ℂ A]

omit [Algebra ℂ A] in
private lemma f1_one {f0 f1 : G → A}
    (hf0 : ∀ a b, f0 (a * b) = f0 a * f0 b)
    (hf1 : ∀ a b, f1 (a * b) = f0 a * f1 b + f1 a * f0 b)
    (hcomm : ∀ a b, f0 a * f1 b = f1 b * f0 a) :
    f1 1 = 0 := by
  have h1 : f1 1 = f0 1 * f1 1 + f0 1 * f1 1 := by
    have := hf1 1 1
    rw [mul_one, ← hcomm 1 1] at this
    exact this
  have hp : f0 1 * f0 1 = f0 1 := by simpa using (hf0 1 1).symm
  have h2 : f0 1 * f1 1 = f0 1 * f1 1 + f0 1 * f1 1 := by
    calc f0 1 * f1 1 = f0 1 * (f0 1 * f1 1 + f0 1 * f1 1) := by rw [← h1]
      _ = (f0 1 * f0 1) * f1 1 + (f0 1 * f0 1) * f1 1 := by
        rw [mul_add, ← mul_assoc]
      _ = f0 1 * f1 1 + f0 1 * f1 1 := by rw [hp]
  have h3 : f0 1 * f1 1 = 0 := by
    have := congrArg (fun x => x - f0 1 * f1 1) h2
    simpa using this.symm
  rw [h1, h3, add_zero]

omit [Algebra ℂ A] in
private lemma f0_one_mul_f1 {f0 f1 : G → A}
    (hf0 : ∀ a b, f0 (a * b) = f0 a * f0 b)
    (hf1 : ∀ a b, f1 (a * b) = f0 a * f1 b + f1 a * f0 b)
    (hcomm : ∀ a b, f0 a * f1 b = f1 b * f0 a) (a : G) :
    f0 1 * f1 a = f1 a := by
  have h := hf1 1 a
  rw [one_mul, f1_one hf0 hf1 hcomm, zero_mul, add_zero] at h
  exact h.symm

omit [Algebra ℂ A] in
private lemma f0_pow_succ {f0 : G → A}
    (hf0 : ∀ a b, f0 (a * b) = f0 a * f0 b) (b : G) :
    ∀ k : ℕ, f0 (b ^ (k + 1)) = f0 b ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, hf0, f0_pow_succ hf0 b k, ← pow_succ]

private lemma f1_pow_succ {f0 f1 : G → A}
    (hf0 : ∀ a b, f0 (a * b) = f0 a * f0 b)
    (hf1 : ∀ a b, f1 (a * b) = f0 a * f1 b + f1 a * f0 b)
    (hcomm : ∀ a b, f0 a * f1 b = f1 b * f0 a) (b : G) :
    ∀ k : ℕ, f1 (b ^ (k + 1)) = ((k + 1 : ℕ) : ℂ) • (f0 b ^ k * f1 b)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, hf1, f0_pow_succ hf0 b k, f1_pow_succ hf0 hf1 hcomm b k]
    rw [smul_mul_assoc, mul_assoc, ← hcomm b b, ← mul_assoc, ← pow_succ]
    have hcast : ((k + 2 : ℕ) : ℂ) = 1 + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast, add_smul, one_smul]

private lemma f1_eq_zero_of_pow_eq_zero {f0 f1 : G → A}
    (hf0 : ∀ a b, f0 (a * b) = f0 a * f0 b)
    (hf1 : ∀ a b, f1 (a * b) = f0 a * f1 b + f1 a * f0 b)
    (hcomm : ∀ a b, f0 a * f1 b = f1 b * f0 a)
    {b : G} {m : ℕ} (hm : 0 < m) (h0 : f1 (b ^ m) = 0) :
    f1 b = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  have h1 : ((k + 1 : ℕ) : ℂ) • (f0 b ^ k * f1 b) = 0 := by
    rw [← f1_pow_succ hf0 hf1 hcomm b k]
    exact h0
  have h2 : ((k + 1 : ℕ) : ℂ) • (f0 (b ^ (k + 1)) * f1 b) = 0 := by
    have := congrArg (fun x => f0 b * x) h1
    rw [mul_zero, mul_smul_comm, ← mul_assoc, ← pow_succ', ← f0_pow_succ hf0 b k] at this
    exact this
  have h3 : ((k + 1 : ℕ) : ℂ) • f1 b = 0 := by
    have := congrArg (fun x => f0 ((b ^ (k + 1))⁻¹) * x) h2
    rw [mul_zero, mul_smul_comm, ← mul_assoc, ← hf0, inv_mul_cancel,
      f0_one_mul_f1 hf0 hf1 hcomm] at this
    exact this
  have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h4 := congrArg (fun x => (((k + 1 : ℕ) : ℂ)⁻¹) • x) h3
  rw [smul_zero, smul_smul, inv_mul_cancel₀ hne, one_smul] at h4
  exact h4

omit [Algebra ℂ A] in
private lemma comm_f0_mul_f1_antisymm {f0 f1 : G → A}
    (hf1 : ∀ a b, f1 (a * b) = f0 a * f1 b + f1 a * f0 b)
    (hcomm : ∀ a b, f0 a * f1 b = f1 b * f0 a) (a b c : G) :
    (f0 a * f0 b - f0 b * f0 a) * f1 c + (f0 a * f0 c - f0 c * f0 a) * f1 b = 0 := by
  have h := hcomm a (b * c)
  rw [hf1 b c, mul_add, add_mul] at h
  have t1 : f0 a * (f1 b * f0 c) = (f0 a * f0 c) * f1 b := by
    calc f0 a * (f1 b * f0 c) = f0 a * (f0 c * f1 b) := by rw [← hcomm c b]
      _ = (f0 a * f0 c) * f1 b := by rw [← mul_assoc]
  have t2 : f0 b * f1 c * f0 a = (f0 b * f0 a) * f1 c := by
    calc f0 b * f1 c * f0 a = f0 b * (f1 c * f0 a) := by rw [mul_assoc]
      _ = f0 b * (f0 a * f1 c) := by rw [← hcomm a c]
      _ = (f0 b * f0 a) * f1 c := by rw [← mul_assoc]
  have t3 : f1 b * f0 c * f0 a = (f0 c * f0 a) * f1 b := by
    calc f1 b * f0 c * f0 a = (f0 c * f1 b) * f0 a := by rw [← hcomm c b]
      _ = f0 c * (f1 b * f0 a) := by rw [mul_assoc]
      _ = f0 c * (f0 a * f1 b) := by rw [← hcomm a b]
      _ = (f0 c * f0 a) * f1 b := by rw [← mul_assoc]
  rw [t1, t2, t3, ← mul_assoc (f0 a) (f0 b) (f1 c)] at h
  have := congrArg (fun x => x - (f0 b * f0 a * f1 c + f0 c * f0 a * f1 b)) h
  simp only [sub_self] at this
  calc (f0 a * f0 b - f0 b * f0 a) * f1 c + (f0 a * f0 c - f0 c * f0 a) * f1 b
      = (f0 a * f0 b * f1 c + f0 a * f0 c * f1 b) -
          (f0 b * f0 a * f1 c + f0 c * f0 a * f1 b) := by
        simp only [sub_mul]
        abel
    _ = 0 := this

private lemma comm_f0_mul_f1_self {f0 f1 : G → A}
    (hf1 : ∀ a b, f1 (a * b) = f0 a * f1 b + f1 a * f0 b)
    (hcomm : ∀ a b, f0 a * f1 b = f1 b * f0 a) (a b : G) :
    (f0 a * f0 b - f0 b * f0 a) * f1 b = 0 := by
  have h := comm_f0_mul_f1_antisymm hf1 hcomm a b b
  have h2 : (2 : ℂ) • ((f0 a * f0 b - f0 b * f0 a) * f1 b) = 0 := by
    rw [two_smul]
    exact h
  have h3 := congrArg (fun x => ((2 : ℂ)⁻¹) • x) h2
  rw [smul_zero, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at h3
  exact h3

private lemma comm_f0_mul_f1_left {f0 f1 : G → A}
    (hf1 : ∀ a b, f1 (a * b) = f0 a * f1 b + f1 a * f0 b)
    (hcomm : ∀ a b, f0 a * f1 b = f1 b * f0 a) (a b : G) :
    (f0 a * f0 b - f0 b * f0 a) * f1 a = 0 := by
  have h := comm_f0_mul_f1_self hf1 hcomm b a
  calc (f0 a * f0 b - f0 b * f0 a) * f1 a
      = -((f0 b * f0 a - f0 a * f0 b) * f1 a) := by
        simp only [sub_mul, neg_sub]
    _ = 0 := by rw [h, neg_zero]

omit [Algebra ℂ A] in
private lemma f1_inv {f0 f1 : G → A}
    (hf0 : ∀ a b, f0 (a * b) = f0 a * f0 b)
    (hf1 : ∀ a b, f1 (a * b) = f0 a * f1 b + f1 a * f0 b)
    (hcomm : ∀ a b, f0 a * f1 b = f1 b * f0 a) (a : G) :
    f1 a⁻¹ = -(f0 a⁻¹ * f0 a⁻¹ * f1 a) := by
  have h : f0 a * f1 a⁻¹ + f0 a⁻¹ * f1 a = 0 := by
    have := hf1 a a⁻¹
    rw [mul_inv_cancel, f1_one hf0 hf1 hcomm, ← hcomm a⁻¹ a] at this
    exact this.symm
  have h2 := congrArg (fun x => f0 a⁻¹ * x) h
  rw [mul_zero, mul_add, ← mul_assoc, ← hf0, inv_mul_cancel,
    f0_one_mul_f1 hf0 hf1 hcomm, ← mul_assoc] at h2
  exact eq_neg_of_add_eq_zero_left h2

omit [Algebra ℂ A] in
private lemma f0_mul_f0_one {f0 : G → A}
    (hf0 : ∀ a b, f0 (a * b) = f0 a * f0 b) (a : G) :
    f0 a * f0 1 = f0 a := by
  simpa using (hf0 a 1).symm

omit [Algebra ℂ A] in
private lemma f0_one_mul_f0 {f0 : G → A}
    (hf0 : ∀ a b, f0 (a * b) = f0 a * f0 b) (a : G) :
    f0 1 * f0 a = f0 a := by
  simpa using (hf0 1 a).symm

private lemma f1_commutator_elem {f0 f1 : G → A}
    (hf0 : ∀ a b, f0 (a * b) = f0 a * f0 b)
    (hf1 : ∀ a b, f1 (a * b) = f0 a * f1 b + f1 a * f0 b)
    (hcomm : ∀ a b, f0 a * f1 b = f1 b * f0 a) (a b : G) :
    f1 (a * b * a⁻¹ * b⁻¹) = 0 := by
  have hstep : f1 ((a * b) * (a⁻¹ * b⁻¹)) =
      f0 (a * b) * (f0 a⁻¹ * f1 b⁻¹ + f1 a⁻¹ * f0 b⁻¹) +
        (f0 a * f1 b + f1 a * f0 b) * f0 (a⁻¹ * b⁻¹) := by
    rw [hf1 (a * b) (a⁻¹ * b⁻¹), hf1 a⁻¹ b⁻¹, hf1 a b]
  have h1 : f0 (a * b) * (f0 a⁻¹ * f1 b⁻¹) =
      -(f0 a * f0 b * f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹ * f1 b) := by
    rw [hf0 a b, f1_inv hf0 hf1 hcomm b]
    simp only [mul_neg, mul_assoc]
  have h2 : f0 (a * b) * (f1 a⁻¹ * f0 b⁻¹) = -(f0 a⁻¹ * f1 a) := by
    rw [hf0 a b, ← hcomm b⁻¹ a⁻¹, ← mul_assoc (f0 a * f0 b), mul_assoc (f0 a),
      ← hf0 b b⁻¹, mul_inv_cancel, f0_mul_f0_one hf0 a, f1_inv hf0 hf1 hcomm a]
    rw [mul_neg, ← mul_assoc, ← mul_assoc, ← hf0 a a⁻¹, mul_inv_cancel, f0_one_mul_f0 hf0 a⁻¹]
  have h3 : (f0 a * f1 b) * f0 (a⁻¹ * b⁻¹) = f0 b⁻¹ * f1 b := by
    calc (f0 a * f1 b) * f0 (a⁻¹ * b⁻¹)
        = (f0 a * f1 b) * (f0 a⁻¹ * f0 b⁻¹) := by rw [hf0 a⁻¹ b⁻¹]
      _ = f0 a * ((f1 b * f0 a⁻¹) * f0 b⁻¹) := by simp only [mul_assoc]
      _ = f0 a * ((f0 a⁻¹ * f1 b) * f0 b⁻¹) := by rw [← hcomm a⁻¹ b]
      _ = (f0 a * f0 a⁻¹) * (f1 b * f0 b⁻¹) := by simp only [mul_assoc]
      _ = f0 1 * (f0 b⁻¹ * f1 b) := by rw [← hf0 a a⁻¹, mul_inv_cancel, ← hcomm b⁻¹ b]
      _ = f0 b⁻¹ * f1 b := by rw [← mul_assoc, f0_one_mul_f0 hf0 b⁻¹]
  have h4 : (f1 a * f0 b) * f0 (a⁻¹ * b⁻¹) = f0 b * f0 a⁻¹ * f0 b⁻¹ * f1 a := by
    calc (f1 a * f0 b) * f0 (a⁻¹ * b⁻¹)
        = (f0 b * f1 a) * (f0 a⁻¹ * f0 b⁻¹) := by rw [hf0 a⁻¹ b⁻¹, ← hcomm b a]
      _ = f0 b * ((f1 a * f0 a⁻¹) * f0 b⁻¹) := by simp only [mul_assoc]
      _ = f0 b * ((f0 a⁻¹ * f1 a) * f0 b⁻¹) := by rw [← hcomm a⁻¹ a]
      _ = f0 b * f0 a⁻¹ * (f1 a * f0 b⁻¹) := by simp only [mul_assoc]
      _ = f0 b * f0 a⁻¹ * (f0 b⁻¹ * f1 a) := by rw [← hcomm b⁻¹ a]
      _ = f0 b * f0 a⁻¹ * f0 b⁻¹ * f1 a := by simp only [mul_assoc]
  have h5 : f0 b⁻¹ * f1 b = f0 b * f0 a * f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹ * f1 b := by
    have hb : f0 b * f0 a * f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹ = f0 b⁻¹ := by
      rw [mul_assoc (f0 b) (f0 a), ← hf0 a a⁻¹, mul_inv_cancel, f0_mul_f0_one hf0 b,
        ← hf0 b b⁻¹, mul_inv_cancel, f0_one_mul_f0 hf0 b⁻¹]
    rw [hb]
  have htermB :
      -(f0 a * f0 b * f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹ * f1 b) + f0 b⁻¹ * f1 b = 0 := by
    rw [h5]
    have hfactor :
        -(f0 a * f0 b * f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹ * f1 b) +
          f0 b * f0 a * f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹ * f1 b =
        -((f0 a * f0 b - f0 b * f0 a) * f1 b) * (f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹) := by
      have hc : (f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹) * f1 b = f1 b * (f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹) := by
        rw [← hf0 a⁻¹ b⁻¹, ← hf0 (a⁻¹ * b⁻¹) b⁻¹, hcomm]
      rw [sub_mul, neg_sub, sub_mul]
      have hl : f0 b * f0 a * f1 b * (f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹) =
          f0 b * f0 a * f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹ * f1 b := by
        rw [mul_assoc (f0 b * f0 a), ← hc]
        simp only [mul_assoc]
      have hr : f0 a * f0 b * f1 b * (f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹) =
          f0 a * f0 b * f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹ * f1 b := by
        rw [mul_assoc (f0 a * f0 b), ← hc]
        simp only [mul_assoc]
      rw [hl, hr]
      abel
    rw [hfactor, comm_f0_mul_f1_self hf1 hcomm a b, neg_zero, zero_mul]
  have htermA :
      -(f0 a⁻¹ * f1 a) + f0 b * f0 a⁻¹ * f0 b⁻¹ * f1 a = 0 := by
    have hfactor :
        -(f0 a⁻¹ * f1 a) + f0 b * f0 a⁻¹ * f0 b⁻¹ * f1 a =
        f0 a⁻¹ * ((f0 a * f0 b - f0 b * f0 a) * f1 a) * (f0 a⁻¹ * f0 b⁻¹) := by
      have hc : (f0 a⁻¹ * f0 b⁻¹) * f1 a = f1 a * (f0 a⁻¹ * f0 b⁻¹) := by
        rw [← hf0 a⁻¹ b⁻¹, hcomm]
      rw [sub_mul, mul_sub, sub_mul]
      have hl : f0 a⁻¹ * (f0 a * f0 b * f1 a) * (f0 a⁻¹ * f0 b⁻¹) =
          f0 b * f0 a⁻¹ * f0 b⁻¹ * f1 a := by
        rw [mul_assoc (f0 a⁻¹), mul_assoc (f0 a * f0 b), ← hc]
        calc f0 a⁻¹ * (f0 a * f0 b * (f0 a⁻¹ * f0 b⁻¹ * f1 a))
            = (f0 a⁻¹ * f0 a) * f0 b * f0 a⁻¹ * f0 b⁻¹ * f1 a := by simp only [mul_assoc]
          _ = f0 1 * f0 b * f0 a⁻¹ * f0 b⁻¹ * f1 a := by rw [← hf0 a⁻¹ a, inv_mul_cancel]
          _ = f0 b * f0 a⁻¹ * f0 b⁻¹ * f1 a := by rw [f0_one_mul_f0 hf0 b]
      have hr : f0 a⁻¹ * (f0 b * f0 a * f1 a) * (f0 a⁻¹ * f0 b⁻¹) = f0 a⁻¹ * f1 a := by
        rw [mul_assoc (f0 a⁻¹), mul_assoc (f0 b * f0 a), ← hc]
        calc f0 a⁻¹ * (f0 b * f0 a * (f0 a⁻¹ * f0 b⁻¹ * f1 a))
            = f0 a⁻¹ * f0 b * (f0 a * f0 a⁻¹) * f0 b⁻¹ * f1 a := by simp only [mul_assoc]
          _ = f0 a⁻¹ * f0 b * f0 1 * f0 b⁻¹ * f1 a := by rw [← hf0 a a⁻¹, mul_inv_cancel]
          _ = f0 a⁻¹ * (f0 b * f0 b⁻¹) * f1 a := by
              rw [mul_assoc (f0 a⁻¹) (f0 b) (f0 1), f0_mul_f0_one hf0 b]
              simp only [mul_assoc]
          _ = f0 a⁻¹ * f0 1 * f1 a := by rw [← hf0 b b⁻¹, mul_inv_cancel]
          _ = f0 a⁻¹ * f1 a := by rw [f0_mul_f0_one hf0 a⁻¹]
      rw [hl, hr]
      abel
    rw [hfactor, comm_f0_mul_f1_left hf1 hcomm a b, mul_zero, zero_mul]
  have hgoal : a * b * a⁻¹ * b⁻¹ = (a * b) * (a⁻¹ * b⁻¹) := by group
  rw [hgoal, hstep, mul_add, add_mul, h1, h2, h3, h4]
  calc -(f0 a * f0 b * f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹ * f1 b) + -(f0 a⁻¹ * f1 a) +
        (f0 b⁻¹ * f1 b + f0 b * f0 a⁻¹ * f0 b⁻¹ * f1 a)
      = (-(f0 a * f0 b * f0 a⁻¹ * f0 b⁻¹ * f0 b⁻¹ * f1 b) + f0 b⁻¹ * f1 b) +
          (-(f0 a⁻¹ * f1 a) + f0 b * f0 a⁻¹ * f0 b⁻¹ * f1 a) := by abel
    _ = 0 := by rw [htermB, htermA, add_zero]

private lemma f1_eq_zero_on_commutator {f0 f1 : G → A}
    (hf0 : ∀ a b, f0 (a * b) = f0 a * f0 b)
    (hf1 : ∀ a b, f1 (a * b) = f0 a * f1 b + f1 a * f0 b)
    (hcomm : ∀ a b, f0 a * f1 b = f1 b * f0 a)
    {g : G} (hg : g ∈ commutator G) : f1 g = 0 := by
  let K : Subgroup G :=
    { carrier := {x : G | f1 x = 0}
      one_mem' := f1_one hf0 hf1 hcomm
      mul_mem' := fun {x y} hx hy => by
        show f1 (x * y) = 0
        rw [hf1, hx, hy, mul_zero, zero_mul, add_zero]
      inv_mem' := fun {x} hx => by
        show f1 x⁻¹ = 0
        rw [f1_inv hf0 hf1 hcomm x, hx, mul_zero, neg_zero] }
  have hle : commutator G ≤ K := by
    rw [commutator_eq_closure G, Subgroup.closure_le]
    rintro x ⟨a, b, rfl⟩
    exact f1_commutator_elem hf0 hf1 hcomm a b
  exact hle hg

private lemma part2 {G Y : Type*} [Group G]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (ρ : G → (Y →L[ℂ] Y) × (Y →L[ℂ] Y))
    (hρ : IsDualRep ρ) (hcomm : HasCommutingComponents ρ) :
    (∀ (b : G) (m : ℕ), 0 < m → b ^ m ∈ commutator G → (ρ b).2 = 0) ∧
    (Finite G → ∀ b : G, (ρ b).2 = 0) ∧
    (∀ (u a b : G) (m : ℕ), 0 < m → u ^ m = 1 →
      ((ρ a).1 * (ρ u).1 - (ρ u).1 * (ρ a).1) * (ρ b).2 = 0) := by
  have hf0 : ∀ a b, (ρ (a * b)).1 = (ρ a).1 * (ρ b).1 := fun a b =>
    congrArg Prod.fst (hρ a b)
  have hf1 : ∀ a b, (ρ (a * b)).2 = (ρ a).1 * (ρ b).2 + (ρ a).2 * (ρ b).1 := fun a b =>
    congrArg Prod.snd (hρ a b)
  have h1 : ∀ (b : G) (m : ℕ), 0 < m → b ^ m ∈ commutator G → (ρ b).2 = 0 := by
    intro b m hm hbm
    exact f1_eq_zero_of_pow_eq_zero hf0 hf1 hcomm hm
      (f1_eq_zero_on_commutator hf0 hf1 hcomm hbm)
  refine ⟨h1, ?_, ?_⟩
  · intro hfin b
    exact h1 b (orderOf b) (orderOf_pos b) (by rw [pow_orderOf_eq_one]; exact one_mem _)
  · intro u a b m hm hum
    have hu : (ρ u).2 = 0 := h1 u m hm (by rw [hum]; exact one_mem _)
    have ha := comm_f0_mul_f1_antisymm hf1 hcomm a u b
    rw [hu, mul_zero, add_zero] at ha
    exact ha

end Part2

section Part3

private structure IsomR where
  t : ℝ
  flip : Bool

private lemma isomR_ext {a b : IsomR} (ht : a.t = b.t) (hf : a.flip = b.flip) : a = b := by
  cases a; cases b; simp_all

private def isomRMul (a b : IsomR) : IsomR :=
  ⟨if a.flip then a.t - b.t else a.t + b.t, xor a.flip b.flip⟩

private def isomRInv (a : IsomR) : IsomR :=
  ⟨if a.flip then a.t else -a.t, a.flip⟩

private lemma isomRMul_assoc (a b c : IsomR) :
    isomRMul (isomRMul a b) c = isomRMul a (isomRMul b c) := by
  cases a with | mk ta fa =>
  cases b with | mk tb fb =>
  cases c with | mk tc fc =>
  cases fa <;> cases fb <;> cases fc <;>
    apply isomR_ext <;> simp [isomRMul] <;> ring

private lemma isomRMul_one_left (a : IsomR) : isomRMul ⟨0, false⟩ a = a := by
  cases a with | mk ta fa =>
  cases fa <;> apply isomR_ext <;> simp [isomRMul]

private lemma isomRMul_one_right (a : IsomR) : isomRMul a ⟨0, false⟩ = a := by
  cases a with | mk ta fa =>
  cases fa <;> apply isomR_ext <;> simp [isomRMul]

private lemma isomRMul_inv_left (a : IsomR) : isomRMul (isomRInv a) a = ⟨0, false⟩ := by
  cases a with | mk ta fa =>
  cases fa <;> apply isomR_ext <;> simp [isomRMul, isomRInv]

private instance : Group IsomR where
  one := ⟨0, false⟩
  mul := isomRMul
  inv := isomRInv
  mul_assoc := isomRMul_assoc
  one_mul := isomRMul_one_left
  mul_one := isomRMul_one_right
  inv_mul_cancel := isomRMul_inv_left

private def isomREquiv : IsomR ≃ ℝ × Bool where
  toFun a := (a.t, a.flip)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : TopologicalSpace IsomR :=
  TopologicalSpace.induced isomREquiv inferInstance

private def isomRHomeo : IsomR ≃ₜ ℝ × Bool where
  toEquiv := isomREquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance : T2Space IsomR :=
  isomRHomeo.symm.t2Space

private def isomRChart (b : Bool) : OpenPartialHomeomorph IsomR ℝ where
  toFun a := a.t
  invFun x := ⟨x, b⟩
  source := {a : IsomR | a.flip = b}
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := rfl
  left_inv' a ha := by
    cases a with | mk t f =>
    dsimp at ha
    subst ha
    rfl
  right_inv' _ _ := rfl
  open_source := by
    have h : {a : IsomR | a.flip = b} = isomRHomeo ⁻¹' (Set.univ ×ˢ {b}) := by
      ext a; simp [isomRHomeo, isomREquiv]
    rw [h]
    exact (isOpen_univ.prod (isOpen_discrete {b})).preimage isomRHomeo.continuous
  open_target := isOpen_univ
  continuousOn_toFun :=
    (continuous_fst.comp isomRHomeo.continuous).continuousOn
  continuousOn_invFun :=
    (isomRHomeo.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn

private instance : ChartedSpace ℝ IsomR where
  atlas := {isomRChart false, isomRChart true}
  chartAt a := isomRChart a.flip
  mem_chart_source a := rfl
  chart_mem_atlas a := by
    cases a.flip
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

private instance : IsManifold 𝓘(ℝ, ℝ) ∞ IsomR where
  compatible := by
    intro e e' he he'
    have hmem : ∀ b₁ b₂ : Bool,
        (isomRChart b₁).symm.trans (isomRChart b₂) ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℝ) := by
      intro b₁ b₂
      by_cases hb : b₁ = b₂
      · subst hb
        refine ⟨?_, ?_⟩
        · exact contDiffOn_id.congr fun x _ => rfl
        · exact contDiffOn_id.congr fun x _ => rfl
      · have hs : ((isomRChart b₁).symm.trans (isomRChart b₂)).source = ∅ := by
          ext x
          change (x ∈ Set.univ ∧ (⟨x, b₁⟩ : IsomR).flip = b₂) ↔ False
          simp [hb]
        have ht : ((isomRChart b₁).symm.trans (isomRChart b₂)).target = ∅ := by
          ext x
          change (x ∈ Set.univ ∧ (⟨x, b₂⟩ : IsomR).flip = b₁) ↔ False
          simp [Ne.symm hb]
        refine ⟨?_, ?_⟩
        · show ContDiffOn ℝ ∞ _ _
          rw [hs, Set.preimage_empty, Set.empty_inter]
          exact contDiffOn_empty
        · show ContDiffOn ℝ ∞ _ _
          rw [ht, Set.preimage_empty, Set.empty_inter]
          exact contDiffOn_empty
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact hmem false false
    · exact hmem false true
    · exact hmem true false
    · exact hmem true true

private instance : ContMDiffMul 𝓘(ℝ, ℝ) ∞ IsomR where
  contMDiff_mul := by
    intro p
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · have hmul_cont : Continuous (fun q : IsomR × IsomR => q.1 * q.2) := by
        rw [isomRHomeo.isInducing.continuous_iff]
        have hcomp : isomRHomeo ∘ (fun q : IsomR × IsomR => q.1 * q.2) =
            (fun r : (ℝ × Bool) × (ℝ × Bool) =>
              (if r.1.2 then r.1.1 - r.2.1 else r.1.1 + r.2.1, xor r.1.2 r.2.2)) ∘
              Prod.map isomRHomeo isomRHomeo := by
          ext q <;> rfl
        rw [hcomp]
        refine Continuous.comp ?_ (isomRHomeo.continuous.prodMap isomRHomeo.continuous)
        refine Continuous.prodMk ?_ ?_
        · exact continuous_iff_continuousAt.mpr fun r => by
            have hopen : IsOpen {s : (ℝ × Bool) × (ℝ × Bool) | s.1.2 = r.1.2} :=
              (isOpen_discrete {r.1.2}).preimage (continuous_snd.comp continuous_fst)
            have hev : (fun s : (ℝ × Bool) × (ℝ × Bool) =>
                if s.1.2 then s.1.1 - s.2.1 else s.1.1 + s.2.1) =ᶠ[nhds r]
                (fun s => if r.1.2 then s.1.1 - s.2.1 else s.1.1 + s.2.1) :=
              Filter.eventually_of_mem (hopen.mem_nhds rfl) fun s hs => by
                dsimp only at hs ⊢; rw [hs]
            refine ContinuousAt.congr ?_ hev.symm
            cases r.1.2
            · exact ((continuous_fst.comp continuous_fst).add
                (continuous_fst.comp continuous_snd)).continuousAt
            · exact ((continuous_fst.comp continuous_fst).sub
                (continuous_fst.comp continuous_snd)).continuousAt
        · have hxor : Continuous (fun q : Bool × Bool => xor q.1 q.2) :=
            continuous_of_discreteTopology
          exact hxor.comp
            ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
      exact hmul_cont.continuousAt
    · have hfn : (extChartAt 𝓘(ℝ, ℝ) (p.1 * p.2) ∘ (fun q : IsomR × IsomR => q.1 * q.2) ∘
          (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p).symm) =
          (fun xy : ℝ × ℝ => if p.1.flip then xy.1 - xy.2 else xy.1 + xy.2) := by
        ext ⟨x, y⟩
        change (⟨x, p.1.flip⟩ * ⟨y, p.2.flip⟩ : IsomR).t = _
        rfl
      rw [hfn]
      cases p.1.flip
      · exact (contDiff_fst.add contDiff_snd).contDiffWithinAt
      · exact (contDiff_fst.sub contDiff_snd).contDiffWithinAt

private instance : LieGroup 𝓘(ℝ, ℝ) ∞ IsomR where
  contMDiff_inv := by
    intro a
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · have hinv_cont : Continuous (fun b : IsomR => b⁻¹) := by
        rw [isomRHomeo.isInducing.continuous_iff]
        have hcomp : isomRHomeo ∘ (fun b : IsomR => b⁻¹) =
            (fun r : ℝ × Bool => (if r.2 then r.1 else -r.1, r.2)) ∘ isomRHomeo := by
          ext b <;> rfl
        rw [hcomp]
        refine Continuous.comp ?_ isomRHomeo.continuous
        refine Continuous.prodMk ?_ continuous_snd
        exact continuous_iff_continuousAt.mpr fun r => by
          have hopen : IsOpen {s : ℝ × Bool | s.2 = r.2} :=
            (isOpen_discrete {r.2}).preimage continuous_snd
          have hev : (fun s : ℝ × Bool => if s.2 then s.1 else -s.1) =ᶠ[nhds r]
              (fun s => if r.2 then s.1 else -s.1) :=
            Filter.eventually_of_mem (hopen.mem_nhds rfl) fun s hs => by
              dsimp only at hs ⊢; rw [hs]
          refine ContinuousAt.congr ?_ hev.symm
          cases r.2
          · exact continuous_fst.neg.continuousAt
          · exact continuous_fst.continuousAt
      exact hinv_cont.continuousAt
    · have hfn : (extChartAt 𝓘(ℝ, ℝ) a⁻¹ ∘ (fun b : IsomR => b⁻¹) ∘
          (extChartAt 𝓘(ℝ, ℝ) a).symm) =
          (fun x : ℝ => if a.flip then x else -x) := by
        ext x
        change (⟨x, a.flip⟩⁻¹ : IsomR).t = _
        rfl
      rw [hfn]
      cases a.flip
      · exact contDiff_id.neg.contDiffWithinAt
      · exact contDiff_id.contDiffWithinAt

private abbrev F2 := Multiplicative (ZMod 2)

private def phi2 : IsomR →* F2 where
  toFun a := Multiplicative.ofAdd (if a.flip then (1 : ZMod 2) else 0)
  map_one' := rfl
  map_mul' a b := by
    cases a with | mk ta fa =>
    cases b with | mk tb fb =>
    change Multiplicative.ofAdd (if xor fa fb then (1 : ZMod 2) else 0) =
      Multiplicative.ofAdd (if fa then (1 : ZMod 2) else 0) *
        Multiplicative.ofAdd (if fb then (1 : ZMod 2) else 0)
    cases fa <;> cases fb <;> decide

private def sigma2 : F2 → IsomR :=
  fun s => ⟨0, decide (Multiplicative.toAdd s ≠ 0)⟩

private lemma hsigma2 : ∀ s : F2, phi2 (sigma2 s) = s := by
  intro s
  have : ∀ x : ZMod 2, phi2 (sigma2 (Multiplicative.ofAdd x)) = Multiplicative.ofAdd x := by
    decide
  exact this (Multiplicative.toAdd s)

private noncomputable def pi2 : phi2.ker → (ℂ →L[ℂ] ℂ) × (ℂ →L[ℂ] ℂ) :=
  fun n => (1, ((n.1.t : ℂ)) • (1 : ℂ →L[ℂ] ℂ))

private lemma isomR_flip_false_of_mem_ker (n : phi2.ker) : n.1.flip = false := by
  have h : phi2 n.1 = 1 := n.2
  cases hf : n.1.flip
  · rfl
  · exfalso
    have : phi2 n.1 = Multiplicative.ofAdd (1 : ZMod 2) := by
      simp [phi2, hf]
    rw [this] at h
    exact absurd h (by decide)

private lemma part3.{u} :
    ∃ (G F X : Type)
      (_ : Group G) (_ : TopologicalSpace G) (_ : T2Space G)
      (_ : ChartedSpace ℝ G) (_ : IsManifold 𝓘(ℝ, ℝ) ∞ G) (_ : LieGroup 𝓘(ℝ, ℝ) ∞ G)
      (_ : Group F) (_ : Fintype F) (_ : TopologicalSpace F) (_ : DiscreteTopology F)
      (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
      (φ : G →* F) (σ : F → G) (hσ : ∀ t : F, φ (σ t) = t)
      (π : φ.ker → (X →L[ℂ] X) × (X →L[ℂ] X)),
      Function.Surjective φ ∧ Continuous φ ∧ IsOpen (φ.ker : Set G) ∧
      Continuous π ∧ IsUnitalDualRep π ∧ HasCommutingComponents π ∧
      (∀ (n : φ.ker) (x : X), ‖(π n).1 x‖ = ‖x‖) ∧
      (∃ n : φ.ker, (π n).2 ≠ 0) ∧
      (∃ a : G, (inducedDualRep φ σ hσ π a).2 ≠ 0) ∧
      ¬ HasCommutingComponents (inducedDualRep φ σ hσ π) ∧
      (∀ (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
        (ρ : G → (Y →L[ℂ] Y) × (Y →L[ℂ] Y)),
        IsDualRep ρ → HasCommutingComponents ρ → ∀ a : G, (ρ a).2 = 0) := by
  let _ : TopologicalSpace F2 := ⊥
  have _ : DiscreteTopology F2 := ⟨rfl⟩
  refine ⟨IsomR, F2, ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, phi2, sigma2, hsigma2, pi2, ?_⟩
  have hcont_phi : Continuous phi2 := by
    have hcomp : (phi2 : IsomR → F2) =
        (fun b : Bool => Multiplicative.ofAdd (if b then (1 : ZMod 2) else 0)) ∘
          (Prod.snd ∘ isomRHomeo) := rfl
    rw [hcomp]
    exact continuous_of_discreteTopology.comp (continuous_snd.comp isomRHomeo.continuous)
  refine ⟨?_, hcont_phi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact ⟨sigma2 s, hsigma2 s⟩
  · change IsOpen (phi2 ⁻¹' {1})
    exact (isOpen_discrete {1}).preimage hcont_phi
  · refine Continuous.prodMk continuous_const ?_
    have ht : Continuous (fun n : phi2.ker => (n.1.t : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_fst.comp isomRHomeo.continuous).comp continuous_subtype_val)
    exact ht.smul continuous_const
  · refine ⟨?_, ?_⟩
    · intro a b
      have ha := isomR_flip_false_of_mem_ker a
      apply Prod.ext
      · simp [pi2, dualMul]
      · refine ContinuousLinearMap.ext fun z => ?_
        have htab : (a.1 * b.1).t = a.1.t + b.1.t := by
          show (if a.1.flip then a.1.t - b.1.t else a.1.t + b.1.t) = a.1.t + b.1.t
          rw [ha]; rfl
        dsimp only [pi2, dualMul]
        rw [one_mul, mul_one, clm_add_apply, clm_smul_apply, clm_smul_apply, clm_smul_apply,
          clm_one_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        change ((a.1 * b.1).t : ℂ) * z = (b.1.t : ℂ) * z + (a.1.t : ℂ) * z
        rw [htab, Complex.ofReal_add]
        ring
    · apply Prod.ext
      · rfl
      · refine ContinuousLinearMap.ext fun z => ?_
        dsimp only [pi2]
        rw [clm_smul_apply, clm_one_apply, clm_zero_apply, smul_eq_mul]
        change ((0 : ℝ) : ℂ) * z = 0
        simp
  · intro a b
    refine ContinuousLinearMap.ext fun z => ?_
    simp [pi2]
  · intro n x
    simp [pi2]
  · refine ⟨⟨⟨1, false⟩, rfl⟩, ?_⟩
    intro h
    have := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) h
    simp [pi2] at this
  · refine ⟨⟨1, false⟩, ?_⟩
    intro h
    let ξ : PiLp 2 (fun _ : F2 => ℂ) :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : F2 => ℂ)).symm
        (fun s => if s = 1 then (1 : ℂ) else 0)
    have hval := congrArg (fun T : PiLp 2 (fun _ : F2 => ℂ) →L[ℂ] PiLp 2 (fun _ : F2 => ℂ) =>
      (T ξ).ofLp 1) h
    change (weightedShift (fun s => (pi2 (cocycle phi2 sigma2 hsigma2 s ⟨1, false⟩)).2)
      (fun s => s * phi2 ⟨1, false⟩) ξ).ofLp 1 = 0 at hval
    rw [weightedShift_apply] at hval
    have hc : (cocycle phi2 sigma2 hsigma2 1 ⟨1, false⟩).1.t = 1 := by
      change (sigma2 1 * ⟨1, false⟩ * (sigma2 (1 * phi2 ⟨1, false⟩))⁻¹).t = 1
      have hs1 : sigma2 1 = ⟨0, false⟩ := rfl
      have hp1 : phi2 ⟨1, false⟩ = 1 := rfl
      rw [hp1, mul_one, hs1]
      show (0 + 1 : ℝ) + -0 = 1
      norm_num
    have hξ : ξ.ofLp (1 * phi2 ⟨1, false⟩) = 1 := by
      have hp1 : phi2 ⟨1, false⟩ = 1 := rfl
      rw [hp1, mul_one]
      rfl
    simp [pi2, hc, hξ] at hval
  · intro hcomm
    let a : IsomR := ⟨0, true⟩
    let b : IsomR := ⟨1, false⟩
    let s1 : F2 := Multiplicative.ofAdd (1 : ZMod 2)
    let ξ : PiLp 2 (fun _ : F2 => ℂ) :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : F2 => ℂ)).symm
        (fun s => if s = s1 then (1 : ℂ) else 0)
    have h := congrArg (fun T : PiLp 2 (fun _ : F2 => ℂ) →L[ℂ] PiLp 2 (fun _ : F2 => ℂ) =>
      (T ξ).ofLp 1) (hcomm a b)
    simp only [clm_mul_apply, inducedDualRep, weightedShift_apply] at h
    have hpa : phi2 a = s1 := rfl
    have hpb : phi2 b = 1 := rfl
    have hs0 : sigma2 1 = ⟨0, false⟩ := rfl
    have hs1 : sigma2 s1 = ⟨0, true⟩ := rfl
    have hc_lhs : (cocycle phi2 sigma2 hsigma2 (1 * phi2 a) b).1.t = -1 := by
      change (sigma2 (1 * phi2 a) * b * (sigma2 (1 * phi2 a * phi2 b))⁻¹).t = -1
      rw [hpa, hpb, one_mul, mul_one, hs1]
      show (0 - 1 : ℝ) - 0 = -1
      norm_num
    have hc_rhs : (cocycle phi2 sigma2 hsigma2 1 b).1.t = 1 := by
      change (sigma2 1 * b * (sigma2 (1 * phi2 b))⁻¹).t = 1
      rw [hpb, mul_one, hs0]
      show (0 + 1 : ℝ) + -0 = 1
      norm_num
    have hξ : ξ.ofLp (1 * phi2 a * phi2 b) = 1 := by
      rw [hpa, hpb, one_mul, mul_one]; simp [ξ]
    have hξ2 : ξ.ofLp (1 * phi2 b * phi2 a) = 1 := by
      rw [hpa, hpb, mul_one, one_mul]; simp [ξ]
    simp only [pi2, clm_one_apply, clm_smul_apply,
      hc_lhs, hc_rhs, hξ, hξ2, smul_eq_mul, mul_one] at h
    norm_num at h
  · intro Y _ _ _ ρ hρ hcomm a
    have h2 := (part2 ρ hρ hcomm).1
    cases ha : a.flip
    · have hcomm_mem : a ∈ commutator IsomR := by
        rw [commutator_eq_closure]
        apply Subgroup.subset_closure
        refine ⟨⟨a.t / 2, false⟩, ⟨0, true⟩, ?_⟩
        change (⟨a.t / 2, false⟩ : IsomR) * ⟨0, true⟩ * (⟨a.t / 2, false⟩ : IsomR)⁻¹ *
          (⟨0, true⟩ : IsomR)⁻¹ = a
        cases a with | mk ta fa =>
        dsimp at ha; subst ha
        apply isomR_ext
        · show (ta / 2 + 0 - -(ta / 2) - 0 : ℝ) = ta; ring
        · rfl
      exact h2 a 1 Nat.one_pos (by simpa using hcomm_mem)
    · have hsq : a ^ 2 = 1 := by
        rw [sq]
        cases a with | mk ta fa =>
        dsimp at ha; subst ha
        apply isomR_ext
        · show ta - ta = 0; ring
        · rfl
      exact h2 a 2 (by norm_num) (by rw [hsq]; exact one_mem _)

end Part3

section Part4

private structure AddLine where
  t : ℝ

private lemma addLine_ext {a b : AddLine} (ht : a.t = b.t) : a = b := by
  cases a; cases b; simp_all

private instance : Group AddLine where
  one := ⟨0⟩
  mul a b := ⟨a.t + b.t⟩
  inv a := ⟨-a.t⟩
  mul_assoc a b c := by
    cases a; cases b; cases c
    apply addLine_ext; change _ + _ + _ = _ + (_ + _); ring
  one_mul a := by
    cases a; apply addLine_ext; change (0 : ℝ) + _ = _; ring
  mul_one a := by
    cases a; apply addLine_ext; change _ + (0 : ℝ) = _; ring
  inv_mul_cancel a := by
    cases a; apply addLine_ext; change -_ + _ = (0 : ℝ); ring

private def addLineEquiv : AddLine ≃ ℝ where
  toFun a := a.t
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : TopologicalSpace AddLine :=
  TopologicalSpace.induced addLineEquiv inferInstance

private def addLineHomeo : AddLine ≃ₜ ℝ where
  toEquiv := addLineEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance : T2Space AddLine :=
  addLineHomeo.symm.t2Space

private def addLineChart : OpenPartialHomeomorph AddLine ℝ where
  toFun a := a.t
  invFun x := ⟨x⟩
  source := Set.univ
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' _ _ := rfl
  right_inv' _ _ := rfl
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := addLineHomeo.continuous.continuousOn
  continuousOn_invFun := addLineHomeo.symm.continuous.continuousOn

private instance : ChartedSpace ℝ AddLine where
  atlas := {addLineChart}
  chartAt _ := addLineChart
  mem_chart_source _ := trivial
  chart_mem_atlas _ := Set.mem_singleton _

private instance : IsManifold 𝓘(ℝ, ℝ) ∞ AddLine where
  compatible := by
    intro e e' he he'
    have he1 : e = addLineChart := he
    have he2 : e' = addLineChart := he'
    subst he1; subst he2
    refine ⟨contDiffOn_id.congr fun _ _ => rfl, contDiffOn_id.congr fun _ _ => rfl⟩

private instance : ContMDiffMul 𝓘(ℝ, ℝ) ∞ AddLine where
  contMDiff_mul := by
    intro p
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun q : AddLine × AddLine => q.1 * q.2) := by
        rw [addLineHomeo.isInducing.continuous_iff]
        exact (addLineHomeo.continuous.comp continuous_fst).add
          (addLineHomeo.continuous.comp continuous_snd)
      exact hc.continuousAt
    · have hfn : (extChartAt 𝓘(ℝ, ℝ) (p.1 * p.2) ∘ (fun q : AddLine × AddLine => q.1 * q.2) ∘
          (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p).symm) = (fun xy : ℝ × ℝ => xy.1 + xy.2) := by
        ext ⟨x, y⟩; rfl
      rw [hfn]
      exact (contDiff_fst.add contDiff_snd).contDiffWithinAt

private instance : LieGroup 𝓘(ℝ, ℝ) ∞ AddLine where
  contMDiff_inv := by
    intro a
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun b : AddLine => b⁻¹) := by
        rw [addLineHomeo.isInducing.continuous_iff]
        exact addLineHomeo.continuous.neg
      exact hc.continuousAt
    · have hfn : (extChartAt 𝓘(ℝ, ℝ) a⁻¹ ∘ (fun b : AddLine => b⁻¹) ∘
          (extChartAt 𝓘(ℝ, ℝ) a).symm) = (fun x : ℝ => -x) := by
        ext x; rfl
      rw [hfn]
      exact contDiff_id.neg.contDiffWithinAt

private abbrev S3 := Equiv.Perm (Fin 3)

private def sigmaS3 : S3 → AddLine × S3 := fun s => (1, s)

private lemma hsigmaS3 : ∀ s : S3, (MonoidHom.snd AddLine S3) (sigmaS3 s) = s := fun _ => rfl

private noncomputable def piS3 :
    (MonoidHom.snd AddLine S3).ker → (ℂ →L[ℂ] ℂ) × (ℂ →L[ℂ] ℂ) :=
  fun n => (1, ((n.1.1.t : ℂ)) • (1 : ℂ →L[ℂ] ℂ))

private lemma part4.{u} :
    ∃ (N F X : Type)
      (_ : Group N) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace ℝ N) (_ : IsManifold 𝓘(ℝ, ℝ) ∞ N) (_ : LieGroup 𝓘(ℝ, ℝ) ∞ N)
      (_ : Group F) (_ : Fintype F) (_ : TopologicalSpace F) (_ : DiscreteTopology F)
      (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
      (σ : F → N × F) (hσ : ∀ t : F, (MonoidHom.snd N F) (σ t) = t)
      (π : (MonoidHom.snd N F).ker → (X →L[ℂ] X) × (X →L[ℂ] X)),
      Continuous π ∧ IsUnitalDualRep π ∧ HasCommutingComponents π ∧
      (∀ (n : (MonoidHom.snd N F).ker) (x : X), ‖(π n).1 x‖ = ‖x‖) ∧
      (∃ n : (MonoidHom.snd N F).ker, (π n).2 ≠ 0) ∧
      ¬ HasCommutingComponents (inducedDualRep (MonoidHom.snd N F) σ hσ π) ∧
      (∀ (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
        (ρ : N × F → (Y →L[ℂ] Y) × (Y →L[ℂ] Y)),
        IsDualRep ρ → HasCommutingComponents ρ →
        ∀ (u v : F) (a : N × F),
          ((ρ (1, u)).1 * (ρ (1, v)).1 - (ρ (1, v)).1 * (ρ (1, u)).1) * (ρ a).2 = 0) ∧
      (∃ ρ : N × F → (X →L[ℂ] X) × (X →L[ℂ] X),
        Continuous ρ ∧ IsUnitalDualRep ρ ∧ HasCommutingComponents ρ ∧
        (∀ n : (MonoidHom.snd N F).ker, ρ n = π n) ∧
        (∃ a : N × F, (ρ a).2 ≠ 0)) := by
  let _ : TopologicalSpace S3 := ⊥
  have _ : DiscreteTopology S3 := ⟨rfl⟩
  refine ⟨AddLine, S3, ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, sigmaS3, hsigmaS3, piS3, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.prodMk continuous_const ?_
    have ht : Continuous (fun n : (MonoidHom.snd AddLine S3).ker => (n.1.1.t : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((addLineHomeo.continuous.comp continuous_fst).comp continuous_subtype_val)
    exact ht.smul continuous_const
  · refine ⟨?_, ?_⟩
    · intro a b
      apply Prod.ext
      · simp [piS3, dualMul]
      · refine ContinuousLinearMap.ext fun z => ?_
        dsimp only [piS3, dualMul]
        rw [one_mul, mul_one, clm_add_apply, clm_smul_apply, clm_smul_apply, clm_smul_apply,
          clm_one_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        change (((a.1.1.t + b.1.1.t : ℝ) : ℂ)) * z = (b.1.1.t : ℂ) * z + (a.1.1.t : ℂ) * z
        rw [Complex.ofReal_add]; ring
    · apply Prod.ext
      · rfl
      · refine ContinuousLinearMap.ext fun z => ?_
        dsimp only [piS3]
        rw [clm_smul_apply, clm_one_apply, clm_zero_apply, smul_eq_mul]
        change ((0 : ℝ) : ℂ) * z = 0
        simp
  · intro a b
    refine ContinuousLinearMap.ext fun z => ?_
    simp [piS3]
  · intro n x; simp [piS3]
  · refine ⟨⟨(⟨1⟩, 1), rfl⟩, ?_⟩
    intro h
    have := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) h
    simp [piS3] at this
  · intro hcomm
    let u : S3 := Equiv.swap (0 : Fin 3) 1
    let v : S3 := Equiv.swap (1 : Fin 3) 2
    have huv : u * v ≠ v * u := by
      intro heq
      have h0 : (u * v) (0 : Fin 3) = (v * u) (0 : Fin 3) := congrArg (fun p : S3 => p 0) heq
      revert h0; decide
    let ξ : PiLp 2 (fun _ : S3 => ℂ) :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : S3 => ℂ)).symm
        (fun s => if s = u * v then (1 : ℂ) else 0)
    have h := congrArg (fun T : PiLp 2 (fun _ : S3 => ℂ) →L[ℂ] PiLp 2 (fun _ : S3 => ℂ) =>
      (T ξ).ofLp 1) (hcomm (1, u) ((⟨1⟩ : AddLine), v))
    simp only [clm_mul_apply, inducedDualRep, weightedShift_apply,
      MonoidHom.coe_snd, one_mul] at h
    have hc1 :
        (cocycle (MonoidHom.snd AddLine S3) sigmaS3 hsigmaS3 u ((⟨1⟩ : AddLine), v)).1.1.t = 1 := by
      change (sigmaS3 u * ((⟨1⟩ : AddLine), v) * (sigmaS3 (u * v))⁻¹).1.t = 1
      show (0 + 1 : ℝ) + -0 = 1; norm_num
    have hc2 :
        (cocycle (MonoidHom.snd AddLine S3) sigmaS3 hsigmaS3 1 ((⟨1⟩ : AddLine), v)).1.1.t = 1 := by
      change (sigmaS3 1 * ((⟨1⟩ : AddLine), v) * (sigmaS3 (1 * v))⁻¹).1.t = 1
      show (0 + 1 : ℝ) + -0 = 1; norm_num
    have hξ1 : ξ.ofLp (u * v) = 1 := by simp [ξ]
    have hξ2 : ξ.ofLp (v * u) = 0 := by simp [ξ, Ne.symm huv]
    dsimp only [piS3] at h
    rw [clm_one_apply, clm_smul_apply, clm_one_apply, clm_smul_apply, clm_one_apply,
      smul_eq_mul, smul_eq_mul, hc1, hc2, hξ1, hξ2] at h
    norm_num at h
  · intro Y _ _ _ ρ hρ hcomm u v a
    have h2 := (part2 ρ hρ hcomm).2.2
    have hord : ((1, v) : AddLine × S3) ^ orderOf v = 1 := by
      rw [Prod.pow_def, one_pow, pow_orderOf_eq_one]; rfl
    exact h2 (1, v) (1, u) a (orderOf v) (orderOf_pos v) hord
  · let ρ : AddLine × S3 → (ℂ →L[ℂ] ℂ) × (ℂ →L[ℂ] ℂ) :=
      fun p => (1, ((p.1.t : ℂ)) • (1 : ℂ →L[ℂ] ℂ))
    refine ⟨ρ, ?_, ?_, ?_, ?_, ?_⟩
    · refine Continuous.prodMk continuous_const ?_
      have ht : Continuous (fun p : AddLine × S3 => (p.1.t : ℂ)) :=
        Complex.continuous_ofReal.comp (addLineHomeo.continuous.comp continuous_fst)
      exact ht.smul continuous_const
    · refine ⟨?_, ?_⟩
      · intro a b
        apply Prod.ext
        · simp [ρ, dualMul]
        · refine ContinuousLinearMap.ext fun z => ?_
          dsimp only [ρ, dualMul]
          rw [one_mul, mul_one, clm_add_apply, clm_smul_apply, clm_smul_apply, clm_smul_apply,
            clm_one_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          change (((a.1.t + b.1.t : ℝ) : ℂ)) * z = (b.1.t : ℂ) * z + (a.1.t : ℂ) * z
          rw [Complex.ofReal_add]; ring
      · apply Prod.ext
        · rfl
        · refine ContinuousLinearMap.ext fun z => ?_
          dsimp only [ρ]
          rw [clm_smul_apply, clm_one_apply, clm_zero_apply, smul_eq_mul]
          change ((0 : ℝ) : ℂ) * z = 0
          simp
    · intro a b
      refine ContinuousLinearMap.ext fun z => ?_
      simp [ρ]
    · intro n; rfl
    · refine ⟨(⟨1⟩, 1), ?_⟩
      intro h
      have := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) h
      simp [ρ] at this

end Part4

theorem solution_aux.{u} :
    (∀ (G F X : Type u) [Group G] [Group F] [Fintype F]
      [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (φ : G →* F) (σ : F → G) (hσ : ∀ t : F, φ (σ t) = t)
      (π : φ.ker → (X →L[ℂ] X) × (X →L[ℂ] X)),
      IsDualRep π →
      IsDualRep (inducedDualRep φ σ hσ π) ∧
      (IsUnitalDualRep π → IsUnitalDualRep (inducedDualRep φ σ hσ π)) ∧
      (HasCommutingComponents π →
        ∀ a b : G,
          (inducedDualRep φ σ hσ π a).1 * (inducedDualRep φ σ hσ π b).2 =
            rightShift (φ a) * (inducedDualRep φ σ hσ π b).2 *
              rightShift (φ (a * b))⁻¹ * (inducedDualRep φ σ hσ π a).1 *
              rightShift (φ b))) ∧
    (∀ (G Y : Type u) [Group G]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
      (ρ : G → (Y →L[ℂ] Y) × (Y →L[ℂ] Y)),
      IsDualRep ρ → HasCommutingComponents ρ →
      (∀ (b : G) (m : ℕ), 0 < m → b ^ m ∈ commutator G → (ρ b).2 = 0) ∧
      (Finite G → ∀ b : G, (ρ b).2 = 0) ∧
      (∀ (u a b : G) (m : ℕ), 0 < m → u ^ m = 1 →
        ((ρ a).1 * (ρ u).1 - (ρ u).1 * (ρ a).1) * (ρ b).2 = 0)) ∧
    (∃ (G F X : Type)
      (_ : Group G) (_ : TopologicalSpace G) (_ : T2Space G)
      (_ : ChartedSpace ℝ G) (_ : IsManifold 𝓘(ℝ, ℝ) ∞ G) (_ : LieGroup 𝓘(ℝ, ℝ) ∞ G)
      (_ : Group F) (_ : Fintype F) (_ : TopologicalSpace F) (_ : DiscreteTopology F)
      (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
      (φ : G →* F) (σ : F → G) (hσ : ∀ t : F, φ (σ t) = t)
      (π : φ.ker → (X →L[ℂ] X) × (X →L[ℂ] X)),
      Function.Surjective φ ∧ Continuous φ ∧ IsOpen (φ.ker : Set G) ∧
      Continuous π ∧ IsUnitalDualRep π ∧ HasCommutingComponents π ∧
      (∀ (n : φ.ker) (x : X), ‖(π n).1 x‖ = ‖x‖) ∧
      (∃ n : φ.ker, (π n).2 ≠ 0) ∧
      (∃ a : G, (inducedDualRep φ σ hσ π a).2 ≠ 0) ∧
      ¬ HasCommutingComponents (inducedDualRep φ σ hσ π) ∧
      (∀ (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
        (ρ : G → (Y →L[ℂ] Y) × (Y →L[ℂ] Y)),
        IsDualRep ρ → HasCommutingComponents ρ → ∀ a : G, (ρ a).2 = 0)) ∧
    (∃ (N F X : Type)
      (_ : Group N) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace ℝ N) (_ : IsManifold 𝓘(ℝ, ℝ) ∞ N) (_ : LieGroup 𝓘(ℝ, ℝ) ∞ N)
      (_ : Group F) (_ : Fintype F) (_ : TopologicalSpace F) (_ : DiscreteTopology F)
      (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
      (σ : F → N × F) (hσ : ∀ t : F, (MonoidHom.snd N F) (σ t) = t)
      (π : (MonoidHom.snd N F).ker → (X →L[ℂ] X) × (X →L[ℂ] X)),
      Continuous π ∧ IsUnitalDualRep π ∧ HasCommutingComponents π ∧
      (∀ (n : (MonoidHom.snd N F).ker) (x : X), ‖(π n).1 x‖ = ‖x‖) ∧
      (∃ n : (MonoidHom.snd N F).ker, (π n).2 ≠ 0) ∧
      ¬ HasCommutingComponents (inducedDualRep (MonoidHom.snd N F) σ hσ π) ∧
      (∀ (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
        (ρ : N × F → (Y →L[ℂ] Y) × (Y →L[ℂ] Y)),
        IsDualRep ρ → HasCommutingComponents ρ →
        ∀ (u v : F) (a : N × F),
          ((ρ (1, u)).1 * (ρ (1, v)).1 - (ρ (1, v)).1 * (ρ (1, u)).1) * (ρ a).2 = 0) ∧
      (∃ ρ : N × F → (X →L[ℂ] X) × (X →L[ℂ] X),
        Continuous ρ ∧ IsUnitalDualRep ρ ∧ HasCommutingComponents ρ ∧
        (∀ n : (MonoidHom.snd N F).ker, ρ n = π n) ∧
        (∃ a : N × F, (ρ a).2 ≠ 0))) :=
  ⟨fun _ _ _ _ _ _ _ _ _ φ σ hσ π hπ => part1 φ σ hσ π hπ,
   fun _ _ _ _ _ _ ρ hρ hcomm => part2 ρ hρ hcomm,
   part3.{u},
   part4.{u}⟩

end OMA_Helpers_mo_258659

theorem OMA.solution : type_of% @OMA.S_mo_258659.main :=
  OMA_Helpers_mo_258659.solution_aux
