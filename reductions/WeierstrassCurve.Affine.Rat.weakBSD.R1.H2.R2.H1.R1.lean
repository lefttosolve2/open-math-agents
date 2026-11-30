import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1
-- Credit: @meat-daemon-404

/-!
# Uniform bound on 2^n-torsion of Sha from finite 2-torsion and exponent plateau

Reduces the uniform cardinality bound on the 2^n-torsion layers of the Tate-Shafarevich
group (`∃ B, ∀ n, Nat.card Sha[2^n] ≤ B`) to two independent structural hypotheses:

1. `H1` (Finite 2-torsion): `{x : E.tateShafarevich // (2 : ℕ) • x = 0}` is finite.
2. `H2` (2-primary exponent plateau): there exists `N : ℕ` such that every element of
   `E.tateShafarevich` annihilated by `2 ^ (N + 1)` is already annihilated by `2 ^ N`.

In `main` we prove unconditionally for any abelian group `A`:
- finite 2-torsion implies every 2^n-torsion layer `A[2^n]` is finite (by induction on `n`
  via the doubling map `A[2^(n+1)] → A[2^n]` whose fibers are cosets of `A[2]`);
- an exponent plateau at `N` implies `A[2^n] = A[2^N]` for all `n ≥ N` (by induction on `n - N`),
  and hence `Nat.card A[2^n] ≤ Nat.card A[2^N]` for all `n : ℕ`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1

/-- Finiteness of the 2-torsion subgroup of the Tate-Shafarevich group. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Boundedness of the 2-primary exponent of the Tate-Shafarevich group. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, ∀ x : E.tateShafarevich,
      (2 ^ (N + 1) : ℕ) • x = 0 → (2 ^ N : ℕ) • x = 0

lemma finite_two_pow_torsion {A : Type*} [AddCommGroup A]
    (h2 : Finite {x : A // (2 : ℕ) • x = 0}) (n : ℕ) :
    Finite {x : A // (2 ^ n : ℕ) • x = 0} := by
  induction n with
  | zero =>
    refine Finite.of_injective (fun _ => (0 : Fin 1)) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ _
    simp only [pow_zero, one_smul] at ha hb
    exact Subtype.ext (ha.trans hb.symm)
  | succ n ih =>
    let f : {x : A // (2 ^ (n + 1) : ℕ) • x = 0} → {x : A // (2 ^ n : ℕ) • x = 0} :=
      fun x => ⟨(2 : ℕ) • x.1, by rw [← mul_smul, ← pow_succ, x.2]⟩
    have : Finite {x : A // (2 ^ n : ℕ) • x = 0} := ih
    have hfib : ∀ y : {x : A // (2 ^ n : ℕ) • x = 0}, Finite {x // f x = y} := by
      intro y
      by_cases hne : Nonempty {x // f x = y}
      · obtain ⟨⟨x₀, hx₀⟩⟩ := hne
        let g : {x // f x = y} → {z : A // (2 : ℕ) • z = 0} := fun ⟨x, hx⟩ =>
          ⟨x.1 - x₀.1, by
            have hfx : (2 : ℕ) • x.1 = y.1 := congrArg Subtype.val hx
            have hfx0 : (2 : ℕ) • x₀.1 = y.1 := congrArg Subtype.val hx₀
            rw [smul_sub, hfx, hfx0, sub_self]⟩
        refine Finite.of_injective g ?_
        rintro ⟨⟨a, ha⟩, hfa⟩ ⟨⟨b, hb⟩, hfb⟩ hEq
        have hsub : a - x₀.1 = b - x₀.1 := congrArg Subtype.val hEq
        exact Subtype.ext (Subtype.ext (sub_left_inj.mp hsub))
      · have : IsEmpty {x // f x = y} := not_nonempty_iff.mp hne
        infer_instance
    exact Finite.of_equiv (Σ y, {x // f x = y}) (Equiv.sigmaFiberEquiv f)

lemma two_pow_plateau {A : Type*} [AddCommGroup A] {N : ℕ}
    (hN : ∀ x : A, (2 ^ (N + 1) : ℕ) • x = 0 → (2 ^ N : ℕ) • x = 0)
    (k : ℕ) : ∀ x : A, (2 ^ (N + k) : ℕ) • x = 0 → (2 ^ N : ℕ) • x = 0 := by
  induction k with
  | zero =>
    intro x hx
    simpa using hx
  | succ k ih =>
    intro x hx
    have hstep : (2 ^ (N + 1) : ℕ) • ((2 ^ k : ℕ) • x) = 0 := by
      rw [← mul_smul, ← pow_add]
      have hexp : N + 1 + k = N + (k + 1) := by omega
      rwa [hexp]
    have hred : (2 ^ (N + k) : ℕ) • x = 0 := by
      have h1 := hN ((2 ^ k : ℕ) • x) hstep
      rwa [← mul_smul, ← pow_add] at h1
    exact ih x hred

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2.H1 := by
  intro h2 hplat E hE
  obtain ⟨N, hN⟩ := @hplat E hE
  have hfinN : Finite {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0} :=
    finite_two_pow_torsion (@h2 E hE) N
  refine ⟨Nat.card {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0}, fun n => ?_⟩
  by_cases hle : n ≤ N
  · let f : {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} →
        {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0} := fun x =>
      ⟨x.1, by
        have hmul : 2 ^ N = 2 ^ (N - n) * 2 ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hmul, mul_smul, x.2, smul_zero]⟩
    exact Nat.card_le_card_of_injective f fun a b h =>
      Subtype.ext (congrArg (fun z : {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0} => z.1) h)
  · have hge : N ≤ n := Nat.le_of_not_ge hle
    let f : {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} →
        {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0} := fun x =>
      ⟨x.1, two_pow_plateau hN (n - N) x.1 (by rw [Nat.add_sub_of_le hge]; exact x.2)⟩
    exact Nat.card_le_card_of_injective f fun a b h =>
      Subtype.ext (congrArg (fun z : {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0} => z.1) h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1
