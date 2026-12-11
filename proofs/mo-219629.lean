import OMAStatements.S_mo_219629
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.NumberTheory.ModularForms.Basic
/-!
# Disproof of MO 219629: Rings of modular functions on the upper half plane

Source: https://mathoverflow.net/questions/219629

We refute both `Question1` and `Question2` simultaneously (over every subfield `K ⊆ ℂ` and every
descent model `R(Γ) ⊆ M₀(Γ)` spanning `M₀(Γ)` over `ℂ`):

1. Construct an explicit `(2, 3)`-generation of the simple alternating group `A₉` by `a` of order
   `2` and `b` of order `3` via seven explicit reduced words yielding the 3-cycles `(0 1 k)` for
   `k = 2..8`.
2. Define a surjective homomorphism `φ : SL(2, ℤ) →* A₉` with `φ(S) = a`, `φ(U) = b`, and
   `φ(-1) = 1`, proved well-defined via an elementary `|x| + |y|` ping-pong lemma on `ℤ × ℤ`.
   Set `Γ₁ := ker φ`, a finite-index subgroup with `±S ∉ Γ₁`.
3. Prove `φ(Γ(N)) = A₉` for every `N ≥ 1` using surjectivity of `SL(2, ℤ) → SL(2, ZMod N)`, CRT,
   non-abelian simplicity of `A₉`, `p`-group step kernels of
   `SL(2, ZMod (p^(e+1))) → SL(2, ZMod (p^e))`,
   and simplicity + order `p(p² - 1)/2 ≠ 181440` of `PSL(2, F_p)` for `p ≥ 5`. Hence `Γ₁` is
   noncongruence, and every congruence subgroup `Γ₂` admits `γ₁ ∈ Γ₁`, `γ₂ ∈ Γ₂` with `γ₁ = γ₂ * S`.
4. For any torsion-free congruence `Γ₂` (including `Γ(3)` for `Question1`, shown torsion-free via
   mod-9 trace and Cayley-Hamilton growth), `I` and `γ₁ • I = γ₂ • I` lie in distinct `Γ₁ ⊓ Γ₂`
   orbits yet every element of `R(Γ₁) ∪ R(Γ₂)` takes the same value at both points.
5. Separate `I` from `γ₁ • I` inside `M₀(Γ₁ ⊓ Γ₂)` using a weight-`12m` Poincaré series divided by
   `Δ^m` for sufficiently large `m ≥ 2`.
-/

namespace Mo219629Disproof

open Matrix MatrixGroups UpperHalfPlane Complex Filter Topology Manifold
open OMA.S_mo_219629

/-! ### Part 1: Explicit `(2, 3)`-generation of `A₉` -/

private def aFun : Fin 9 → Fin 9
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6 | 8 => 8

private def bFun : Fin 9 → Fin 9
  | 0 => 6 | 1 => 4 | 2 => 8 | 3 => 1 | 4 => 3 | 5 => 2 | 6 => 7 | 7 => 0 | 8 => 5

private def bInvFun : Fin 9 → Fin 9
  | 0 => 7 | 1 => 3 | 2 => 5 | 3 => 4 | 4 => 1 | 5 => 8 | 6 => 0 | 7 => 6 | 8 => 2

private def aPerm : Equiv.Perm (Fin 9) where
  toFun := aFun
  invFun := aFun
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def bPerm : Equiv.Perm (Fin 9) where
  toFun := bFun
  invFun := bInvFun
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma aPerm_eq_swaps :
    aPerm = Equiv.swap 0 1 * (Equiv.swap 2 3 * (Equiv.swap 4 5 * Equiv.swap 6 7)) := by
  ext i
  fin_cases i <;> simp [aPerm, aFun, Equiv.swap_apply_def]

private lemma bPerm_eq_swaps :
    bPerm = (Equiv.swap 0 6 * Equiv.swap 6 7) *
      ((Equiv.swap 1 4 * Equiv.swap 4 3) * (Equiv.swap 2 8 * Equiv.swap 8 5)) := by
  ext i
  fin_cases i <;> simp [bPerm, bFun, Equiv.swap_apply_def]

private lemma aPerm_mem_alt : aPerm ∈ alternatingGroup (Fin 9) := by
  rw [Equiv.Perm.mem_alternatingGroup, aPerm_eq_swaps]
  simp [map_mul]

private lemma bPerm_mem_alt : bPerm ∈ alternatingGroup (Fin 9) := by
  rw [Equiv.Perm.mem_alternatingGroup, bPerm_eq_swaps]
  simp [map_mul]

private def aAlt : alternatingGroup (Fin 9) := ⟨aPerm, aPerm_mem_alt⟩
private def bAlt : alternatingGroup (Fin 9) := ⟨bPerm, bPerm_mem_alt⟩

private lemma aAlt_sq : aAlt * aAlt = 1 := by
  apply Subtype.ext; ext i; fin_cases i <;> rfl

private lemma bAlt_cube : bAlt * bAlt * bAlt = 1 := by
  apply Subtype.ext; ext i; fin_cases i <;> rfl

private lemma aAlt_ne_one : aAlt ≠ 1 := by
  intro h
  have := congrArg (fun g : alternatingGroup (Fin 9) => g.1 0) h
  exact absurd this (by intro h0; cases h0)

private lemma alt9_noncomm : ¬ ∀ x y : alternatingGroup (Fin 9), x * y = y * x := by
  intro hc
  have h := congrArg (fun g : alternatingGroup (Fin 9) => g.1 0) (hc aAlt bAlt)
  exact absurd h (by intro h0; cases h0)

private def evalBoolFun (w : List Bool) (i : Fin 9) : Fin 9 :=
  w.foldr (fun c x => if c then aFun x else bFun x) i

private def evalBoolAlt (w : List Bool) : alternatingGroup (Fin 9) :=
  w.foldr (fun c g => (if c then aAlt else bAlt) * g) 1

private lemma evalBoolAlt_apply (w : List Bool) (i : Fin 9) :
    (evalBoolAlt w).1 i = evalBoolFun w i := by
  induction w with
  | nil => rfl
  | cons c t ih =>
    cases c
    · change bFun ((evalBoolAlt t).1 i) = bFun (evalBoolFun t i)
      rw [ih]
    · change aFun ((evalBoolAlt t).1 i) = aFun (evalBoolFun t i)
      rw [ih]

private lemma evalBoolAlt_mem_closure (w : List Bool) :
    evalBoolAlt w ∈ Subgroup.closure ({aAlt, bAlt} : Set (alternatingGroup (Fin 9))) := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons c t ih =>
    apply Subgroup.mul_mem _ _ ih
    cases c
    · exact Subgroup.subset_closure (Or.inr rfl)
    · exact Subgroup.subset_closure (Or.inl rfl)

private def cyc01kFun (k : Fin 9) (i : Fin 9) : Fin 9 :=
  if i = 0 then 1 else if i = 1 then k else if i = k then 0 else i

private lemma swap_mul_swap_01k (k : Fin 9) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (i : Fin 9) :
    (Equiv.swap (0 : Fin 9) 1 * Equiv.swap 1 k) i = cyc01kFun k i := by
  by_cases h0 : i = 0
  · subst h0; simp [cyc01kFun, Equiv.swap_apply_def, hk0.symm]
  · by_cases h1 : i = 1
    · subst h1; simp [cyc01kFun, Equiv.swap_apply_def, hk0, hk1]
    · by_cases hk : i = k
      · subst hk; simp [cyc01kFun, h0, h1]
      · simp [cyc01kFun, Equiv.swap_apply_def, h0, h1, hk]

private def w2 : List Bool :=
  [true, false, true, false, true, false, true, false, false, true, false, false, true, false,
   true, false, false, true, false, false, true, false, true, false, true, false, true, false,
   true, false, false, true, false, false, true, false, false, true, false, false, true, false]

private def w3 : List Bool :=
  [true, false, false, true, false, true, false, true, false, true, false, true, false, false,
   true, false, true, false, true, false, true, false, false, true, false, false, true, false,
   true, false, false, true, false, false, true, false, true, false, true, false]

private def w4 : List Bool :=
  [true, false, true, false, false, true, false, false, true, false, false, true, false, false,
   true, false, true, false, true, false, true, false, true, false, false, true, false, false,
   true, false, true, false, false, true, false, false, true, false, true, false, true, false]

private def w5 : List Bool :=
  [true, false, true, false, true, false, true, false, false, true, false, true, false, true,
   false, true, false, true, false, false, true, false, true, false, true, false, true, false,
   false, true, false, false, true, false, true, false, false, true, false, false]

private def w6 : List Bool :=
  [false, false, true, false, false, true, false, true, false, false, true, false, true, false,
   true, false, true, false, true, false, false, true, false, false, true, false, true, false]

private def w7 : List Bool :=
  [false, true, false, true, false, false, true, false, true, false, false, true, false, false,
   true, false, false, true, false, false, true, false, true, false, true, false, false, true,
   false, false]

private def w8 : List Bool :=
  [false, true, false, false, true, false, true, false, true, false, false, true, false, true,
   false, true, false, true, false, true, false, false, true, false, false, true, false, false,
   true, false, true, false, false]

private lemma cyc01k_mem_closure (k : Fin 9) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    ∀ g : alternatingGroup (Fin 9), g.1 = Equiv.swap 0 1 * Equiv.swap 1 k →
      g ∈ Subgroup.closure ({aAlt, bAlt} : Set (alternatingGroup (Fin 9))) := by
  intro g hg
  have hcheck (w : List Bool) (hw : ∀ i : Fin 9, evalBoolFun w i = cyc01kFun k i) :
      g = evalBoolAlt w := by
    apply Subtype.ext; ext i
    rw [hg, swap_mul_swap_01k k hk0 hk1, evalBoolAlt_apply, hw i]
  fin_cases k
  · exact absurd rfl hk0
  · exact absurd rfl hk1
  · rw [hcheck w2 (fun i => by fin_cases i <;> rfl)]; exact evalBoolAlt_mem_closure w2
  · rw [hcheck w3 (fun i => by fin_cases i <;> rfl)]; exact evalBoolAlt_mem_closure w3
  · rw [hcheck w4 (fun i => by fin_cases i <;> rfl)]; exact evalBoolAlt_mem_closure w4
  · rw [hcheck w5 (fun i => by fin_cases i <;> rfl)]; exact evalBoolAlt_mem_closure w5
  · rw [hcheck w6 (fun i => by fin_cases i <;> rfl)]; exact evalBoolAlt_mem_closure w6
  · rw [hcheck w7 (fun i => by fin_cases i <;> rfl)]; exact evalBoolAlt_mem_closure w7
  · rw [hcheck w8 (fun i => by fin_cases i <;> rfl)]; exact evalBoolAlt_mem_closure w8

private lemma swap_mul_swap_mem_alt (x y z : Fin 9) (hxy : x ≠ y) (hyz : y ≠ z) :
    Equiv.swap x y * Equiv.swap y z ∈ alternatingGroup (Fin 9) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.sign_swap hyz]
  rfl

private def mkThree (x y z : Fin 9) (hxy : x ≠ y) (hyz : y ≠ z) : alternatingGroup (Fin 9) :=
  ⟨Equiv.swap x y * Equiv.swap y z, swap_mul_swap_mem_alt x y z hxy hyz⟩

private lemma three_apply {a b c : Fin 9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin 9) :
    (Equiv.swap a b * Equiv.swap b c) i =
      if i = a then b else if i = b then c else if i = c then a else i := by
  rw [Equiv.Perm.mul_apply]
  by_cases ha : i = a
  · subst ha; rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]; simp
  · by_cases hb : i = b
    · subst hb; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      simp [ha]
    · by_cases hc : i = c
      · subst hc; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]; simp [ha, hb]
      · rw [Equiv.swap_apply_of_ne_of_ne hb hc, Equiv.swap_apply_of_ne_of_ne ha hb]
        simp [ha, hb, hc]

private lemma mkThree_inv (x y z : Fin 9) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (mkThree x y z hxy hyz)⁻¹ = mkThree x z y hxz hyz.symm := by
  apply Subtype.ext; apply Equiv.Perm.ext; intro i
  apply (mkThree x y z hxy hyz).1.injective
  have h1 : (mkThree x y z hxy hyz).1 ((mkThree x y z hxy hyz)⁻¹.1 i) = i := by
    change ((mkThree x y z hxy hyz) * (mkThree x y z hxy hyz)⁻¹).1 i = i
    rw [mul_inv_cancel]; rfl
  rw [h1]
  change i = (Equiv.swap x y * Equiv.swap y z) ((Equiv.swap x z * Equiv.swap z y) i)
  rw [three_apply hxz hxy hyz.symm]
  by_cases hx : i = x
  · subst hx; simp only [ite_true]; rw [three_apply hxy hxz hyz]; simp [hxz.symm, hyz.symm]
  · by_cases hz : i = z
    · subst hz; simp only [hx, ite_false, ite_true]; rw [three_apply hxy hxz hyz]; simp [hxy.symm]
    · by_cases hy : i = y
      · subst hy; simp only [hx, hz, ite_false, ite_true]; rw [three_apply hxy hxz hyz]; simp
      · simp only [hx, hz, hy, ite_false]; rw [three_apply hxy hxz hyz]; simp [hx, hy, hz]

private lemma mkThree_rot (x y z : Fin 9) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    mkThree x y z hxy hyz = mkThree y z x hyz hxz.symm := by
  apply Subtype.ext; apply Equiv.Perm.ext; intro i
  change (Equiv.swap x y * Equiv.swap y z) i = (Equiv.swap y z * Equiv.swap z x) i
  rw [three_apply hxy hxz hyz, three_apply hyz hxy.symm hxz.symm]
  by_cases hx : i = x
  · subst hx; simp [hxy, hxz]
  · by_cases hy : i = y
    · subst hy; simp [hx]
    · by_cases hz : i = z
      · subst hz; simp [hx, hy]
      · simp [hx, hy, hz]

private lemma mkThree_mem_closure :
    ∀ (x y z : Fin 9) (hxy : x ≠ y), x ≠ z → ∀ (hyz : y ≠ z),
      mkThree x y z hxy hyz ∈
        Subgroup.closure ({aAlt, bAlt} : Set (alternatingGroup (Fin 9))) := by
  let H := Subgroup.closure ({aAlt, bAlt} : Set (alternatingGroup (Fin 9)))
  have h01_ne : (0 : Fin 9) ≠ 1 := by intro h; cases h
  have h01 : ∀ k : Fin 9, (hk0 : k ≠ 0) → (hk1 : k ≠ 1) →
      mkThree 0 1 k h01_ne hk1.symm ∈ H :=
    fun k hk0 hk1 => cyc01k_mem_closure k hk0 hk1 _ rfl
  have h0jk : ∀ j k : Fin 9, (hj0 : j ≠ 0) → (hj1 : j ≠ 1) →
      (hk0 : k ≠ 0) → (hk1 : k ≠ 1) → (hjk : j ≠ k) →
      mkThree 0 j k hj0.symm hjk ∈ H := by
    intro j k hj0 hj1 hk0 hk1 hjk
    have heq : mkThree 0 j k hj0.symm hjk =
        mkThree 0 1 k h01_ne hk1.symm * (mkThree 0 1 j h01_ne hj1.symm)⁻¹ := by
      rw [mkThree_inv 0 1 j h01_ne hj0.symm hj1.symm]
      apply Subtype.ext; apply Equiv.Perm.ext; intro i
      change (Equiv.swap (0 : Fin 9) j * Equiv.swap j k) i =
        (Equiv.swap (0 : Fin 9) 1 * Equiv.swap 1 k) ((Equiv.swap (0 : Fin 9) j * Equiv.swap j 1) i)
      rw [three_apply hj0.symm hk0.symm hjk, three_apply hj0.symm h01_ne hj1]
      by_cases hi0 : i = 0
      · subst hi0; simp only [ite_true]
        rw [three_apply h01_ne hk0.symm hk1.symm]; simp [hj0, hj1, hjk]
      · by_cases hij : i = j
        · subst hij; simp only [hi0, ite_false, ite_true]
          rw [three_apply h01_ne hk0.symm hk1.symm]; simp [h01_ne.symm]
        · by_cases hi1 : i = 1
          · subst hi1; simp only [hi0, hij, ite_false, ite_true, hk1.symm]
            rw [three_apply h01_ne hk0.symm hk1.symm]; simp
          · by_cases hik : i = k
            · subst hik; simp only [hi0, hij, hi1, ite_false, ite_true]
              rw [three_apply h01_ne hk0.symm hk1.symm]; simp [hk0, hk1]
            · simp only [hi0, hij, hi1, hik, ite_false]
              rw [three_apply h01_ne hk0.symm hk1.symm]; simp [hi0, hi1, hik]
    rw [heq]
    exact Subgroup.mul_mem _ (h01 k hk0 hk1) (Subgroup.inv_mem _ (h01 j hj0 hj1))
  have h0all : ∀ (y z : Fin 9) (hy0 : y ≠ 0) (hz0 : z ≠ 0) (hyz : y ≠ z),
      mkThree 0 y z hy0.symm hyz ∈ H := by
    intro y z hy0 hz0 hyz
    by_cases hy1 : y = 1
    · subst hy1; exact h01 z hz0 hyz.symm
    · by_cases hz1 : z = 1
      · subst hz1
        rw [← mkThree_inv 0 1 y h01_ne hy0.symm (Ne.symm hy1)]
        exact Subgroup.inv_mem _ (h01 y hy0 hy1)
      · exact h0jk y z hy0 hy1 hz0 hz1 hyz
  have h1jk : ∀ (j k : Fin 9) (hj0 : j ≠ 0) (hj1 : j ≠ 1)
      (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hjk : j ≠ k),
      mkThree 1 j k hj1.symm hjk ∈ H := by
    intro j k hj0 hj1 hk0 hk1 hjk
    have heq : mkThree 1 j k hj1.symm hjk =
        (mkThree 0 1 k h01_ne hk1.symm)⁻¹ * mkThree 0 1 j h01_ne hj1.symm := by
      rw [mkThree_inv 0 1 k h01_ne hk0.symm hk1.symm]
      apply Subtype.ext; apply Equiv.Perm.ext; intro i
      change (Equiv.swap (1 : Fin 9) j * Equiv.swap j k) i =
        (Equiv.swap (0 : Fin 9) k * Equiv.swap k 1) ((Equiv.swap (0 : Fin 9) 1 * Equiv.swap 1 j) i)
      rw [three_apply hj1.symm hk1.symm hjk, three_apply h01_ne hj0.symm hj1.symm]
      by_cases hi0 : i = 0
      · subst hi0; simp only [ite_true, h01_ne, hj0.symm, hk0.symm, ite_false]
        rw [three_apply hk0.symm h01_ne hk1]; simp [h01_ne.symm, hk1.symm]
      · by_cases hi1 : i = 1
        · subst hi1; simp only [hi0, ite_false, ite_true]
          rw [three_apply hk0.symm h01_ne hk1]; simp [hj0, hj1, hjk]
        · by_cases hij : i = j
          · subst hij; simp only [hi0, hi1, ite_false, ite_true]
            rw [three_apply hk0.symm h01_ne hk1]; simp
          · by_cases hik : i = k
            · subst hik; simp only [hi0, hi1, hij, ite_false, ite_true]
              rw [three_apply hk0.symm h01_ne hk1]; simp [hk0]
            · simp only [hi0, hi1, hij, hik, ite_false]
              rw [three_apply hk0.symm h01_ne hk1]; simp [hi0, hi1, hik]
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (h01 k hk0 hk1)) (h01 j hj0 hj1)
  have hijk : ∀ (x y z : Fin 9) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
      (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
      mkThree x y z hxy hyz ∈ H := by
    intro x y z hx0 hx1 hy0 hy1 hz0 hz1 hxy hxz hyz
    let cx := mkThree 0 1 x h01_ne hx1.symm
    have heq : mkThree x y z hxy hyz = cx⁻¹ * mkThree 0 y z hy0.symm hyz * cx := by
      dsimp only [cx]
      rw [mkThree_inv 0 1 x h01_ne hx0.symm hx1.symm]
      apply Subtype.ext; apply Equiv.Perm.ext; intro i
      change (Equiv.swap x y * Equiv.swap y z) i =
        (Equiv.swap (0 : Fin 9) x * Equiv.swap x 1)
          ((Equiv.swap (0 : Fin 9) y * Equiv.swap y z)
            ((Equiv.swap (0 : Fin 9) 1 * Equiv.swap 1 x) i))
      rw [three_apply hxy hxz hyz, three_apply h01_ne hx0.symm hx1.symm]
      by_cases hi0 : i = 0
      · subst hi0; simp only [ite_true, hx0.symm, hy0.symm, hz0.symm, ite_false]
        rw [three_apply hy0.symm hz0.symm hyz]
        simp only [h01_ne.symm, hy1.symm, hz1.symm, ite_false]
        rw [three_apply hx0.symm h01_ne hx1]; simp [h01_ne.symm, hx1.symm]
      · by_cases hi1 : i = 1
        · subst hi1; simp only [hi0, ite_false, ite_true, hx1.symm, hy1.symm, hz1.symm]
          rw [three_apply hy0.symm hz0.symm hyz]; simp only [hx0, hxy, hxz, ite_false]
          rw [three_apply hx0.symm h01_ne hx1]; simp [hx0]
        · by_cases hix : i = x
          · subst hix; simp only [hi0, hi1, ite_false, ite_true]
            rw [three_apply hy0.symm hz0.symm hyz]; simp only [ite_true]
            rw [three_apply hx0.symm h01_ne hx1]; simp [hy0, hy1, hxy.symm]
          · by_cases hiy : i = y
            · subst hiy; simp only [hi0, hi1, hix, ite_false, ite_true]
              rw [three_apply hy0.symm hz0.symm hyz]; simp only [hy0, ite_false, ite_true]
              rw [three_apply hx0.symm h01_ne hx1]; simp [hz0, hz1, hxz.symm]
            · by_cases hiz : i = z
              · subst hiz; simp only [hi0, hi1, hix, hiy, ite_false, ite_true]
                rw [three_apply hy0.symm hz0.symm hyz]
                simp only [hz0, hyz.symm, ite_false, ite_true]
                rw [three_apply hx0.symm h01_ne hx1]; simp
              · simp only [hi0, hi1, hix, hiy, hiz, ite_false]
                rw [three_apply hy0.symm hz0.symm hyz]; simp only [hi0, hiy, hiz, ite_false]
                rw [three_apply hx0.symm h01_ne hx1]; simp [hi0, hi1, hix]
    rw [heq]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ (h01 x hx0 hx1)) (h0jk y z hy0 hy1 hz0 hz1 hyz))
      (h01 x hx0 hx1)
  intro x y z hxy hxz hyz
  by_cases hx0 : x = 0
  · subst hx0; exact h0all y z hxy.symm hxz.symm hyz
  · by_cases hy0 : y = 0
    · subst hy0; rw [mkThree_rot x 0 z hxy hxz hyz]; exact h0all z x hyz.symm hxy hxz.symm
    · by_cases hz0 : z = 0
      · subst hz0
        rw [mkThree_rot x y 0 hxy hxz hyz, mkThree_rot y 0 x hyz hxy.symm hxz.symm]
        exact h0all x y hxz hyz hxy
      · by_cases hx1 : x = 1
        · subst hx1; exact h1jk y z hy0 hxy.symm hz0 hxz.symm hyz
        · by_cases hy1 : y = 1
          · subst hy1
            rw [mkThree_rot x 1 z hxy hxz hyz]
            exact h1jk z x hz0 hyz.symm hx0 hxy hxz.symm
          · by_cases hz1 : z = 1
            · subst hz1
              rw [mkThree_rot x y 1 hxy hxz hyz, mkThree_rot y 1 x hyz hxy.symm hxz.symm]
              exact h1jk x y hx0 hxz hy0 hyz hxy
            · exact hijk x y z hx0 hx1 hy0 hy1 hz0 hz1 hxy hxz hyz

private lemma closure_aAlt_bAlt_eq_top :
    Subgroup.closure ({aAlt, bAlt} : Set (alternatingGroup (Fin 9))) = ⊤ := by
  rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  intro g hg
  have hne : g.1 ≠ 1 := hg.ne_one
  have hsup : g.1.support.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty, Equiv.Perm.support_eq_empty_iff] at hem
    exact hne hem
  obtain ⟨x, hx⟩ := hsup
  have hσ := (hg.eq_swap_mul_swap_iff_mem_support).mpr hx
  have hxy : x ≠ g.1 x := (Equiv.Perm.mem_support.mp hx).symm
  have hyz : g.1 x ≠ g.1 (g.1 x) := fun h => hxy (g.1.injective h)
  have hxz : x ≠ g.1 (g.1 x) := by
    intro h
    have hcard : g.1.support.card = 3 := Equiv.Perm.IsThreeCycle.card_support hg
    have hsub : g.1.support ⊆ {x, g.1 x} := by
      intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hni
      have hix : i ≠ x := fun e => hni (Or.inl e)
      have hiy : i ≠ g.1 x := fun e => hni (Or.inr e)
      have hfix : g.1 i = i := by
        rw [hσ, ← h]
        simp [Equiv.swap_apply_def, hix, hiy]
      exact Equiv.Perm.mem_support.mp hi hfix
    have hle := Finset.card_le_card hsub
    have hle2 : ({x, g.1 x} : Finset (Fin 9)).card ≤ 2 := Finset.card_le_two
    omega
  have heq : g = mkThree x (g.1 x) (g.1 (g.1 x)) hxy hyz := Subtype.ext hσ
  rw [heq]
  exact mkThree_mem_closure x (g.1 x) (g.1 (g.1 x)) hxy hxz hyz

/-! ### Part 2: Homomorphism `φ : SL(2, ℤ) →* A₉` via ping-pong on `ℤ × ℤ` -/

private inductive Letter : Type
  | s : Letter
  | u1 : Letter
  | u2 : Letter

private def Smat : SL(2, ℤ) := ModularGroup.S
private def Tmat : SL(2, ℤ) := ModularGroup.T
private def Umat : SL(2, ℤ) := Smat * Tmat

private lemma Smat_sq : Smat * Smat = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma Umat_cube : Umat * Umat * Umat = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private def Letter.toSL : Letter → SL(2, ℤ)
  | .s => Smat
  | .u1 => Umat
  | .u2 => Umat * Umat

private def Letter.toAlt : Letter → alternatingGroup (Fin 9)
  | .s => aAlt
  | .u1 => bAlt
  | .u2 => bAlt * bAlt

private def Letter.inv : Letter → Letter
  | .s => .s
  | .u1 => .u2
  | .u2 => .u1

private def evalSL (w : List Letter) : SL(2, ℤ) :=
  w.foldr (fun l m => l.toSL * m) 1

private def evalAlt (w : List Letter) : alternatingGroup (Fin 9) :=
  w.foldr (fun l g => l.toAlt * g) 1

private lemma evalSL_append (w₁ w₂ : List Letter) :
    evalSL (w₁ ++ w₂) = evalSL w₁ * evalSL w₂ := by
  induction w₁ with
  | nil => simp [evalSL]
  | cons l t ih =>
    change l.toSL * evalSL (t ++ w₂) = (l.toSL * evalSL t) * evalSL w₂
    rw [ih, mul_assoc]

private lemma evalAlt_append (w₁ w₂ : List Letter) :
    evalAlt (w₁ ++ w₂) = evalAlt w₁ * evalAlt w₂ := by
  induction w₁ with
  | nil => simp [evalAlt]
  | cons l t ih =>
    change l.toAlt * evalAlt (t ++ w₂) = (l.toAlt * evalAlt t) * evalAlt w₂
    rw [ih, mul_assoc]

private def revInv (w : List Letter) : List Letter :=
  (w.map Letter.inv).reverse

private lemma evalSL_revInv (w : List Letter) :
    evalSL (revInv w) = (evalSL w)⁻¹ ∨ evalSL (revInv w) = -(evalSL w)⁻¹ := by
  induction w with
  | nil => left; simp [revInv, evalSL]
  | cons l t ih =>
    have hrev : revInv (l :: t) = revInv t ++ [l.inv] := by simp [revInv]
    rw [hrev, evalSL_append]
    have hlinv : l.inv.toSL = -l.toSL⁻¹ := by
      cases l
      · apply mul_left_cancel (a := Smat)
        calc Smat * Letter.toSL Letter.s = -1 := Smat_sq
          _ = Smat * (-Smat⁻¹) := by simp
      · apply mul_left_cancel (a := Umat)
        calc Umat * (Umat * Umat) = -1 := by rw [← mul_assoc]; exact Umat_cube
          _ = Umat * (-Umat⁻¹) := by simp
      · apply mul_left_cancel (a := Umat * Umat)
        calc Umat * Umat * Umat = -1 := Umat_cube
          _ = (Umat * Umat) * (-(Umat * Umat)⁻¹) := by simp
    have h1 : evalSL [l.inv] = -l.toSL⁻¹ := by simp [evalSL, hlinv]
    have hcons : evalSL (l :: t) = l.toSL * evalSL t := rfl
    rw [hcons, _root_.mul_inv_rev]
    rcases ih with h | h
    · right; rw [h, h1]; simp
    · left; rw [h, h1]; simp

private lemma evalAlt_revInv (w : List Letter) :
    evalAlt (revInv w) = (evalAlt w)⁻¹ := by
  induction w with
  | nil => simp [revInv, evalAlt]
  | cons l t ih =>
    have hrev : revInv (l :: t) = revInv t ++ [l.inv] := by simp [revInv]
    rw [hrev, evalAlt_append]
    have hlinv : l.inv.toAlt = l.toAlt⁻¹ := by
      cases l
      · apply eq_inv_of_mul_eq_one_left; exact aAlt_sq
      · apply eq_inv_of_mul_eq_one_left; exact bAlt_cube
      · apply eq_inv_of_mul_eq_one_left
        change bAlt * (bAlt * bAlt) = 1
        rw [← mul_assoc]; exact bAlt_cube
    have hcons : evalAlt (l :: t) = l.toAlt * evalAlt t := rfl
    have h1 : evalAlt [l.inv] = l.toAlt⁻¹ := by rw [← hlinv]; exact mul_one _
    rw [hcons, _root_.mul_inv_rev, ih, h1]

private def consRed : Letter → List Letter → List Letter
  | .s, .s :: w => w
  | .u1, .u1 :: w => .u2 :: w
  | .u1, .u2 :: w => w
  | .u2, .u1 :: w => w
  | .u2, .u2 :: w => .u1 :: w
  | l, w => l :: w

private def reduce (w : List Letter) : List Letter :=
  w.foldr consRed []

private def isS : Letter → Bool
  | .s => true
  | .u1 => false
  | .u2 => false

private def IsReduced : List Letter → Prop
  | [] => True
  | [_] => True
  | l₁ :: l₂ :: t => isS l₁ ≠ isS l₂ ∧ IsReduced (l₂ :: t)

private lemma isReduced_consRed (l : Letter) (w : List Letter) (hw : IsReduced w) :
    IsReduced (consRed l w) := by
  cases w with
  | nil => cases l <;> trivial
  | cons l₂ t =>
    cases l <;> cases l₂
    · cases t with
      | nil => trivial
      | cons _ _ => exact hw.2
    · exact ⟨(by intro h; cases h), hw⟩
    · exact ⟨(by intro h; cases h), hw⟩
    · exact ⟨(by intro h; cases h), hw⟩
    · cases t with
      | nil => trivial
      | cons _ _ => exact ⟨hw.1, hw.2⟩
    · cases t with
      | nil => trivial
      | cons _ _ => exact hw.2
    · exact ⟨(by intro h; cases h), hw⟩
    · cases t with
      | nil => trivial
      | cons _ _ => exact hw.2
    · cases t with
      | nil => trivial
      | cons _ _ => exact ⟨hw.1, hw.2⟩

private lemma isReduced_reduce (w : List Letter) : IsReduced (reduce w) := by
  induction w with
  | nil => trivial
  | cons l t ih => exact isReduced_consRed l _ ih

private lemma evalSL_consRed (l : Letter) (w : List Letter) :
    evalSL (consRed l w) = evalSL (l :: w) ∨ evalSL (consRed l w) = -evalSL (l :: w) := by
  cases w with
  | nil => cases l <;> left <;> rfl
  | cons l₂ t =>
    cases l <;> cases l₂
    · right; simp [consRed, evalSL, Letter.toSL, ← mul_assoc, Smat_sq]
    · left; rfl
    · left; rfl
    · left; rfl
    · left; simp [consRed, evalSL, Letter.toSL, mul_assoc]
    · right; simp [consRed, evalSL, Letter.toSL, ← mul_assoc, Umat_cube]
    · left; rfl
    · right; simp [consRed, evalSL, Letter.toSL, ← mul_assoc, Umat_cube]
    · right
      have h4 : Umat * Umat * (Umat * Umat) = -Umat := by
        calc Umat * Umat * (Umat * Umat) = (Umat * Umat * Umat) * Umat := by
              simp [mul_assoc]
          _ = -Umat := by rw [Umat_cube]; simp
      simp [consRed, evalSL, Letter.toSL, ← mul_assoc, h4]

private lemma evalSL_reduce (w : List Letter) :
    evalSL (reduce w) = evalSL w ∨ evalSL (reduce w) = -evalSL w := by
  induction w with
  | nil => left; rfl
  | cons l t ih =>
    have hstep : ∀ u, evalSL (l :: u) = l.toSL * evalSL u := fun _ => rfl
    rcases evalSL_consRed l (reduce t) with h | h <;> rcases ih with ht | ht
    · left; change evalSL (consRed l (reduce t)) = l.toSL * evalSL t
      rw [h, hstep, ht]
    · right; change evalSL (consRed l (reduce t)) = -(l.toSL * evalSL t)
      rw [h, hstep, ht, mul_neg]
    · right; change evalSL (consRed l (reduce t)) = -(l.toSL * evalSL t)
      rw [h, hstep, ht]
    · left; change evalSL (consRed l (reduce t)) = l.toSL * evalSL t
      rw [h, hstep, ht, mul_neg, neg_neg]

private lemma evalAlt_consRed (l : Letter) (w : List Letter) :
    evalAlt (consRed l w) = evalAlt (l :: w) := by
  cases w with
  | nil => cases l <;> rfl
  | cons l₂ t =>
    cases l <;> cases l₂
    · simp [consRed, evalAlt, Letter.toAlt, ← mul_assoc, aAlt_sq]
    · rfl
    · rfl
    · rfl
    · simp [consRed, evalAlt, Letter.toAlt, mul_assoc]
    · simp [consRed, evalAlt, Letter.toAlt, ← mul_assoc, bAlt_cube]
    · rfl
    · simp [consRed, evalAlt, Letter.toAlt, ← mul_assoc, bAlt_cube]
    · have h4 : bAlt * bAlt * (bAlt * bAlt) = bAlt := by
        calc bAlt * bAlt * (bAlt * bAlt) = (bAlt * bAlt * bAlt) * bAlt := by simp [mul_assoc]
          _ = bAlt := by rw [bAlt_cube]; simp
      simp [consRed, evalAlt, Letter.toAlt, ← mul_assoc, h4]

private lemma evalAlt_reduce (w : List Letter) : evalAlt (reduce w) = evalAlt w := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    change evalAlt (consRed l (reduce t)) = l.toAlt * evalAlt t
    rw [evalAlt_consRed]; exact congrArg (l.toAlt * ·) ih

private def actVec (M : SL(2, ℤ)) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

private def norm1 (v : ℤ × ℤ) : ℤ := |v.1| + |v.2|

private def goodIn (b : Bool) (v : ℤ × ℤ) : Prop :=
  if b then v.1 * v.2 < 0 else v.1 * v.2 > 0

private def goodOut (b : Bool) (v : ℤ × ℤ) : Prop :=
  if b then v.1 * v.2 > 0 else v.1 * v.2 < 0

private lemma actVec_mul (M N : SL(2, ℤ)) (v : ℤ × ℤ) :
    actVec (M * N) v = actVec M (actVec N v) := by
  ext <;> dsimp [actVec] <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma actVec_S (v : ℤ × ℤ) : actVec Smat v = (-v.2, v.1) := by
  ext <;> dsimp [actVec, Smat, ModularGroup.S] <;> ring

private lemma actVec_U1 (v : ℤ × ℤ) : actVec Umat v = (-v.2, v.1 + v.2) := by
  have h00 : Umat 0 0 = 0 := rfl
  have h01 : Umat 0 1 = -1 := rfl
  have h10 : Umat 1 0 = 1 := rfl
  have h11 : Umat 1 1 = 1 := rfl
  apply Prod.ext
  · dsimp [actVec]; rw [h00, h01]; ring
  · dsimp [actVec]; rw [h10, h11]; ring

private lemma actVec_U2 (v : ℤ × ℤ) : actVec (Umat * Umat) v = (-v.1 - v.2, v.1) := by
  rw [actVec_mul, actVec_U1, actVec_U1]; ext <;> ring

private lemma step_letter (l : Letter) (v : ℤ × ℤ) (hv : goodIn (isS l) v) :
    goodOut (isS l) (actVec l.toSL v) ∧
    (norm1 (actVec l.toSL v) ≥ norm1 v) ∧
    (isS l = false → norm1 (actVec l.toSL v) > norm1 v) := by
  cases l with
  | s =>
    dsimp [isS, goodIn, goodOut, Letter.toSL, norm1] at *
    rw [actVec_S]; dsimp
    rw [abs_neg]; exact ⟨by nlinarith, by omega, fun h => absurd h (by intro h0; cases h0)⟩
  | u1 =>
    dsimp [isS, goodIn, goodOut, Letter.toSL, norm1] at *
    rw [actVec_U1]; dsimp
    have hgt : |-v.2| + |v.1 + v.2| > |v.1| + |v.2| := by
      rcases lt_trichotomy v.1 0 with hx | hx | hx
      · have hy : v.2 < 0 := by nlinarith
        rw [abs_neg, abs_of_neg hx, abs_of_neg hy, abs_of_neg (by omega : v.1 + v.2 < 0)]; omega
      · rw [hx] at hv; simp at hv
      · have hy : v.2 > 0 := by nlinarith
        rw [abs_neg, abs_of_pos hx, abs_of_pos hy, abs_of_pos (by omega : v.1 + v.2 > 0)]; omega
    exact ⟨by nlinarith [sq_nonneg v.2], by omega, fun _ => hgt⟩
  | u2 =>
    dsimp [isS, goodIn, goodOut, Letter.toSL, norm1] at *
    rw [actVec_U2]; dsimp
    have hgt : |-v.1 - v.2| + |v.1| > |v.1| + |v.2| := by
      rcases lt_trichotomy v.1 0 with hx | hx | hx
      · have hy : v.2 < 0 := by nlinarith
        rw [abs_of_neg hx, abs_of_neg hy, abs_of_pos (by omega : -v.1 - v.2 > 0)]; omega
      · rw [hx] at hv; simp at hv
      · have hy : v.2 > 0 := by nlinarith
        rw [abs_of_pos hx, abs_of_pos hy, abs_of_neg (by omega : -v.1 - v.2 < 0)]; omega
    exact ⟨by nlinarith [sq_nonneg v.1], by omega, fun _ => hgt⟩

private lemma pingpong_cons (l : Letter) (t : List Letter) :
    IsReduced (l :: t) →
    ∀ v : ℤ × ℤ, goodIn (isS ((l :: t).getLast (List.cons_ne_nil l t))) v →
      goodOut (isS l) (actVec (evalSL (l :: t)) v) ∧
      (norm1 (actVec (evalSL (l :: t)) v) ≥ norm1 v) ∧
      (isS l = false ∨ t ≠ [] → norm1 (actVec (evalSL (l :: t)) v) > norm1 v) := by
  induction t generalizing l with
  | nil =>
    intro _ v hv
    simp only [List.getLast_singleton] at hv
    have hev : evalSL [l] = l.toSL := mul_one _
    rw [hev]
    obtain ⟨h1, h2, h3⟩ := step_letter l v hv
    exact ⟨h1, h2, fun h => h3 (h.resolve_right (fun hn => hn rfl))⟩
  | cons l₂ t' ih =>
    intro hred v hv
    have hlast : (l :: l₂ :: t').getLast (List.cons_ne_nil _ _) =
        (l₂ :: t').getLast (List.cons_ne_nil _ _) := rfl
    rw [hlast] at hv
    obtain ⟨ho, hge, hgt⟩ := ih l₂ hred.2 v hv
    have hin : goodIn (isS l) (actVec (evalSL (l₂ :: t')) v) := by
      cases hl : isS l <;> cases hl₂ : isS l₂
      · exact absurd (hl.trans hl₂.symm) hred.1
      · simpa [goodIn, goodOut, hl₂] using ho
      · simpa [goodIn, goodOut, hl₂] using ho
      · exact absurd (hl.trans hl₂.symm) hred.1
    obtain ⟨h1, h2, h3⟩ := step_letter l (actVec (evalSL (l₂ :: t')) v) hin
    have hev : actVec (evalSL (l :: l₂ :: t')) v =
        actVec l.toSL (actVec (evalSL (l₂ :: t')) v) := by
      rw [← actVec_mul]; rfl
    rw [hev]
    refine ⟨h1, le_trans hge h2, fun _ => ?_⟩
    cases hl : isS l
    · exact lt_of_le_of_lt hge (h3 hl)
    · have hl₂ : isS l₂ = false := by
        cases h : isS l₂
        · rfl
        · exact absurd (hl.trans h.symm) hred.1
      exact lt_of_lt_of_le (hgt (Or.inl hl₂)) h2

private lemma evalSL_ne_pm_one {w : List Letter} (hred : IsReduced w) (hw : w ≠ []) :
    evalSL w ≠ 1 ∧ evalSL w ≠ -1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons l t =>
    let b := isS ((l :: t).getLast (List.cons_ne_nil l t))
    let v : ℤ × ℤ := if b then (1, -1) else (1, 1)
    have hv : goodIn b v := by
      cases hb : b <;> simp [v, hb, goodIn]
    obtain ⟨ho, _, hgt⟩ := pingpong_cons l t hred v hv
    have hnorm_v : norm1 v = 2 := by cases hb : b <;> simp [v, hb, norm1]
    have hneq (M : SL(2, ℤ)) (hM : M = 1 ∨ M = -1) :
        actVec M v = v ∨ actVec M v = (-v.1, -v.2) := by
      rcases hM with rfl | rfl
      · left; ext <;> simp [actVec]
      · right; ext <;> simp [actVec]
    constructor <;> intro heq
    · have hact := hneq (evalSL (l :: t)) (Or.inl heq)
      cases t with
      | nil =>
        cases l with
        | s =>
          have : b = true := rfl
          simp [v, this, evalSL, Letter.toSL, actVec_S] at hact
        | u1 =>
          have hg := hgt (Or.inl rfl)
          rcases hact with h | h <;> simp [h, norm1] at hg
        | u2 =>
          have hg := hgt (Or.inl rfl)
          rcases hact with h | h <;> simp [h, norm1] at hg
      | cons _ _ =>
        have hg := hgt (Or.inr (List.cons_ne_nil _ _))
        rcases hact with h | h <;> simp [h, norm1] at hg
    · have hact := hneq (evalSL (l :: t)) (Or.inr heq)
      cases t with
      | nil =>
        cases l with
        | s =>
          have : b = true := rfl
          simp [v, this, evalSL, Letter.toSL, actVec_S] at hact
        | u1 =>
          have hg := hgt (Or.inl rfl)
          rcases hact with h | h <;> simp [h, norm1] at hg
        | u2 =>
          have hg := hgt (Or.inl rfl)
          rcases hact with h | h <;> simp [h, norm1] at hg
      | cons _ _ =>
        have hg := hgt (Or.inr (List.cons_ne_nil _ _))
        rcases hact with h | h <;> simp [h, norm1] at hg

private lemma evalAlt_eq_of_evalSL_eq_pm {w₁ w₂ : List Letter}
    (h : evalSL w₁ = evalSL w₂ ∨ evalSL w₁ = -evalSL w₂) :
    evalAlt w₁ = evalAlt w₂ := by
  let u := reduce (w₁ ++ revInv w₂)
  have hu_pm : evalSL u = 1 ∨ evalSL u = -1 := by
    have hmul : evalSL (w₁ ++ revInv w₂) = 1 ∨ evalSL (w₁ ++ revInv w₂) = -1 := by
      rw [evalSL_append]
      rcases evalSL_revInv w₂ with hr | hr <;> rcases h with hs | hs <;> simp [hr, hs]
    rcases evalSL_reduce (w₁ ++ revInv w₂) with hred | hred <;> rcases hmul with hm | hm
    · left; rw [hred, hm]
    · right; rw [hred, hm]
    · right; rw [hred, hm]
    · left; rw [hred, hm]; simp
  have hu_nil : u = [] := by
    by_contra hne
    have ⟨h1, h2⟩ := evalSL_ne_pm_one (isReduced_reduce _) hne
    exact hu_pm.elim h1 h2
  have hg : evalAlt w₁ * (evalAlt w₂)⁻¹ = 1 := by
    calc evalAlt w₁ * (evalAlt w₂)⁻¹
        = evalAlt (w₁ ++ revInv w₂) := by rw [evalAlt_append, evalAlt_revInv]
      _ = evalAlt u := (evalAlt_reduce _).symm
      _ = 1 := by rw [hu_nil]; rfl
  exact eq_of_mul_inv_eq_one hg

private lemma exists_word_SL2Z (M : SL(2, ℤ)) :
    ∃ w : List Letter, evalSL w = M ∨ evalSL w = -M := by
  let K : Subgroup SL(2, ℤ) :=
    { carrier := {M | ∃ w : List Letter, evalSL w = M ∨ evalSL w = -M}
      one_mem' := ⟨[], Or.inl rfl⟩
      mul_mem' := fun {A B} ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ =>
        ⟨w₁ ++ w₂, by
          rw [evalSL_append]
          rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁, h₂]⟩
      inv_mem' := fun {A} ⟨w, hw⟩ =>
        ⟨revInv w, by
          rcases evalSL_revInv w with hr | hr <;> rcases hw with rfl | hw
          · left; exact hr
          · right; rw [hr, hw]; simp
          · right; exact hr
          · left; rw [hr, hw]; simp⟩ }
  have hS : Smat ∈ K := ⟨[.s], Or.inl (mul_one _)⟩
  have hU : Umat ∈ K := ⟨[.u1], Or.inl (mul_one _)⟩
  have hT : Tmat ∈ K := by
    refine ⟨[.s, .u1], Or.inr ?_⟩
    change Smat * (Umat * 1) = -Tmat
    rw [mul_one]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hneg : (-1 : SL(2, ℤ)) ∈ K := ⟨[], Or.inr (by simp [evalSL])⟩
  have hTpow (k : ℤ) : Tmat ^ k ∈ K := Subgroup.zpow_mem K hT k
  have hmem : ∀ n : ℕ, ∀ A : SL(2, ℤ), (A 1 0).natAbs = n → A ∈ K := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hA
      by_cases hc : A 1 0 = 0
      · have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
          rw [← Matrix.det_fin_two]; exact A.prop
        rw [hc, mul_zero, sub_zero] at hdet
        have hdiag : (A 0 0 = 1 ∧ A 1 1 = 1) ∨ (A 0 0 = -1 ∧ A 1 1 = -1) := by
          have := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
          exact this
        rcases hdiag with ⟨h00, h11⟩ | ⟨h00, h11⟩
        · have heq : A = Tmat ^ (A 0 1) := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Tmat, ModularGroup.coe_T_zpow, h00, h11, hc]
          rw [heq]; exact hTpow (A 0 1)
        · have heq : A = (-1) * Tmat ^ (-A 0 1) := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Tmat, ModularGroup.coe_T_zpow, h00, h11, hc]
          rw [heq]; exact K.mul_mem hneg (hTpow (-A 0 1))
      · let q : ℤ := A 0 0 / A 1 0
        let B : SL(2, ℤ) := Smat * (Tmat ^ (-q) * A)
        have hB10 : B 1 0 = A 0 0 % A 1 0 := by
          have h1 : (Tmat ^ (-q) * A) 0 0 = A 0 0 - q * A 1 0 := by
            change ((Tmat ^ (-q)).1 * A.1) 0 0 = _
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            change (ModularGroup.T ^ (-q) : SL(2, ℤ)) 0 0 * A 0 0 +
              (ModularGroup.T ^ (-q) : SL(2, ℤ)) 0 1 * A 1 0 = _
            rw [show ((ModularGroup.T ^ (-q) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
                !![1, -q; 0, 1] from ModularGroup.coe_T_zpow (-q)]
            simp; ring
          have h2 : B 1 0 = (Tmat ^ (-q) * A) 0 0 := by
            change (ModularGroup.S.1 * (Tmat ^ (-q) * A).1) 1 0 = _
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            change (1 : ℤ) * (Tmat ^ (-q) * A) 0 0 + 0 * (Tmat ^ (-q) * A) 1 0 = _
            ring
          rw [h2, h1]
          have hdiv := Int.mul_ediv_add_emod (A 0 0) (A 1 0)
          dsimp [q]; linarith
        have hlt : (B 1 0).natAbs < n := by
          rw [← hA, hB10]
          have h0 : 0 ≤ A 0 0 % A 1 0 := Int.emod_nonneg _ hc
          have h1 : A 0 0 % A 1 0 < ((A 1 0).natAbs : ℤ) := Int.emod_lt _ hc
          exact Int.ofNat_lt.mp (by rwa [Int.natAbs_of_nonneg h0])
        have hBK : B ∈ K := ih _ hlt B rfl
        have hAeq : A = Tmat ^ q * ((-1) * Smat * B) := by
          dsimp [B]
          have : (-1 : SL(2, ℤ)) * Smat * Smat = 1 := by
            rw [mul_assoc, Smat_sq]; simp
          calc A = (Tmat ^ q * Tmat ^ (-q)) * A := by rw [← _root_.zpow_add]; simp
            _ = Tmat ^ q * (1 * (Tmat ^ (-q) * A)) := by rw [one_mul, mul_assoc]
            _ = Tmat ^ q * (((-1) * Smat * Smat) * (Tmat ^ (-q) * A)) := by rw [this]
            _ = Tmat ^ q * ((-1) * Smat * (Smat * (Tmat ^ (-q) * A))) := by simp [mul_assoc]
        rw [hAeq]
        exact K.mul_mem (hTpow q) (K.mul_mem (K.mul_mem hneg hS) hBK)
  exact hmem (M 1 0).natAbs M rfl

private noncomputable def phi : SL(2, ℤ) →* alternatingGroup (Fin 9) where
  toFun M := evalAlt (exists_word_SL2Z M).choose
  map_one' := by
    apply evalAlt_eq_of_evalSL_eq_pm (w₂ := [])
    exact (exists_word_SL2Z 1).choose_spec
  map_mul' A B := by
    rw [← evalAlt_append]
    apply evalAlt_eq_of_evalSL_eq_pm
    rw [evalSL_append]
    have hA := (exists_word_SL2Z A).choose_spec
    have hB := (exists_word_SL2Z B).choose_spec
    have hAB := (exists_word_SL2Z (A * B)).choose_spec
    rcases hAB with h | h <;> rcases hA with ha | ha <;> rcases hB with hb | hb <;>
      simp [h, ha, hb]

private lemma phi_S : phi Smat = aAlt := by
  change evalAlt (exists_word_SL2Z Smat).choose = evalAlt [.s]
  apply evalAlt_eq_of_evalSL_eq_pm
  simpa [evalSL, Letter.toSL] using (exists_word_SL2Z Smat).choose_spec

private lemma phi_U : phi Umat = bAlt := by
  change evalAlt (exists_word_SL2Z Umat).choose = evalAlt [.u1]
  apply evalAlt_eq_of_evalSL_eq_pm
  simpa [evalSL, Letter.toSL] using (exists_word_SL2Z Umat).choose_spec

private lemma phi_neg_one : phi (-1 : SL(2, ℤ)) = 1 := by
  change evalAlt (exists_word_SL2Z (-1)).choose = evalAlt []
  apply evalAlt_eq_of_evalSL_eq_pm
  rcases (exists_word_SL2Z (-1)).choose_spec with h | h
  · right; simpa [evalSL] using h
  · left; simpa [evalSL] using h

private lemma phi_surjective : Function.Surjective phi := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_aAlt_bAlt_eq_top, Subgroup.closure_le]
  intro g hg
  rcases hg with rfl | rfl
  · exact ⟨Smat, phi_S⟩
  · exact ⟨Umat, phi_U⟩

private noncomputable def Gamma1Counter : Subgroup SL(2, ℤ) := phi.ker

private lemma Gamma1Counter_finiteIndex : Gamma1Counter.FiniteIndex := by
  have : Finite (alternatingGroup (Fin 9)) := inferInstance
  have h := Subgroup.finiteIndex_ker phi
  exact h

private lemma Smat_not_mem_Gamma1Counter : Smat ∉ Gamma1Counter := by
  intro h
  have : phi Smat = 1 := h
  rw [phi_S] at this
  exact aAlt_ne_one this

private lemma neg_Smat_not_mem_Gamma1Counter : -Smat ∉ Gamma1Counter := by
  intro h
  have h1 : phi (-Smat) = 1 := h
  have h2 : (-Smat : SL(2, ℤ)) = (-1) * Smat := by simp
  rw [h2, map_mul, phi_neg_one, one_mul, phi_S] at h1
  exact aAlt_ne_one h1

/-! ### Part 3: `φ(Gamma N) = ⊤` for all `N ≥ 1` -/

private lemma card_alt9 : Nat.card (alternatingGroup (Fin 9)) = 181440 := by
  have hidx := Subgroup.index_mul_card (alternatingGroup (Fin 9))
  rw [alternatingGroup.index_eq_two] at hidx
  have h9 : Nat.card (Equiv.Perm (Fin 9)) = 362880 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num
  omega

private lemma no_surj_of_prime_pow {G : Type*} [Group G] [Finite G]
    (p k : ℕ) (hp : p.Prime) (hcard : Nat.card G = p ^ k)
    (f : G →* alternatingGroup (Fin 9)) : ¬ Function.Surjective f := by
  intro hf
  have hdvd : Nat.card (alternatingGroup (Fin 9)) ∣ Nat.card G := by
    have e := QuotientGroup.quotientKerEquivOfSurjective f hf
    rw [← Nat.card_congr e.toEquiv]
    exact Subgroup.card_quotient_dvd_card f.ker
  rw [card_alt9, hcard] at hdvd
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have h2 : 2 ∣ p ^ m := by rw [← hm]; norm_num
  have h3 : 3 ∣ p ^ m := by rw [← hm]; norm_num
  have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow h2)
  have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow h3)
  omega

private lemma simple_alt9 : IsSimpleGroup (alternatingGroup (Fin 9)) :=
  alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; omega)

private lemma surj_prod_factor {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ × G₂ →* alternatingGroup (Fin 9)) (hf : Function.Surjective f) :
    Function.Surjective (f.comp (MonoidHom.inl G₁ G₂)) ∨
    Function.Surjective (f.comp (MonoidHom.inr G₁ G₂)) := by
  have := simple_alt9
  let N₁ := (f.comp (MonoidHom.inl G₁ G₂)).range
  let N₂ := (f.comp (MonoidHom.inr G₁ G₂)).range
  have hN₁ : N₁.Normal := by
    constructor; intro x hx g
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨⟨g₁, g₂⟩, rfl⟩ := hf g
    refine ⟨g₁ * a * g₁⁻¹, ?_⟩
    dsimp [MonoidHom.comp_apply, MonoidHom.inl_apply]
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 1; ext <;> simp
  have hN₂ : N₂.Normal := by
    constructor; intro x hx g
    obtain ⟨b, rfl⟩ := hx
    obtain ⟨⟨g₁, g₂⟩, rfl⟩ := hf g
    refine ⟨g₂ * b * g₂⁻¹, ?_⟩
    dsimp [MonoidHom.comp_apply, MonoidHom.inr_apply]
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 1; ext <;> simp
  have hcomm : ∀ x ∈ N₁, ∀ y ∈ N₂, x * y = y * x := by
    intro x ⟨a, ha⟩ y ⟨b, hb⟩
    rw [← ha, ← hb]
    dsimp [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
    rw [← map_mul, ← map_mul]
    congr 1; ext <;> simp
  rcases hN₁.eq_bot_or_eq_top with h1 | h1
  · right
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    intro y _
    obtain ⟨⟨a, b⟩, rfl⟩ := hf y
    have ha : f (a, 1) = 1 := by
      have : f (a, 1) ∈ N₁ := ⟨a, rfl⟩
      rwa [h1, Subgroup.mem_bot] at this
    refine ⟨b, ?_⟩
    calc f (1, b) = f (a, 1) * f (1, b) := by rw [ha, one_mul]
      _ = f (a, b) := by rw [← map_mul]; congr 1; ext <;> simp
  · left
    rwa [← MonoidHom.range_eq_top]

private def slModEquivProd {m n : ℕ} (hmn : m.Coprime n) :
    SL(2, ZMod (m * n)) ≃* SL(2, ZMod m) × SL(2, ZMod n) :=
  let e := ZMod.chineseRemainder hmn
  { toFun := fun M =>
      (SpecialLinearGroup.map ((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom) M,
       SpecialLinearGroup.map ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom) M)
    invFun := fun P => SpecialLinearGroup.map e.symm.toRingHom
      ⟨Matrix.of fun i j => (P.1 i j, P.2 i j), by
        rw [Matrix.det_fin_two]; apply Prod.ext
        · change P.1 0 0 * P.1 1 1 - P.1 0 1 * P.1 1 0 = 1
          rw [← Matrix.det_fin_two]; exact P.1.prop
        · change P.2 0 0 * P.2 1 1 - P.2 0 1 * P.2 1 0 = 1
          rw [← Matrix.det_fin_two]; exact P.2.prop⟩
    left_inv := fun M => by
      ext i j
      exact e.symm_apply_apply (M i j)
    right_inv := fun P => by
      apply Prod.ext <;> (ext i j)
      · exact congrArg Prod.fst (e.apply_symm_apply (P.1 i j, P.2 i j))
      · exact congrArg Prod.snd (e.apply_symm_apply (P.1 i j, P.2 i j))
    map_mul' := fun A B => by
      apply Prod.ext <;> simp [map_mul] }

private def E12 {R : Type*} [CommRing R] (t : R) : SL(2, R) :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

private def E21 {R : Type*} [CommRing R] (t : R) : SL(2, R) :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

private lemma sl_mul_apply {R : Type*} [CommRing R] (A B : SL(2, R)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change (A.1 * B.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl_ext2 {R : Type*} [CommRing R] {A B : SL(2, R)}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma diag_eq_transvections {R : Type*} [CommRing R] (u : Rˣ) :
    (⟨!![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)], by simp [Matrix.det_fin_two]⟩ : SL(2, R)) =
      (E12 (u : R) * E21 (-((u⁻¹ : Rˣ) : R)) * E12 (u : R)) *
        (E12 (-1 : R) * E21 (1 : R) * E12 (-1 : R)) := by
  have hw (a b : R) (hab : a * b = 1) :
      (E12 a * E21 (-b) * E12 a) 0 0 = 0 ∧ (E12 a * E21 (-b) * E12 a) 0 1 = a ∧
      (E12 a * E21 (-b) * E12 a) 1 0 = -b ∧ (E12 a * E21 (-b) * E12 a) 1 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [sl_mul_apply, sl_mul_apply, sl_mul_apply])
    · change (1 * 1 + a * -b) * 1 + (1 * 0 + a * 1) * 0 = 0; linear_combination -hab
    · change (1 * 1 + a * -b) * a + (1 * 0 + a * 1) * 1 = a; linear_combination -(a * hab)
    · change (0 * 1 + 1 * -b) * 1 + (0 * 0 + 1 * 1) * 0 = -b; ring
    · change (0 * 1 + 1 * -b) * a + (0 * 0 + 1 * 1) * 1 = 0; linear_combination -hab
  have hu := hw (u : R) ((u⁻¹ : Rˣ) : R) u.mul_inv
  have h1 := hw (-1 : R) (-1 : R) (by ring)
  rw [show -(-1 : R) = 1 by ring] at h1
  apply sl_ext2 <;> rw [sl_mul_apply]
  · rw [hu.1, hu.2.1, h1.1, h1.2.2.1]; change (u : R) = 0 * 0 + (u : R) * 1; ring
  · rw [hu.1, hu.2.1, h1.2.1, h1.2.2.2]; change (0 : R) = 0 * -1 + (u : R) * 0; ring
  · rw [hu.2.2.1, hu.2.2.2, h1.1, h1.2.2.1]
    change (0 : R) = -((u⁻¹ : Rˣ) : R) * 0 + 0 * 1; ring
  · rw [hu.2.2.1, hu.2.2.2, h1.2.1, h1.2.2.2]
    change ((u⁻¹ : Rˣ) : R) = -((u⁻¹ : Rˣ) : R) * -1 + 0 * 0; ring

private lemma sl_zmod_prime_pow_gen (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    ∀ M : SL(2, ZMod (p ^ e)),
      M ∈ Subgroup.closure (Set.range (E12 (R := ZMod (p ^ e))) ∪
                            Set.range (E21 (R := ZMod (p ^ e)))) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let H := Subgroup.closure (Set.range (E12 (R := ZMod (p ^ e))) ∪
                             Set.range (E21 (R := ZMod (p ^ e))))
  have h12 (t : ZMod (p ^ e)) : E12 t ∈ H := Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)
  have h21 (t : ZMod (p ^ e)) : E21 t ∈ H := Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)
  have hunit_a : ∀ A : SL(2, ZMod (p ^ e)), IsUnit (A 0 0) → A ∈ H := by
    intro A ⟨u, hu⟩
    have hD : (⟨!![(u : ZMod (p ^ e)), 0; 0, ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))],
        by simp [Matrix.det_fin_two]⟩ : SL(2, ZMod (p ^ e))) ∈ H := by
      rw [diag_eq_transvections]
      exact H.mul_mem (H.mul_mem (H.mul_mem (h12 _) (h21 _)) (h12 _))
        (H.mul_mem (H.mul_mem (h12 _) (h21 _)) (h12 _))
    let c := A 1 0
    let b := A 0 1
    have hdet : (u : ZMod (p ^ e)) * A 1 1 - b * c = 1 := by
      have hAdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact A.prop
      rw [hu]; exact hAdet
    have huv : (u : ZMod (p ^ e)) * ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) = 1 := u.mul_inv
    let D : SL(2, ZMod (p ^ e)) :=
      ⟨!![(u : ZMod (p ^ e)), 0; 0, ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))],
        by simp [Matrix.det_fin_two]⟩
    have hA : A = E21 (c * ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) *
        (D * E12 (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * b)) := by
      let ui : ZMod (p ^ e) := ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))
      have hDE : (D * E12 (ui * b)) 0 0 = (u : ZMod (p ^ e)) ∧
          (D * E12 (ui * b)) 0 1 = b ∧ (D * E12 (ui * b)) 1 0 = 0 ∧
          (D * E12 (ui * b)) 1 1 = ui := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sl_mul_apply]
        · change (u : ZMod (p ^ e)) * 1 + 0 * 0 = (u : ZMod (p ^ e)); ring
        · change (u : ZMod (p ^ e)) * (ui * b) + 0 * 1 = b; linear_combination b * huv
        · change (0 : ZMod (p ^ e)) * 1 + ui * 0 = 0; ring
        · change (0 : ZMod (p ^ e)) * (ui * b) + ui * 1 = ui; ring
      apply sl_ext2 <;> rw [sl_mul_apply]
      · rw [hDE.1, hDE.2.2.1]; change A 0 0 = 1 * (u : ZMod (p ^ e)) + 0 * 0
        rw [← hu]; ring
      · rw [hDE.2.1, hDE.2.2.2]; change b = 1 * b + 0 * ui; ring
      · rw [hDE.1, hDE.2.2.1]; change c = (c * ui) * (u : ZMod (p ^ e)) + 1 * 0
        linear_combination -(c * huv)
      · rw [hDE.2.1, hDE.2.2.2]; change A 1 1 = (c * ui) * b + 1 * ui
        linear_combination ui * hdet - A 1 1 * huv
    rw [hA]; exact H.mul_mem (h21 _) (H.mul_mem hD (h12 _))
  have isUnit_of_not_dvd (x : ZMod (p ^ e)) (hx : ¬ p ∣ x.val) : IsUnit x := by
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hx
  intro M
  by_cases ha : p ∣ (M 0 0).val
  · have hc : ¬ p ∣ (M 1 0).val := by
      intro hcd
      have hMdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact M.prop
      have hd : p ∣ p ^ e := dvd_pow_self p (by omega)
      have hcast : ZMod.castHom hd (ZMod p) (M 0 0 * M 1 1 - M 0 1 * M 1 0) =
          ZMod.castHom hd (ZMod p) 1 := congrArg _ hMdet
      have h0a : ZMod.castHom hd (ZMod p) (M 0 0) = 0 := by
        rw [← ZMod.natCast_zmod_val (M 0 0), map_natCast, ZMod.natCast_eq_zero_iff]; exact ha
      have h0c : ZMod.castHom hd (ZMod p) (M 1 0) = 0 := by
        rw [← ZMod.natCast_zmod_val (M 1 0), map_natCast, ZMod.natCast_eq_zero_iff]; exact hcd
      have : NeZero p := ⟨hp.ne_zero⟩
      have h1ne0 : (1 : ZMod p) ≠ 0 := by
        intro h10
        have := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h10)
        exact hp.not_dvd_one this
      rw [map_sub, map_mul, map_mul, h0a, h0c, map_one] at hcast
      simp only [zero_mul, mul_zero, sub_self] at hcast
      exact h1ne0 hcast.symm
    obtain ⟨uc, huc⟩ := isUnit_of_not_dvd (M 1 0) hc
    let t := (1 - M 0 0) * ((uc⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))
    let M' := E12 t * M
    have hM'00 : M' 0 0 = 1 := by
      have h00 : M' 0 0 = (1 : ZMod (p ^ e)) * M 0 0 + t * M 1 0 := sl_mul_apply (E12 t) M 0 0
      rw [h00, ← huc]; dsimp [t]
      linear_combination (1 - M 0 0) * uc.inv_mul
    have hM' : M' ∈ H := hunit_a M' (by rw [hM'00]; exact isUnit_one)
    have hMeq : M = E12 (-t) * M' := by
      dsimp [M']
      rw [← mul_assoc]
      have hinv12 : E12 (-t) * E12 t = 1 := by
        apply sl_ext2 <;> rw [sl_mul_apply]
        · change (1 : ZMod (p ^ e)) * 1 + -t * 0 = 1; ring
        · change (1 : ZMod (p ^ e)) * t + -t * 1 = 0; ring
        · change (0 : ZMod (p ^ e)) * 1 + 1 * 0 = 0; ring
        · change (0 : ZMod (p ^ e)) * t + 1 * 1 = 1; ring
      rw [hinv12, one_mul]
    rw [hMeq]; exact H.mul_mem (h12 _) hM'
  · exact hunit_a M (isUnit_of_not_dvd (M 0 0) ha)

private lemma sl_reduction_surj (N : ℕ) (hN : 1 ≤ N) :
    Function.Surjective (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) :
      SL(2, ℤ) →* SL(2, ZMod N)) := by
  suffices hgen : ∀ M : SL(2, ZMod N),
      M ∈ Subgroup.closure (Set.range (E12 (R := ZMod N)) ∪ Set.range (E21 (R := ZMod N))) by
    have : NeZero N := ⟨by omega⟩
    intro M
    rw [← MonoidHom.mem_range]
    have hle : Subgroup.closure
        (Set.range (E12 (R := ZMod N)) ∪ Set.range (E21 (R := ZMod N))) ≤
        (SpecialLinearGroup.map (Int.castRingHom (ZMod N))).range := by
      rw [Subgroup.closure_le]
      rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · refine ⟨E12 (t.val : ℤ), sl_ext2 ?_ ?_ ?_ ?_⟩
        · change ((1 : ℤ) : ZMod N) = 1; simp
        · change (((t.val : ℤ)) : ZMod N) = t; simp
        · change ((0 : ℤ) : ZMod N) = 0; simp
        · change ((1 : ℤ) : ZMod N) = 1; simp
      · refine ⟨E21 (t.val : ℤ), sl_ext2 ?_ ?_ ?_ ?_⟩
        · change ((1 : ℤ) : ZMod N) = 1; simp
        · change ((0 : ℤ) : ZMod N) = 0; simp
        · change (((t.val : ℤ)) : ZMod N) = t; simp
        · change ((1 : ℤ) : ZMod N) = 1; simp
    exact hle (hgen M)

  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h1 : N = 1
    · subst h1; intro M
      have : Subsingleton (ZMod 1) := inferInstance
      have hM : M = 1 := by ext i j; exact Subsingleton.elim _ _
      rw [hM]; exact Subgroup.one_mem _
    · let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      let e := N.factorization p
      have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd N)
      let m := N / p ^ e
      have hdvd : p ^ e ∣ N := Nat.ordProj_dvd N p
      have hprod : p ^ e * m = N := Nat.mul_div_cancel' hdvd
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd)
        (pow_pos hp.pos e)
      have hN0 : N ≠ 0 := by omega
      have hcop : (p ^ e).Coprime m := (Nat.coprime_ordCompl hp hN0).pow_left e
      have hcast_gen : ∀ {a b : ℕ}, a = b →
          (∀ X : SL(2, ZMod a), X ∈ Subgroup.closure
            (Set.range (E12 (R := ZMod a)) ∪ Set.range (E21 (R := ZMod a)))) →
          (∀ X : SL(2, ZMod b), X ∈ Subgroup.closure
            (Set.range (E12 (R := ZMod b)) ∪ Set.range (E21 (R := ZMod b)))) := by
        rintro a _ rfl h; exact h
      by_cases hm1 : m = 1
      · have hNeq : p ^ e = N := by rw [← hprod, hm1, mul_one]
        exact hcast_gen hNeq (sl_zmod_prime_pow_gen p e hp he)
      · have hm_lt : m < N := by
          have : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
          nlinarith
        have hrec := ih m hm_lt hm_pos
        refine hcast_gen hprod fun M => ?_
        let eqv := slModEquivProd hcop
        let H := Subgroup.closure (Set.range (E12 (R := ZMod (p ^ e * m))) ∪
                                   Set.range (E21 (R := ZMod (p ^ e * m))))
        let lift1 : SL(2, ZMod (p ^ e)) →* SL(2, ZMod (p ^ e * m)) :=
          eqv.symm.toMonoidHom.comp (MonoidHom.inl _ _)
        let lift2 : SL(2, ZMod m) →* SL(2, ZMod (p ^ e * m)) :=
          eqv.symm.toMonoidHom.comp (MonoidHom.inr _ _)
        have hL1 : ∀ A, A ∈ Subgroup.closure (Set.range (E12 (R := ZMod (p ^ e))) ∪
            Set.range (E21 (R := ZMod (p ^ e)))) → lift1 A ∈ H := by
          intro A hA
          have hsub : Subgroup.closure (Set.range (E12 (R := ZMod (p ^ e))) ∪
              Set.range (E21 (R := ZMod (p ^ e)))) ≤ H.comap lift1 := by
            rw [Subgroup.closure_le]
            rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
            · apply Subgroup.subset_closure; left
              refine ⟨(ZMod.chineseRemainder hcop).symm (t, 0), sl_ext2 ?_ ?_ ?_ ?_⟩
              · change _ = (ZMod.chineseRemainder hcop).symm (1, 1)
                rw [← Prod.one_eq_mk, map_one]; rfl
              · rfl
              · change _ = (ZMod.chineseRemainder hcop).symm (0, 0)
                rw [← Prod.zero_eq_mk, map_zero]; rfl
              · change _ = (ZMod.chineseRemainder hcop).symm (1, 1)
                rw [← Prod.one_eq_mk, map_one]; rfl
            · apply Subgroup.subset_closure; right
              refine ⟨(ZMod.chineseRemainder hcop).symm (t, 0), sl_ext2 ?_ ?_ ?_ ?_⟩
              · change _ = (ZMod.chineseRemainder hcop).symm (1, 1)
                rw [← Prod.one_eq_mk, map_one]; rfl
              · change _ = (ZMod.chineseRemainder hcop).symm (0, 0)
                rw [← Prod.zero_eq_mk, map_zero]; rfl
              · rfl
              · change _ = (ZMod.chineseRemainder hcop).symm (1, 1)
                rw [← Prod.one_eq_mk, map_one]; rfl
          exact hsub hA
        have hL2 : ∀ B, B ∈ Subgroup.closure (Set.range (E12 (R := ZMod m)) ∪
            Set.range (E21 (R := ZMod m))) → lift2 B ∈ H := by
          intro B hB
          have hsub : Subgroup.closure (Set.range (E12 (R := ZMod m)) ∪
              Set.range (E21 (R := ZMod m))) ≤ H.comap lift2 := by
            rw [Subgroup.closure_le]
            rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
            · apply Subgroup.subset_closure; left
              refine ⟨(ZMod.chineseRemainder hcop).symm (0, t), sl_ext2 ?_ ?_ ?_ ?_⟩
              · change _ = (ZMod.chineseRemainder hcop).symm (1, 1)
                rw [← Prod.one_eq_mk, map_one]; rfl
              · rfl
              · change _ = (ZMod.chineseRemainder hcop).symm (0, 0)
                rw [← Prod.zero_eq_mk, map_zero]; rfl
              · change _ = (ZMod.chineseRemainder hcop).symm (1, 1)
                rw [← Prod.one_eq_mk, map_one]; rfl
            · apply Subgroup.subset_closure; right
              refine ⟨(ZMod.chineseRemainder hcop).symm (0, t), sl_ext2 ?_ ?_ ?_ ?_⟩
              · change _ = (ZMod.chineseRemainder hcop).symm (1, 1)
                rw [← Prod.one_eq_mk, map_one]; rfl
              · change _ = (ZMod.chineseRemainder hcop).symm (0, 0)
                rw [← Prod.zero_eq_mk, map_zero]; rfl
              · rfl
              · change _ = (ZMod.chineseRemainder hcop).symm (1, 1)
                rw [← Prod.one_eq_mk, map_one]; rfl
          exact hsub hB
        have hMeq : M = lift1 (eqv M).1 * lift2 (eqv M).2 := by
          apply eqv.injective
          simp [lift1, lift2]
        rw [hMeq]
        exact H.mul_mem (hL1 _ (sl_zmod_prime_pow_gen p e hp he _)) (hL2 _ (hrec _))

private lemma card_sl2_zmod_prime (p : ℕ) (hp : p.Prime) :
    Nat.card (SL(2, ZMod p)) = p * (p ^ 2 - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card]
  have hpart : Fintype.card (SL(2, ZMod p)) =
      Fintype.card {M : SL(2, ZMod p) // M 0 0 ≠ 0} +
      Fintype.card {M : SL(2, ZMod p) // M 0 0 = 0} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr
      { toFun := fun M => if h : M 0 0 = 0 then Sum.inr ⟨M, h⟩ else Sum.inl ⟨M, h⟩
        invFun := fun s => s.elim Subtype.val Subtype.val
        left_inv := fun M => by by_cases h : M 0 0 = 0 <;> simp [h]
        right_inv := fun s => by rcases s with ⟨M, h⟩ | ⟨M, h⟩ <;> simp [h] }
  have h1 : Fintype.card {M : SL(2, ZMod p) // M 0 0 ≠ 0} = (p - 1) * p * p := by
    let e : {M : SL(2, ZMod p) // M 0 0 ≠ 0} ≃
        {a : ZMod p // a ≠ 0} × ZMod p × ZMod p :=
      { toFun := fun ⟨M, h⟩ => (⟨M 0 0, h⟩, M 0 1, M 1 0)
        invFun := fun ⟨⟨a, ha⟩, b, c⟩ =>
          ⟨⟨!![a, b; c, a⁻¹ * (1 + b * c)], by
            simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            field_simp [ha]; ring⟩, ha⟩
        left_inv := fun ⟨M, h⟩ => by
          apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
          have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
              rw [← Matrix.det_fin_two]; exact M.prop
          field_simp [h]; linear_combination -hdet
        right_inv := fun ⟨⟨a, ha⟩, b, c⟩ => by simp }
    have huniq : Fintype.card {a : ZMod p // a = 0} = 1 := Fintype.card_unique
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_subtype_compl, huniq, ZMod.card p]
    ring
  have h2 : Fintype.card {M : SL(2, ZMod p) // M 0 0 = 0} = (p - 1) * p := by
    let e : {M : SL(2, ZMod p) // M 0 0 = 0} ≃ {b : ZMod p // b ≠ 0} × ZMod p :=
      { toFun := fun ⟨M, h⟩ => (⟨M 0 1, by
          intro hb
          have hdet := M.prop
          rw [Matrix.det_fin_two, h, hb] at hdet
          simp at hdet⟩, M 1 1)
        invFun := fun ⟨⟨b, hb⟩, d⟩ =>
          ⟨⟨!![0, b; -b⁻¹, d], by
            simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            field_simp [hb]; ring⟩, rfl⟩
        left_inv := fun ⟨M, h⟩ => by
          apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h]
          have hdet : -(M 0 1 * M 1 0) = 1 := by
            have := M.prop; rw [Matrix.det_fin_two, h, zero_mul, zero_sub] at this; exact this
          have hb : M 0 1 ≠ 0 := by
            intro hb; rw [hb, zero_mul, neg_zero] at hdet; exact zero_ne_one hdet
          field_simp [hb]; linear_combination hdet
        right_inv := fun ⟨⟨b, hb⟩, d⟩ => by simp }
    have huniq : Fintype.card {b : ZMod p // b = 0} = 1 := Fintype.card_unique
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype_compl,
        huniq, ZMod.card p]
  rw [hpart, h1, h2]
  have hp1 : 1 ≤ p := hp.one_le
  zify [hp1, show 1 ≤ p ^ 2 by nlinarith]
  ring

private lemma card_ker_step_dvd (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    ∃ k : ℕ, Nat.card (SpecialLinearGroup.map
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ e)) (ZMod (p ^ e))) :
      SL(2, ZMod (p ^ (e + 1))) →* SL(2, ZMod (p ^ e))).ker = p ^ k := by
  let red : SL(2, ZMod (p ^ (e + 1))) →* SL(2, ZMod (p ^ e)) :=
    SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow p (Nat.le_succ e)) (ZMod (p ^ e)))
  have : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let delta (i j : Fin 2) : ℤ := if i = j then 1 else 0
  have hdvd_entry (M : red.ker) (i j : Fin 2) :
      ((p ^ e : ℕ) : ℤ) ∣ ((M.1 i j).val : ℤ) - delta i j := by
    have hm : ZMod.castHom (pow_dvd_pow p (Nat.le_succ e)) (ZMod (p ^ e)) (M.1 i j) =
        (if i = j then 1 else 0) := by
      have hM : (red M) i j = (1 : SL(2, ZMod (p ^ e))) i j :=
        congrArg (fun X : SL(2, ZMod (p ^ e)) => X i j) M.2
      have h1 : (1 : SL(2, ZMod (p ^ e))) i j = if i = j then 1 else 0 := Matrix.one_apply
      exact hM.trans h1
    have hm' : ((((M.1 i j).val : ℤ) - delta i j : ℤ) : ZMod (p ^ e)) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, sub_eq_zero]
      have hc : ((M.1 i j).val : ZMod (p ^ e)) =
          ZMod.castHom (pow_dvd_pow p (Nat.le_succ e)) (ZMod (p ^ e)) (M.1 i j) := by
        conv_rhs => rw [← ZMod.natCast_zmod_val (M.1 i j)]
        rw [map_natCast]
      rw [hc, hm]
      by_cases hij : i = j
      · simp [delta, hij]
      · simp [delta, hij]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm'
  let qEntry (M : red.ker) (i j : Fin 2) : ℤ :=
    (((M.1 i j).val : ℤ) - delta i j) / ((p ^ e : ℕ) : ℤ)
  have hdecomp (M : red.ker) (i j : Fin 2) :
      ((M.1 i j).val : ℤ) = delta i j + ((p ^ e : ℕ) : ℤ) * qEntry M i j := by
    have hdiv := Int.mul_ediv_cancel' (hdvd_entry M i j)
    change ((M.1 i j).val : ℤ) =
      delta i j + ((p ^ e : ℕ) : ℤ) * ((((M.1 i j).val : ℤ) - delta i j) / ((p ^ e : ℕ) : ℤ))
    linarith
  let toMat : red.ker →* Multiplicative (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    { toFun := fun M => Multiplicative.ofAdd (Matrix.of fun i j => (qEntry M i j : ZMod p))
      map_one' := by
        apply Multiplicative.toAdd.injective; ext i j
        change (qEntry 1 i j : ZMod p) = 0
        have h1 : (((1 : red.ker).1 i j)).val = if i = j then 1 else 0 := by
          have hne1 : p ^ (e + 1) ≠ 1 := ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))
          by_cases hij : i = j
          · subst hij; simp only [ite_true]
            have h11 : ((1 : red.ker).1 i i) = 1 := by
              change (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (e + 1)))) i i = 1
              simp
            rw [h11]; exact ZMod.val_one'' hne1
          · simp only [hij, ite_false]
            change (if i = j then (1 : ZMod (p ^ (e + 1))) else 0).val = 0
            simp [hij]
        dsimp only [qEntry, delta]; rw [h1]; by_cases hij : i = j <;> simp [hij]
      map_mul' := fun A B => by
        apply Multiplicative.toAdd.injective; ext i j
        change (qEntry (A * B) i j : ZMod p) = (qEntry A i j : ZMod p) + (qEntry B i j : ZMod p)
        have hcong : (((A * B).1 i j).val : ℤ) ≡
            ∑ k : Fin 2, ((A.1 i k).val : ℤ) * ((B.1 k j).val : ℤ) [ZMOD (p ^ (e + 1) : ℕ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          push_cast
          simp [Matrix.mul_apply]
        have hsum : ∑ k : Fin 2, ((A.1 i k).val : ℤ) * ((B.1 k j).val : ℤ) =
            delta i j + ((p ^ e : ℕ) : ℤ) * (qEntry A i j + qEntry B i j) +
              ((p ^ e : ℕ) : ℤ) * ((p ^ e : ℕ) : ℤ) *
                ∑ k : Fin 2, qEntry A i k * qEntry B k j := by
          conv_lhs =>
            arg 2; ext k
            rw [hdecomp A i k, hdecomp B k j]
          fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, delta] <;> ring
        rw [hdecomp (A * B) i j, hsum] at hcong
        have hdvd_pe1 : ((p ^ (e + 1) : ℕ) : ℤ) ∣
            ((p ^ e : ℕ) : ℤ) * (qEntry (A * B) i j - (qEntry A i j + qEntry B i j)) := by
          have hd1 := Int.modEq_iff_dvd.mp hcong.symm
          have hd2 : ((p ^ (e + 1) : ℕ) : ℤ) ∣
              ((p ^ e : ℕ) : ℤ) * ((p ^ e : ℕ) : ℤ) := by
            push_cast
            rw [← pow_add]
            exact pow_dvd_pow (p : ℤ) (by omega)
          have hd3 := dvd_add hd1
            (dvd_mul_of_dvd_left hd2 (∑ k : Fin 2, qEntry A i k * qEntry B k j))
          have heq : delta i j + ((p ^ e : ℕ) : ℤ) * qEntry (A * B) i j -
              (delta i j + ((p ^ e : ℕ) : ℤ) * (qEntry A i j + qEntry B i j) +
                ((p ^ e : ℕ) : ℤ) * ((p ^ e : ℕ) : ℤ) *
                  ∑ k : Fin 2, qEntry A i k * qEntry B k j) +
              ((p ^ e : ℕ) : ℤ) * ((p ^ e : ℕ) : ℤ) *
                ∑ k : Fin 2, qEntry A i k * qEntry B k j =
              ((p ^ e : ℕ) : ℤ) * (qEntry (A * B) i j - (qEntry A i j + qEntry B i j)) := by ring
          rwa [heq] at hd3
        have hpe_pos : (0 : ℤ) < (p ^ e : ℕ) := by exact_mod_cast pow_pos hp.pos e
        have hp_dvd : (p : ℤ) ∣ qEntry (A * B) i j - (qEntry A i j + qEntry B i j) := by
          rcases hdvd_pe1 with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have hpow : ((p ^ (e + 1) : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) * p := by
            push_cast [pow_succ]; ring
          rw [hpow] at ht
          have := mul_left_cancel₀ (ne_of_gt hpe_pos) (by linarith :
            ((p ^ e : ℕ) : ℤ) * (qEntry (A * B) i j - (qEntry A i j + qEntry B i j)) =
            ((p ^ e : ℕ) : ℤ) * (p * t))
          exact this
        rw [← sub_eq_zero, ← Int.cast_add, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hp_dvd }
  have hinj : Function.Injective toMat := by
    intro A B hAB
    apply Subtype.ext; ext i j
    have hq : (qEntry A i j : ZMod p) = (qEntry B i j : ZMod p) := by
      have := congrArg
        (fun X : Multiplicative (Matrix (Fin 2) (Fin 2) (ZMod p)) => Multiplicative.toAdd X i j)
        hAB
      exact this
    have hp_dvd : (p : ℤ) ∣ qEntry A i j - qEntry B i j := by
      rwa [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hq
    have hpe1_dvd : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((A.1 i j).val : ℤ) - ((B.1 i j).val : ℤ) := by
      rw [hdecomp A i j, hdecomp B i j]
      rcases hp_dvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      push_cast [pow_succ]
      linear_combination ((p : ℤ) ^ e) * ht
    have heq : (((A.1 i j).val : ℤ) : ZMod (p ^ (e + 1))) =
        (((B.1 i j).val : ℤ) : ZMod (p ^ (e + 1))) := by
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hpe1_dvd
    simpa using heq
  have hdvd : Nat.card red.ker ∣ p ^ 4 := by
    have h1 := Subgroup.card_subgroup_dvd_card toMat.range
    have h2 : Nat.card red.ker = Nat.card toMat.range :=
      Nat.card_congr (Equiv.ofBijective (fun x => ⟨toMat x, x, rfl⟩)
        ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩⟩)
    have h3 : Nat.card (Multiplicative (Matrix (Fin 2) (Fin 2) (ZMod p))) = p ^ 4 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective Multiplicative.toAdd.bijective]
      change Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4
      simp [ZMod.card p]
      ring
    rw [h2, ← h3]; exact h1
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨k, hk⟩

private lemma no_surj_sl2_zmod_prime (p : ℕ) (hp : p.Prime)
    (f : SL(2, ZMod p) →* alternatingGroup (Fin 9)) : ¬ Function.Surjective f := by
  intro hf
  have : Fact p.Prime := ⟨hp⟩
  by_cases hlt : p < 5
  · have hle : Nat.card (SL(2, ZMod p)) < 181440 := by
      rw [card_sl2_zmod_prime p hp]
      have : p = 2 ∨ p = 3 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · exact Or.inl rfl
        · exact Or.inr (by have := hp.two_le; omega)
      rcases this with rfl | rfl <;> norm_num
    have hge : 181440 ≤ Nat.card (SL(2, ZMod p)) := by
      rw [← card_alt9]; exact Nat.card_le_card_of_surjective f hf
    omega
  · have hge5 : 5 ≤ p := by omega
    have h4 : 4 ≤ Nat.card (ZMod p) := by rw [Nat.card_zmod]; omega
    have hcenter : Subgroup.center (SL(2, ZMod p)) ≤ f.ker := by
      intro z hz
      rw [MonoidHom.mem_ker]
      have hzc : f z ∈ Subgroup.center (alternatingGroup (Fin 9)) := by
        rw [Subgroup.mem_center_iff]
        intro g
        obtain ⟨x, rfl⟩ := hf g
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz x]
      have := simple_alt9
      have hbot : Subgroup.center (alternatingGroup (Fin 9)) = ⊥ := by
        rcases
          (Subgroup.center (alternatingGroup (Fin 9))).normal_of_characteristic.eq_bot_or_eq_top
          with hb | ht
        · exact hb
        · exfalso; apply alt9_noncomm; intro x y
          have hx : x ∈ Subgroup.center (alternatingGroup (Fin 9)) := by rw [ht]; trivial
          exact (Subgroup.mem_center_iff.mp hx y).symm
      rwa [hbot, Subgroup.mem_bot] at hzc
    let fbar : PSL(2, ZMod p) →* alternatingGroup (Fin 9) :=
      QuotientGroup.lift (Subgroup.center (SL(2, ZMod p))) f hcenter
    have hfbar : Function.Surjective fbar := by
      intro g; obtain ⟨x, rfl⟩ := hf g; exact ⟨QuotientGroup.mk x, rfl⟩
    have hpsl_simple : IsSimpleGroup (PSL(2, ZMod p)) :=
      Matrix.ProjectiveSpecialLinearGroup.rank_two_simple h4
    have hker_bot : fbar.ker = ⊥ := by
      rcases fbar.normal_ker.eq_bot_or_eq_top with hb | ht
      · exact hb
      · exfalso
        obtain ⟨x, hx⟩ := hfbar aAlt
        have : x ∈ fbar.ker := by rw [ht]; trivial
        rw [MonoidHom.mem_ker, hx] at this
        exact aAlt_ne_one this
    have hinj : Function.Injective fbar := (MonoidHom.ker_eq_bot_iff fbar).mp hker_bot
    have hcard_eq : Nat.card (PSL(2, ZMod p)) = 181440 := by
      rw [← card_alt9]; exact Nat.card_congr (Equiv.ofBijective fbar ⟨hinj, hfbar⟩)
    have hcard_center : Nat.card (Subgroup.center (SL(2, ZMod p))) = 2 := by
      have hne_neg : (1 : SL(2, ZMod p)) ≠ -1 := by
        intro h
        have h00 : (1 : ZMod p) = -1 := congrArg (fun M : SL(2, ZMod p) => M 0 0) h
        have h2 : (2 : ZMod p) = 0 := by linear_combination h00
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
        have := Nat.le_of_dvd (by norm_num) hd; omega
      have hmem : ∀ z : SL(2, ZMod p), z ∈ Subgroup.center (SL(2, ZMod p)) ↔
          z = 1 ∨ z = -1 := by
        intro z; constructor
        · intro hz
          have hc12 : E12 (1 : ZMod p) * z = z * E12 1 := Subgroup.mem_center_iff.mp hz (E12 1)
          have hc21 : E21 (1 : ZMod p) * z = z * E21 1 := Subgroup.mem_center_iff.mp hz (E21 1)
          have h10 : z 1 0 = 0 := by
            have e00 := congrArg (fun M : SL(2, ZMod p) => M 0 0) hc12
            rw [sl_mul_apply, sl_mul_apply] at e00
            change 1 * z 0 0 + 1 * z 1 0 = z 0 0 * 1 + z 0 1 * 0 at e00
            linear_combination e00
          have h01 : z 0 1 = 0 := by
            have e00 := congrArg (fun M : SL(2, ZMod p) => M 0 0) hc21
            rw [sl_mul_apply, sl_mul_apply] at e00
            change 1 * z 0 0 + 0 * z 1 0 = z 0 0 * 1 + z 0 1 * 1 at e00
            linear_combination -e00
          have heq : z 0 0 = z 1 1 := by
            have e01 := congrArg (fun M : SL(2, ZMod p) => M 0 1) hc12
            rw [sl_mul_apply, sl_mul_apply] at e01
            change 1 * z 0 1 + 1 * z 1 1 = z 0 0 * 1 + z 0 1 * 1 at e01
            linear_combination -e01
          have hdet : z 0 0 * z 1 1 - z 0 1 * z 1 0 = 1 := by
            rw [← Matrix.det_fin_two]; exact z.prop
          rw [h01, h10, ← heq] at hdet
          have hfac : (z 0 0 - 1) * (z 0 0 + 1) = 0 := by linear_combination hdet
          rcases mul_eq_zero.mp hfac with ha | ha
          · left; have ha1 : z 0 0 = 1 := sub_eq_zero.mp ha
            ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, ← heq, h01, h10]
          · right; have ham1 : z 0 0 = -1 := eq_neg_of_add_eq_zero_left ha
            ext i j; fin_cases i <;> fin_cases j <;> simp [ham1, ← heq, h01, h10]
        · rintro (rfl | rfl)
          · exact Subgroup.one_mem _
          · rw [Subgroup.mem_center_iff]; intro g; simp
      rw [Nat.card_eq_fintype_card]
      let e : Subgroup.center (SL(2, ZMod p)) ≃ Bool :=
        { toFun := fun z => if z.1 = 1 then true else false
          invFun := fun b => if b then ⟨1, (hmem 1).mpr (Or.inl rfl)⟩
                             else ⟨-1, (hmem (-1)).mpr (Or.inr rfl)⟩
          left_inv := fun ⟨z, hz⟩ => by
            rcases (hmem z).mp hz with rfl | rfl
            · simp
            · simp [hne_neg.symm]
          right_inv := fun b => by cases b <;> simp [hne_neg.symm] }
      rw [Fintype.card_congr e]; rfl
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Subgroup.center (SL(2, ZMod p)))
    rw [card_sl2_zmod_prime p hp, hcard_center] at hlag
    change p * (p ^ 2 - 1) = Nat.card (PSL(2, ZMod p)) * 2 at hlag
    rw [hcard_eq] at hlag
    have hp1 : 1 ≤ p := hp.one_le
    have hmul : p * (p ^ 2 - 1) = 362880 := hlag
    by_cases h71 : p ≤ 71
    · have : p * (p ^ 2 - 1) ≤ 71 * (71 ^ 2 - 1) := by
        apply Nat.mul_le_mul h71; apply Nat.sub_le_sub_right; nlinarith
      omega
    · have h72 : 72 ≤ p := by omega
      have : 72 * (72 ^ 2 - 1) ≤ p * (p ^ 2 - 1) := by
        apply Nat.mul_le_mul h72; apply Nat.sub_le_sub_right; nlinarith
      omega

private lemma no_surj_sl2_zmod_prime_pow (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    ∀ f : SL(2, ZMod (p ^ e)) →* alternatingGroup (Fin 9), ¬ Function.Surjective f := by
  induction e with
  | zero => omega
  | succ e ih =>
    intro f hf
    by_cases he0 : e = 0
    · subst he0
      have hcast_ns : ∀ {a b : ℕ}, a = b →
          (∀ g : SL(2, ZMod a) →* alternatingGroup (Fin 9), ¬ Function.Surjective g) →
          (∀ g : SL(2, ZMod b) →* alternatingGroup (Fin 9), ¬ Function.Surjective g) := by
        rintro a _ rfl h; exact h
      exact hcast_ns (pow_one p).symm (no_surj_sl2_zmod_prime p hp) f hf
    · have he1 : 1 ≤ e := by omega
      let red : SL(2, ZMod (p ^ (e + 1))) →* SL(2, ZMod (p ^ e)) :=
        SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow p (Nat.le_succ e)) (ZMod (p ^ e)))
      have := simple_alt9
      have hnorm : (red.ker.map f).Normal :=
        ⟨fun y ⟨x, hx, hxy⟩ g => by
          obtain ⟨a, rfl⟩ := hf g
          exact ⟨a * x * a⁻¹, red.normal_ker.conj_mem x hx a, by simp [hxy]⟩⟩
      rcases hnorm.eq_bot_or_eq_top with hb | ht
      · have hle : red.ker ≤ f.ker := by
          intro x hx
          have : f x ∈ red.ker.map f := ⟨x, hx, rfl⟩
          rwa [hb, Subgroup.mem_bot] at this
        have hred_surj : Function.Surjective red := by
          intro B
          obtain ⟨A, hA⟩ := sl_reduction_surj (p ^ e) (pow_pos hp.pos e) B
          refine ⟨SpecialLinearGroup.map (Int.castRingHom (ZMod (p ^ (e + 1)))) A, ?_⟩
          rw [← hA]; ext i j; simp [red]
        let f' : SL(2, ZMod (p ^ e)) →* alternatingGroup (Fin 9) :=
          (QuotientGroup.lift red.ker f hle).comp
            (QuotientGroup.quotientKerEquivOfSurjective red hred_surj).symm.toMonoidHom
        have hf' : Function.Surjective f' := by
          intro g; obtain ⟨x, rfl⟩ := hf g
          refine ⟨red x, ?_⟩
          dsimp [f']
          have : (QuotientGroup.quotientKerEquivOfSurjective red hred_surj).symm (red x) =
              QuotientGroup.mk x := by
            apply (QuotientGroup.quotientKerEquivOfSurjective red hred_surj).injective
            rw [MulEquiv.apply_symm_apply]; rfl
          rw [this]; rfl
        exact ih he1 f' hf'
      · obtain ⟨k, hk⟩ := card_ker_step_dvd p e hp he1
        have : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have hfker : Function.Surjective (f.comp red.ker.subtype) := by
          intro g
          have : g ∈ red.ker.map f := by rw [ht]; trivial
          obtain ⟨x, hx, hfx⟩ := this
          exact ⟨⟨x, hx⟩, hfx⟩
        exact no_surj_of_prime_pow p k hp hk (f.comp red.ker.subtype) hfker

private lemma no_surj_sl2_zmod (N : ℕ) (hN : 1 ≤ N) :
    ∀ f : SL(2, ZMod N) →* alternatingGroup (Fin 9), ¬ Function.Surjective f := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro f hf
    by_cases h1 : N = 1
    · subst h1
      have : Subsingleton (SL(2, ZMod 1)) :=
        ⟨fun A B => by ext i j; exact Subsingleton.elim _ _⟩
      obtain ⟨x, hx⟩ := hf aAlt
      obtain ⟨y, hy⟩ := hf 1
      rw [Subsingleton.elim x y, hy] at hx
      exact aAlt_ne_one hx.symm
    · let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      let e := N.factorization p
      have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd N)
      let m := N / p ^ e
      have hdvd : p ^ e ∣ N := Nat.ordProj_dvd N p
      have hprod : p ^ e * m = N := Nat.mul_div_cancel' hdvd
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hp.pos e)
      have hN0 : N ≠ 0 := by omega
      have hcop : (p ^ e).Coprime m := (Nat.coprime_ordCompl hp hN0).pow_left e
      have hcast_ns : ∀ {a b : ℕ}, a = b →
          (∀ g : SL(2, ZMod a) →* alternatingGroup (Fin 9), ¬ Function.Surjective g) →
          (∀ g : SL(2, ZMod b) →* alternatingGroup (Fin 9), ¬ Function.Surjective g) := by
        rintro a _ rfl h; exact h
      by_cases hm1 : m = 1
      · have hNeq : p ^ e = N := by rw [← hprod, hm1, mul_one]
        exact hcast_ns hNeq (no_surj_sl2_zmod_prime_pow p e hp he) f hf
      · have hm_lt : m < N := by
          have : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
          nlinarith
        refine hcast_ns hprod (fun f hf => ?_) f hf
        let g := f.comp (slModEquivProd hcop).symm.toMonoidHom
        have hg : Function.Surjective g := hf.comp (slModEquivProd hcop).symm.surjective
        rcases surj_prod_factor g hg with hleft | hright
        · exact no_surj_sl2_zmod_prime_pow p e hp he _ hleft
        · exact ih m hm_lt hm_pos _ hright

private lemma phi_map_Gamma_eq_top (N : ℕ) (hN : 1 ≤ N) :
    (CongruenceSubgroup.Gamma N).map phi = ⊤ := by
  have := simple_alt9
  have hnorm : ((CongruenceSubgroup.Gamma N).map phi).Normal :=
    ⟨fun y ⟨x, hx, hxy⟩ g => by
      obtain ⟨a, rfl⟩ := phi_surjective g
      have hGn : (CongruenceSubgroup.Gamma N).Normal := by
        constructor; intro u hu v
        rw [CongruenceSubgroup.Gamma_mem'] at hu ⊢
        simp [map_mul, map_inv, hu]
      exact ⟨a * x * a⁻¹, hGn.conj_mem x hx a, by simp [hxy]⟩⟩
  rcases hnorm.eq_bot_or_eq_top with hb | ht
  · exfalso
    let red : SL(2, ℤ) →* SL(2, ZMod N) := SpecialLinearGroup.map (Int.castRingHom (ZMod N))
    have hker : red.ker ≤ phi.ker := by
      intro x hx
      have hxG : x ∈ CongruenceSubgroup.Gamma N := by
        rw [CongruenceSubgroup.Gamma_mem']; exact hx
      have : phi x ∈ (CongruenceSubgroup.Gamma N).map phi := ⟨x, hxG, rfl⟩
      rwa [hb, Subgroup.mem_bot] at this
    have hred_surj : Function.Surjective red := sl_reduction_surj N hN
    let f : SL(2, ZMod N) →* alternatingGroup (Fin 9) :=
      (QuotientGroup.lift red.ker phi hker).comp
        (QuotientGroup.quotientKerEquivOfSurjective red hred_surj).symm.toMonoidHom
    have hf : Function.Surjective f := by
      intro g; obtain ⟨x, rfl⟩ := phi_surjective g
      refine ⟨red x, ?_⟩
      dsimp [f]
      have : (QuotientGroup.quotientKerEquivOfSurjective red hred_surj).symm (red x) =
          QuotientGroup.mk x := by
        apply (QuotientGroup.quotientKerEquivOfSurjective red hred_surj).injective
        rw [MulEquiv.apply_symm_apply]; rfl
      rw [this]; rfl
    exact no_surj_sl2_zmod N hN f hf
  · exact ht

private lemma Gamma1Counter_not_congruence :
    ¬ CongruenceSubgroup.IsCongruenceSubgroup Gamma1Counter := by
  rintro ⟨N, hN, hle⟩
  have hpos : 1 ≤ N := Nat.pos_of_ne_zero hN
  have htop := phi_map_Gamma_eq_top N hpos
  have ha : aAlt ∈ (CongruenceSubgroup.Gamma N).map phi := by rw [htop]; trivial
  obtain ⟨x, hx, hfx⟩ := ha
  have hxk : phi x = 1 := hle hx
  rw [hxk] at hfx
  exact aAlt_ne_one hfx.symm

private lemma exists_splitting_S {Γ₂ : Subgroup SL(2, ℤ)}
    (hcong : CongruenceSubgroup.IsCongruenceSubgroup Γ₂) :
    ∃ γ₁ γ₂ : SL(2, ℤ), γ₁ ∈ Gamma1Counter ∧ γ₂ ∈ Γ₂ ∧ γ₁ = γ₂ * Smat := by
  rcases hcong with ⟨N, hN, hle⟩
  have hpos : 1 ≤ N := Nat.pos_of_ne_zero hN
  have ha : aAlt ∈ (CongruenceSubgroup.Gamma N).map phi := by
    rw [phi_map_Gamma_eq_top N hpos]; trivial
  obtain ⟨γ₂, hγ₂N, hφ₂⟩ := ha
  refine ⟨γ₂ * Smat, γ₂, ?_, hle hγ₂N, rfl⟩
  change phi (γ₂ * Smat) = 1
  rw [map_mul, hφ₂, phi_S, aAlt_sq]

private lemma Smat_isOfFinOrder : IsOfFinOrder Smat := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨4, by norm_num, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma neg_Smat_isOfFinOrder : IsOfFinOrder (-Smat) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨4, by norm_num, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma Smat_ne_one : Smat ≠ 1 := by
  intro h
  have := congrArg (fun M : SL(2, ℤ) => M 0 0) h
  norm_num [Smat, ModularGroup.S] at this

private lemma neg_Smat_ne_one : -Smat ≠ 1 := by
  intro h
  have h0 : (-Smat : SL(2, ℤ)) 0 0 = 0 := rfl
  have h1 := congrArg (fun M : SL(2, ℤ) => M 0 0) h
  rw [h0] at h1; norm_num at h1

private lemma coe_sl_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private lemma sl_denom_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom γ τ = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma sl_denom_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
  rw [← sl_denom_eq γ τ]
  exact UpperHalfPlane.denom_ne_zero γ τ

/-! ### Part 4: Weight-`12m` Poincaré series separating `I` and `γ₁ • I` -/

private def denomIC (γ : SL(2, ℤ)) (z : ℂ) : ℂ :=
  ((γ 0 0 : ℂ) + Complex.I * (γ 1 0 : ℂ)) * z + ((γ 0 1 : ℂ) + Complex.I * (γ 1 1 : ℂ))

private def denomI (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := denomIC γ (τ : ℂ)

private lemma denomIC_cocycle (γ σ : SL(2, ℤ)) (τ : ℍ) :
    denomI (γ * σ) τ = denomI γ (σ • τ) * UpperHalfPlane.denom σ τ := by
  dsimp only [denomI, denomIC]
  rw [coe_sl_smul, sl_denom_eq]
  have hd : (σ 1 0 : ℂ) * (τ : ℂ) + (σ 1 1 : ℂ) ≠ 0 := sl_denom_ne_zero σ τ
  rw [sl_mul_apply, sl_mul_apply, sl_mul_apply, sl_mul_apply]
  conv_rhs => rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd]
  push_cast
  ring

private lemma norm_sq_denomIC (γ : SL(2, ℤ)) (z : ℂ) :
    ‖denomIC γ z‖ ^ 2 =
      ((γ 0 0 : ℝ) * z.re + (γ 0 1 : ℝ) - (γ 1 0 : ℝ) * z.im) ^ 2 +
      ((γ 0 0 : ℝ) * z.im + (γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (denomIC γ z).re =
      (γ 0 0 : ℝ) * z.re + (γ 0 1 : ℝ) - (γ 1 0 : ℝ) * z.im := by
    simp [denomIC]; ring
  have him : (denomIC γ z).im =
      (γ 0 0 : ℝ) * z.im + (γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ) := by
    simp [denomIC]
  rw [hre, him]; ring

private lemma lagrange_denomIC (γ : SL(2, ℤ)) (z : ℂ) :
    let a : ℝ := γ 0 0; let b : ℝ := γ 0 1; let c : ℝ := γ 1 0; let d : ℝ := γ 1 1
    let p : ℝ := a * z.re + b - c * z.im
    let q : ℝ := a * z.im + c * z.re + d
    (a ^ 2 + c ^ 2) * (p ^ 2 + q ^ 2) =
      (a * p + c * q) ^ 2 + (1 + (a ^ 2 + c ^ 2) * z.im) ^ 2 := by
  have hdet : (γ 0 0 : ℝ) * (γ 1 1 : ℝ) - (γ 0 1 : ℝ) * (γ 1 0 : ℝ) = 1 := by
    exact_mod_cast (by rw [← Matrix.det_fin_two]; exact γ.prop :
      γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1)
  dsimp only
  linear_combination (2 * ((γ 0 0 : ℝ) ^ 2 + (γ 1 0 : ℝ) ^ 2) * z.im +
    ((γ 0 0 : ℝ) * (γ 1 1 : ℝ) - (γ 0 1 : ℝ) * (γ 1 0 : ℝ)) + 1) * hdet

private lemma ac_sq_pos (γ : SL(2, ℤ)) : (1 : ℝ) ≤ (γ 0 0 : ℝ) ^ 2 + (γ 1 0 : ℝ) ^ 2 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.prop
  have hne : γ 0 0 ≠ 0 ∨ γ 1 0 ≠ 0 := by
    by_contra h
    have h0 : γ 0 0 = 0 := by by_contra ha; exact h (Or.inl ha)
    have h1 : γ 1 0 = 0 := by by_contra hc; exact h (Or.inr hc)
    rw [h0, h1] at hdet; norm_num at hdet
  have hint : (1 : ℤ) ≤ γ 0 0 ^ 2 + γ 1 0 ^ 2 := by
    rcases hne with ha | hc
    · have : γ 0 0 ≤ -1 ∨ 1 ≤ γ 0 0 := by omega
      rcases this with h | h <;> nlinarith [sq_nonneg (γ 1 0)]
    · have : γ 1 0 ≤ -1 ∨ 1 ≤ γ 1 0 := by omega
      rcases this with h | h <;> nlinarith [sq_nonneg (γ 0 0)]
  exact_mod_cast hint

private lemma norm_sq_denomIC_ge_four_im (γ : SL(2, ℤ)) {z : ℂ} (_hz : 0 < z.im) :
    4 * z.im ≤ ‖denomIC γ z‖ ^ 2 := by
  rw [norm_sq_denomIC]
  have hl := lagrange_denomIC γ z
  have hac : 0 < (γ 0 0 : ℝ) ^ 2 + (γ 1 0 : ℝ) ^ 2 := by linarith [ac_sq_pos γ]
  nlinarith [sq_nonneg ((γ 0 0 : ℝ) * ((γ 0 0 : ℝ) * z.re + (γ 0 1 : ℝ) - (γ 1 0 : ℝ) * z.im) +
      (γ 1 0 : ℝ) * ((γ 0 0 : ℝ) * z.im + (γ 1 0 : ℝ) * z.re + (γ 1 1 : ℝ))),
    sq_nonneg (1 - ((γ 0 0 : ℝ) ^ 2 + (γ 1 0 : ℝ) ^ 2) * z.im)]

private lemma denomIC_ne_zero (γ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) : denomIC γ z ≠ 0 := by
  intro h
  have := norm_sq_denomIC_ge_four_im γ hz
  rw [h, norm_zero, zero_pow (by norm_num)] at this
  linarith

private lemma frob_sq_le_const_mul_denomIC (γ : SL(2, ℤ)) {z : ℂ} {δ R : ℝ}
    (hδ : 0 < δ) (hy : δ ≤ z.im) (hR : z.re ^ 2 + z.im ^ 2 ≤ R) :
    (γ 0 0 : ℝ) ^ 2 + (γ 0 1 : ℝ) ^ 2 + (γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2 ≤
      (4 + (1 + 4 * R) / δ ^ 2) * ‖denomIC γ z‖ ^ 2 := by
  rw [norm_sq_denomIC]
  set a : ℝ := (γ 0 0 : ℝ)
  set b : ℝ := (γ 0 1 : ℝ)
  set c : ℝ := (γ 1 0 : ℝ)
  set d : ℝ := (γ 1 1 : ℝ)
  set p : ℝ := a * z.re + b - c * z.im
  set q : ℝ := a * z.im + c * z.re + d
  have hl : (a ^ 2 + c ^ 2) * (p ^ 2 + q ^ 2) =
      (a * p + c * q) ^ 2 + (1 + (a ^ 2 + c ^ 2) * z.im) ^ 2 := lagrange_denomIC γ z
  have hac_pos : 0 < a ^ 2 + c ^ 2 := by linarith [ac_sq_pos γ]
  have hac_le : a ^ 2 + c ^ 2 ≤ (p ^ 2 + q ^ 2) / δ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hδ)]
    have hstep : (a ^ 2 + c ^ 2) ^ 2 * z.im ^ 2 ≤ (a ^ 2 + c ^ 2) * (p ^ 2 + q ^ 2) := by
      nlinarith [sq_nonneg (a * p + c * q)]
    have hstep2 : (a ^ 2 + c ^ 2) * z.im ^ 2 ≤ p ^ 2 + q ^ 2 := by nlinarith
    have hδy : δ ^ 2 ≤ z.im ^ 2 := by nlinarith
    nlinarith
  have hbd : b ^ 2 + d ^ 2 ≤ 4 * (p ^ 2 + q ^ 2) + 4 * R * (a ^ 2 + c ^ 2) := by
    have hb : b = p - a * z.re + c * z.im := by dsimp [p]; ring
    have hd : d = q - a * z.im - c * z.re := by dsimp [q]; ring
    have h1 : (p - (a * z.re - c * z.im)) ^ 2 + (q - (a * z.im + c * z.re)) ^ 2 ≤
        2 * (p ^ 2 + q ^ 2) + 2 * ((a * z.re - c * z.im) ^ 2 + (a * z.im + c * z.re) ^ 2) := by
      nlinarith [sq_nonneg (p + (a * z.re - c * z.im)),
                 sq_nonneg (q + (a * z.im + c * z.re))]
    have h2 : (a * z.re - c * z.im) ^ 2 + (a * z.im + c * z.re) ^ 2 =
        (a ^ 2 + c ^ 2) * (z.re ^ 2 + z.im ^ 2) := by ring
    have h3 : (a ^ 2 + c ^ 2) * (z.re ^ 2 + z.im ^ 2) ≤ (a ^ 2 + c ^ 2) * R := by nlinarith
    rw [hb, hd]
    nlinarith [sq_nonneg p, sq_nonneg q]
  have hRnn : 0 ≤ R := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  calc a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (a ^ 2 + c ^ 2) + (b ^ 2 + d ^ 2) := by ring
    _ ≤ 4 * (p ^ 2 + q ^ 2) + (1 + 4 * R) * (a ^ 2 + c ^ 2) := by linarith
    _ ≤ 4 * (p ^ 2 + q ^ 2) + (1 + 4 * R) * ((p ^ 2 + q ^ 2) / δ ^ 2) := by nlinarith
    _ = (4 + (1 + 4 * R) / δ ^ 2) * (p ^ 2 + q ^ 2) := by ring

private noncomputable def invSqSq (n : ℤ) : ℝ := ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ ^ 2

private lemma invSqSq_nonneg (n : ℤ) : 0 ≤ invSqSq n := by
  dsimp only [invSqSq]; positivity

private lemma summable_invSqSq : Summable invSqSq := by
  have hnat : Summable (fun n : ℕ => ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h2
    have hk : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [one_div, inv_pow]
    apply inv_anti₀ (by positivity)
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine hnat.congr (fun n => ?_); dsimp only [invSqSq]; simp
  · refine hnat.congr (fun n => ?_); dsimp only [invSqSq]; simp

private lemma summable_prod_mul_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → ℝ} {g : β → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  refine summable_of_sum_le (fun p => mul_nonneg (hf0 p.1) (hg0 p.2))
    (c := (∑' a, f a) * (∑' b, g b)) ?_
  intro s
  have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ p ∈ s, f p.1 * g p.2
      ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (hf0 p.1) (hg0 p.2))
    _ = (∑ a ∈ s.image Prod.fst, f a) * (∑ b ∈ s.image Prod.snd, g b) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (∑' a, f a) * (∑' b, g b) :=
        mul_le_mul (hf.sum_le_tsum _ (fun a _ => hf0 a))
          (hg.sum_le_tsum _ (fun b _ => hg0 b))
          (Finset.sum_nonneg (fun b _ => hg0 b)) (tsum_nonneg hf0)

private lemma summable_invSqSq_pair :
    Summable (fun p : ℤ × ℤ => invSqSq p.1 * invSqSq p.2) :=
  summable_prod_mul_nonneg summable_invSqSq summable_invSqSq invSqSq_nonneg invSqSq_nonneg

private lemma summable_invSqSq3 :
    Summable (fun t : (ℤ × ℤ) × ℤ => (invSqSq t.1.1 * invSqSq t.1.2) * invSqSq t.2) :=
  summable_prod_mul_nonneg summable_invSqSq_pair summable_invSqSq
    (fun p => mul_nonneg (invSqSq_nonneg p.1) (invSqSq_nonneg p.2)) invSqSq_nonneg

private lemma summable_invSqSq4 :
    Summable (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
      (invSqSq q.1.1 * invSqSq q.1.2) * (invSqSq q.2.1 * invSqSq q.2.2)) :=
  summable_prod_mul_nonneg summable_invSqSq_pair summable_invSqSq_pair
    (fun p => mul_nonneg (invSqSq_nonneg p.1) (invSqSq_nonneg p.2))
    (fun p => mul_nonneg (invSqSq_nonneg p.1) (invSqSq_nonneg p.2))

private lemma frob_term_le_real (a b c d : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hs : 1 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)⁻¹ ^ (6 * m) ≤
      256 * ((((1 + a ^ 2)⁻¹ ^ 2) * ((1 + b ^ 2)⁻¹ ^ 2)) *
             (((1 + c ^ 2)⁻¹ ^ 2) * ((1 + d ^ 2)⁻¹ ^ 2))) := by
  set s : ℝ := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
  set P : ℝ := (1 + a ^ 2) * (1 + b ^ 2) * ((1 + c ^ 2) * (1 + d ^ 2))
  have h1a : 1 + a ^ 2 ≤ 2 * s := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have h1b : 1 + b ^ 2 ≤ 2 * s := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
  have h1c : 1 + c ^ 2 ≤ 2 * s := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
  have h1d : 1 + d ^ 2 ≤ 2 * s := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have p1 : (1 + a ^ 2) * (1 + b ^ 2) ≤ 4 * s ^ 2 :=
    calc (1 + a ^ 2) * (1 + b ^ 2) ≤ (2 * s) * (2 * s) :=
          mul_le_mul h1a h1b (by positivity) (by positivity)
      _ = 4 * s ^ 2 := by ring
  have p2 : (1 + c ^ 2) * (1 + d ^ 2) ≤ 4 * s ^ 2 :=
    calc (1 + c ^ 2) * (1 + d ^ 2) ≤ (2 * s) * (2 * s) :=
          mul_le_mul h1c h1d (by positivity) (by positivity)
      _ = 4 * s ^ 2 := by ring
  have p4 : P ≤ 16 * s ^ 4 :=
    calc P ≤ (4 * s ^ 2) * (4 * s ^ 2) := mul_le_mul p1 p2 (by positivity) (by positivity)
      _ = 16 * s ^ 4 := by ring
  have p8 : P ^ 2 ≤ 256 * s ^ 8 :=
    calc P ^ 2 ≤ (16 * s ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) p4 2
      _ = 256 * s ^ 8 := by ring
  have hs8 : s ^ 8 ≤ s ^ (6 * m) := pow_le_pow_right₀ hs (by omega)
  have hbound : P ^ 2 ≤ 256 * s ^ (6 * m) :=
    le_trans p8 (mul_le_mul_of_nonneg_left hs8 (by norm_num))
  have hposP : 0 < P ^ 2 := by positivity
  have hposS : 0 < s ^ (6 * m) := by positivity
  have hfr : (((1 + a ^ 2)⁻¹ ^ 2) * ((1 + b ^ 2)⁻¹ ^ 2)) *
      (((1 + c ^ 2)⁻¹ ^ 2) * ((1 + d ^ 2)⁻¹ ^ 2)) = (P ^ 2)⁻¹ := by
    dsimp only [P]; simp only [inv_pow, ← mul_inv, ← mul_pow]
  rw [hfr, inv_pow, inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ hposS hposP, one_mul]
  exact hbound

private lemma summable_frob_pow (m : ℕ) (hm : 2 ≤ m) :
    Summable (fun γ : SL(2, ℤ) =>
      ((γ 0 0 : ℝ) ^ 2 + (γ 0 1 : ℝ) ^ 2 + (γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2)⁻¹ ^ (6 * m)) := by
  let emb : SL(2, ℤ) → (ℤ × ℤ) × (ℤ × ℤ) := fun γ => ((γ 0 0, γ 0 1), (γ 1 0, γ 1 1))
  have hemb : Function.Injective emb := by
    intro A B h
    simp only [emb, Prod.mk.injEq] at h
    exact sl_ext2 h.1.1 h.1.2 h.2.1 h.2.2
  have hmaj : Summable (fun γ : SL(2, ℤ) =>
      (256 : ℝ) * ((invSqSq (γ 0 0) * invSqSq (γ 0 1)) *
                   (invSqSq (γ 1 0) * invSqSq (γ 1 1)))) :=
    (summable_invSqSq4.comp_injective hemb).mul_left 256
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun γ => ?_) hmaj
  have hs : 1 ≤ (γ 0 0 : ℝ) ^ 2 + (γ 0 1 : ℝ) ^ 2 + (γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2 := by
    linarith [ac_sq_pos γ, sq_nonneg (γ 0 1 : ℝ), sq_nonneg (γ 1 1 : ℝ)]
  exact frob_term_le_real (γ 0 0 : ℝ) (γ 0 1 : ℝ) (γ 1 0 : ℝ) (γ 1 1 : ℝ) m hm hs

private lemma summable_denomIC_pow (m : ℕ) (hm : 2 ≤ m) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun γ : SL(2, ℤ) => ‖(denomIC γ z)⁻¹ ^ (12 * m)‖) := by
  let C : ℝ := 4 + (1 + 4 * (z.re ^ 2 + z.im ^ 2)) / z.im ^ 2
  have hC : 0 < C := by positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => ?_)
    ((summable_frob_pow m hm).mul_left (C ^ (6 * m)))
  have hfb := frob_sq_le_const_mul_denomIC γ hz le_rfl le_rfl
  rw [norm_pow, norm_inv]
  have h12 : (‖denomIC γ z‖⁻¹) ^ (12 * m) = ((‖denomIC γ z‖ ^ 2)⁻¹) ^ (6 * m) := by
    rw [inv_pow, inv_pow, ← pow_mul]; congr 1; ring
  rw [h12, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hdn : 0 < ‖denomIC γ z‖ ^ 2 := by linarith [norm_sq_denomIC_ge_four_im γ hz]
  have hfr_pos : 0 < (γ 0 0 : ℝ) ^ 2 + (γ 0 1 : ℝ) ^ 2 + (γ 1 0 : ℝ) ^ 2 + (γ 1 1 : ℝ) ^ 2 := by
    linarith [ac_sq_pos γ, sq_nonneg (γ 0 1 : ℝ), sq_nonneg (γ 1 1 : ℝ)]
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hdn hfr_pos]
  linarith [hfb]

private lemma uniform_term_le_real (a c u δ dn2 : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hac : 1 ≤ a ^ 2 + c ^ 2) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hdn_ge : (a ^ 2 + c ^ 2) * (1 + (δ + u) ^ 2) ≤ dn2) (hdn_ge1 : 1 ≤ dn2) :
    (dn2 ^ (6 * m))⁻¹ ≤
      (12 : ℝ) ^ (6 * m) * ((1 + a ^ 2)⁻¹ ^ 2 * (1 + c ^ 2)⁻¹ ^ 2 * (1 + u ^ 2)⁻¹ ^ 2) := by
  have hu3 : 1 + u ^ 2 ≤ 3 * (1 + (δ + u) ^ 2) := by nlinarith [sq_nonneg (2 * u + 3 * δ)]
  have hac2 : (1 + a ^ 2) * (1 + c ^ 2) ≤ 4 * (a ^ 2 + c ^ 2) ^ 2 := by
    have : 1 + a ^ 2 ≤ 2 * (a ^ 2 + c ^ 2) := by nlinarith [sq_nonneg c]
    have : 1 + c ^ 2 ≤ 2 * (a ^ 2 + c ^ 2) := by nlinarith [sq_nonneg a]
    nlinarith
  have hbase : (1 + a ^ 2) * (1 + c ^ 2) * (1 + u ^ 2) ≤
      12 * ((a ^ 2 + c ^ 2) ^ 2 * (1 + (δ + u) ^ 2)) := by
    have p1 := mul_le_mul hac2 hu3 (by positivity) (by positivity); linarith
  have hbase2 : (a ^ 2 + c ^ 2) ^ 2 * (1 + (δ + u) ^ 2) ≤ dn2 ^ 2 := by
    have hdn1 : a ^ 2 + c ^ 2 ≤ dn2 := by nlinarith [sq_nonneg (δ + u)]
    nlinarith
  have hsq : ((1 + a ^ 2) * (1 + c ^ 2) * (1 + u ^ 2)) ^ 2 ≤ 12 ^ 2 * dn2 ^ 4 :=
    calc ((1 + a ^ 2) * (1 + c ^ 2) * (1 + u ^ 2)) ^ 2
        ≤ (12 * dn2 ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 12 ^ 2 * dn2 ^ 4 := by ring
  have h12pow : (12 : ℝ) ^ 2 ≤ (12 : ℝ) ^ (6 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hdnpow : dn2 ^ 4 ≤ dn2 ^ (6 * m) := pow_le_pow_right₀ hdn_ge1 (by omega)
  have hcomb : ((1 + a ^ 2) * (1 + c ^ 2) * (1 + u ^ 2)) ^ 2 ≤ (12 : ℝ) ^ (6 * m) * dn2 ^ (6 * m) :=
    le_trans hsq (mul_le_mul h12pow hdnpow (by positivity) (by positivity))
  have hfe : (1 + a ^ 2)⁻¹ ^ 2 * (1 + c ^ 2)⁻¹ ^ 2 * (1 + u ^ 2)⁻¹ ^ 2 =
      (((1 + a ^ 2) * (1 + c ^ 2) * (1 + u ^ 2)) ^ 2)⁻¹ := by
    simp only [inv_pow, ← mul_inv, ← mul_pow]
  have hposD : 0 < dn2 ^ (6 * m) := by positivity
  have hposP : 0 < ((1 + a ^ 2) * (1 + c ^ 2) * (1 + u ^ 2)) ^ 2 := by positivity
  rw [hfe, inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hposD hposP]
  linarith

private lemma uniform_bound_at_im_ge_one (m : ℕ) (hm : 2 ≤ m) :
    ∃ M : ℝ, ∀ τ : ℍ, (1 : ℝ) ≤ τ.im →
      ∑' γ : SL(2, ℤ), ‖(denomI γ τ)⁻¹ ^ (12 * m)‖ ≤ M := by
  let maj : (ℤ × ℤ) × ℤ → ℝ :=
    fun t => (12 : ℝ) ^ (6 * m) * ((invSqSq t.1.1 * invSqSq t.1.2) * invSqSq t.2)
  have h3 : Summable maj := summable_invSqSq3.mul_left ((12 : ℝ) ^ (6 * m))
  refine ⟨∑' t : (ℤ × ℤ) × ℤ, maj t, fun τ hτ => ?_⟩
  let hasRep (v : ℤ × ℤ) : Prop := ∃ γ : SL(2, ℤ), γ 0 0 = v.1 ∧ γ 1 0 = v.2
  let rep (γ : SL(2, ℤ)) : SL(2, ℤ) :=
    (show hasRep (γ 0 0, γ 1 0) from ⟨γ, rfl, rfl⟩).choose
  have hrep_a (γ : SL(2, ℤ)) : (rep γ) 0 0 = γ 0 0 :=
    (show hasRep (γ 0 0, γ 1 0) from ⟨γ, rfl, rfl⟩).choose_spec.1
  have hrep_c (γ : SL(2, ℤ)) : (rep γ) 1 0 = γ 1 0 :=
    (show hasRep (γ 0 0, γ 1 0) from ⟨γ, rfl, rfl⟩).choose_spec.2
  have hrep_eq (γ₁ γ₂ : SL(2, ℤ)) (ha : γ₁ 0 0 = γ₂ 0 0) (hc : γ₁ 1 0 = γ₂ 1 0) :
      rep γ₁ = rep γ₂ := by
    dsimp only [rep]; congr 1; ext γ; rw [ha, hc]
  let tShift (γ : SL(2, ℤ)) : ℤ :=
    let γ₀ := rep γ
    γ₀ 1 1 * (γ 0 1 - γ₀ 0 1) - γ₀ 0 1 * (γ 1 1 - γ₀ 1 1)
  have ht_b (γ : SL(2, ℤ)) : γ 0 1 = (rep γ) 0 1 + tShift γ * γ 0 0 := by
    set γ₀ := rep γ
    have ha : γ₀ 0 0 = γ 0 0 := hrep_a γ
    have hc : γ₀ 1 0 = γ 1 0 := hrep_c γ
    have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.prop
    have hd0 : γ₀ 0 0 * γ₀ 1 1 - γ₀ 0 1 * γ₀ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ₀.prop
    rw [← ha, ← hc] at hd; rw [← ha]
    change γ 0 1 = γ₀ 0 1 + (γ₀ 1 1 * (γ 0 1 - γ₀ 0 1) - γ₀ 0 1 * (γ 1 1 - γ₀ 1 1)) * γ₀ 0 0
    linear_combination (γ 0 1 - γ₀ 0 1) * (-hd0) + γ₀ 0 1 * (hd - hd0)
  have ht_d (γ : SL(2, ℤ)) : γ 1 1 = (rep γ) 1 1 + tShift γ * γ 1 0 := by
    set γ₀ := rep γ
    have ha : γ₀ 0 0 = γ 0 0 := hrep_a γ
    have hc : γ₀ 1 0 = γ 1 0 := hrep_c γ
    have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.prop
    have hd0 : γ₀ 0 0 * γ₀ 1 1 - γ₀ 0 1 * γ₀ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ₀.prop
    rw [← ha, ← hc] at hd; rw [← hc]
    change γ 1 1 = γ₀ 1 1 + (γ₀ 1 1 * (γ 0 1 - γ₀ 0 1) - γ₀ 0 1 * (γ 1 1 - γ₀ 1 1)) * γ₀ 1 0
    linear_combination (γ 1 1 - γ₀ 1 1) * (-hd0) + γ₀ 1 1 * (hd - hd0)
  let s0 (γ : SL(2, ℤ)) : ℝ :=
    let γ₀ := rep γ
    let a : ℝ := γ 0 0; let c : ℝ := γ 1 0
    let p₀ : ℝ := a * (τ : ℂ).re + (γ₀ 0 1 : ℝ) - c * τ.im
    let q₀ : ℝ := a * τ.im + c * (τ : ℂ).re + (γ₀ 1 1 : ℝ)
    (a * p₀ + c * q₀) / (a ^ 2 + c ^ 2)
  let emb : SL(2, ℤ) → (ℤ × ℤ) × ℤ := fun γ => ((γ 0 0, γ 1 0), tShift γ + ⌊s0 γ⌋)
  have hemb : Function.Injective emb := by
    intro γ₁ γ₂ h
    simp only [emb, Prod.mk.injEq] at h
    rcases h with ⟨⟨ha, hc⟩, hu⟩
    have hr : rep γ₁ = rep γ₂ := hrep_eq γ₁ γ₂ ha hc
    have hs : s0 γ₁ = s0 γ₂ := by dsimp only [s0]; rw [ha, hc, hr]
    have ht : tShift γ₁ = tShift γ₂ := by rw [hs] at hu; omega
    exact sl_ext2 ha (by rw [ht_b γ₁, ht_b γ₂, hr, ht, ha]) hc
      (by rw [ht_d γ₁, ht_d γ₂, hr, ht, hc])
  have hle_pt (γ : SL(2, ℤ)) : ‖(denomI γ τ)⁻¹ ^ (12 * m)‖ ≤ maj (emb γ) := by
    set a : ℝ := (γ 0 0 : ℝ); set c : ℝ := (γ 1 0 : ℝ)
    set u : ℤ := tShift γ + ⌊s0 γ⌋
    set δ : ℝ := s0 γ - (⌊s0 γ⌋ : ℝ)
    have hδ0 : 0 ≤ δ := Int.fract_nonneg (s0 γ)
    have hδ1 : δ ≤ 1 := le_of_lt (Int.fract_lt_one (s0 γ))
    have hac : 1 ≤ a ^ 2 + c ^ 2 := ac_sq_pos γ
    set γ₀ := rep γ
    set p₀ : ℝ := a * (τ : ℂ).re + (γ₀ 0 1 : ℝ) - c * τ.im
    set q₀ : ℝ := a * τ.im + c * (τ : ℂ).re + (γ₀ 1 1 : ℝ)
    set p : ℝ := a * (τ : ℂ).re + (γ 0 1 : ℝ) - c * τ.im
    set q : ℝ := a * τ.im + c * (τ : ℂ).re + (γ 1 1 : ℝ)
    have hlin : a * p + c * q = (a ^ 2 + c ^ 2) * (δ + (u : ℝ)) := by
      have hbR : (γ 0 1 : ℝ) = (γ₀ 0 1 : ℝ) + (tShift γ : ℝ) * a := by
        change (γ 0 1 : ℝ) = ((rep γ) 0 1 : ℝ) + (tShift γ : ℝ) * (γ 0 0 : ℝ)
        exact_mod_cast ht_b γ
      have hdR : (γ 1 1 : ℝ) = (γ₀ 1 1 : ℝ) + (tShift γ : ℝ) * c := by
        change (γ 1 1 : ℝ) = ((rep γ) 1 1 : ℝ) + (tShift γ : ℝ) * (γ 1 0 : ℝ)
        exact_mod_cast ht_d γ
      have hs_mul : (a ^ 2 + c ^ 2) * s0 γ = a * p₀ + c * q₀ := mul_div_cancel₀ _ (by linarith)
      have huR : (u : ℝ) = (tShift γ : ℝ) + (⌊s0 γ⌋ : ℝ) := by push_cast [u]; ring
      dsimp only [p, q, δ]; rw [hbR, hdR, huR]; linear_combination -hs_mul
    have hl := lagrange_denomIC γ (τ : ℂ)
    have hdn_ge : (a ^ 2 + c ^ 2) * (1 + (δ + (u : ℝ)) ^ 2) ≤ ‖denomI γ τ‖ ^ 2 := by
      change _ ≤ ‖denomIC γ (τ : ℂ)‖ ^ 2; rw [norm_sq_denomIC]
      have h1 : (a ^ 2 + c ^ 2) ^ 2 * (1 + (δ + (u : ℝ)) ^ 2) ≤
          (a * p + c * q) ^ 2 + (1 + (a ^ 2 + c ^ 2) * τ.im) ^ 2 := by
        rw [hlin]
        have him1 : a ^ 2 + c ^ 2 ≤ 1 + (a ^ 2 + c ^ 2) * τ.im := by nlinarith
        have him2 : (a ^ 2 + c ^ 2) ^ 2 ≤ (1 + (a ^ 2 + c ^ 2) * τ.im) ^ 2 :=
          pow_le_pow_left₀ (by positivity) him1 2
        nlinarith [sq_nonneg ((a ^ 2 + c ^ 2) * (δ + (u : ℝ)))]
      have h2 : (a ^ 2 + c ^ 2) * (p ^ 2 + q ^ 2) =
          (a * p + c * q) ^ 2 + (1 + (a ^ 2 + c ^ 2) * τ.im) ^ 2 := hl
      have hmul_le : (a ^ 2 + c ^ 2) * ((a ^ 2 + c ^ 2) * (1 + (δ + (u : ℝ)) ^ 2)) ≤
          (a ^ 2 + c ^ 2) * (p ^ 2 + q ^ 2) := by linarith
      exact le_of_mul_le_mul_left hmul_le (by linarith)
    have hdn_ge1 : 1 ≤ ‖denomI γ τ‖ ^ 2 := by
      have h4 := norm_sq_denomIC_ge_four_im γ τ.2
      change 4 * τ.im ≤ ‖denomI γ τ‖ ^ 2 at h4
      linarith
    rw [norm_pow, norm_inv, show ‖denomI γ τ‖⁻¹ ^ (12 * m) = ((‖denomI γ τ‖ ^ 2) ^ (6 * m))⁻¹ by
      rw [inv_pow, ← pow_mul]; congr 1; ring]
    exact uniform_term_le_real a c (u : ℝ) δ (‖denomI γ τ‖ ^ 2) m hm hac hδ0 hδ1 hdn_ge hdn_ge1
  have hs_lhs : Summable (fun γ : SL(2, ℤ) => ‖(denomI γ τ)⁻¹ ^ (12 * m)‖) :=
    summable_denomIC_pow m hm τ.2
  calc ∑' γ : SL(2, ℤ), ‖(denomI γ τ)⁻¹ ^ (12 * m)‖
      ≤ ∑' γ : SL(2, ℤ), maj (emb γ) := Summable.tsum_le_tsum hle_pt hs_lhs (h3.comp_injective hemb)
    _ ≤ ∑' t : (ℤ × ℤ) × ℤ, maj t :=
        tsum_comp_le_tsum_of_inj h3 (fun t => mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (invSqSq_nonneg t.1.1) (invSqSq_nonneg t.1.2))
            (invSqSq_nonneg t.2))) hemb

private noncomputable def poincareF (Γ : Subgroup SL(2, ℤ)) (m : ℕ) (τ : ℍ) : ℂ :=
  ∑' γ : Γ, (denomI γ.1 τ)⁻¹ ^ (12 * m)

private noncomputable def poincareFC (Γ : Subgroup SL(2, ℤ)) (m : ℕ) (z : ℂ) : ℂ :=
  ∑' γ : Γ, (denomIC γ.1 z)⁻¹ ^ (12 * m)

private lemma poincareF_holo (Γ : Subgroup SL(2, ℤ)) (m : ℕ) (hm : 2 ≤ m) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (poincareF Γ m) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z₀ hz₀
  have hy₀ : 0 < z₀.im := hz₀
  let r : ℝ := z₀.im / 2
  have hr : 0 < r := half_pos hy₀
  let U : Set ℂ := Metric.ball z₀ r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hz₀U : z₀ ∈ U := Metric.mem_ball_self hr
  have hU_sub : U ⊆ upperHalfPlaneSet := by
    intro z hz
    have hdist : |z.im - z₀.im| < r := by
      calc |z.im - z₀.im| = |(z - z₀).im| := by simp
        _ ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
        _ < r := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
    change 0 < z.im
    have hreq : r = z₀.im / 2 := rfl
    linarith [(abs_lt.mp hdist).1, hreq]
  let R : ℝ := (|z₀.re| + r) ^ 2 + (z₀.im + r) ^ 2
  let C : ℝ := 4 + (1 + 4 * R) / r ^ 2
  have hC : 0 < C := by positivity
  let u (γ : Γ) : ℝ :=
    C ^ (6 * m) * ((γ.1 0 0 : ℝ) ^ 2 + (γ.1 0 1 : ℝ) ^ 2 +
      (γ.1 1 0 : ℝ) ^ 2 + (γ.1 1 1 : ℝ) ^ 2)⁻¹ ^ (6 * m)
  have hu : Summable u :=
    ((summable_frob_pow m hm).comp_injective Subtype.val_injective).mul_left (C ^ (6 * m))
  have hbound : ∀ (γ : Γ), ∀ z ∈ U, ‖(denomIC γ.1 z)⁻¹ ^ (12 * m)‖ ≤ u γ := by
    intro γ z hz
    have hdist : ‖z - z₀‖ < r := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
    have him : r ≤ z.im := by
      have : |z.im - z₀.im| ≤ ‖z - z₀‖ := by simpa using Complex.abs_im_le_norm (z - z₀)
      have hreq : r = z₀.im / 2 := rfl
      linarith [(abs_le.mp this).1, hreq]
    have him_hi : z.im ≤ z₀.im + r := by
      have : |z.im - z₀.im| ≤ ‖z - z₀‖ := by simpa using Complex.abs_im_le_norm (z - z₀)
      linarith [(abs_le.mp this).2]
    have hre_hi : |z.re| ≤ |z₀.re| + r := by
      have : |z.re - z₀.re| ≤ ‖z - z₀‖ := by simpa using Complex.abs_re_le_norm (z - z₀)
      linarith [abs_sub_abs_le_abs_sub z.re z₀.re]
    have hRle : z.re ^ 2 + z.im ^ 2 ≤ R := by
      dsimp [R]
      have h1 : z.re ^ 2 ≤ (|z₀.re| + r) ^ 2 := by
        rw [← sq_abs z.re]; nlinarith [abs_nonneg z.re, abs_nonneg z₀.re]
      have h2 : z.im ^ 2 ≤ (z₀.im + r) ^ 2 := by nlinarith
      linarith
    have hfb := frob_sq_le_const_mul_denomIC γ.1 hr him hRle
    rw [norm_pow, norm_inv]
    have h12 : ‖denomIC γ.1 z‖⁻¹ ^ (12 * m) = ((‖denomIC γ.1 z‖ ^ 2)⁻¹) ^ (6 * m) := by
      rw [inv_pow, inv_pow, ← pow_mul]; congr 1; ring
    dsimp [u]
    rw [h12, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hdn : 0 < ‖denomIC γ.1 z‖ ^ 2 := by
      linarith [norm_sq_denomIC_ge_four_im γ.1 (hU_sub hz)]
    have hfr_pos : 0 < (γ.1 0 0 : ℝ) ^ 2 + (γ.1 0 1 : ℝ) ^ 2 +
        (γ.1 1 0 : ℝ) ^ 2 + (γ.1 1 1 : ℝ) ^ 2 := by
      linarith [ac_sq_pos γ.1, sq_nonneg (γ.1 0 1 : ℝ), sq_nonneg (γ.1 1 1 : ℝ)]
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hdn hfr_pos]
    linarith [hfb]
  have hterm_diff (γ : Γ) : DifferentiableOn ℂ (fun z => (denomIC γ.1 z)⁻¹ ^ (12 * m)) U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    refine ((DifferentiableAt.inv ?_ (denomIC_ne_zero γ.1 (hU_sub hz))).pow (12 * m))
    exact ((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const _)
  have hdiffU : DifferentiableOn ℂ (poincareFC Γ m) U :=
    differentiableOn_tsum_of_summable_norm hu hterm_diff hU_open hbound
  have hda : DifferentiableAt ℂ (poincareFC Γ m) z₀ :=
    hdiffU.differentiableAt (hU_open.mem_nhds hz₀U)
  refine hda.differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U)] with z hz
    simp [Function.comp_apply, poincareF, poincareFC, denomI,
      UpperHalfPlane.ofComplex_apply_of_im_pos (hU_sub hz)]
  · simp [Function.comp_apply, poincareF, poincareFC, denomI,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz₀]

private lemma poincareF_mod (Γ : Subgroup SL(2, ℤ)) (m : ℕ) (σ : SL(2, ℤ)) (hσ : σ ∈ Γ) (τ : ℍ) :
    poincareF Γ m (σ • τ) = (UpperHalfPlane.denom σ τ) ^ (12 * m) * poincareF Γ m τ := by
  dsimp [poincareF]
  rw [← tsum_mul_left]
  let e : Γ ≃ Γ := Equiv.mulRight ⟨σ, hσ⟩
  rw [show (∑' γ : Γ, (UpperHalfPlane.denom σ τ) ^ (12 * m) * (denomI γ.1 τ)⁻¹ ^ (12 * m)) =
      ∑' γ : Γ, (UpperHalfPlane.denom σ τ) ^ (12 * m) * (denomI (e γ).1 τ)⁻¹ ^ (12 * m) from
        (e.tsum_eq _).symm]
  congr 1; ext γ
  have hc := denomIC_cocycle γ.1 σ τ
  have hd : UpperHalfPlane.denom σ τ ≠ 0 := UpperHalfPlane.denom_ne_zero σ τ
  have h1 : denomI γ.1 (σ • τ) ≠ 0 := denomIC_ne_zero γ.1 (σ • τ).2
  change (denomI γ.1 (σ • τ))⁻¹ ^ (12 * m) =
    (UpperHalfPlane.denom σ τ) ^ (12 * m) * (denomI (γ.1 * σ) τ)⁻¹ ^ (12 * m)
  rw [hc, mul_inv, mul_pow, inv_pow, inv_pow]
  have hd' : (UpperHalfPlane.denom σ τ) ^ (12 * m) ≠ 0 := pow_ne_zero _ hd
  have h1' : (denomI γ.1 (σ • τ)) ^ (12 * m) ≠ 0 := pow_ne_zero _ h1
  field_simp [hd', h1']

private noncomputable def sepFun (Γ : Subgroup SL(2, ℤ)) (m : ℕ) (τ : ℍ) : ℂ :=
  poincareF Γ m τ / (ModularForm.discriminant τ) ^ m

private lemma disc_mod (α : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.discriminant (α • τ) =
      (UpperHalfPlane.denom α τ) ^ 12 * ModularForm.discriminant τ := by
  have h := ModularForm.SL_slash_apply (f := (CuspForm.discriminant : ℍ → ℂ)) (k := 12) α τ
  have hinv := congrFun (CuspForm.discriminant.slash_action_eq'
    (SpecialLinearGroup.mapGL ℝ α) ⟨α, rfl⟩) τ
  have hdef : SlashAction.map (12 : ℤ) α (CuspForm.discriminant : ℍ → ℂ) τ =
      CuspForm.discriminant τ := hinv
  rw [hdef] at h
  replace h := h.symm
  change ModularForm.discriminant (α • τ) * (UpperHalfPlane.denom α τ) ^ (-12 : ℤ) =
    ModularForm.discriminant τ at h
  have hd : UpperHalfPlane.denom α τ ≠ 0 := UpperHalfPlane.denom_ne_zero α τ
  rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast] at h
  calc ModularForm.discriminant (α • τ)
      = (ModularForm.discriminant (α • τ) * ((UpperHalfPlane.denom α τ) ^ 12)⁻¹) *
          (UpperHalfPlane.denom α τ) ^ 12 := by field_simp [hd]
    _ = ModularForm.discriminant τ * (UpperHalfPlane.denom α τ) ^ 12 := by rw [h]
    _ = (UpperHalfPlane.denom α τ) ^ 12 * ModularForm.discriminant τ := mul_comm _ _

private lemma sepFun_mem_M0 (Γ : Subgroup SL(2, ℤ)) (m : ℕ) (hm : 2 ≤ m) :
    IsWeaklyHolomorphicModularFun Γ (sepFun Γ m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ τ
    dsimp only [sepFun]
    rw [poincareF_mod Γ m γ hγ τ, disc_mod γ τ, mul_pow, ← pow_mul]
    have hd : (UpperHalfPlane.denom γ τ) ^ (12 * m) ≠ 0 :=
      pow_ne_zero _ (UpperHalfPlane.denom_ne_zero γ τ)
    have hΔ : (ModularForm.discriminant τ) ^ m ≠ 0 :=
      pow_ne_zero _ (ModularForm.discriminant_ne_zero τ)
    field_simp [hd, hΔ]
  · rw [UpperHalfPlane.mdifferentiable_iff]
    have hF : DifferentiableOn ℂ (poincareF Γ m ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
      UpperHalfPlane.mdifferentiable_iff.mp (poincareF_holo Γ m hm)
    have hΔ : DifferentiableOn ℂ
        (ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
      UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
    intro z hz
    have h1 : DifferentiableWithinAt ℂ
        (fun w => (poincareF Γ m ∘ UpperHalfPlane.ofComplex) w /
          ((ModularForm.discriminant ∘ UpperHalfPlane.ofComplex) w) ^ m)
        upperHalfPlaneSet z :=
      (hF z hz).div ((hΔ z hz).pow m)
        (pow_ne_zero _ (ModularForm.discriminant_ne_zero (UpperHalfPlane.ofComplex z)))
    exact h1
  · intro α
    refine ⟨m, ?_⟩
    obtain ⟨M, hM⟩ := uniform_bound_at_im_ge_one m hm
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨max M 0, 1, fun τ hτ => ?_⟩
    have hΔ : (ModularForm.discriminant τ) ^ m ≠ 0 :=
      pow_ne_zero _ (ModularForm.discriminant_ne_zero τ)
    have hd : UpperHalfPlane.denom α τ ≠ 0 := UpperHalfPlane.denom_ne_zero α τ
    have heq : ModularForm.discriminant τ ^ m * sepFun Γ m (α • τ) =
        poincareF Γ m (α • τ) * (UpperHalfPlane.denom α τ)⁻¹ ^ (12 * m) := by
      dsimp only [sepFun]
      rw [disc_mod α τ, mul_pow, ← pow_mul, inv_pow]
      field_simp [hΔ, pow_ne_zero (12 * m) hd]
    rw [heq]
    have hsum_eq : poincareF Γ m (α • τ) * (UpperHalfPlane.denom α τ)⁻¹ ^ (12 * m) =
        ∑' γ : Γ, (denomI (γ.1 * α) τ)⁻¹ ^ (12 * m) := by
      dsimp only [poincareF]
      rw [← tsum_mul_right]
      congr 1; ext γ
      rw [denomIC_cocycle γ.1 α τ, mul_inv, mul_pow]
    rw [hsum_eq]
    have hs_all : Summable (fun σ : SL(2, ℤ) => ‖(denomI σ τ)⁻¹ ^ (12 * m)‖) :=
      summable_denomIC_pow m hm τ.2
    have hinj : Function.Injective (fun γ : Γ => γ.1 * α) :=
      fun x y h => Subtype.ext (mul_right_cancel h)
    have hs_sub : Summable (fun γ : Γ => ‖(denomI (γ.1 * α) τ)⁻¹ ^ (12 * m)‖) :=
      hs_all.comp_injective hinj
    calc ‖∑' γ : Γ, (denomI (γ.1 * α) τ)⁻¹ ^ (12 * m)‖
        ≤ ∑' γ : Γ, ‖(denomI (γ.1 * α) τ)⁻¹ ^ (12 * m)‖ := norm_tsum_le_tsum_norm hs_sub
      _ ≤ ∑' σ : SL(2, ℤ), ‖(denomI σ τ)⁻¹ ^ (12 * m)‖ :=
          tsum_comp_le_tsum_of_inj hs_all (fun _ => norm_nonneg _) hinj
      _ ≤ M := hM τ hτ
      _ ≤ max M 0 := le_max_left _ _

private lemma norm_sq_denomI_at_I (σ : SL(2, ℤ)) :
    ‖denomI σ UpperHalfPlane.I‖ ^ 2 =
      (σ 0 0 : ℝ) ^ 2 + (σ 0 1 : ℝ) ^ 2 + (σ 1 0 : ℝ) ^ 2 + (σ 1 1 : ℝ) ^ 2 + 2 := by
  change ‖denomIC σ Complex.I‖ ^ 2 = _
  rw [norm_sq_denomIC]
  have hdet : (σ 0 0 : ℝ) * (σ 1 1 : ℝ) - (σ 0 1 : ℝ) * (σ 1 0 : ℝ) = 1 := by
    exact_mod_cast (by rw [← Matrix.det_fin_two]; exact σ.prop :
      σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1)
  simp only [Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
  linarith [show ((σ 0 1 : ℝ) - (σ 1 0 : ℝ)) ^ 2 + ((σ 0 0 : ℝ) + (σ 1 1 : ℝ)) ^ 2 =
      (σ 0 0 : ℝ) ^ 2 + (σ 0 1 : ℝ) ^ 2 + (σ 1 0 : ℝ) ^ 2 + (σ 1 1 : ℝ) ^ 2 +
        2 * ((σ 0 0 : ℝ) * (σ 1 1 : ℝ) - (σ 0 1 : ℝ) * (σ 1 0 : ℝ)) by ring]

private lemma norm_sq_denomI_at_I_ge_five (σ : SL(2, ℤ))
    (h1 : σ ≠ 1) (hm1 : σ ≠ -1) (hS : σ ≠ Smat) (hmS : σ ≠ -Smat) :
    (5 : ℝ) ≤ ‖denomI σ UpperHalfPlane.I‖ ^ 2 := by
  rw [norm_sq_denomI_at_I]
  have hdet : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact σ.prop
  have hge3 : (3 : ℤ) ≤ σ 0 0 ^ 2 + σ 0 1 ^ 2 + σ 1 0 ^ 2 + σ 1 1 ^ 2 := by
    by_contra hlt
    have hlt' : σ 0 0 ^ 2 + σ 0 1 ^ 2 + σ 1 0 ^ 2 + σ 1 1 ^ 2 < 3 := by omega
    have h2 : σ 0 0 ^ 2 + σ 0 1 ^ 2 + σ 1 0 ^ 2 + σ 1 1 ^ 2 = 2 := by
      nlinarith [sq_nonneg (σ 0 0 - σ 1 1), sq_nonneg (σ 0 1 + σ 1 0)]
    have hsq0 : (σ 0 0 - σ 1 1) ^ 2 + (σ 0 1 + σ 1 0) ^ 2 = 0 := by nlinarith
    have he1 : σ 0 0 = σ 1 1 := by
      have : (σ 0 0 - σ 1 1) ^ 2 = 0 := by nlinarith [sq_nonneg (σ 0 1 + σ 1 0)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    have he2 : σ 0 1 = -σ 1 0 := by
      have : (σ 0 1 + σ 1 0) ^ 2 = 0 := by nlinarith [sq_nonneg (σ 0 0 - σ 1 1)]
      exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp this)
    have hsum1 : σ 1 1 ^ 2 + σ 1 0 ^ 2 = 1 := by rw [he1, he2] at hdet; linarith
    have hd : σ 1 1 = 0 ∨ σ 1 1 = 1 ∨ σ 1 1 = -1 := by
      have : -1 ≤ σ 1 1 ∧ σ 1 1 ≤ 1 :=
        ⟨by nlinarith [sq_nonneg (σ 1 0)], by nlinarith [sq_nonneg (σ 1 0)]⟩
      omega
    have hc : σ 1 0 = 0 ∨ σ 1 0 = 1 ∨ σ 1 0 = -1 := by
      have : -1 ≤ σ 1 0 ∧ σ 1 0 ≤ 1 :=
        ⟨by nlinarith [sq_nonneg (σ 1 1)], by nlinarith [sq_nonneg (σ 1 1)]⟩
      omega
    rcases hd with h11 | h11 | h11 <;> rcases hc with h10 | h10 | h10
    · rw [h11, h10] at hsum1; norm_num at hsum1
    · exact hS (sl_ext2 (by rw [he1, h11]; rfl) (by rw [he2, h10]; rfl) h10 h11)
    · exact hmS (sl_ext2 (by rw [he1, h11]; rfl) (by rw [he2, h10]; rfl) h10 h11)
    · exact h1 (sl_ext2 (by rw [he1, h11]; rfl) (by rw [he2, h10]; rfl) h10 h11)
    · rw [h11, h10] at hsum1; norm_num at hsum1
    · rw [h11, h10] at hsum1; norm_num at hsum1
    · exact hm1 (sl_ext2 (by rw [he1, h11]; rfl) (by rw [he2, h10]; rfl) h10 h11)
    · rw [h11, h10] at hsum1; norm_num at hsum1
    · rw [h11, h10] at hsum1; norm_num at hsum1
  have : (3 : ℝ) ≤ (σ 0 0 : ℝ) ^ 2 + (σ 0 1 : ℝ) ^ 2 + (σ 1 0 : ℝ) ^ 2 + (σ 1 1 : ℝ) ^ 2 := by
    exact_mod_cast hge3
  linarith

private def slTail : Set SL(2, ℤ) := {σ | σ ≠ 1 ∧ σ ≠ -1 ∧ σ ≠ Smat ∧ σ ≠ -Smat}

private lemma poincareF_I_split (Γ : Subgroup SL(2, ℤ)) (m : ℕ) (hm : 2 ≤ m) :
    poincareF Γ m UpperHalfPlane.I =
      (denomI 1 UpperHalfPlane.I)⁻¹ ^ (12 * m) +
        ∑' γ : {γ : Γ // γ ≠ 1}, (denomI γ.1.1 UpperHalfPlane.I)⁻¹ ^ (12 * m) := by
  let F : Γ → ℂ := fun γ => (denomI γ.1 UpperHalfPlane.I)⁻¹ ^ (12 * m)
  have hF : Summable F :=
    ((summable_denomIC_pow m hm UpperHalfPlane.I.2).comp_injective Subtype.val_injective).of_norm
  have hF_ne : Summable (fun γ : {γ : Γ // γ ≠ 1} => F γ.1) :=
    hF.comp_injective Subtype.val_injective
  let F1 : Γ → ℂ := fun γ => if γ = 1 then F 1 else 0
  let F2 : Γ → ℂ := fun γ => if γ = 1 then 0 else F γ
  have h1 : HasSum F1 (F 1) := hasSum_ite_eq (1 : Γ) (F 1)
  have h2 : HasSum F2 (∑' γ : {γ : Γ // γ ≠ 1}, F γ.1) := by
    have hsub : HasSum (fun γ : {γ : Γ // γ ≠ 1} => F2 γ.1) (∑' γ : {γ : Γ // γ ≠ 1}, F γ.1) :=
      hF_ne.hasSum.congr_fun (fun γ => by simp [F2, γ.2])
    refine (Function.Injective.hasSum_iff Subtype.val_injective (f := F2) ?_).mp hsub
    intro x hx
    have hx1 : x = 1 := by by_contra hne; exact hx ⟨⟨x, hne⟩, rfl⟩
    simp [F2, hx1]
  have hhas : HasSum F (F 1 + ∑' γ : {γ : Γ // γ ≠ 1}, F γ.1) :=
    (h1.add h2).congr_fun (fun γ => by by_cases hγ : γ = 1 <;> simp [F1, F2, hγ])
  exact hhas.tsum_eq

private lemma exists_m_tail_lt :
    ∃ m : ℕ, 2 ≤ m ∧
      ∑' σ : slTail, (4 : ℝ) ^ (6 * m) * ‖(denomI σ.1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖ < 1 / 2 := by
  let baseTerm (σ : slTail) : ℝ := (4 : ℝ) ^ 12 * ‖(denomI σ.1 UpperHalfPlane.I)⁻¹ ^ 24‖
  have hbase : Summable baseTerm :=
    ((summable_denomIC_pow 2 le_rfl UpperHalfPlane.I.2).comp_injective
      Subtype.val_injective).mul_left ((4 : ℝ) ^ 12)
  set S₀ : ℝ := ∑' σ : slTail, baseTerm σ
  have htend : Tendsto (fun k : ℕ => ((4 : ℝ) / 5) ^ (6 * k) * S₀) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => (((4 : ℝ) / 5) ^ 6) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have heq : (fun k : ℕ => ((4 : ℝ) / 5) ^ (6 * k) * S₀) =
        fun k => (((4 : ℝ) / 5) ^ 6) ^ k * S₀ := by ext k; rw [← pow_mul]
    rw [heq]; simpa using hpow.mul_const S₀
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  refine ⟨k + 2, by omega, ?_⟩
  let m : ℕ := k + 2
  have hpt (σ : slTail) :
      (4 : ℝ) ^ (6 * m) * ‖(denomI σ.1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖ ≤
        ((4 : ℝ) / 5) ^ (6 * k) * baseTerm σ := by
    have h5 := norm_sq_denomI_at_I_ge_five σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2
    rw [norm_pow, norm_inv]
    dsimp only [baseTerm]; rw [norm_pow, norm_inv]
    have ha : ‖denomI σ.1 UpperHalfPlane.I‖⁻¹ ^ (12 * m) =
        (‖denomI σ.1 UpperHalfPlane.I‖ ^ 2)⁻¹ ^ (6 * m) := by
      rw [inv_pow, inv_pow, ← pow_mul]; congr 1; ring
    have hb : ‖denomI σ.1 UpperHalfPlane.I‖⁻¹ ^ 24 =
        (‖denomI σ.1 UpperHalfPlane.I‖ ^ 2)⁻¹ ^ 12 := by
      rw [inv_pow, inv_pow, ← pow_mul]
    rw [ha, hb, show 6 * m = 6 * k + 12 by omega, pow_add, pow_add]
    have hrat : (4 : ℝ) ^ (6 * k) * (‖denomI σ.1 UpperHalfPlane.I‖ ^ 2)⁻¹ ^ (6 * k) ≤
        ((4 : ℝ) / 5) ^ (6 * k) := by
      rw [← mul_pow, div_eq_mul_inv]
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h5) (by norm_num)
    have hnn : 0 ≤ (4 : ℝ) ^ 12 * (‖denomI σ.1 UpperHalfPlane.I‖ ^ 2)⁻¹ ^ 12 := by positivity
    calc (4 : ℝ) ^ (6 * k) * 4 ^ 12 *
          ((‖denomI σ.1 UpperHalfPlane.I‖ ^ 2)⁻¹ ^ (6 * k) *
            (‖denomI σ.1 UpperHalfPlane.I‖ ^ 2)⁻¹ ^ 12)
        = ((4 : ℝ) ^ (6 * k) * (‖denomI σ.1 UpperHalfPlane.I‖ ^ 2)⁻¹ ^ (6 * k)) *
            (4 ^ 12 * (‖denomI σ.1 UpperHalfPlane.I‖ ^ 2)⁻¹ ^ 12) := by ring
      _ ≤ ((4 : ℝ) / 5) ^ (6 * k) *
            (4 ^ 12 * (‖denomI σ.1 UpperHalfPlane.I‖ ^ 2)⁻¹ ^ 12) :=
            mul_le_mul_of_nonneg_right hrat hnn
  have hsl : Summable (fun σ : slTail =>
      (4 : ℝ) ^ (6 * m) * ‖(denomI σ.1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖) :=
    ((summable_denomIC_pow m (by omega) UpperHalfPlane.I.2).comp_injective
      Subtype.val_injective).mul_left ((4 : ℝ) ^ (6 * m))
  calc ∑' σ : slTail, (4 : ℝ) ^ (6 * m) * ‖(denomI σ.1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖
      ≤ ∑' σ : slTail, ((4 : ℝ) / 5) ^ (6 * k) * baseTerm σ :=
        Summable.tsum_le_tsum hpt hsl (hbase.mul_left _)
    _ = ((4 : ℝ) / 5) ^ (6 * k) * S₀ := tsum_mul_left
    _ < 1 / 2 := hk

private lemma four_pow_mul_denomI_one (m : ℕ) :
    (4 : ℂ) ^ (6 * m) * (denomI 1 UpperHalfPlane.I)⁻¹ ^ (12 * m) = 1 := by
  have hd1 : denomI 1 UpperHalfPlane.I = 2 * Complex.I := by
    dsimp [denomI, denomIC]; simp; ring
  rw [hd1, inv_pow, ← div_eq_mul_inv, div_eq_one_iff_eq]
  · calc (4 : ℂ) ^ (6 * m) = ((2 * Complex.I) ^ 2 * (-1)) ^ (6 * m) := by
            congr 1; rw [mul_pow, Complex.I_sq]; norm_num
      _ = (2 * Complex.I) ^ (12 * m) * ((-1 : ℂ) ^ 2) ^ (3 * m) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring
      _ = (2 * Complex.I) ^ (12 * m) := by norm_num
  · exact pow_ne_zero _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)

private lemma norm_subsum_lt_tail {ι : Type*} (m : ℕ) (hm : 2 ≤ m)
    (htail : ∑' σ : slTail,
      (4 : ℝ) ^ (6 * m) * ‖(denomI σ.1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖ < 1 / 2)
    (e : ι → slTail) (he : Function.Injective e) :
    ‖(4 : ℂ) ^ (6 * m) * ∑' i : ι, (denomI (e i).1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖ < 1 / 2 := by
  rw [norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
  have hs_all := summable_denomIC_pow m hm UpperHalfPlane.I.2
  have hs_tail : Summable (fun σ : slTail =>
      (4 : ℝ) ^ (6 * m) * ‖(denomI σ.1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖) :=
    (hs_all.comp_injective Subtype.val_injective).mul_left ((4 : ℝ) ^ (6 * m))
  have hs_i : Summable (fun i : ι => ‖(denomI (e i).1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖) :=
    hs_all.comp_injective (Subtype.val_injective.comp he)
  calc (4 : ℝ) ^ (6 * m) * ‖∑' i : ι, (denomI (e i).1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖
      ≤ (4 : ℝ) ^ (6 * m) * ∑' i : ι, ‖(denomI (e i).1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs_i) (by positivity)
    _ = ∑' i : ι, (4 : ℝ) ^ (6 * m) * ‖(denomI (e i).1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖ :=
        tsum_mul_left.symm
    _ ≤ ∑' σ : slTail, (4 : ℝ) ^ (6 * m) * ‖(denomI σ.1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖ :=
        tsum_comp_le_tsum_of_inj hs_tail
          (fun _ => mul_nonneg (by positivity) (norm_nonneg _)) he
    _ < 1 / 2 := htail

private lemma exists_sepFun (Γ : Subgroup SL(2, ℤ))
    (hTF : IsTorsionFree Γ) (γ₁ : SL(2, ℤ))
    (hnot : ∀ γ ∈ Γ, γ * γ₁ ≠ 1 ∧ γ * γ₁ ≠ -1 ∧ γ * γ₁ ≠ Smat ∧ γ * γ₁ ≠ -Smat) :
    ∃ h : ℍ → ℂ, IsWeaklyHolomorphicModularFun Γ h ∧
      h UpperHalfPlane.I ≠ h (γ₁ • UpperHalfPlane.I) := by
  obtain ⟨m, hm, htail⟩ := exists_m_tail_lt
  refine ⟨sepFun Γ m, sepFun_mem_M0 Γ m hm, fun heq => ?_⟩
  have hneg1_not : (-1 : SL(2, ℤ)) ∉ Γ := by
    intro hm1
    have hfo : IsOfFinOrder (-1 : SL(2, ℤ)) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by simp⟩
    have h0 := congrArg (fun M : SL(2, ℤ) => M 0 0) (hTF (-1) hm1 hfo)
    norm_num at h0
  have hS_not : Smat ∉ Γ := fun h => Smat_ne_one (hTF Smat h Smat_isOfFinOrder)
  have hmS_not : -Smat ∉ Γ := fun h => neg_Smat_ne_one (hTF (-Smat) h neg_Smat_isOfFinOrder)
  let emb1 : {γ : Γ // γ ≠ 1} → slTail := fun γ =>
    ⟨γ.1.1, fun h => γ.2 (Subtype.ext h), fun h => hneg1_not (h ▸ γ.1.2),
      fun h => hS_not (h ▸ γ.1.2), fun h => hmS_not (h ▸ γ.1.2)⟩
  have hemb1 : Function.Injective emb1 :=
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : slTail => z.1) h))
  have hbig : 1 / 2 < ‖(4 : ℂ) ^ (6 * m) * poincareF Γ m UpperHalfPlane.I‖ := by
    rw [poincareF_I_split Γ m hm, mul_add, four_pow_mul_denomI_one m]
    have hrest : ‖(4 : ℂ) ^ (6 * m) *
        ∑' γ : {γ : Γ // γ ≠ 1}, (denomI (emb1 γ).1 UpperHalfPlane.I)⁻¹ ^ (12 * m)‖ < 1 / 2 :=
      norm_subsum_lt_tail m hm htail emb1 hemb1
    have htri := norm_sub_norm_le (1 : ℂ) (-((4 : ℂ) ^ (6 * m) *
      ∑' γ : {γ : Γ // γ ≠ 1}, (denomI γ.1.1 UpperHalfPlane.I)⁻¹ ^ (12 * m)))
    simp only [sub_neg_eq_add, norm_neg, norm_one] at htri
    linarith
  let emb2 : Γ → slTail := fun γ => ⟨γ.1 * γ₁, hnot γ.1 γ.2⟩
  have hemb2 : Function.Injective emb2 :=
    fun _ _ h => Subtype.ext (mul_right_cancel (congrArg (fun z : slTail => z.1) h))
  have hsum_eq : poincareF Γ m (γ₁ • UpperHalfPlane.I) *
      (UpperHalfPlane.denom γ₁ UpperHalfPlane.I)⁻¹ ^ (12 * m) =
      ∑' γ : Γ, (denomI (emb2 γ).1 UpperHalfPlane.I)⁻¹ ^ (12 * m) := by
    dsimp only [poincareF]
    rw [← tsum_mul_right]
    congr 1; ext γ
    change (denomI γ.1 (γ₁ • UpperHalfPlane.I))⁻¹ ^ (12 * m) *
        (UpperHalfPlane.denom γ₁ UpperHalfPlane.I)⁻¹ ^ (12 * m) =
      (denomI (γ.1 * γ₁) UpperHalfPlane.I)⁻¹ ^ (12 * m)
    rw [denomIC_cocycle γ.1 γ₁ UpperHalfPlane.I, mul_inv, mul_pow]
  have hsmall : ‖(4 : ℂ) ^ (6 * m) *
      (poincareF Γ m (γ₁ • UpperHalfPlane.I) *
        (UpperHalfPlane.denom γ₁ UpperHalfPlane.I)⁻¹ ^ (12 * m))‖ < 1 / 2 := by
    rw [hsum_eq]; exact norm_subsum_lt_tail m hm htail emb2 hemb2
  have hval_eq : poincareF Γ m UpperHalfPlane.I =
      poincareF Γ m (γ₁ • UpperHalfPlane.I) *
        (UpperHalfPlane.denom γ₁ UpperHalfPlane.I)⁻¹ ^ (12 * m) := by
    have hΔ : (ModularForm.discriminant UpperHalfPlane.I) ^ m ≠ 0 :=
      pow_ne_zero _ (ModularForm.discriminant_ne_zero _)
    have hd : (UpperHalfPlane.denom γ₁ UpperHalfPlane.I) ^ (12 * m) ≠ 0 :=
      pow_ne_zero _ (UpperHalfPlane.denom_ne_zero γ₁ UpperHalfPlane.I)
    have hmul := congrArg (fun x => x * (ModularForm.discriminant UpperHalfPlane.I) ^ m) heq
    dsimp only [sepFun] at hmul
    rw [disc_mod γ₁ UpperHalfPlane.I, mul_pow, ← pow_mul] at hmul; rw [inv_pow]
    field_simp [hΔ, hd] at hmul ⊢
    exact hmul
  rw [hval_eq] at hbig
  linarith

/-! ### Part 5: Disproof of both `Question1` and `Question2` -/

private lemma not_generated_of_torsionFree_cong
    (K : Subfield ℂ) (R : Subgroup SL(2, ℤ) → Set (ℍ → ℂ))
    (hR : ∀ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex → IsDescentModel Γ (R Γ))
    (Γ₂ : Subgroup SL(2, ℤ)) (hTF : IsTorsionFree Γ₂)
    (hcong : CongruenceSubgroup.IsCongruenceSubgroup Γ₂) :
    ¬ IsGeneratedOver K (R Gamma1Counter) (R Γ₂) (R (Gamma1Counter ⊓ Γ₂)) := by
  intro hgen
  have : Gamma1Counter.FiniteIndex := Gamma1Counter_finiteIndex
  have : Γ₂.FiniteIndex := hcong.finiteIndex
  have : (Gamma1Counter ⊓ Γ₂).FiniteIndex := inferInstance
  obtain ⟨γ₁, γ₂, hγ₁, hγ₂, hrel⟩ := exists_splitting_S hcong
  have hSI : Smat • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext; dsimp only [Smat]
    rw [UpperHalfPlane.modular_S_smul]; simp [Complex.inv_I]
  have hpt : γ₁ • UpperHalfPlane.I = γ₂ • UpperHalfPlane.I := by
    rw [hrel, mul_smul, hSI]
  have hnot : ∀ γ ∈ Gamma1Counter ⊓ Γ₂,
      γ * γ₁ ≠ 1 ∧ γ * γ₁ ≠ -1 ∧ γ * γ₁ ≠ Smat ∧ γ * γ₁ ≠ -Smat := by
    intro γ ⟨hγc1, hγc2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have h1 : γ₁ = γ⁻¹ := eq_inv_of_mul_eq_one_right h
      have hSmem : Smat ∈ Γ₂ := by
        have : Smat = γ₂⁻¹ * γ₁ := eq_inv_mul_of_mul_eq hrel.symm
        rw [this, h1]; exact Γ₂.mul_mem (Γ₂.inv_mem hγ₂) (Γ₂.inv_mem hγc2)
      exact Smat_ne_one (hTF Smat hSmem Smat_isOfFinOrder)
    · intro h
      have h1 : γ₁ = -γ⁻¹ := by
        calc γ₁ = γ⁻¹ * (γ * γ₁) := by simp [← mul_assoc]
          _ = γ⁻¹ * (-1) := by rw [h]
          _ = -γ⁻¹ := by simp
      have hmSmem : -Smat ∈ Γ₂ := by
        have : -Smat = γ₂⁻¹ * (-γ₁) := by
          have : Smat = γ₂⁻¹ * γ₁ := eq_inv_mul_of_mul_eq hrel.symm
          rw [this]; simp
        rw [this, h1]; simp; exact Γ₂.mul_mem (Γ₂.inv_mem hγ₂) (Γ₂.inv_mem hγc2)
      exact neg_Smat_ne_one (hTF (-Smat) hmSmem neg_Smat_isOfFinOrder)
    · intro h
      have : Smat ∈ Gamma1Counter := by rw [← h]; exact Gamma1Counter.mul_mem hγc1 hγ₁
      exact Smat_not_mem_Gamma1Counter this
    · intro h
      have : -Smat ∈ Gamma1Counter := by rw [← h]; exact Gamma1Counter.mul_mem hγc1 hγ₁
      exact neg_Smat_not_mem_Gamma1Counter this
  have hTF_inf : IsTorsionFree (Gamma1Counter ⊓ Γ₂) :=
    fun γ hγ hfo => hTF γ hγ.2 hfo
  obtain ⟨h, hhM0, hhne⟩ := exists_sepFun (Gamma1Counter ⊓ Γ₂) hTF_inf γ₁ hnot
  let eqSub : Submodule ℂ (ℍ → ℂ) :=
    { carrier := {f : ℍ → ℂ | f UpperHalfPlane.I = f (γ₁ • UpperHalfPlane.I)}
      add_mem' := fun {f g} hf hg => congrArg₂ (· + ·) hf hg
      zero_mem' := rfl
      smul_mem' := fun c {f} hf => congrArg (c • ·) hf }
  let eqRing : Subring (ℍ → ℂ) :=
    { carrier := {f : ℍ → ℂ | f UpperHalfPlane.I = f (γ₁ • UpperHalfPlane.I)}
      one_mem' := rfl
      mul_mem' := fun {f g} hf hg => congrArg₂ (· * ·) hf hg
      zero_mem' := rfl
      add_mem' := fun {f g} hf hg => congrArg₂ (· + ·) hf hg
      neg_mem' := fun {f} hf => congrArg Neg.neg hf }
  have hsub_ring : Subring.closure
      (Set.range (fun c : K => Function.const ℍ (c : ℂ)) ∪
        R Gamma1Counter ∪ R Γ₂) ≤ eqRing := by
    rw [Subring.closure_le]
    rintro g ((⟨c, rfl⟩ | hg1) | hg2)
    · rfl
    · exact (((hR Gamma1Counter inferInstance).1 g hg1).1 γ₁ hγ₁ UpperHalfPlane.I).symm
    · change g UpperHalfPlane.I = g (γ₁ • UpperHalfPlane.I)
      rw [hpt]
      exact (((hR Γ₂ inferInstance).1 g hg2).1 γ₂ hγ₂ UpperHalfPlane.I).symm
  have hR12 : R (Gamma1Counter ⊓ Γ₂) ⊆ eqSub := fun g hg => hsub_ring (hgen hg)
  have hh_mem : h ∈ eqSub := (Submodule.span_le.mpr hR12)
    ((hR (Gamma1Counter ⊓ Γ₂) inferInstance).2 h hhM0)
  exact hhne hh_mem

private lemma Gamma3_torsionFree : IsTorsionFree (CongruenceSubgroup.Gamma 3) := by
  intro γ hγ hfo
  by_contra hne
  rw [CongruenceSubgroup.Gamma_mem] at hγ
  rcases hγ with ⟨h00, h01, h10, h11⟩
  have : NeZero (3 : ℕ) := ⟨by norm_num⟩
  have hdvd (x : ℤ) (hx : (x : ZMod 3) = 0) : (3 : ℤ) ∣ x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx
  obtain ⟨a, ha⟩ := hdvd (γ 0 0 - 1) (by push_cast; rw [sub_eq_zero]; exact h00)
  obtain ⟨b, hb⟩ := hdvd (γ 0 1) h01
  obtain ⟨c, hc⟩ := hdvd (γ 1 0) h10
  obtain ⟨d, hd⟩ := hdvd (γ 1 1 - 1) (by push_cast; rw [sub_eq_zero]; exact h11)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.prop
  have htr_mod9 : a + d + 3 * (a * d - b * c) = 0 := by
    have h00' : γ 0 0 = 1 + 3 * a := by linarith
    have h11' : γ 1 1 = 1 + 3 * d := by linarith
    rw [h00', h11', hb, hc] at hdet; linarith
  set tr : ℤ := γ 0 0 + γ 1 1
  have htr9 : tr = 2 - 9 * (a * d - b * c) := by dsimp only [tr]; linarith
  have htr_bound : -2 ≤ tr ∧ tr ≤ 2 := by
    by_contra hbig
    have habs : 3 ≤ |tr| := by
      have : tr ≤ -3 ∨ 3 ≤ tr := by
        by_contra h
        exact hbig ⟨by by_contra h1; exact h (Or.inl (by omega)),
                    by by_contra h2; exact h (Or.inr (by omega))⟩
      rcases this with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    let seq : ℕ → ℤ := fun n => (γ ^ n) 0 0 + (γ ^ n) 1 1
    have hseq0 : seq 0 = 2 := by
      change (1 : SL(2, ℤ)) 0 0 + (1 : SL(2, ℤ)) 1 1 = 2; norm_num
    have hseq1 : seq 1 = tr := by
      change (γ ^ 1) 0 0 + (γ ^ 1) 1 1 = tr; rw [pow_one]
    have hch : γ.1 * γ.1 = tr • γ.1 - 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Fin.sum_univ_two, smul_eq_mul, tr]
      · change γ 0 0 * γ 0 0 + γ 0 1 * γ 1 0 = (γ 0 0 + γ 1 1) * γ 0 0 - 1
        linear_combination -hdet
      · change γ 0 0 * γ 0 1 + γ 0 1 * γ 1 1 = (γ 0 0 + γ 1 1) * γ 0 1 - 0; ring
      · change γ 1 0 * γ 0 0 + γ 1 1 * γ 1 0 = (γ 0 0 + γ 1 1) * γ 1 0 - 0; ring
      · change γ 1 0 * γ 0 1 + γ 1 1 * γ 1 1 = (γ 0 0 + γ 1 1) * γ 1 1 - 1
        linear_combination -hdet
    have hrec (n : ℕ) : seq (n + 2) = tr * seq (n + 1) - seq n := by
      have hpow : (γ ^ (n + 2)).1 = tr • (γ ^ (n + 1)).1 - (γ ^ n).1 := by
        calc (γ ^ (n + 2)).1 = (γ ^ n * γ * γ).1 := by rw [pow_succ, pow_succ]
          _ = (γ ^ n).1 * (γ.1 * γ.1) := by
              change ((γ ^ n).1 * γ.1) * γ.1 = _; rw [mul_assoc]
          _ = (γ ^ n).1 * (tr • γ.1 - 1) := by rw [hch]
          _ = tr • ((γ ^ n).1 * γ.1) - (γ ^ n).1 := by rw [mul_sub, mul_smul_comm, mul_one]
          _ = tr • (γ ^ (n + 1)).1 - (γ ^ n).1 := by rw [pow_succ]; rfl
      have e0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) hpow
      have e1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hpow
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e0 e1
      change (γ ^ (n + 2)).1 0 0 + (γ ^ (n + 2)).1 1 1 =
        tr * ((γ ^ (n + 1)).1 0 0 + (γ ^ (n + 1)).1 1 1) - ((γ ^ n).1 0 0 + (γ ^ n).1 1 1)
      linarith
    have hgrow : ∀ n : ℕ, |seq n| < |seq (n + 1)| := by
      intro n
      induction n with
      | zero => rw [hseq0, hseq1]; norm_num; linarith
      | succ k ih =>
        rw [hrec k]
        have h1 : 3 * |seq (k + 1)| ≤ |tr * seq (k + 1)| := by
          rw [abs_mul]; nlinarith [abs_nonneg (seq (k + 1))]
        have h2 : |tr * seq (k + 1)| - |seq k| ≤ |tr * seq (k + 1) - seq k| :=
          abs_sub_abs_le_abs_sub _ _
        have h3 : 0 ≤ |seq (k + 1)| := abs_nonneg _
        linarith
    obtain ⟨n, hn_pos, hn_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp hfo
    have hseq_gt : ∀ k : ℕ, 1 ≤ k → 2 < |seq k| := by
      intro k hk
      induction k with
      | zero => omega
      | succ j ih =>
        by_cases hj : j = 0
        · subst hj; rw [hseq1]; linarith
        · exact lt_trans (ih (by omega)) (hgrow j)
    have h2 : |seq n| = 2 := by
      have : seq n = 2 := by
        dsimp only [seq]; rw [hn_eq]
        change (1 : SL(2, ℤ)) 0 0 + (1 : SL(2, ℤ)) 1 1 = 2; norm_num
      rw [this]; norm_num
    linarith [hseq_gt n hn_pos]
  have htr2 : tr = 2 := by omega
  have htr2' : γ 0 0 + γ 1 1 = 2 := htr2
  have hnil : (γ.1 - 1) * (γ.1 - 1) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
        Fin.sum_univ_two]
    · change (γ 0 0 - 1) * (γ 0 0 - 1) + (γ 0 1 - 0) * (γ 1 0 - 0) = 0
      linear_combination γ 0 0 * htr2' - hdet
    · change (γ 0 0 - 1) * (γ 0 1 - 0) + (γ 0 1 - 0) * (γ 1 1 - 1) = 0
      linear_combination γ 0 1 * htr2'
    · change (γ 1 0 - 0) * (γ 0 0 - 1) + (γ 1 1 - 1) * (γ 1 0 - 0) = 0
      linear_combination γ 1 0 * htr2'
    · change (γ 1 0 - 0) * (γ 0 1 - 0) + (γ 1 1 - 1) * (γ 1 1 - 1) = 0
      linear_combination γ 1 1 * htr2' - hdet
  have hpow_form : ∀ n : ℕ, (γ ^ n).1 = 1 + (n : ℤ) • (γ.1 - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hm : (γ ^ (k + 1)).1 = (γ ^ k).1 * γ.1 := by rw [pow_succ]; rfl
      rw [hm, ih]
      calc (1 + (k : ℤ) • (γ.1 - 1)) * γ.1
          = (1 + (k : ℤ) • (γ.1 - 1)) * (1 + (γ.1 - 1)) := by congr 1; abel
        _ = 1 + (γ.1 - 1) + (k : ℤ) • (γ.1 - 1) + (k : ℤ) • ((γ.1 - 1) * (γ.1 - 1)) := by
            rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, smul_mul_assoc]; abel
        _ = 1 + ((k + 1 : ℕ) : ℤ) • (γ.1 - 1) := by
            rw [hnil, smul_zero, add_zero]; push_cast; rw [add_smul, one_smul]; abel
  obtain ⟨n, hn_pos, hn_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp hfo
  have hn_mat := hpow_form n
  have h1m : (γ ^ n).1 = 1 := by rw [hn_eq]; rfl
  rw [h1m] at hn_mat
  have hzero : (n : ℤ) • (γ.1 - 1) = 0 := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M - 1) hn_mat
    simpa using this.symm
  have hγ1 : γ = 1 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i j) hzero
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul] at hij
    rcases mul_eq_zero.mp hij with h | h
    · exact absurd h (by omega)
    · exact sub_eq_zero.mp h
  exact hne hγ1

private theorem disproof_aux : ¬ (Question1 ∨ Question2) := by
  rintro (⟨K, R, hR, hQ1⟩ | ⟨K, R, hR, hQ2⟩)
  · have : NeZero (3 : ℕ) := ⟨by norm_num⟩
    have hcong : CongruenceSubgroup.IsCongruenceSubgroup (CongruenceSubgroup.Gamma 3) :=
      CongruenceSubgroup.Gamma_is_cong_sub 3
    exact not_generated_of_torsionFree_cong K R hR (CongruenceSubgroup.Gamma 3)
      Gamma3_torsionFree hcong
      (hQ1 Gamma1Counter (CongruenceSubgroup.Gamma 3) Gamma1Counter_finiteIndex
        Gamma1Counter_not_congruence hcong.finiteIndex)
  · obtain ⟨Γ₂, hTF, hcong, hgen⟩ := hQ2 Gamma1Counter Gamma1Counter_finiteIndex
    exact not_generated_of_torsionFree_cong K R hR Γ₂ hTF hcong hgen

end Mo219629Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219629.main) :=
  Mo219629Disproof.disproof_aux
