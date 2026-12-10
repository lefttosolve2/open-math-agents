import OMAStatements.S_mo_400980
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Proof of the classification of fusion categories with a strict skeleton

Source: https://mathoverflow.net/questions/400980

1. Pentagon obstruction proving every unit-channel-preserving skeletal fusion datum is pointed,
   multiplicity-one, and arises from a finite group structure on the simple objects.
2. Exact classification of pointed skeletal fusion data `Vec_G^ω`: construction of `pointedData`
   realizing every normalized 3-cocycle `ω`, strictness for `ω = 1`, and gauge equivalence to a
   strict datum if and only if `ω` is a normalized 3-coboundary.
3. Abstract rigid preadditive monoidal category obstruction via `tensorLeftHomEquiv` and
   `tensorRightHomEquiv`.
4. Explicit literal strict skeletal rigid preadditive rank-1 model `SkelVec k` via matrix
   Kronecker products.
5. Central-idempotent obstruction ruling out any literal strict skeletal preadditive monoidal
   model admitting a rank-at-least-two regular object (including `Vec_G` for all `|G| ≥ 2`).
-/

namespace OMA.Proof400980

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits OMA.S_mo_400980

/-! ### Section 1: Pentagon proof that unit-channel-preserving F-matrices force pointedness -/

section PentagonPointed

lemma N_dual_self_eq_zero {k : Type*} [Field k] {I : Type*} [Fintype I] [DecidableEq I]
    {R : FusionRing I} (D : SkeletalFusionData k R) (hU : D.UnitChannelPreserving)
    (i n : I) (hn : n ≠ R.one) : R.N (R.dual i) i n = 0 := by
  by_contra hne
  have hpos : 0 < R.N (R.dual i) i n := Nat.pos_of_ne_zero hne
  have hα_pos : 0 < R.N (R.dual i) i R.one := by
    rw [R.N_one_out, R.dual_dual]; simp
  have hβ_pos : 0 < R.N R.one (R.dual i) (R.dual i) := by
    rw [R.N_one_left]; simp
  have hη_pos : 0 < R.N R.one n n := by
    rw [R.N_one_left]; simp
  let α : Fin (R.N (R.dual i) i R.one) := ⟨0, hα_pos⟩
  let β : Fin (R.N R.one (R.dual i) (R.dual i)) := ⟨0, hβ_pos⟩
  let γ : Fin (R.N (R.dual i) i n) := ⟨0, hpos⟩
  let η0 : Fin (R.N R.one n n) := ⟨0, hη_pos⟩
  have hcol : ∀ u : RightIdx R (R.dual i) i n n,
      D.F (R.dual i) i n n u ⟨R.one, α, η0⟩ = 0 := by
    rintro ⟨r, δ, ε⟩
    have hpent := D.pentagon (R.dual i) i (R.dual i) i n R.one (R.dual i) r n α β γ δ ε γ
    have hlhs : (∑ η : Fin (R.N R.one n n),
        D.F (R.dual i) i n n ⟨r, δ, ε⟩ ⟨R.one, α, η⟩ *
          D.F R.one (R.dual i) i n ⟨n, η, γ⟩ ⟨R.dual i, β, γ⟩) =
        D.F (R.dual i) i n n ⟨r, δ, ε⟩ ⟨R.one, α, η0⟩ := by
      have huniq : ∀ η : Fin (R.N R.one n n), η = η0 := by
        intro η
        have h1 : R.N R.one n n = 1 := by rw [R.N_one_left]; simp
        exact Fin.ext (by omega)
      rw [Finset.sum_eq_single η0 (fun η _ hne => absurd (huniq η) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [D.triangle_left]
      simp
    have hrhs : (∑ t : I, ∑ θ : Fin (R.N (R.dual i) t (R.dual i)),
        ∑ ι : Fin (R.N i (R.dual i) t), ∑ κ : Fin (R.N t i r),
          D.F i (R.dual i) i r ⟨n, ε, γ⟩ ⟨t, ι, κ⟩ *
            D.F (R.dual i) t i n ⟨r, δ, κ⟩ ⟨R.dual i, θ, γ⟩ *
            D.F (R.dual i) i (R.dual i) (R.dual i) ⟨t, θ, ι⟩ ⟨R.one, α, β⟩) = 0 := by
      refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun θ _ =>
        Finset.sum_eq_zero fun ι _ => Finset.sum_eq_zero fun κ _ => ?_
      by_cases ht : t = R.one
      · subst ht
        have hri : r = i := by
          by_contra hne_ri
          have h0 : R.N R.one i r = 0 := by rw [R.N_one_left, if_neg (Ne.symm hne_ri)]
          have hlt := κ.isLt
          omega
        subst hri
        have h1 : D.F r (R.dual r) r r ⟨n, ε, γ⟩ ⟨R.one, ι, κ⟩ = 0 :=
          hU r ⟨n, ε, γ⟩ ⟨R.one, ι, κ⟩ rfl hn
        rw [h1, zero_mul, zero_mul]
      · have h3 : D.F (R.dual i) i (R.dual i) (R.dual i) ⟨t, θ, ι⟩ ⟨R.one, α, β⟩ = 0 := by
          have hd := hU (R.dual i)
          rw [R.dual_dual] at hd
          exact hd ⟨t, θ, ι⟩ ⟨R.one, α, β⟩ rfl ht
        simp [h3]
    rw [hlhs, hrhs] at hpent
    exact hpent
  have h1 : (D.Finv (R.dual i) i n n * D.F (R.dual i) i n n)
      ⟨R.one, α, η0⟩ ⟨R.one, α, η0⟩ = 1 := by
    rw [D.Finv_mul_F]; simp
  have h0 : (D.Finv (R.dual i) i n n * D.F (R.dual i) i n n)
      ⟨R.one, α, η0⟩ ⟨R.one, α, η0⟩ = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun u _ => by rw [hcol u, mul_zero]
  exact one_ne_zero (h1.symm.trans h0)

lemma isPointed_of_unitChannelPreserving {k : Type*} [Field k]
    {I : Type*} [Fintype I] [DecidableEq I] {R : FusionRing I}
    (D : SkeletalFusionData k R) (hU : D.UnitChannelPreserving) : R.IsPointed := by
  have hdual : ∀ i l, R.N (R.dual i) i l = if l = R.one then 1 else 0 := by
    intro i l
    by_cases hl : l = R.one
    · subst hl; rw [R.N_one_out, R.dual_dual]; simp
    · rw [if_neg hl]; exact N_dual_self_eq_zero D hU i l hl
  intro i
  refine ⟨fun l => ?_, hdual i⟩
  have h := hdual (R.dual i) l
  rwa [R.dual_dual] at h

lemma pointed_sum_sq_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    {R : FusionRing I} (hP : R.IsPointed) (i j : I) :
    ∑ m : I, R.N i j m * R.N i j m = 1 := by
  calc
    ∑ m : I, R.N i j m * R.N i j m
        = ∑ m : I, R.N i j m * R.N m (R.dual j) i := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [R.frob_right i j m]
    _ = ∑ n : I, R.N i n i * R.N j (R.dual j) n := R.assoc i j (R.dual j) i
    _ = ∑ n : I, R.N i n i * (if n = R.one then 1 else 0) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [(hP j).1 n]
    _ = R.N i R.one i * 1 := by
          rw [Finset.sum_eq_single R.one]
          · simp
          · intro n _ hn; simp [hn]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = 1 := by rw [R.N_one_right]; simp

lemma pointed_exists_unique_mul {I : Type*} [Fintype I] [DecidableEq I]
    {R : FusionRing I} (hP : R.IsPointed) (i j : I) :
    ∃! m : I, R.N i j m = 1 ∧ ∀ l : I, l ≠ m → R.N i j l = 0 := by
  have hsum := pointed_sum_sq_eq_one hP i j
  have hex : ∃ m : I, R.N i j m ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ m : I, R.N i j m * R.N i j m = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [hall m]
    omega
  obtain ⟨m, hm⟩ := hex
  have hle : R.N i j m * R.N i j m ≤ 1 := by
    calc R.N i j m * R.N i j m ≤ ∑ x : I, R.N i j x * R.N i j x :=
          Finset.single_le_sum (f := fun x => R.N i j x * R.N i j x)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
      _ = 1 := hsum
  have hm1 : R.N i j m = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ R.N i j m := by omega
    have hge4 : 4 ≤ R.N i j m * R.N i j m := Nat.mul_le_mul hge2 hge2
    omega
  have hrest : ∀ l : I, l ≠ m → R.N i j l = 0 := by
    intro l hlm
    by_contra hl0
    have h2 : R.N i j m * R.N i j m + R.N i j l * R.N i j l ≤
        ∑ x : I, R.N i j x * R.N i j x := by
      have hsub : ({m, l} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
      calc R.N i j m * R.N i j m + R.N i j l * R.N i j l
          = ∑ x ∈ ({m, l} : Finset I), R.N i j x * R.N i j x := by
            rw [Finset.sum_pair (Ne.symm hlm)]
        _ ≤ ∑ x ∈ Finset.univ, R.N i j x * R.N i j x :=
            Finset.sum_le_sum_of_subset hsub
    have hlpos : 1 ≤ R.N i j l * R.N i j l :=
      Nat.mul_pos (Nat.pos_of_ne_zero hl0) (Nat.pos_of_ne_zero hl0)
    rw [hm1, hsum] at h2
    omega
  refine ⟨m, ⟨hm1, hrest⟩, ?_⟩
  rintro m' ⟨hm'1, _⟩
  by_contra hne
  have := hrest m' hne
  omega

theorem conjunct1 (k : Type) [Field k] (I : Type) [Fintype I] [DecidableEq I]
    (R : FusionRing I) (D : SkeletalFusionData k R) (hU : D.UnitChannelPreserving) :
    R.IsPointed ∧ R.IsMultiplicityOne ∧
      ∃ _ : Group I, (1 : I) = R.one ∧ (∀ i : I, i⁻¹ = R.dual i) ∧
        ∀ i j l : I, R.N i j l = if i * j = l then 1 else 0 := by
  have hP := isPointed_of_unitChannelPreserving D hU
  let mulI : I → I → I := fun i j => (pointed_exists_unique_mul hP i j).choose
  have hmul_spec : ∀ i j l : I, R.N i j l = if mulI i j = l then 1 else 0 := by
    intro i j l
    have hs := (pointed_exists_unique_mul hP i j).choose_spec.1
    by_cases h : mulI i j = l
    · subst h; rw [if_pos rfl]; exact hs.1
    · rw [if_neg h]; exact hs.2 l (Ne.symm h)
  have hM1 : R.IsMultiplicityOne := by
    intro i j l; rw [hmul_spec]; split_ifs <;> omega
  have hone_mul : ∀ j : I, mulI R.one j = j := by
    intro j
    have h1 := hmul_spec R.one j j
    rw [R.N_one_left, if_pos rfl] at h1
    by_contra hne
    rw [if_neg hne] at h1
    omega
  have hmul_one : ∀ i : I, mulI i R.one = i := by
    intro i
    have h1 := hmul_spec i R.one i
    rw [R.N_one_right, if_pos rfl] at h1
    by_contra hne
    rw [if_neg hne] at h1
    omega
  have hinv_mul : ∀ i : I, mulI (R.dual i) i = R.one := by
    intro i
    have h1 := hmul_spec (R.dual i) i R.one
    rw [(hP i).2 R.one, if_pos rfl] at h1
    by_contra hne
    rw [if_neg hne] at h1
    omega
  have hmul_assoc : ∀ a b c : I, mulI (mulI a b) c = mulI a (mulI b c) := by
    intro a b c
    have hassoc := R.assoc a b c (mulI a (mulI b c))
    have hlhs : ∑ m : I, R.N a b m * R.N m c (mulI a (mulI b c)) =
        if mulI (mulI a b) c = mulI a (mulI b c) then 1 else 0 := by
      rw [Finset.sum_eq_single (mulI a b)]
      · rw [hmul_spec a b (mulI a b), if_pos rfl, one_mul, hmul_spec]
      · intro m _ hm; rw [hmul_spec a b m, if_neg (Ne.symm hm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : ∑ n : I, R.N a n (mulI a (mulI b c)) * R.N b c n = 1 := by
      rw [Finset.sum_eq_single (mulI b c)]
      · rw [hmul_spec, if_pos rfl, hmul_spec, if_pos rfl, one_mul]
      · intro n _ hn; rw [hmul_spec b c n, if_neg (Ne.symm hn), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, hrhs] at hassoc
    by_contra hne
    rw [if_neg hne] at hassoc
    omega
  let grpI : Group I :=
    { mul := mulI
      mul_assoc := hmul_assoc
      one := R.one
      one_mul := hone_mul
      mul_one := hmul_one
      inv := R.dual
      inv_mul_cancel := hinv_mul }
  exact ⟨hP, hM1, ⟨grpI, rfl, fun _ => rfl, hmul_spec⟩⟩

end PentagonPointed

/-! ### Section 2: Pointed classification (`Vec_G^ω` and normalized 3-coboundaries) -/

section PointedClassification

variable {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G] [DecidableEq G]

lemma groupLeftIdx_eq {a b c d : G} (v : LeftIdx (groupFusionRing G) a b c d) :
    v.1 = a * b ∧ a * b * c = d ∧ v.2.1.val = 0 ∧ v.2.2.val = 0 := by
  rcases v with ⟨m, α, β⟩
  have hαlt := α.isLt
  have hβlt := β.isLt
  have h1 : a * b = m := by
    by_contra hne
    have : (groupFusionRing G).N a b m = 0 := if_neg hne
    omega
  have h2 : m * c = d := by
    by_contra hne
    have : (groupFusionRing G).N m c d = 0 := if_neg hne
    omega
  have hα : (groupFusionRing G).N a b m = 1 := if_pos h1
  have hβ : (groupFusionRing G).N m c d = 1 := if_pos h2
  have hα0 : α.val = 0 := by omega
  have hβ0 : β.val = 0 := by omega
  exact ⟨h1.symm, by rw [h1, h2], hα0, hβ0⟩

lemma groupRightIdx_eq {a b c d : G} (u : RightIdx (groupFusionRing G) a b c d) :
    u.1 = b * c ∧ a * (b * c) = d ∧ u.2.1.val = 0 ∧ u.2.2.val = 0 := by
  rcases u with ⟨n, γ, δ⟩
  have hγlt := γ.isLt
  have hδlt := δ.isLt
  have h2 : b * c = n := by
    by_contra hne
    have : (groupFusionRing G).N b c n = 0 := if_neg hne
    omega
  have h1 : a * n = d := by
    by_contra hne
    have : (groupFusionRing G).N a n d = 0 := if_neg hne
    omega
  have hγ : (groupFusionRing G).N a n d = 1 := if_pos h1
  have hδ : (groupFusionRing G).N b c n = 1 := if_pos h2
  have hγ0 : γ.val = 0 := by omega
  have hδ0 : δ.val = 0 := by omega
  exact ⟨h2.symm, by rw [h2, h1], hγ0, hδ0⟩

lemma groupLeftIdx_subsingleton (a b c d : G) :
    Subsingleton (LeftIdx (groupFusionRing G) a b c d) := by
  constructor
  intro v₁ v₂
  obtain ⟨h1m, _, h1a, h1b⟩ := groupLeftIdx_eq v₁
  obtain ⟨h2m, _, h2a, h2b⟩ := groupLeftIdx_eq v₂
  rcases v₁ with ⟨m₁, α₁, β₁⟩
  rcases v₂ with ⟨m₂, α₂, β₂⟩
  dsimp only at h1m h2m h1a h2a h1b h2b
  subst h1m; subst h2m
  congr 1
  exact Prod.ext (Fin.ext (h1a.trans h2a.symm)) (Fin.ext (h1b.trans h2b.symm))

lemma groupRightIdx_subsingleton (a b c d : G) :
    Subsingleton (RightIdx (groupFusionRing G) a b c d) := by
  constructor
  intro u₁ u₂
  obtain ⟨h1n, _, h1g, h1d⟩ := groupRightIdx_eq u₁
  obtain ⟨h2n, _, h2g, h2d⟩ := groupRightIdx_eq u₂
  rcases u₁ with ⟨n₁, γ₁, δ₁⟩
  rcases u₂ with ⟨n₂, γ₂, δ₂⟩
  dsimp only at h1n h2n h1g h2g h1d h2d
  subst h1n; subst h2n
  congr 1
  exact Prod.ext (Fin.ext (h1g.trans h2g.symm)) (Fin.ext (h1d.trans h2d.symm))

lemma groupN_pos_of_eq {a b c : G} (h : a * b = c) : 0 < (groupFusionRing G).N a b c := by
  change 0 < if a * b = c then 1 else 0
  rw [if_pos h]
  exact Nat.zero_lt_one

def mkGroupLeftIdx (a b c : G) : LeftIdx (groupFusionRing G) a b c (a * b * c) :=
  ⟨a * b, ⟨0, groupN_pos_of_eq rfl⟩, ⟨0, groupN_pos_of_eq rfl⟩⟩

def mkGroupRightIdx (a b c : G) : RightIdx (groupFusionRing G) a b c (a * b * c) :=
  ⟨b * c, ⟨0, groupN_pos_of_eq (mul_assoc a b c).symm⟩, ⟨0, groupN_pos_of_eq rfl⟩⟩

def pointedF (ω : G → G → G → kˣ) (a b c d : G) :
    Matrix (RightIdx (groupFusionRing G) a b c d) (LeftIdx (groupFusionRing G) a b c d) k :=
  Matrix.of fun _ _ => (ω a b c : k)

def pointedFinv (ω : G → G → G → kˣ) (a b c d : G) :
    Matrix (LeftIdx (groupFusionRing G) a b c d) (RightIdx (groupFusionRing G) a b c d) k :=
  Matrix.of fun _ _ => ((ω a b c)⁻¹ : k)

lemma pointedData_F_mul_Finv (ω : G → G → G → kˣ) (a b c d : G) :
    pointedF ω a b c d * pointedFinv ω a b c d = 1 := by
  ext u₁ u₂
  have hR := groupRightIdx_subsingleton (G := G) a b c d
  have hL := groupLeftIdx_subsingleton (G := G) a b c d
  have hu : u₁ = u₂ := hR.elim u₁ u₂
  subst hu
  obtain ⟨_, hd, _, _⟩ := groupRightIdx_eq u₁
  have hd' : a * b * c = d := by rw [mul_assoc, hd]
  subst hd'
  let v0 := mkGroupLeftIdx a b c
  rw [Matrix.mul_apply, Matrix.one_apply_eq]
  rw [Finset.sum_eq_single v0 (fun v _ hv => absurd (hL.elim v v0) hv)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [pointedF, pointedFinv, Matrix.of_apply]
  exact mul_inv_cancel₀ (Units.ne_zero (ω a b c))

lemma pointedData_Finv_mul_F (ω : G → G → G → kˣ) (a b c d : G) :
    pointedFinv ω a b c d * pointedF ω a b c d = 1 := by
  ext v₁ v₂
  have hR := groupRightIdx_subsingleton (G := G) a b c d
  have hL := groupLeftIdx_subsingleton (G := G) a b c d
  have hv : v₁ = v₂ := hL.elim v₁ v₂
  subst hv
  obtain ⟨_, hd, _, _⟩ := groupLeftIdx_eq v₁
  subst hd
  let u0 := mkGroupRightIdx a b c
  rw [Matrix.mul_apply, Matrix.one_apply_eq]
  rw [Finset.sum_eq_single u0 (fun u _ hu => absurd (hR.elim u u0) hu)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [pointedF, pointedFinv, Matrix.of_apply]
  exact inv_mul_cancel₀ (Units.ne_zero (ω a b c))

lemma pointedData_triangle_left (ω : G → G → G → kˣ) (hω : IsNormalizedThreeCocycle ω)
    (b c d : G) (u : RightIdx (groupFusionRing G) (groupFusionRing G).one b c d)
    (v : LeftIdx (groupFusionRing G) (groupFusionRing G).one b c d) :
    pointedF ω (groupFusionRing G).one b c d u v =
      if u.2.2.val = v.2.2.val then 1 else 0 := by
  obtain ⟨_, _, _, hu⟩ := groupRightIdx_eq u
  obtain ⟨_, _, _, hv⟩ := groupLeftIdx_eq v
  rw [hu, hv, if_pos rfl]
  change (ω 1 b c : k) = 1
  rw [hω.1 b c]; rfl

lemma pointedData_triangle_mid (ω : G → G → G → kˣ) (hω : IsNormalizedThreeCocycle ω)
    (a c d : G) (u : RightIdx (groupFusionRing G) a (groupFusionRing G).one c d)
    (v : LeftIdx (groupFusionRing G) a (groupFusionRing G).one c d) :
    pointedF ω a (groupFusionRing G).one c d u v =
      if u.2.1.val = v.2.2.val then 1 else 0 := by
  obtain ⟨_, _, hu, _⟩ := groupRightIdx_eq u
  obtain ⟨_, _, _, hv⟩ := groupLeftIdx_eq v
  rw [hu, hv, if_pos rfl]
  change (ω a 1 c : k) = 1
  rw [hω.2.1 a c]; rfl

lemma pointedData_triangle_right (ω : G → G → G → kˣ) (hω : IsNormalizedThreeCocycle ω)
    (a b d : G) (u : RightIdx (groupFusionRing G) a b (groupFusionRing G).one d)
    (v : LeftIdx (groupFusionRing G) a b (groupFusionRing G).one d) :
    pointedF ω a b (groupFusionRing G).one d u v =
      if u.2.1.val = v.2.1.val then 1 else 0 := by
  obtain ⟨_, _, hu, _⟩ := groupRightIdx_eq u
  obtain ⟨_, _, hv, _⟩ := groupLeftIdx_eq v
  rw [hu, hv, if_pos rfl]
  change (ω a b 1 : k) = 1
  rw [hω.2.2.1 a b]; rfl

lemma pointedData_pentagon (ω : G → G → G → kˣ) (hω : IsNormalizedThreeCocycle ω)
    (a b c d e p q r s : G)
    (α : Fin ((groupFusionRing G).N a b p)) (β : Fin ((groupFusionRing G).N p c q))
    (γ : Fin ((groupFusionRing G).N q d e)) (δ : Fin ((groupFusionRing G).N a r e))
    (ε : Fin ((groupFusionRing G).N b s r)) (ζ : Fin ((groupFusionRing G).N c d s)) :
    (∑ η : Fin ((groupFusionRing G).N p s e),
        pointedF ω a b s e ⟨r, (δ, ε)⟩ ⟨p, (α, η)⟩ *
        pointedF ω p c d e ⟨s, (η, ζ)⟩ ⟨q, (β, γ)⟩) =
    (∑ t : G, ∑ θ : Fin ((groupFusionRing G).N a t q),
      ∑ ι : Fin ((groupFusionRing G).N b c t), ∑ κ : Fin ((groupFusionRing G).N t d r),
        pointedF ω b c d r ⟨s, (ε, ζ)⟩ ⟨t, (ι, κ)⟩ *
        pointedF ω a t d e ⟨r, (δ, κ)⟩ ⟨q, (θ, γ)⟩ *
        pointedF ω a b c q ⟨t, (θ, ι)⟩ ⟨p, (α, β)⟩) := by
  have hp : p = a * b := (groupLeftIdx_eq ⟨p, α, β⟩).1
  have hq : q = a * b * c := (groupLeftIdx_eq ⟨p, α, β⟩).2.1.symm
  have he : e = a * b * c * d := by
    have h := (groupLeftIdx_eq ⟨q, β, γ⟩).2.1
    rw [← h, hp]
  have hs : s = c * d := (groupRightIdx_eq ⟨s, ε, ζ⟩).1
  have hr : r = b * (c * d) := (groupRightIdx_eq ⟨s, ε, ζ⟩).2.1.symm
  subst hp; subst hq; subst he; subst hs; subst hr
  have hη_eq : (groupFusionRing G).N (a * b) (c * d) (a * b * c * d) = 1 :=
    if_pos (by group)
  let η0 : Fin ((groupFusionRing G).N (a * b) (c * d) (a * b * c * d)) := ⟨0, by omega⟩
  have hlhs : (∑ _η : Fin ((groupFusionRing G).N (a * b) (c * d) (a * b * c * d)),
      (ω a b (c * d) : k) * (ω (a * b) c d : k)) =
      (ω a b (c * d) : k) * (ω (a * b) c d : k) := by
    rw [Finset.sum_eq_single η0 (fun η _ hne => absurd (Fin.ext (by have := η.isLt; omega)) hne)
      (fun h => absurd (Finset.mem_univ _) h)]
  have hθ_eq : (groupFusionRing G).N a (b * c) (a * b * c) = 1 := if_pos (by group)
  have hι_eq : (groupFusionRing G).N b c (b * c) = 1 := if_pos rfl
  have hκ_eq : (groupFusionRing G).N (b * c) d (b * (c * d)) = 1 := if_pos (by group)
  let θ0 : Fin ((groupFusionRing G).N a (b * c) (a * b * c)) := ⟨0, by omega⟩
  let ι0 : Fin ((groupFusionRing G).N b c (b * c)) := ⟨0, by omega⟩
  let κ0 : Fin ((groupFusionRing G).N (b * c) d (b * (c * d))) := ⟨0, by omega⟩
  have hrhs : (∑ t : G, ∑ _θ : Fin ((groupFusionRing G).N a t (a * b * c)),
      ∑ _ι : Fin ((groupFusionRing G).N b c t),
      ∑ _κ : Fin ((groupFusionRing G).N t d (b * (c * d))),
        (ω b c d : k) * (ω a t d : k) * (ω a b c : k)) =
      (ω b c d : k) * (ω a (b * c) d : k) * (ω a b c : k) := by
    rw [Finset.sum_eq_single (b * c)]
    · rw [Finset.sum_eq_single θ0 (fun θ _ hne => absurd (Fin.ext (by have := θ.isLt; omega)) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single ι0 (fun ι _ hne => absurd (Fin.ext (by have := ι.isLt; omega)) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single κ0 (fun κ _ hne => absurd (Fin.ext (by have := κ.isLt; omega)) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
    · intro t _ hne
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun ι _ => ?_
      have h0 : (groupFusionRing G).N b c t = 0 := if_neg (Ne.symm hne)
      have hlt := ι.isLt
      omega
    · intro h; exact absurd (Finset.mem_univ _) h
  change (∑ _η, (ω a b (c * d) : k) * (ω (a * b) c d : k)) =
    ∑ t, ∑ _θ, ∑ _ι, ∑ _κ, (ω b c d : k) * (ω a t d : k) * (ω a b c : k)
  rw [hlhs, hrhs]
  exact_mod_cast hω.2.2.2 a b c d

def pointedData (ω : G → G → G → kˣ) (hω : IsNormalizedThreeCocycle ω) :
    SkeletalFusionData k (groupFusionRing G) where
  F := pointedF ω
  Finv := pointedFinv ω
  F_mul_Finv := pointedData_F_mul_Finv ω
  Finv_mul_F := pointedData_Finv_mul_F ω
  triangle_left := pointedData_triangle_left ω hω
  triangle_mid := pointedData_triangle_mid ω hω
  triangle_right := pointedData_triangle_right ω hω
  pentagon := pointedData_pentagon ω hω

omit [Fintype G] [DecidableEq G] in
lemma trivialCocycle_isNormalized :
    IsNormalizedThreeCocycle (fun (_ _ _ : G) => (1 : kˣ)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => by simp⟩

lemma pointedData_trivial_isStrictF :
    (pointedData (k := k) (G := G) (fun _ _ _ => 1) trivialCocycle_isNormalized).IsStrictF := by
  refine ⟨fun i u _ _ hu => ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
  have h := (groupRightIdx_eq u).1
  change u.1 = i⁻¹ * i at h
  rw [inv_mul_cancel] at h
  exact absurd h hu

theorem conjunct2 (k : Type) [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (ω : G → G → G → kˣ) (hω : IsNormalizedThreeCocycle ω) :
    ∃ D : SkeletalFusionData k (groupFusionRing G),
      RealizesCocycle D ω ∧
      ((∃ D' : SkeletalFusionData k (groupFusionRing G), D'.IsStrictF ∧ D.GaugeEquiv D') ↔
        IsNormalizedThreeCoboundary ω) := by
  let D := pointedData (k := k) (G := G) ω hω
  refine ⟨D, fun _ _ _ _ _ => rfl, ?_⟩
  constructor
  · rintro ⟨D', hStrict, Gmat, Ginv, hGGi, hGiG, hG1L, hG1R, hgauge⟩
    have hN1 : ∀ g h : G, (groupFusionRing G).N g h (g * h) = 1 := fun g h => if_pos rfl
    let z : ∀ g h : G, Fin ((groupFusionRing G).N g h (g * h)) :=
      fun g h => ⟨0, by rw [hN1]; omega⟩
    have hGeq : ∀ {a b m₁ m₂ : G} (hm : m₁ = m₂)
        (x : Fin ((groupFusionRing G).N a b m₁)) (y : Fin ((groupFusionRing G).N a b m₂)),
        Gmat a b m₁ x x = Gmat a b m₂ y y := by
      intro a b m₁ m₂ hm x y
      subst hm
      have hN : (groupFusionRing G).N a b m₁ ≤ 1 := by
        change (if a * b = m₁ then 1 else 0) ≤ 1; split_ifs <;> omega
      have hxy : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
      rw [hxy]
    let γ : G → G → kˣ := fun g h =>
      { val := Gmat g h (g * h) (z g h) (z g h)
        inv := Ginv g h (g * h) (z g h) (z g h)
        val_inv := by
          have hmul := congrFun (congrFun (hGGi g h (g * h)) (z g h)) (z g h)
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
          rw [Finset.sum_eq_single (z g h)
            (fun i _ hi => absurd (Fin.ext (by have := hN1 g h; have := i.isLt; omega)) hi)
            (fun h0 => absurd (Finset.mem_univ _) h0)] at hmul
          exact hmul
        inv_val := by
          have hmul := congrFun (congrFun (hGiG g h (g * h)) (z g h)) (z g h)
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
          rw [Finset.sum_eq_single (z g h)
            (fun i _ hi => absurd (Fin.ext (by have := hN1 g h; have := i.isLt; omega)) hi)
            (fun h0 => absurd (Finset.mem_univ _) h0)] at hmul
          exact hmul }
    refine ⟨γ, fun g => Units.ext ?_, fun g => Units.ext ?_, fun g h l => Units.ext ?_⟩
    · change Gmat 1 g (1 * g) (z 1 g) (z 1 g) = 1
      have h1 := hG1L g
      change Gmat 1 g g = 1 at h1
      let zg : Fin ((groupFusionRing G).N 1 g g) :=
        ⟨0, by change 0 < if (1 : G) * g = g then 1 else 0; simp⟩
      rw [hGeq (one_mul g) (z 1 g) zg, h1]
      exact Matrix.one_apply_eq zg
    · change Gmat g 1 (g * 1) (z g 1) (z g 1) = 1
      have h1 := hG1R g
      change Gmat g 1 g = 1 at h1
      let zg : Fin ((groupFusionRing G).N g 1 g) :=
        ⟨0, by change 0 < if g * (1 : G) = g then 1 else 0; simp⟩
      rw [hGeq (mul_one g) (z g 1) zg, h1]
      exact Matrix.one_apply_eq zg
    · have hR := groupRightIdx_subsingleton (G := G) g h l (g * h * l)
      have hL := groupLeftIdx_subsingleton (G := G) g h l (g * h * l)
      let u0 := mkGroupRightIdx g h l
      let v0 := mkGroupLeftIdx g h l
      have hD' : D'.F g h l (g * h * l) u0 v0 = 1 :=
        hStrict.2 g h l (g * h * l) u0 v0
          (fun u' => hR.elim u' u0) (fun v' => hL.elim v' v0)
      have hge := hgauge g h l (g * h * l) u0 v0
      have hN_a : (groupFusionRing G).N g u0.1 (g * h * l) = 1 :=
        if_pos (mul_assoc g h l).symm
      have hN_b : (groupFusionRing G).N h l u0.1 = 1 := if_pos rfl
      have hN_c : (groupFusionRing G).N g h v0.1 = 1 := if_pos rfl
      have hN_d : (groupFusionRing G).N v0.1 l (g * h * l) = 1 := if_pos rfl
      rw [Finset.sum_eq_single u0.2.1
          (fun x _ hx => absurd (Fin.ext (by have := x.isLt; have := u0.2.1.isLt; omega)) hx)
          (fun h0 => absurd (Finset.mem_univ _) h0)] at hge
      rw [Finset.sum_eq_single u0.2.2
          (fun x _ hx => absurd (Fin.ext (by have := x.isLt; have := u0.2.2.isLt; omega)) hx)
          (fun h0 => absurd (Finset.mem_univ _) h0)] at hge
      rw [Finset.sum_eq_single v0.2.1
          (fun x _ hx => absurd (Fin.ext (by have := x.isLt; have := v0.2.1.isLt; omega)) hx)
          (fun h0 => absurd (Finset.mem_univ _) h0)] at hge
      rw [Finset.sum_eq_single v0.2.2
          (fun x _ hx => absurd (Fin.ext (by have := x.isLt; have := v0.2.2.isLt; omega)) hx)
          (fun h0 => absurd (Finset.mem_univ _) h0)] at hge
      rw [hD', one_mul] at hge
      have hG1 : Gmat g u0.1 (g * h * l) u0.2.1 u0.2.1 = (γ g (h * l) : k) :=
        hGeq (mul_assoc g h l) _ _
      have hG2 : Gmat h l u0.1 u0.2.2 u0.2.2 = (γ h l : k) := hGeq rfl _ _
      have hG3 : Gmat g h v0.1 v0.2.1 v0.2.1 = (γ g h : k) := hGeq rfl _ _
      have hG4 : Gmat v0.1 l (g * h * l) v0.2.2 v0.2.2 = (γ (g * h) l : k) := hGeq rfl _ _
      have hF1 : D.F g h l (g * h * l) ⟨u0.1, (u0.2.1, u0.2.2)⟩ v0 = (ω g h l : k) := rfl
      rw [hG1, hG2, hG3, hG4, hF1] at hge
      have hinv1 : (γ g (h * l) : k)⁻¹ * (γ g (h * l) : k) = 1 :=
        inv_mul_cancel₀ (Units.ne_zero _)
      have hinv2 : (γ h l : k)⁻¹ * (γ h l : k) = 1 :=
        inv_mul_cancel₀ (Units.ne_zero _)
      push_cast
      calc (ω g h l : k)
          = 1 * (ω g h l : k) := (one_mul _).symm
        _ = ((γ h l : k)⁻¹ * (1 * (γ h l : k))) * (ω g h l : k) := by
              rw [one_mul (γ h l : k), hinv2]
        _ = ((γ h l : k)⁻¹ * (((γ g (h * l) : k)⁻¹ * (γ g (h * l) : k)) * (γ h l : k))) *
              (ω g h l : k) := by rw [hinv1]
        _ = (γ g (h * l) : k)⁻¹ * (γ h l : k)⁻¹ *
              ((γ g (h * l) : k) * (γ h l : k) * (ω g h l : k)) := by ring
        _ = (γ g (h * l) : k)⁻¹ * (γ h l : k)⁻¹ * ((γ g h : k) * (γ (g * h) l : k)) := by
            rw [hge]
        _ = (γ g h : k) * (γ (g * h) l : k) * (γ g (h * l) : k)⁻¹ * (γ h l : k)⁻¹ := by
            ring
  · rintro ⟨γ, hγ1L, hγ1R, hcob⟩
    let D' := pointedData (k := k) (G := G) (fun _ _ _ => 1) trivialCocycle_isNormalized
    refine ⟨D', pointedData_trivial_isStrictF, ?_⟩
    let Gmat : ∀ i j m : G,
        Matrix (Fin ((groupFusionRing G).N i j m)) (Fin ((groupFusionRing G).N i j m)) k :=
      fun i j _ => (γ i j : k) • (1 : Matrix _ _ k)
    let Ginv : ∀ i j m : G,
        Matrix (Fin ((groupFusionRing G).N i j m)) (Fin ((groupFusionRing G).N i j m)) k :=
      fun i j _ => ((γ i j)⁻¹ : k) • (1 : Matrix _ _ k)
    refine ⟨Gmat, Ginv, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j m
      simp [Gmat, Ginv, smul_smul]
    · intro i j m
      simp [Gmat, Ginv, smul_smul]
    · intro j; change (γ 1 j : k) • (1 : Matrix _ _ k) = 1; simp [hγ1L j]
    · intro i; change (γ i 1 : k) • (1 : Matrix _ _ k) = 1; simp [hγ1R i]
    · intro a b c d u v
      obtain ⟨hu1, _, hu21, hu22⟩ := groupRightIdx_eq u
      obtain ⟨hv1, _, hv21, hv22⟩ := groupLeftIdx_eq v
      have hN1 : (groupFusionRing G).N a u.1 d = 1 := by
        have := (groupRightIdx_eq u).2.1; rw [hu1]; exact if_pos this
      have hN2 : (groupFusionRing G).N b c u.1 = 1 := by rw [hu1]; exact if_pos rfl
      have hN3 : (groupFusionRing G).N a b v.1 = 1 := by rw [hv1]; exact if_pos rfl
      have hN4 : (groupFusionRing G).N v.1 c d = 1 := by
        have := (groupLeftIdx_eq v).2.1; rw [hv1]; exact if_pos this
      rw [Finset.sum_eq_single u.2.1
          (fun x _ hx => absurd (Fin.ext (by have := x.isLt; omega)) hx)
          (fun h0 => absurd (Finset.mem_univ _) h0)]
      rw [Finset.sum_eq_single u.2.2
          (fun x _ hx => absurd (Fin.ext (by have := x.isLt; omega)) hx)
          (fun h0 => absurd (Finset.mem_univ _) h0)]
      rw [Finset.sum_eq_single v.2.1
          (fun x _ hx => absurd (Fin.ext (by have := x.isLt; omega)) hx)
          (fun h0 => absurd (Finset.mem_univ _) h0)]
      rw [Finset.sum_eq_single v.2.2
          (fun x _ hx => absurd (Fin.ext (by have := x.isLt; omega)) hx)
          (fun h0 => absurd (Finset.mem_univ _) h0)]
      simp only [Gmat, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        D, D', pointedData, pointedF, Matrix.of_apply, hu1, hv1]
      have hmul : (γ a (b * c) : k) * (γ b c : k) * (ω a b c : k) =
          (γ a b : k) * (γ (a * b) c : k) := by
        have hc := congrArg (fun x : kˣ => (x : k)) (hcob a b c)
        push_cast at hc
        rw [hc]
        have h1 : (γ a (b * c) : k) * (γ a (b * c) : k)⁻¹ = 1 :=
          mul_inv_cancel₀ (Units.ne_zero _)
        have h2 : (γ b c : k) * (γ b c : k)⁻¹ = 1 :=
          mul_inv_cancel₀ (Units.ne_zero _)
        calc (γ a (b * c) : k) * (γ b c : k) *
              ((γ a b : k) * (γ (a * b) c : k) * (γ a (b * c) : k)⁻¹ * (γ b c : k)⁻¹)
            = (γ a b : k) * (γ (a * b) c : k) *
                ((γ a (b * c) : k) * (γ a (b * c) : k)⁻¹) *
                ((γ b c : k) * (γ b c : k)⁻¹) := by ring
          _ = (γ a b : k) * (γ (a * b) c : k) := by rw [h1, h2, mul_one, mul_one]
      simpa [one_mul] using hmul

end PointedClassification

/-! ### Section 3: Abstract rigid monoidal category obstruction -/

theorem conjunct3 (C : Type) [Category.{0} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (X Y W W' : C) [ExactPairing X Y] :
    (∀ (ι : 𝟙_ C ⟶ Y ⊗ X) (p : Y ⊗ X ⟶ W) (ιW : W ⟶ Y ⊗ X) (u : 𝟙_ C ⊗ X ⟶ X ⊗ 𝟙_ C),
      ι ≫ p = 0 → ιW ≫ p = 𝟙 W →
      (η_ X Y ▷ X) ≫ (α_ X Y X).hom = u ≫ (X ◁ ι) →
      IsZero W) ∧
    (∀ (pW' : X ⊗ Y ⟶ W') (ιW' : W' ⟶ X ⊗ Y),
      ιW' ≫ pW' = 𝟙 W' →
      (ιW' ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) = 0 →
      IsZero W') := by
  constructor
  · intro ι p ιW u hιp hιWp hfac
    have hmate : (tensorLeftHomEquiv X X Y W) p = (tensorLeftHomEquiv X X Y W) 0 := by
      change (λ_ X).inv ≫ (η_ X Y ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ p) =
        (λ_ X).inv ≫ (η_ X Y ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ (0 : Y ⊗ X ⟶ W))
      rw [← Category.assoc (η_ X Y ▷ X) (α_ X Y X).hom (X ◁ p), hfac, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, hιp, MonoidalPreadditive.whiskerLeft_zero,
        Limits.comp_zero, Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero,
        Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]
    have hp0 : p = 0 := (tensorLeftHomEquiv X X Y W).injective hmate
    have hid0 : 𝟙 W = 0 := by rw [← hιWp, hp0, Limits.comp_zero]
    exact (Limits.IsZero.iff_id_eq_zero W).mpr hid0
  · intro pW' ιW' hιWp hzero
    have hmate : (tensorRightHomEquiv W' X Y X).symm ιW' =
        (tensorRightHomEquiv W' X Y X).symm 0 := by
      change (ιW' ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) ≫ (ρ_ X).hom =
        ((0 : W' ⟶ X ⊗ Y) ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) ≫ (ρ_ X).hom
      rw [← Category.assoc (α_ X Y X).hom, ← Category.assoc (ιW' ▷ X), hzero,
        Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
    have hι0 : ιW' = 0 := (tensorRightHomEquiv W' X Y X).symm.injective hmate
    have hid0 : 𝟙 W' = 0 := by rw [← hιWp, hι0, Limits.zero_comp]
    exact (Limits.IsZero.iff_id_eq_zero W').mpr hid0

/-! ### Section 4: Explicit literal strict skeletal rank-1 model `SkelVec k` -/

section SkelVecModel

structure SkelVec (k : Type) where
  dim : ℕ

lemma skelVec_ext {k : Type} {m n : SkelVec k} (h : m.dim = n.dim) : m = n := by
  cases m; cases n; congr

instance instCategorySkelVec (k : Type) [Field k] : Category.{0} (SkelVec k) where
  Hom m n := Matrix (Fin m.dim) (Fin n.dim) k
  id _m := 1
  comp f g := f * g
  id_comp f := Matrix.one_mul f
  comp_id f := Matrix.mul_one f
  assoc f g h := Matrix.mul_assoc f g h

instance instPreadditiveSkelVec (k : Type) [Field k] : Preadditive (SkelVec k) where
  homGroup m n := inferInstanceAs (AddCommGroup (Matrix (Fin m.dim) (Fin n.dim) k))
  add_comp _ _ _ f f' g := Matrix.add_mul f f' g
  comp_add _ _ _ f g g' := Matrix.mul_add f g g'

lemma skelVec_skeletal (k : Type) [Field k] : Skeletal (SkelVec k) := by
  intro m n ⟨e⟩
  let H : Matrix (Fin m.dim) (Fin n.dim) k := e.hom
  let K : Matrix (Fin n.dim) (Fin m.dim) k := e.inv
  have h1 : H * K = (1 : Matrix (Fin m.dim) (Fin m.dim) k) := e.hom_inv_id
  have h2 : K * H = (1 : Matrix (Fin n.dim) (Fin n.dim) k) := e.inv_hom_id
  let leq : (Fin n.dim → k) ≃ₗ[k] (Fin m.dim → k) :=
    { toFun := H.mulVec
      map_add' := H.mulVec_add
      map_smul' := H.mulVec_smul
      invFun := K.mulVec
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, h2]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, h1] }
  have hfr := LinearEquiv.finrank_eq leq
  simp only [Module.finrank_fin_fun] at hfr
  exact skelVec_ext hfr.symm

def skelTensorHom {k : Type} [Field k] {m₁ m₂ n₁ n₂ : SkelVec k}
    (f : m₁ ⟶ m₂) (g : n₁ ⟶ n₂) : (⟨m₁.dim * n₁.dim⟩ : SkelVec k) ⟶ ⟨m₂.dim * n₂.dim⟩ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker f g)

lemma skelTensorHom_apply {k : Type} [Field k] {m₁ m₂ n₁ n₂ : SkelVec k}
    (f : m₁ ⟶ m₂) (g : n₁ ⟶ n₂) (r : Fin (m₁.dim * n₁.dim)) (c : Fin (m₂.dim * n₂.dim)) :
    skelTensorHom f g r c =
      f (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1 *
        g (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := rfl

lemma skelTensorHom_id {k : Type} [Field k] (m n : SkelVec k) :
    skelTensorHom (𝟙 m) (𝟙 n) = 𝟙 (⟨m.dim * n.dim⟩ : SkelVec k) := by
  funext r c
  rw [skelTensorHom_apply]
  change (1 : Matrix _ _ k) _ _ * (1 : Matrix _ _ k) _ _ = (1 : Matrix _ _ k) r c
  simp only [Matrix.one_apply]
  by_cases h : r = c
  · subst h; simp
  · rw [if_neg h]
    have hne : finProdFinEquiv.symm r ≠ finProdFinEquiv.symm c :=
      fun he => h (finProdFinEquiv.symm.injective he)
    by_cases h1 : (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm c).1
    · have h2 : (finProdFinEquiv.symm r).2 ≠ (finProdFinEquiv.symm c).2 :=
        fun h2 => hne (Prod.ext h1 h2)
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma skelTensorHom_comp {k : Type} [Field k] {m₁ m₂ m₃ n₁ n₂ n₃ : SkelVec k}
    (f₁ : m₁ ⟶ m₂) (f₂ : m₂ ⟶ m₃) (g₁ : n₁ ⟶ n₂) (g₂ : n₂ ⟶ n₃) :
    skelTensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) = skelTensorHom f₁ g₁ ≫ skelTensorHom f₂ g₂ := by
  let F₁ : Matrix (Fin m₁.dim) (Fin m₂.dim) k := f₁
  let F₂ : Matrix (Fin m₂.dim) (Fin m₃.dim) k := f₂
  let G₁ : Matrix (Fin n₁.dim) (Fin n₂.dim) k := g₁
  let G₂ : Matrix (Fin n₂.dim) (Fin n₃.dim) k := g₂
  change Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker (F₁ * F₂) (G₁ * G₂)) =
    Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker F₁ G₁) *
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker F₂ G₂)
  have hre : Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker F₁ G₁) *
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker F₂ G₂) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kronecker F₁ G₁ * Matrix.kronecker F₂ G₂) := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact finProdFinEquiv.symm.sum_comp
      (fun x => Matrix.kronecker F₁ G₁ (finProdFinEquiv.symm r) x *
        Matrix.kronecker F₂ G₂ x (finProdFinEquiv.symm c))
  rw [hre]
  exact congrArg (Matrix.reindex finProdFinEquiv finProdFinEquiv)
    (Matrix.mul_kronecker_mul F₁ F₂ G₁ G₂)

lemma skelVec_eqToHom_mul {k : Type} [Field k] {a b c : SkelVec k} (h : a = b)
    (M : b ⟶ c) (i : Fin a.dim) (j : Fin c.dim) :
    (eqToHom h ≫ M) i j = M (i.cast (congrArg SkelVec.dim h)) j := by
  subst h; simp

lemma skelVec_mul_eqToHom {k : Type} [Field k] {a b c : SkelVec k} (h : b = c)
    (M : a ⟶ b) (i : Fin a.dim) (j : Fin c.dim) :
    (M ≫ eqToHom h) i j = M i (j.cast (congrArg SkelVec.dim h).symm) := by
  subst h; simp

lemma nat_div_mod_assoc (x n p : ℕ) : (x / p) % n = (x % (n * p)) / p := by
  by_cases hp : p = 0
  · subst hp; simp
  · by_cases hn : n = 0
    · subst hn; simp
    · have h1 : x = (n * p) * (x / (n * p)) + x % (n * p) := (Nat.div_add_mod x (n * p)).symm
      have h1' : x = p * (n * (x / (n * p))) + x % (n * p) := by
        rw [← mul_assoc, mul_comm p n]; exact h1
      have h2 : x / p = n * (x / (n * p)) + (x % (n * p)) / p := by
        conv_lhs => rw [h1']
        rw [Nat.mul_add_div (Nat.pos_of_ne_zero hp)]
      have hlt : (x % (n * p)) / p < n := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hp)]
        exact Nat.mod_lt x (Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hp))
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma finProdFinEquiv_symm_assoc {m n p : ℕ} (x : Fin ((m * n) * p)) :
    let y : Fin (m * (n * p)) := x.cast (Nat.mul_assoc m n p)
    ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1.val = (finProdFinEquiv.symm y).1.val) ∧
    ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2.val =
      (finProdFinEquiv.symm (finProdFinEquiv.symm y).2).1.val) ∧
    ((finProdFinEquiv.symm x).2.val =
      (finProdFinEquiv.symm (finProdFinEquiv.symm y).2).2.val) := by
  refine ⟨?_, ?_, ?_⟩
  · change (x.val / p) / n = x.val / (n * p)
    rw [Nat.div_div_eq_div_mul, mul_comm p n]
  · change (x.val / p) % n = (x.val % (n * p)) / p
    exact nat_div_mod_assoc x.val n p
  · change x.val % p = (x.val % (n * p)) % p
    exact (Nat.mod_mod_of_dvd x.val (dvd_mul_left p n)).symm

lemma skelTensorHom_def_eq {k : Type} [Field k] {m₁ m₂ n₁ n₂ : SkelVec k}
    (f : m₁ ⟶ m₂) (g : n₁ ⟶ n₂) :
    skelTensorHom f g = skelTensorHom f (𝟙 n₁) ≫ skelTensorHom (𝟙 m₂) g := by
  rw [← skelTensorHom_comp, Category.comp_id, Category.id_comp]

lemma skelVec_associator_naturality {k : Type} [Field k]
    {m₁ n₁ p₁ m₂ n₂ p₂ : SkelVec k} (f : m₁ ⟶ m₂) (g : n₁ ⟶ n₂) (h : p₁ ⟶ p₂) :
    skelTensorHom (skelTensorHom f g) h ≫
        (eqToIso (skelVec_ext (Nat.mul_assoc m₂.dim n₂.dim p₂.dim))).hom =
      (eqToIso (skelVec_ext (Nat.mul_assoc m₁.dim n₁.dim p₁.dim))).hom ≫
        skelTensorHom f (skelTensorHom g h) := by
  simp only [eqToIso.hom]
  funext r c
  rw [skelVec_mul_eqToHom, skelVec_eqToHom_mul]
  simp only [skelTensorHom_apply]
  have hr := finProdFinEquiv_symm_assoc r
  have hr1 : (finProdFinEquiv.symm (finProdFinEquiv.symm r).1).1 =
      (finProdFinEquiv.symm (r.cast (Nat.mul_assoc m₁.dim n₁.dim p₁.dim))).1 := Fin.ext hr.1
  have hr2 : (finProdFinEquiv.symm (finProdFinEquiv.symm r).1).2 =
      (finProdFinEquiv.symm (finProdFinEquiv.symm
        (r.cast (Nat.mul_assoc m₁.dim n₁.dim p₁.dim))).2).1 := Fin.ext hr.2.1
  have hr3 : (finProdFinEquiv.symm r).2 =
      (finProdFinEquiv.symm (finProdFinEquiv.symm
        (r.cast (Nat.mul_assoc m₁.dim n₁.dim p₁.dim))).2).2 := Fin.ext hr.2.2
  have hc1 : (finProdFinEquiv.symm (finProdFinEquiv.symm
        (c.cast (Nat.mul_assoc m₂.dim n₂.dim p₂.dim).symm)).1).1 =
      (finProdFinEquiv.symm c).1 := by
    have hcc := finProdFinEquiv_symm_assoc (c.cast (Nat.mul_assoc m₂.dim n₂.dim p₂.dim).symm)
    exact Fin.ext (by simpa using hcc.1)
  have hc2 : (finProdFinEquiv.symm (finProdFinEquiv.symm
        (c.cast (Nat.mul_assoc m₂.dim n₂.dim p₂.dim).symm)).1).2 =
      (finProdFinEquiv.symm (finProdFinEquiv.symm c).2).1 := by
    have hcc := finProdFinEquiv_symm_assoc (c.cast (Nat.mul_assoc m₂.dim n₂.dim p₂.dim).symm)
    exact Fin.ext (by simpa using hcc.2.1)
  have hc3 : (finProdFinEquiv.symm (c.cast (Nat.mul_assoc m₂.dim n₂.dim p₂.dim).symm)).2 =
      (finProdFinEquiv.symm (finProdFinEquiv.symm c).2).2 := by
    apply Fin.ext
    change c.val % p₂.dim = (c.val % (n₂.dim * p₂.dim)) % p₂.dim
    exact (Nat.mod_mod_of_dvd c.val (dvd_mul_left p₂.dim n₂.dim)).symm
  rw [hr1, hr2, hr3, hc1, hc2, hc3, mul_assoc]

lemma skelVec_leftUnitor_naturality {k : Type} [Field k] {m₁ m₂ : SkelVec k} (f : m₁ ⟶ m₂) :
    skelTensorHom (𝟙 (⟨1⟩ : SkelVec k)) f ≫ (eqToIso (skelVec_ext (Nat.one_mul m₂.dim))).hom =
      (eqToIso (skelVec_ext (Nat.one_mul m₁.dim))).hom ≫ f := by
  simp only [eqToIso.hom]
  funext r c
  rw [skelVec_mul_eqToHom, skelVec_eqToHom_mul, skelTensorHom_apply]
  change (1 : Matrix (Fin 1) (Fin 1) k) _ _ * f _ _ = f _ _
  have h1 : (finProdFinEquiv.symm r).1 = 0 := Subsingleton.elim _ _
  have h2 : (finProdFinEquiv.symm (c.cast (Nat.one_mul m₂.dim).symm)).1 = 0 :=
    Subsingleton.elim _ _
  have hr : (finProdFinEquiv.symm r).2 = r.cast (Nat.one_mul m₁.dim) := by
    apply Fin.ext
    change r.val % m₁.dim = r.val
    exact Nat.mod_eq_of_lt (by have := r.isLt; dsimp only at this; omega)
  have hc : (finProdFinEquiv.symm (c.cast (Nat.one_mul m₂.dim).symm)).2 = c := by
    apply Fin.ext
    change c.val % m₂.dim = c.val
    exact Nat.mod_eq_of_lt c.isLt
  rw [h1, h2, hr, hc, Matrix.one_apply_eq, one_mul]

lemma skelVec_rightUnitor_naturality {k : Type} [Field k] {m₁ m₂ : SkelVec k} (f : m₁ ⟶ m₂) :
    skelTensorHom f (𝟙 (⟨1⟩ : SkelVec k)) ≫ (eqToIso (skelVec_ext (Nat.mul_one m₂.dim))).hom =
      (eqToIso (skelVec_ext (Nat.mul_one m₁.dim))).hom ≫ f := by
  simp only [eqToIso.hom]
  funext r c
  rw [skelVec_mul_eqToHom, skelVec_eqToHom_mul, skelTensorHom_apply]
  change f _ _ * (1 : Matrix (Fin 1) (Fin 1) k) _ _ = f _ _
  have h1 : (finProdFinEquiv.symm r).2 = 0 := Subsingleton.elim _ _
  have h2 : (finProdFinEquiv.symm (c.cast (Nat.mul_one m₂.dim).symm)).2 = 0 :=
    Subsingleton.elim _ _
  have hr : (finProdFinEquiv.symm r).1 = r.cast (Nat.mul_one m₁.dim) := by
    apply Fin.ext
    change r.val / 1 = r.val
    exact Nat.div_one r.val
  have hc : (finProdFinEquiv.symm (c.cast (Nat.mul_one m₂.dim).symm)).1 = c := by
    apply Fin.ext
    change c.val / 1 = c.val
    exact Nat.div_one c.val
  rw [h1, h2, hr, hc, Matrix.one_apply_eq, mul_one]

lemma skelTensorHom_id_eqToHom {k : Type} [Field k] (a : SkelVec k) {b c : SkelVec k}
    (h : b = c) :
    skelTensorHom (𝟙 a) (eqToHom h) = eqToHom (skelVec_ext (by cases h; rfl)) := by
  subst h; exact skelTensorHom_id a b

lemma skelTensorHom_eqToHom_id {k : Type} [Field k] {a b : SkelVec k} (h : a = b)
    (c : SkelVec k) :
    skelTensorHom (eqToHom h) (𝟙 c) = eqToHom (skelVec_ext (by cases h; rfl)) := by
  subst h; exact skelTensorHom_id a c

lemma skelVec_pentagon {k : Type} [Field k] (w x y z : SkelVec k) :
    skelTensorHom (eqToIso (skelVec_ext (Nat.mul_assoc w.dim x.dim y.dim))).hom (𝟙 z) ≫
      (eqToIso (skelVec_ext (Nat.mul_assoc w.dim (x.dim * y.dim) z.dim))).hom ≫
      skelTensorHom (𝟙 w) (eqToIso (skelVec_ext (Nat.mul_assoc x.dim y.dim z.dim))).hom =
    (eqToIso (skelVec_ext (Nat.mul_assoc (w.dim * x.dim) y.dim z.dim))).hom ≫
      (eqToIso (skelVec_ext (Nat.mul_assoc w.dim x.dim (y.dim * z.dim)))).hom := by
  simp only [eqToIso.hom, skelTensorHom_id_eqToHom, skelTensorHom_eqToHom_id, eqToHom_trans]

lemma skelVec_triangle {k : Type} [Field k] (x y : SkelVec k) :
    (eqToIso (skelVec_ext (Nat.mul_assoc x.dim 1 y.dim))).hom ≫
      skelTensorHom (𝟙 x) (eqToIso (skelVec_ext (Nat.one_mul y.dim))).hom =
    skelTensorHom (eqToIso (skelVec_ext (Nat.mul_one x.dim))).hom (𝟙 y) := by
  simp only [eqToIso.hom, skelTensorHom_id_eqToHom, skelTensorHom_eqToHom_id, eqToHom_trans]

instance instMonoidalCategorySkelVec (k : Type) [Field k] : MonoidalCategory (SkelVec k) where
  tensorObj m n := ⟨m.dim * n.dim⟩
  tensorUnit := ⟨1⟩
  whiskerLeft := @fun m _ _ g => skelTensorHom (𝟙 m) g
  whiskerRight := @fun _ _ f n => skelTensorHom f (𝟙 n)
  tensorHom := @fun _ _ _ _ f g => skelTensorHom f g
  tensorHom_def := @fun _ _ _ _ f g => skelTensorHom_def_eq f g
  id_tensorHom_id := skelTensorHom_id
  tensorHom_comp_tensorHom := @fun _ _ _ _ _ _ f₁ f₂ g₁ g₂ => (skelTensorHom_comp f₁ g₁ f₂ g₂).symm
  whiskerLeft_id := skelTensorHom_id
  id_whiskerRight := skelTensorHom_id
  associator m n p := eqToIso (skelVec_ext (Nat.mul_assoc m.dim n.dim p.dim))
  leftUnitor m := eqToIso (skelVec_ext (Nat.one_mul m.dim))
  rightUnitor m := eqToIso (skelVec_ext (Nat.mul_one m.dim))
  associator_naturality := @fun _ _ _ _ _ _ f g h => skelVec_associator_naturality f g h
  leftUnitor_naturality := @fun _ _ f => skelVec_leftUnitor_naturality f
  rightUnitor_naturality := @fun _ _ f => skelVec_rightUnitor_naturality f
  pentagon := skelVec_pentagon
  triangle := skelVec_triangle

lemma skelVec_whiskerLeft_zero {k : Type} [Field k] (X Y Z : SkelVec k) :
    X ◁ (0 : Y ⟶ Z) = 0 := by
  funext r c
  change skelTensorHom (𝟙 X) (0 : Y ⟶ Z) r c = 0
  rw [skelTensorHom_apply]
  change _ * (0 : Matrix _ _ k) _ _ = 0
  simp

lemma skelVec_zero_whiskerRight {k : Type} [Field k] (X Y Z : SkelVec k) :
    (0 : X ⟶ Y) ▷ Z = 0 := by
  funext r c
  change skelTensorHom (0 : X ⟶ Y) (𝟙 Z) r c = 0
  rw [skelTensorHom_apply]
  change (0 : Matrix _ _ k) _ _ * _ = 0
  simp

lemma skelVec_whiskerLeft_add {k : Type} [Field k] (X : SkelVec k) {Y Z : SkelVec k}
    (f g : Y ⟶ Z) : X ◁ (f + g) = X ◁ f + X ◁ g := by
  funext r c
  change skelTensorHom (𝟙 X) (f + g) r c =
    skelTensorHom (𝟙 X) f r c + skelTensorHom (𝟙 X) g r c
  rw [skelTensorHom_apply, skelTensorHom_apply, skelTensorHom_apply]
  change _ * (f _ _ + g _ _) = _
  exact mul_add _ _ _

lemma skelVec_add_whiskerRight {k : Type} [Field k] {X Y : SkelVec k}
    (f g : X ⟶ Y) (Z : SkelVec k) : (f + g) ▷ Z = f ▷ Z + g ▷ Z := by
  funext r c
  change skelTensorHom (f + g) (𝟙 Z) r c =
    skelTensorHom f (𝟙 Z) r c + skelTensorHom g (𝟙 Z) r c
  rw [skelTensorHom_apply, skelTensorHom_apply, skelTensorHom_apply]
  change (f _ _ + g _ _) * _ = _
  exact add_mul _ _ _

instance instMonoidalPreadditiveSkelVec (k : Type) [Field k] :
    MonoidalPreadditive (SkelVec k) where
  whiskerLeft_zero := @fun X Y Z => skelVec_whiskerLeft_zero X Y Z
  zero_whiskerRight := @fun X Y Z => skelVec_zero_whiskerRight Y Z X
  whiskerLeft_add := @fun X _ _ f g => skelVec_whiskerLeft_add X f g
  add_whiskerRight := @fun X _ _ f g => skelVec_add_whiskerRight f g X

lemma skelVec_strictMonoidal (k : Type) [Field k] : StrictMonoidal (SkelVec k) where
  tensorObj_assoc := fun m n p => skelVec_ext (Nat.mul_assoc m.dim n.dim p.dim)
  one_tensorObj := fun m => skelVec_ext (Nat.one_mul m.dim)
  tensorObj_one := fun m => skelVec_ext (Nat.mul_one m.dim)
  associator_eq := fun _ _ _ => rfl
  leftUnitor_eq := fun _ => rfl
  rightUnitor_eq := fun _ => rfl

lemma skelVec_comp_apply {k : Type} [Field k] {a b c : SkelVec k}
    (f : a ⟶ b) (g : b ⟶ c) (r : Fin a.dim) (s : Fin c.dim) :
    (f ≫ g) r s = ∑ x : Fin b.dim, f r x * g x s :=
  Matrix.mul_apply

lemma ite_mul_four {k : Type} [Field k] {p1 p2 p3 p4 q1 q2 q3 q4 : Prop}
    [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4]
    [Decidable q1] [Decidable q2] [Decidable q3] [Decidable q4]
    (e1 : p1 ↔ q1) (e2 : p2 ↔ q2) (e3 : p3 ↔ q3) (e4 : p4 ↔ q4) :
    ((if p1 then (1 : k) else 0) * (if p2 then 1 else 0)) *
      ((if p3 then 1 else 0) * (if p4 then 1 else 0)) =
    if q1 ∧ q2 ∧ q3 ∧ q4 then 1 else 0 := by
  by_cases h1 : q1 <;> by_cases h2 : q2 <;> by_cases h3 : q3 <;> by_cases h4 : q4 <;>
    simp [e1, e2, e3, e4, h1, h2, h3, h4]

lemma skelVec_hasExactPairing (k : Type) [Field k] (m : SkelVec k) :
    Nonempty (ExactPairing m m) := by
  refine ⟨{
    coevaluation' :=
      Matrix.of fun (_ : Fin 1) (c : Fin (m.dim * m.dim)) =>
        if (finProdFinEquiv.symm c).1 = (finProdFinEquiv.symm c).2 then (1 : k) else 0
    evaluation' :=
      Matrix.of fun (r : Fin (m.dim * m.dim)) (_ : Fin 1) =>
        if (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm r).2 then (1 : k) else 0
    coevaluation_evaluation' := by
      funext r c
      change (skelTensorHom (𝟙 m) _ ≫
          eqToHom (skelVec_ext (Nat.mul_assoc m.dim m.dim m.dim).symm) ≫
          skelTensorHom _ (𝟙 m)) r c =
        (eqToHom (skelVec_ext (Nat.mul_one m.dim)) ≫
          eqToHom (skelVec_ext (Nat.one_mul m.dim).symm) :
          (⟨m.dim * 1⟩ : SkelVec k) ⟶ ⟨1 * m.dim⟩) r c
      rw [eqToHom_trans, ← Category.assoc, skelVec_comp_apply]
      have hsum : ∀ x : Fin ((m.dim * m.dim) * m.dim),
          (skelTensorHom (𝟙 m)
            (Matrix.of fun (_ : Fin 1) (d : Fin (m.dim * m.dim)) =>
              if (finProdFinEquiv.symm d).1 = (finProdFinEquiv.symm d).2 then (1 : k) else 0) ≫
            eqToHom (skelVec_ext (Nat.mul_assoc m.dim m.dim m.dim).symm)) r x *
          skelTensorHom
            (Matrix.of fun (d : Fin (m.dim * m.dim)) (_ : Fin 1) =>
              if (finProdFinEquiv.symm d).1 = (finProdFinEquiv.symm d).2 then (1 : k) else 0)
            (𝟙 m) x c =
          if (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1 = (finProdFinEquiv.symm r).1 ∧
             (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2 = (finProdFinEquiv.symm x).2 ∧
             (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1 =
               (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2 ∧
             (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm c).2
          then 1 else 0 := by
        intro x
        rw [skelVec_mul_eqToHom, skelTensorHom_apply, skelTensorHom_apply]
        have hx := finProdFinEquiv_symm_assoc x
        have hx1 : (finProdFinEquiv.symm (x.cast (Nat.mul_assoc m.dim m.dim m.dim))).1 =
            (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1 := Fin.ext hx.1.symm
        have hx21 : (finProdFinEquiv.symm (finProdFinEquiv.symm
              (x.cast (Nat.mul_assoc m.dim m.dim m.dim))).2).1 =
            (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2 := Fin.ext hx.2.1.symm
        have hx22 : (finProdFinEquiv.symm (finProdFinEquiv.symm
              (x.cast (Nat.mul_assoc m.dim m.dim m.dim))).2).2 =
            (finProdFinEquiv.symm x).2 := Fin.ext hx.2.2.symm
        change ((1 : Matrix _ _ k) _ _ * (if _ = _ then (1 : k) else 0)) *
          ((if _ = _ then (1 : k) else 0) * (1 : Matrix _ _ k) _ _) = _
        simp only [Matrix.one_apply, hx1, hx21, hx22]
        exact ite_mul_four eq_comm Iff.rfl Iff.rfl Iff.rfl
      simp_rw [hsum]
      have hr1 : (finProdFinEquiv.symm r).1.val = r.val := by
        change r.val / 1 = r.val; exact Nat.div_one r.val
      have hc2 : (finProdFinEquiv.symm c).2.val = c.val := by
        change c.val % m.dim = c.val
        exact Nat.mod_eq_of_lt (by have := c.isLt; change c.val < 1 * m.dim at this; omega)
      have hRHS : (eqToHom (skelVec_ext (by omega : m.dim * 1 = 1 * m.dim)) :
          (⟨m.dim * 1⟩ : SkelVec k) ⟶ ⟨1 * m.dim⟩) r c =
          if (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm c).2 then 1 else 0 := by
        have hcast := skelVec_eqToHom_mul (k := k)
          (skelVec_ext (by omega : m.dim * 1 = 1 * m.dim)) (𝟙 (⟨1 * m.dim⟩ : SkelVec k)) r c
        rw [Category.comp_id] at hcast
        rw [hcast]
        change (1 : Matrix _ _ k) _ _ = _
        rw [Matrix.one_apply]
        congr 1
        apply propext
        constructor
        · intro h; apply Fin.ext; rw [hr1, hc2]; exact congrArg Fin.val h
        · intro h; apply Fin.ext; change r.val = c.val; rw [← hr1, ← hc2, h]
      rw [hRHS]
      by_cases hrc : (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm c).2
      · rw [if_pos hrc]
        let a := (finProdFinEquiv.symm r).1
        let x0 : Fin ((m.dim * m.dim) * m.dim) :=
          finProdFinEquiv (finProdFinEquiv (a, a), a)
        rw [Finset.sum_eq_single x0]
        · simp only [x0, Equiv.symm_apply_apply, a, hrc, and_self, ite_true]
        · intro x _ hne
          rw [if_neg]
          rintro ⟨h1, h2, h3, _h4⟩
          apply hne
          apply finProdFinEquiv.symm.injective
          apply Prod.ext
          · apply finProdFinEquiv.symm.injective
            simp only [x0, Equiv.symm_apply_apply]
            exact Prod.ext h1 (h3.symm.trans h1)
          · simp only [x0, Equiv.symm_apply_apply]
            exact h2.symm.trans (h3.symm.trans h1)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hrc]
        refine Finset.sum_eq_zero fun x _ => if_neg ?_
        rintro ⟨h1, h2, h3, h4⟩
        exact hrc (h1.symm.trans (h3.trans (h2.trans h4)))
    evaluation_coevaluation' := by
      funext r c
      change (skelTensorHom _ (𝟙 m) ≫
          eqToHom (skelVec_ext (Nat.mul_assoc m.dim m.dim m.dim)) ≫
          skelTensorHom (𝟙 m) _) r c =
        (eqToHom (skelVec_ext (Nat.one_mul m.dim)) ≫
          eqToHom (skelVec_ext (Nat.mul_one m.dim).symm) :
          (⟨1 * m.dim⟩ : SkelVec k) ⟶ ⟨m.dim * 1⟩) r c
      rw [eqToHom_trans, ← Category.assoc, skelVec_comp_apply]
      have hsum : ∀ x : Fin (m.dim * (m.dim * m.dim)),
          (skelTensorHom
            (Matrix.of fun (_ : Fin 1) (d : Fin (m.dim * m.dim)) =>
              if (finProdFinEquiv.symm d).1 = (finProdFinEquiv.symm d).2 then (1 : k) else 0)
            (𝟙 m) ≫
            eqToHom (skelVec_ext (Nat.mul_assoc m.dim m.dim m.dim))) r x *
          skelTensorHom (𝟙 m)
            (Matrix.of fun (d : Fin (m.dim * m.dim)) (_ : Fin 1) =>
              if (finProdFinEquiv.symm d).1 = (finProdFinEquiv.symm d).2 then (1 : k) else 0)
            x c =
          if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1 ∧
             (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2 = (finProdFinEquiv.symm r).2 ∧
             (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm c).1 ∧
             (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1 =
               (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2
          then 1 else 0 := by
        intro x
        rw [skelVec_mul_eqToHom, skelTensorHom_apply, skelTensorHom_apply]
        let x' := x.cast (Nat.mul_assoc m.dim m.dim m.dim).symm
        have hx := finProdFinEquiv_symm_assoc x'
        have hx1 : (finProdFinEquiv.symm (finProdFinEquiv.symm x').1).1 =
            (finProdFinEquiv.symm x).1 := Fin.ext (by simpa [x'] using hx.1)
        have hx2 : (finProdFinEquiv.symm (finProdFinEquiv.symm x').1).2 =
            (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1 :=
          Fin.ext (by simpa [x'] using hx.2.1)
        have hx3 : (finProdFinEquiv.symm x').2 =
            (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2 := by
          apply Fin.ext
          change x.val % m.dim = (x.val % (m.dim * m.dim)) % m.dim
          exact (Nat.mod_mod_of_dvd x.val (dvd_mul_left m.dim m.dim)).symm
        change ((if _ = _ then (1 : k) else 0) * (1 : Matrix _ _ k) _ _) *
          ((1 : Matrix _ _ k) _ _ * (if _ = _ then (1 : k) else 0)) = _
        simp only [Matrix.one_apply, x', hx1, hx2, hx3]
        exact ite_mul_four Iff.rfl eq_comm Iff.rfl Iff.rfl
      simp_rw [hsum]
      have hr2 : (finProdFinEquiv.symm r).2.val = r.val := by
        change r.val % m.dim = r.val
        exact Nat.mod_eq_of_lt (by have := r.isLt; change r.val < 1 * m.dim at this; omega)
      have hc1 : (finProdFinEquiv.symm c).1.val = c.val := by
        change c.val / 1 = c.val; exact Nat.div_one c.val
      have hRHS : (eqToHom (skelVec_ext (by omega : 1 * m.dim = m.dim * 1)) :
          (⟨1 * m.dim⟩ : SkelVec k) ⟶ ⟨m.dim * 1⟩) r c =
          if (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm c).1 then 1 else 0 := by
        have hcast := skelVec_eqToHom_mul (k := k)
          (skelVec_ext (by omega : 1 * m.dim = m.dim * 1)) (𝟙 (⟨m.dim * 1⟩ : SkelVec k)) r c
        rw [Category.comp_id] at hcast
        rw [hcast]
        change (1 : Matrix _ _ k) _ _ = _
        rw [Matrix.one_apply]
        congr 1
        apply propext
        constructor
        · intro h; apply Fin.ext; rw [hr2, hc1]; exact congrArg Fin.val h
        · intro h; apply Fin.ext; change r.val = c.val; rw [← hr2, ← hc1, h]
      rw [hRHS]
      by_cases hrc : (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm c).1
      · rw [if_pos hrc]
        let a := (finProdFinEquiv.symm r).2
        let x0 : Fin (m.dim * (m.dim * m.dim)) :=
          finProdFinEquiv (a, finProdFinEquiv (a, a))
        rw [Finset.sum_eq_single x0]
        · simp only [x0, Equiv.symm_apply_apply, a, hrc, and_self, ite_true]
        · intro x _ hne
          rw [if_neg]
          rintro ⟨h1, h2, _h3, h4⟩
          apply hne
          apply finProdFinEquiv.symm.injective
          apply Prod.ext
          · simp only [x0, Equiv.symm_apply_apply]
            exact h1.trans (h4.trans h2)
          · apply finProdFinEquiv.symm.injective
            simp only [x0, Equiv.symm_apply_apply]
            exact Prod.ext (h4.trans h2) h2
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hrc]
        refine Finset.sum_eq_zero fun x _ => if_neg ?_
        rintro ⟨h1, h2, h3, h4⟩
        exact hrc (h2.symm.trans (h4.symm.trans (h1.symm.trans h3))) }⟩

theorem conjunct4 (k : Type) [Field k] :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C),
      Skeletal C ∧ StrictMonoidal C ∧ Nontrivial (𝟙_ C ⟶ 𝟙_ C) ∧
        ∀ X : C, Nonempty (ExactPairing X X) :=
  ⟨SkelVec k, inferInstance, inferInstance, inferInstance, inferInstance,
    skelVec_skeletal k, skelVec_strictMonoidal k,
    ⟨𝟙 (𝟙_ (SkelVec k)), 0, fun h => one_ne_zero (congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1))⟩,
    skelVec_hasExactPairing k⟩

end SkelVecModel

/-! ### Section 5: No literal strict skeletal rank-≥2 integral/pointed model -/

section StrictSkeletalObstruction

lemma whiskerLeft_eqToHom_self {C : Type} [Category.{0} C] [MonoidalCategory C]
    (X : C) {Y Z : C} (h : Y = Z) :
    X ◁ eqToHom h = eqToHom (congrArg (X ⊗ ·) h) := by
  subst h; simp

lemma eqToHom_whiskerRight_self {C : Type} [Category.{0} C] [MonoidalCategory C]
    {X Y : C} (h : X = Y) (Z : C) :
    eqToHom h ▷ Z = eqToHom (congrArg (· ⊗ Z) h) := by
  subst h; simp

lemma eqToHom_conj_whiskerLeft {C : Type} [Category.{0} C] [MonoidalCategory C]
    {X Y Z W : C} (h : X = Y) (f : Z ⟶ W) :
    eqToHom (congrArg (· ⊗ Z) h) ≫ (Y ◁ f) ≫ eqToHom (congrArg (· ⊗ W) h.symm) = X ◁ f := by
  subst h; simp

theorem conjunct5 (C : Type) [Category.{0} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (hSkel : Skeletal C) (hStr : StrictMonoidal C) :
    ¬ Nonempty (HasRankAtLeastTwoRegularObject C) := by
  rintro ⟨H⟩
  have hRR : H.R ⊗ H.R = H.A ⊗ H.R := hSkel H.RR_iso
  have hRA : H.R ⊗ H.A = H.A ⊗ H.R := hSkel H.RA_iso
  -- Step 1: `(eh ⊗ₘ e1) ≫ eqToHom hRR ≫ (A ◁ e1) = 0` because `Hom(σ, 𝟙) = 0`.
  have hstep1 : (H.eh ⊗ₘ H.e1) ≫ eqToHom hRR ≫ (H.A ◁ H.e1) = 0 := by
    obtain ⟨nA, ιA, πA, hA⟩ := H.A_mult
    obtain ⟨m1, a1, b1, he1⟩ := H.e1_factors
    obtain ⟨mh, ah, bh, heh⟩ := H.eh_factors
    have hcomp_zero : ∀ (f : H.σ ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C), f = 0 := by
      intro f
      have hf0 : eqToHom (hStr.tensorObj_one H.σ).symm ≫ f ≫
          eqToHom (hStr.one_tensorObj (𝟙_ C)) = 0 := H.hom_σ_one_zero _
      calc f = eqToHom (hStr.tensorObj_one H.σ) ≫
            (eqToHom (hStr.tensorObj_one H.σ).symm ≫ f ≫
              eqToHom (hStr.one_tensorObj (𝟙_ C))) ≫
            eqToHom (hStr.one_tensorObj (𝟙_ C)).symm := by simp
        _ = 0 := by rw [hf0, Limits.zero_comp, Limits.comp_zero]
    have hAe1 : H.A ◁ H.e1 =
        ∑ i : Fin nA, ∑ j : Fin m1, (πA i ⊗ₘ a1 j) ≫ (ιA i ⊗ₘ b1 j) := by
      have h1 : H.A ◁ H.e1 = 𝟙 H.A ⊗ₘ H.e1 := (MonoidalCategory.id_tensorHom H.A H.e1).symm
      rw [h1, ← hA, he1]
      have hsumL : ∀ (s : Finset (Fin nA)) (g : Fin nA → (H.A ⟶ H.A)) (k : H.R ⟶ H.R),
          (∑ i ∈ s, g i) ⊗ₘ k = ∑ i ∈ s, g i ⊗ₘ k := by
        intro s g k
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, MonoidalPreadditive.add_tensor, ih]
      have hsumR : ∀ (s : Finset (Fin m1)) (g : H.A ⟶ H.A) (k : Fin m1 → (H.R ⟶ H.R)),
          g ⊗ₘ (∑ j ∈ s, k j) = ∑ j ∈ s, g ⊗ₘ k j := by
        intro s g k
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, MonoidalPreadditive.tensor_add, ih]
      rw [hsumL]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsumR]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MonoidalCategory.tensorHom_comp_tensorHom]
    have hehe1 : H.eh ⊗ₘ H.e1 =
        ∑ p : Fin mh, ∑ q : Fin m1, (ah p ⊗ₘ a1 q) ≫ (bh p ⊗ₘ b1 q) := by
      rw [heh, he1]
      have hsumL : ∀ (s : Finset (Fin mh)) (g : Fin mh → (H.R ⟶ H.R)) (k : H.R ⟶ H.R),
          (∑ i ∈ s, g i) ⊗ₘ k = ∑ i ∈ s, g i ⊗ₘ k := by
        intro s g k
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, MonoidalPreadditive.add_tensor, ih]
      have hsumR : ∀ (s : Finset (Fin m1)) (g : H.R ⟶ H.R) (k : Fin m1 → (H.R ⟶ H.R)),
          g ⊗ₘ (∑ j ∈ s, k j) = ∑ j ∈ s, g ⊗ₘ k j := by
        intro s g k
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, MonoidalPreadditive.tensor_add, ih]
      rw [hsumL]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hsumR]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [MonoidalCategory.tensorHom_comp_tensorHom]
    rw [hehe1, hAe1, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hmid : (bh p ⊗ₘ b1 q) ≫ eqToHom hRR ≫ (πA i ⊗ₘ a1 j) = 0 := hcomp_zero _
    calc ((ah p ⊗ₘ a1 q) ≫ (bh p ⊗ₘ b1 q)) ≫ eqToHom hRR ≫
          ((πA i ⊗ₘ a1 j) ≫ (ιA i ⊗ₘ b1 j))
        = (ah p ⊗ₘ a1 q) ≫ ((bh p ⊗ₘ b1 q) ≫ eqToHom hRR ≫ (πA i ⊗ₘ a1 j)) ≫
            (ιA i ⊗ₘ b1 j) := by simp only [Category.assoc]
      _ = 0 := by rw [hmid, Limits.zero_comp, Limits.comp_zero]
  -- Step 2: By `StrictMonoidal` + `R ⊗ A = R ⊗ R`,
  -- `R ◁ (eqToHom hRR ≫ A ◁ e1 ≫ eqToHom hRR⁻¹) = R ◁ (R ◁ e1)`.
  have hstep2 : H.R ◁ (eqToHom hRR ≫ (H.A ◁ H.e1) ≫ eqToHom hRR.symm) =
      H.R ◁ (H.R ◁ H.e1) := by
    have hnat1 : (α_ H.R H.A H.R).inv ≫ ((H.R ⊗ H.A) ◁ H.e1) ≫ (α_ H.R H.A H.R).hom =
        H.R ◁ (H.A ◁ H.e1) := by
      rw [MonoidalCategory.associator_naturality_right H.R H.A H.e1, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
    have hnat2 : (α_ H.R H.R H.R).inv ≫ ((H.R ⊗ H.R) ◁ H.e1) ≫ (α_ H.R H.R H.R).hom =
        H.R ◁ (H.R ◁ H.e1) := by
      rw [MonoidalCategory.associator_naturality_right H.R H.R H.e1, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
    have hinv1 : (α_ H.R H.A H.R).inv = eqToHom (hStr.tensorObj_assoc H.R H.A H.R).symm := by
      calc (α_ H.R H.A H.R).inv
          = (α_ H.R H.A H.R).inv ≫ (α_ H.R H.A H.R).hom ≫
              eqToHom (hStr.tensorObj_assoc H.R H.A H.R).symm := by
            rw [hStr.associator_eq, eqToHom_trans, eqToHom_refl, Category.comp_id]
        _ = eqToHom (hStr.tensorObj_assoc H.R H.A H.R).symm := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hinv2 : (α_ H.R H.R H.R).inv = eqToHom (hStr.tensorObj_assoc H.R H.R H.R).symm := by
      calc (α_ H.R H.R H.R).inv
          = (α_ H.R H.R H.R).inv ≫ (α_ H.R H.R H.R).hom ≫
              eqToHom (hStr.tensorObj_assoc H.R H.R H.R).symm := by
            rw [hStr.associator_eq, eqToHom_trans, eqToHom_refl, Category.comp_id]
        _ = eqToHom (hStr.tensorObj_assoc H.R H.R H.R).symm := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hRARR : H.R ⊗ H.A = H.R ⊗ H.R := hRA.trans hRR.symm
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_eqToHom_self, whiskerLeft_eqToHom_self,
      ← hnat1, hStr.associator_eq H.R H.A H.R, hinv1,
      ← eqToHom_conj_whiskerLeft hRARR H.e1,
      ← hnat2, hStr.associator_eq H.R H.R H.R, hinv2]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  -- Step 3: Deduce `R ◁ (eh ⊗ₘ e1) = 0`.
  have hstep3 : H.R ◁ (H.eh ⊗ₘ H.e1) = 0 := by
    have hidem : (H.eh ⊗ₘ H.e1) ≫ (H.R ◁ H.e1) = H.eh ⊗ₘ H.e1 := by
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.comp_id, H.e1_idem]
    calc H.R ◁ (H.eh ⊗ₘ H.e1)
        = H.R ◁ ((H.eh ⊗ₘ H.e1) ≫ (H.R ◁ H.e1)) := by rw [hidem]
      _ = (H.R ◁ (H.eh ⊗ₘ H.e1)) ≫ (H.R ◁ (H.R ◁ H.e1)) :=
          MonoidalCategory.whiskerLeft_comp _ _ _
      _ = (H.R ◁ (H.eh ⊗ₘ H.e1)) ≫
            (H.R ◁ (eqToHom hRR ≫ (H.A ◁ H.e1) ≫ eqToHom hRR.symm)) := by rw [← hstep2]
      _ = H.R ◁ ((H.eh ⊗ₘ H.e1) ≫ eqToHom hRR ≫ (H.A ◁ H.e1) ≫ eqToHom hRR.symm) :=
          (MonoidalCategory.whiskerLeft_comp _ _ _).symm
      _ = H.R ◁ (((H.eh ⊗ₘ H.e1) ≫ eqToHom hRR ≫ (H.A ◁ H.e1)) ≫ eqToHom hRR.symm) := by
          simp only [Category.assoc]
      _ = 0 := by rw [hstep1, Limits.zero_comp, MonoidalPreadditive.whiskerLeft_zero]
  -- Step 4: Retract onto `𝟙_ C ⊗ (σ ⊗ 𝟙_ C) = σ` to obtain `𝟙 σ = 0`, contradiction.
  have hid_big : 𝟙 (𝟙_ C ⊗ (H.σ ⊗ 𝟙_ C)) = 0 := by
    calc 𝟙 (𝟙_ C ⊗ (H.σ ⊗ 𝟙_ C))
        = (H.ι1 ⊗ₘ (H.ιh ⊗ₘ H.ι1)) ≫ (H.R ◁ (H.eh ⊗ₘ H.e1)) ≫
            (H.π1 ⊗ₘ (H.πh ⊗ₘ H.π1)) := by
          rw [← MonoidalCategory.id_tensorHom H.R (H.eh ⊗ₘ H.e1),
            ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
            MonoidalCategory.tensorHom_comp_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom,
            H.ιh_eh, H.ι1_e1, H.ι1_π1, H.ιh_πh,
            MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id]
      _ = 0 := by rw [hstep3, Limits.zero_comp, Limits.comp_zero]
  have hobj : 𝟙_ C ⊗ (H.σ ⊗ 𝟙_ C) = H.σ :=
    (hStr.one_tensorObj (H.σ ⊗ 𝟙_ C)).trans (hStr.tensorObj_one H.σ)
  have hσ0 : 𝟙 H.σ = 0 := by
    calc 𝟙 H.σ = eqToHom hobj.symm ≫ 𝟙 (𝟙_ C ⊗ (H.σ ⊗ 𝟙_ C)) ≫ eqToHom hobj := by simp
      _ = 0 := by rw [hid_big, Limits.zero_comp, Limits.comp_zero]
  exact H.σ_nonzero hσ0

end StrictSkeletalObstruction

theorem complete_classification_proved :
    (∀ (k : Type) [Field k] (I : Type) [Fintype I] [DecidableEq I]
      (R : FusionRing I) (D : SkeletalFusionData k R),
      D.UnitChannelPreserving →
      R.IsPointed ∧ R.IsMultiplicityOne ∧
        ∃ _ : Group I, (1 : I) = R.one ∧ (∀ i : I, i⁻¹ = R.dual i) ∧
          ∀ i j l : I, R.N i j l = if i * j = l then 1 else 0) ∧
    (∀ (k : Type) [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (ω : G → G → G → kˣ),
      IsNormalizedThreeCocycle ω →
      ∃ D : SkeletalFusionData k (groupFusionRing G),
        RealizesCocycle D ω ∧
        ((∃ D' : SkeletalFusionData k (groupFusionRing G), D'.IsStrictF ∧ D.GaugeEquiv D') ↔
          IsNormalizedThreeCoboundary ω)) ∧
    (∀ (C : Type) [Category.{0} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
      (X Y W W' : C) [ExactPairing X Y],
      (∀ (ι : 𝟙_ C ⟶ Y ⊗ X) (p : Y ⊗ X ⟶ W) (ιW : W ⟶ Y ⊗ X) (u : 𝟙_ C ⊗ X ⟶ X ⊗ 𝟙_ C),
        ι ≫ p = 0 → ιW ≫ p = 𝟙 W →
        (η_ X Y ▷ X) ≫ (α_ X Y X).hom = u ≫ (X ◁ ι) →
        IsZero W) ∧
      (∀ (pW' : X ⊗ Y ⟶ W') (ιW' : W' ⟶ X ⊗ Y),
        ιW' ≫ pW' = 𝟙 W' →
        (ιW' ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) = 0 →
        IsZero W')) ∧
    (∀ (k : Type) [Field k],
      ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C) (_ : MonoidalCategory C)
        (_ : MonoidalPreadditive C),
        Skeletal C ∧ StrictMonoidal C ∧ Nontrivial (𝟙_ C ⟶ 𝟙_ C) ∧
          ∀ X : C, Nonempty (ExactPairing X X)) ∧
    (∀ (C : Type) [Category.{0} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C],
      Skeletal C → StrictMonoidal C → ¬ Nonempty (HasRankAtLeastTwoRegularObject C)) :=
  ⟨conjunct1, conjunct2, conjunct3, conjunct4, conjunct5⟩

end OMA.Proof400980

theorem OMA.solution : type_of% @OMA.S_mo_400980.main :=
  OMA.Proof400980.complete_classification_proved
