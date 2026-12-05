import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib.Data.Fintype.BigOperators

-- Reduction OpenQuantumProblem35.ame_8_4_open.R2 of Open Quantum Problem 35: existence of absolutely maximally entangled pure states — ame 8 4 open
-- Credit: @wwise657
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of AME(8, 4) to the 35-Cut 4-Unitary (Perfect Tensor) Criterion

Following D. Goyeneche, D. Alsina, J. I. Latorre, A. Riera, and K. Życzkowski,
*Absolutely Maximally Entangled states, combinatorial designs and multi-unitary matrices*,
Phys. Rev. A 92, 032316 (2015), arXiv:1506.08857:

* `H1` is the **35-cut 4-unitary / perfect-tensor formulation** of `AME(8, 4)`:
  there exists a tensor `T : Config 8 4 → ℂ` whose `256 × 256` bipartition matrix `M_S` satisfies
  `M_S M_S† = I` for every 4-element subset `S ⊆ Fin 8` containing party `0` (there are only
  `C(7, 3) = 35` such cuts, with no normalization assumption and no party permutations).
* `H2` is the **complementary-cut unitarity theorem** for even `n = 2k`: for any `k > 0`, `d`,
  and tensor `T : Config (2 * k) d → ℂ`, if `M_S M_S† = I` holds for every `k`-element subset `S`
  containing `0`, then `M_S M_S† = I` holds for all `k`-element subsets `S` (since `M_S` is square,
  `M_S M_S† = I` implies `M_S† M_S = I`, which is the unitarity of the complementary cut `Sᶜ`).
* `main` proves that `H1` and `H2` imply `ExistsAME 8 4`: scaling `ψ = (1 / 16) • T` is
  automatically normalized (by tracing the `{0, 1, 2, 3}` cut) and every permutation `π ∈ S_8`
  reduces to the 4-element subset `S = π({0, 1, 2, 3})`, collapsing all `8! = 40,320`
  permutations in `ExistsAME 8 4` to the 35 cuts in `H1`.
-/

namespace OMA.R_OpenQuantumProblem35_ame_8_4_open_R2

open scoped BigOperators
open OpenQuantumProblem35

/-- 35-cut 4-unitary (perfect-tensor) formulation of `AME(8, 4)`: there exists a tensor
`T : Config 8 4 → ℂ` whose bipartition matrix across every 4-element subset `S ⊆ Fin 8`
containing `0` is unitary (`M_S M_S† = I`). -/
def H1 : Prop :=
  ∃ T : Config 8 4 → ℂ,
    ∀ S : Finset (Fin 8), S.card = 4 → (0 : Fin 8) ∈ S →
      ∀ a b : {i : Fin 8 // i ∈ S} → Fin 4,
        (∑ c : {i : Fin 8 // i ∉ S} → Fin 4,
          T (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else c ⟨i, hi⟩) *
            star (T (fun i => if hi : i ∈ S then b ⟨i, hi⟩ else c ⟨i, hi⟩))) =
        if a = b then 1 else 0

/-- Complementary-cut unitarity theorem: for any `k > 0`, `d`, and tensor
`T : Config (2 * k) d → ℂ`, unitarity across all `k`-element cuts containing `0` implies
unitarity across all `k`-element cuts. -/
def H2 : Prop :=
  ∀ (k d : ℕ) (hk : 0 < k) (T : Config (2 * k) d → ℂ),
    (∀ S : Finset (Fin (2 * k)), S.card = k → (⟨0, by omega⟩ : Fin (2 * k)) ∈ S →
      ∀ a b : {i : Fin (2 * k) // i ∈ S} → Fin d,
        (∑ c : {i : Fin (2 * k) // i ∉ S} → Fin d,
          T (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else c ⟨i, hi⟩) *
            star (T (fun i => if hi : i ∈ S then b ⟨i, hi⟩ else c ⟨i, hi⟩))) =
        if a = b then 1 else 0) →
    ∀ S : Finset (Fin (2 * k)), S.card = k →
      ∀ a b : {i : Fin (2 * k) // i ∈ S} → Fin d,
        (∑ c : {i : Fin (2 * k) // i ∉ S} → Fin d,
          T (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else c ⟨i, hi⟩) *
            star (T (fun i => if hi : i ∈ S then b ⟨i, hi⟩ else c ⟨i, hi⟩))) =
        if a = b then 1 else 0

lemma glue_bijective (S : Finset (Fin 8)) :
    Function.Bijective
      (fun p : ({i : Fin 8 // i ∈ S} → Fin 4) × ({i : Fin 8 // i ∉ S} → Fin 4) =>
        (fun i : Fin 8 => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩ : Config 8 4)) := by
  refine ⟨?_, ?_⟩
  · intro p q h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have hi := congrFun h i.1
      simpa [i.2] using hi
    · have hi := congrFun h i.1
      simpa [i.2] using hi
  · intro x
    refine ⟨(fun i => x i.1, fun i => x i.1), ?_⟩
    funext i
    by_cases hi : i ∈ S <;> simp [hi]

lemma norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma isNormalized_scaled_of_cut (T : Config 8 4 → ℂ)
    (hcut : ∀ S : Finset (Fin 8), S.card = 4 →
      ∀ a b : {i : Fin 8 // i ∈ S} → Fin 4,
        (∑ c : {i : Fin 8 // i ∉ S} → Fin 4,
          T (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else c ⟨i, hi⟩) *
            star (T (fun i => if hi : i ∈ S then b ⟨i, hi⟩ else c ⟨i, hi⟩))) =
        if a = b then 1 else 0) :
    IsNormalized (mkStateVector (n := 8) (d := 4) fun x => ((16 : ℂ)⁻¹) * T x) := by
  rw [isNormalized_iff_norm_sq_eq_one, EuclideanSpace.norm_sq_eq]
  let S : Finset (Fin 8) := Finset.univ.filter fun i : Fin 8 => i.1 < 4
  have hScard : S.card = 4 := by decide
  have hsum :
      (∑ x : Config 8 4, ‖mkStateVector (n := 8) (d := 4) (fun x => ((16 : ℂ)⁻¹) * T x) x‖ ^ 2) =
      ∑ p : ({i : Fin 8 // i ∈ S} → Fin 4) × ({i : Fin 8 // i ∉ S} → Fin 4),
        ‖((16 : ℂ)⁻¹) * T (fun i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩)‖ ^ 2 := by
    symm
    refine Fintype.sum_bijective
      (fun p : ({i : Fin 8 // i ∈ S} → Fin 4) × ({i : Fin 8 // i ∉ S} → Fin 4) =>
        (fun i : Fin 8 => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩ : Config 8 4))
      (glue_bijective S) _ _ ?_
    intro p
    simp
  rw [hsum, Fintype.sum_prod_type]
  have hinner : ∀ a : {i : Fin 8 // i ∈ S} → Fin 4,
      (∑ c : {i : Fin 8 // i ∉ S} → Fin 4,
        ‖((16 : ℂ)⁻¹) * T (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else c ⟨i, hi⟩)‖ ^ 2) =
      (256 : ℝ)⁻¹ := by
    intro a
    have hdiag := hcut S hScard a a
    simp only [ite_true] at hdiag
    have hre :
        (∑ c : {i : Fin 8 // i ∉ S} → Fin 4,
          ‖T (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else c ⟨i, hi⟩)‖ ^ 2) = 1 := by
      have h1 := congrArg Complex.re hdiag
      simp only [Complex.re_sum, Complex.one_re] at h1
      rw [← h1]
      refine Finset.sum_congr rfl ?_
      intro c _
      exact norm_sq_eq_re_mul_star _
    have hmul :
        (∑ c : {i : Fin 8 // i ∉ S} → Fin 4,
          ‖((16 : ℂ)⁻¹) * T (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else c ⟨i, hi⟩)‖ ^ 2) =
        (256 : ℝ)⁻¹ * ∑ c : {i : Fin 8 // i ∉ S} → Fin 4,
          ‖T (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else c ⟨i, hi⟩)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro c _
      rw [norm_mul, mul_pow]
      have h16 : ‖((16 : ℂ)⁻¹)‖ ^ 2 = (256 : ℝ)⁻¹ := by norm_num
      rw [h16]
    rw [hmul, hre, mul_one]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card ({i : Fin 8 // i ∈ S} → Fin 4) = 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hScard]
    norm_num
  rw [hcard]
  norm_num

lemma hasMaximallyMixed_scaled_of_all_cuts (T : Config 8 4 → ℂ)
    (hcut : ∀ S : Finset (Fin 8), S.card = 4 →
      ∀ a b : {i : Fin 8 // i ∈ S} → Fin 4,
        (∑ c : {i : Fin 8 // i ∉ S} → Fin 4,
          T (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else c ⟨i, hi⟩) *
            star (T (fun i => if hi : i ∈ S then b ⟨i, hi⟩ else c ⟨i, hi⟩))) =
        if a = b then 1 else 0)
    (π : Equiv.Perm (Fin 8)) :
    HasMaximallyMixedFirstReduction (n := 8) (d := 4) (8 / 2) (Nat.div_le_self 8 2)
      (permuteState π (mkStateVector (n := 8) (d := 4) fun x => ((16 : ℂ)⁻¹) * T x)) := by
  let S : Finset (Fin 8) :=
    Finset.univ.image (fun i : Fin 4 => π.symm (leftIndex (by decide : 4 ≤ 8) i))
  have hmem_iff : ∀ j : Fin 8, j ∈ S ↔ (π j).1 < 4 := by
    intro j
    constructor
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
      simp [leftIndex]
    · intro hj
      refine Finset.mem_image.mpr ⟨⟨(π j).1, hj⟩, Finset.mem_univ _, ?_⟩
      have hidx : leftIndex (by decide : 4 ≤ 8) ⟨(π j).1, hj⟩ = π j := by
        ext
        rfl
      rw [hidx, π.symm_apply_apply]
  have hScard : S.card = 4 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      have h' := π.symm.injective h
      exact Fin.ext (by simpa [leftIndex] using congrArg Fin.val h')
  let toLeft : Config 4 4 → ({j : Fin 8 // j ∈ S} → Fin 4) :=
    fun x j => x ⟨(π j.1).1, (hmem_iff j.1).mp j.2⟩
  have htoLeft_inj : Function.Injective toLeft := by
    intro x y h
    funext i
    have hmem : π.symm (leftIndex (by decide : 4 ≤ 8) i) ∈ S :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hi := congrFun h ⟨π.symm (leftIndex (by decide : 4 ≤ 8) i), hmem⟩
    simpa [toLeft, leftIndex] using hi
  let toRight : Config (8 - 4) 4 → ({j : Fin 8 // j ∉ S} → Fin 4) :=
    fun z j => z ⟨(π j.1).1 - 4, by
      have hlt : ¬ (π j.1).1 < 4 := fun h => j.2 ((hmem_iff j.1).mpr h)
      omega⟩
  have htoRight_bij : Function.Bijective toRight := by
    refine ⟨?_, ?_⟩
    · intro z₁ z₂ h
      funext i
      have hnotmem : π.symm (rightIndex (by decide : 4 ≤ 8) i) ∉ S := by
        rw [hmem_iff]
        simp [rightIndex]
      have hi := congrFun h ⟨π.symm (rightIndex (by decide : 4 ≤ 8) i), hnotmem⟩
      simpa [toRight, rightIndex] using hi
    · intro c
      refine ⟨fun i => c ⟨π.symm (rightIndex (by decide : 4 ≤ 8) i), by
        rw [hmem_iff]
        simp [rightIndex]⟩, ?_⟩
      funext j
      have hnotlt : ¬ (π j.1).1 < 4 := fun h => j.2 ((hmem_iff j.1).mpr h)
      have hidx :
          rightIndex (by decide : 4 ≤ 8) ⟨(π j.1).1 - 4, by omega⟩ = π j.1 := by
        ext
        simp only [rightIndex]
        omega
      simp only [toRight]
      refine congrArg c (Subtype.ext ?_)
      dsimp only
      rw [hidx, π.symm_apply_apply]
  have hcomb : ∀ (x : Config 4 4) (z : Config (8 - 4) 4),
      permuteConfig π (combineFirst (n := 8) (d := 4) 4 (by decide) x z) =
      fun j : Fin 8 => if hj : j ∈ S then toLeft x ⟨j, hj⟩ else toRight z ⟨j, hj⟩ := by
    intro x z
    funext j
    by_cases hj : j ∈ S
    · have hlt : (π j).1 < 4 := (hmem_iff j).mp hj
      simp [permuteConfig, combineFirst, hj, hlt, toLeft]
    · have hnotlt : ¬ (π j).1 < 4 := fun h => hj ((hmem_iff j).mpr h)
      simp [permuteConfig, combineFirst, hj, hnotlt, toRight]
  rw [HasMaximallyMixedFirstReduction]
  ext x y
  rw [maximallyMixed_apply, card_config]
  change (∑ z : Config (8 - 4) 4,
      permuteState π (mkStateVector (n := 8) (d := 4) fun w => ((16 : ℂ)⁻¹) * T w)
        (combineFirst (n := 8) (d := 4) 4 (by decide) x z) *
      star (permuteState π (mkStateVector (n := 8) (d := 4) fun w => ((16 : ℂ)⁻¹) * T w)
        (combineFirst (n := 8) (d := 4) 4 (by decide) y z))) =
    if x = y then ((4 ^ 4 : ℕ) : ℂ)⁻¹ else 0
  have hterm : ∀ z : Config (8 - 4) 4,
      permuteState π (mkStateVector (n := 8) (d := 4) fun w => ((16 : ℂ)⁻¹) * T w)
        (combineFirst (n := 8) (d := 4) 4 (by decide) x z) *
      star (permuteState π (mkStateVector (n := 8) (d := 4) fun w => ((16 : ℂ)⁻¹) * T w)
        (combineFirst (n := 8) (d := 4) 4 (by decide) y z)) =
      ((256 : ℂ)⁻¹) *
        (T (fun j => if hj : j ∈ S then toLeft x ⟨j, hj⟩ else toRight z ⟨j, hj⟩) *
          star (T (fun j => if hj : j ∈ S then toLeft y ⟨j, hj⟩ else toRight z ⟨j, hj⟩))) := by
    intro z
    rw [permuteState_apply, permuteState_apply, mkStateVector_apply, mkStateVector_apply,
      hcomb x z, hcomb y z]
    have hstar : star ((16 : ℂ)⁻¹) = (16 : ℂ)⁻¹ := by norm_num
    rw [star_mul, hstar]
    ring_nf
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hbij := Fintype.sum_bijective toRight htoRight_bij
    (fun z => T (fun j => if hj : j ∈ S then toLeft x ⟨j, hj⟩ else toRight z ⟨j, hj⟩) *
      star (T (fun j => if hj : j ∈ S then toLeft y ⟨j, hj⟩ else toRight z ⟨j, hj⟩)))
    (fun c => T (fun j => if hj : j ∈ S then toLeft x ⟨j, hj⟩ else c ⟨j, hj⟩) *
      star (T (fun j => if hj : j ∈ S then toLeft y ⟨j, hj⟩ else c ⟨j, hj⟩)))
    (fun _ => rfl)
  rw [hbij, hcut S hScard (toLeft x) (toLeft y)]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true, mul_one]
    norm_num
  · have hne : toLeft x ≠ toLeft y := fun h => hxy (htoLeft_inj h)
    simp [hxy, hne]

theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_8_4_open := by
  intro h1 h2
  obtain ⟨T, hT35⟩ := h1
  have hT : ∀ S : Finset (Fin 8), S.card = 4 →
      ∀ a b : {i : Fin 8 // i ∈ S} → Fin 4,
        (∑ c : {i : Fin 8 // i ∉ S} → Fin 4,
          T (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else c ⟨i, hi⟩) *
            star (T (fun i => if hi : i ∈ S then b ⟨i, hi⟩ else c ⟨i, hi⟩))) =
        if a = b then 1 else 0 :=
    h2 4 4 (by decide) T hT35
  refine ⟨mkStateVector (n := 8) (d := 4) fun x => ((16 : ℂ)⁻¹) * T x,
    isNormalized_scaled_of_cut T hT,
    fun π => hasMaximallyMixed_scaled_of_all_cuts T hT π⟩

end OMA.R_OpenQuantumProblem35_ame_8_4_open_R2
