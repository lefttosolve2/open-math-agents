import OMAStatements.S_mo_109620
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
For the rank-one split torus over the 3-adics, take the character obtained by
removing the power of 3, reducing the resulting unit modulo 3, and taking its
sign. The odd subgroup is trivial. The norm-one compact open subgroup contains
the diagonal element with entries −1, on which the character acts by −1.
-/
open OMA.S_mo_109620 Matrix Topology

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩


private lemma splitForm_two : splitForm ℚ_[3] 0 = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma sum_two (f : Index 0 → ℚ_[3]) : ∑ i, f i = f 0 + f 1 :=
  Fin.sum_univ_two f

private noncomputable def rankOneVector : Index 0 → ℚ_[3] := fun _ => 1

private lemma rankOneVector_nonisotropic :
    rankOneVector ⬝ᵥ (splitForm ℚ_[3] 0 *ᵥ rankOneVector) ≠ 0 := by
  rw [splitForm_two]
  norm_num [Matrix.mulVec, dotProduct, sum_two, rankOneVector]

private noncomputable abbrev oddRankOne := oddSubgroup ℚ_[3] 0 rankOneVector

private lemma diagonal_data (g : G ℚ_[3] 0) :
    matrix g 0 1 = 0 ∧ matrix g 1 0 = 0 ∧ matrix g 0 0 * matrix g 1 1 = 1 := by
  let A := matrix g
  have hJ : Aᵀ * splitForm ℚ_[3] 0 * A = splitForm ℚ_[3] 0 := g.2
  rw [splitForm_two] at hJ
  have hdet : A.det = 1 := g.1.2
  rw [Matrix.det_fin_two] at hdet
  have h₀₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ_[3] => M 0 0) hJ
  have h₀₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ_[3] => M 0 1) hJ
  have h₁₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ_[3] => M 1 1) hJ
  simp [Matrix.mul_apply, sum_two, Matrix.transpose_apply] at h₀₀ h₀₁ h₁₁
  have hd : A 0 0 * A 1 1 = 1 := by linear_combination (hdet + h₀₁) / 2
  have hn : A 0 0 ≠ 0 := by
    intro h
    simp [h] at hd
  have hd' : A 1 1 ≠ 0 := by
    intro h
    simp [h] at hd
  have hc : A 0 0 * A 1 0 = 0 := by linear_combination h₀₀ / 2
  have hb : A 0 1 * A 1 1 = 0 := by linear_combination h₁₁ / 2
  exact ⟨(mul_eq_zero.mp hb).resolve_right hd', (mul_eq_zero.mp hc).resolve_left hn, hd⟩

private noncomputable def coordinate : G ℚ_[3] 0 →* ℚ_[3] where
  toFun g := matrix g 0 0
  map_one' := Matrix.one_apply_eq 0
  map_mul' g h := by
    change (matrix g * matrix h) 0 0 = _
    simp only [Matrix.mul_apply, sum_two, (diagonal_data g).1, zero_mul, add_zero]

private lemma coordinate_apply (g : G ℚ_[3] 0) :
    coordinate g = matrix g 0 0 := rfl

private lemma coordinate_ne_zero (g : G ℚ_[3] 0) : coordinate g ≠ 0 := by
  intro h
  have hd := (diagonal_data g).2.2
  change matrix g 0 0 = 0 at h
  simp [h] at hd

private lemma odd_eq_one {g : G ℚ_[3] 0} (hg : g ∈ oddRankOne) : g = 1 := by
  have hh : matrix g *ᵥ rankOneVector = rankOneVector := hg
  have h₀ := congrFun hh 0
  have h₁ := congrFun hh 1
  simp [Matrix.mulVec, dotProduct, sum_two, rankOneVector, (diagonal_data g).1,
    (diagonal_data g).2.1] at h₀ h₁
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change matrix g i j = (1 : Matrix (Fin 2) (Fin 2) ℚ_[3]) i j
  fin_cases i <;> fin_cases j <;>
    simp [h₀, h₁, (diagonal_data g).1, (diagonal_data g).2.1]

private noncomputable def torusElement (x : ℚ_[3]) (hx : x ≠ 0) : G ℚ_[3] 0 :=
  ⟨⟨!![x, 0; 0, x⁻¹], by
    change (!![x, 0; 0, x⁻¹] : Matrix (Fin 2) (Fin 2) ℚ_[3]).det = 1
    simp [Matrix.det_fin_two, hx]⟩, by
    change (!![x, 0; 0, x⁻¹] : Matrix (Fin 2) (Fin 2) ℚ_[3])ᵀ * splitForm ℚ_[3] 0 *
        !![x, 0; 0, x⁻¹] = splitForm ℚ_[3] 0
    rw [splitForm_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, sum_two, hx]⟩

private lemma diagonal_coordinate (g : G ℚ_[3] 0) : torusElement (coordinate g) (coordinate_ne_zero g) = g := by
  have hb := (diagonal_data g).1
  have hc := (diagonal_data g).2.1
  have hd := (diagonal_data g).2.2
  have hd' : (matrix g 0 0)⁻¹ = matrix g 1 1 :=
    inv_eq_of_mul_eq_one_right hd
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change (!![coordinate g, 0; 0, (coordinate g)⁻¹] : Matrix (Fin 2) (Fin 2) ℚ_[3]) i j =
    matrix g i j
  fin_cases i <;> fin_cases j <;> simp [coordinate_apply, hb, hc, hd']

private lemma continuous_coordinate : Continuous (coordinate : G ℚ_[3] 0 → ℚ_[3]) := by
  change Continuous fun g : G ℚ_[3] 0 => matrix g 0 0
  exact (continuous_apply 0).comp
    (Matrix.SpecialLinearGroup.continuous_apply Subtype.val continuous_subtype_val 0)

private noncomputable def maximalCompact : Subgroup (G ℚ_[3] 0) where
  carrier := {g | ‖coordinate g‖ = 1}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change ‖coordinate g‖ = 1 at hg
    change ‖coordinate h‖ = 1 at hh
    change ‖coordinate (g * h)‖ = 1
    rw [map_mul, norm_mul, hg, hh, mul_one]
  inv_mem' := by
    intro g hg
    change ‖coordinate g‖ = 1 at hg
    change ‖coordinate (g⁻¹)‖ = 1
    rw [map_inv, norm_inv, hg, inv_one]

private lemma maximalCompact_open : IsOpen (maximalCompact : Set (G ℚ_[3] 0)) := by
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  change ‖coordinate g‖ = 1 at hg
  refine Filter.mem_of_superset (continuous_coordinate.continuousAt
    (Metric.ball_mem_nhds (coordinate g) zero_lt_one)) ?_
  intro h hh
  change dist (coordinate h) (coordinate g) < 1 at hh
  rw [dist_eq_norm, ← hg] at hh
  exact (Padic.norm_eq_of_norm_sub_lt_right hh).trans hg

private lemma norm_ne_zero_of_eq_one {x : ℚ_[3]} (hx : ‖x‖ = 1) : x ≠ 0 := by
  intro h
  simp [h] at hx

private lemma maximalCompact_compact : IsCompact (maximalCompact : Set (G ℚ_[3] 0)) := by
  let S := {x : ℚ_[3] // ‖x‖ = 1}
  let d (x : S) : G ℚ_[3] 0 := torusElement x.1 (norm_ne_zero_of_eq_one x.2)
  have hs : IsCompact {x : ℚ_[3] | ‖x‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using
      (isCompact_sphere (0 : ℚ_[3]) 1)
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  have hd : Continuous d := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr
    change Continuous fun x : S => (!![x.1, 0; 0, (x.1)⁻¹] : Matrix (Fin 2) (Fin 2) ℚ_[3])
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact continuous_subtype_val
    · exact continuous_const
    · exact continuous_const
    · exact continuous_subtype_val.inv₀ fun x => norm_ne_zero_of_eq_one x.2
  have hr : Set.range d = (maximalCompact : Set (G ℚ_[3] 0)) := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hg
      exact ⟨⟨coordinate g, hg⟩, diagonal_coordinate g⟩
  rw [← hr]
  exact isCompact_range hd

private lemma norm_normalize (x : ℚ_[3]) (hx : x ≠ 0) :
    ‖x * (3 : ℚ_[3]) ^ (-x.valuation)‖ = 1 := by
  have hp : ‖(3 : ℚ_[3]) ^ (-x.valuation)‖ = (3 : ℝ) ^ x.valuation := by
    simpa only [Nat.cast_ofNat, neg_neg] using (Padic.norm_p_zpow (p := 3) (-x.valuation))
  have hxnorm : ‖x‖ = (3 : ℝ) ^ (-x.valuation) := by
    simpa only [Nat.cast_ofNat] using Padic.norm_eq_zpow_neg_valuation hx
  rw [norm_mul, hp, hxnorm, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]

private noncomputable def normalizedUnit (g : G ℚ_[3] 0) : ℤ_[3] :=
  ⟨coordinate g * (3 : ℚ_[3]) ^ (-(coordinate g).valuation),
    (norm_normalize _ (coordinate_ne_zero g)).le⟩

private noncomputable def normalizedHom : G ℚ_[3] 0 →* ℤ_[3] where
  toFun := normalizedUnit
  map_one' := by
    apply Subtype.coe_injective
    change coordinate 1 * (3 : ℚ_[3]) ^ (-(coordinate 1).valuation) = 1
    simp [Padic.valuation_one]
  map_mul' g h := by
    apply Subtype.coe_injective
    change coordinate (g * h) * (3 : ℚ_[3]) ^ (-(coordinate (g * h)).valuation) =
      (coordinate g * (3 : ℚ_[3]) ^ (-(coordinate g).valuation)) *
        (coordinate h * (3 : ℚ_[3]) ^ (-(coordinate h).valuation))
    rw [map_mul, Padic.valuation_mul (coordinate_ne_zero g) (coordinate_ne_zero h),
      neg_add, zpow_add₀ (by norm_num : (3 : ℚ_[3]) ≠ 0)]
    ac_rfl

private noncomputable def residue : G ℚ_[3] 0 →* ZMod 3 :=
  PadicInt.toZMod.toMonoidHom.comp normalizedHom

private lemma residue_ne_zero (g : G ℚ_[3] 0) : residue g ≠ 0 := by
  intro h
  have hh := congrArg (fun x : ZMod 3 => x * residue g⁻¹) h
  rw [zero_mul, ← map_mul, mul_inv_cancel, map_one] at hh
  exact one_ne_zero hh

private noncomputable def residueSign (x : ZMod 3) : ℂ := if x = 1 then 1 else -1

private lemma residueSign_mul (x y : ZMod 3) (hx : x ≠ 0) (hy : y ≠ 0) :
    residueSign (x * y) = residueSign x * residueSign y := by
  have h (z : ZMod 3) (hz : z ≠ 0) : z = 1 ∨ z = -1 := by
    have hh : z ^ 2 = 1 := ZMod.pow_card_sub_one_eq_one hz
    exact sq_eq_one_iff.mp hh
  have hne : (-1 : ZMod 3) ≠ 1 := by decide
  rcases h x hx with rfl | rfl <;> rcases h y hy with rfl | rfl <;>
    simp [residueSign, hne]

private noncomputable def ρ : Representation ℂ (G ℚ_[3] 0) ℂ where
  toFun g := residueSign (residue g) • LinearMap.id
  map_one' := by
    change residueSign (residue 1) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = LinearMap.id
    simp [residueSign]
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    change residueSign (residue (g * h)) * z = residueSign (residue g) * (residueSign (residue h) * z)
    rw [map_mul, residueSign_mul _ _ (residue_ne_zero g) (residue_ne_zero h), mul_assoc]

private lemma normalized_eq {g : G ℚ_[3] 0} (h : ‖coordinate g‖ = 1) :
    (normalizedHom g : ℚ_[3]) = coordinate g := by
  have he := (Padic.norm_eq_zpow_neg_valuation (coordinate_ne_zero g)).symm.trans h
  have hv : -(coordinate g).valuation = 0 := by
    apply (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num))
    simpa only [Nat.cast_ofNat, zpow_zero] using he
  change coordinate g * (3 : ℚ_[3]) ^ (-(coordinate g).valuation) = _
  rw [hv, zpow_zero, mul_one]

private lemma residue_eq_one {g : G ℚ_[3] 0} (hg : ‖coordinate g - 1‖ < 1) :
    residue g = 1 := by
  have hu : ‖coordinate g‖ = 1 :=
    (Padic.norm_eq_of_norm_sub_lt_right (by simpa only [norm_one] using hg)).trans norm_one
  have hk : normalizedHom g - 1 ∈ RingHom.ker (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits,
      PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one, normalized_eq hu]
    exact hg
  have hh := RingHom.mem_ker.mp hk
  rw [map_sub, map_one, sub_eq_zero] at hh
  exact hh

private lemma residue_kernel_open : IsOpen ((residue.ker : Subgroup (G ℚ_[3] 0)) : Set (G ℚ_[3] 0)) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have ho : IsOpen (coordinate ⁻¹' Metric.ball (1 : ℚ_[3]) 1) :=
    Metric.isOpen_ball.preimage continuous_coordinate
  refine Filter.mem_of_superset (ho.mem_nhds (by simp [Metric.mem_ball])) ?_
  intro g hg
  exact residue_eq_one (by simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hg)

private lemma line_irreducible {A : Type*} [Group A] (r : Representation ℂ A ℂ) :
    r.IsIrreducible := by
  have : Nontrivial (Subrepresentation r) :=
    nontrivial_of_ne ⊥ ⊤ fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)
  refine ⟨fun W => ?_⟩
  rcases eq_bot_or_eq_top W.toSubmodule with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · exact Or.inr (Subrepresentation.toSubmodule_injective h)

private lemma admissible_rep : Admissible ρ := by
  refine ⟨fun z => ⟨residue.ker, residue_kernel_open, ?_⟩, fun _ _ _ => inferInstance⟩
  intro g hg
  have hh : residue g = 1 := hg
  simp [ρ, residueSign, hh]

private lemma admissible_restriction : Admissible (ρ.comp (oddRankOne).subtype) := by
  refine ⟨fun z => ⟨⊤, isOpen_univ, ?_⟩, fun _ _ _ => inferInstance⟩
  intro g _
  change ρ g.1 z = z
  simp only [odd_eq_one g.2, ρ.map_one, Module.End.one_apply]

private lemma residue_negative : residue (torusElement (-1) (by norm_num)) = -1 := by
  let g := torusElement (-1) (by norm_num)
  have hc : coordinate g = -1 := rfl
  have hn : ‖coordinate g‖ = 1 := by rw [hc, norm_neg, norm_one]
  have hh : normalizedHom g = -1 := by
    apply Subtype.coe_injective
    change (normalizedHom g : ℚ_[3]) = ((-1 : ℤ_[3]) : ℚ_[3])
    rw [normalized_eq hn, hc, PadicInt.coe_neg, PadicInt.coe_one]
  change PadicInt.toZMod (normalizedHom g) = -1
  rw [hh, map_neg, map_one]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109620.main) := by
  intro h
  have hK := h 3 ℚ_[3] 0 rankOneVector rankOneVector_nonisotropic ℂ ρ maximalCompact
    maximalCompact_compact maximalCompact_open (line_irreducible _) admissible_rep
    (line_irreducible _) admissible_restriction
  have hi : (1 : ℂ) ∈ Representation.invariants
      (ρ.comp (maximalCompact ⊓ oddRankOne).subtype) := by
    apply (Representation.mem_invariants _ _).2
    intro g
    change ρ g.1 1 = 1
    simp only [odd_eq_one g.2.2, ρ.map_one, Module.End.one_apply]
  have hn : Nontrivial (Representation.invariants
      (ρ.comp (maximalCompact ⊓ oddRankOne).subtype)) :=
    nontrivial_of_ne (⟨1, hi⟩) 0 (fun he => one_ne_zero (congrArg Subtype.val he))
  obtain ⟨v, hv⟩ := @exists_ne _ (hK hn)
    (0 : Representation.invariants (ρ.comp maximalCompact.subtype))
  let g : maximalCompact := ⟨torusElement (-1) (by norm_num), by
    change ‖(-1 : ℚ_[3])‖ = 1
    rw [norm_neg, norm_one]⟩
  have hh := (Representation.mem_invariants _ _).1 v.2 g
  change ρ (torusElement (-1) (by norm_num)) v.1 = v.1 at hh
  have hs : (-1 : ZMod 3) ≠ 1 := by decide
  have hneg : -v.1 = v.1 := by simpa [ρ, residueSign, residue_negative, hs] using hh
  have hz : v.1 = 0 := by linear_combination hneg / (-2)
  exact hv (Subtype.ext hz)
