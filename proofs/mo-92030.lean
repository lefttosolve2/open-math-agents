import OMAStatements.S_mo_92030
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators

namespace OMA.X171w8B
open OMA.S_mo_92030

instance (priority := 100) instLRx {A : Type*} [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing

lemma dp_one {K A : Type*} [Field K] [Ring A] [Algebra K A] (x : A) :
    dividedPower (K := K) x 1 = x := by
  simp [dividedPower]

lemma coeff_support {K L I H : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (b : Module.Basis I K L) (d : H → LieDerivation K L L) (weight : I ↪ (H → K))
    (hd : ∀ h i, d h (b i) = weight i h • b i) (i j k : I)
    (hk : b.repr ⁅b i, b j⁆ k ≠ 0) : weight k = weight i + weight j := by
  funext h
  have h1 : d h ⁅b i, b j⁆ = (weight i h + weight j h) • ⁅b i, b j⁆ := by
    rw [LieDerivation.apply_lie_eq_add, hd, hd, lie_smul, smul_lie, add_smul, add_comm]
  have h2 : ((b.coord k).comp (d h : L →ₗ[K] L)) = weight k h • b.coord k := by
    apply b.ext
    intro l
    simp only [LinearMap.comp_apply, LieDerivation.coeFn_coe, LinearMap.smul_apply,
      Module.Basis.coord_apply, smul_eq_mul]
    rw [hd, map_smul, Module.Basis.repr_self]
    by_cases hl : l = k
    · subst hl; simp
    · simp [Finsupp.single_apply, hl, Ne.symm hl]
  have h3 := LinearMap.congr_fun h2 ⁅b i, b j⁆
  simp only [LinearMap.comp_apply, LieDerivation.coeFn_coe, h1, map_smul,
    LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul] at h3
  have h4 : b.repr ⁅b i, b j⁆ k * (weight k h - (weight i h + weight j h)) = 0 := by
    linear_combination -h3
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact absurd h5 hk
  · simpa using sub_eq_zero.mp h5

lemma rootBracket_eq {K L I H A : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype I]
    [Ring A] [Algebra K A]
    (b : Module.Basis I K L) (d : H → LieDerivation K L L) (weight : I ↪ (H → K))
    (hd : ∀ h i, d h (b i) = weight i h • b i) (x : I → ℕ → A) (i j : I) :
    rootBracket b weight x i j = ∑ k, b.repr ⁅b i, b j⁆ k • x k 1 := by
  classical
  unfold rootBracket
  split_ifs with h
  · rw [Finset.sum_eq_single h.choose]
    · intro k _ hk
      by_cases hc : b.repr ⁅b i, b j⁆ k = 0
      · rw [hc, zero_smul]
      · exact absurd (weight.injective ((coeff_support b d weight hd i j k hc).trans
          h.choose_spec.symm)) hk
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hc : b.repr ⁅b i, b j⁆ k = 0
    · rw [hc, zero_smul]
    · exact absurd ⟨k, coeff_support b d weight hd i j k hc⟩ h

lemma root_iff {K L I H A : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype I]
    [Ring A] [Algebra K A]
    (b : Module.Basis I K L) (d : H → LieDerivation K L L) (weight : I ↪ (H → K))
    (hd : ∀ h i, d h (b i) = weight i h • b i) (x : I → ℕ → A) :
    RootRelations b weight x ↔
      ((∀ i n, x i n = dividedPower (K := K) (x i 1) n) ∧
      (∀ i j, x i 1 * x j 1 - x j 1 * x i 1 = ∑ k, b.repr ⁅b i, b j⁆ k • x k 1)) := by
  unfold RootRelations
  simp only [rootBracket_eq b d weight hd]

lemma iota_comm {K L I : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype I]
    (b : Module.Basis I K L) (i j : I) :
    UniversalEnvelopingAlgebra.ι K (b i) * UniversalEnvelopingAlgebra.ι K (b j) -
      UniversalEnvelopingAlgebra.ι K (b j) * UniversalEnvelopingAlgebra.ι K (b i) =
      ∑ k, b.repr ⁅b i, b j⁆ k • UniversalEnvelopingAlgebra.ι K (b k) := by
  rw [← Ring.lie_def, ← LieHom.map_lie]
  conv_lhs => rw [← b.sum_repr ⁅b i, b j⁆]
  rw [map_sum]
  simp only [map_smul]

lemma gen_lie {K L I A : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype I]
    [Ring A] [Algebra K A] (b : Module.Basis I K L) (y : I → A)
    (hy : ∀ i j, y i * y j - y j * y i = ∑ k, b.repr ⁅b i, b j⁆ k • y k)
    (u v : L) : b.constr K y ⁅u, v⁆ = b.constr K y u * b.constr K y v -
      b.constr K y v * b.constr K y u := by
  set g := b.constr K y
  let B1 : L →ₗ[K] L →ₗ[K] A := LinearMap.mk₂ K (fun u v => g ⁅u, v⁆)
    (by intros; simp [add_lie]) (by intros; simp [smul_lie])
    (by intros; simp [lie_add]) (by intros; simp [lie_smul])
  let B2 : L →ₗ[K] L →ₗ[K] A := LinearMap.mk₂ K (fun u v => g u * g v - g v * g u)
    (by intros; simp [add_mul, mul_add]; abel)
    (by intros; simp [smul_sub])
    (by intros; simp [add_mul, mul_add]; abel)
    (by intros; simp [smul_sub])
  have hB : B1 = B2 := by
    apply b.ext; intro i; apply b.ext; intro j
    simp only [B1, B2, LinearMap.mk₂_apply, g, Module.Basis.constr_basis]
    rw [hy]
    conv_lhs => rw [← b.sum_repr ⁅b i, b j⁆]
    rw [map_sum]
    simp only [map_smul, Module.Basis.constr_basis]
  have := LinearMap.congr_fun (LinearMap.congr_fun hB u) v
  simpa [B1, B2] using this

theorem sol : ∀ (K L I H : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Fintype I]
      (b : Module.Basis I K L) (d : H → LieDerivation K L L) (weight : I ↪ (H → K)),
      (∀ h i, d h (b i) = weight i h • b i) →
      RootRelations b weight
        (fun i => dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i))) ∧
      ∀ (A : Type*) [Ring A] [Algebra K A] (x : I → ℕ → A),
        RootRelations b weight x ↔
          ∃! f : UniversalEnvelopingAlgebra K L →ₐ[K] A,
            ∀ i n, f (dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i)) n) = x i n := by
  intro K L I H _ _ _ _ _ b d weight hd
  refine ⟨?_, ?_⟩
  · rw [root_iff b d weight hd]
    refine ⟨fun i n => by simp only [dp_one], fun i j => ?_⟩
    simp only [dp_one]
    exact iota_comm b i j
  · intro A _ _ x
    rw [root_iff b d weight hd]
    constructor
    · rintro ⟨h1, h2⟩
      let G : L →ₗ⁅K⁆ A :=
        { b.constr K (fun i => x i 1) with
          map_lie' := fun {u v} => gen_lie b (fun i => x i 1) h2 u v }
      have hG : ∀ i, G (b i) = x i 1 := fun i => by
        show b.constr K (fun i => x i 1) (b i) = x i 1
        rw [Module.Basis.constr_basis]
      refine ⟨UniversalEnvelopingAlgebra.lift K G, ?_, ?_⟩
      · intro i n
        simp only [dividedPower, map_smul, map_pow, UniversalEnvelopingAlgebra.lift_ι_apply, hG]
        rw [h1 i n, dividedPower]
      · intro f hf
        apply UniversalEnvelopingAlgebra.hom_ext
        have hl : (f.toLinearMap.comp (UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap) =
            ((UniversalEnvelopingAlgebra.lift K G).toLinearMap.comp
              (UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap) := by
          apply b.ext; intro i
          have := hf i 1
          rw [dp_one] at this
          rw [LinearMap.comp_apply, LinearMap.comp_apply]
          erw [this, UniversalEnvelopingAlgebra.lift_ι_apply, hG]
        ext v
        exact LinearMap.congr_fun hl v
    · rintro ⟨f, hf, -⟩
      have hx1 : ∀ i, x i 1 = f (UniversalEnvelopingAlgebra.ι K (b i)) := fun i => by
        rw [← hf i 1, dp_one]
      refine ⟨fun i n => ?_, fun i j => ?_⟩
      · rw [← hf i n, hx1, dividedPower, dividedPower, map_smul, map_pow]
      · simp only [hx1, ← map_mul, ← map_sub, iota_comm, map_sum, map_smul]

end OMA.X171w8B

theorem OMA.solution : type_of% @OMA.S_mo_92030.main := OMA.X171w8B.sol
