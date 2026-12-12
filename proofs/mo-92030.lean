import OMAStatements.S_mo_92030

open OMA.S_mo_92030
open scoped BigOperators

local instance (priority := 100) {A : Type*} [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing

section

variable {K L I H A : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype I]
  [Ring A] [Algebra K A]

private theorem dividedPower_one (x : A) : dividedPower (K := K) x 1 = x := by
  simp [dividedPower]

private theorem map_dividedPower {B : Type*} [Ring B] [Algebra K B]
    (f : A →ₐ[K] B) (x : A) (n : ℕ) :
    f (dividedPower (K := K) x n) = dividedPower (K := K) (f x) n := by
  simp [dividedPower]

private theorem map_bracket_coordinates (b : Module.Basis I K L) (f : L →ₗ[K] A) (i j : I) :
    f ⁅b i, b j⁆ = ∑ k, b.repr ⁅b i, b j⁆ k • f (b k) := by
  conv_lhs => rw [← b.sum_repr ⁅b i, b j⁆]
  simp only [map_sum, map_smul]

private theorem image_relations (b : Module.Basis I K L) (f : L →ₗ⁅K⁆ A) :
    Relations b (fun i => dividedPower (K := K) (f (b i))) := by
  constructor
  · intro i n
    exact congrArg (fun y => dividedPower (K := K) y n) (dividedPower_one (f (b i))).symm
  · intro i j
    simp only [dividedPower_one]
    rw [← LieRing.of_associative_ring_bracket, ← f.map_lie]
    exact map_bracket_coordinates b f.toLinearMap i j

/-- The basis extension respects all brackets by bilinearity. -/
private noncomputable def extendOnBasis (b : Module.Basis I K L) (x : I → ℕ → A)
    (hx : Relations b x) :
    L →ₗ⁅K⁆ A where
  toLinearMap := b.constr K (fun i => x i 1)
  map_lie' := by
    let f : L →ₗ[K] A := b.constr K (fun i => x i 1)
    have hf (i : I) : f (b i) = x i 1 := b.constr_basis K _ i
    have h (i j : I) : f ⁅b i, b j⁆ = ⁅f (b i), f (b j)⁆ := by
      rw [map_bracket_coordinates b f, LieRing.of_associative_ring_bracket]
      simpa only [hf] using (hx.2 i j).symm
    intro y z
    change f ⁅y, z⁆ = ⁅f y, f z⁆
    rw [← b.sum_repr y, ← b.sum_repr z]
    simp only [map_sum, map_smul]
    simp only [sum_lie_sum, smul_lie, lie_smul, map_sum, map_smul, h]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [LieAlgebra.lie_smul, smul_comm]

omit [Fintype I] in
/-- A derivation that diagonalizes on the basis acts diagonally on its coordinates. -/
private theorem coord_derivation (b : Module.Basis I K L) (d : LieDerivation K L L)
    (w : I → K) (eig : ∀ i, d (b i) = w i • b i) (k : I) :
    (b.coord k).comp d.toLinearMap = w k • b.coord k := by
  classical
  apply b.ext
  intro l
  change b.coord k (d (b l)) = w k • b.coord k (b l)
  rw [eig, map_smul]
  by_cases hk : l = k
  · subst l
    rfl
  · simp [Module.Basis.coord_apply, hk]

omit [Fintype I] in
/-- A bracket coordinate vanishes when its weight differs from the sum of the source weights. -/
private theorem off_weight_coeff (b : Module.Basis I K L) (d : H → LieDerivation K L L)
    (w : I ↪ (H → K)) (eig : ∀ h i, d h (b i) = w i h • b i) (i j k : I)
    (hne : w k ≠ w i + w j) : b.repr ⁅b i, b j⁆ k = 0 := by
  by_contra hc
  apply hne
  funext h
  have hbr : d h ⁅b i, b j⁆ = (w i h + w j h) • ⁅b i, b j⁆ := by
    rw [(d h).apply_lie_eq_add, eig h j, eig h i, lie_smul, smul_lie, add_smul, add_comm]
  have hcoord := DFunLike.congr_fun
    (coord_derivation b (d h) (fun l => w l h) (eig h) k) ⁅b i, b j⁆
  change b.coord k (d h ⁅b i, b j⁆) = w k h • b.coord k ⁅b i, b j⁆ at hcoord
  rw [hbr, map_smul] at hcoord
  exact mul_right_cancel₀ hc hcoord.symm

private theorem rootRelations_iff (b : Module.Basis I K L) (d : H → LieDerivation K L L)
    (w : I ↪ (H → K)) (eig : ∀ h i, d h (b i) = w i h • b i) (x : I → ℕ → A) :
    RootRelations b w x ↔ Relations b x := by
  classical
  have hroot (i j : I) : rootBracket b w x i j = ∑ k, b.repr ⁅b i, b j⁆ k • x k 1 := by
    by_cases hw : ∃ k, w k = w i + w j
    · simp only [rootBracket, dif_pos hw]
      symm
      refine Finset.sum_eq_single hw.choose ?_ (by simp)
      intro k _ hk
      have hn (he : w k = w i + w j) : False :=
        hk (w.injective (he.trans hw.choose_spec.symm))
      rw [off_weight_coeff b d w eig i j k hn, zero_smul]
    · simp only [rootBracket, dif_neg hw]
      symm
      apply Finset.sum_eq_zero
      intro k _
      rw [off_weight_coeff b d w eig i j k (fun he => hw ⟨k, he⟩), zero_smul]
  simp only [RootRelations, Relations, hroot]

end

theorem OMA.solution : type_of% @OMA.S_mo_92030.main := by
  intro K L I H _ _ _ _ _ b d w eig
  simp only [rootRelations_iff b d w eig]
  refine ⟨image_relations b (UniversalEnvelopingAlgebra.ι K), ?_⟩
  intro A _ _ x
  constructor
  · intro hx
    let g := extendOnBasis b x hx
    have hg (i : I) : g (b i) = x i 1 := b.constr_basis K _ i
    refine ⟨UniversalEnvelopingAlgebra.lift K g, ?_, ?_⟩
    · intro i n
      rw [map_dividedPower, UniversalEnvelopingAlgebra.lift_ι_apply, hg, hx.1 i n]
    · intro f hf
      apply (UniversalEnvelopingAlgebra.lift_unique K g f).mp
      funext y
      have he :
          f.toLinearMap.comp (UniversalEnvelopingAlgebra.ι K).toLinearMap = g.toLinearMap := by
        apply b.ext
        intro i
        have hi := hf i 1
        rw [dividedPower_one] at hi
        exact hi.trans (hg i).symm
      exact DFunLike.congr_fun he y
  · rintro ⟨f, hf, _⟩
    let g : L →ₗ⁅K⁆ A := (f : UniversalEnvelopingAlgebra K L →ₗ⁅K⁆ A).comp
      (UniversalEnvelopingAlgebra.ι K)
    have he : (fun i n => dividedPower (K := K) (g (b i)) n) = x := by
      funext i n
      change dividedPower (K := K) (f (UniversalEnvelopingAlgebra.ι K (b i))) n = x i n
      rw [← map_dividedPower]
      exact hf i n
    rw [← he]
    exact image_relations b g
