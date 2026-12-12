import OMAStatements.S_mo_92030

open OMA.S_mo_92030
open scoped BigOperators

namespace OMA.P_mo_92030

variable {K L I H A : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable [Fintype I] [Ring A] [Algebra K A]

theorem dividedPower_one (a : A) : dividedPower (K := K) a 1 = a := by
  simp [dividedPower]

theorem map_dividedPower {B : Type*} [Ring B] [Algebra K B]
    (f : A →ₐ[K] B) (a : A) (n : ℕ) :
    f (dividedPower (K := K) a n) = dividedPower (K := K) (f a) n := by
  rw [dividedPower, dividedPower, map_smul, map_pow]

theorem rootBracket_eq_sum (b : Module.Basis I K L)
    (d : H → LieDerivation K L L) (weight : I ↪ (H → K))
    (hd : ∀ h i, d h (b i) = weight i h • b i)
    (x : I → ℕ → A) (i j : I) :
    rootBracket b weight x i j = ∑ k, b.repr ⁅b i, b j⁆ k • x k 1 := by
  classical
  have coeff (k : I) (hk : weight k ≠ weight i + weight j) :
      b.repr ⁅b i, b j⁆ k = 0 := by
    by_contra hn
    apply hk
    funext h
    have eigen : d h ⁅b i, b j⁆ = (weight i h + weight j h) • ⁅b i, b j⁆ := by
      rw [LieDerivation.apply_lie_eq_add, hd, hd, lie_smul, smul_lie, add_comm, add_smul]
    have coord (v : L) : b.repr (d h v) k = weight k h * b.repr v k := by
      let coordMap : L →ₗ[K] K := (Finsupp.lapply k).comp b.repr.toLinearMap
      have heq : coordMap.comp (d h).toLinearMap = weight k h • coordMap := by
        apply b.ext
        intro l
        change b.repr (d h (b l)) k = weight k h * b.repr (b l) k
        by_cases hl : l = k
        · subst l
          simp [hd]
        · simp [hd, Module.Basis.repr_self_apply, hl]
      exact LinearMap.congr_fun heq v
    have eq := congrArg (fun v => b.repr v k) eigen
    change b.repr (d h ⁅b i, b j⁆) k =
      b.repr ((weight i h + weight j h) • ⁅b i, b j⁆) k at eq
    rw [coord, map_smul, Finsupp.smul_apply, smul_eq_mul] at eq
    exact mul_right_cancel₀ hn eq
  unfold rootBracket
  split
  next hex =>
    symm
    apply Finset.sum_eq_single hex.choose
    · intro k _ hk
      rw [coeff k (fun hw => hk (weight.injective (hw.trans hex.choose_spec.symm))), zero_smul]
    · simp
  next hex =>
    symm
    exact Finset.sum_eq_zero fun k _ => by
      rw [coeff k (fun hw => hex ⟨k, hw⟩), zero_smul]

theorem extension (b : Module.Basis I K L) (x : I → ℕ → A)
    (hx : Relations b x) :
    ∃! f : UniversalEnvelopingAlgebra K L →ₐ[K] A,
      ∀ i n, f (dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i)) n) = x i n := by
  classical
  letI := LieRing.ofAssociativeRing (A := A)
  letI := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra K L)
  let g : L →ₗ[K] A := b.constr K (fun i => x i 1)
  have hg (i : I) : g (b i) = x i 1 := b.constr_basis _ _ _
  have gsum (v : L) : g v = ∑ i, b.repr v i • x i 1 := by
    simp only [g, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply]
  have hpair (i j : I) : g ⁅b i, b j⁆ = ⁅g (b i), g (b j)⁆ := by
    rw [gsum, hg, hg, LieRing.of_associative_ring_bracket]
    exact (hx.2 i j).symm
  let l : L →ₗ⁅K⁆ A :=
    { g with
      map_lie' := fun {u v} => by
        change g ⁅u, v⁆ = ⁅g u, g v⁆
        rw [← b.sum_repr u, ← b.sum_repr v]
        simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, hpair]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lie_smul (b.repr v j)]
        exact smul_comm _ _ _ }
  let f := UniversalEnvelopingAlgebra.lift K l
  have hf (i : I) : f (UniversalEnvelopingAlgebra.ι K (b i)) = x i 1 :=
    (UniversalEnvelopingAlgebra.lift_ι_apply K l (b i)).trans (hg i)
  refine ⟨f, fun i n => ?_, fun y hy => ?_⟩
  · rw [map_dividedPower, hf, ← hx.1]
  · apply (UniversalEnvelopingAlgebra.lift_unique K l y).mp
    have heq : y.toLinearMap.comp (UniversalEnvelopingAlgebra.ι K).toLinearMap = g := by
      apply b.ext
      intro i
      have hi := hy i 1
      simp only [dividedPower_one] at hi
      exact hi.trans (hg i).symm
    exact funext (LinearMap.congr_fun heq)

end OMA.P_mo_92030

open OMA.P_mo_92030

theorem OMA.solution : type_of% @OMA.S_mo_92030.main := by
  classical
  intro K L I H _ _ _ _ _ b d weight hd
  letI := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra K L)
  let ι := UniversalEnvelopingAlgebra.ι K (L := L)
  have canonical : RootRelations b weight (fun i => dividedPower (K := K) (ι (b i))) := by
    constructor
    · intro i n
      simp only [dividedPower_one]
    · intro i j
      rw [rootBracket_eq_sum b d weight hd]
      simp only [dividedPower_one]
      change ⁅ι (b i), ι (b j)⁆ = ∑ k, b.repr ⁅b i, b j⁆ k • ι (b k)
      rw [← ι.map_lie]
      symm
      simpa only [map_sum, map_smul] using congrArg ι (b.sum_repr ⁅b i, b j⁆)
  refine ⟨canonical, ?_⟩
  intro A _ _ x
  constructor
  · intro hx
    apply extension b x
    refine ⟨hx.1, fun i j => ?_⟩
    rw [← rootBracket_eq_sum b d weight hd]
    exact hx.2 i j
  · rintro ⟨f, hf, _⟩
    have hgen (i : I) : f (ι (b i)) = x i 1 := by
      simpa only [dividedPower_one] using hf i 1
    constructor
    · intro i n
      rw [← hf i n, map_dividedPower, hgen]
    · intro i j
      have hc := canonical.2 i j
      rw [rootBracket_eq_sum b d weight hd] at hc
      simp only [dividedPower_one] at hc
      have hmap := congrArg f hc
      simp only [map_sub, map_mul, map_sum, map_smul, hgen] at hmap
      rw [rootBracket_eq_sum b d weight hd]
      exact hmap
