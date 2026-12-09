import OMAStatements.S_mo_141340

open OMA.S_mo_141340
open Polynomial Module LinearMap
open scoped BigOperators

namespace OMA.S_mo_141340

private noncomputable def orderLinearMap (ℓ : ℕ) [Fact ℓ.Prime] (f : Polynomial ℤ_[ℓ]) :
    AdjoinRoot f →ₗ[ℤ_[ℓ]] RationalOrder ℓ f where
  toFun := integralOrderMap ℓ f
  map_add' := (integralOrderMap ℓ f).map_add
  map_smul' a z := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    exact AdjoinRoot.map_of (algebraMap ℤ_[ℓ] ℚ_[ℓ]) f _ _ a

private theorem order_eq_span (ℓ : ℕ) [Fact ℓ.Prime] (f : Polynomial ℤ_[ℓ]) (hf : f.Monic) :
    IntegralPart ℓ f =
      (Submodule.span ℤ_[ℓ]
        (Set.range (AdjoinRoot.powerBasis' (hf.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]))).basis) :
        Set (RationalOrder ℓ f)) := by
  let fQ := f.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  let b := (AdjoinRoot.powerBasis' hf).basis
  let bQ := (AdjoinRoot.powerBasis' (g := fQ) (hf.map _)).basis
  have hdeg : fQ.natDegree = f.natDegree := hf.natDegree_map _
  have hb : Set.range ((orderLinearMap ℓ f) ∘ b) = Set.range bQ := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i.cast hdeg.symm, ?_⟩
      change _ = orderLinearMap ℓ f (b i)
      dsimp only [bQ, b]
      rw [PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow]
      change AdjoinRoot.root fQ ^ (i : ℕ) = integralOrderMap ℓ f (AdjoinRoot.root f ^ (i : ℕ))
      simp [integralOrderMap, fQ]
    · rintro ⟨i, rfl⟩
      refine ⟨i.cast hdeg, ?_⟩
      change orderLinearMap ℓ f (b _) = bQ i
      dsimp only [bQ, b]
      rw [PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow]
      change integralOrderMap ℓ f (AdjoinRoot.root f ^ (i : ℕ)) = AdjoinRoot.root fQ ^ (i : ℕ)
      simp [integralOrderMap, fQ]
  change ((orderLinearMap ℓ f).range : Set (RationalOrder ℓ f)) =
    (Submodule.span ℤ_[ℓ] (Set.range bQ) : Set (RationalOrder ℓ f))
  rw [← hb, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]

private noncomputable def coefficientPairing {K : Type*} [Field K] {V : Type*}
    [CommRing V] [Algebra K V] (c : V →ₗ[K] K) : LinearMap.BilinForm K V :=
  LinearMap.mk₂ K (fun x y => c (x * y))
    (by intro x y z; rw [add_mul, map_add])
    (by intro r x y; rw [smul_mul_assoc, map_smul])
    (by intro x y z; rw [mul_add, map_add])
    (by intro r x y; rw [mul_smul_comm, map_smul])

private theorem coordinates_of_triangular_pairing {R K V : Type*} [CommRing R] [Field K]
    [Algebra R K] [AddCommGroup V] [Module K V]
    {d : ℕ} (B : LinearMap.BilinForm K V) (b : Basis (Fin d) K V) (w : Fin d → V)
    (P : Submodule R K)
    (hint : ∀ i j, B (b i) (w j) ∈ (1 : Submodule R K))
    (hdiag : ∀ j, B (b j) (w j) = 1)
    (hzero : ∀ i j, i < j → B (b i) (w j) = 0)
    {x : V} (hx : ∀ j, B x (w j) ∈ P) :
    ∀ j, b.repr x j ∈ P := by
  classical
  have hcoord : ∀ k : ℕ, ∀ j : Fin d, d - j.val = k → b.repr x j ∈ P := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj
      let term (i : Fin d) := b.repr x i * B (b i) (w j)
      have hs : ∑ i, term i = B x (w j) := by
        calc
          _ = B.flip (w j) (∑ i, b.repr x i • b i) := by
            simp only [map_sum, map_smul, LinearMap.BilinForm.flip_apply, term, smul_eq_mul]
          _ = _ := by rw [b.sum_repr, LinearMap.BilinForm.flip_apply]
      have ho : (∑ i ∈ Finset.univ.erase j, term i) ∈ P := by
        refine Submodule.sum_mem P fun i hi => ?_
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with hlt | hgt
        · simp [term, hzero i j hlt]
        · have hi' : b.repr x i ∈ P :=
            ih (d - i.val) (by
              have h1 := i.isLt
              have h2 : j.val < i.val := hgt
              omega) i rfl
          obtain ⟨a, ha⟩ := Submodule.mem_one.mp (hint i j)
          simpa only [term, ← ha, mul_comm (b.repr x i), ← Algebra.smul_def] using P.smul_mem a hi'
      have hsum : (∑ i, term i) ∈ P := hs ▸ hx j
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hsum
      simpa [term, hdiag] using P.sub_mem hsum ho
  exact fun j => hcoord (d - j.val) j rfl

end OMA.S_mo_141340

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_141340.main := by
  intro ℓ _ f hf hd m b Λ hcontain hstable v
  classical
  let R := ℤ_[ℓ]
  let K := ℚ_[ℓ]
  let fQ := f.map (algebraMap R K)
  let V := RationalOrder ℓ f
  have hfQ : fQ.Monic := hf.map _
  let d := fQ.natDegree
  have hd' : 0 < d := by
    change 0 < (f.map (algebraMap R K)).natDegree
    rwa [hf.natDegree_map]
  let q := AdjoinRoot.root fQ
  let pb := AdjoinRoot.powerBasis' hfQ
  let jtop : Fin d := ⟨d - 1, by omega⟩
  let basis : Basis (Fin d) K V := pb.basis
  let c : V →ₗ[K] K := basis.coord jtop
  let B := coefficientPairing c
  have hB (x y : V) : B x y = c (x * y) := rfl
  have hc (z : V) : c z = basis.repr z jtop := rfl
  let w (j : Fin d) : V := q ^ (d - 1 - j.val)
  have hpower (i : Fin d) : basis i = q ^ i.val := pb.basis_eq_pow i
  have horder : ∀ z : V, z ∈ IntegralPart ℓ f ↔
      ∀ i, basis.repr z i ∈ (1 : Submodule R K) := by
    intro z
    rw [order_eq_span ℓ f hf]
    change z ∈ Submodule.span R (Set.range basis) ↔ _
    rw [basis.mem_span_iff_repr_mem R]
    simp only [Submodule.mem_one, Set.mem_range]
  have hmul {x y : V} (hx : x ∈ IntegralPart ℓ f) (hy : y ∈ IntegralPart ℓ f) :
      x * y ∈ IntegralPart ℓ f := by
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, (integralOrderMap ℓ f).map_mul a b⟩
  have hrootPow (k : ℕ) : q ^ k ∈ IntegralPart ℓ f := by
    refine ⟨AdjoinRoot.root f ^ k, ?_⟩
    simp [integralOrderMap, q, fQ, R, K]
  have hint (i j : Fin d) : B (basis i) (w j) ∈ (1 : Submodule R K) := by
    rw [hB, hc, hpower]
    exact (horder _).mp (hmul (hrootPow _) (hrootPow _)) jtop
  have hdiag (j : Fin d) : B (basis j) (w j) = 1 := by
    rw [hB, hpower]
    change c (q ^ j.val * q ^ (d - 1 - j.val)) = 1
    rw [← pow_add, show j.val + (d - 1 - j.val) = jtop.val by
      dsimp [jtop]
      have := j.isLt
      omega, ← hpower jtop, hc, Basis.repr_self, Finsupp.single_eq_same]
  have hzero (i j : Fin d) (hij : i < j) : B (basis i) (w j) = 0 := by
    have hij' : i.val < j.val := hij
    have hj := j.isLt
    let k : Fin d := ⟨i.val + (d - 1 - j.val), by omega⟩
    have hk : k ≠ jtop := by
      intro he
      have he' := congrArg Fin.val he
      change i.val + (d - 1 - j.val) = d - 1 at he'
      omega
    rw [hB, hpower]
    change c (q ^ i.val * q ^ (d - 1 - j.val)) = 0
    rw [← pow_add]
    change c (q ^ k.val) = 0
    rw [← hpower k, hc, Basis.repr_self, Finsupp.single_eq_of_ne hk.symm]
  have hsymm : B.IsSymm := by
    constructor
    intro x y
    simp [hB, mul_comm]
  let : FiniteDimensional K V := basis.finiteDimensional_of_finite
  have hnondeg : B.Nondegenerate := by
    apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    have hvals := coordinates_of_triangular_pairing B basis w (⊥ : Submodule R K)
      hint hdiag hzero (x := x) (fun j => by simp [hx])
    apply basis.repr.injective
    ext j
    simpa using hvals j
  have hdualOrder (x : V) :
      x ∈ IntegralPart ℓ f ↔ ∀ r ∈ IntegralPart ℓ f, B x r ∈ (1 : Submodule R K) := by
    constructor
    · intro hx r hr
      exact (horder _).mp (hmul hx hr) jtop
    · intro hx
      exact (horder x).mpr (coordinates_of_triangular_pairing B basis w
        (1 : Submodule R K) hint hdiag hzero (fun j => hx (w j) (hrootPow _)))
  have hdualLattice (x : V) : x ∈ B.dualSubmodule Λ ↔
      ∀ y ∈ Λ, x * y ∈ IntegralPart ℓ f := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    constructor
    · intro hx y hy
      apply (hdualOrder (x * y)).mpr
      intro r hr
      have hh := hx (r * y) (hstable r hr y hy)
      simpa only [hB, mul_assoc, mul_comm y r] using hh
    · intro hx y hy
      exact (horder _).mp (hx y hy) jtop
  have hbidual : B.dualSubmodule (B.dualSubmodule Λ) = Λ :=
    B.dualSubmodule_dualSubmodule_of_basis hnondeg hsymm b
  constructor
  · intro hv x hx
    exact hx v hv
  · intro hv
    rw [← hbidual, LinearMap.BilinForm.mem_dualSubmodule]
    intro x hx
    rw [hsymm.eq]
    exact (horder _).mp (hv x ((hdualLattice x).mp hx)) jtop

