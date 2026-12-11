import OMAStatements.S_mo_420960

/- Crux. For every real Lie algebra L, every real Lie automorphism θ of L,
   and every bilinear form g on the negative eigenspace of θ, assume
   g x y = g y x for all tangent vectors x y, and assume
   g ([a,x]) y + g x ([a,y]) = 0 for every a fixed by θ and all tangent
   vectors x y. Then for all tangent vectors x y z w,
   curvaturePairing θ g x y z w = curvaturePairing θ g z w x y. -/

open OMA.S_mo_420960
open scoped BigOperators

namespace OMA

universe u

section

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]
variable (θ : L ≃ₗ⁅ℝ⁆ L)

private theorem bracket_fixed (x y : tangentSpace θ) :
    θ ⁅(x : L), (y : L)⁆ = ⁅(x : L), (y : L)⁆ := by
  have hx : θ (x : L) + (x : L) = 0 := x.property
  have hy : θ (y : L) + (y : L) = 0 := y.property
  rw [LieEquiv.map_lie, eq_neg_of_add_eq_zero_left hx,
    eq_neg_of_add_eq_zero_left hy, neg_lie, lie_neg, neg_neg]

private def triple (x y z : tangentSpace θ) : tangentSpace θ :=
  isotropyAction θ _ (bracket_fixed θ x y) z

private theorem curvature_pair_symm
    (g : LinearMap.BilinForm ℝ (tangentSpace θ))
    (hs : ∀ x y, g x y = g y x)
    (hi : ∀ (a : L) (ha : θ a = a) (x y : tangentSpace θ),
      g (isotropyAction θ a ha x) y + g x (isotropyAction θ a ha y) = 0)
    (x y z w : tangentSpace θ) :
    curvaturePairing θ g x y z w = curvaturePairing θ g z w x y := by
  let T := fun (a b c d : tangentSpace θ) => g (triple θ a b c) d
  have hfirst (a b c d : tangentSpace θ) : T b a c d = -T a b c d := by
    have h : triple θ b a c = -triple θ a b c := by
      apply Subtype.ext
      change ⁅⁅(b : L), (a : L)⁆, (c : L)⁆ = -⁅⁅(a : L), (b : L)⁆, (c : L)⁆
      rw [← lie_skew (b : L) (a : L), neg_lie]
    change g (triple θ b a c) d = -g (triple θ a b c) d
    rw [h, map_neg, LinearMap.neg_apply]
  have hlast (a b c d : tangentSpace θ) : T a b d c = -T a b c d := by
    change g (triple θ a b d) c = -g (triple θ a b c) d
    have h := hi _ (bracket_fixed θ a b) d c
    change g (triple θ a b d) c + g d (triple θ a b c) = 0 at h
    rw [hs d (triple θ a b c)] at h
    exact eq_neg_of_add_eq_zero_left h
  have hcurv (a b c d : tangentSpace θ) : curvaturePairing θ g a b c d = T a b c d := by
    change -T a b d c = T a b c d
    rw [hlast a b c d, neg_neg]
  have hbianchi (a b c d : tangentSpace θ) : T a b c d + T b c a d + T c a b d = 0 := by
    have h : triple θ a b c + triple θ b c a + triple θ c a b = 0 := by
      apply Subtype.ext
      change ⁅⁅(a : L), (b : L)⁆, (c : L)⁆ + ⁅⁅(b : L), (c : L)⁆, (a : L)⁆ +
        ⁅⁅(c : L), (a : L)⁆, (b : L)⁆ = 0
      rw [lie_lie, ← lie_skew ⁅(b : L), (c : L)⁆ (a : L),
        ← lie_skew ⁅(c : L), (a : L)⁆ (b : L), ← lie_skew (c : L) (a : L),
        lie_neg, neg_neg]
      abel
    have hh := congrArg (fun q : tangentSpace θ => g q d) h
    simpa only [T, map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] using hh
  rw [hcurv, hcurv]
  have h₁ := hbianchi x y z w
  rw [hfirst x z y w] at h₁
  have h₂ := hbianchi x y w z
  rw [hlast x y z w, hfirst x w y z] at h₂
  have h₃ := hbianchi x z w y
  rw [hlast x z y w, hfirst x w z y, hlast x w y z] at h₃
  have h₄ := hbianchi y z w x
  rw [hlast y z x w, hlast z w x y, hfirst y w z x, hlast y w x z] at h₄
  linarith only [h₁, h₂, h₃, h₄]

end

private theorem relative_eigenbasis
    {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B g : LinearMap.BilinForm ℝ V)
    (hBs : ∀ x y, B x y = B y x) (hgs : ∀ x y, g x y = g y x)
    (hBp : ∀ x, x ≠ 0 → 0 < B x x) (hgp : ∀ x, x ≠ 0 → 0 < g x x) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
      (μ : Fin (Module.finrank ℝ V) → ℝ),
      (∀ i, 0 ≤ μ i) ∧ ∀ i v, g (b i) v = μ i * B (b i) v := by
  have hBd (x : V) (hx : B x x = 0) : x = 0 := by
    by_contra hn
    exact (ne_of_gt (hBp x hn)) hx
  have hBn : B.Nondegenerate := by
    constructor
    · intro x hx
      exact hBd x (hx x)
    · intro x hx
      exact hBd x (hx x)
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => by simpa using hBs y x
      re_inner_nonneg := fun x => by
        change 0 ≤ B x x
        by_cases hx : x = 0
        · simp [hx]
        · exact (hBp x hx).le
      add_left := fun x y z => by
        change B (x + y) z = B x z + B y z
        rw [map_add, LinearMap.add_apply]
      smul_left := fun x y r => by
        change B (r • x) y = (starRingEnd ℝ r) * B x y
        simp
      definite := hBd }
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  let A : V →ₗ[ℝ] V := (B.toDual hBn).symm.toLinearMap.comp g
  have hA (x y : V) : B (A x) y = g x y :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hBn) (g x) y
  have hAs : A.IsSymmetric := by
    intro x y
    change B (A x) y = B x (A y)
    rw [hA, hBs x (A y), hA, hgs]
  let b := hAs.eigenvectorBasis (n := Module.finrank ℝ V) rfl
  let μ := hAs.eigenvalues (n := Module.finrank ℝ V) rfl
  have hμ (i) : A (b.toBasis i) = μ i • b.toBasis i :=
    hAs.apply_eigenvectorBasis rfl i
  have he (i) (v : V) : g (b.toBasis i) v = μ i * B (b.toBasis i) v := by
    rw [← hA, hμ, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨b.toBasis, μ, ?_, he⟩
  intro i
  have hp := hgp (b.toBasis i) (b.toBasis.ne_zero i)
  rw [he] at hp
  exact (pos_of_mul_pos_left hp (hBp (b.toBasis i) (b.toBasis.ne_zero i)).le).le

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_420960.main := by
  classical
  intro L _ _ _ θ _ hK g hg n x y
  let B : LinearMap.BilinForm ℝ L := -killingForm ℝ L
  have hBs (a b : L) : B a b = B b a :=
    congrArg Neg.neg (LieModule.traceForm_comm ℝ L L a b)
  have hBi (a b c : L) : B ⁅a, b⁆ c = B a ⁅b, c⁆ :=
    congrArg Neg.neg (LieModule.traceForm_apply_lie_apply ℝ L L a b c)
  have hBp (a : L) (ha : a ≠ 0) : 0 < B a a :=
    neg_pos.mpr (hK a ha)
  have hBn (a : L) : 0 ≤ B a a := by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hBp a ha).le

  let Bp := B.restrict (tangentSpace θ)
  have hBps (a b : tangentSpace θ) : Bp a b = Bp b a := hBs a b
  have hBpp (a : tangentSpace θ) (ha : a ≠ 0) : 0 < Bp a a :=
    hBp a (fun h => ha (Subtype.ext h))
  obtain ⟨b, μ, hμ, hb⟩ := OMA.relative_eigenbasis Bp g hBps hg.1 hBpp hg.2.1
  let P : tangentSpace θ →ₗ[ℝ] tangentSpace θ :=
    b.constr ℝ (fun i => Real.sqrt (μ i) • b i)
  have hP (i) : P (b i) = Real.sqrt (μ i) • b i := b.constr_basis ℝ _ i
  have hPP (i) : P (P (b i)) = μ i • b i := by
    rw [hP, map_smul, hP, smul_smul, Real.mul_self_sqrt (hμ i)]

  let D (w : tangentSpace θ) : tangentSpace θ →ₗ[ℝ] L :=
    (-(LieAlgebra.ad ℝ L (w : L))).comp (tangentSpace θ).subtype
  have hD (z w : tangentSpace θ) : D w z = ⁅(z : L), (w : L)⁆ :=
    lie_skew (z : L) (w : L)
  have hcurv (a c z w : tangentSpace θ) :
      curvaturePairing θ g a c z w = B (D c a) (D w (P (P z))) := by
    have hmaps : -(g (OMA.triple θ a c w)) =
        (B (D c a)).comp ((D w).comp (P.comp P)) := by
      apply b.ext
      intro i
      change -(g (OMA.triple θ a c w) (b i)) = B (D c a) (D w (P (P (b i))))
      rw [hg.1 (OMA.triple θ a c w) (b i), hb, hPP, map_smul, map_smul, smul_eq_mul,
        hD, hD]
      change -(μ i * B (b i : L) ⁅⁅(a : L), (c : L)⁆, (w : L)⁆) =
        μ i * B ⁅(a : L), (c : L)⁆ ⁅(b i : L), (w : L)⁆
      rw [hBs (b i : L), hBi, ← lie_skew (w : L) (b i : L), map_neg, mul_neg, neg_neg]
    exact DFunLike.congr_fun hmaps z

  -- Pair symmetry makes brackets from different metric eigenvalues orthogonal.
  have horth (i j) (c w : tangentSpace θ) (hne : μ i ≠ μ j) :
      B (D c (b i)) (D w (b j)) = 0 := by
    have h := OMA.curvature_pair_symm θ g hg.1 hg.2.2 (b i) c (b j) w
    simp only [hcurv, hPP, map_smul, smul_eq_mul] at h
    rw [hBs (D w (b j)) (D c (b i))] at h
    have hz : (μ i - μ j) * B (D c (b i)) (D w (b j)) = 0 := by
      rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

  -- Transfer one square root of the metric operator to the first bracket.
  have hshift (a c z w : tangentSpace θ) :
      B (D c a) (D w (P z)) = B (D c (P a)) (D w z) := by
    have hbasis (i) (v : tangentSpace θ) :
        B (D c (b i)) (D w (P v)) = B (D c (P (b i))) (D w v) := by
      have hmaps : (B (D c (b i))).comp ((D w).comp P) =
          (B (D c (P (b i)))).comp (D w) := by
        apply b.ext
        intro j
        change B (D c (b i)) (D w (P (b j))) = B (D c (P (b i))) (D w (b j))
        simp only [hP, map_smul, LinearMap.smul_apply, smul_eq_mul]
        by_cases heq : μ i = μ j
        · rw [heq]
        · rw [horth i j c w heq, mul_zero, mul_zero]
      exact DFunLike.congr_fun hmaps v
    have hmaps : (B.flip (D w (P z))).comp (D c) =
        (B.flip (D w z)).comp ((D c).comp P) := by
      apply b.ext
      intro i
      exact hbasis i z
    exact DFunLike.congr_fun hmaps a

  let v (i : Fin n) := D (y i) (P (x i))
  have hterm (i j : Fin n) :
      curvaturePairing θ g (x i) (y i) (x j) (y j) = B (v i) (v j) :=
    (hcurv _ _ _ _).trans (hshift _ _ _ _)
  calc
    0 ≤ B (∑ i, v i) (∑ i, v i) := hBn _
    _ = ∑ i, B (v i) (∑ j, v j) := by
      have h := congrArg (fun f : L →ₗ[ℝ] ℝ => f (∑ j, v j))
        (map_sum B v Finset.univ)
      simpa only [LinearMap.sum_apply] using h
    _ = ∑ i, ∑ j, curvaturePairing θ g (x i) (y i) (x j) (y j) := by
      simp only [hterm, map_sum]
