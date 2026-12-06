import OMAStatements.S_mo_83741

namespace OMA.SquareZeroDeficiency

private def reduceCoordinates {k R : Type} [Field k] [CommRing R] [Algebra k R]
    (ε : R →ₐ[k] k) (n : ℕ) : (Fin n → R) →ₗ[k] (Fin n → k) where
  toFun x i := ε (x i)
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; exact ε.toLinearMap.map_smul a (x i)

private theorem reduceSurjective {k R : Type} [Field k] [CommRing R] [Algebra k R]
    (ε : R →ₐ[k] k) (n : ℕ) : Function.Surjective (reduceCoordinates ε n) := by
  intro y
  refine ⟨fun i => algebraMap k R (y i), ?_⟩
  ext i
  exact ε.commutes (y i)

private theorem coordinateVanishing {R : Type} [CommRing R] {m n : ℕ}
    (d : (Fin n → R) →ₗ[R] (Fin m → R)) (x : Fin n → R)
    (h : ∀ i j, x i * d (Pi.single i 1) j = 0) : d x = 0 := by
  classical
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : R) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]
  ext j
  simp [Finset.sum_apply, h]

private theorem result (k R M : Type) [Field k] [CommRing R] [Algebra k R]
    [FiniteDimensional k R] [AddCommGroup M] [Module R M] [Module k M]
    [IsScalarTower k R M] [FiniteDimensional k M]
    (ε : R →ₐ[k] k)
    (hSquare : ∀ a b : R, ε a = 0 → ε b = 0 → a * b = 0)
    (β₁ β₂ : ℕ) (q : (Fin β₁ → R) →ₗ[R] M)
    (d : (Fin β₂ → R) →ₗ[R] (Fin β₁ → R))
    (hq : Function.Surjective q) (hExact : LinearMap.range d = LinearMap.ker q)
    (hMin₁ : ∀ x, q x = 0 → ∀ i, ε (x i) = 0)
    (hMin₂ : ∀ x, d x = 0 → ∀ i, ε (x i) = 0) :
    β₂ < β₁ ↔ Module.finrank k (LinearMap.ker ε.toLinearMap) * β₁ <
      Module.finrank k M := by
  let dk := d.restrictScalars k
  let qk := q.restrictScalars k
  let red := reduceCoordinates ε β₂
  have hdRed : LinearMap.ker dk = LinearMap.ker red := by
    ext x
    constructor
    · intro hx
      apply LinearMap.mem_ker.mpr
      funext i
      exact hMin₂ x (LinearMap.mem_ker.mp hx) i
    · intro hx
      apply LinearMap.mem_ker.mpr
      apply coordinateVanishing d x
      intro i j
      have hdq : q (d (Pi.single i 1)) = 0 :=
        LinearMap.mem_ker.mp (hExact ▸ LinearMap.mem_range_self d (Pi.single i 1))
      have hr : red x = 0 := LinearMap.mem_ker.mp hx
      exact hSquare _ _ (congrFun hr i) (hMin₁ _ hdq j)
  have hRange : LinearMap.range dk = LinearMap.ker qk := by
    ext x
    change x ∈ LinearMap.range d ↔ x ∈ LinearMap.ker q
    rw [hExact]
  have hredTop : LinearMap.range red = ⊤ :=
    LinearMap.range_eq_top.mpr (reduceSurjective ε β₂)
  have hqTop : LinearMap.range qk = ⊤ := LinearMap.range_eq_top.mpr hq
  have heTop : LinearMap.range ε.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr fun a => ⟨algebraMap k R a, ε.commutes a⟩
  have hredDim := LinearMap.finrank_range_add_finrank_ker red
  have hdDim := LinearMap.finrank_range_add_finrank_ker dk
  rw [hdRed, hRange] at hdDim
  have hqDim := LinearMap.finrank_range_add_finrank_ker qk
  have heDim := LinearMap.finrank_range_add_finrank_ker ε.toLinearMap
  rw [hredTop, finrank_top] at hredDim
  rw [hqTop, finrank_top] at hqDim
  rw [heTop, finrank_top] at heDim
  simp only [Module.finrank_pi, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Module.finrank_self] at hredDim hdDim hqDim heDim
  have hker : Module.finrank k (LinearMap.ker qk) = β₂ := by omega
  rw [hker, ← heDim, Nat.mul_add, Nat.mul_one] at hqDim
  have hlength : Module.finrank k M + β₂ =
      β₁ + Module.finrank k (LinearMap.ker ε.toLinearMap) * β₁ := by
    simpa [Nat.mul_comm] using hqDim
  omega

end OMA.SquareZeroDeficiency

theorem OMA.solution : type_of% @OMA.S_mo_83741.main := by
  exact OMA.SquareZeroDeficiency.result
