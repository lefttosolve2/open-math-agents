import OMAStatements.S_mo_407493

/-!
# Proof of mo-407493: 4D point groups forcing an isotropic moment of inertia

A subgroup `G ≤ O(4)` forces every `G`-invariant positive semidefinite `4 × 4` matrix `J` to be
a scalar multiple of the identity if and only if its standard action on `ℝ⁴` is irreducible:

* (`←`) By the spectral theorem, any symmetric `G`-invariant matrix `J` has a real eigenvalue `λ`
  with a nonzero eigenvector. The `λ`-eigenspace is a nonzero `G`-invariant subspace of `ℝ⁴`, so
  irreducibility forces it to be all of `ℝ⁴`, yielding `J = λ • 1`.
* (`→`) Given a `G`-invariant subspace `W ⊆ ℝ⁴`, the orthogonal projection `P` onto `W` is
  positive semidefinite and `G`-invariant (since `G ≤ O(4)` preserves `W` and `Wᗮ`). Hence
  `P = c • 1` for some `c : ℝ`; idempotence `P * P = P` gives `c = 0` or `c = 1`, forcing
  `W = ⊥` or `W = ⊤`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_407493.main := by
  intro G
  constructor
  · -- ForcesIsotropicInertia G → IsIrreducibleAction G
    intro hIso W hW
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
      { carrier := {x | WithLp.ofLp x ∈ W}
        add_mem' := fun {x y} hx hy => W.add_mem hx hy
        zero_mem' := W.zero_mem
        smul_mem' := fun c {x} hx => W.smul_mem c hx }
    haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
    let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ
    let P : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j => inner ℝ (e i) (K.starProjection (e j))
    have hP_mulVec : ∀ v : Fin 4 → ℝ,
        P.mulVec v = WithLp.ofLp (K.starProjection (WithLp.toLp 2 v)) := by
      intro v
      ext i
      have hrepr : ∑ j : Fin 4, v j • e j = WithLp.toLp 2 v := by
        simpa [e] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (WithLp.toLp 2 v)
      calc
        P.mulVec v i
            = ∑ j : Fin 4, inner ℝ (e i) (K.starProjection (e j)) * v j := by
                simp [Matrix.mulVec, dotProduct, P]
        _ = ∑ j : Fin 4, inner ℝ (e i) (v j • K.starProjection (e j)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [real_inner_smul_right, mul_comm]
        _ = inner ℝ (e i) (∑ j : Fin 4, v j • K.starProjection (e j)) := by
                rw [inner_sum]
        _ = inner ℝ (e i) (K.starProjection (∑ j : Fin 4, v j • e j)) := by
                rw [map_sum]
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [map_smul]
        _ = inner ℝ (e i) (K.starProjection (WithLp.toLp 2 v)) := by
                rw [hrepr]
        _ = WithLp.ofLp (K.starProjection (WithLp.toLp 2 v)) i := by
                rw [real_inner_comm]; simpa [e, EuclideanSpace.basisFun_apply] using EuclideanSpace.inner_single_right i (1 : ℝ) (K.starProjection (WithLp.toLp 2 v))
    have hP_herm : P.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, P, Matrix.of_apply]
      rw [real_inner_comm, Submodule.inner_starProjection_left_eq_right]
    have hP_psd : P.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hP_herm, fun v => ?_⟩
      rw [hP_mulVec v]
      have hnonneg : 0 ≤ RCLike.re (inner ℝ (K.starProjection (WithLp.toLp 2 v)) (WithLp.toLp 2 v)) :=
        Submodule.re_inner_starProjection_nonneg K (WithLp.toLp 2 v)
      rw [RCLike.re_to_real, real_inner_comm] at hnonneg
      have hdot : dotProduct (star v) (WithLp.ofLp (K.starProjection (WithLp.toLp 2 v))) =
          inner ℝ (WithLp.toLp 2 v) (K.starProjection (WithLp.toLp 2 v)) := by
        rw [dotProduct_comm]
        exact (EuclideanSpace.inner_toLp_toLp v (WithLp.ofLp (K.starProjection (WithLp.toLp 2 v)))).symm
      rw [hdot]
      exact hnonneg
    have hP_comm : ∀ g ∈ G, g.1 * P = P * g.1 := by
      intro g hg
      have hvec : ∀ v : Fin 4 → ℝ, (g.1 * P).mulVec v = (P * g.1).mulVec v := by
        intro v
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_mulVec v, hP_mulVec (g.1.mulVec v)]
        let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 v
        let u : EuclideanSpace ℝ (Fin 4) := K.starProjection x
        have huK : u ∈ K := Submodule.starProjection_apply_mem K x
        have hguK : WithLp.toLp 2 (g.1.mulVec (WithLp.ofLp u)) ∈ K := hW g hg (WithLp.ofLp u) huK
        have hsub : WithLp.toLp 2 (g.1.mulVec v) - WithLp.toLp 2 (g.1.mulVec (WithLp.ofLp u)) ∈ Kᗮ := by
          rw [Submodule.mem_orthogonal]
          intro y hyK
          have hginv : g⁻¹ ∈ G := G.inv_mem hg
          have hgt : g.1.transpose = (g⁻¹).1 := by
            change g.1.transpose = star g.1
            ext i j
            simp [Matrix.conjTranspose_apply]
          have hgyK : WithLp.toLp 2 (g.1.transpose.mulVec (WithLp.ofLp y)) ∈ K := by
            rw [hgt]
            exact hW g⁻¹ hginv (WithLp.ofLp y) hyK
          have hdiff_ofLp :
              WithLp.ofLp (WithLp.toLp 2 (g.1.mulVec v) - WithLp.toLp 2 (g.1.mulVec (WithLp.ofLp u))) =
                g.1.mulVec (WithLp.ofLp (x - u)) := by
            change g.1.mulVec v - g.1.mulVec (WithLp.ofLp u) = g.1.mulVec (v - WithLp.ofLp u)
            rw [Matrix.mulVec_sub]
          have hinner_eq :
              inner ℝ y (WithLp.toLp 2 (g.1.mulVec v) - WithLp.toLp 2 (g.1.mulVec (WithLp.ofLp u))) =
                inner ℝ (WithLp.toLp 2 (g.1.transpose.mulVec (WithLp.ofLp y))) (x - u) := by
            have h1 := EuclideanSpace.inner_toLp_toLp (WithLp.ofLp y)
              (WithLp.ofLp (WithLp.toLp 2 (g.1.mulVec v) - WithLp.toLp 2 (g.1.mulVec (WithLp.ofLp u))))
            have h2 := EuclideanSpace.inner_toLp_toLp (g.1.transpose.mulVec (WithLp.ofLp y))
              (WithLp.ofLp (x - u))
            rw [h1, h2, hdiff_ofLp]
            simp only [star_trivial]
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
          rw [hinner_eq]
          exact (Submodule.mem_orthogonal (K := K) (x - u)).mp (Submodule.sub_starProjection_mem_orthogonal (K := K) x) _ hgyK
        have hproj : K.starProjection (WithLp.toLp 2 (g.1.mulVec v)) =
            WithLp.toLp 2 (g.1.mulVec (WithLp.ofLp u)) :=
          Submodule.eq_starProjection_of_mem_orthogonal hguK hsub
        rw [hproj]
      ext i j
      have h := congrFun (hvec (Pi.single j 1)) i
      simpa [Matrix.mulVec_single_one] using h
    have hP_inv : ∀ g ∈ G, g.1 * P * g.1.transpose = P := by
      intro g hg
      have horth : g.1 * g.1.transpose = 1 := by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.mem_unitaryGroup_iff.mp g.2
      rw [hP_comm g hg, Matrix.mul_assoc, horth, Matrix.mul_one]
    obtain ⟨c, hPc⟩ := hIso P hP_psd hP_inv
    have hP_idem : P * P = P := by
      ext i j
      have hmul : ∀ v : Fin 4 → ℝ, (P * P).mulVec v = P.mulVec v := by
        intro v
        rw [← Matrix.mulVec_mulVec, hP_mulVec v, hP_mulVec]
        have hself : K.starProjection (K.starProjection (WithLp.toLp 2 v)) =
            K.starProjection (WithLp.toLp 2 v) :=
          Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K _)
        rw [hself]
      have h := congrFun (hmul (Pi.single j 1)) i
      simpa [Matrix.mulVec_single_one] using h
    have hc_sq : c * c = c := by
      have h00 := congrFun (congrFun hP_idem 0) 0
      rw [hPc] at h00
      simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul] using h00
    have hc01 : c = 0 ∨ c = 1 := by
      by_cases h0 : c = 0
      · exact Or.inl h0
      · exact Or.inr (mul_left_cancel₀ h0 (by simpa [mul_one] using hc_sq))
    rcases hc01 with rfl | rfl
    · left
      rw [Submodule.eq_bot_iff]
      intro v hvW
      have hvK : WithLp.toLp 2 v ∈ K := hvW
      have hself : K.starProjection (WithLp.toLp 2 v) = WithLp.toLp 2 v :=
        Submodule.starProjection_eq_self_iff.mpr hvK
      have hPv := hP_mulVec v
      rw [hself, hPc, zero_smul, Matrix.zero_mulVec] at hPv
      exact hPv.symm
    · right
      rw [Submodule.eq_top_iff']
      intro v
      have hPv := hP_mulVec v
      rw [hPc, one_smul, Matrix.one_mulVec] at hPv
      rw [hPv]
      exact Submodule.starProjection_apply_mem K (WithLp.toLp 2 v)
  · -- IsIrreducibleAction G → ForcesIsotropicInertia G
    intro hIrr J hJ hInv
    have hH : J.IsHermitian := hJ.isHermitian
    let lam : ℝ := hH.eigenvalues 0
    let v₀ : Fin 4 → ℝ := WithLp.ofLp (hH.eigenvectorBasis 0)
    have hv₀_eig : J.mulVec v₀ = lam • v₀ := hH.mulVec_eigenvectorBasis 0
    have hv₀_ne : v₀ ≠ 0 := by
      intro hzero
      have hnorm : ‖hH.eigenvectorBasis 0‖ = 1 := hH.eigenvectorBasis.orthonormal.1 0
      have hzero' : hH.eigenvectorBasis 0 = 0 := by
        ext i
        exact congrFun hzero i
      rw [hzero', norm_zero] at hnorm
      exact zero_ne_one hnorm
    let W : Submodule ℝ (Fin 4 → ℝ) :=
      { carrier := {v | J.mulVec v = lam • v}
        add_mem' := fun {x y} hx hy => by
          change J.mulVec (x + y) = lam • (x + y)
          rw [Matrix.mulVec_add, hx, hy, smul_add]
        zero_mem' := by
          change J.mulVec 0 = lam • 0
          simp
        smul_mem' := fun c {x} hx => by
          change J.mulVec (c • x) = lam • (c • x)
          rw [Matrix.mulVec_smul, hx, smul_comm] }
    have hW_inv : ∀ g ∈ G, ∀ v ∈ W, g.1.mulVec v ∈ W := by
      intro g hg v hv
      change J.mulVec (g.1.mulVec v) = lam • g.1.mulVec v
      have horth : g.1.transpose * g.1 = 1 := by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.mem_unitaryGroup_iff'.mp g.2
      have hcomm : J * g.1 = g.1 * J := by
        calc
          J * g.1 = (g.1 * J * g.1.transpose) * g.1 := by rw [hInv g hg]
          _ = g.1 * J * (g.1.transpose * g.1) := by rw [Matrix.mul_assoc]
          _ = g.1 * J := by rw [horth, Matrix.mul_one]
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    rcases hIrr W hW_inv with hbot | htop
    · exfalso
      have hv₀W : v₀ ∈ W := hv₀_eig
      rw [hbot, Submodule.mem_bot] at hv₀W
      exact hv₀_ne hv₀W
    · refine ⟨lam, ?_⟩
      ext i j
      have hjW : (Pi.single j (1 : ℝ) : Fin 4 → ℝ) ∈ W := by
        rw [htop]
        trivial
      have h := congrFun hjW i
      simpa [Matrix.mulVec_single_one, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
