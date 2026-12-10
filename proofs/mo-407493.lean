import OMAStatements.S_mo_407493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407493.main := by
  intro G
  have hext : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ, (∀ v, A.mulVec v = B.mulVec v) → A = B := by
    intro A B h
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hgT : ∀ g ∈ G, g.1.transpose * g.1 = 1 ∧ g.1 * g.1.transpose = 1 ∧
      ∃ g' ∈ G, g'.1 = g.1.transpose := by
    intro g hg
    have h1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 g.2
    have h2 := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 g.2
    refine ⟨by simpa [Matrix.star_eq_conjTranspose] using h1,
      by simpa [Matrix.star_eq_conjTranspose] using h2, g⁻¹, G.inv_mem hg, ?_⟩
    simp [Matrix.star_eq_conjTranspose]
  constructor
  · intro hF W hW
    by_contra hne
    push_neg at hne
    obtain ⟨hbot, htop⟩ := hne
    let e := WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
    let WE : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := W.comap e.toLinearMap
    let Pl : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
      e.toLinearMap ∘ₗ (WE.starProjection : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
        ∘ₗ e.symm.toLinearMap
    have hPl : ∀ v, Pl v = WithLp.ofLp (WE.starProjection (WithLp.toLp 2 v)) := fun v => rfl
    have hmemWE : ∀ v : EuclideanSpace ℝ (Fin 4), v ∈ WE ↔ WithLp.ofLp v ∈ W := fun v => Iff.rfl
    have hPlW : ∀ v, Pl v ∈ W := by
      intro v
      rw [hPl]
      exact (hmemWE _).1 (Submodule.starProjection_apply_mem WE _)
    have hPlself : ∀ w ∈ W, Pl w = w := by
      intro w hw
      rw [hPl, (Submodule.starProjection_eq_self_iff).2 ((hmemWE (WithLp.toLp 2 w)).2 hw)]
    have hsym : ∀ x y, dotProduct y (Pl x) = dotProduct (Pl y) x := by
      intro x y
      have := Submodule.inner_starProjection_left_eq_right WE (WithLp.toLp 2 x) (WithLp.toLp 2 y)
      rw [hPl, hPl]
      simpa [EuclideanSpace.inner_eq_star_dotProduct] using this
    have horth : ∀ v, ∀ w ∈ W, dotProduct w (v - Pl v) = 0 := by
      intro v w hw
      have := Submodule.starProjection_inner_eq_zero (K := WE) (WithLp.toLp 2 v) (WithLp.toLp 2 w)
        ((hmemWE _).2 hw)
      simpa [EuclideanSpace.inner_eq_star_dotProduct, hPl] using this
    have hnonneg : ∀ x, 0 ≤ dotProduct x (Pl x) := by
      intro x
      have h0 := horth x (Pl x) (hPlW x)
      rw [dotProduct_sub] at h0
      have h1 : 0 ≤ dotProduct (Pl x) (Pl x) :=
        Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
      rw [dotProduct_comm]
      linarith
    let J := LinearMap.toMatrix' Pl
    have hJ : ∀ v, J.mulVec v = Pl v := fun v => LinearMap.toMatrix'_mulVec Pl v
    have hJpsd : J.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · apply Matrix.IsHermitian.ext
        intro i j
        simp only [star_trivial]
        have e1 : J i j = dotProduct (Pi.single i 1) (J.mulVec (Pi.single j 1)) := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have e2 : J j i = dotProduct (Pi.single j 1) (J.mulVec (Pi.single i 1)) := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [e2, e1, hJ, hJ, hsym (Pi.single j 1) (Pi.single i 1)]
        exact dotProduct_comm _ _
      · intro x
        simpa [hJ] using hnonneg x
    have hequiv : ∀ g ∈ G, ∀ v, Pl (g.1.mulVec v) = g.1.mulVec (Pl v) := by
      intro g hg v
      obtain ⟨_, _, g', hg', hg'eq⟩ := hgT g hg
      have hinvW' : ∀ w ∈ W, g.1.transpose.mulVec w ∈ W := by
        intro w hw; rw [← hg'eq]; exact hW g' hg' w hw
      have hmem : WithLp.toLp 2 (g.1.mulVec (Pl v)) ∈ WE :=
        (hmemWE _).2 (hW g hg _ (hPlW v))
      have hvo : ∀ w ∈ WE, @inner ℝ _ _ (WithLp.toLp 2 (g.1.mulVec v) - WithLp.toLp 2 (g.1.mulVec (Pl v))) w = 0 := by
        intro w hw
        have hw' : WithLp.ofLp w ∈ W := (hmemWE w).1 hw
        have hvec : Matrix.vecMul (WithLp.ofLp w) g.1 = g.1.transpose.mulVec (WithLp.ofLp w) := by
          simpa using Matrix.vecMul_transpose g.1.transpose (WithLp.ofLp w)
        have := horth v _ (hinvW' _ hw')
        rw [← hvec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub] at this
        simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec_sub] using this
      have h := Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem hvo
      rw [hPl]
      exact congrArg WithLp.ofLp h
    have hinvJ : ∀ g ∈ G, g.1 * J * g.1.transpose = J := by
      intro g hg
      apply hext
      intro v
      obtain ⟨h1, h2, g', hg', hg'eq⟩ := hgT g hg
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJ, ← hg'eq, hequiv g' hg', hg'eq,
        Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, hJ]
    obtain ⟨c, hc⟩ := hF J hJpsd hinvJ
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hc1 : c = 1 := by
      have h1 : J.mulVec w = w := by rw [hJ, hPlself w hwW]
      rw [hc] at h1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      have h2 := congrFun h1 i
      have h2 : c * w i = w i := by simpa using h2
      have h3 : (c - 1) * w i = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact absurd h hi
    have : ∃ u, u ∉ W := by
      by_contra h
      push_neg at h
      exact htop (eq_top_iff.2 fun u _ => h u)
    obtain ⟨u, hu⟩ := this
    apply hu
    have h1 : J.mulVec u = u := by rw [hc, hc1]; simp
    rw [← h1, hJ]
    exact hPlW u
  · intro hirr J hJ hinv
    set e := hJ.1.eigenvectorBasis with he
    set μ := hJ.1.eigenvalues 0 with hμ
    have hv : J.mulVec (e 0) = μ • (e 0) := by
      have := hJ.1.mulVec_eigenvectorBasis 0
      simpa using this
    have hv0 : (e 0 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := e.orthonormal.ne_zero 0
    let W : Submodule ℝ (Fin 4 → ℝ) :=
      LinearMap.ker (Matrix.mulVecLin J - μ • LinearMap.id)
    have hWmem : ∀ w, w ∈ W ↔ J.mulVec w = μ • w := by
      intro w
      simp [W, sub_eq_zero]
    have hcomm : ∀ g ∈ G, g.1 * J = J * g.1 := by
      intro g hg
      have h1 := hinv g hg
      calc g.1 * J = g.1 * J * (g.1.transpose * g.1) := by rw [(hgT g hg).1]; simp
        _ = (g.1 * J * g.1.transpose) * g.1 := by simp [Matrix.mul_assoc]
        _ = J * g.1 := by rw [h1]
    have hinvW : ∀ g ∈ G, ∀ v ∈ W, g.1.mulVec v ∈ W := by
      intro g hg v hv'
      rw [hWmem] at hv' ⊢
      rw [Matrix.mulVec_mulVec, ← hcomm g hg, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul]
    rcases hirr W hinvW with h | h
    · exfalso
      apply hv0
      have : (e 0 : EuclideanSpace ℝ (Fin 4)).ofLp ∈ W := (hWmem _).2 hv
      rw [h] at this
      have : (e 0 : EuclideanSpace ℝ (Fin 4)).ofLp = 0 := by simpa using this
      exact (WithLp.ofLp_eq_zero _).1 this
    · refine ⟨μ, ?_⟩
      ext i j
      have : J.mulVec (Pi.single j 1) = μ • (Pi.single j 1 : Fin 4 → ℝ) := by
        rw [← hWmem, h]; trivial
      have := congrFun this i
      simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using this