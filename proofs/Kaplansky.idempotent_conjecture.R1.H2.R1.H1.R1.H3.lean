import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1
import Mathlib.Analysis.InnerProductSpace.l2Space

-- Credit: @Oceanswave

/-!
# Proof of `Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1.H3`

We prove Kaplansky's positivity theorem for idempotents in `ℂ[G]`: if `e * e = e` and
`e.coeff 1 = 0`, then `e = 0`. Acting by left multiplication on the Hilbert space `ℓ²(G, ℂ)`,
the orthogonal projection `P` onto the closure of the range of `L_e` satisfies `L_e ∘ P = P`,
`P ∘ L_e = L_e`, and commutes with right translations `R_g`. Expanding `⟪δ 1, P (δ 1)⟫` via
`L_e (P (δ 1))` and applying `R_g⁻¹` gives `‖P (δ 1)‖² = ⟪δ 1, P (δ 1)⟫ = e.coeff 1 = 0`,
hence `P (δ g) = 0` for all `g` and `L_e (δ 1) = P (L_e (δ 1)) = 0`, forcing `e = 0`.
-/

namespace OMAProof.KaplanskyPositivityR1

private noncomputable abbrev H (G : Type) := lp (fun _ : G => ℂ) 2

private lemma clm_sum_apply {ι E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E →L[ℂ] E) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma memℓp_comp {G : Type} (σ : G ≃ G) (x : H G) :
    Memℓp (fun g => x (σ g)) 2 := by
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ENNReal).toReal)]
  exact (Equiv.summable_iff σ).mpr
    ((memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp x))

private noncomputable def shift {G : Type} (σ : G ≃ G) : H G ≃ₗᵢ[ℂ] H G where
  toFun x := ⟨fun g => x (σ g), memℓp_comp σ x⟩
  invFun x := ⟨fun g => x (σ.symm g), memℓp_comp σ.symm x⟩
  left_inv x := by ext g; exact congrArg x (σ.apply_symm_apply g)
  right_inv x := by ext g; exact congrArg x (σ.symm_apply_apply g)
  map_add' _ _ := by ext g; rfl
  map_smul' _ _ := by ext g; rfl
  norm_map' x := by
    simp only [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (2 : ENNReal).toReal)]
    congr 1
    exact σ.tsum_eq (fun g => ‖x g‖ ^ (2 : ENNReal).toReal)

private noncomputable def L {G : Type} [Group G] (g : G) : H G ≃ₗᵢ[ℂ] H G :=
  shift (Equiv.mulLeft g⁻¹)

private noncomputable def R {G : Type} [Group G] (g : G) : H G ≃ₗᵢ[ℂ] H G :=
  shift (Equiv.mulRight g)

private lemma L_one {G : Type} [Group G] (x : H G) : L (1 : G) x = x := by
  ext h; change x ((1 : G)⁻¹ * h) = x h; simp

private lemma L_mul {G : Type} [Group G] (g₁ g₂ : G) (x : H G) :
    L (g₁ * g₂) x = L g₁ (L g₂ x) := by
  ext h; change x ((g₁ * g₂)⁻¹ * h) = x (g₂⁻¹ * (g₁⁻¹ * h)); simp [mul_assoc]

private lemma L_symm {G : Type} [Group G] (g : G) (x : H G) : (L g).symm x = L g⁻¹ x := by
  ext h; change x ((Equiv.mulLeft g⁻¹).symm h) = x ((g⁻¹)⁻¹ * h); simp

private lemma R_symm {G : Type} [Group G] (g : G) (x : H G) : (R g).symm x = R g⁻¹ x := by
  ext h; change x ((Equiv.mulRight g).symm h) = x (h * g⁻¹); simp

private lemma L_R_comm {G : Type} [Group G] (g₁ g₂ : G) (x : H G) :
    L g₁ (R g₂ x) = R g₂ (L g₁ x) := by
  ext h; change x ((g₁⁻¹ * h) * g₂) = x (g₁⁻¹ * (h * g₂)); rw [mul_assoc]

private noncomputable def delta {G : Type} [DecidableEq G] (g : G) : H G :=
  lp.single 2 g (1 : ℂ)

private lemma L_delta {G : Type} [Group G] [DecidableEq G] (g h : G) :
    L g (delta h) = delta (g * h) := by
  ext k
  change (delta h) (g⁻¹ * k) = (delta (g * h)) k
  simp only [delta, lp.coeFn_single, Pi.single_apply]
  by_cases hk : k = g * h
  · subst hk; simp
  · have hk' : g⁻¹ * k ≠ h := fun hc => hk (by rw [← hc, mul_inv_cancel_left])
    simp [hk, hk']

private lemma R_delta {G : Type} [Group G] [DecidableEq G] (g h : G) :
    R g (delta h) = delta (h * g⁻¹) := by
  ext k
  change (delta h) (k * g) = (delta (h * g⁻¹)) k
  simp only [delta, lp.coeFn_single, Pi.single_apply]
  by_cases hk : k = h * g⁻¹
  · subst hk; simp
  · have hk' : k * g ≠ h := fun hc => hk (by rw [← hc, mul_inv_cancel_right])
    simp [hk, hk']

theorem kaplansky_positivity (G : Type) [Group G] (e : MonoidAlgebra ℂ G)
    (he : IsIdempotentElem e) (h1 : e.coeff 1 = 0) : e = 0 := by
  classical
  let Lhom : G →* (H G →L[ℂ] H G) :=
    { toFun := fun g => (L g).toLinearIsometry.toContinuousLinearMap
      map_one' := by apply ContinuousLinearMap.ext; intro x; exact L_one x
      map_mul' := fun g₁ g₂ => by apply ContinuousLinearMap.ext; intro x; exact L_mul g₁ g₂ x }
  let Le : H G →L[ℂ] H G := MonoidAlgebra.lift ℂ (H G →L[ℂ] H G) G Lhom e
  have hLe_apply : ∀ x : H G, Le x = ∑ g ∈ e.coeff.support, e.coeff g • L g x := fun x => by
    change MonoidAlgebra.lift ℂ (H G →L[ℂ] H G) G Lhom e x = _
    rw [MonoidAlgebra.lift_apply, Finsupp.sum, clm_sum_apply]
    simp only [smul_apply]
    rfl
  have hLe_idem : ∀ x : H G, Le (Le x) = Le x := fun x => by
    have hmul : Le * Le = Le := by
      change MonoidAlgebra.lift ℂ (H G →L[ℂ] H G) G Lhom e *
        MonoidAlgebra.lift ℂ (H G →L[ℂ] H G) G Lhom e =
        MonoidAlgebra.lift ℂ (H G →L[ℂ] H G) G Lhom e
      rw [← map_mul, he.eq]
    exact congrArg (fun T : H G →L[ℂ] H G => T x) hmul
  have hLe_R : ∀ (g : G) (x : H G), Le (R g x) = R g (Le x) := fun g x => by
    rw [hLe_apply, hLe_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, L_R_comm]
  have hLe_delta_one : Le (delta (1 : G)) = ∑ g ∈ e.coeff.support, e.coeff g • delta g := by
    rw [hLe_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [L_delta, mul_one]
  have hLe_delta_one_eval : ∀ h : G, Le (delta (1 : G)) h = e.coeff h := fun h => by
    rw [hLe_delta_one, lp.coeFn_sum, Finset.sum_apply]
    by_cases hh : h ∈ e.coeff.support
    · rw [Finset.sum_eq_single h]
      · simp [delta]
      · intro g _ hgh; simp [delta, Pi.single_eq_of_ne hgh.symm]
      · intro hnot; exact absurd hh hnot
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hh]
      intro g hg
      have hgh : h ≠ g := fun heq => hh (heq ▸ hg)
      simp [delta, Pi.single_eq_of_ne hgh]
  let K : Submodule ℂ (H G) := (LinearMap.range Le.toLinearMap).topologicalClosure
  have hK_closed : IsClosed (K : Set (H G)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hK_closed.isComplete.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let P : H G →L[ℂ] H G := K.starProjection
  have hP_Le : ∀ x : H G, P (Le x) = Le x := fun x =>
    Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
  have hLe_P : ∀ x : H G, Le (P x) = P x := fun x => by
    have hcl : IsClosed {y : H G | Le y = y} := isClosed_eq Le.continuous continuous_id
    have hsub : (LinearMap.range Le.toLinearMap : Set (H G)) ⊆ {y : H G | Le y = y} := by
      rintro _ ⟨y, rfl⟩; exact hLe_idem y
    exact closure_minimal hsub hcl (K.starProjection_apply_mem x)
  have hR_K : ∀ (g : G) (x : H G), x ∈ K → R g x ∈ K := fun g x hx => by
    have hcl : IsClosed ((R g) ⁻¹' (K : Set (H G))) := hK_closed.preimage (R g).isometry.continuous
    have hsub : (LinearMap.range Le.toLinearMap : Set (H G)) ⊆ (R g) ⁻¹' (K : Set (H G)) := by
      rintro _ ⟨y, rfl⟩
      change R g (Le y) ∈ K
      rw [← hLe_R]
      exact Submodule.le_topologicalClosure _ ⟨R g y, rfl⟩
    exact closure_minimal hsub hcl hx
  have hP_R : ∀ (g : G) (x : H G), P (R g x) = R g (P x) := fun g x => by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hR_K g (P x) (K.starProjection_apply_mem x)) fun w hw => ?_
    rw [← map_sub, ← (R g).symm.inner_map_map, (R g).symm_apply_apply]
    have hw' : (R g).symm w ∈ K := by rw [R_symm]; exact hR_K g⁻¹ w hw
    exact Submodule.starProjection_inner_eq_zero x ((R g).symm w) hw'
  have hinner : inner ℂ (delta (1 : G)) (P (delta (1 : G))) = 0 := by
    calc inner ℂ (delta (1 : G)) (P (delta (1 : G)))
        = inner ℂ (delta (1 : G)) (Le (P (delta (1 : G)))) := by rw [hLe_P]
      _ = inner ℂ (delta (1 : G)) (∑ g ∈ e.coeff.support, e.coeff g • L g (P (delta (1 : G)))) := by
            rw [hLe_apply]
      _ = ∑ g ∈ e.coeff.support, e.coeff g * inner ℂ (delta (1 : G)) (L g (P (delta (1 : G)))) := by
            rw [inner_sum]; refine Finset.sum_congr rfl fun g _ => ?_; rw [inner_smul_right]
      _ = ∑ g ∈ e.coeff.support, e.coeff g * inner ℂ (delta (1 : G)) (P (delta g)) := by
            refine Finset.sum_congr rfl fun g _ => congrArg (e.coeff g * ·) ?_
            calc inner ℂ (delta (1 : G)) (L g (P (delta (1 : G))))
                = inner ℂ (L g ((L g).symm (delta (1 : G)))) (L g (P (delta (1 : G)))) := by
                    rw [(L g).apply_symm_apply]
              _ = inner ℂ ((L g).symm (delta (1 : G))) (P (delta (1 : G))) :=
                    (L g).inner_map_map _ _
              _ = inner ℂ (delta g⁻¹) (P (delta (1 : G))) := by rw [L_symm, L_delta, mul_one]
              _ = inner ℂ (R g⁻¹ (delta g⁻¹)) (R g⁻¹ (P (delta (1 : G)))) :=
                    ((R g⁻¹).inner_map_map _ _).symm
              _ = inner ℂ (delta (1 : G)) (P (delta g)) := by
                    rw [R_delta, inv_inv, inv_mul_cancel, ← hP_R, R_delta, inv_inv, one_mul]
      _ = inner ℂ (delta (1 : G)) (P (∑ g ∈ e.coeff.support, e.coeff g • delta g)) := by
            rw [map_sum, inner_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [map_smul, inner_smul_right]
      _ = inner ℂ (delta (1 : G)) (P (Le (delta (1 : G)))) := by rw [hLe_delta_one]
      _ = inner ℂ (delta (1 : G)) (Le (delta (1 : G))) := by rw [hP_Le]
      _ = e.coeff 1 := by
            change inner ℂ (lp.single 2 (1 : G) (1 : ℂ)) (Le (delta (1 : G))) = e.coeff 1
            rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, hLe_delta_one_eval]
      _ = 0 := h1
  have hP1 : P (delta (1 : G)) = 0 := by
    have hre := Submodule.re_inner_starProjection_eq_normSq K (delta (1 : G))
    rw [Submodule.inner_starProjection_left_eq_right] at hre
    change RCLike.re (inner ℂ (delta (1 : G)) (P (delta (1 : G)))) =
        ‖K.orthogonalProjectionOnto (delta (1 : G))‖ ^ 2 at hre
    rw [hinner, map_zero] at hre
    have h0 : K.orthogonalProjectionOnto (delta (1 : G)) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hre.symm)
    exact congrArg Subtype.val h0
  have hPg : ∀ g : G, P (delta g) = 0 := fun g => by
    have hg : R g⁻¹ (delta (1 : G)) = delta g := by rw [R_delta, inv_inv, one_mul]
    rw [← hg, hP_R, hP1, map_zero]
  have hLe0 : Le (delta (1 : G)) = 0 := by
    rw [← hP_Le, hLe_delta_one, map_sum]
    exact Finset.sum_eq_zero fun g _ => by rw [map_smul, hPg g, smul_zero]
  apply MonoidAlgebra.ext
  ext g
  rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, ← hLe_delta_one_eval, hLe0]
  rfl

end OMAProof.KaplanskyPositivityR1

theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1.H3 :=
  OMAProof.KaplanskyPositivityR1.kaplansky_positivity
