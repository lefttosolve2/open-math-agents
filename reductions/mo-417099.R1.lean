import OMAStatements.S_mo_417099

/-!
An orbitally coercive Lyapunov function gives stability on the fixed-momentum,
fixed-centre slice. The differential inequality makes this function
nonincreasing along a solution. Distance to the rotated reference orbit
then produces the rotation and time appearing in the stability statement.
-/

namespace OMA.R_mo_417099_R1

open OMA.S_mo_417099 Set

private theorem rotate_pi_isometry (R : E ≃ₗᵢ[ℝ] E) :
    Isometry (fun x : Fin 3 → E => fun i => R (x i)) := by
  intro x y
  simp only [edist_pi_def, R.isometry.edist_eq]

private theorem near_orbit_of_infDist {q v : ℝ → Fin 3 → E} (z : (Fin 3 → E) × (Fin 3 → E))
    {ε : ℝ} (h : Metric.infDist z {p | ∃ (R : E ≃ₗᵢ[ℝ] E) (s : ℝ),
      p = ((fun i => R (q s i)), (fun i => R (v s i)))} < ε) :
    ∃ (R : E ≃ₗᵢ[ℝ] E) (s : ℝ),
      dist ((fun i => R (z.1 i)), (fun i => R (z.2 i))) (q s, v s) < ε := by
  let S : Set ((Fin 3 → E) × (Fin 3 → E)) := {p | ∃ (R : E ≃ₗᵢ[ℝ] E) (s : ℝ),
    p = ((fun i => R (q s i)), (fun i => R (v s i)))}
  have hS : S.Nonempty := ⟨_, LinearIsometryEquiv.refl ℝ E, 0, rfl⟩
  obtain ⟨_, ⟨R, s, rfl⟩, hp⟩ := (Metric.infDist_lt_iff hS).1 h
  refine ⟨R.symm, s, ?_⟩
  have hdist := (rotate_pi_isometry R.symm).dist_eq
  calc
    dist ((fun i => R.symm (z.1 i)), (fun i => R.symm (z.2 i))) (q s, v s) =
        dist ((fun i => R.symm (z.1 i)), (fun i => R.symm (z.2 i)))
          ((fun i => R.symm (R (q s i))), (fun i => R.symm (R (v s i)))) := by
      simp only [LinearIsometryEquiv.symm_apply_apply]
    _ = dist z ((fun i => R (q s i)), (fun i => R (v s i))) := by
      simp only [Prod.dist_eq, hdist]
    _ < ε := hp

/-- Find a periodic zero-momentum orbit. For each neighborhood of its rotated
orbit, find a differentiable Lyapunov function with a sublevel inside it. -/
def H1 : Prop :=
  ∃ q v : ℝ → Fin 3 → E, IsSolOn univ q v ∧ (∑ i, v 0 i) = 0 ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t, q (t + T) = q t ∧ v (t + T) = v t) ∧
    ∀ ε : ℝ, 0 < ε → ∃ V : ((Fin 3 → E) × (Fin 3 → E)) → ℝ, Differentiable ℝ V ∧
      (∀ x y : Fin 3 → E, (∀ i j, i ≠ j → x i ≠ x j) →
        (∑ i, x i) = (∑ i, q 0 i) → (∑ i, y i) = 0 →
        fderiv ℝ V (x, y) (y, acc x) ≤ 0) ∧
      ∃ η : ℝ, 0 < η ∧
        ∀ x y : Fin 3 → E, (∑ i, x i) = (∑ i, q 0 i) → (∑ i, y i) = 0 →
          V (x, y) < V (q 0, v 0) + η →
          Metric.infDist (x, y) {p | ∃ (R : E ≃ₗᵢ[ℝ] E) (s : ℝ),
            p = ((fun i => R (q s i)), (fun i => R (v s i)))} < ε

/-- In a solution with zero total initial velocity, the centre of mass
and total momentum stay at their initial values. -/
def H2 : Prop :=
  ∀ q v : ℝ → Fin 3 → E, IsSolOn (Ici 0) q v → (∑ i, v 0 i) = 0 →
    ∀ t : ℝ, 0 ≤ t → (∑ i, q t i) = (∑ i, q 0 i) ∧ (∑ i, v t i) = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_417099.main := by
  rintro ⟨q, v, href, hzero, hper, hlevels⟩ hconserve
  refine ⟨q, v, href, hper, ?_⟩
  intro ε hε
  obtain ⟨V, hV, hnonpos, η, hη, hlevel⟩ := hlevels ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hV.continuous.continuousAt (x := (q 0, v 0))) η hη
  refine ⟨δ, hδ, ?_⟩
  intro q' v' hsol hq hv hinit t ht
  have hmom := hconserve q' v' hsol (hv.trans hzero)
  let state (s : ℝ) := (q' s, v' s)
  let field (s : ℝ) := fderiv ℝ V (state s) (v' s, acc (q' s))
  have hd (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun u => V (state u)) (field s) (Ici 0) s := by
    have hq' : HasDerivWithinAt q' (v' s) (Ici 0) s :=
      hasDerivWithinAt_pi.mpr (fun i => (hsol s hs).2 i |>.1)
    have hv' : HasDerivWithinAt v' (acc (q' s)) (Ici 0) s :=
      hasDerivWithinAt_pi.mpr (fun i => (hsol s hs).2 i |>.2)
    exact (hV (state s)).hasFDerivAt.comp_hasDerivWithinAt s (hq'.prodMk hv')
  have hanti : AntitoneOn (fun s => V (state s)) (Ici (0 : ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := field) (convex_Ici _)
    · exact fun s hs => (hd s hs).continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).mono interior_subset
    · intro s hs
      have hs' : s ∈ Ici (0 : ℝ) := interior_subset hs
      exact hnonpos _ _ (hsol s hs').1 ((hmom s hs').1.trans hq) (hmom s hs').2
  have hstart := hclose hinit
  rw [Real.dist_eq] at hstart
  have hsmall : V (state t) < V (q 0, v 0) + η := by
    have hmono := hanti (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht) ht
    change V (state t) ≤ V (q' 0, v' 0) at hmono
    linarith [lt_of_abs_lt hstart]
  exact near_orbit_of_infDist (state t) (hlevel _ _ ((hmom t ht).1.trans hq) (hmom t ht).2 hsmall)

end OMA.R_mo_417099_R1
