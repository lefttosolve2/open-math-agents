import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1

-- Reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R1.H3.R1.H2.R1 of step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R1.H3.R1.H2
-- Credit: @Pixelstorm44

/-!
# Factoring the barycentric coefficients of four-point lines

Write the third point of a record as z = A x + B y with A+B=1. The mixed
triangle gain is A(x,q,z) times B(x,y,p)/A(x,y,p), divided by B(r,y,z).
If A factors as X(x)/Z(z), this becomes (Z(p)-X(x))/(Z(z)-X(r)).
The middle record now only certifies adjacency. If a dense restriction
also makes Z(z)-X(x) depend only on y, all its mixed gains equal one.

The two residual problems concern families that admit little first-coefficient
factorization and families with factored first coefficient but diffuse gaps.
In the latter case the lifted difference Z(z)(z,1)-X(x)(x,1) lies on the
line spanned by (y,1). Every plane avoiding the origin meets each such line
in at most one point, so it carries few differences, counted with record
multiplicity. Each residual problem chooses its own positive density cutoff.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical
noncomputable section

lemma barycentric_factors {x y z : ℝ} {X Z : ℝˣ}
    (h : (y-z)/(y-x) * (Z : ℝ) = (X : ℝ)) (hne : x ≠ y) :
    (y - z) / (y - x) = (X : ℝ) / (Z : ℝ) ∧
    (z - x) / (y - x) = ((Z : ℝ) - (X : ℝ)) / (Z : ℝ) ∧
    (z - x) / (y - z) = ((Z : ℝ) - (X : ℝ)) / (X : ℝ) := by
  let a := y - z
  let b := z - x
  let d := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hab : a + b = d := by dsimp [a,b,d]; ring
  change a / d * (Z : ℝ) = (X : ℝ) at h
  have hax : a * (Z : ℝ) = (X : ℝ) * d := by
    field_simp [hd] at h
    simpa [mul_comm] using h
  have ha : a ≠ 0 := by
    intro haz
    rw [haz, zero_mul] at hax
    exact (mul_ne_zero (X).ne_zero hd) hax.symm
  have hb : b * (Z : ℝ) = ((Z : ℝ) - (X : ℝ)) * d := by
    linear_combination (Z : ℝ) * hab - hax
  change a / d = _ ∧ b / d = _ ∧ b / a = _
  refine ⟨(div_eq_div_iff hd (Z).ne_zero).2 hax,
    (div_eq_div_iff hd (Z).ne_zero).2 hb, (div_eq_div_iff ha (X).ne_zero).2 ?_⟩
  apply mul_right_cancel₀ hd
  linear_combination -b * hax + a * hb


lemma cancel_middle {a b d P R : ℝ} (X Z : ℝˣ)
    (ha : a = (X : ℝ)/(Z : ℝ)) (hb : b = P/(X : ℝ)) (hd : d = R/(Z : ℝ)) :
    a*b/d = P/R := by
  rw [ha,hb,hd]
  by_cases hz : R = 0
  · simp [hz]
  · field_simp

/-- In homogeneous coordinates the lifted third vertex minus the lifted
first vertex is a multiple of the direction of the middle vertex. -/
lemma lifted_difference {x y z : ℝ²} (X Z : ℝˣ) (hx : x 0 ≠ y 0)
    (hz : z ∈ line[ℝ,x,y])
    (h : (y 0-z 0)/(y 0-x 0) * (Z : ℝ) = (X : ℝ)) :
    (Z : ℝ) • z - (X : ℝ) • x = ((Z : ℝ)-(X : ℝ)) • y := by
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have interp (i : Fin 2) : (1-t)*x i + t*y i = z i := by
    simpa [AffineMap.lineMap_apply_module] using congrArg (fun v : ℝ² => v i) ht
  have hA : (y 0-z 0)/(y 0-x 0) = 1-t :=
    (div_eq_iff (sub_ne_zero.mpr hx.symm)).2 (by linear_combination interp 0)
  rw [hA] at h
  ext i
  change (Z : ℝ)*z i - (X : ℝ)*x i = ((Z : ℝ)-(X : ℝ))*y i
  linear_combination -(Z : ℝ) * interp i + (x i-y i) * h

/-- A plane not passing through the origin picks at most one scalar on each
line through the origin. Its intersections therefore give a single middle-vertex
profile, including when some lines are parallel to the plane. -/
lemma plane_profile {S : Finset ℝ²} {G : Finset (S × S × S)} (X Z : S → ℝˣ)
    (lifted : ∀ e ∈ G, (Z e.2.2 : ℝ) • (e.2.2 : ℝ²) - (X e.1 : ℝ) • (e.1 : ℝ²)
      = ((Z e.2.2 : ℝ) - (X e.1 : ℝ)) • (e.2.1 : ℝ²))
    (L : ℝ² →ₗ[ℝ] ℝ) (c v : ℝ) (hv : v ≠ 0) :
    ∃ Y : S → ℝˣ, ∀ e ∈ G,
      (Z e.2.2 : ℝ) * (L e.2.2 + c) - (X e.1 : ℝ) * (L e.1 + c) = v →
      (Z e.2.2 : ℝ) - (X e.1 : ℝ) = (Y e.2.1 : ℝ) := by
  classical
  let Y := fun y : S => if h : L y + c = 0 then (1 : ℝˣ)
    else Units.mk0 (v / (L y + c)) (div_ne_zero hv h)
  refine ⟨Y,?_⟩
  intro e he level
  have linear : (Z e.2.2 : ℝ) * L e.2.2 - (X e.1 : ℝ) * L e.1 =
      ((Z e.2.2 : ℝ) - (X e.1 : ℝ)) * L e.2.1 := by
    simpa using congrArg L (lifted e he)
  have eqn : ((Z e.2.2 : ℝ) - (X e.1 : ℝ)) * (L e.2.1 + c) = v := by
    linear_combination level - linear
  have nonzero : L e.2.1 + c ≠ 0 := by
    intro h
    rw [h,mul_zero] at eqn
    exact hv eqn.symm
  simpa [Y,nonzero] using (eq_div_iff nonzero).2 eqn

/-- An affine height is interpolated by the same first-coordinate weights.
If the weighted endpoint heights coincide, the record is a midpoint after
homogeneous normalization by that height. The inverse heights then provide
both vertex factors used in the coherent case below. -/
lemma midpoint_chart {x y z : ℝ²} (L : ℝ² →ᵃ[ℝ] ℝ) (hx : x 0 ≠ y 0)
    (hz : z ∈ line[ℝ,x,y]) (nx : L x ≠ 0) (ny : L y ≠ 0) (nz : L z ≠ 0) :
    let A := (y 0 - z 0) / (y 0 - x 0)
    let B := (z 0 - x 0) / (y 0 - x 0)
    A * L x = B * L y →
    A * (2 / L z) = 1 / L x ∧ 2 / L z - 1 / L x = 1 / L y := by
  intro A B equal
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have hz0 : (1-t)*x 0 + t*y 0 = z 0 := by
    simpa [AffineMap.lineMap_apply_module] using congrArg (fun v : ℝ² => v 0) ht
  have hzL : (1-t)*L x + t*L y = L z := by
    have mapped := congrArg L ht
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module] at mapped
    exact mapped
  have hd : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hx.symm
  have hA : A = 1-t := (div_eq_iff hd).2 (by linear_combination hz0)
  have hB : B = t := (div_eq_iff hd).2 (by linear_combination -hz0)
  rw [← hA,← hB] at hzL
  have hx' : 2 * A * L x = L z := by linarith
  have hy' : 2 * B * L y = L z := by linarith
  have left : A * (2 / L z) = 1 / L x := by
    field_simp
    linear_combination hx'
  have right : B * (2 / L z) = 1 / L y := by
    field_simp
    linear_combination hy'
  refine ⟨left,?_⟩
  rw [← left,← right,hA,hB]
  ring

/-- Restricting records can only introduce additional missing triangles. -/
private lemma transfer {S : Finset ℝ²} {G F : Finset (S × S × S)} {j k : ℕ} {θ η : ℝ}
    {g g' : S → S → S → S → S → S → ℝ} (sub : G ⊆ F) (hk : j ≤ k) (hη : η ≤ θ)
    (eqn : ∀ x y z p q r : S, (x,y,p) ∈ G → (x,q,z) ∈ G → (r,y,z) ∈ G →
      g x y z p q r = g' x y z p q r) :
    let Extract := fun (F : Finset (S × S × S)) (k : ℕ) (η : ℝ)
      (g : S → S → S → S → S → S → ℝ) =>
      ∃ U ⊆ F, η * (S.card : ℝ)^2 ≤ U.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
        ∀ M : Finset (Finset (S × S × S)), (M : Set (Finset (S × S × S))).Pairwise Disjoint →
          (∀ E ∈ M, E ⊆ U ∧ ∃ x y z p q r : S,
            E = {(x,y,p),(x,q,z),(r,y,z)} ∧ (x,y,z) ∉ F ∧
            g x y z p q r ∉ K.image (fun u : ℝˣ => (u : ℝ))) → 6 * M.card ≤ U.card
    Extract G j θ g' → Extract F k η g := by
  intro Extract h
  obtain ⟨U,hUG,hU,K,hK,pack⟩ := h
  refine ⟨U,hUG.trans sub,(mul_le_mul_of_nonneg_right hη (sq_nonneg _)).trans hU,
    K,hK.trans hk,?_⟩
  intro M hM bad
  apply pack M hM
  intro E hE
  obtain ⟨hEU,x,y,z,p,q,r,rfl,hout,hval⟩ := bad E hE
  have hs := hEU.trans hUG
  have he := eqn x y z p q r (hs (by simp)) (hs (by simp)) (hs (by simp))
  exact ⟨hEU,x,y,z,p,q,r,rfl,fun hmem => hout (sub hmem),he ▸ hval⟩

/-- First-coefficient weights seldom factor on a dense set of records. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²), N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : Finset (S × S × S),
    (ExplicitDisjoint F ∧
     (F : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
     (∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
       line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
       (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
       (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1) ∧
     (∀ e ∈ F, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])) → ρ * (S.card : ℝ)^2 ≤ F.card →
    let c := fun x : S => (x : ℝ²) 0
    (∀ X Z : S → ℝˣ, ((F.filter (fun e =>
      ((c e.2.1 - c e.2.2) / (c e.2.1 - c e.1)) * (Z e.2.2 : ℝ) = (X e.1 : ℝ))).card : ℝ)
      < δ * (S.card : ℝ)^2) →
  ∃ U ⊆ F, η * (S.card : ℝ)^2 ≤ U.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
    ∀ M : Finset (Finset (S × S × S)), (M : Set (Finset (S × S × S))).Pairwise Disjoint →
      (∀ E ∈ M, E ⊆ U ∧ ∃ x y z p q r : S,
        E = {(x,y,p),(x,q,z),(r,y,z)} ∧ (x,y,z) ∉ F ∧
        (c q - c z) / (c q - c x) * ((c p - c x) / (c y - c p)) /
          ((c z - c r) / (c y - c r)) ∉ K.image (fun u : ℝˣ => (u : ℝ))) → 6 * M.card ≤ U.card

/-- Lifted differences have small mass on every nonzero plane level and on every
single-valued choice of length per middle direction. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²), N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ G : Finset (S × S × S),
    (ExplicitDisjoint G ∧
     (G : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
     (∀ e ∈ G, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
       line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
       (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
       (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1) ∧
     (∀ e ∈ G, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])) → ρ * (S.card : ℝ)^2 ≤ G.card →
    ∀ X Z : S → ℝˣ,
    (∀ e ∈ G, (Z e.2.2 : ℝ) • (e.2.2 : ℝ²) - (X e.1 : ℝ) • (e.1 : ℝ²) =
      ((Z e.2.2 : ℝ) - (X e.1 : ℝ)) • (e.2.1 : ℝ²)) →
    (∀ (L : ℝ² →ₗ[ℝ] ℝ) (c v : ℝ), v ≠ 0 →
      ((G.filter (fun e => (Z e.2.2 : ℝ) * (L e.2.2 + c) -
        (X e.1 : ℝ) * (L e.1 + c) = v)).card : ℝ) < ε * (S.card : ℝ)^2) →
    (∀ Y : S → ℝˣ, ((G.filter (fun e => ((Z e.2.2 : ℝ) - (X e.1 : ℝ)) = (Y e.2.1 : ℝ))).card : ℝ)
      < ε * (S.card : ℝ)^2) →
  ∃ U ⊆ G, η * (S.card : ℝ)^2 ≤ U.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
    ∀ M : Finset (Finset (S × S × S)), (M : Set (Finset (S × S × S))).Pairwise Disjoint →
      (∀ E ∈ M, E ⊆ U ∧ ∃ x y z p q r : S,
        E = {(x,y,p),(x,q,z),(r,y,z)} ∧ (x,y,z) ∉ G ∧
        ((Z p : ℝ) - (X x : ℝ)) / ((Z z : ℝ) - (X r : ℝ)) ∉ K.image (fun u : ℝˣ => (u : ℝ))) → 6 * M.card ≤ U.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  intro first second ρ hρ
  obtain ⟨δ,hδ,k₁,η₁,hη₁,N₁,one⟩ := first ρ hρ
  obtain ⟨ε,hε,k₂,η₂,hη₂,N₂,two⟩ := second δ hδ
  let k := max k₁ (max k₂ 1)
  let η := min η₁ (min η₂ ε)
  refine ⟨k,η,lt_min hη₁ (lt_min hη₂ hε),max N₁ N₂,?_⟩
  intro S hN cap F hd dens inj good lineMem
  let coord := fun x : S => (x : ℝ²) 0
  let gain := fun (x y z p q r : S) =>
    (coord q - coord z) / (coord q - coord x) * ((coord p - coord x) / (coord y - coord p)) /
    ((coord z - coord r) / (coord y - coord r))
  let Aligned := fun (X Z : S → ℝˣ) (e : S × S × S) =>
    ((coord e.2.1 - coord e.2.2) / (coord e.2.1 - coord e.1)) * (Z e.2.2 : ℝ) = (X e.1 : ℝ)
  let gap := fun (X Z : S → ℝˣ) (x z : S) => (Z z : ℝ) - (X x : ℝ)
  let Geometry := fun (F : Finset (S × S × S)) =>
    ExplicitDisjoint F ∧
    (F : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
    (∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
      (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1) ∧
    (∀ e ∈ F, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])
  let Extract := fun (F : Finset (S × S × S)) (k : ℕ) (η : ℝ)
      (g : S → S → S → S → S → S → ℝ) =>
    ∃ U ⊆ F, η * (S.card : ℝ)^2 ≤ U.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
      ∀ M : Finset (Finset (S × S × S)), (M : Set (Finset (S × S × S))).Pairwise Disjoint →
        (∀ E ∈ M, E ⊆ U ∧ ∃ x y z p q r : S,
          E = {(x,y,p),(x,q,z),(r,y,z)} ∧ (x,y,z) ∉ F ∧
          g x y z p q r ∉ K.image (fun u : ℝˣ => (u : ℝ))) → 6 * M.card ≤ U.card
  have mono {F G : Finset (S × S × S)}
      (h : Geometry F) (s : G ⊆ F) : Geometry G :=
    ⟨⟨fun _ _ _ _ hu hv => h.1.inj₀ (s hu) (s hv),
      fun _ _ _ _ hu hv => h.1.inj₁ (s hu) (s hv),
      fun _ _ _ _ hu hv => h.1.inj₂ (s hu) (s hv)⟩,
      fun _ hu _ hv => h.2.1 (s hu) (s hv),
      fun e he => h.2.2.1 e (s he), fun e he => h.2.2.2 e (s he)⟩
  have gain_eq {G : Finset (S × S × S)} (geom : Geometry G)
      {X Z : S → ℝˣ} (aligned : ∀ e ∈ G, Aligned X Z e)
      {x y z p q r : S} (hp : (x,y,p) ∈ G) (hq : (x,q,z) ∈ G) (hr : (r,y,z) ∈ G) :
      gain x y z p q r = gap X Z x p / gap X Z r z := by
    have P := barycentric_factors (aligned _ hp) (geom.2.2.1 _ hp).2.2.2.2.1
    have Q := barycentric_factors (aligned _ hq) (geom.2.2.1 _ hq).2.2.2.2.1
    have R := barycentric_factors (aligned _ hr) (geom.2.2.1 _ hr).2.2.2.2.1
    exact cancel_middle (X x) (Z z) Q.1 P.2.2 R.2.1
  have coherent {U : Finset (S × S × S)} (geom : Geometry U)
      {X Y Z : S → ℝˣ} (aligned : ∀ e ∈ U, Aligned X Z e)
      (same : ∀ e ∈ U, gap X Z e.1 e.2.2 = (Y e.2.1 : ℝ)) {ε : ℝ}
      (hU : ε * (S.card : ℝ)^2 ≤ U.card) : Extract U 1 ε gain := by
    refine ⟨U,Finset.Subset.rfl,hU,{1},by simp,?_⟩
    intro M _ bad
    suffices M = ∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro E hE
    obtain ⟨sub,x,y,z,p,q,r,rfl,_,hout⟩ := bad E hE
    have hp : (x,y,p) ∈ U := sub (by simp)
    have hq : (x,q,z) ∈ U := sub (by simp)
    have hr : (r,y,z) ∈ U := sub (by simp)
    have ep : gap X Z x p = (Y y : ℝ) := same _ hp
    have er : gap X Z r z = (Y y : ℝ) := same _ hr
    apply hout
    simp [gain_eq geom aligned hp hq hr,ep,er]
  have geo : Geometry F := ⟨hd,inj,good,lineMem⟩
  change Extract F k η gain
  have sameGain : ∀ x y z p q r : S, (x,y,p) ∈ F → (x,q,z) ∈ F → (r,y,z) ∈ F →
      gain x y z p q r = gain x y z p q r := by intros; rfl
  by_cases small : ∀ X Z : S → ℝˣ, ((F.filter (Aligned X Z)).card : ℝ) < δ * (S.card : ℝ)^2
  · exact transfer Finset.Subset.rfl (le_max_left ..) (min_le_left ..) sameGain
      (one S ((le_max_left ..).trans hN) cap F geo dens small)
  push Not at small
  obtain ⟨X,Z,hG⟩ := small
  let G := F.filter (Aligned X Z)
  have sub : G ⊆ F := Finset.filter_subset ..
  have geoG := mono geo sub
  have align : ∀ e ∈ G, Aligned X Z e := fun _ h => (Finset.mem_filter.mp h).2
  by_cases diffuse : ∀ Y : S → ℝˣ,
      ((G.filter (fun e => gap X Z e.1 e.2.2 = (Y e.2.1 : ℝ))).card : ℝ) < ε * (S.card : ℝ)^2
  · apply transfer sub ((le_max_left ..).trans (le_max_right ..))
      ((min_le_right ..).trans (min_le_left ..)) (fun _ _ _ _ _ _ => gain_eq geoG align)
    have lifted (e) (he : e ∈ G) :=
      lifted_difference (X e.1) (Z e.2.2) (geoG.2.2.1 e he).2.2.2.2.1
        (geoG.2.2.2 e he) (align e he)
    apply two S ((le_max_right ..).trans hN) cap G geoG hG X Z lifted _ diffuse
    intro L c v hv
    obtain ⟨Y,hY⟩ := plane_profile X Z lifted L c v hv
    refine lt_of_le_of_lt ?_ (diffuse Y)
    exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right G
      (fun e he h => hY e he h))
  push Not at diffuse
  obtain ⟨Y,hU⟩ := diffuse
  let U := G.filter (fun e => gap X Z e.1 e.2.2 = (Y e.2.1 : ℝ))
  have hUG : U ⊆ G := Finset.filter_subset ..
  apply transfer (hUG.trans sub) ((le_max_right ..).trans (le_max_right ..))
    ((min_le_right ..).trans (min_le_right ..)) (fun _ _ _ _ _ _ _ _ _ => rfl)
  exact coherent (mono geoG hUG) (fun e he => align e (hUG he))
    (fun _ he => (Finset.mem_filter.mp he).2) hU

end

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1_H2_R1
