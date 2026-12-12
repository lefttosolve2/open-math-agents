import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1

/-! Localize the angular mapping-class problem to twists compactly supported in
a punctured sphere. The first step removes the value and first derivative at a
marked direction using a normalized linear path. The second step realizes the
remaining germ by an isotopy. Both are dimension independent. Only the final
step, the mapping-class calculation for compactly supported twists, depends on
the exceptional dimensions. This refines the sphere formulation of @titxue. -/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1_H1_R1

open Set Filter
open scoped ContDiff Topology
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3

/-- Separate a smooth sphere map into a path from a linear isometry and a
positively homogeneous angular map with prescribed identity first jet. -/
def H1 : Prop :=
  ∀ n : ℕ, let E := EuclideanSpace ℝ (Fin n)
    ∀ f g : E → E,
      (∀ u, ‖u‖ = 1 → ‖f u‖ = 1 ∧ ‖g u‖ = 1 ∧ g (f u) = u ∧ f (g u) = u ∧
        ContDiffAt ℝ ∞ f u ∧ ContDiffAt ℝ ∞ g u) →
      ∀ p : E, ‖p‖ = 1 →
        ∃ (a : E ≃ₗᵢ[ℝ] E) (L : ℝ → E ≃ E) (h : E ≃ E),
          (∀ s x, ‖L s x‖ = ‖x‖) ∧ (∀ x, L 0 x = a x) ∧
          (∀ u, ‖u‖ = 1 → L 1 (h u) = f u) ∧
          (∀ s (x : E), x ≠ 0 →
            ContDiffAt ℝ ∞ (fun z : ℝ × E => L z.1 z.2) (s,x) ∧
            ContDiffAt ℝ ∞ (fun z : ℝ × E => (L z.1).symm z.2) (s,x)) ∧
          (∀ (r : ℝ), 0 ≤ r → ∀ x, h (r • x) = r • h x) ∧
          (∀ x, ‖h x‖ = ‖x‖) ∧
          (∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ h.symm x) ∧
          h p = p ∧ HasFDerivAt h (ContinuousLinearMap.id ℝ E) p

/-- Realize a germ with identity first jet at a direction by an angular
isotopy from the identity. -/
def H2 : Prop :=
  ∀ n : ℕ, let E := EuclideanSpace ℝ (Fin n)
    ∀ (h : E ≃ E) (p : E), ‖p‖ = 1 →
      (∀ (r : ℝ), 0 ≤ r → ∀ x, h (r • x) = r • h x) →
      (∀ x, ‖h x‖ = ‖x‖) → (∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ h x) →
      h p = p → HasFDerivAt h (ContinuousLinearMap.id ℝ E) p →
      ∃ C : ℝ → E ≃ E,
        (∀ s (r : ℝ), 0 ≤ r → ∀ x, C s (r • x) = r • C s x) ∧
        (∀ s x, ‖C s x‖ = ‖x‖) ∧ (∀ x, C 0 x = x) ∧
        ((C 1 : E → E) =ᶠ[𝓝 p] h) ∧
        ∀ s (x : E), x ≠ 0 →
          ContDiffAt ℝ ∞ (fun z : ℝ × E => C z.1 z.2) (s,x) ∧
          ContDiffAt ℝ ∞ (fun z : ℝ × E => (C z.1).symm z.2) (s,x)

/-- The remaining sphere twist is supported in a compact subset of one
punctured sphere, which is a single Euclidean stereographic chart. -/
def H3 : Prop :=
  ∀ n : ℕ, n ∈ ({6, 12, 56, 61} : Set ℕ) →
    let E := EuclideanSpace ℝ (Fin n)
    ∀ e : E ≃ E,
      (∀ (r : ℝ), 0 ≤ r → ∀ x, e (r • x) = r • e x) →
      (∀ x, ‖e x‖ = ‖x‖) →
      (∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ e x ∧ ContDiffAt ℝ ∞ e.symm x) →
      (∃ (p : E) (K : Set E), ‖p‖ = 1 ∧ IsCompact K ∧
        K ⊆ {u | ‖u‖ = 1 ∧ u ≠ p} ∧
        ∀ u, ‖u‖ = 1 → u ∉ K → e u = u) →
      ∃ (a : E ≃ₗᵢ[ℝ] E) (F G : ℝ × E → E),
        (∀ u, ‖u‖ = 1 → F (0,u) = a u ∧ F (1,u) = e u) ∧
        (∀ s u, ‖u‖ = 1 → ‖F (s,u)‖ = 1 ∧ ‖G (s,u)‖ = 1 ∧
          G (s,F (s,u)) = u ∧ F (s,G (s,u)) = u) ∧
        (∀ s ∈ Icc (0:ℝ) 1, ∀ u, ‖u‖ = 1 →
          ContDiffAt ℝ ∞ F (s,u) ∧ ContDiffAt ℝ ∞ G (s,u))

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem compact_support_off_point (e : E ≃ E) (p : E) (eqn : (e : E → E) =ᶠ[𝓝 p] id) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ {u | ‖u‖ = 1 ∧ u ≠ p} ∧
      ∀ u, ‖u‖ = 1 → u ∉ K → e u = u := by
  obtain ⟨ε,hε,agree⟩ := Metric.mem_nhds_iff.mp eqn
  let K := Metric.sphere (0:E) 1 \ Metric.ball p ε
  refine ⟨K,(isCompact_sphere (0:E) 1).diff Metric.isOpen_ball,?_,?_⟩
  · intro u hu
    refine ⟨by simpa [Metric.mem_sphere] using hu.1,?_⟩
    rintro rfl
    exact hu.2 (Metric.mem_ball_self hε)
  · intro u hu hK
    apply agree
    by_contra outside
    exact hK ⟨by simpa [Metric.mem_sphere] using hu,outside⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem inverse_norm_of_norm (e : E ≃ E) (h : ∀ x, ‖e x‖ = ‖x‖) (x : E) :
    ‖e.symm x‖ = ‖x‖ := by simpa only [Equiv.apply_symm_apply] using (h (e.symm x)).symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem nonzero_of_norm {u v : E} (same : ‖v‖ = ‖u‖) (hu : u ≠ 0) : v ≠ 0 :=
  norm_ne_zero_iff.mp (same ▸ norm_ne_zero_iff.mpr hu)

omit [FiniteDimensional ℝ E] in
theorem compose_family {F G : ℝ × E → E} {s : ℝ} {x : E}
    (outer : ContDiffAt ℝ ∞ F (s,G (s,x))) (inner : ContDiffAt ℝ ∞ G (s,x)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => F (z.1,G z)) (s,x) :=
  outer.comp (f := fun z : ℝ × E => (z.1,G z)) (s,x) (contDiffAt_fst.prodMk inner)

omit [FiniteDimensional ℝ E] in
theorem smooth_slice {F : ℝ × E → E} {s : ℝ} {x : E}
    (sm : ContDiffAt ℝ ∞ F (s,x)) : ContDiffAt ℝ ∞ (fun y => F (s,y)) x :=
  sm.comp (f := fun y : E => (s,y)) x (contDiffAt_const.prodMk contDiffAt_id)

end

/-- Conversely, the compact-support statement is already necessary for the
original angular problem. Together with the two dimension-free lemmas this
identifies precisely the remaining mapping-class calculation. -/
theorem compact_twists_necessary
    (allTwists : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1.H1) :
    H3 := by
  intro n hn E e _ norm sm _
  apply allTwists n hn e e.symm
  intro u hu
  have un : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  exact ⟨(norm u).trans hu,(inverse_norm_of_norm e norm u).trans hu,
    e.symm_apply_apply u,e.apply_symm_apply u,sm u un⟩

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1.H1 := by
  intro linearStep localStep compactStep n hn E f g fg
  have npos : 0 < n := by
    simp only [mem_insert_iff,mem_singleton_iff] at hn
    omega
  let p : E := EuclideanSpace.single (⟨0,npos⟩ : Fin n) (1:ℝ)
  have hp : ‖p‖ = 1 := by
    change ‖(EuclideanSpace.single (⟨0,npos⟩ : Fin n) (1:ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1
    simp
  obtain ⟨a,L,h,nL,L0,L1,sL,hom,norm,sm,fix,jet⟩ := linearStep n f g fg p hp
  obtain ⟨C,homC,nC,C0,agree,sC⟩ := localStep n h p hp hom norm (fun x hx => (sm x hx).1) fix jet
  let e := h.trans (C 1).symm
  have eqn : (e : E → E) =ᶠ[𝓝 p] id := by
    filter_upwards [agree] with x eq
    change (C 1).symm (h x) = x
    rw [←eq,Equiv.symm_apply_apply]
  obtain ⟨K,cK,subK,supp⟩ := compact_support_off_point e p eqn
  have homE (r : ℝ) (hr : 0 ≤ r) (x : E) : e (r • x) = r • e x := by
    change (C 1).symm (h (r • x)) = r • (C 1).symm (h x)
    rw [hom r hr,inverse_positive_homogeneous (C 1) (homC 1) r hr]
  have nE (x : E) : ‖e x‖ = ‖x‖ :=
    (inverse_norm_of_norm (C 1) (nC 1) (h x)).trans (norm x)
  have sE (x : E) (hx : x ≠ 0) : ContDiffAt ℝ ∞ e x ∧ ContDiffAt ℝ ∞ e.symm x := by
    have hnz := nonzero_of_norm (norm x) hx
    have cnz := nonzero_of_norm (nC 1 x) hx
    exact ⟨(smooth_slice (F := fun z : ℝ × E => (C z.1).symm z.2) (sC 1 _ hnz).2).comp x (sm x hx).1,
      ((sm _ cnz).2).comp x (smooth_slice (F := fun z : ℝ × E => C z.1 z.2) (sC 1 x hx).1)⟩
  obtain ⟨b,F,G,ends,units,smooth⟩ := compactStep n hn e homE nE sE ⟨p,K,hp,cK,subK,supp⟩
  let P (s : ℝ) := (C s).trans (L s)
  have nP (s : ℝ) (x : E) : ‖P s x‖ = ‖x‖ := (nL s _).trans (nC s _)
  have sP (s : ℝ) (x : E) (hx : x ≠ 0) :
      ContDiffAt ℝ ∞ (fun z : ℝ × E => P z.1 z.2) (s,x) ∧
      ContDiffAt ℝ ∞ (fun z : ℝ × E => (P z.1).symm z.2) (s,x) := by
    exact ⟨compose_family (F := fun z : ℝ × E => L z.1 z.2) (G := fun z : ℝ × E => C z.1 z.2)
        (sL s _ (nonzero_of_norm (nC s _) hx)).1 (sC s x hx).1,
      compose_family (F := fun z : ℝ × E => (C z.1).symm z.2) (G := fun z : ℝ × E => (L z.1).symm z.2)
        (sC s _ (nonzero_of_norm (inverse_norm_of_norm _ (nL s) _) hx)).2 (sL s x hx).2⟩
  let T (z : ℝ × E) := P z.1 (F z)
  let U (z : ℝ × E) := G (z.1,(P z.1).symm z.2)
  refine ⟨b.trans a,T,U,?_,?_,?_⟩
  · intro u hu
    constructor
    · change L 0 (C 0 (F (0,u))) = a (b u)
      rw [C0,L0,(ends u hu).1]
    · change L 1 (C 1 (F (1,u))) = f u
      rw [(ends u hu).2]
      change L 1 (C 1 ((C 1).symm (h u))) = f u
      rw [Equiv.apply_symm_apply,L1 u hu]
  · intro s u hu
    have hpre := (inverse_norm_of_norm (P s) (nP s) u).trans hu
    have ri := units s ((P s).symm u) hpre
    have li := units s u hu
    refine ⟨(nP s (F (s,u))).trans li.1,ri.2.1,?_,?_⟩
    · change G (s,(P s).symm (P s (F (s,u)))) = u
      rw [Equiv.symm_apply_apply,li.2.2.1]
    · change P s (F (s,G (s,(P s).symm u))) = u
      rw [ri.2.2.2,Equiv.apply_symm_apply]
  · intro s hs u hu
    have fUnit := (units s u hu).1
    have preUnit := (inverse_norm_of_norm (P s) (nP s) u).trans hu
    have un : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
    have fnz : F (s,u) ≠ 0 := norm_ne_zero_iff.mp (fUnit ▸ one_ne_zero)
    exact ⟨compose_family (F := fun z : ℝ × E => P z.1 z.2) (G := F) (sP s _ fnz).1
        (smooth s hs u hu).1,
      compose_family (F := G) (G := fun z : ℝ × E => (P z.1).symm z.2)
        (smooth s hs _ preUnit).2 (sP s u un).2⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1_H1_R1
