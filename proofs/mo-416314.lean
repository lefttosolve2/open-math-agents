import OMAStatements.S_mo_416314
import Mathlib

-- Problem: mo-416314
-- Upstream: https://mathoverflow.net/questions/416314
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_416314
open OMA.S_mo_416314
open scoped BigOperators Topology Matrix
open Filter Set

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (Torus n) X]

noncomputable def cm (C : ToricChart n X) : Matrix (Fin n) (Fin n) ℂ :=
  C.weights.map (Int.castRingHom ℂ)

lemma cm_unit (C : ToricChart n X) : IsUnit (cm C).det := by
  change IsUnit (((Int.castRingHom ℂ).mapMatrix C.weights).det)
  rw [← RingHom.map_det]
  exact C.unimodular.map (Int.castRingHom ℂ)

lemma char_exp (w : Fin n → ℤ) (v : Coordinates n) :
    character w (expTorus v) = Complex.exp (∑ j, (w j : ℂ) * v j) := by
  rw [character, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Units.val_zpow_eq_zpow_val, Complex.exp_int_mul]
  rfl

lemma orbit_chart (V : SmoothToricVariety n X) (k : Fin V.chartCount) {x : X}
    (hx : x ∈ (V.charts k).coords.source) :
    x ∈ orbit (n := n) V.identityPoint ↔ ∀ i, (V.charts k).coords x i ≠ 0 := by
  classical
  let C := V.charts k
  change _ ↔ ∀ i, C.coords x i ≠ 0
  constructor
  · rintro ⟨t, rfl⟩ i
    rw [C.equivariant t (V.identity_mem k), V.identity_coords k, mul_one]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => Units.ne_zero _
  · intro h
    let v : Coordinates n := (cm C)⁻¹ *ᵥ (fun i => Complex.log (C.coords x i))
    have hv : cm C *ᵥ v = fun i => Complex.log (C.coords x i) := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (cm_unit C), Matrix.one_mulVec]
    refine ⟨expTorus v, ?_⟩
    apply C.coords.injOn (C.invariant _ (V.identity_mem k)) hx
    ext i
    rw [C.equivariant _ (V.identity_mem k), V.identity_coords k, mul_one, char_exp]
    have hi : ∑ j, (C.weights i j : ℂ) * v j = Complex.log (C.coords x i) :=
      congrFun hv i
    rw [hi, Complex.exp_log (h i)]

lemma tangent_formula (C : ToricChart n X) {x : X} (hx : x ∈ C.coords.source) :
    tangentDeterminant C x = (∏ i, C.coords x i) * (cm C).det := by
  classical
  have hmat : (Matrix.of fun i j : Fin n =>
      deriv (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) 0) =
      Matrix.diagonal (C.coords x) * (cm C) := by
    ext i j
    rw [Matrix.diagonal_mul]
    change deriv (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) 0 =
      C.coords x i * (C.weights i j : ℂ)
    have heq : (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) =
        fun z : ℂ => Complex.exp ((C.weights i j : ℂ) * z) * C.coords x i := by
      funext z
      rw [C.equivariant _ hx, char_exp, Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    rw [heq]
    simp [mul_comm]
  rw [tangentDeterminant, hmat, Matrix.det_mul, Matrix.det_diagonal]


lemma inv_map : map (Inv.inv : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) = cocompact ℂ := by
  apply le_antisymm
  · rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  · have hne : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 :=
      isCompact_singleton.compl_mem_cocompact
    have hinv : Tendsto (Inv.inv : ℂ → ℂ) (cocompact ℂ) (𝓝[≠] (0 : ℂ)) := by
      rw [nhdsWithin, tendsto_inf]
      refine ⟨?_, tendsto_principal.mpr ?_⟩
      · rw [← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_cobounded
      · filter_upwards [hne] with z hz
        simpa using hz
    calc
      cocompact ℂ = map (Inv.inv : ℂ → ℂ) (map (Inv.inv : ℂ → ℂ) (cocompact ℂ)) := by
        rw [map_map]
        simp
      _ ≤ _ := map_mono hinv

lemma sphere_zero (p : ProjectiveLine) (z : ℂ) : sphereParameter p z = p ↔ z = 0 := by
  classical
  induction p using OnePoint.rec with
  | infty => by_cases hz : z = 0 <;> simp [sphereParameter, hz]
  | coe a =>
    change ((a + z : ℂ) : ProjectiveLine) = (a : ProjectiveLine) ↔ z = 0
    rw [OnePoint.coe_eq_coe]
    simp

lemma sphere_map (p : ProjectiveLine) : map (sphereParameter p) (𝓝 0) = 𝓝 p := by
  classical
  induction p using OnePoint.rec with
  | infty =>
    have hs : 𝓝 (0 : ℂ) = (𝓝[≠] (0 : ℂ)) ⊔ pure 0 := by
      rw [← nhdsWithin_singleton, ← nhdsWithin_union, compl_union_self, nhdsWithin_univ]
    have hEq : sphereParameter (OnePoint.infty : ProjectiveLine) =ᶠ[𝓝[≠] (0 : ℂ)]
        (OnePoint.some ∘ Inv.inv) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [mem_compl_iff, mem_singleton_iff] at hz
      simp [sphereParameter, hz]
    rw [hs, map_sup, map_congr hEq, ← map_map, inv_map,
      OnePoint.nhds_infty_eq, coclosedCompact_eq_cocompact, map_pure]
    simp [sphereParameter]
  | coe a =>
    rw [OnePoint.nhds_coe_eq, ← map_add_left_nhds_zero a, map_map]
    rfl

lemma sphere_eventually (p : ProjectiveLine) (P : ProjectiveLine → Prop) :
    (∀ᶠ z in 𝓝 (0 : ℂ), P (sphereParameter p z)) ↔ ∀ᶠ q in 𝓝 p, P q := by
  rw [← sphere_map p, eventually_map]

lemma sphere_tendsto (p : ProjectiveLine) :
    Tendsto (sphereParameter p) (𝓝 0) (𝓝 p) := (sphere_map p).le

lemma chart_mem_eventually (V : SmoothToricVariety n X) {u : ProjectiveLine → X}
    (hu : IsHolomorphicCurve V u) {p : ProjectiveLine} {k : Fin V.chartCount}
    (hp : u p ∈ (V.charts k).coords.source) :
    ∀ᶠ z in 𝓝 (0 : ℂ), u (sphereParameter p z) ∈ (V.charts k).coords.source :=
  ((hu.1.continuousAt (x := p)).tendsto.comp (sphere_tendsto p)).eventually
    ((V.charts k).coords.open_source.mem_nhds hp)

lemma coord_analytic (V : SmoothToricVariety n X) {u : ProjectiveLine → X}
    (hu : IsHolomorphicCurve V u) {p : ProjectiveLine} {k : Fin V.chartCount}
    (hp : u p ∈ (V.charts k).coords.source) (i : Fin n) :
    AnalyticAt ℂ (fun z => (V.charts k).coords (u (sphereParameter p z)) i) 0 :=
  analyticAt_pi_iff.mp (hu.2 p k hp) i


def bad (V : SmoothToricVariety n X) (u : ProjectiveLine → X) : Set ProjectiveLine :=
  {p | u p ∉ orbit (n := n) V.identityPoint}

lemma bad_dichotomy (V : SmoothToricVariety n X) {u : ProjectiveLine → X}
    (hu : IsHolomorphicCurve V u) (p : ProjectiveLine) :
    bad V u ∈ 𝓝 p ∨ ∀ᶠ q in 𝓝 p, q ≠ p → q ∉ bad V u := by
  obtain ⟨k, hk⟩ := V.cover (u p)
  let f : ℂ → ℂ := fun z => ∏ i, (V.charts k).coords (u (sphereParameter p z)) i
  have ha : AnalyticAt ℂ f 0 :=
    Finset.analyticAt_fun_prod _ fun i _ => coord_analytic V hu hk i
  have hiff : ∀ᶠ z in 𝓝 (0 : ℂ), sphereParameter p z ∈ bad V u ↔ f z = 0 := by
    filter_upwards [chart_mem_eventually V hu hk] with z hz
    change (u (sphereParameter p z) ∉ orbit V.identityPoint) ↔ f z = 0
    rw [orbit_chart V k hz]
    simp [f, Finset.prod_eq_zero_iff]
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    apply (sphere_eventually p (fun q => q ∈ bad V u)).mp
    filter_upwards [h, hiff] with z hz hh
    exact hh.mpr hz
  · right
    apply (sphere_eventually p (fun q => q ≠ p → q ∉ bad V u)).mp
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h, hiff] with z hz hh hne hb
    exact hz (by simpa [sphere_zero] using hne) (hh.mp hb)

lemma bad_interior_empty (V : SmoothToricVariety n X) {u : ProjectiveLine → X}
    (hu : IsHolomorphicCurve V u)
    (hex : ∃ p, u p ∈ orbit (n := n) V.identityPoint) :
    interior (bad V u) = ∅ := by
  have hcl : IsClosed (interior (bad V u)) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    rcases bad_dichotomy V hu p with h | h
    · exact False.elim (hp (mem_interior_iff_mem_nhds.mpr h))
    · filter_upwards [h] with q hq
      intro hqi
      have hqb := interior_subset hqi
      by_cases heq : q = p
      · exact hp (heq ▸ hqi)
      · exact hq heq hqb
  rcases isClopen_iff.mp ⟨hcl, isOpen_interior⟩ with h | h
  · exact h
  · obtain ⟨p, hp⟩ := hex
    exact False.elim (interior_subset (show p ∈ interior (bad V u) by rw [h]; trivial) hp)

lemma bad_finite (V : SmoothToricVariety n X) {u : ProjectiveLine → X}
    (hu : IsHolomorphicCurve V u)
    (hex : ∃ p, u p ∈ orbit (n := n) V.identityPoint) :
    (bad V u).Finite := by
  have hI := bad_interior_empty V hu hex
  let F : ProjectiveLine → Set ProjectiveLine := fun p => bad V u ∩ {p}
  have hloc : LocallyFinite F := by
    intro p
    rcases bad_dichotomy V hu p with h | h
    · have hp := mem_interior_iff_mem_nhds.mpr h
      rw [hI] at hp
      exact False.elim hp
    · refine ⟨{q | q ≠ p → q ∉ bad V u}, h, (finite_singleton p).subset ?_⟩
      intro q hq
      obtain ⟨r, ⟨hr, hrq⟩, hrt⟩ := hq
      simp only [mem_singleton_iff] at hrq
      subst r
      change q = p
      by_contra hne
      exact hrt hne hr
  have hfin := hloc.finite_nonempty_of_compact
  apply hfin.subset
  intro p hp
  exact ⟨p, hp, rfl⟩

lemma coord_ne_top (V : SmoothToricVariety n X) {u : ProjectiveLine → X}
    (hu : IsHolomorphicCurve V u)
    (hex : ∃ p, u p ∈ orbit (n := n) V.identityPoint)
    {p : ProjectiveLine} {k : Fin V.chartCount}
    (hk : u p ∈ (V.charts k).coords.source) (i : Fin n) :
    analyticOrderAt (fun z => (V.charts k).coords (u (sphereParameter p z)) i) 0 ≠ ⊤ := by
  intro h
  have hev := analyticOrderAt_eq_top.mp h
  have hb : bad V u ∈ 𝓝 p := by
    apply (sphere_eventually p (fun q => q ∈ bad V u)).mp
    filter_upwards [hev, chart_mem_eventually V hu hk] with z hz hsrc
    change u (sphereParameter p z) ∉ orbit V.identityPoint
    intro horb
    exact (orbit_chart V k hsrc).mp horb i hz
  have hi := mem_interior_iff_mem_nhds.mpr hb
  rw [bad_interior_empty V hu hex] at hi
  exact hi


lemma order_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    analyticOrderAt (fun z => ∏ i ∈ s, f i z) 0 =
      ∑ i ∈ s, analyticOrderAt (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [analyticOrderAt_eq_zero]
  | insert a s ha ih =>
    have heq : (fun z => ∏ i ∈ insert a s, f i z) =
        f a * (fun z => ∏ i ∈ s, f i z) := by
      funext z
      simp [Finset.prod_insert ha]
    rw [heq, analyticOrderAt_mul (hf a) (s.analyticAt_fun_prod fun i _ => hf i),
      ih, Finset.sum_insert ha]

noncomputable def coOrder (C : ToricChart n X) (u : ProjectiveLine → X)
    (p : ProjectiveLine) (i : Fin n) : ℤ :=
  analyticOrderNatAt (fun z => C.coords (u (sphereParameter p z)) i) 0

lemma det_order (V : SmoothToricVariety n X) {u : ProjectiveLine → X}
    (hu : IsHolomorphicCurve V u)
    (hex : ∃ p, u p ∈ orbit (n := n) V.identityPoint)
    {p : ProjectiveLine} {k : Fin V.chartCount}
    (hk : u p ∈ (V.charts k).coords.source) :
    (analyticOrderNatAt
      (fun z => tangentDeterminant (V.charts k) (u (sphereParameter p z))) 0 : ℤ) =
      ∑ i, coOrder (V.charts k) u p i := by
  let C := V.charts k
  let f : Fin n → ℂ → ℂ := fun i z => C.coords (u (sphereParameter p z)) i
  let g : ℂ → ℂ := fun z => ∏ i, f i z
  have hf : ∀ i, AnalyticAt ℂ (f i) 0 := coord_analytic V hu hk
  have hg : AnalyticAt ℂ g 0 := Finset.analyticAt_fun_prod _ fun i _ => hf i
  have hcongr : (fun z => tangentDeterminant C (u (sphereParameter p z))) =ᶠ[𝓝 0]
      (g * fun _ => (cm C).det) := by
    filter_upwards [chart_mem_eventually V hu hk] with z hz
    exact tangent_formula C hz
  have hc0 : analyticOrderAt (fun _ : ℂ => (cm C).det) 0 = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (cm_unit C).ne_zero)
  have horder : analyticOrderAt (fun z => tangentDeterminant C (u (sphereParameter p z))) 0 =
      ∑ i, analyticOrderAt (f i) 0 := by
    rw [analyticOrderAt_congr hcongr, analyticOrderAt_mul hg analyticAt_const, hc0, add_zero]
    exact order_prod Finset.univ f hf
  change ((analyticOrderAt (fun z => tangentDeterminant C (u (sphereParameter p z))) 0).toNat : ℤ)
    = ∑ i, (analyticOrderNatAt (f i) 0 : ℤ)
  rw [horder, ENat.toNat_sum (fun i _ => coord_ne_top V hu hex hk i), Nat.cast_sum]
  rfl

lemma chartAt_src (V : SmoothToricVariety n X) (x : X) :
    x ∈ (chartAt V x).coords.source :=
  Classical.choose_spec (V.cover x)

lemma coord_order_zero (C : ToricChart n X) (u : ProjectiveLine → X)
    (p : ProjectiveLine) (i : Fin n) (hi : C.coords (u p) i ≠ 0) :
    coOrder C u p i = 0 := by
  have hp : sphereParameter p 0 = p := (sphere_zero p 0).mpr rfl
  have h : analyticOrderAt (fun z => C.coords (u (sphereParameter p z)) i) 0 = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (by simpa only [hp] using hi))
  simp [coOrder, analyticOrderNatAt, h]

lemma boundary_finite (V : SmoothToricVariety n X) : (boundaryDivisors V).Finite := by
  apply (Set.finite_range (fun a : Fin V.chartCount × Fin n =>
    coordinateDivisor (V.charts a.1) a.2)).subset
  rintro D ⟨k, i, _, rfl⟩
  exact ⟨(k, i), rfl⟩

lemma local_group (V : SmoothToricVariety n X) [Fintype (boundaryDivisors V)]
    (u : ProjectiveLine → X) (p : ProjectiveLine) :
    ∑ D : boundaryDivisors V, localIntersection (chartAt V (u p)) u p D.val =
    ∑ i, coOrder (chartAt V (u p)) u p i := by
  classical
  let k := Classical.choose (V.cover (u p))
  let C := V.charts k
  have hk : u p ∈ C.coords.source := chartAt_src V (u p)
  change ∑ D : boundaryDivisors V, localIntersection C u p D.val =
    ∑ i, coOrder C u p i
  simp only [localIntersection, Finset.sum_filter]
  change (∑ D : boundaryDivisors V, ∑ i : Fin n,
    if i ∉ C.invertibleCoords ∧ coordinateDivisor C i = D.val then coOrder C u p i else 0) =
    ∑ i, coOrder C u p i
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ C.invertibleCoords
  · have hn : C.coords (u p) i ≠ 0 := by
      have ht := C.coords.map_source hk
      rw [C.target_eq] at ht
      exact ht i hi
    simp [hi, coord_order_zero C u p i hn]
  · let D : boundaryDivisors V := ⟨coordinateDivisor C i, ⟨k, i, hi, rfl⟩⟩
    rw [Finset.sum_eq_single D]
    · simp [D, hi]
    · intro E _ hE
      have hne : coordinateDivisor C i ≠ E.val := by
        intro h
        apply hE
        apply Subtype.ext
        exact h.symm
      simp [hne]
    · simp

end OMA.Aux_mo_416314

open OMA.S_mo_416314 OMA.Aux_mo_416314
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_416314.main := by
  classical
  intro n X _ _ _ V u hu hex
  let : Fintype (boundaryDivisors V) := (boundary_finite V).fintype
  let P := (bad_finite V hu hex).toFinset
  have hz : ∀ p ∉ P, ∀ i, coOrder (chartAt V (u p)) u p i = 0 := by
    intro p hp i
    have hb : p ∉ bad V u := by simpa [P] using hp
    have horb : u p ∈ orbit (n := n) V.identityPoint := by
      by_contra h
      exact hb h
    let k := Classical.choose (V.cover (u p))
    have hk : u p ∈ (V.charts k).coords.source := chartAt_src V (u p)
    exact coord_order_zero _ u p i ((orbit_chart V k hk).mp horb i)
  have hd : ∀ p : ProjectiveLine,
      (analyticOrderNatAt
        (fun z => tangentDeterminant (chartAt V (u p)) (u (sphereParameter p z))) 0 : ℤ) =
      ∑ i, coOrder (chartAt V (u p)) u p i := by
    intro p
    exact det_order V hu hex (chartAt_src V (u p))
  have hL : (Function.support fun p : ProjectiveLine =>
      (analyticOrderNatAt
        (fun z => tangentDeterminant (chartAt V (u p)) (u (sphereParameter p z))) 0 : ℤ)) ⊆
      (P : Set ProjectiveLine) := by
    intro p hp
    by_contra hn
    apply hp
    change (analyticOrderNatAt
      (fun z => tangentDeterminant (chartAt V (u p)) (u (sphereParameter p z))) 0 : ℤ) = 0
    rw [hd]
    exact Finset.sum_eq_zero fun i _ => hz p hn i
  have hS : ∀ D : boundaryDivisors V,
      intersectionNumber V u D.val =
        ∑ p ∈ P, localIntersection (chartAt V (u p)) u p D.val := by
    intro D
    unfold intersectionNumber
    apply finsum_eq_sum_of_support_subset
    intro p hp
    by_contra hn
    apply hp
    unfold localIntersection
    exact Finset.sum_eq_zero fun i _ => hz p hn i
  rw [firstChernNumber, finsum_eq_sum_of_support_subset _ hL, finsum_eq_sum_of_fintype]
  simp_rw [hS]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [hd, local_group V u p]
