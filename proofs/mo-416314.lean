import OMAStatements.S_mo_416314

open OMA.S_mo_416314

namespace OMA.P_mo_416314

open scoped Topology BigOperators Filter
open Set Filter

lemma character_expTorus_single {n : ℕ} (w : Fin n → ℤ) (j : Fin n) (z : ℂ) :
    character w (expTorus (Pi.single j z)) = Complex.exp ((w j : ℂ) * z) := by
  unfold character expTorus
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [Finset.prod_eq_single j]
  · simp [Pi.single_eq_same, Complex.exp_int_mul]
  · intro m _ hm
    simp [Pi.single_eq_of_ne hm, Complex.exp_zero]
  · simp

lemma tangentDeterminant_eq {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (C : ToricChart n X) {x : X} (hx : x ∈ C.coords.source) :
    tangentDeterminant C x = (C.weights.det : ℂ) * ∏ i : Fin n, C.coords x i := by
  unfold tangentDeterminant
  have hderiv : ∀ i j : Fin n,
      deriv (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) 0 =
        C.coords x i * (C.weights i j : ℂ) := by
    intro i j
    have hfun : (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) =
        fun z : ℂ => Complex.exp ((C.weights i j : ℂ) * z) * C.coords x i := by
      ext z
      rw [C.equivariant (expTorus (Pi.single j z)) hx i, character_expTorus_single]
    rw [hfun]
    have h1 : HasDerivAt (fun z : ℂ => (C.weights i j : ℂ) * z) (C.weights i j : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (C.weights i j : ℂ)
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp ((C.weights i j : ℂ) * z) * C.coords x i)
        ((Complex.exp ((C.weights i j : ℂ) * 0) * (C.weights i j : ℂ)) * C.coords x i) 0 :=
      h1.cexp.mul_const (C.coords x i)
    rw [h2.deriv]
    simp [mul_comm]
  have hmat : (Matrix.of fun i j : Fin n =>
      deriv (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) 0) =
      Matrix.of fun i j : Fin n => C.coords x i * (Int.castRingHom ℂ).mapMatrix C.weights i j := by
    ext i j
    simp [hderiv i j]
  rw [hmat, Matrix.det_mul_column, ← RingHom.map_det, mul_comm]
  rfl

lemma character_ne_zero {n : ℕ} (w : Fin n → ℤ) (t : Torus n) :
    character w t ≠ 0 := by
  unfold character
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact Units.ne_zero _

lemma mem_orbit_identity_iff_coords_ne_zero {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) (k : Fin V.chartCount)
    {x : X} (hx : x ∈ (V.charts k).coords.source) :
    x ∈ orbit (n := n) V.identityPoint ↔ ∀ i : Fin n, (V.charts k).coords x i ≠ 0 := by
  constructor
  · rintro ⟨t, rfl⟩ i
    rw [(V.charts k).equivariant t (V.identity_mem k) i, V.identity_coords k, mul_one]
    exact character_ne_zero _ t
  · intro hne
    set C := V.charts k
    set u : ℤˣ := C.unimodular.unit
    set B : Matrix (Fin n) (Fin n) ℤ := (u⁻¹ : ℤˣ) • C.weights.adjugate
    have hAB : C.weights * B = 1 := by
      dsimp [B]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, ← C.unimodular.unit_spec]
      change (u⁻¹ : ℤˣ) • ((u : ℤˣ) • (1 : Matrix (Fin n) (Fin n) ℤ)) = 1
      rw [← mul_smul, inv_mul_cancel, one_smul]
    set w : Torus n := fun i => Units.mk0 (C.coords x i) (hne i)
    set t : Torus n := fun j => ∏ l : Fin n, (w l) ^ B j l
    have hzpow_sum : ∀ (a : ℂˣ) (s : Finset (Fin n)) (g : Fin n → ℤ),
        (∏ j ∈ s, a ^ g j) = a ^ (∑ j ∈ s, g j) := by
      intro a s g
      induction s using Finset.induction with
      | empty => simp
      | @insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]
    have hchar : ∀ i : Fin n, character (C.weights i) t = C.coords x i := by
      intro i
      unfold character
      have hprod : (∏ j : Fin n, (t j ^ C.weights i j : ℂˣ)) = w i := by
        have h1 : (∏ j : Fin n, (t j ^ C.weights i j : ℂˣ)) =
            ∏ j : Fin n, ∏ l : Fin n, (w l) ^ (B j l * C.weights i j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp [t]
          rw [← Finset.prod_zpow (fun l => w l ^ B j l) Finset.univ (C.weights i j)]
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [← zpow_mul]
        rw [h1, Finset.prod_comm]
        have h2 : (∏ l : Fin n, ∏ j : Fin n, w l ^ (B j l * C.weights i j)) =
            ∏ l : Fin n, w l ^ (∑ j : Fin n, C.weights i j * B j l) := by
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [hzpow_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [h2]
        have h3 : (∏ l : Fin n, w l ^ (∑ j : Fin n, C.weights i j * B j l)) =
            ∏ l : Fin n, if l = i then w i else 1 := by
          refine Finset.prod_congr rfl fun l _ => ?_
          have hmul : (∑ j : Fin n, C.weights i j * B j l) = (C.weights * B) i l := rfl
          rw [hmul, hAB]
          by_cases hli : l = i
          · subst hli; simp
          · simp [Matrix.one_apply, Ne.symm hli, hli]
        rw [h3]
        simp
      have hcoe : (∏ j : Fin n, ((t j ^ C.weights i j : ℂˣ) : ℂ)) =
          ((∏ j : Fin n, (t j ^ C.weights i j : ℂˣ) : ℂˣ) : ℂ) := by
        simp [Units.coe_prod]
      rw [hcoe, hprod]
      rfl
    have hcoord_eq : C.coords (t • V.identityPoint) = C.coords x := by
      ext i
      rw [C.equivariant t (V.identity_mem k) i, V.identity_coords k, mul_one, hchar i]
    have ht_src : t • V.identityPoint ∈ C.coords.source := C.invariant t (V.identity_mem k)
    have hpt : t • V.identityPoint = x := C.coords.injOn ht_src hx hcoord_eq
    exact ⟨t, hpt⟩

lemma isOpen_orbit_identity {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) :
    IsOpen (orbit (n := n) V.identityPoint) := by
  obtain ⟨k, _⟩ := V.cover V.identityPoint
  set C := V.charts k
  have hsub : orbit (n := n) V.identityPoint ⊆ C.coords.source := by
    rintro x ⟨t, rfl⟩
    exact C.invariant t (V.identity_mem k)
  have heq : orbit (n := n) V.identityPoint =
      C.coords.source ∩ C.coords ⁻¹' {z : Coordinates n | ∀ i : Fin n, z i ≠ 0} := by
    ext x
    constructor
    · intro hx
      refine ⟨hsub hx, ?_⟩
      exact (mem_orbit_identity_iff_coords_ne_zero V k (hsub hx)).mp hx
    · rintro ⟨hx, hne⟩
      exact (mem_orbit_identity_iff_coords_ne_zero V k hx).mpr hne
  rw [heq]
  have hopen_tgt : IsOpen {z : Coordinates n | ∀ i : Fin n, z i ≠ 0} := by
    have hset : {z : Coordinates n | ∀ i : Fin n, z i ≠ 0} =
        ⋂ i : Fin n, (fun z : Coordinates n => z i) ⁻¹' ({0}ᶜ) := by
      ext z; simp
    rw [hset]
    refine isOpen_iInter_of_finite fun i => ?_
    exact isOpen_compl_singleton.preimage (continuous_apply i)
  exact C.coords.isOpen_inter_preimage hopen_tgt

lemma sphereParameter_zero (p : ProjectiveLine) : sphereParameter p 0 = p := by
  induction p using OnePoint.rec with
  | infty => unfold sphereParameter; simp [OnePoint.elim]; rfl
  | coe a => unfold sphereParameter; simp [OnePoint.elim]; rfl

lemma sphereParameter_injective (p : ProjectiveLine) : Function.Injective (sphereParameter p) := by
  induction p using OnePoint.rec with
  | infty =>
    intro z₁ z₂ hz
    dsimp [sphereParameter, OnePoint.elim] at hz
    by_cases h1 : z₁ = 0 <;> by_cases h2 : z₂ = 0
    · simp [h1, h2]
    · exfalso
      simp only [h1, ↓reduceIte, h2] at hz
      exact OnePoint.infty_ne_coe _ hz
    · exfalso
      simp only [h1, ↓reduceIte, h2] at hz
      exact OnePoint.coe_ne_infty _ hz
    · simp only [h1, ↓reduceIte, h2] at hz
      exact inv_injective (OnePoint.coe_injective hz)
  | coe a =>
    intro z₁ z₂ hz
    dsimp [sphereParameter, OnePoint.elim] at hz
    have h := OnePoint.coe_injective hz
    exact add_left_cancel h

lemma continuousAt_sphereParameter_zero (p : ProjectiveLine) :
    ContinuousAt (sphereParameter p) 0 := by
  induction p using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, sphereParameter_zero]
    rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨_, hKcp⟩
    obtain ⟨R, hR⟩ := hKcp.isBounded.subset_closedBall (0 : ℂ)
    have hpos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    set r : ℝ := (max R 1)⁻¹
    have hr : 0 < r := inv_pos.mpr hpos
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun z hz => ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    dsimp [sphereParameter, OnePoint.elim]
    by_cases hz0 : z = 0
    · subst hz0; right; simp [OnePoint.elim]; rfl
    · simp only [hz0, ↓reduceIte]
      left
      refine ⟨z⁻¹, ?_, rfl⟩
      intro hmem
      have hnorm : ‖z⁻¹‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have hnorm' : ‖z‖⁻¹ ≤ max R 1 := by
        rw [← norm_inv]
        exact le_trans hnorm (le_max_left R 1)
      have hlt : max R 1 < ‖z‖⁻¹ := lt_inv_of_lt_inv₀ (norm_pos_iff.mpr hz0) hz
      exact not_lt_of_ge hnorm' hlt
  | coe a =>
    rw [ContinuousAt, sphereParameter_zero]
    have hfun : sphereParameter (a : ProjectiveLine) = fun z => ((a + z : ℂ) : ProjectiveLine) := by
      ext z; rfl
    rw [hfun]
    have hc : ContinuousAt (fun z : ℂ => ((a + z : ℂ) : ProjectiveLine)) 0 :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_const.add continuousAt_id)
    simpa only [ContinuousAt, add_zero] using hc

lemma sphereParameter_image_mem_nhds (p : ProjectiveLine) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    sphereParameter p '' U ∈ 𝓝 p := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine Filter.mem_of_superset ?_ (Set.image_mono hball)
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.hasBasis_nhds_infty.mem_iff]
    refine ⟨Metric.closedBall 0 r⁻¹, ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 r⁻¹⟩, ?_⟩
    rintro q (⟨w, hw, rfl⟩ | hq)
    · have hw' : r⁻¹ < ‖w‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hw0 : w ≠ 0 := by
        intro hw0
        subst hw0
        simp only [norm_zero] at hw'
        exact not_lt_of_ge (inv_nonneg.mpr hr.le) hw'
      have hwinv : w⁻¹ ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_inv]
        exact inv_lt_of_inv_lt₀ hr hw'
      refine ⟨w⁻¹, hwinv, ?_⟩
      simp [sphereParameter, OnePoint.elim, inv_ne_zero hw0]
      rfl
    · have hqi : q = OnePoint.infty := hq
      subst hqi
      exact ⟨0, Metric.mem_ball_self hr, sphereParameter_zero _⟩
  | coe a =>
    have hopen : IsOpen (sphereParameter (a : ProjectiveLine) '' Metric.ball 0 r) := by
      have himg : sphereParameter (a : ProjectiveLine) '' Metric.ball 0 r =
          ((↑) : ℂ → ProjectiveLine) '' ((fun z => a + z) '' Metric.ball 0 r) := by
        ext q
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨a + z, ⟨z, hz, rfl⟩, rfl⟩
        · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨z, hz, rfl⟩
      rw [himg]
      refine OnePoint.isOpenMap_coe _ ?_
      exact (Homeomorph.addLeft a).isOpenMap _ Metric.isOpen_ball
    refine hopen.mem_nhds ?_
    refine ⟨0, Metric.mem_ball_self hr, ?_⟩
    exact sphereParameter_zero _

lemma sphereParameter_eventually_nhds {p : ProjectiveLine} {P : ProjectiveLine → Prop}
    (h : ∀ᶠ z in 𝓝 0, P (sphereParameter p z)) : ∀ᶠ q in 𝓝 p, P q := by
  rw [Filter.eventually_iff] at h ⊢
  refine Filter.mem_of_superset (sphereParameter_image_mem_nhds p h) ?_
  rintro q ⟨z, hz, rfl⟩
  exact hz

lemma sphereParameter_eventually_nhdsNE {p : ProjectiveLine} {P : ProjectiveLine → Prop}
    (h : ∀ᶠ z in 𝓝[≠] 0, P (sphereParameter p z)) : ∀ᶠ q in 𝓝[≠] p, P q := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  refine sphereParameter_eventually_nhds ?_
  filter_upwards [h] with z hz hzp
  apply hz
  intro hz0
  subst hz0
  exact hzp (sphereParameter_zero p)

lemma nhdsNE_projectiveLine_neBot (p : ProjectiveLine) : (𝓝[≠] p).NeBot := by
  have h0 : (𝓝[≠] (0 : ℂ)).NeBot := inferInstance
  rw [Filter.neBot_iff]
  intro hbot
  have hev : ∀ᶠ q in 𝓝[≠] p, False := by
    rw [hbot]
    exact Filter.mem_bot
  have h0ev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
    rw [eventually_nhdsWithin_iff] at hev ⊢
    have hcs : Tendsto (sphereParameter p) (𝓝 0) (𝓝 p) := by
      simpa only [ContinuousAt, sphereParameter_zero] using continuousAt_sphereParameter_zero p
    have hcomp : ∀ᶠ z in 𝓝 (0 : ℂ), sphereParameter p z ∈ {q : ProjectiveLine | q ≠ p → False} :=
      hcs.eventually hev
    filter_upwards [hcomp] with z hz hz0
    apply hz
    intro hzp
    exact hz0 ((sphereParameter_injective p) (hzp.trans (sphereParameter_zero p).symm))
  exact h0.ne (Filter.empty_mem_iff_bot.mp (Filter.eventually_iff.mp h0ev))

lemma eventually_mem_orbit_nhdsNE {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) (u : ProjectiveLine → X)
    (hu : IsHolomorphicCurve V u) (h_hit : ∃ p₀, u p₀ ∈ orbit (n := n) V.identityPoint) :
    ∀ p : ProjectiveLine, ∀ᶠ q in 𝓝[≠] p, u q ∈ orbit (n := n) V.identityPoint := by
  set S : Set X := orbit (n := n) V.identityPoint
  set A : Set ProjectiveLine := {p | ∀ᶠ q in 𝓝 p, u q ∉ S}
  set B : Set ProjectiveLine := {p | ∀ᶠ q in 𝓝[≠] p, u q ∈ S}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    exact eventually_eventually_nhds.mpr hp
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hp' : ∀ᶠ q in 𝓝 p, q ≠ p → u q ∈ S := eventually_nhdsWithin_iff.mp hp
    filter_upwards [eventually_eventually_nhds.mpr hp'] with q hq
    change ∀ᶠ r in 𝓝[≠] q, u r ∈ S
    rw [eventually_nhdsWithin_iff]
    by_cases hqp : q = p
    · subst hqp
      exact hp'
    · filter_upwards [hq, eventually_ne_nhds hqp] with r hr hrp _
      exact hr hrp
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_iff]
    rintro p ⟨hpA, hpB⟩
    have h1 : ∀ᶠ q in 𝓝[≠] p, u q ∉ S := nhdsWithin_le_nhds hpA
    have h2 : ∀ᶠ q in 𝓝[≠] p, False := by
      filter_upwards [h1, hpB] with q hq1 hq2
      exact hq1 hq2
    haveI : (𝓝[≠] p).NeBot := nhdsNE_projectiveLine_neBot p
    exact (Filter.NeBot.ne ‹_›) (Filter.eventually_false_iff_eq_bot.mp h2)
  have hAB_cover : Set.univ ⊆ A ∪ B := by
    intro p _
    set k := Classical.choose (V.cover (u p))
    have hup : u p ∈ (V.charts k).coords.source := Classical.choose_spec (V.cover (u p))
    have ha : AnalyticAt ℂ (fun z => (V.charts k).coords (u (sphereParameter p z))) 0 :=
      hu.2 p k hup
    have hprod : AnalyticAt ℂ (fun z => ∏ i : Fin n, (V.charts k).coords (u (sphereParameter p z)) i) 0 := by
      have heq : (fun z => ∏ i : Fin n, (V.charts k).coords (u (sphereParameter p z)) i) =
          ∏ i : Fin n, (fun z => (V.charts k).coords (u (sphereParameter p z)) i) := by
        ext z; simp
      rw [heq]
      refine Finset.analyticAt_prod Finset.univ fun i _ => ?_
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _).comp ha
    have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), u (sphereParameter p z) ∈ (V.charts k).coords.source := by
      have hcont : ContinuousAt (fun z => u (sphereParameter p z)) 0 :=
        (hu.1.continuousAt).comp (continuousAt_sphereParameter_zero p)
      have hmem : (V.charts k).coords.source ∈ 𝓝 (u (sphereParameter p 0)) := by
        rw [sphereParameter_zero]
        exact (V.charts k).coords.open_source.mem_nhds hup
      exact hcont hmem
    rcases hprod.eventually_eq_zero_or_eventually_ne_zero with hz | hnz
    · left
      change ∀ᶠ q in 𝓝 p, u q ∉ S
      refine sphereParameter_eventually_nhds ?_
      filter_upwards [hz, hsrc] with z hfz hzsrc hmem
      have hne := (mem_orbit_identity_iff_coords_ne_zero V k hzsrc).mp hmem
      have hprod_ne : (∏ i : Fin n, (V.charts k).coords (u (sphereParameter p z)) i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => hne i
      exact hprod_ne hfz
    · right
      change ∀ᶠ q in 𝓝[≠] p, u q ∈ S
      refine sphereParameter_eventually_nhdsNE ?_
      have hsrc' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), u (sphereParameter p z) ∈ (V.charts k).coords.source :=
        nhdsWithin_le_nhds hsrc
      filter_upwards [hnz, hsrc'] with z hfz hzsrc
      rw [mem_orbit_identity_iff_coords_ne_zero V k hzsrc]
      intro i hi
      apply hfz
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  obtain ⟨p₀, hp₀⟩ := h_hit
  have hp₀B : p₀ ∈ B := by
    change ∀ᶠ q in 𝓝[≠] p₀, u q ∈ S
    exact nhdsWithin_le_nhds ((isOpen_orbit_identity V).preimage hu.1 |>.mem_nhds hp₀)
  have hsub : A ∪ B = Set.univ := Set.univ_subset_iff.mp hAB_cover
  have hpre : IsPreconnected (Set.univ : Set ProjectiveLine) := isPreconnected_univ
  rcases hpre.subset_or_subset hA_open hB_open hAB_disj (by rw [hsub]) with hA | hB
  · exfalso
    have : p₀ ∈ A := hA (Set.mem_univ p₀)
    exact Set.disjoint_left.mp hAB_disj this hp₀B
  · intro p
    exact hB (Set.mem_univ p)

lemma finite_notMem_orbit {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) (u : ProjectiveLine → X)
    (hu : IsHolomorphicCurve V u) (h_hit : ∃ p₀, u p₀ ∈ orbit (n := n) V.identityPoint) :
    ({p : ProjectiveLine | u p ∉ orbit (n := n) V.identityPoint}).Finite := by
  set s : Set ProjectiveLine := {p : ProjectiveLine | u p ∉ orbit (n := n) V.identityPoint}
  have hs_closed : IsClosed s := by
    change IsClosed (u ⁻¹' (orbit (n := n) V.identityPoint)ᶜ)
    exact (isOpen_orbit_identity V).isClosed_compl.preimage hu.1
  have hs_compact : IsCompact s := hs_closed.isCompact
  have hs_discrete : IsDiscrete s := by
    rw [isDiscrete_iff_nhdsNE]
    intro p _
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [eventually_mem_orbit_nhdsNE V u hu h_hit p] with q hq
    exact not_not.mpr hq
  exact hs_compact.finite hs_discrete

lemma analyticOrderAt_coord_ne_top {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) (u : ProjectiveLine → X)
    (hu : IsHolomorphicCurve V u) (h_hit : ∃ p₀, u p₀ ∈ orbit (n := n) V.identityPoint)
    (p : ProjectiveLine) (i : Fin n) :
    analyticOrderAt (fun z => (chartAt V (u p)).coords (u (sphereParameter p z)) i) 0 ≠ ⊤ := by
  set k := Classical.choose (V.cover (u p))
  have hup : u p ∈ (V.charts k).coords.source := Classical.choose_spec (V.cover (u p))
  change analyticOrderAt (fun z => (V.charts k).coords (u (sphereParameter p z)) i) 0 ≠ ⊤
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have horb : ∀ᶠ q in 𝓝[≠] p, u q ∈ orbit (n := n) V.identityPoint :=
    eventually_mem_orbit_nhdsNE V u hu h_hit p
  have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), u (sphereParameter p z) ∈ (V.charts k).coords.source := by
    have hcont : ContinuousAt (fun z => u (sphereParameter p z)) 0 :=
      (hu.1.continuousAt).comp (continuousAt_sphereParameter_zero p)
    have hmem : (V.charts k).coords.source ∈ 𝓝 (u (sphereParameter p 0)) := by
      rw [sphereParameter_zero]
      exact (V.charts k).coords.open_source.mem_nhds hup
    exact hcont hmem
  have horb0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), u (sphereParameter p z) ∈ orbit (n := n) V.identityPoint := by
    rw [eventually_nhdsWithin_iff] at horb ⊢
    have hcomp : ∀ᶠ z in 𝓝 (0 : ℂ),
        sphereParameter p z ∈ {q : ProjectiveLine | q ≠ p → u q ∈ orbit (n := n) V.identityPoint} := by
      have hcs : Tendsto (sphereParameter p) (𝓝 0) (𝓝 p) := by
        simpa only [ContinuousAt, sphereParameter_zero] using continuousAt_sphereParameter_zero p
      exact hcs.eventually horb
    filter_upwards [hcomp] with z hz hz0
    apply hz
    intro hzp
    exact hz0 ((sphereParameter_injective p) (hzp.trans (sphereParameter_zero p).symm))
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (V.charts k).coords (u (sphereParameter p z)) i ≠ 0 := by
    filter_upwards [horb0, nhdsWithin_le_nhds hsrc] with z hzo hzs
    exact (mem_orbit_identity_iff_coords_ne_zero V k hzs).mp hzo i
  have hzero : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (V.charts k).coords (u (sphereParameter p z)) i = 0 := nhdsWithin_le_nhds htop
  have hfalse : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
    filter_upwards [hne, hzero] with z h1 h2
    exact h1 h2
  haveI : (𝓝[≠] (0 : ℂ)).NeBot := inferInstance
  exact (Filter.NeBot.ne ‹_›) (Filter.eventually_false_iff_eq_bot.mp hfalse)

lemma analyticOrderNatAt_prod_fin {n : ℕ} (f : Fin n → ℂ → ℂ)
    (hf : ∀ i : Fin n, AnalyticAt ℂ (f i) 0)
    (hne : ∀ i : Fin n, analyticOrderAt (f i) 0 ≠ ⊤) :
    analyticOrderNatAt (fun z => ∏ i : Fin n, f i z) 0 =
      ∑ i : Fin n, analyticOrderNatAt (f i) 0 := by
  have hgen : ∀ s : Finset (Fin n),
      analyticOrderNatAt (fun z => ∏ i ∈ s, f i z) 0 =
        ∑ i ∈ s, analyticOrderNatAt (f i) 0 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero]
    | @insert a s has ih =>
      have hprod_eq : (fun z => ∏ i ∈ insert a s, f i z) =
          (f a) * (fun z => ∏ i ∈ s, f i z) := by
        ext z
        simp [Finset.prod_insert has]
      have ha_an : AnalyticAt ℂ (f a) 0 := hf a
      have hs_an : AnalyticAt ℂ (fun z => ∏ i ∈ s, f i z) 0 := by
        have heq : (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, f i := by ext z; simp
        rw [heq]
        exact Finset.analyticAt_prod s fun i _ => hf i
      have hs_ne : analyticOrderAt (fun z => ∏ i ∈ s, f i z) 0 ≠ ⊤ := by
        intro htop
        rw [analyticOrderAt_eq_top] at htop
        have h1 : ∀ i ∈ s, ∀ᶠ z in 𝓝[≠] (0 : ℂ), f i z ≠ 0 := by
          intro i _
          rcases (hf i).eventually_eq_zero_or_eventually_ne_zero with hz | hnz
          · exfalso; exact hne i (analyticOrderAt_eq_top.mpr hz)
          · exact hnz
        have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i ∈ s, f i z ≠ 0 :=
          (Filter.eventually_all_finset s).mpr h1
        have h3 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∏ i ∈ s, f i z = 0 := nhdsWithin_le_nhds htop
        have hfalse : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
          filter_upwards [h2, h3] with z hz2 hz3
          exact Finset.prod_ne_zero_iff.mpr hz2 hz3
        haveI : (𝓝[≠] (0 : ℂ)).NeBot := inferInstance
        exact (Filter.NeBot.ne ‹_›) (Filter.eventually_false_iff_eq_bot.mp hfalse)
      rw [hprod_eq, analyticOrderNatAt_mul ha_an hs_an (hne a) hs_ne, ih, Finset.sum_insert has]
  exact hgen Finset.univ

lemma boundaryDivisors_finite {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) :
    (boundaryDivisors V).Finite := by
  let S : Set (Set X) :=
    Set.range (fun p : Fin V.chartCount × Fin n => coordinateDivisor (V.charts p.1) p.2)
  have hS : S.Finite := Set.finite_range _
  refine hS.subset ?_
  rintro D ⟨k, i, _, rfl⟩
  exact ⟨(k, i), rfl⟩

lemma pointwise_order_eq {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) (u : ProjectiveLine → X)
    (hu : IsHolomorphicCurve V u) (h_hit : ∃ p₀, u p₀ ∈ orbit (n := n) V.identityPoint)
    (p : ProjectiveLine) :
    (analyticOrderNatAt
      (fun z => tangentDeterminant (chartAt V (u p)) (u (sphereParameter p z))) 0 : ℤ) =
      ∑ᶠ D : boundaryDivisors V, localIntersection (chartAt V (u p)) u p D.val := by
  classical
  set k := Classical.choose (V.cover (u p))
  set C := V.charts k
  have hC : chartAt V (u p) = C := rfl
  rw [hC]
  have hup : u p ∈ C.coords.source := Classical.choose_spec (V.cover (u p))
  have ha : AnalyticAt ℂ (fun z => C.coords (u (sphereParameter p z))) 0 := hu.2 p k hup
  have hfa : ∀ i : Fin n, AnalyticAt ℂ (fun z => C.coords (u (sphereParameter p z)) i) 0 :=
    fun i => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _).comp ha
  have hne : ∀ i : Fin n,
      analyticOrderAt (fun z => C.coords (u (sphereParameter p z)) i) 0 ≠ ⊤ :=
    fun i => analyticOrderAt_coord_ne_top V u hu h_hit p i
  have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), u (sphereParameter p z) ∈ C.coords.source := by
    have hcont : ContinuousAt (fun z => u (sphereParameter p z)) 0 :=
      (hu.1.continuousAt).comp (continuousAt_sphereParameter_zero p)
    have hmem : C.coords.source ∈ 𝓝 (u (sphereParameter p 0)) := by
      rw [sphereParameter_zero]
      exact C.coords.open_source.mem_nhds hup
    exact hcont hmem
  have hev : (fun z => tangentDeterminant C (u (sphereParameter p z))) =ᶠ[𝓝 0]
      (fun z => (C.weights.det : ℂ) * ∏ i : Fin n, C.coords (u (sphereParameter p z)) i) := by
    filter_upwards [hsrc] with z hz
    exact tangentDeterminant_eq C hz
  have hdet_ne : (C.weights.det : ℂ) ≠ 0 := by
    have hu_int : IsUnit C.weights.det := C.unimodular
    intro h0
    have h0' : C.weights.det = 0 := Int.cast_eq_zero.mp h0
    rw [h0'] at hu_int
    exact not_isUnit_zero hu_int
  have hprod_an : AnalyticAt ℂ (fun z => ∏ i : Fin n, C.coords (u (sphereParameter p z)) i) 0 := by
    have heq : (fun z => ∏ i : Fin n, C.coords (u (sphereParameter p z)) i) =
        ∏ i : Fin n, (fun z => C.coords (u (sphereParameter p z)) i) := by
      ext z; simp
    rw [heq]
    exact Finset.analyticAt_prod Finset.univ fun i _ => hfa i
  have hprod_ne : analyticOrderAt (fun z => ∏ i : Fin n, C.coords (u (sphereParameter p z)) i) 0 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ∀ᶠ z in 𝓝[≠] (0 : ℂ), C.coords (u (sphereParameter p z)) i ≠ 0 := by
      intro i _
      rcases (hfa i).eventually_eq_zero_or_eventually_ne_zero with hz | hnz
      · exfalso; exact hne i (analyticOrderAt_eq_top.mpr hz)
      · exact hnz
    have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i : Fin n, C.coords (u (sphereParameter p z)) i ≠ 0 := by
      simpa using (Filter.eventually_all_finset Finset.univ).mpr h1
    have h3 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∏ i : Fin n, C.coords (u (sphereParameter p z)) i = 0 :=
      nhdsWithin_le_nhds htop
    have hfalse : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [h2, h3] with z hz2 hz3
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hz2 i) hz3
    haveI : (𝓝[≠] (0 : ℂ)).NeBot := inferInstance
    exact (Filter.NeBot.ne ‹_›) (Filter.eventually_false_iff_eq_bot.mp hfalse)
  have hconst_ord : analyticOrderAt (fun _ : ℂ => (C.weights.det : ℂ)) 0 = 0 :=
    (analyticAt_const (v := (C.weights.det : ℂ))).analyticOrderAt_eq_zero.mpr hdet_ne
  have hconst_ne : analyticOrderAt (fun _ : ℂ => (C.weights.det : ℂ)) 0 ≠ ⊤ := by
    rw [hconst_ord]
    exact ENat.zero_ne_top
  have hconst_nat : analyticOrderNatAt (fun _ : ℂ => (C.weights.det : ℂ)) 0 = 0 := by
    simp [analyticOrderNatAt, hconst_ord]
  have hlhs : analyticOrderNatAt (fun z => tangentDeterminant C (u (sphereParameter p z))) 0 =
      ∑ i : Fin n, analyticOrderNatAt (fun z => C.coords (u (sphereParameter p z)) i) 0 := by
    have hord := congrArg ENat.toNat (analyticOrderAt_congr hev)
    change analyticOrderNatAt (fun z => tangentDeterminant C (u (sphereParameter p z))) 0 =
        analyticOrderNatAt ((fun _ : ℂ => (C.weights.det : ℂ)) *
          (fun z => ∏ i : Fin n, C.coords (u (sphereParameter p z)) i)) 0 at hord
    rw [hord, analyticOrderNatAt_mul analyticAt_const hprod_an hconst_ne hprod_ne,
      hconst_nat, zero_add]
    exact analyticOrderNatAt_prod_fin _ hfa hne
  have hinv_zero : ∀ i ∈ C.invertibleCoords,
      analyticOrderNatAt (fun z => C.coords (u (sphereParameter p z)) i) 0 = 0 := by
    intro i hi
    by_contra hnz
    have hzero_val := apply_eq_zero_of_analyticOrderNatAt_ne_zero hnz
    rw [sphereParameter_zero] at hzero_val
    have htgt : C.coords (u p) ∈ C.coords.target := C.coords.map_source hup
    rw [C.target_eq] at htgt
    exact htgt i hi hzero_val
  have hlhs' : (analyticOrderNatAt (fun z => tangentDeterminant C (u (sphereParameter p z))) 0 : ℤ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ C.invertibleCoords),
        (analyticOrderNatAt (fun z => C.coords (u (sphereParameter p z)) i) 0 : ℤ) := by
    rw [hlhs, Nat.cast_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∉ C.invertibleCoords)]
    have hzero_part : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∉ C.invertibleCoords),
        (analyticOrderNatAt (fun z => C.coords (u (sphereParameter p z)) i) 0 : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hi
      simp [hinv_zero i hi]
    rw [hzero_part, add_zero]
  rw [hlhs']
  set B_fin : Finset (Set X) := (boundaryDivisors_finite V).toFinset
  haveI : Fintype (boundaryDivisors V) := (boundaryDivisors_finite V).fintype
  rw [finsum_eq_sum_of_fintype]
  have hsum_eq : (∑ D : boundaryDivisors V, localIntersection C u p D.val) =
      ∑ D ∈ B_fin, localIntersection C u p D := by
    refine Finset.sum_bij (fun D _ => D.val) ?_ ?_ ?_ ?_
    · intro D _
      exact (boundaryDivisors_finite V).mem_toFinset.mpr D.prop
    · intro D₁ _ D₂ _ h
      exact Subtype.ext h
    · intro D hD
      exact ⟨⟨D, (boundaryDivisors_finite V).mem_toFinset.mp hD⟩, Finset.mem_univ _, rfl⟩
    · intro D _
      rfl
  rw [hsum_eq]
  have hmaps : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ C.invertibleCoords),
      coordinateDivisor C i ∈ B_fin := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (boundaryDivisors_finite V).mem_toFinset.mpr ⟨k, i, hi, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun D _ => ?_
  unfold localIntersection
  rw [Finset.filter_filter]

lemma tangentDeterminant_ne_zero_of_mem_orbit {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) {x : X}
    (hx : x ∈ orbit (n := n) V.identityPoint) :
    tangentDeterminant (chartAt V x) x ≠ 0 := by
  set k := Classical.choose (V.cover x)
  have hxk : x ∈ (V.charts k).coords.source := Classical.choose_spec (V.cover x)
  change tangentDeterminant (V.charts k) x ≠ 0
  rw [tangentDeterminant_eq (V.charts k) hxk]
  apply mul_ne_zero
  · have hu : IsUnit (V.charts k).weights.det := (V.charts k).unimodular
    intro h0
    rw [Int.cast_eq_zero.mp h0] at hu
    exact not_isUnit_zero hu
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    exact (mem_orbit_identity_iff_coords_ne_zero V k hxk).mp hx i

lemma localIntersection_eq_zero_of_mem_orbit {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MulAction (Torus n) X] (V : SmoothToricVariety n X) (u : ProjectiveLine → X)
    {p : ProjectiveLine} (hp : u p ∈ orbit (n := n) V.identityPoint) (D : Set X) :
    localIntersection (chartAt V (u p)) u p D = 0 := by
  classical
  unfold localIntersection
  refine Finset.sum_eq_zero fun i _ => ?_
  set k := Classical.choose (V.cover (u p))
  have hup : u p ∈ (V.charts k).coords.source := Classical.choose_spec (V.cover (u p))
  change (analyticOrderNatAt (fun z => (V.charts k).coords (u (sphereParameter p z)) i) 0 : ℤ) = 0
  rw [Nat.cast_eq_zero]
  by_contra hnz
  have hzero_val := apply_eq_zero_of_analyticOrderNatAt_ne_zero hnz
  rw [sphereParameter_zero] at hzero_val
  exact (mem_orbit_identity_iff_coords_ne_zero V k hup).mp hp i hzero_val

end OMA.P_mo_416314

theorem OMA.solution : type_of% @OMA.S_mo_416314.main := by
  intro n X _ _ _ V u hu h_hit
  classical
  have hs_fin : ({p : ProjectiveLine | u p ∉ orbit (n := n) V.identityPoint}).Finite :=
    OMA.P_mo_416314.finite_notMem_orbit V u hu h_hit
  set S_fin : Finset ProjectiveLine := hs_fin.toFinset
  have hlhs_supp :
      Function.support (fun p : ProjectiveLine =>
        (analyticOrderNatAt
          (fun z => tangentDeterminant (chartAt V (u p)) (u (sphereParameter p z))) 0 : ℤ)) ⊆
        (S_fin : Set ProjectiveLine) := by
    intro p hp
    rw [Function.mem_support, ne_eq, Nat.cast_eq_zero] at hp
    rw [Finset.mem_coe, hs_fin.mem_toFinset]
    intro horb
    have hzero_val := apply_eq_zero_of_analyticOrderNatAt_ne_zero hp
    rw [OMA.P_mo_416314.sphereParameter_zero] at hzero_val
    exact OMA.P_mo_416314.tangentDeterminant_ne_zero_of_mem_orbit V horb hzero_val
  have hrhs_supp : ∀ D : Set X,
      Function.support (fun p : ProjectiveLine =>
        localIntersection (chartAt V (u p)) u p D) ⊆ (S_fin : Set ProjectiveLine) := by
    intro D p hp
    rw [Function.mem_support, ne_eq] at hp
    rw [Finset.mem_coe, hs_fin.mem_toFinset]
    intro horb
    exact hp (OMA.P_mo_416314.localIntersection_eq_zero_of_mem_orbit V u horb D)
  haveI : Fintype (boundaryDivisors V) := (OMA.P_mo_416314.boundaryDivisors_finite V).fintype
  unfold firstChernNumber intersectionNumber
  rw [finsum_eq_sum_of_support_subset _ hlhs_supp]
  rw [finsum_eq_sum_of_fintype]
  have hrhs_rewrite :
      (∑ D : boundaryDivisors V, ∑ᶠ p : ProjectiveLine,
        localIntersection (chartAt V (u p)) u p D.val) =
      ∑ D : boundaryDivisors V, ∑ p ∈ S_fin,
        localIntersection (chartAt V (u p)) u p D.val := by
    refine Finset.sum_congr rfl fun D _ => ?_
    exact finsum_eq_sum_of_support_subset _ (hrhs_supp D.val)
  rw [hrhs_rewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [OMA.P_mo_416314.pointwise_order_eq V u hu h_hit p, finsum_eq_sum_of_fintype]
