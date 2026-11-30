import OMAStatements.S_mo_259963
import Mathlib

namespace OMA.S_mo_259963_Proof

open OMA.S_mo_259963

private lemma addCircle_coe_isSerreFibration :
    IsSerreFibration ((↑) : ℝ → AddCircle (1 : ℝ)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  refine ⟨cov.continuous, fun k H f h0 => ?_⟩
  exact ⟨cov.liftHomotopy H f h0, cov.liftHomotopy_lifts H f h0, cov.liftHomotopy_zero H f h0⟩

private lemma exists_path_lift {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {q : E → B} (hq : IsSerreFibration q) (γ : C(unitInterval, B)) (e : E)
    (he : γ 0 = q e) :
    ∃ Γ : C(unitInterval, E), (∀ t, q (Γ t) = γ t) ∧ Γ 0 = e := by
  let H : C(unitInterval × (Fin 0 → unitInterval), B) :=
    ⟨fun p => γ p.1, γ.continuous.comp continuous_fst⟩
  let f : C(Fin 0 → unitInterval, E) := ContinuousMap.const _ e
  have h0 : ∀ z : Fin 0 → unitInterval, H (0, z) = q (f z) := fun _ => he
  obtain ⟨H', hlift, hinit⟩ := hq.2 0 H f h0
  refine ⟨⟨fun t => H' (t, Fin.elim0), H'.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun t => ?_, ?_⟩
  · exact congrFun hlift (t, Fin.elim0)
  · exact hinit Fin.elim0

private lemma int_valued_continuous_unitInterval_eq_zero (h : unitInterval → ℝ)
    (hcont : Continuous h) (hint : ∀ t, ∃ z : ℤ, h t = (z : ℝ)) (h0 : h 0 = 0) :
    ∀ t, h t = 0 := by
  let S : Set unitInterval := {t | h t = 0}
  have hS_closed : IsClosed S := isClosed_singleton.preimage hcont
  have hS_eq : S = h ⁻¹' Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    ext t
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo]
    rcases hint t with ⟨z, hz⟩
    rw [hz]
    constructor
    · intro hz0; rw [hz0]; constructor <;> norm_num
    · rintro ⟨h1, h2⟩
      have hz1 : (-1 : ℤ) < z := by
        have : ((-1 : ℤ) : ℝ) < (z : ℝ) := by norm_num; linarith
        exact Int.cast_lt.mp this
      have hz2 : z < (1 : ℤ) := by
        have : (z : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; linarith
        exact Int.cast_lt.mp this
      have hz0 : z = 0 := by omega
      simp [hz0]
  have hS_open : IsOpen S := by
    rw [hS_eq]
    exact isOpen_Ioo.preimage hcont
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, h0⟩
  intro t
  have ht : t ∈ S := hS_univ.symm ▸ Set.mem_univ t
  exact ht

private lemma weaklyEquiv_zerothHomotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : WeaklyEquiv X Y) : Nonempty (ZerothHomotopy X ≃ ZerothHomotopy Y) := by
  have hP : ∀ (A B : Σ T : Type, TopologicalSpace T),
      Relation.EqvGen
        (fun (A B : Σ T : Type, TopologicalSpace T) =>
          letI := A.2; letI := B.2
          ∃ f : C(A.1, B.1), IsWeakHomotopyEquiv f)
        A B →
      letI := A.2; letI := B.2
      Nonempty (ZerothHomotopy A.1 ≃ ZerothHomotopy B.1) := by
    intro A B hrel
    induction hrel with
    | rel A B hab =>
      let := A.2; let := B.2
      rcases hab with ⟨f, hf⟩
      exact ⟨Equiv.ofBijective (pi0Map f) hf.1⟩
    | refl A =>
      let := A.2
      exact ⟨Equiv.refl _⟩
    | symm A B _ ih =>
      let := A.2; let := B.2
      rcases ih with ⟨e⟩
      exact ⟨e.symm⟩
    | trans A B C _ _ ih1 ih2 =>
      let := A.2; let := B.2; let := C.2
      rcases ih1 with ⟨e₁⟩
      rcases ih2 with ⟨e₂⟩
      exact ⟨e₁.trans e₂⟩
  exact hP ⟨X, inferInstance⟩ ⟨Y, inferInstance⟩ h

private lemma finite_zerothHomotopy_of_finite_cw {K : Type} [TopologicalSpace K]
    [Topology.CWComplex (Set.univ : Set K)] [Topology.CWComplex.Finite (Set.univ : Set K)] :
    Finite (ZerothHomotopy K) := by
  have hcells : Finite (Σ n, Topology.RelCWComplex.cell (Set.univ : Set K) n) :=
    Topology.RelCWComplex.finite_cells_of_finite (C := (Set.univ : Set K))
  refine Finite.of_surjective
    (fun c : Σ n, Topology.RelCWComplex.cell (Set.univ : Set K) n =>
      ZerothHomotopy.mk (Topology.RelCWComplex.map (C := (Set.univ : Set K)) c.1 c.2 0)) ?_
  intro y
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective y
  have hx : x ∈ (Set.univ : Set K) := Set.mem_univ x
  rw [← Topology.CWComplex.union (C := (Set.univ : Set K))] at hx
  simp only [Set.mem_iUnion] at hx
  rcases hx with ⟨n, j, hxmem⟩
  rw [Topology.RelCWComplex.closedCell] at hxmem
  rcases hxmem with ⟨u, hu, hux⟩
  refine ⟨⟨n, j⟩, ?_⟩
  apply Quotient.sound
  have hcont : ContinuousOn (Topology.RelCWComplex.map (C := (Set.univ : Set K)) n j)
      (Metric.closedBall (0 : Fin n → ℝ) 1) :=
    Topology.RelCWComplex.continuousOn n j
  have hseg : Continuous (fun t : unitInterval => (t : ℝ) • u) :=
    continuous_subtype_val.smul continuous_const
  have hseg_mem : ∀ t : unitInterval, (t : ℝ) • u ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    intro t
    have h0mem : (0 : Fin n → ℝ) ∈ Metric.closedBall (0 : Fin n → ℝ) 1 :=
      Metric.mem_closedBall_self (by norm_num)
    have hconv := convex_closedBall (0 : Fin n → ℝ) 1 h0mem hu
      (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
    simpa using hconv
  refine ⟨{
    toFun := fun t => Topology.RelCWComplex.map (C := (Set.univ : Set K)) n j ((t : ℝ) • u)
    continuous_toFun := hcont.comp_continuous hseg hseg_mem
    source' := by simp
    target' := by simpa using hux }⟩

end OMA.S_mo_259963_Proof

open OMA.S_mo_259963 OMA.S_mo_259963_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_259963.main := by
  intro hall
  obtain ⟨En, hTop, q, g, Φ, hq, _, hΦ, hwe, hfib⟩ :=
    hall ℝ (AddCircle (1 : ℝ)) ((↑) : ℝ → AddCircle (1 : ℝ)) addCircle_coe_isSerreFibration
  obtain ⟨c0, hc0⟩ := hwe.1.2 (ZerothHomotopy.mk (0 : ℝ))
  obtain ⟨y0, hy0⟩ := ZerothHomotopy.mk_surjective c0
  obtain ⟨⟨n, x0, _⟩, _⟩ := Quot.exists_rep y0
  let f : C(En n, ℝ) :=
    ⟨fun x => Φ (Quot.mk (TelescopeRel En (fun m => g m)) ⟨n, x, 0⟩),
      Φ.continuous.comp
        (continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)))⟩
  have hf_proj : ∀ x : En n, ((f x : ℝ) : AddCircle (1 : ℝ)) = q n x := fun x => hΦ n x 0
  let γ0 : C(unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun t => (((1 - (t : ℝ)) * f x0 : ℝ) : AddCircle (1 : ℝ)),
      (continuous_quotient_mk').comp ((continuous_const.sub continuous_subtype_val).mul continuous_const)⟩
  have hγ0 : γ0 0 = q n x0 := by
    change (((1 - (0 : ℝ)) * f x0 : ℝ) : AddCircle (1 : ℝ)) = q n x0
    simpa using hf_proj x0
  obtain ⟨Γ0, hΓ0_lift, _⟩ := exists_path_lift (hq n) γ0 x0 hγ0
  let e0 : En n := Γ0 1
  have he0_q : q n e0 = (0 : AddCircle (1 : ℝ)) := by
    have h1 := hΓ0_lift 1
    simpa [e0, γ0] using h1
  have he0_int : ∃ m0 : ℤ, f e0 = (m0 : ℝ) := by
    have h0 : ((f e0 : ℝ) : AddCircle (1 : ℝ)) = 0 := (hf_proj e0).trans he0_q
    rw [AddCircle.coe_eq_zero_iff] at h0
    rcases h0 with ⟨m0, hm0⟩
    exact ⟨m0, by simpa using hm0.symm⟩
  rcases he0_int with ⟨m0, hm0⟩
  let F := {x : En n // q n x = (0 : AddCircle (1 : ℝ))}
  have hF_int : ∀ x : F, ∃ z : ℤ, f x.1 = (z : ℝ) := by
    intro x
    have h0 : ((f x.1 : ℝ) : AddCircle (1 : ℝ)) = 0 := (hf_proj x.1).trans x.2
    rw [AddCircle.coe_eq_zero_iff] at h0
    rcases h0 with ⟨z, hz⟩
    exact ⟨z, by simpa using hz.symm⟩
  have hlift_k : ∀ k : ℤ, ∃ ek : F, f ek.1 = ((m0 + k : ℤ) : ℝ) := by
    intro k
    let γk : C(unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun t => (((m0 : ℝ) + (k : ℝ) * (t : ℝ) : ℝ) : AddCircle (1 : ℝ)),
        (continuous_quotient_mk').comp
          (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩
    have hγk0 : γk 0 = q n e0 := by
      change (((m0 : ℝ) + (k : ℝ) * (0 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = q n e0
      rw [mul_zero, add_zero, ← hm0, hf_proj e0]
    obtain ⟨Γk, hΓk_lift, hΓk0⟩ := exists_path_lift (hq n) γk e0 hγk0
    let hk : unitInterval → ℝ := fun t => f (Γk t) - ((m0 : ℝ) + (k : ℝ) * (t : ℝ))
    have hk_cont : Continuous hk :=
      (f.continuous.comp Γk.continuous).sub
        (continuous_const.add (continuous_const.mul continuous_subtype_val))
    have hk_int : ∀ t, ∃ z : ℤ, hk t = (z : ℝ) := by
      intro t
      have h0 : ((hk t : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        change ((f (Γk t) - ((m0 : ℝ) + (k : ℝ) * (t : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = 0
        rw [QuotientAddGroup.mk_sub, hf_proj (Γk t), hΓk_lift t]
        exact sub_self _
      rw [AddCircle.coe_eq_zero_iff] at h0
      rcases h0 with ⟨z, hz⟩
      exact ⟨z, by simpa using hz.symm⟩
    have hk0 : hk 0 = 0 := by
      change f (Γk 0) - ((m0 : ℝ) + (k : ℝ) * (0 : ℝ)) = 0
      rw [hΓk0, hm0]; ring
    have hk1 : hk 1 = 0 := int_valued_continuous_unitInterval_eq_zero hk hk_cont hk_int hk0 1
    have hq1 : q n (Γk 1) = (0 : AddCircle (1 : ℝ)) := by
      rw [hΓk_lift 1]
      change (((m0 : ℝ) + (k : ℝ) * (1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨m0 + k, by simp⟩
    refine ⟨⟨Γk 1, hq1⟩, ?_⟩
    change f (Γk 1) - ((m0 : ℝ) + (k : ℝ) * (1 : ℝ)) = 0 at hk1
    push_cast
    linarith
  let ψ : F → ℤ := fun x => Int.floor (f x.1)
  have hψ_eq : ∀ x : F, (ψ x : ℝ) = f x.1 := by
    intro x
    rcases hF_int x with ⟨z, hz⟩
    simp only [ψ, hz, Int.floor_intCast]
  have hψ_joined : ∀ x y : F, Joined x y → ψ x = ψ y := by
    rintro x y ⟨γ⟩
    let h : unitInterval → ℝ := fun t => f (γ t).1 - f x.1
    have hcont : Continuous h :=
      (f.continuous.comp (continuous_subtype_val.comp γ.continuous)).sub continuous_const
    have hint : ∀ t, ∃ z : ℤ, h t = (z : ℝ) := by
      intro t
      rcases hF_int (γ t) with ⟨z1, hz1⟩
      rcases hF_int x with ⟨z2, hz2⟩
      exact ⟨z1 - z2, by simp [h, hz1, hz2]⟩
    have h0 : h 0 = 0 := by simp [h]
    have h1 : h 1 = 0 := int_valued_continuous_unitInterval_eq_zero h hcont hint h0 1
    simp only [h, Path.target] at h1
    have hfy : f y.1 = f x.1 := sub_eq_zero.mp h1
    have hcast : (ψ x : ℝ) = (ψ y : ℝ) := by rw [hψ_eq, hψ_eq, hfy]
    exact Int.cast_injective hcast
  let ψbar : ZerothHomotopy F → ℤ := Quotient.lift ψ hψ_joined
  have hψbar_surj : Function.Surjective ψbar := by
    intro k
    obtain ⟨ek, hek⟩ := hlift_k (k - m0)
    refine ⟨ZerothHomotopy.mk ek, ?_⟩
    change ψ ek = k
    have hcast : (ψ ek : ℝ) = (k : ℝ) := by
      rw [hψ_eq, hek]
      push_cast
      ring
    exact Int.cast_injective hcast
  have hF_inf : Infinite (ZerothHomotopy F) :=
    Infinite.of_surjective ψbar hψbar_surj
  rcases hfib n 0 with ⟨K, hTopK, hCW, hFinCW, hWeq⟩
  obtain ⟨e⟩ := weaklyEquiv_zerothHomotopy hWeq
  have hK_fin : Finite (ZerothHomotopy K) := finite_zerothHomotopy_of_finite_cw
  have hF_fin : Finite (ZerothHomotopy F) := Finite.of_equiv _ e.symm
  exact not_finite (ZerothHomotopy F)
