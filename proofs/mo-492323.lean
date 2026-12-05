import OMAStatements.S_mo_492323
import Mathlib

/-!
C-homotopy is reflexive, symmetric, transitive and compatible with composition on both sides.
Transitivity glues the two parameter spaces Z and Z' along the subspace
S = {p | p.1 = z₁ ∨ p.2 = z₀'} of Z × Z' (connected as a union of two connected slices meeting at
(z₁, z₀')), with a homotopy defined by cases and checked continuous by hand.
2-out-of-3 then follows by the usual algebra of homotopy inverses.
-/

open OMA.S_mo_492323 in
theorem OMA.solution : type_of% @OMA.S_mo_492323.main := by
  have hrefl : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)),
      CHomotopic f f := by
    intro A B _ _ f
    unfold OMA.S_mo_492323.CHomotopic
    exact ⟨Unit, inferInstance, inferInstance, (), (), f.comp ⟨Prod.snd, continuous_snd⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hsymm : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f g : C(A, B)},
      CHomotopic f g → CHomotopic g f := by
    rintro A B _ _ f g ⟨Z, tZ, hZ, z₀, z₁, h, h0, h1⟩
    unfold OMA.S_mo_492323.CHomotopic
    exact ⟨Z, tZ, hZ, z₁, z₀, h, h1, h0⟩
  have hcongr : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f f' g g' : C(A, B)},
      CHomotopic f g → f = f' → g = g' → CHomotopic f' g' := by
    rintro A B _ _ f f' g g' h rfl rfl
    exact h
  have hpost : ∀ {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
      (k : C(B, D)) {f g : C(A, B)}, CHomotopic f g → CHomotopic (k.comp f) (k.comp g) := by
    rintro A B D _ _ _ k f g ⟨Z, tZ, hZ, z₀, z₁, h, h0, h1⟩
    unfold OMA.S_mo_492323.CHomotopic
    refine ⟨Z, tZ, hZ, z₀, z₁, k.comp h, fun x => ?_, fun x => ?_⟩
    · show k (h (z₀, x)) = k (f x)
      rw [h0]
    · show k (h (z₁, x)) = k (g x)
      rw [h1]
  have hpre : ∀ {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
      (k : C(D, A)) {f g : C(A, B)}, CHomotopic f g → CHomotopic (f.comp k) (g.comp k) := by
    rintro A B D _ _ _ k f g ⟨Z, tZ, hZ, z₀, z₁, h, h0, h1⟩
    unfold OMA.S_mo_492323.CHomotopic
    refine ⟨Z, tZ, hZ, z₀, z₁,
      ⟨fun p => h (p.1, k p.2), h.continuous.comp (continuous_fst.prodMk
        (k.continuous.comp continuous_snd))⟩, fun x => ?_, fun x => ?_⟩
    · exact h0 (k x)
    · exact h1 (k x)
  have htrans : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f g k : C(A, B)},
      CHomotopic f g → CHomotopic g k → CHomotopic f k := by
    rintro A B _ _ f g k ⟨Z, tZ, hZ, z₀, z₁, h, h0, h1⟩ ⟨Z', tZ', hZ', z₀', z₁', h', h0', h1'⟩
    classical
    let S : Set (Z × Z') := {p | p.1 = z₁ ∨ p.2 = z₀'}
    have hmem : ∀ r : S, r.1.1 = z₁ ∨ r.1.2 = z₀' := fun r => r.2
    have hSc : IsConnected S := by
      have e : S = Set.range (fun z : Z => (z, z₀')) ∪ Set.range (fun z' : Z' => (z₁, z')) := by
        refine Set.ext fun p => ⟨?_, ?_⟩
        · rintro (ha | hb)
          · exact Or.inr ⟨p.2, Prod.ext ha.symm rfl⟩
          · exact Or.inl ⟨p.1, Prod.ext rfl hb.symm⟩
        · rintro (⟨z, rfl⟩ | ⟨z', rfl⟩)
          · exact Or.inr rfl
          · exact Or.inl rfl
      rw [e]
      exact IsConnected.union ⟨(z₁, z₀'), ⟨z₁, rfl⟩, ⟨z₀', rfl⟩⟩
        (isConnected_range (continuous_id.prodMk continuous_const))
        (isConnected_range (continuous_const.prodMk continuous_id))
    have hSconn : ConnectedSpace S := isConnected_iff_connectedSpace.mp hSc
    let H : S × A → B := fun p =>
      if p.1.1.2 = z₀' then h (p.1.1.1, p.2) else h' (p.1.1.2, p.2)
    have hc1 : Continuous fun p : S × A => p.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have hc2 : Continuous fun p : S × A => p.1.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    have hHc : Continuous H := by
      rw [continuous_def]
      intro N hN
      have hO1 : IsOpen (h ⁻¹' N) := hN.preimage h.continuous
      have hO2 : IsOpen (h' ⁻¹' N) := hN.preimage h'.continuous
      have hΩ : IsOpen {p : S × A | (p.1.1.1, p.2) ∈ h ⁻¹' N ∧ (p.1.1.2, p.2) ∈ h' ⁻¹' N} :=
        (hO1.preimage (hc1.prodMk continuous_snd)).inter
          (hO2.preimage (hc2.prodMk continuous_snd))
      have hΩs : ∀ p : S × A, (p.1.1.1, p.2) ∈ h ⁻¹' N → (p.1.1.2, p.2) ∈ h' ⁻¹' N →
          H p ∈ N := by
        intro p a b
        by_cases hp : p.1.1.2 = z₀'
        · have e : H p = h (p.1.1.1, p.2) := if_pos hp
          rw [e]
          exact a
        · have e : H p = h' (p.1.1.2, p.2) := if_neg hp
          rw [e]
          exact b
      rw [isOpen_iff_mem_nhds]
      rintro ⟨q, y⟩ hqy
      have hgy : g y = h (z₁, y) := (h1 y).symm
      have hgy' : g y = h' (z₀', y) := (h0' y).symm
      by_cases hq : q.1.2 = z₀'
      · have e : H (q, y) = h (q.1.1, y) := if_pos hq
        have hy1 : (q.1.1, y) ∈ h ⁻¹' N := by
          show h (q.1.1, y) ∈ N
          rw [← e]
          exact hqy
        obtain ⟨U, O, hU, hO, hqU, hyO, hUO⟩ := isOpen_prod_iff.mp hO1 q.1.1 y hy1
        by_cases hz : z₁ ∈ U
        · have h2 : (q.1.2, y) ∈ h' ⁻¹' N := by
            have : (z₁, y) ∈ h ⁻¹' N := hUO ⟨hz, hyO⟩
            show h' (q.1.2, y) ∈ N
            rw [hq, ← hgy', hgy]
            exact this
          refine Filter.mem_of_superset (hΩ.mem_nhds ⟨hy1, h2⟩) ?_
          rintro p ⟨a, b⟩
          exact hΩs p a b
        · have hΩ' : IsOpen {p : S × A | p.1.1.1 ∈ U ∧ p.2 ∈ O} :=
            (hU.preimage hc1).inter (hO.preimage continuous_snd)
          refine Filter.mem_of_superset (hΩ'.mem_nhds ⟨hqU, hyO⟩) ?_
          rintro p ⟨hpU, hpO⟩
          have hp2 : p.1.1.2 = z₀' := (hmem p.1).resolve_left fun e => hz (e ▸ hpU)
          have e : H p = h (p.1.1.1, p.2) := if_pos hp2
          show H p ∈ N
          rw [e]
          exact hUO ⟨hpU, hpO⟩
      · have hq1 : q.1.1 = z₁ := (hmem q).resolve_right hq
        have e : H (q, y) = h' (q.1.2, y) := if_neg hq
        have hy2 : (q.1.2, y) ∈ h' ⁻¹' N := by
          show h' (q.1.2, y) ∈ N
          rw [← e]
          exact hqy
        obtain ⟨V, O, hV, hO, hqV, hyO, hVO⟩ := isOpen_prod_iff.mp hO2 q.1.2 y hy2
        by_cases hz : z₀' ∈ V
        · have h1' : (q.1.1, y) ∈ h ⁻¹' N := by
            have : (z₀', y) ∈ h' ⁻¹' N := hVO ⟨hz, hyO⟩
            show h (q.1.1, y) ∈ N
            rw [hq1, ← hgy, hgy']
            exact this
          refine Filter.mem_of_superset (hΩ.mem_nhds ⟨h1', hy2⟩) ?_
          rintro p ⟨a, b⟩
          exact hΩs p a b
        · have hΩ' : IsOpen {p : S × A | p.1.1.2 ∈ V ∧ p.2 ∈ O} :=
            (hV.preimage hc2).inter (hO.preimage continuous_snd)
          refine Filter.mem_of_superset (hΩ'.mem_nhds ⟨hqV, hyO⟩) ?_
          rintro p ⟨hpV, hpO⟩
          have hp2 : p.1.1.2 ≠ z₀' := fun e => hz (e ▸ hpV)
          have e : H p = h' (p.1.1.2, p.2) := if_neg hp2
          show H p ∈ N
          rw [e]
          exact hVO ⟨hpV, hpO⟩
    unfold OMA.S_mo_492323.CHomotopic
    refine ⟨S, inferInstance, hSconn, ⟨(z₀, z₀'), Or.inr rfl⟩, ⟨(z₁, z₁'), Or.inl rfl⟩,
      ⟨H, hHc⟩, fun x => ?_, fun x => ?_⟩
    · have e : H (⟨(z₀, z₀'), Or.inr rfl⟩, x) = h (z₀, x) := if_pos rfl
      exact e.trans (h0 x)
    · by_cases hz : z₁' = z₀'
      · have e : H (⟨(z₁, z₁'), Or.inl rfl⟩, x) = h (z₁, x) := if_pos hz
        have e2 : h' (z₀', x) = k x := by
          rw [← hz]
          exact h1' x
        exact e.trans ((h1 x).trans ((h0' x).symm.trans e2))
      · have e : H (⟨(z₁, z₁'), Or.inl rfl⟩, x) = h' (z₁', x) := if_neg hz
        exact e.trans (h1' x)
  intro X Y W _ _ _ f g
  unfold OMA.S_mo_492323.CHomotopyEquiv
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f', hf1, hf2⟩ ⟨g', hg1, hg2⟩
    refine ⟨f'.comp g', ?_, ?_⟩
    · have a2 : CHomotopic (g.comp ((ContinuousMap.id Y).comp g')) (ContinuousMap.id W) :=
        hcongr hg1 (ContinuousMap.ext fun _ => rfl) rfl
      exact hcongr (htrans (hpost g (hpre g' hf1)) a2) (ContinuousMap.ext fun _ => rfl) rfl
    · have b2 : CHomotopic (f'.comp ((ContinuousMap.id Y).comp f)) (ContinuousMap.id X) :=
        hcongr hf2 (ContinuousMap.ext fun _ => rfl) rfl
      exact hcongr (htrans (hpost f' (hpre f hg2)) b2) (ContinuousMap.ext fun _ => rfl) rfl
  · rintro ⟨f', hf1, hf2⟩ ⟨k, hk1, hk2⟩
    refine ⟨f.comp k, ?_, ?_⟩
    · exact hcongr hk1 (ContinuousMap.ext fun _ => rfl) rfl
    · have c2 := hpost ((f.comp k).comp g) (hsymm hf1)
      have c4 : CHomotopic (f.comp ((ContinuousMap.id X).comp f')) (ContinuousMap.id Y) :=
        hcongr hf1 (ContinuousMap.ext fun _ => rfl) rfl
      have c5 := htrans (hpost f (hpre f' hk2)) c4
      have c6 : CHomotopic (((f.comp k).comp g).comp (f.comp f')) (ContinuousMap.id Y) :=
        hcongr c5 (ContinuousMap.ext fun _ => rfl) rfl
      exact hcongr (htrans c2 c6) (ContinuousMap.ext fun _ => rfl) rfl
  · rintro ⟨g', hg1, hg2⟩ ⟨k, hk1, hk2⟩
    refine ⟨k.comp g, ?_, ?_⟩
    · have d1 := hpre (f.comp (k.comp g)) (hsymm hg2)
      have d3 : CHomotopic (g'.comp ((ContinuousMap.id W).comp g)) (ContinuousMap.id Y) :=
        hcongr hg2 (ContinuousMap.ext fun _ => rfl) rfl
      have d4 := htrans (hpost g' (hpre g hk1)) d3
      have d5 : CHomotopic ((g'.comp g).comp (f.comp (k.comp g))) (ContinuousMap.id Y) :=
        hcongr d4 (ContinuousMap.ext fun _ => rfl) rfl
      exact hcongr (htrans d1 d5) (ContinuousMap.ext fun _ => rfl) rfl
    · exact hcongr hk2 (ContinuousMap.ext fun _ => rfl) rfl
