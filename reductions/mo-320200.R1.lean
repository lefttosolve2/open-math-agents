import OMAStatements.S_mo_320200

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

/-!
Reduction for mo-320200 (is every regular semi-stratifiable hereditary r'-space stratifiable?).

Notation: X^(0) = X, X^(n+1) = non-isolated points of the subspace X^(n) (finite
Cantor-Bendixson derived sets), K = the intersection of all X^(n).

Proved here (theorem core plus main): the statement holds whenever
* the derived sequence stabilises at a finite stage N and the crowded kernel K = X^(N) is
  stratifiable, or
* K is empty (every point has finite Cantor-Bendixson level; e.g. scattered spaces of
  rank at most omega).
Idea: hereditary r' gives retractions R_n : X -> X^(n) (compose the retractions
X^(j) -> X^(j+1)). For x of level n (isolated in X^(n)) put
  V_k(x) = R_n^(-1)(x) ∩ ⋂_{j ≤ n} R_j^(-1)(U_k(x)),
and for x in K use the pulled-back stratification of K. If p is not in the closed set F and
p has level m, the neighbourhood R_m^(-1)(p) ∩ ⋂_{j<m} R_j^(-1)(X \ F) of p misses
V_k(x) for every x in F, where k is given by semi-stratifiability (p ∉ ⋃_{x∈F} U_k(x)):
lower-level x are excluded by R_n, higher-level x because R_m(y) = p would lie in U_k(x).

Remaining open cases:
H1 : main for crowded spaces (no isolated points),
H2 : main for spaces whose derived sequence never stabilises at a finite stage and whose
     kernel K is nonempty.
Both are special cases of main (theorem converse).
-/

namespace OMA.R_mo_320200_R1

open Set Topology OMA.S_mo_320200

theorem level_unique {X : Type} (D : ℕ → Set X) (hDanti : ∀ n, D (n+1) ⊆ D n) {x : X}
    {n m : ℕ} (h1 : x ∈ D n) (h2 : x ∉ D (n+1)) (h3 : x ∈ D m) (h4 : x ∉ D (m+1)) :
    n = m := by
  have anti : Antitone D := antitone_nat_of_succ_le hDanti
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (anti (Nat.succ_le_of_lt h) h3) h2
  · exact h
  · exact absurd (anti (Nat.succ_le_of_lt h) h1) h4

theorem level_exists {X : Type} (D : ℕ → Set X) (hD0 : D 0 = univ) {x : X}
    (hx : x ∉ ⋂ n, D n) : ∃ n, x ∈ D n ∧ x ∉ D (n+1) := by
  classical
  have hex : ∃ n, x ∉ D n := by simpa [mem_iInter] using hx
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, hD0] at this
    exact this (mem_univ x)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨m, ?_, ?_⟩
  · have := Nat.find_min hex (show m < Nat.find hex by omega)
    simpa using this
  · have := Nat.find_spec hex
    rwa [hm] at this

theorem pre_nhds {X : Type} [TopologicalSpace X] {f : X → X} (hf : Continuous f) {x : X}
    (hx : f x = x) {s : Set X} (hs : s ∈ 𝓝 x) : f ⁻¹' s ∈ 𝓝 x := by
  have := hf.tendsto x
  rw [hx] at this
  exact this hs

theorem core {X : Type} [TopologicalSpace X]
    (U : ℕ → X → Set X) (hU : ∀ n x, U n x ∈ 𝓝 x)
    (hsemi : ∀ F : Set X, IsClosed F → ∀ p ∉ F, ∃ n, p ∉ ⋃ x ∈ F, U n x)
    (D : ℕ → Set X) (hD0 : D 0 = univ) (hDanti : ∀ n, D (n+1) ⊆ D n)
    (R : ℕ → X → X) (hRc : ∀ n, Continuous (R n))
    (hRfix : ∀ n, ∀ x ∈ D n, R n x = x)
    (hiso : ∀ n x, x ∈ D n → x ∉ D (n+1) → IsOpen (R n ⁻¹' {x}))
    (N : ℕ) (hN : (⋂ n, D n).Nonempty → D N ⊆ ⋂ n, D n)
    (W : ℕ → X → Set X) (hW : ∀ k, ∀ x ∈ ⋂ n, D n, W k x ∈ 𝓝 x)
    (hWsep : ∀ F : Set X, IsClosed F → ∀ p ∈ (⋂ n, D n) \ F, ∃ k, ∃ O ∈ 𝓝 p,
      ∀ x ∈ F ∩ ⋂ n, D n, ∀ y ∈ O, y ∉ W k x) :
    IsStratifiable X := by
  classical
  have anti : Antitone D := antitone_nat_of_succ_le hDanti
  set K := ⋂ n, D n with hKdef
  let V : ℕ → X → Set X := fun k x =>
    {y | (∀ n, x ∈ D n → x ∉ D (n+1) → R n y = x ∧ ∀ j ≤ n, R j y ∈ U k x) ∧
      (x ∈ K → y ∈ W k x ∧ ∀ j < N, R j y ∈ U k x)}
  have hV : ∀ k x, V k x ∈ 𝓝 x := by
    intro k x
    by_cases hxK : x ∈ K
    · have hxD : ∀ j, x ∈ D j := fun j => mem_iInter.mp hxK j
      have h1 : {y | ∀ j < N, R j y ∈ U k x} ∈ 𝓝 x := by
        have : {y | ∀ j < N, R j y ∈ U k x} = ⋂ j ∈ {j | j < N}, R j ⁻¹' U k x := by
          ext y; simp
        rw [this, Filter.biInter_mem (Set.finite_lt_nat N)]
        intro j _
        exact pre_nhds (hRc j) (hRfix j x (hxD j)) (hU k x)
      filter_upwards [hW k x hxK, h1] with y hy1 hy2
      refine ⟨fun n _ h => absurd (hxD (n+1)) h, fun _ => ⟨hy1, hy2⟩⟩
    · obtain ⟨m, hm1, hm2⟩ := level_exists D hD0 hxK
      have h1 : {y | ∀ j ≤ m, R j y ∈ U k x} ∈ 𝓝 x := by
        have : {y | ∀ j ≤ m, R j y ∈ U k x} = ⋂ j ∈ {j | j ≤ m}, R j ⁻¹' U k x := by
          ext y; simp
        rw [this, Filter.biInter_mem (Set.finite_le_nat m)]
        intro j hj
        exact pre_nhds (hRc j) (hRfix j x (anti hj hm1)) (hU k x)
      have h2 : R m ⁻¹' {x} ∈ 𝓝 x :=
        (hiso m x hm1 hm2).mem_nhds (by simp [hRfix m x hm1])
      filter_upwards [h1, h2] with y hy1 hy2
      refine ⟨fun n hn1 hn2 => ?_, fun h => absurd h hxK⟩
      have := level_unique D hDanti hn1 hn2 hm1 hm2
      subst this
      exact ⟨hy2, hy1⟩
  refine ⟨V, hV, fun F hF => ?_⟩
  apply Subset.antisymm
  · intro x hx
    refine mem_iInter.mpr fun k => subset_closure ?_
    exact mem_biUnion hx (mem_of_mem_nhds (hV k x))
  · intro p hp
    by_contra hpF
    have key : ∃ k, ∃ O ∈ 𝓝 p, ∀ x ∈ F, ∀ y ∈ O, y ∉ V k x := by
      by_cases hpK : p ∈ K
      · have hpD : ∀ j, p ∈ D j := fun j => mem_iInter.mp hpK j
        obtain ⟨k, O1, hO1, hsep⟩ := hWsep F hF p ⟨hpK, hpF⟩
        have hNK := hN ⟨p, hpK⟩
        have h1 : {y | ∀ j < N, R j y ∈ Fᶜ} ∈ 𝓝 p := by
          have : {y | ∀ j < N, R j y ∈ Fᶜ} = ⋂ j ∈ {j | j < N}, R j ⁻¹' Fᶜ := by
            ext y; simp
          rw [this, Filter.biInter_mem (Set.finite_lt_nat N)]
          intro j _
          exact pre_nhds (hRc j) (hRfix j p (hpD j)) (hF.isOpen_compl.mem_nhds hpF)
        refine ⟨k, O1 ∩ {y | ∀ j < N, R j y ∈ Fᶜ}, Filter.inter_mem hO1 h1, ?_⟩
        rintro x hx y ⟨hy1, hy2⟩ hyV
        by_cases hxK : x ∈ K
        · exact hsep x ⟨hx, hxK⟩ y hy1 (hyV.2 hxK).1
        · obtain ⟨n, hn1, hn2⟩ := level_exists D hD0 hxK
          have hnN : n < N := by
            by_contra hc
            exact hxK (hNK (anti (not_lt.mp hc) hn1))
          have := (hyV.1 n hn1 hn2).1
          exact hy2 n hnN (this ▸ hx)
      · obtain ⟨m, hm1, hm2⟩ := level_exists D hD0 hpK
        obtain ⟨k, hk⟩ := hsemi F hF p hpF
        have h1 : {y | ∀ j < m, R j y ∈ Fᶜ} ∈ 𝓝 p := by
          have : {y | ∀ j < m, R j y ∈ Fᶜ} = ⋂ j ∈ {j | j < m}, R j ⁻¹' Fᶜ := by
            ext y; simp
          rw [this, Filter.biInter_mem (Set.finite_lt_nat m)]
          intro j hj
          exact pre_nhds (hRc j) (hRfix j p (anti (le_of_lt hj) hm1))
            (hF.isOpen_compl.mem_nhds hpF)
        have h2 : R m ⁻¹' {p} ∈ 𝓝 p :=
          (hiso m p hm1 hm2).mem_nhds (by simp [hRfix m p hm1])
        refine ⟨k, R m ⁻¹' {p} ∩ {y | ∀ j < m, R j y ∈ Fᶜ}, Filter.inter_mem h2 h1, ?_⟩
        rintro x hx y ⟨hy1, hy2⟩ hyV
        have hy1' : R m y = p := hy1
        apply hk
        refine mem_biUnion hx ?_
        by_cases hxK : x ∈ K
        · have hmN : m < N := by
            by_contra hc
            exact hpK (hN ⟨x, hxK⟩ (anti (not_lt.mp hc) hm1))
          rw [← hy1']
          exact (hyV.2 hxK).2 m hmN
        · obtain ⟨n, hn1, hn2⟩ := level_exists D hD0 hxK
          rcases lt_or_ge n m with hnm | hnm
          · exact absurd ((hyV.1 n hn1 hn2).1 ▸ hx) (hy2 n hnm)
          · rw [← hy1']
            exact (hyV.1 n hn1 hn2).2 m hnm
    obtain ⟨k, O, hO, hOV⟩ := key
    have hcl := mem_iInter.mp hp k
    rw [mem_closure_iff_nhds] at hcl
    obtain ⟨y, hyO, hyU⟩ := hcl O hO
    rw [mem_iUnion₂] at hyU
    obtain ⟨x, hx, hyx⟩ := hyU
    exact hOV x hx y hyO hyx

theorem nonIsolated_homeo {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B)
    (x : A) : x ∈ nonIsolated A ↔ e x ∈ nonIsolated B := by
  show ¬IsOpen ({x} : Set A) ↔ ¬IsOpen ({e x} : Set B)
  rw [← e.isOpen_image, image_singleton]

theorem rprime_homeo {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B)
    (hB : IsRPrimeSpace B) : IsRPrimeSpace A := by
  rintro ⟨x0, hx0⟩
  obtain ⟨r, hr1, hr2⟩ := hB ⟨e x0, (nonIsolated_homeo e x0).mp hx0⟩
  refine ⟨⟨fun x => e.symm (r (e x)), by fun_prop⟩, fun x => ?_, fun x hx => ?_⟩
  · rw [nonIsolated_homeo e]; simpa using hr1 (e x)
  · have := hr2 (e x) ((nonIsolated_homeo e x).mp hx)
    simp [this]

theorem semi_sub {X : Type} [TopologicalSpace X] (hS : IsSemiStratifiable X) (S : Set X) :
    IsSemiStratifiable S := by
  obtain ⟨U, hU, hUF⟩ := hS
  refine ⟨fun n x => Subtype.val ⁻¹' U n x.1, fun n x =>
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hU n x.1), fun F hF => ?_⟩
  obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.mp hF
  apply Subset.antisymm
  · intro z hz
    exact mem_iInter.mpr fun n => mem_biUnion hz (mem_of_mem_nhds
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (hU n z.1)))
  · intro z hz
    by_contra hzF
    have h1 : z.1 ∉ ⋂ n, ⋃ x ∈ C, U n x := by rw [← hUF C hC]; exact hzF
    rw [mem_iInter] at h1
    push Not at h1
    obtain ⟨n, hn⟩ := h1
    have := mem_iInter.mp hz n
    rw [mem_iUnion₂] at this
    obtain ⟨x, hx, hzx⟩ := this
    exact hn (mem_biUnion hx hzx)

theorem hered_sub {X : Type} [TopologicalSpace X] (hH : IsHereditarilyRPrimeSpace X)
    (S : Set X) : IsHereditarilyRPrimeSpace S := fun T =>
  rprime_homeo (Topology.IsEmbedding.subtypeVal.homeomorphImage T) (hH _)

/-- The crowded case: `main` for spaces without isolated points. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T3Space X], IsSemiStratifiable X →
    IsHereditarilyRPrimeSpace X → nonIsolated X = Set.univ → IsStratifiable X

/-- The case of infinite Cantor-Bendixson rank with nonempty intersection of all finite
derived sets. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T3Space X], IsSemiStratifiable X →
    IsHereditarilyRPrimeSpace X →
    (∀ n : ℕ, (fun S : Set X => Subtype.val '' nonIsolated ↥S)^[n+1] Set.univ ≠
      (fun S : Set X => Subtype.val '' nonIsolated ↥S)^[n] Set.univ) →
    (⋂ n : ℕ, (fun S : Set X => Subtype.val '' nonIsolated ↥S)^[n] Set.univ).Nonempty →
    IsStratifiable X

theorem exists_retr {X : Type} [TopologicalSpace X] (hH : IsHereditarilyRPrimeSpace X)
    (n : ℕ) (hne : ((fun S : Set X => Subtype.val '' nonIsolated ↥S)^[n] Set.univ).Nonempty) :
    ∃ R : X → X, Continuous R ∧
      (∀ y, R y ∈ (fun S : Set X => Subtype.val '' nonIsolated ↥S)^[n] Set.univ) ∧
      ∀ x ∈ (fun S : Set X => Subtype.val '' nonIsolated ↥S)^[n] Set.univ, R x = x := by
  induction n with
  | zero => exact ⟨id, continuous_id, fun y => mem_univ y, fun _ _ => rfl⟩
  | succ n ih =>
    set D := (fun S : Set X => Subtype.val '' nonIsolated ↥S)^[n] Set.univ with hD
    have hsucc : (fun S : Set X => Subtype.val '' nonIsolated ↥S)^[n+1] Set.univ =
        Subtype.val '' nonIsolated ↥D := by
      rw [Function.iterate_succ_apply']
    rw [hsucc] at hne ⊢
    obtain ⟨_, ⟨z, hz, rfl⟩⟩ := hne
    obtain ⟨R, hRc, hRm, hRf⟩ := ih ⟨z.1, z.2⟩
    obtain ⟨r, hr1, hr2⟩ := hH D ⟨z, hz⟩
    refine ⟨fun y => (r ⟨R y, hRm y⟩).1, ?_, ?_, ?_⟩
    · exact continuous_subtype_val.comp (r.continuous.comp (hRc.subtype_mk _))
    · intro y
      exact ⟨_, hr1 _, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      have : (⟨R w.1, hRm w.1⟩ : D) = w := Subtype.ext (hRf _ w.2)
      simp only [this, hr2 w hw]

theorem main : H1 → H2 → type_of% @OMA.S_mo_320200.main := by
  classical
  intro h1 h2 X _ _ hS hH
  set f : Set X → Set X := fun S => Subtype.val '' nonIsolated ↥S with hf
  set D : ℕ → Set X := fun n => f^[n] Set.univ with hD
  have hDs : ∀ n, D (n+1) = f (D n) := fun n => by
    simp only [hD]; rw [Function.iterate_succ_apply']
  have hD0 : D 0 = univ := rfl
  have hDanti : ∀ n, D (n+1) ⊆ D n := fun n => by
    rw [hDs]; exact Subtype.coe_image_subset _ _
  have anti : Antitone D := antitone_nat_of_succ_le hDanti
  obtain ⟨U, hU, hUF⟩ := id hS
  have hsemi : ∀ F : Set X, IsClosed F → ∀ p ∉ F, ∃ n, p ∉ ⋃ x ∈ F, U n x := by
    intro F hF p hp
    rw [hUF F hF, mem_iInter] at hp
    push Not at hp
    exact hp
  have hR : ∀ n, ∃ R : X → X, Continuous R ∧ ((D n).Nonempty → ∀ y, R y ∈ D n) ∧
      ∀ x ∈ D n, R x = x := by
    intro n
    by_cases hne : (D n).Nonempty
    · obtain ⟨R, h1, h2, h3⟩ := exists_retr hH n hne
      exact ⟨R, h1, fun _ => h2, h3⟩
    · exact ⟨id, continuous_id, fun h => absurd h hne, fun _ _ => rfl⟩
  choose R hRc hRm hRf using hR
  have hiso : ∀ n x, x ∈ D n → x ∉ D (n+1) → IsOpen (R n ⁻¹' {x}) := by
    intro n x hx1 hx2
    have hm := hRm n ⟨x, hx1⟩
    let Rs : X → D n := fun y => ⟨R n y, hm y⟩
    have hRs : Continuous Rs := (hRc n).subtype_mk _
    have hni : (⟨x, hx1⟩ : D n) ∉ nonIsolated ↥(D n) := by
      intro h
      apply hx2
      rw [hDs]
      exact ⟨_, h, rfl⟩
    have hop : IsOpen ({⟨x, hx1⟩} : Set (D n)) := by
      simpa [nonIsolated] using hni
    have : R n ⁻¹' {x} = Rs ⁻¹' {⟨x, hx1⟩} := by
      ext y; simp [Rs, Subtype.ext_iff]
    rw [this]
    exact hop.preimage hRs
  by_cases hstab : ∃ N, D (N+1) = D N
  · obtain ⟨N, hN⟩ := hstab
    have hconst : ∀ m, D (N+m) = D N := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [← add_assoc, hDs, ih, ← hDs, hN]
    have hK : (⋂ n, D n) = D N := by
      apply Subset.antisymm
      · exact iInter_subset _ N
      · intro x hx
        refine mem_iInter.mpr fun n => ?_
        rcases le_or_gt n N with h | h
        · exact anti h hx
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h.le
          rw [hconst]; exact hx
    by_cases hne : (D N).Nonempty
    · have hcrowd : Subtype.val '' nonIsolated ↥(D N) = D N := by
        exact (hDs N).symm.trans hN
      have hcr : nonIsolated ↥(D N) = Set.univ := by
        apply eq_univ_of_forall
        intro z
        have hz : z.1 ∈ Subtype.val '' nonIsolated ↥(D N) := by rw [hcrowd]; exact z.2
        obtain ⟨w, hw, hwz⟩ := hz
        rwa [← Subtype.ext hwz]
      obtain ⟨Ws, hWs, hWsF⟩ := h1 (D N) (semi_sub hS (D N)) (hered_sub hH (D N)) hcr
      have hm := hRm N hne
      let Rs : X → D N := fun y => ⟨R N y, hm y⟩
      have hRs : Continuous Rs := (hRc N).subtype_mk _
      let W : ℕ → X → Set X := fun k x =>
        if hx : x ∈ D N then Rs ⁻¹' Ws k ⟨x, hx⟩ else univ
      refine core U hU hsemi D hD0 hDanti R hRc hRf hiso N (fun _ => by rw [hK]) W ?_ ?_
      · intro k x hx
        rw [hK] at hx
        simp only [W, dif_pos hx]
        have hx' : Rs x = ⟨x, hx⟩ := Subtype.ext (hRf N x hx)
        have := hRs.tendsto x
        rw [hx'] at this
        exact this (hWs k _)
      · rintro F hF p ⟨hpK, hpF⟩
        rw [hK] at hpK
        have hF' : IsClosed (Subtype.val ⁻¹' F : Set (D N)) :=
          hF.preimage continuous_subtype_val
        have hp' : (⟨p, hpK⟩ : D N) ∉ (Subtype.val ⁻¹' F : Set (D N)) := hpF
        rw [hWsF _ hF', mem_iInter] at hp'
        push Not at hp'
        obtain ⟨k, hk⟩ := hp'
        refine ⟨k, Rs ⁻¹' (closure (⋃ z ∈ (Subtype.val ⁻¹' F : Set (D N)), Ws k z))ᶜ, ?_, ?_⟩
        · apply (isClosed_closure.isOpen_compl.preimage hRs).mem_nhds
          show Rs p ∉ _
          have : Rs p = ⟨p, hpK⟩ := Subtype.ext (hRf N p hpK)
          rw [this]; exact hk
        · rintro x ⟨hxF, hxK⟩ y hy hyW
          rw [hK] at hxK
          simp only [W, dif_pos hxK] at hyW
          exact hy (subset_closure (mem_biUnion
            (show (⟨x, hxK⟩ : D N) ∈ (Subtype.val ⁻¹' F : Set (D N)) from hxF) hyW))
    · refine core U hU hsemi D hD0 hDanti R hRc hRf hiso N (fun _ => by rw [hK])
        (fun _ _ => univ) ?_ ?_
      · intro k x hx
        rw [hK] at hx
        exact absurd ⟨x, hx⟩ hne
      · rintro F _ p ⟨hpK, _⟩
        rw [hK] at hpK
        exact absurd ⟨p, hpK⟩ hne
  · by_cases hKne : (⋂ n, D n).Nonempty
    · exact h2 X hS hH (fun n h => hstab ⟨n, h⟩) hKne
    · exact core U hU hsemi D hD0 hDanti R hRc hRf hiso 0 (fun h => absurd h hKne)
        (fun _ _ => univ) (fun k x hx => absurd ⟨x, hx⟩ hKne)
        (fun F _ p hp => absurd ⟨p, hp.1⟩ hKne)


theorem converse : type_of% @OMA.S_mo_320200.main → H1 ∧ H2 :=
  fun h => ⟨fun X _ _ hS hH _ => h X hS hH, fun X _ _ hS hH _ _ => h X hS hH⟩

end OMA.R_mo_320200_R1
