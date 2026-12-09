import OMAStatements.S_mo_397109

open OMA.S_mo_397109
open scoped Classical

namespace HellyAux

open Module Submodule

/-- coordinate-free version of being adapted: `X` is contained in the span of the basis vectors it
contains. -/
def Adp {K V κ : Type} [Field K] [AddCommGroup V] [Module K V] (b : Basis κ K V)
    (X : Submodule K V) : Prop :=
  X ≤ span K (b '' {k | b k ∈ X})

lemma adaptedTo_iff {K V κ : Type} [Field K] [AddCommGroup V] [Module K V] (b : Basis κ K V)
    (X : Submodule K V) : AdaptedTo b X ↔ Adp b X := by
  constructor
  · rintro ⟨s, rfl⟩
    intro x hx
    refine span_mono (Set.image_mono ?_) hx
    intro k hk
    exact subset_span ⟨k, hk, rfl⟩
  · intro h
    refine ⟨{k | b k ∈ X}, le_antisymm h ?_⟩
    rw [span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact hk

/-- Restriction of an adapted basis to an adapted subspace. -/
lemma restrict_basis {K V κ : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype κ]
    (b : Basis κ K V) (U : Submodule K V) (hU : Adp b U) :
    ∃ c : Basis {k // b k ∈ U} K U, (∀ k, (c k : V) = b k) ∧
      ∀ X : Submodule K V, Adp b X → Adp c (X.comap U.subtype) := by
  have hli : LinearIndependent K (fun k : {k // b k ∈ U} => (⟨b k, k.2⟩ : U)) := by
    have h0 : LinearIndependent K (b ∘ (fun k : {k // b k ∈ U} => k.1)) :=
      b.linearIndependent.comp (fun k : {k // b k ∈ U} => k.1) Subtype.val_injective
    exact LinearIndependent.of_comp U.subtype h0
  have himg : ∀ S : Set {k // b k ∈ U},
      map U.subtype (span K ((fun k : {k // b k ∈ U} => (⟨b k, k.2⟩ : U)) '' S))
        = span K (b '' (Subtype.val '' S)) := by
    intro S
    rw [Submodule.map_span, ← Set.image_comp, Set.image_image]
    rfl
  have hsp : ⊤ ≤ span K (Set.range (fun k : {k // b k ∈ U} => (⟨b k, k.2⟩ : U))) := by
    intro u _
    have hu : (u : V) ∈ span K (b '' {k | b k ∈ U}) := hU u.2
    have : (u : V) ∈ map U.subtype (span K (Set.range (fun k : {k // b k ∈ U} =>
        (⟨b k, k.2⟩ : U)))) := by
      rw [← Set.image_univ, himg]
      have : (Subtype.val '' (Set.univ : Set {k // b k ∈ U})) = {k | b k ∈ U} := by
        ext k; simp
      rw [this]; exact hu
    obtain ⟨w, hw, hwu⟩ := (Submodule.mem_map).1 this
    have : w = u := Subtype.ext hwu
    rw [← this]; exact hw
  refine ⟨Basis.mk hli hsp, fun k => by simp [Basis.mk_apply], ?_⟩
  intro X hX x hx
  have hxX : (x : V) ∈ X := hx
  have h1 : (x : V) ∈ span K (b '' {k | b k ∈ X}) := hX hxX
  have h2 : (x : V) ∈ span K (b '' {k | b k ∈ U}) := hU x.2
  rw [Basis.mem_span_image] at h1 h2
  have h3 : (x : V) ∈ span K (b '' ({k | b k ∈ U} ∩ {k | b k ∈ X})) := by
    rw [Basis.mem_span_image]
    exact fun k hk => ⟨h2 hk, h1 hk⟩
  have h4 : (x : V) ∈ map U.subtype (span K ((fun k : {k // b k ∈ U} => (⟨b k, k.2⟩ : U)) ''
      {k | (Basis.mk hli hsp) k ∈ X.comap U.subtype})) := by
    rw [himg]
    refine span_mono ?_ h3
    refine Set.image_mono ?_
    rintro k ⟨hk1, hk2⟩
    refine ⟨⟨k, hk1⟩, ?_, rfl⟩
    show (Basis.mk hli hsp) ⟨k, hk1⟩ ∈ X.comap U.subtype
    simpa [Basis.mk_apply] using hk2
  obtain ⟨w, hw, hwu⟩ := (Submodule.mem_map).1 h4
  have : w = x := Subtype.ext hwu
  rw [← this]
  simpa only [Basis.coe_mk] using hw

lemma coord_zero_of_mem {K V κ : Type} [Field K] [AddCommGroup V] [Module K V]
    (b : Basis κ K V) (U : Submodule K V) (hU : Adp b U) {w : V} (hw : w ∈ U) {k : κ}
    (hk : b k ∉ U) : b.repr w k = 0 := by
  have h3 : w ∈ span K (b '' {k | b k ∈ U}) := hU hw
  rw [Basis.mem_span_image] at h3
  by_contra hne
  exact hk (h3 (by simpa using hne))

/-- The quotient basis. -/
lemma quot_basis {K V κ : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype κ]
    (b : Basis κ K V) (U : Submodule K V) (hU : Adp b U) :
    ∃ c : Basis {k // b k ∉ U} K (V ⧸ U), (∀ k, c k = U.mkQ (b k)) ∧
      ∀ X : Submodule K V, Adp b X → Adp c (X.map U.mkQ) := by
  have hli : LinearIndependent K (fun k : {k // b k ∉ U} => U.mkQ (b k)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : U.mkQ (∑ j : {k // b k ∉ U}, g j • b j) = 0 := by
      simpa [map_sum] using hg
    have h2 : (∑ j : {k // b k ∉ U}, g j • b j) ∈ U :=
      (Submodule.Quotient.mk_eq_zero U).1 h1
    have h4 := coord_zero_of_mem b U hU h2 i.2
    have h5 : (b.repr (∑ j : {k // b k ∉ U}, g j • b j)) i.1 = g i := by
      simp [map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, Subtype.val_inj]
    rw [← h5]; exact h4
  have hsp : ⊤ ≤ span K (Set.range (fun k : {k // b k ∉ U} => U.mkQ (b k))) := by
    intro z _
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U z
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ (fun k _ => ?_)
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hk : b k ∈ U
    · have : U.mkQ (b k) = 0 := (Submodule.Quotient.mk_eq_zero U).2 hk
      rw [this]; exact zero_mem _
    · exact subset_span ⟨⟨k, hk⟩, rfl⟩
  refine ⟨Basis.mk hli hsp, fun k => by simp [Basis.mk_apply], ?_⟩
  intro X hX z hz
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_map).1 hz
  have h1 : y ∈ span K (b '' {k | b k ∈ X}) := hX hy
  have h2 : U.mkQ y ∈ map U.mkQ (span K (b '' {k | b k ∈ X})) := Submodule.mem_map_of_mem h1
  rw [Submodule.map_span] at h2
  refine span_le.2 ?_ h2
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  by_cases hkU : b k ∈ U
  · have : U.mkQ (b k) = 0 := (Submodule.Quotient.mk_eq_zero U).2 hkU
    show U.mkQ (b k) ∈ span K _
    rw [this]; exact zero_mem _
  · refine subset_span ⟨⟨k, hkU⟩, ?_, ?_⟩
    · show (Basis.mk hli hsp) ⟨k, hkU⟩ ∈ X.map U.mkQ
      rw [Basis.mk_apply]
      exact ⟨b k, hk, rfl⟩
    · simp [Basis.mk_apply]

/-- A common lift of a vector of the quotient, for subspaces adapted to a basis. -/
lemma common_lift {K V κ : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype κ]
    (b : Basis κ K V) (U : Submodule K V) (hU : Adp b U) {m : Type} (s : Finset m)
    (X : m → Submodule K V) (hX : ∀ a ∈ s, Adp b (X a)) (q : V ⧸ U)
    (hq : ∀ a ∈ s, q ∈ (X a).map U.mkQ) :
    ∃ v : V, U.mkQ v = q ∧ ∀ a ∈ s, v ∈ X a := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
  set v : V := b.repr.symm (Finsupp.filter (fun k => b k ∉ U) (b.repr x)) with hv
  have hrv : b.repr v = Finsupp.filter (fun k => b k ∉ U) (b.repr x) := by
    rw [hv]; exact b.repr.apply_symm_apply _
  have hxv : x - v ∈ U := by
    have : x - v ∈ span K (b '' {k | b k ∈ U}) := by
      rw [Basis.mem_span_image]
      intro k hk
      by_contra hkU
      have hkU' : b k ∉ U := hkU
      have : b.repr (x - v) k = 0 := by
        rw [map_sub, hrv, Finsupp.sub_apply, Finsupp.filter_apply, if_pos hkU', sub_self]
      exact (Finsupp.mem_support_iff.1 hk) this
    refine (span_le.2 ?_) this
    rintro _ ⟨k, hk, rfl⟩
    exact hk
  refine ⟨v, ?_, ?_⟩
  · have : U.mkQ (x - v) = 0 := (Submodule.Quotient.mk_eq_zero U).2 hxv
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  · intro a ha
    obtain ⟨y, hyX, hy⟩ := (Submodule.mem_map).1 (hq a ha)
    have hyx : y - x ∈ U := by
      have : U.mkQ (y - x) = 0 := by rw [map_sub, sub_eq_zero]; exact hy
      exact (Submodule.Quotient.mk_eq_zero U).1 this
    have hs : v ∈ span K (b '' {k | b k ∈ X a}) := by
      rw [Basis.mem_span_image]
      intro k hk
      have hk' := Finsupp.mem_support_iff.1 hk
      rw [hrv] at hk'
      by_cases hkU : b k ∈ U
      · rw [Finsupp.filter_apply, if_neg (not_not.2 hkU)] at hk'
        exact absurd rfl hk'
      · rw [Finsupp.filter_apply, if_pos hkU] at hk'
        have h0 := coord_zero_of_mem b U hU hyx hkU
        rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at h0
        have h1 : y ∈ span K (b '' {k | b k ∈ X a}) := hX a ha hyX
        rw [Basis.mem_span_image] at h1
        apply h1
        simpa [h0] using hk'
    refine (span_le.2 ?_) hs
    rintro _ ⟨k, hk, rfl⟩
    exact hk

/-- Helly's theorem for affine subspaces with directions in a `d`-dimensional space `U`. -/
lemma helly_flats {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) [FiniteDimensional K U] (hd : 0 < finrank K U)
    {α : Type} (A : α → Set V)
    (hA : ∀ a, ∃ (a₀ : V) (P : Submodule K V), P ≤ U ∧ ∀ v, v ∈ A a ↔ v - a₀ ∈ P)
    (h : ∀ s : Finset α, s.card ≤ finrank K U + 1 → ∃ v, ∀ a ∈ s, v ∈ A a) :
    ∀ s : Finset α, ∃ v, ∀ a ∈ s, v ∈ A a := by
  intro s
  induction' hn : s.card using Nat.strong_induction_on with n ih generalizing s
  by_cases hle : s.card ≤ finrank K U + 1
  · exact h s hle
  push Not at hle
  have hp : ∀ a ∈ s, ∃ p : V, ∀ c ∈ s.erase a, p ∈ A c := by
    intro a ha
    exact ih (s.erase a).card (by rw [← hn]; exact Finset.card_erase_lt_of_mem ha) (s.erase a) rfl
  choose! p hp using hp
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a₀, ha₀⟩ := hne
  have hU : ∀ a ∈ s.erase a₀, p a - p a₀ ∈ U := by
    intro a ha
    have h3 : 0 < ((s.erase a₀).erase a).card := by
      rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem ha₀]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.1 h3
    obtain ⟨hca, hc2⟩ := Finset.mem_erase.1 hc
    obtain ⟨hca0, hcs⟩ := Finset.mem_erase.1 hc2
    obtain ⟨a0', P, hPU, hAP⟩ := hA c
    have h1 : p a ∈ A c := hp a (Finset.mem_of_mem_erase ha) c (Finset.mem_erase.2 ⟨hca, hcs⟩)
    have h2 : p a₀ ∈ A c := hp a₀ ha₀ c (Finset.mem_erase.2 ⟨hca0, hcs⟩)
    have h4 := P.sub_mem ((hAP _).1 h1) ((hAP _).1 h2)
    have e : p a - a0' - (p a₀ - a0') = p a - p a₀ := by abel
    exact hPU (e ▸ h4)
  let w : {a // a ∈ s.erase a₀} → U := fun a => ⟨p a.1 - p a₀, hU a.1 a.2⟩
  have hcard : finrank K U < Fintype.card {a // a ∈ s.erase a₀} := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem ha₀]; omega
  have hnl : ¬ LinearIndependent K w := fun hli =>
    absurd hli.fintype_card_le_finrank (by omega)
  obtain ⟨g, hg, k, hk⟩ := Fintype.not_linearIndependent_iff.1 hnl
  have hrel : ∑ i : {a // a ∈ s.erase a₀}, g i • (p i.1 - p a₀) = 0 := by
    have := congrArg U.subtype hg
    simpa [map_sum, w] using this
  refine ⟨p k.1, ?_⟩
  intro c hc
  by_cases hck : c = k.1
  · rw [hck]
    obtain ⟨a0', P, hPU, hAP⟩ := hA k.1
    rw [hAP]
    have hmemi : ∀ i : {a // a ∈ s.erase a₀}, i ≠ k → p i.1 - a0' ∈ P := by
      intro i hi
      apply (hAP _).1
      apply hp i.1 (Finset.mem_of_mem_erase i.2) k.1
      exact Finset.mem_erase.2 ⟨fun h => hi (Subtype.ext h.symm), Finset.mem_of_mem_erase k.2⟩
    have hmem0 : p a₀ - a0' ∈ P := (hAP _).1 (hp a₀ ha₀ k.1 k.2)
    have hsum : ∑ i ∈ Finset.univ.erase k, g i • (p i.1 - p a₀) ∈ P := by
      refine Submodule.sum_mem _ (fun i hi => P.smul_mem _ ?_)
      have := P.sub_mem (hmemi i (Finset.ne_of_mem_erase hi)) hmem0
      have e : p i.1 - a0' - (p a₀ - a0') = p i.1 - p a₀ := by abel
      exact e ▸ this
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : {a // a ∈ s.erase a₀} => g i • (p i.1 - p a₀)) (Finset.mem_univ k)
    rw [hrel] at hsplit
    have h1 : g k • (p k.1 - p a₀) = -∑ i ∈ Finset.univ.erase k, g i • (p i.1 - p a₀) :=
      eq_neg_of_add_eq_zero_left hsplit
    have h2 : p k.1 - p a₀ = -((g k)⁻¹ • ∑ i ∈ Finset.univ.erase k, g i • (p i.1 - p a₀)) := by
      have := congrArg (fun z => (g k)⁻¹ • z) h1
      simp only [smul_neg, smul_smul, inv_mul_cancel₀ hk, one_smul] at this
      exact this
    have key : p k.1 - a0' = (p a₀ - a0') - (g k)⁻¹ • ∑ i ∈ Finset.univ.erase k,
        g i • (p i.1 - p a₀) := by
      have e : p k.1 - a0' = (p a₀ - a0') + (p k.1 - p a₀) := by abel
      rw [e, h2]; abel
    rw [key]
    exact P.sub_mem hmem0 (P.smul_mem _ hsum)
  · exact hp k.1 (Finset.mem_of_mem_erase k.2) c (Finset.mem_erase.2 ⟨hck, hc⟩)

lemma adp_top {K V κ : Type} [Field K] [AddCommGroup V] [Module K V] (b : Basis κ K V) :
    Adp b ⊤ := by
  intro x _
  have : x ∈ span K (Set.range b) := by rw [Basis.span_eq]; trivial
  refine span_mono ?_ this
  rintro _ ⟨k, rfl⟩
  exact ⟨k, trivial, rfl⟩

/-- Some basis of `V` is adapted to all subspaces in the groups of `J`. -/
def Good (K : Type) [Field K] {V ι : Type} [AddCommGroup V] [Module K V]
    (F : ι → Finset (Submodule K V)) (J : Finset ι) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (b : Basis κ K V), ∀ i ∈ J, ∀ X ∈ F i, Adp b X

theorem core (K : Type) [Field K] {ι : Type} [Fintype ι] :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V = n → ∀ F : ι → Finset (Submodule K V),
      (∀ J : Finset ι, J.card ≤ n + 1 → Good K F J) → Good K F Finset.univ := by
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro V _ _ _ hV F H
  by_cases htriv : ∀ i, ∀ X ∈ F i, X = ⊥ ∨ X = ⊤
  · refine ⟨Fin (finrank K V), inferInstance, Module.finBasis K V, ?_⟩
    intro i _ X hX
    rcases htriv i X hX with rfl | rfl
    · exact bot_le
    · exact adp_top _
  push Not at htriv
  obtain ⟨i₀, U, hUF, hUbot, hUtop⟩ := htriv
  have hd1 : 0 < finrank K U := Submodule.one_le_finrank_iff.2 hUbot
  have hdn : finrank K U < n := hV ▸ Submodule.finrank_lt hUtop
  have hqn : finrank K (V ⧸ U) + finrank K U = n := hV ▸ Submodule.finrank_quotient_add_finrank U
  have hJ : ∀ J : Finset ι, J.card ≤ n → Good K F (insert i₀ J) := fun J hJ =>
    H _ (le_trans (Finset.card_insert_le _ _) (by omega))
  -- restriction to `U`
  have hR : ∀ J : Finset ι, J.card ≤ finrank K U + 1 →
      Good K (fun j => (F j).image (fun X => X.comap U.subtype)) J := by
    intro J hJc
    obtain ⟨κ, _, b, hb⟩ := hJ J (by omega)
    have hbU : Adp b U := hb i₀ (Finset.mem_insert_self _ _) U hUF
    obtain ⟨c, _, hc⟩ := restrict_basis b U hbU
    refine ⟨_, inferInstance, c, fun j hj Y hY => ?_⟩
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY
    exact hc X (hb j (Finset.mem_insert_of_mem hj) X hX)
  have hQ : ∀ J : Finset ι, J.card ≤ finrank K (V ⧸ U) + 1 →
      Good K (fun j => (F j).image (fun X => X.map U.mkQ)) J := by
    intro J hJc
    obtain ⟨κ, _, b, hb⟩ := hJ J (by omega)
    have hbU : Adp b U := hb i₀ (Finset.mem_insert_self _ _) U hUF
    obtain ⟨c, _, hc⟩ := quot_basis b U hbU
    refine ⟨_, inferInstance, c, fun j hj Y hY => ?_⟩
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY
    exact hc X (hb j (Finset.mem_insert_of_mem hj) X hX)
  obtain ⟨κU, _, γ, hγ⟩ := ih (finrank K U) hdn U rfl _ hR
  obtain ⟨κQ, _, β, hβ⟩ := ih (finrank K (V ⧸ U)) (by omega) (V ⧸ U) rfl _ hQ
  -- lifts
  have hlift : ∀ k : κQ, ∃ v : V, U.mkQ v = β k ∧
      ∀ j, ∀ X ∈ F j, β k ∈ X.map U.mkQ → v ∈ X := by
    intro k
    obtain ⟨a₀, ha₀⟩ := Submodule.mkQ_surjective U (β k)
    let A : Option (Σ j : ι, {X // X ∈ F j}) → Set V := fun o =>
      match o with
      | none => {v | U.mkQ v = β k}
      | some p => {v | U.mkQ v = β k ∧ (β k ∈ p.2.1.map U.mkQ → v ∈ p.2.1)}
    have hA : ∀ o, ∃ (a₀ : V) (P : Submodule K V), P ≤ U ∧ ∀ v, v ∈ A o ↔ v - a₀ ∈ P := by
      have hsub : ∀ v w : V, U.mkQ v = U.mkQ w ↔ v - w ∈ U := by
        intro v w
        rw [← sub_eq_zero (a := U.mkQ v), ← map_sub]
        exact Submodule.Quotient.mk_eq_zero U
      intro o
      rcases o with _ | p
      · refine ⟨a₀, U, le_rfl, fun v => ?_⟩
        show U.mkQ v = β k ↔ v - a₀ ∈ U
        rw [← hsub, ha₀]
      · by_cases hq : β k ∈ p.2.1.map U.mkQ
        · obtain ⟨y, hyX, hy⟩ := (Submodule.mem_map).1 hq
          refine ⟨y, p.2.1 ⊓ U, inf_le_right, fun v => ?_⟩
          show (U.mkQ v = β k ∧ (β k ∈ p.2.1.map U.mkQ → v ∈ p.2.1)) ↔ v - y ∈ p.2.1 ⊓ U
          rw [Submodule.mem_inf, ← hsub, hy]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨p.2.1.sub_mem (h2 hq) hyX, h1⟩
          · rintro ⟨h1, h2⟩
            refine ⟨h2, fun _ => ?_⟩
            have : v = (v - y) + y := by abel
            rw [this]; exact p.2.1.add_mem h1 hyX
        · refine ⟨a₀, U, le_rfl, fun v => ?_⟩
          show (U.mkQ v = β k ∧ (β k ∈ p.2.1.map U.mkQ → v ∈ p.2.1)) ↔ v - a₀ ∈ U
          rw [← hsub, ha₀]
          exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' hq⟩⟩
    have hfin : ∀ s : Finset (Option (Σ j : ι, {X // X ∈ F j})),
        s.card ≤ finrank K U + 1 → ∃ v, ∀ o ∈ s, v ∈ A o := by
      intro s hs
      let J₀ : Finset ι := s.image (fun o => Option.elim o i₀ (fun p => p.1))
      have hJ₀ : J₀.card ≤ finrank K U + 1 := (Finset.card_image_le).trans hs
      obtain ⟨κ, _, b, hb⟩ := hJ J₀ (by omega)
      have hbU : Adp b U := hb i₀ (Finset.mem_insert_self _ _) U hUF
      let Xf : Option (Σ j : ι, {X // X ∈ F j}) → Submodule K V := fun o =>
        match o with
        | none => ⊤
        | some p => if β k ∈ p.2.1.map U.mkQ then p.2.1 else ⊤
      have hX : ∀ o ∈ s, Adp b (Xf o) := by
        intro o ho
        rcases o with _ | p
        · exact adp_top b
        · show Adp b (if β k ∈ p.2.1.map U.mkQ then p.2.1 else ⊤)
          split_ifs
          · exact hb p.1 (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨some p, ho, rfl⟩))
              p.2.1 p.2.2
          · exact adp_top b
      have hq : ∀ o ∈ s, β k ∈ (Xf o).map U.mkQ := by
        intro o _
        rcases o with _ | p
        · show β k ∈ (⊤ : Submodule K V).map U.mkQ
          rw [Submodule.map_top, LinearMap.range_eq_top.2 (Submodule.mkQ_surjective U)]
          trivial
        · show β k ∈ (if β k ∈ p.2.1.map U.mkQ then p.2.1 else ⊤ : Submodule K V).map U.mkQ
          split_ifs with h
          · exact h
          · rw [Submodule.map_top, LinearMap.range_eq_top.2 (Submodule.mkQ_surjective U)]
            trivial
      obtain ⟨v, hv1, hv2⟩ := common_lift b U hbU s Xf hX (β k) hq
      refine ⟨v, fun o ho => ?_⟩
      rcases o with _ | p
      · exact hv1
      · refine ⟨hv1, fun hqX => ?_⟩
        have h2 := hv2 (some p) ho
        have e : Xf (some p) = p.2.1 := if_pos hqX
        rw [e] at h2
        exact h2
    obtain ⟨v, hv⟩ := helly_flats U hd1 A hA hfin Finset.univ
    refine ⟨v, hv none (Finset.mem_univ _), fun j X hX hqX => ?_⟩
    exact (hv (some ⟨j, ⟨X, hX⟩⟩) (Finset.mem_univ _)).2 hqX
  choose q hq1 hq2 using hlift
  have hγli : LinearIndependent K (fun i : κU => (γ i : V)) :=
    γ.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hqli : LinearIndependent K q := by
    apply LinearIndependent.of_comp U.mkQ
    have : (U.mkQ ∘ q) = β := funext hq1
    rw [this]; exact β.linearIndependent
  have hdisj : Disjoint (span K (Set.range (fun i : κU => (γ i : V)))) (span K (Set.range q)) := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hxU : x ∈ U := by
      refine (span_le.2 ?_) hx1
      rintro _ ⟨i, rfl⟩
      exact (γ i).2
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx2
    have h0 : U.mkQ (∑ k, c k • q k) = 0 := (Submodule.Quotient.mk_eq_zero U).2 hxU
    rw [map_sum] at h0
    simp only [map_smul, hq1] at h0
    have := Fintype.linearIndependent_iff.1 β.linearIndependent c h0
    simp [this]
  have hli : LinearIndependent K (Sum.elim (fun i : κU => (γ i : V)) q) :=
    hγli.sum_type hqli hdisj
  have hsp : ⊤ ≤ span K (Set.range (Sum.elim (fun i : κU => (γ i : V)) q)) := by
    intro x _
    obtain ⟨c, hsr⟩ : ∃ c : κQ → K, ∑ k, c k • β k = U.mkQ x :=
      ⟨fun k => β.repr (U.mkQ x) k, β.sum_repr _⟩
    have hz : x - ∑ k, c k • q k ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero U]
      show U.mkQ (x - ∑ k, c k • q k) = 0
      rw [map_sub, map_sum]
      simp only [map_smul, hq1]
      rw [hsr, sub_self]
    have hu := γ.sum_repr ⟨_, hz⟩
    have hz2 : x - ∑ k, c k • q k = ∑ i, (γ.repr ⟨_, hz⟩ i) • (γ i : V) := by
      have h3 := congrArg (fun w : U => (w : V)) hu
      have h4 : ((⟨_, hz⟩ : U) : V) = x - ∑ k, c k • q k := rfl
      have h5 : ((∑ i, γ.repr ⟨_, hz⟩ i • γ i : U) : V)
          = ∑ i, (γ.repr ⟨_, hz⟩ i) • (γ i : V) := by
        simp only [Submodule.coe_sum, Submodule.coe_smul]
      exact (h3.trans h4).symm.trans h5
    have hx : x = (x - ∑ k, c k • q k) + ∑ k, c k • q k := by abel
    rw [hx, hz2]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (subset_span ⟨Sum.inl i, rfl⟩))
      (Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (subset_span ⟨Sum.inr k, rfl⟩))
  refine ⟨κU ⊕ κQ, inferInstance, Basis.mk hli hsp, ?_⟩
  intro j _ X hX x hxX
  simp only [Basis.coe_mk]
  have hmX : U.mkQ x ∈ X.map U.mkQ := Submodule.mem_map_of_mem hxX
  have hβx := hβ j (Finset.mem_univ _) (X.map U.mkQ) (Finset.mem_image_of_mem _ hX) hmX
  rw [Basis.mem_span_image] at hβx
  have hx'X : ∑ k, β.repr (U.mkQ x) k • q k ∈ X := by
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases h : β.repr (U.mkQ x) k = 0
    · rw [h, zero_smul]; exact zero_mem _
    · exact X.smul_mem _ (hq2 k j X hX (hβx (Finsupp.mem_support_iff.2 h)))
  have hmk : U.mkQ (∑ k, β.repr (U.mkQ x) k • q k) = U.mkQ x := by
    rw [map_sum]
    simp only [map_smul, hq1]
    exact β.sum_repr _
  have hy : x - ∑ k, β.repr (U.mkQ x) k • q k ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero U]
    show U.mkQ (x - ∑ k, β.repr (U.mkQ x) k • q k) = 0
    rw [map_sub, hmk, sub_self]
  have hyX : x - ∑ k, β.repr (U.mkQ x) k • q k ∈ X := X.sub_mem hxX hx'X
  have hu : (⟨_, hy⟩ : U) ∈ X.comap U.subtype := hyX
  have hγu := hγ j (Finset.mem_univ _) (X.comap U.subtype) (Finset.mem_image_of_mem _ hX) hu
  have h1 : x - ∑ k, β.repr (U.mkQ x) k • q k ∈
      span K (Sum.elim (fun i : κU => (γ i : V)) q '' {k | Sum.elim (fun i : κU => (γ i : V)) q k ∈ X}) := by
    have hm := Submodule.mem_map_of_mem (f := U.subtype) hγu
    rw [Submodule.map_span] at hm
    refine span_mono ?_ hm
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨Sum.inl i, hi, rfl⟩
  have h2 : ∑ k, β.repr (U.mkQ x) k • q k ∈
      span K (Sum.elim (fun i : κU => (γ i : V)) q '' {k | Sum.elim (fun i : κU => (γ i : V)) q k ∈ X}) := by
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases h : β.repr (U.mkQ x) k = 0
    · rw [h, zero_smul]; exact zero_mem _
    · refine Submodule.smul_mem _ _ (subset_span ⟨Sum.inr k, ?_, rfl⟩)
      exact hq2 k j X hX (hβx (Finsupp.mem_support_iff.2 h))
  have hx : x = (x - ∑ k, β.repr (U.mkQ x) k • q k) + ∑ k, β.repr (U.mkQ x) k • q k := by abel
  rw [hx]
  exact Submodule.add_mem _ h1 h2



section Sharp

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- `n + 1` lines in general position: the basis lines and the diagonal line. -/
noncomputable def uvec {n : ℕ} (b : Basis (Fin n) K V) (i : Fin (n + 1)) : V :=
  if h : i.1 < n then b ⟨i.1, h⟩ else ∑ j, b j

lemma uvec_repr {n : ℕ} (b : Basis (Fin n) K V) (i : Fin (n + 1)) (j : Fin n) :
    b.repr (uvec b i) j = if i.1 < n then (if j.1 = i.1 then 1 else 0) else 1 := by
  unfold uvec
  by_cases h : i.1 < n
  · simp only [h, dif_pos, if_true, Basis.repr_self, Finsupp.single_apply]
    by_cases hj : j.1 = i.1
    · have : (⟨i.1, h⟩ : Fin n) = j := Fin.ext hj.symm
      simp [this, hj]
    · have : ¬ ((⟨i.1, h⟩ : Fin n) = j) := fun e => hj (by rw [← e])
      simp [this, hj]
  · simp [h, map_sum, Finsupp.finsetSum_apply, Basis.repr_self, Finsupp.single_apply]

lemma uvec_ne_zero {n : ℕ} (b : Basis (Fin n) K V) (h2 : 2 ≤ n) (i : Fin (n + 1)) :
    uvec b i ≠ 0 := by
  intro h
  by_cases hi : i.1 < n
  · have := uvec_repr b i ⟨i.1, hi⟩
    rw [h] at this
    simp [hi] at this
  · have := uvec_repr b i ⟨0, by omega⟩
    rw [h] at this
    simp [hi] at this

lemma uvec_nonprop {n : ℕ} (b : Basis (Fin n) K V) (h2 : 2 ≤ n) {i i' : Fin (n + 1)}
    (hne : i ≠ i') (l m : K) (h : l • uvec b i = m • uvec b i') : l = 0 ∧ m = 0 := by
  have hc : ∀ j : Fin n, l * (b.repr (uvec b i) j) = m * (b.repr (uvec b i') j) := by
    intro j
    have := congrArg (fun v => b.repr v j) h
    simpa using this
  have hv : i.1 ≠ i'.1 := fun e => hne (Fin.ext e)
  by_cases hi : i.1 < n
  · by_cases hi' : i'.1 < n
    · have e1 := hc ⟨i.1, hi⟩
      have e2 := hc ⟨i'.1, hi'⟩
      rw [uvec_repr, uvec_repr] at e1 e2
      simp [hi, hi', hv, hv.symm] at e1 e2
      exact ⟨e1, e2.symm⟩
    · have hw : ∃ j : Fin n, j.1 ≠ i.1 :=
        ⟨⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩, by dsimp only; split_ifs <;> omega⟩
      obtain ⟨j, hj⟩ := hw
      have e1 := hc ⟨i.1, hi⟩
      have e2 := hc j
      rw [uvec_repr, uvec_repr] at e1 e2
      simp [hi, hi', hj] at e1 e2
      constructor <;> simp_all
  · by_cases hi' : i'.1 < n
    · have hw : ∃ j : Fin n, j.1 ≠ i'.1 :=
        ⟨⟨if i'.1 = 0 then 1 else 0, by split_ifs <;> omega⟩, by dsimp only; split_ifs <;> omega⟩
      obtain ⟨j, hj⟩ := hw
      have e1 := hc ⟨i'.1, hi'⟩
      have e2 := hc j
      rw [uvec_repr, uvec_repr] at e1 e2
      simp [hi, hi', hj] at e1 e2
      constructor <;> simp_all
    · exfalso
      apply hv
      have := i.2
      have := i'.2
      omega

lemma sharp_aux [FiniteDimensional K V] {n : ℕ} (b : Basis (Fin n) K V) (h2 : 2 ≤ n) :
    ∃ F : Fin (n + 1) → Finset (Submodule K V),
      (∀ i, IsChain (· ≤ ·) (F i : Set (Submodule K V)) ∧ ∀ X ∈ F i, X ≠ ⊥ ∧ X ≠ ⊤) ∧
      (∀ J : Finset (Fin (n + 1)), J.card ≤ n →
        ∃ (κ : Type) (b : Basis κ K V), ∀ i ∈ J, ∀ X ∈ F i, AdaptedTo b X) ∧
      ¬ ∃ (κ : Type) (b : Basis κ K V), ∀ i, ∀ X ∈ F i, AdaptedTo b X := by
  refine ⟨fun i => {span K {uvec b i}}, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_singleton]
      exact Set.pairwise_singleton _ _
    · intro X hX
      rw [Finset.mem_singleton] at hX
      subst hX
      have h0 := uvec_ne_zero b h2 i
      refine ⟨?_, ?_⟩
      · rw [Ne, Submodule.span_singleton_eq_bot]; exact h0
      · intro htop
        have h1 := finrank_span_singleton (K := K) h0
        rw [htop, finrank_top, finrank_eq_card_basis b, Fintype.card_fin] at h1
        omega
  · intro J hJ
    have hm : ∃ m, m ∉ J := by
      by_contra hcon
      push Not at hcon
      have : J = Finset.univ := Finset.eq_univ_iff_forall.2 hcon
      rw [this, Finset.card_univ, Fintype.card_fin] at hJ
      omega
    obtain ⟨m, hmJ⟩ := hm
    have key : ∃ b' : Basis (Fin n) K V, ∀ i : Fin (n + 1), i ≠ m → ∃ k, b' k = uvec b i := by
      by_cases hmn : m.1 < n
      · let mm : Fin n := ⟨m.1, hmn⟩
        let s : V := ∑ j, b j
        have hsp : ⊤ ≤ span K (Set.range (Function.update (⇑b) mm s)) := by
          intro x _
          have hx : x ∈ span K (Set.range b) := by rw [Basis.span_eq]; trivial
          refine (span_le.2 ?_) hx
          rintro _ ⟨j, rfl⟩
          by_cases hj : j = mm
          · rw [hj]
            have e : b mm = s - ∑ j' ∈ Finset.univ.erase mm, b j' := by
              have := Finset.add_sum_erase Finset.univ b (Finset.mem_univ mm)
              rw [eq_sub_iff_add_eq]; exact this
            rw [e]
            refine Submodule.sub_mem _ (subset_span ⟨mm, by simp⟩) (Submodule.sum_mem _ fun j' hj' => ?_)
            refine subset_span ⟨j', ?_⟩
            exact Function.update_of_ne (Finset.ne_of_mem_erase hj') _ _
          · refine subset_span ⟨j, ?_⟩
            exact Function.update_of_ne hj _ _
        have hcard : Fintype.card (Fin n) = finrank K V := by
          rw [Fintype.card_fin, finrank_eq_card_basis b, Fintype.card_fin]
        refine ⟨basisOfTopLeSpanOfCardEqFinrank (Function.update (⇑b) mm s) hsp hcard, ?_⟩
        intro i hi
        rw [coe_basisOfTopLeSpanOfCardEqFinrank]
        by_cases hin : i.1 < n
        · refine ⟨⟨i.1, hin⟩, ?_⟩
          have hne : (⟨i.1, hin⟩ : Fin n) ≠ mm := fun e => hi (Fin.ext (by
            have := congrArg Fin.val e
            simpa using this))
          rw [Function.update_of_ne hne]
          simp [uvec, hin]
        · refine ⟨mm, ?_⟩
          rw [Function.update_self]
          simp [uvec, hin, s]
      · refine ⟨b, fun i hi => ?_⟩
        have hin : i.1 < n := by
          have := i.2
          have := m.2
          have hmn' : m.1 = n := by omega
          have : i.1 ≠ m.1 := fun e => hi (Fin.ext e)
          omega
        exact ⟨⟨i.1, hin⟩, by simp [uvec, hin]⟩
    obtain ⟨b', hb'⟩ := key
    refine ⟨Fin n, b', fun i hi X hX => ?_⟩
    rw [Finset.mem_singleton] at hX
    subst hX
    obtain ⟨k, hk⟩ := hb' i (fun e => hmJ (e ▸ hi))
    exact ⟨{k}, by rw [Set.image_singleton, hk]⟩
  · rintro ⟨κ, c, hc⟩
    have : Finite κ := Module.Finite.finite_basis c
    have : Fintype κ := Fintype.ofFinite κ
    have hspan : ∀ i, ∃ S : Set κ, span K {uvec b i} = span K (c '' S) := fun i =>
      hc i _ (Finset.mem_singleton_self _)
    choose S hS using hspan
    have hk : ∀ i, ∃ k, k ∈ S i ∧ c.repr (uvec b i) k ≠ 0 := by
      intro i
      have hmem : uvec b i ∈ span K (c '' S i) := by
        rw [← hS i]; exact subset_span rfl
      rw [Basis.mem_span_image] at hmem
      by_contra hcon
      push Not at hcon
      apply uvec_ne_zero b h2 i
      apply c.repr.injective
      ext k
      by_cases hkS : k ∈ S i
      · simpa using hcon k hkS
      · by_contra hne
        exact hkS (hmem (by simpa using hne))
    choose f hfS hfne using hk
    have hline : ∀ i, c (f i) ∈ span K {uvec b i} := fun i => by
      rw [hS i]; exact subset_span ⟨f i, hfS i, rfl⟩
    have hinj : Function.Injective f := by
      intro i i' hii
      by_contra hne
      obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 (hline i)
      obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 (hline i')
      rw [hii] at hl
      have := uvec_nonprop b h2 hne l m (hl.trans hm.symm)
      have h0 : c (f i') = 0 := by rw [← hm, this.2, zero_smul]
      exact c.ne_zero (f i') h0
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, ← finrank_eq_card_basis c, finrank_eq_card_basis b, Fintype.card_fin] at hle
    omega

end Sharp

end HellyAux

theorem OMA.solution : type_of% @OMA.S_mo_397109.main := by
  intro K _ V _ _ _
  refine ⟨?_, ?_⟩
  · intro ι _ F _ h
    have hGood : ∀ J : Finset ι, J.card ≤ Module.finrank K V + 1 → HellyAux.Good K F J := by
      intro J hJ
      obtain ⟨κ, b, hb⟩ := h J hJ
      have : Finite κ := Module.Finite.finite_basis b
      have : Fintype κ := Fintype.ofFinite κ
      exact ⟨κ, inferInstance, b, fun i hi X hX => (HellyAux.adaptedTo_iff b X).1 (hb i hi X hX)⟩
    obtain ⟨κ, _, b, hb⟩ := HellyAux.core K (Module.finrank K V) V rfl F hGood
    exact ⟨κ, b, fun i X hX => (HellyAux.adaptedTo_iff b X).2 (hb i (Finset.mem_univ _) X hX)⟩
  · intro h2
    obtain ⟨n, hn⟩ : ∃ n, Module.finrank K V = n := ⟨_, rfl⟩
    have b : Module.Basis (Fin n) K V := (Module.finBasis K V).reindex (finCongr hn)
    rw [hn] at h2 ⊢
    exact HellyAux.sharp_aux b h2
