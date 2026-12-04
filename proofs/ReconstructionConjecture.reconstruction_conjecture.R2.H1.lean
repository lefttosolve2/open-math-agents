import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2
import Mathlib

namespace OMA.KellyDisc

open SimpleGraph Finset ReconstructionConjecture

open Classical

section general

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A component: a vertex set inducing a connected graph and closed under adjacency. -/
def q1 (K : SimpleGraph X) (S : Finset X) : Prop :=
  (K.induce (S : Set X)).Connected ∧ ∀ x y, x ∈ S → K.Adj x y → y ∈ S

/-- Number of induced copies of `F`. -/
noncomputable def sC {k : ℕ} (K : SimpleGraph X) (F : SimpleGraph (Fin k)) : ℕ :=
  Finset.card (univ.filter fun S : Finset X => Nonempty (K.induce (S : Set X) ≃g F))

/-- Number of components isomorphic to `F`. -/
noncomputable def cC {k : ℕ} (K : SimpleGraph X) (F : SimpleGraph (Fin k)) : ℕ :=
  Finset.card (univ.filter fun S : Finset X => q1 K S ∧ Nonempty (K.induce (S : Set X) ≃g F))

/-- The vertex set of the component of `x`. -/
noncomputable def R (K : SimpleGraph X) (x : X) : Finset X := univ.filter (K.Reachable x)

theorem q2 {A B C : Type} {G : SimpleGraph A} {H : SimpleGraph B}
    {F : SimpleGraph C} (e : G ≃g H) : Nonempty (G ≃g F) ↔ Nonempty (H ≃g F) :=
  ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

noncomputable def q3 (K : SimpleGraph X) {s t : Set X} (h : s = t) :
    K.induce s ≃g K.induce t := by
  subst h
  exact Iso.refl

noncomputable def q4 (K : SimpleGraph X) (U : Set X) (T : Set U) :
    (K.induce U).induce T ≃g K.induce (Subtype.val '' T) where
  toEquiv := Equiv.Set.image Subtype.val T Subtype.val_injective
  map_rel_iff' := Iff.rfl

noncomputable def q5 (K : SimpleGraph X) (U : Set X) (T : Finset U) :
    (K.induce U).induce (T : Set U) ≃g
      K.induce ((T.map (Function.Embedding.subtype _) : Finset X) : Set X) :=
  (q4 K U (T : Set U)).trans (q3 K (by rw [Finset.coe_map]; rfl))

theorem q6 {K : SimpleGraph X} {s : Set X} {a b : s}
    (h : (K.induce s).Reachable a b) : K.Reachable a b :=
  h.map (Embedding.induce s).toHom

theorem q7 {K : SimpleGraph X} {S : Finset X}
    (hS : ∀ x y, x ∈ S → K.Adj x y → y ∈ S) {x y : X} (hx : x ∈ S) (h : K.Reachable x y) :
    y ∈ S := by
  obtain ⟨p⟩ := h
  revert hx
  induction p with
  | nil => exact id
  | cons h' _ ih => exact fun hx => ih (hS _ _ hx h')

theorem q8 {K : SimpleGraph X} {S : Finset X} (hS : q1 K S) {x : X} (hx : x ∈ S)
    (y : X) : y ∈ S ↔ K.Reachable x y := by
  constructor
  · intro hy
    exact q6 (hS.1.preconnected ⟨x, Finset.mem_coe.mpr hx⟩ ⟨y, Finset.mem_coe.mpr hy⟩)
  · exact q7 hS.2 hx

theorem q9 {K : SimpleGraph X} {x y : X} : y ∈ R K x ↔ K.Reachable x y := by
  simp [R]

theorem q10 {K : SimpleGraph X} {S : Finset X} (hS : q1 K S) {x : X} (hx : x ∈ S) :
    R K x = S := by
  ext y
  rw [q9, q8 hS hx]

theorem q11 (K : SimpleGraph X) (x : X) : q1 K (R K x) := by
  refine ⟨?_, ?_⟩
  · have z8 : ((R K x : Finset X) : Set X) = (K.connectedComponentMk x).supp := by
      ext y
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Finset.mem_coe, q9]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [z8]
    exact (K.connectedComponentMk x).connected_toSimpleGraph
  · intro a b ha hab
    rw [q9] at ha ⊢
    exact ha.trans hab.reachable

theorem q12 {K : SimpleGraph X} {a b : X} (h : K.Adj a b) : R K a = R K b := by
  ext y
  rw [q9, q9]
  exact ⟨fun h' => h.symm.reachable.trans h', fun h' => h.reachable.trans h'⟩

theorem q13 {K : SimpleGraph X} {S : Finset X} (hS : q1 K S) : ∃ x, x ∈ S := by
  obtain ⟨⟨x, hx⟩⟩ := hS.1.nonempty
  exact ⟨x, Finset.mem_coe.mp hx⟩

theorem q14 {k : ℕ} {K : SimpleGraph X} {F : SimpleGraph (Fin k)} {S : Finset X}
    (h : Nonempty (K.induce (S : Set X) ≃g F)) : S.card = k := by
  obtain ⟨f⟩ := h
  have := Fintype.card_congr f.toEquiv
  simpa using this

theorem q15 (U : Set X) [Fintype U] (P : Finset X → Prop) :
    Finset.card (univ.filter fun T : Finset U => P (T.map (Function.Embedding.subtype _))) =
      Finset.card (univ.filter fun S : Finset X => (∀ x ∈ S, x ∈ U) ∧ P S) := by
  refine card_bij (fun T _ => T.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    refine ⟨?_, hT⟩
    intro x hx
    rw [mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  · intro a _ b _ h
    exact map_injective _ h
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    have e : (S.subtype (· ∈ U)).map (Function.Embedding.subtype _) = S := by
      rw [subtype_map]
      exact filter_true_of_mem hS.1
    refine ⟨S.subtype (· ∈ U), ?_, e⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [e]
    exact hS.2

theorem q16 {k : ℕ} (K : SimpleGraph X) (U : Set X) [Fintype U] (F : SimpleGraph (Fin k)) :
    sC (K.induce U) F = Finset.card (univ.filter fun S : Finset X =>
      (∀ x ∈ S, x ∈ U) ∧ Nonempty (K.induce (S : Set X) ≃g F)) := by
  have h := q15 U (fun S => Nonempty (K.induce (S : Set X) ≃g F))
  unfold sC
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    ext T
    simp only [mem_filter, mem_univ, true_and]
    exact q2 (q5 K U T)
  · congr 1

noncomputable def q17 {K : SimpleGraph X} {L : SimpleGraph Y} (e : K ≃g L) (S : Finset X) :
    K.induce (S : Set X) ≃g L.induce ((S.map e.toEquiv.toEmbedding : Finset Y) : Set Y) :=
  e.induce (by rw [Finset.coe_map]; exact e.injective.injOn.bijOn_image)

theorem q18 {k : ℕ} {K : SimpleGraph X} {L : SimpleGraph Y} (e : K ≃g L)
    (F : SimpleGraph (Fin k)) : sC K F = sC L F := by
  unfold sC
  refine card_bij (fun S _ => S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    obtain ⟨f⟩ := hS
    exact ⟨(q17 e S).symm.trans f⟩
  · intro a _ b _ h
    exact map_injective _ h
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    have hm : (S.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = S := by
      ext x
      simp only [mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        rw [show e.toEquiv (e.symm.toEquiv z) = z from e.apply_symm_apply z]
        exact hz
      · intro hx
        exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
    refine ⟨S.map e.symm.toEquiv.toEmbedding, ?_, hm⟩
    simp only [mem_filter, mem_univ, true_and]
    obtain ⟨f⟩ := hS
    exact ⟨(q17 e _).trans ((q3 L (congrArg (fun T : Finset Y => (T : Set Y)) hm)).trans f)⟩

theorem q19 {k : ℕ} (K : SimpleGraph X) (F : SimpleGraph (Fin k)) :
    ∑ v, sC (K.induce ({v}ᶜ : Set X)) F = (Fintype.card X - k) * sC K F := by
  have h1 : ∀ v, sC (K.induce ({v}ᶜ : Set X)) F = ∑ S : Finset X,
      if v ∉ S ∧ Nonempty (K.induce (S : Set X) ≃g F) then 1 else 0 := by
    intro v
    rw [q16, card_filter]
    refine sum_congr rfl (fun S _ => ?_)
    have z1 : (∀ x ∈ S, x ∈ ({v}ᶜ : Set X)) ↔ v ∉ S :=
      ⟨fun h hv => h v hv rfl, fun h x hx z17 => h (z17 ▸ hx)⟩
    simp only [z1]
  rw [sum_congr rfl (fun v _ => h1 v), sum_comm]
  unfold sC
  rw [card_filter, mul_sum]
  refine sum_congr rfl (fun S _ => ?_)
  by_cases hP : Nonempty (K.induce (S : Set X) ≃g F)
  · simp only [hP, and_true, if_true, mul_one]
    rw [← card_filter]
    have hc := card_filter_add_card_filter_not (s := (univ : Finset X)) (fun v => v ∈ S)
    have hS : (univ : Finset X).filter (fun v => v ∈ S) = S := by
      ext x
      simp
    rw [hS, card_univ, q14 hP] at hc
    omega
  · simp [hP]

theorem q20 {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Hypomorphic G H) {k : ℕ} (hk : k < Fintype.card V) (F : SimpleGraph (Fin k)) :
    sC G F = sC H F := by
  obtain ⟨σ, hc⟩ := h
  have e1 := q19 G F
  have e2 := q19 H F
  have hn : Fintype.card W = Fintype.card V := (Fintype.card_congr σ).symm
  have e3 : ∑ v, sC (G.induce ({v}ᶜ : Set V)) F = ∑ w, sC (H.induce ({w}ᶜ : Set W)) F := by
    rw [← Equiv.sum_comp σ (fun w => sC (H.induce ({w}ᶜ : Set W)) F)]
    refine sum_congr rfl (fun v _ => ?_)
    obtain ⟨φ⟩ := hc v
    exact q18 φ F
  rw [e1, e2, hn] at e3
  exact Nat.eq_of_mul_eq_mul_left (by omega) e3

noncomputable def q21 (K : SimpleGraph X) (S : Set X)
    (hS : ∀ x y, x ∈ S → K.Adj x y → y ∈ S) : K.induce S ⊕g K.induce Sᶜ ≃g K where
  toEquiv := Equiv.Set.sumCompl S
  map_rel_iff' := by
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · rw [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inl, sum_adj_inl]
      exact Iff.rfl
    · rw [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]
      exact iff_of_false (fun h => b.2 (hS _ _ a.2 h)) (not_adj_sum_inl_inr _ _)
    · rw [Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl]
      exact iff_of_false (fun h => a.2 (hS _ _ b.2 h.symm))
        (fun h => not_adj_sum_inl_inr _ _ h.symm)
    · rw [Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inr, sum_adj_inr]
      exact Iff.rfl

theorem q22 {K : SimpleGraph X} {L : SimpleGraph Y} {S : Set X} {T : Set Y}
    (hS : ∀ x y, x ∈ S → K.Adj x y → y ∈ S) (hT : ∀ x y, x ∈ T → L.Adj x y → y ∈ T)
    (f : K.induce S ≃g L.induce T) (g : K.induce Sᶜ ≃g L.induce Tᶜ) : Nonempty (K ≃g L) :=
  ⟨((q21 K S hS).symm.trans (Iso.sumCongr f g)).trans (q21 L T hT)⟩

theorem q23 {K : SimpleGraph X} {S : Set X} (hS : ∀ x y, x ∈ S → K.Adj x y → y ∈ S) :
    ∀ x y, x ∈ Sᶜ → K.Adj x y → y ∈ Sᶜ :=
  fun _ _ hx h hy => hx (hS _ _ hy h.symm)

theorem q24 {K : SimpleGraph X} {U : Set X} (hU : ∀ x y, x ∈ U → K.Adj x y → y ∈ U)
    (T : Finset U) : q1 (K.induce U) T ↔ q1 K (T.map (Function.Embedding.subtype _)) := by
  unfold q1
  rw [(q5 K U T).connected_iff]
  apply and_congr Iff.rfl
  constructor
  · intro h x y hx z3
    rw [mem_map] at hx
    obtain ⟨x', hx', rfl⟩ := hx
    have hy : y ∈ U := hU _ _ x'.2 z3
    have := h x' ⟨y, hy⟩ hx' z3
    exact mem_map.mpr ⟨⟨y, hy⟩, this, rfl⟩
  · intro h x y hx z3
    have := h x.1 y.1 (mem_map.mpr ⟨x, hx, rfl⟩) z3
    rw [mem_map] at this
    obtain ⟨y', hy', e⟩ := this
    have : y' = y := Subtype.ext e
    rw [← this]
    exact hy'

theorem q25 {k : ℕ} (K : SimpleGraph X) {U : Set X} [Fintype U]
    (hU : ∀ x y, x ∈ U → K.Adj x y → y ∈ U) (F : SimpleGraph (Fin k)) :
    cC (K.induce U) F = Finset.card (univ.filter fun S : Finset X => (∀ x ∈ S, x ∈ U) ∧
      (q1 K S ∧ Nonempty (K.induce (S : Set X) ≃g F))) := by
  have h := q15 U (fun S => q1 K S ∧ Nonempty (K.induce (S : Set X) ≃g F))
  unfold cC
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    ext T
    simp only [mem_filter, mem_univ, true_and]
    exact and_congr (q24 hU T) (q2 (q5 K U T))
  · congr 1 <;> ext S <;> simp only [mem_filter, mem_univ, true_and]

theorem q26 {K : SimpleGraph X} {S T : Finset X} (hS : q1 K S) (hT : q1 K T)
    {x : X} (hxS : x ∈ S) (hxT : x ∈ T) : S = T :=
  (q10 hS hxS).symm.trans (q10 hT hxT)

theorem q27 {k : ℕ} (K : SimpleGraph X) {S : Finset X} (hS : q1 K S)
    (F : SimpleGraph (Fin k)) :
    cC K F = cC (K.induce ((S : Set X)ᶜ)) F +
      (if Nonempty (K.induce (S : Set X) ≃g F) then 1 else 0) := by
  rw [q25 K (q23 hS.2) F]
  have hc := card_filter_add_card_filter_not
    (s := univ.filter fun R : Finset X => q1 K R ∧ Nonempty (K.induce (R : Set X) ≃g F))
    (fun R : Finset X => ∀ x ∈ R, x ∈ ((S : Set X)ᶜ))
  rw [filter_filter, filter_filter] at hc
  unfold cC
  rw [← hc]
  congr 1
  · congr 1
    ext R
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  · split_ifs with hP
    · rw [card_eq_one]
      refine ⟨S, ?_⟩
      ext R
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨hR, _⟩, hD⟩
        have : ∃ x, x ∈ R ∧ x ∈ S := by
          by_contra hne
          apply hD
          intro x hx hxS
          exact hne ⟨x, hx, hxS⟩
        obtain ⟨x, hxR, hxS⟩ := this
        exact q26 hR hS hxR hxS
      · rintro rfl
        refine ⟨⟨hS, hP⟩, ?_⟩
        intro hD
        obtain ⟨x, hx⟩ := q13 hS
        exact hD x hx hx
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro R - ⟨⟨hR, z11⟩, hD⟩
      have : ∃ x, x ∈ R ∧ x ∈ S := by
        by_contra hne
        apply hD
        intro x hx hxS
        exact hne ⟨x, hx, hxS⟩
      obtain ⟨x, hxR, hxS⟩ := this
      have := q26 hR hS hxR hxS
      subst this
      exact hP z11

theorem q28 {A : Type} [Fintype A] (G : SimpleGraph A) :
    ∃ F : SimpleGraph (Fin (Fintype.card A)), Nonempty (G ≃g F) :=
  ⟨_, ⟨Iso.map (Fintype.equivFin A) G⟩⟩

theorem q29 {K : SimpleGraph X} {L : SimpleGraph Y}
    (hc : ∀ k (F : SimpleGraph (Fin k)), F.Connected → cC K F = cC L F) {S : Finset X}
    (hS : q1 K S) :
    ∃ T : Finset Y, q1 L T ∧ Nonempty (K.induce (S : Set X) ≃g L.induce (T : Set Y)) := by
  obtain ⟨F, ⟨e⟩⟩ := q28 (K.induce (S : Set X))
  have hF : F.Connected := e.connected_iff.mp hS.1
  have h1 : 0 < cC K F := by
    unfold cC
    apply card_pos.mpr
    exact ⟨S, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hS, ⟨e⟩⟩⟩
  rw [hc _ _ hF] at h1
  unfold cC at h1
  obtain ⟨T, hT⟩ := card_pos.mp h1
  simp only [mem_filter, mem_univ, true_and] at hT
  obtain ⟨z12, ⟨f⟩⟩ := hT
  exact ⟨T, z12, ⟨e.trans f.symm⟩⟩

theorem q30 : ∀ (n : ℕ) {X Y : Type} [Fintype X] [Fintype Y] (K : SimpleGraph X)
    (L : SimpleGraph Y), Fintype.card X = n →
    (∀ k (F : SimpleGraph (Fin k)), F.Connected → cC K F = cC L F) → Nonempty (K ≃g L) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y _ _ K L hn hc
  by_cases hX : Nonempty X
  · obtain ⟨x⟩ := hX
    have hS := q11 K x
    obtain ⟨T, hT, ⟨φ⟩⟩ := q29 hc hS
    have z4 : Fintype.card ((R K x : Set X)ᶜ : Set X) < n := by
      rw [← hn]
      apply Fintype.card_subtype_lt (x := x)
      intro h
      exact h (Finset.mem_coe.mpr (q9.mpr (Reachable.refl x)))
    have z13 : ∀ k (F : SimpleGraph (Fin k)), F.Connected →
        cC (K.induce ((R K x : Set X)ᶜ)) F = cC (L.induce ((T : Set Y)ᶜ)) F := by
      intro k F hF
      have hK := q27 K hS F
      have hL := q27 L hT F
      have z1 := q2 (F := F) φ
      rw [hc k F hF] at hK
      by_cases hP : Nonempty (K.induce (R K x : Set X) ≃g F)
      · have hQ := z1.mp hP
        simp only [hP, hQ, if_true] at hK hL
        omega
      · have hQ : ¬ Nonempty (L.induce (T : Set Y) ≃g F) := fun h => hP (z1.mpr h)
        simp only [hP, hQ, if_false] at hK hL
        omega
    obtain ⟨ψ⟩ := ih _ z4 (K.induce ((R K x : Set X)ᶜ)) (L.induce ((T : Set Y)ᶜ)) rfl z13
    exact q22 (S := (R K x : Set X)) (T := (T : Set Y)) hS.2 hT.2 φ ψ
  · by_cases hY : Nonempty Y
    · exfalso
      obtain ⟨y⟩ := hY
      obtain ⟨S, hS, -⟩ := q29 (fun k F hF => (hc k F hF).symm) (q11 L y)
      obtain ⟨x, -⟩ := q13 hS
      exact hX ⟨x⟩
    · have : IsEmpty X := not_nonempty_iff.mp hX
      have : IsEmpty Y := not_nonempty_iff.mp hY
      exact ⟨⟨Equiv.equivOfIsEmpty X Y, fun {a} => isEmptyElim a⟩⟩

/-- Vertices whose component has more than `k` vertices. -/
def q31 (K : SimpleGraph X) (k : ℕ) : Set X := {x | k < (R K x).card}

theorem q32 (K : SimpleGraph X) (k : ℕ) :
    ∀ x y, x ∈ q31 K k → K.Adj x y → y ∈ q31 K k := by
  intro x y hx h
  change k < (R K y).card
  rw [← q12 h]
  exact hx

theorem q33 {k : ℕ} (K : SimpleGraph X) (F : SimpleGraph (Fin k)) (hF : F.Connected) :
    sC K F = cC K F + sC (K.induce (q31 K k)) F := by
  rw [q16]
  have hc := card_filter_add_card_filter_not
    (s := univ.filter fun S : Finset X => Nonempty (K.induce (S : Set X) ≃g F))
    (fun S : Finset X => ∀ x ∈ S, x ∈ q31 K k)
  rw [filter_filter, filter_filter] at hc
  unfold sC cC
  rw [← hc, add_comm]
  congr 1
  · congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hP, hD⟩
      have z5 := q14 hP
      obtain ⟨f⟩ := hP
      have z6 : (K.induce (S : Set X)).Connected := f.connected_iff.mpr hF
      have : ∃ x, x ∈ S ∧ ¬ k < (R K x).card := by
        by_contra hne
        apply hD
        intro x hx
        by_contra hxU
        exact hne ⟨x, hx, hxU⟩
      obtain ⟨x, hxS, hxk⟩ := this
      have z9 : S ⊆ R K x := by
        intro y hy
        exact q9.mpr (q6
          (z6.preconnected ⟨x, Finset.mem_coe.mpr hxS⟩ ⟨y, Finset.mem_coe.mpr hy⟩))
      have z16 : S = R K x := eq_of_subset_of_card_le z9 (by omega)
      refine ⟨?_, ⟨f⟩⟩
      rw [z16]
      exact q11 K x
    · rintro ⟨hC, hP⟩
      refine ⟨hP, ?_⟩
      intro hD
      obtain ⟨x, hx⟩ := q13 hC
      have h1 := hD x hx
      change k < (R K x).card at h1
      rw [q10 hC hx, q14 hP] at h1
      omega
  · congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm

theorem q34 {k j : ℕ} (K : SimpleGraph X) (F : SimpleGraph (Fin j)) :
    cC (K.induce (q31 K k)) F = if k < j then cC K F else 0 := by
  rw [q25 K (q32 K k) F]
  split_ifs with hkj
  · unfold cC
    congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      intro x hx
      change k < (R K x).card
      rw [q10 h.1 hx, q14 h.2]
      exact hkj
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro S - ⟨hD, hC, hP⟩
    obtain ⟨x, hx⟩ := q13 hC
    have h1 := hD x hx
    change k < (R K x).card at h1
    rw [q10 hC hx, q14 hP] at h1
    exact hkj h1

theorem q35 {k : ℕ} (K : SimpleGraph X) (hK : ¬ K.Connected) (hk : Fintype.card X ≤ k)
    (F : SimpleGraph (Fin k)) : cC K F = 0 := by
  unfold cC
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro S - ⟨hC, hP⟩
  have z5 := q14 hP
  have hle := card_le_univ S
  have hS : S = univ := eq_univ_of_card S (by omega)
  have h := hC.1
  rw [hS, Finset.coe_univ] at h
  exact hK ((induceUnivIso K).connected_iff.mp h)

end general

theorem q36 {W : Type} [Fintype W] (H : SimpleGraph W) (hc : H.Connected)
    (hn : 2 ≤ Fintype.card W) : ∃ a b, a ≠ b ∧ (H.induce ({a}ᶜ : Set W)).Connected ∧
      (H.induce ({b}ᶜ : Set W)).Connected := by
  obtain ⟨T, hle, hT⟩ := hc.exists_isTree_le
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  exact ⟨u, v, huv, (hT.1.induce_compl_singleton_of_degree_eq_one hu).mono (fun _ _ h => hle h),
    (hT.1.induce_compl_singleton_of_degree_eq_one hv).mono (fun _ _ h => hle h)⟩

theorem q37 {V : Type} [Fintype V] (G : SimpleGraph V) (hG : ¬ G.Connected)
    (h3 : 3 ≤ Fintype.card V) {v w : V} (hvw : v ≠ w)
    (hv : (G.induce ({v}ᶜ : Set V)).Connected) (hw : (G.induce ({w}ᶜ : Set V)).Connected) :
    False := by
  have hr : ∀ {u : V}, (G.induce ({u}ᶜ : Set V)).Connected → ∀ a b : V, a ≠ u → b ≠ u →
      G.Reachable a b := fun hu a b ha hb =>
    q6 (hu.preconnected ⟨a, Set.mem_compl_singleton_iff.mpr ha⟩
      ⟨b, Set.mem_compl_singleton_iff.mpr hb⟩)
  have z4 : ({v, w} : Finset V).card < (univ : Finset V).card := by
    have := card_le_two (a := v) (b := w)
    rw [card_univ]
    omega
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card z4
  have z14 : c ≠ v := fun h => hc (by simp [h])
  have z15 : c ≠ w := fun h => hc (by simp [h])
  apply hG
  have z7 : ∀ x, G.Reachable x c := by
    intro x
    by_cases hx : x = v
    · exact hr hw x c (by rw [hx]; exact hvw) z15
    · exact hr hv x c hx z14
  exact (connected_iff_exists_forall_reachable G).mpr ⟨c, fun x => (z7 x).symm⟩

theorem q38 {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ¬ G.Connected) (h3 : 3 ≤ Fintype.card V) (z2 : Hypomorphic G H) : ¬ H.Connected := by
  intro hH
  obtain ⟨σ, hc⟩ := z2
  have hn : Fintype.card W = Fintype.card V := (Fintype.card_congr σ).symm
  obtain ⟨a, b, hab, ha, hb⟩ := q36 H hH (by omega)
  have z0 : ∀ w, (H.induce ({w}ᶜ : Set W)).Connected →
      (G.induce ({σ.symm w}ᶜ : Set V)).Connected := by
    intro w hw
    obtain ⟨φ⟩ := hc (σ.symm w)
    rw [σ.apply_symm_apply] at φ
    exact φ.connected_iff.mpr hw
  exact q37 G hG h3 (fun h => hab (σ.symm.injective h)) (z0 a ha) (z0 b hb)

theorem H1proof : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2.H1 := by
  intro V W _ _ h3 G H hG z2
  have hH := q38 hG h3 z2
  have hn : Fintype.card V = Fintype.card W := z2.card_eq
  have z18 : ∀ m k (F : SimpleGraph (Fin k)), F.Connected → Fintype.card V ≤ k + m →
      cC G F = cC H F := by
    intro m
    induction m with
    | zero =>
      intro k F _ hk
      rw [q35 G hG (by omega), q35 H hH (by omega)]
    | succ m ih =>
      intro k F hF hk
      by_cases hk' : Fintype.card V ≤ k + m
      · exact ih k F hF hk'
      · have hU : ∀ j (F' : SimpleGraph (Fin j)), F'.Connected →
            cC (G.induce (q31 G k)) F' = cC (H.induce (q31 H k)) F' := by
          intro j F' z10
          rw [q34, q34]
          split_ifs with hkj
          · exact ih j F' z10 (by omega)
          · rfl
        obtain ⟨ψ⟩ := q30 _ (G.induce (q31 G k)) (H.induce (q31 H k)) rfl hU
        have e1 := q33 G F hF
        have e2 := q33 H F hF
        have e3 := q20 z2 (show k < Fintype.card V by omega) F
        have e4 := q18 ψ F
        omega
  exact q30 _ G H rfl (fun k F hF => z18 (Fintype.card V) k F hF (by omega))

end OMA.KellyDisc

theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2.H1 :=
  OMA.KellyDisc.H1proof
