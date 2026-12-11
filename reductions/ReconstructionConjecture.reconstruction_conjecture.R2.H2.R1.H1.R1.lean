import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1

/-!
A card collision in the two-degree case forces adjacent degree values.
A card of a low vertex then detects how many upper-degree vertices survive.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1

open Classical Finset SimpleGraph ReconstructionConjecture
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2

private theorem collision_degrees {V : Type} [Fintype V] (G : SimpleGraph V)
    {v : V} (u w : ({v}ᶜ : Set V))
    (hEq : (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w)
    (hu : G.Adj u v) (hw : ¬ G.Adj w v) :
    G.degree u = G.degree w + 1 := by
  have h1 := induce_degree G v u
  have h2 := induce_degree G v w
  simp only [hu,if_true] at h1
  simp only [hw,if_false,add_zero] at h2
  omega

theorem consecutive_degrees {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcard : 0 < Fintype.card V)
    (collide : ∀ v : V, ∃ u w : ({v}ᶜ : Set V),
      (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧ G.Adj u v ∧ ¬G.Adj w v)
    (two : (univ.image fun v : V => G.degree v).card ≤ 2) :
    ∃ d : ℕ, ∀ v : V, G.degree v = d ∨ G.degree v = d+1 := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hcard
  obtain ⟨u,w,eq,hu,hw⟩ := collide v
  have diff := collision_degrees G u w eq hu hw
  let d := G.degree w
  have hsub : ({d,d+1} : Finset ℕ) ⊆ univ.image (fun x : V => G.degree x) := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact mem_image.mpr ⟨w,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨u,mem_univ _,diff⟩
  have hset : ({d,d+1} : Finset ℕ) = univ.image (fun x : V => G.degree x) :=
    eq_of_subset_of_card_le hsub (by simpa using two)
  refine ⟨d,fun x => ?_⟩
  have hmem : G.degree x ∈ ({d,d+1} : Finset ℕ) := hset.symm ▸ mem_image.mpr ⟨x,mem_univ _,rfl⟩
  simpa using hmem

private theorem collision_witnesses {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (types : ∀ v, G.degree v = d ∨ G.degree v = d+1)
    (collide : ∀ v : V, ∃ u w : ({v}ᶜ : Set V),
      (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧ G.Adj u v ∧ ¬G.Adj w v)
    (v : V) : (∃ u, G.degree u = d+1 ∧ G.Adj u v) ∧
      ∃ w, G.degree w = d ∧ w ≠ v ∧ ¬G.Adj w v := by
  obtain ⟨u,w,eq,hu,hw⟩ := collide v
  have diff := collision_degrees G u w eq hu hw
  have uw := types u
  have ww := types w
  exact ⟨⟨u,by omega,hu⟩,⟨w,by omega,w.property,hw⟩⟩

private theorem high_in_card {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (types : ∀ v, G.degree v = d ∨ G.degree v = d+1)
    {v : V} (u : ({v}ᶜ : Set V)) :
    (G.induce {v}ᶜ).degree u = d+1 ↔ G.degree u = d+1 ∧ ¬ G.Adj u v := by
  have eq := induce_degree G v u
  constructor
  · intro hcard
    by_cases adj : G.Adj u v
    · rw [if_pos adj,hcard] at eq
      rcases types u with h | h <;> rw [h] at eq <;> omega
    · rw [if_neg adj,add_zero,hcard] at eq
      exact ⟨eq.symm,adj⟩
  · rintro ⟨hdeg,adj⟩
    rwa [if_neg adj,add_zero,hdeg] at eq

private theorem unique_high_card {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} {x y v : V}
    (types : ∀ w, G.degree w = d ∨ G.degree w = d+1)
    (pair : ∀ w, G.degree w = d+1 ↔ w=x ∨ w=y)
    (hne : x ≠ y) (low : G.degree v = d) :
    (∃! w : ({v}ᶜ : Set V), (G.induce {v}ᶜ).degree w = d+1) ↔
      (G.Adj v x ↔ ¬G.Adj v y) := by
  have hx : G.degree x = d+1 := (pair x).mpr (Or.inl rfl)
  have hy : G.degree y = d+1 := (pair y).mpr (Or.inr rfl)
  have hxv : x ≠ v := fun h => by rw [h,low] at hx; omega
  have hyv : y ≠ v := fun h => by rw [h,low] at hy; omega
  let X : ({v}ᶜ : Set V) := ⟨x,hxv⟩
  let Y : ({v}ᶜ : Set V) := ⟨y,hyv⟩
  have hXNeY : X ≠ Y := fun h => hne (congrArg Subtype.val h)
  have view (w : ({v}ᶜ : Set V)) : (G.induce {v}ᶜ).degree w = d+1 ↔
      (w=X ∧ ¬G.Adj v x) ∨ (w=Y ∧ ¬G.Adj v y) := by
    rw [high_in_card types, pair]
    constructor
    · rintro ⟨h|h,non⟩
      · refine Or.inl ⟨Subtype.ext h,?_⟩
        intro e
        exact non (h.symm ▸ e.symm)
      · refine Or.inr ⟨Subtype.ext h,?_⟩
        intro e
        exact non (h.symm ▸ e.symm)
    · rintro (⟨rfl,non⟩|⟨rfl,non⟩)
      · exact ⟨Or.inl rfl,fun h => non h.symm⟩
      · exact ⟨Or.inr rfl,fun h => non h.symm⟩
  simp_rw [view]
  by_cases h1 : G.Adj v x <;> by_cases h2 : G.Adj v y
  · simp [h1,h2]
  · simp [h1,h2]
  · simp [h1,h2]
  · refine iff_of_false ?_ (fun h => h1 (h.mpr h2))
    rintro ⟨w,_,unique⟩
    have hu := unique X (Or.inl ⟨rfl,h1⟩)
    have hv := unique Y (Or.inr ⟨rfl,h2⟩)
    exact hXNeY (hu.trans hv.symm)

private theorem degree_unique_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ)
    (h : ∃! v : V, G.degree v = d) : ∃! v : W, H.degree v = d := by
  obtain ⟨u,hu,unique⟩ := h
  refine ⟨e u,?_,?_⟩
  · change G.degree u = d at hu
    exact (iso_degree e u).trans hu
  · intro v hv
    change H.degree v = d at hv
    have hd : H.degree (e (e.symm v)) = G.degree (e.symm v) := iso_degree e (e.symm v)
    rw [e.apply_symm_apply v] at hd
    have he := congrArg e (unique (e.symm v) (hd.symm.trans hv))
    exact (e.apply_symm_apply v).symm.trans he


private theorem low_of_not_pair {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} {x y : V}
    (types : ∀ w, G.degree w = d ∨ G.degree w = d+1)
    (pair : ∀ w, G.degree w = d+1 ↔ w=x ∨ w=y)
    {w : V} (hx : w ≠ x) (hy : w ≠ y) : G.degree w = d := by
  rcases types w with h|h
  · exact h
  · exact ((pair w).mp h).elim (fun e => (hx e).elim) (fun e => (hy e).elim)

private theorem high_card_pattern {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} {x y : V}
    (types : ∀ w, G.degree w = d ∨ G.degree w = d+1)
    (pair : ∀ w, G.degree w = d+1 ↔ w=x ∨ w=y)
    (adj : G.Adj y x)
    (pattern : ∀ w, G.degree w = d → (G.Adj w x ↔ ¬G.Adj w y)) :
    let Y : ({x}ᶜ : Set V) := ⟨y,adj.ne⟩
    (G.induce {x}ᶜ).degree Y = d ∧
      ∀ w : ({x}ᶜ : Set V), w ≠ Y →
        ((G.induce {x}ᶜ).Adj Y w ↔ (G.induce {x}ᶜ).degree w = d) := by
  let Y : ({x}ᶜ : Set V) := ⟨y,adj.ne⟩
  change (G.induce {x}ᶜ).degree Y = d ∧
    ∀ w : ({x}ᶜ : Set V), w ≠ Y → ((G.induce {x}ᶜ).Adj Y w ↔ (G.induce {x}ᶜ).degree w = d)
  constructor
  · have h := induce_degree G x Y
    change (G.induce {x}ᶜ).degree Y + (if G.Adj y x then 1 else 0) = G.degree y at h
    rw [(pair y).mpr (Or.inr rfl),if_pos adj] at h
    exact Nat.add_right_cancel h
  · intro w hne
    have hx : w.val ≠ x := w.property
    have hy : w.val ≠ y := fun h => hne (Subtype.ext h)
    have low := low_of_not_pair types pair hx hy
    have eq := induce_degree G x w
    have hp := pattern w.val low
    change G.Adj y w.val ↔ (G.induce {x}ᶜ).degree w = d
    by_cases hx' : G.Adj w.val x
    · have notAdj : ¬ G.Adj y w.val := fun h => hp.mp hx' h.symm
      have notDeg : (G.induce {x}ᶜ).degree w ≠ d := by
        intro h
        rw [if_pos hx',low,h] at eq
        omega
      exact iff_of_false notAdj notDeg
    · have adj : G.Adj y w.val := by
        by_contra! notAdj
        exact hx' (hp.mpr (fun h => notAdj h.symm))
      rw [if_neg hx',add_zero,low] at eq
      exact iff_of_true adj eq

private theorem swap_twins {V : Type} {G : SimpleGraph V} (u v : V)
    (twins : ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) :
    ∃ e : G ≃g G, e u = v := by
  classical
  let e := Equiv.swap u v
  have eu : e u = v := Equiv.swap_apply_left _ _
  have ev : e v = u := Equiv.swap_apply_right _ _
  have fixed (w) (hu : w ≠ u) (hv : w ≠ v) : e w = w :=
    Equiv.swap_apply_of_ne_of_ne hu hv
  refine ⟨⟨e,?_⟩,eu⟩
  intro a b
  change G.Adj (e a) (e b) ↔ G.Adj a b
  by_cases ha : a = u
  · subst a
    by_cases hb : b = u
    · subst b; simp [eu]
    by_cases hc : b = v
    · subst b; rw [eu,ev,G.adj_comm]
    · rw [eu,fixed b hb hc]
      exact (twins b hb hc).symm
  · by_cases hb : a = v
    · subst a
      by_cases hc : b = u
      · subst b; rw [eu,ev,G.adj_comm]
      by_cases hd : b = v
      · subst b; simp [ev]
      · rw [ev,fixed b hc hd]
        exact twins b hc hd
    · rw [fixed a ha hb]
      by_cases hc : b = u
      · subst b
        rw [eu,G.adj_comm a v,G.adj_comm a u]
        exact (twins a ha hb).symm
      by_cases hd : b = v
      · subst b
        rw [ev,G.adj_comm a u,G.adj_comm a v]
        exact twins a ha hb
      · rw [fixed b hc hd]

private theorem reattach {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    (e : G.induce {v}ᶜ ≃g H.induce {w}ᶜ)
    (align : ∀ u : ({v}ᶜ : Set V), G.Adj u v ↔ H.Adj (e u) w) :
    Nonempty (G ≃g H) := by
  classical
  let cardEquiv : {u // u ≠ v} ≃ {z // z ≠ w} := e.toEquiv
  let f : V ≃ W := (Equiv.optionSubtypeNe v).symm.trans
    ((Equiv.optionCongr cardEquiv).trans (Equiv.optionSubtypeNe w))
  have fv : f v = w := by
    unfold f
    rw [Equiv.trans_apply,Equiv.optionSubtypeNe_symm_self]
    rfl
  have fu (u : V) (hu : u ≠ v) : f u = (e ⟨u,hu⟩ : W) := by
    unfold f
    rw [Equiv.trans_apply,Equiv.optionSubtypeNe_symm_of_ne hu]
    rfl
  refine ⟨⟨f,?_⟩⟩
  intro a b
  by_cases ha : a=v <;> by_cases hb : b=v
  · rw [ha,hb,fv]
    exact iff_of_false H.irrefl G.irrefl
  · rw [ha,fv,fu b hb,H.adj_comm,G.adj_comm]
    exact (align ⟨b,hb⟩).symm
  · rw [hb,fv,fu a ha]
    exact (align ⟨a,ha⟩).symm
  · rw [fu a ha,fu b hb]
    exact e.map_rel_iff

/-- Two upper-degree vertices reconstruct the graph when their lower-degree
neighborhoods are disjoint and every lower-degree vertex meets one of them. -/
theorem reconstruct_two_high {V W : Type} [Fintype V] [Fintype W]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (H : SimpleGraph W)
    (hyp : Hypomorphic G H) {d : ℕ} {x y : V} (hxy : x ≠ y)
    (types : ∀ v, G.degree v = d ∨ G.degree v = d+1)
    (pair : ∀ v, G.degree v = d+1 ↔ v=x ∨ v=y)
    (adj : G.Adj y x)
    (pattern : ∀ v, G.degree v = d → (G.Adj v x ↔ ¬G.Adj v y)) :
    Nonempty (G ≃g H) := by
  obtain ⟨σ,cards⟩ := hyp
  have degrees (v : W) : H.degree v = G.degree (σ.symm v) := by
    have h := deg_hyp hV G H σ cards (σ.symm v)
    rw [σ.apply_symm_apply v] at h
    exact h
  have typesH (v : W) : H.degree v = d ∨ H.degree v = d+1 :=
    degrees v ▸ types (σ.symm v)
  have pairH (v : W) : H.degree v = d+1 ↔ v=σ x ∨ v=σ y := by
    rw [degrees,pair,Equiv.symm_apply_eq,Equiv.symm_apply_eq]
  have hxyH : σ x ≠ σ y := fun h => hxy (σ.injective h)
  obtain ⟨φ⟩ := cards x
  let Y : ({x}ᶜ : Set V) := ⟨y,hxy.symm⟩
  let YH : ({σ x}ᶜ : Set W) := ⟨σ y,hxyH.symm⟩
  have adjH : H.Adj (σ y) (σ x) := by
    by_contra! notAdj
    have ht : (H.induce {σ x}ᶜ).degree YH = d+1 :=
      (high_in_card typesH YH).mpr ⟨(pairH _).mpr (Or.inr rfl),notAdj⟩
    have ht' : (G.induce {x}ᶜ).degree (φ.symm YH) = d+1 := by
      have hh : (H.induce {σ x}ᶜ).degree (φ (φ.symm YH)) =
          (G.induce {x}ᶜ).degree (φ.symm YH) := iso_degree φ (φ.symm YH)
      rw [φ.apply_symm_apply YH] at hh
      exact hh.symm.trans ht
    have bad := (high_in_card types _).mp ht'
    rcases (pair _).mp bad.1 with h|h
    · exact (φ.symm YH).property h
    · exact bad.2 (by simpa only [h] using adj)
  have patternH (v : W) (lowH : H.degree v = d) : H.Adj v (σ x) ↔ ¬H.Adj v (σ y) := by
    have low : G.degree (σ.symm v) = d := (degrees v).symm.trans lowH
    obtain ⟨f⟩ := cards (σ.symm v)
    have uniqueG := (unique_high_card types pair hxy low).mpr (pattern _ low)
    have uniqueH := degree_unique_of_iso f (d+1) uniqueG
    have eq : σ (σ.symm v) = v := σ.apply_symm_apply v
    rw [eq] at uniqueH
    exact (unique_high_card typesH pairH hxyH lowH).mp uniqueH
  have patG := high_card_pattern types pair adj pattern
  have patH := high_card_pattern typesH pairH adjH patternH
  have twin (z : ({σ x}ᶜ : Set W)) (h1 : z ≠ φ Y) (h2 : z ≠ YH) :
      (H.induce {σ x}ᶜ).Adj (φ Y) z ↔ (H.induce {σ x}ᶜ).Adj YH z := by
    have hpre : φ.symm z ≠ Y := fun h => h1 (by
      simpa only [φ.apply_symm_apply] using congrArg φ h)
    calc
      _ ↔ (G.induce {x}ᶜ).Adj Y (φ.symm z) := by
        have hh : (H.induce {σ x}ᶜ).Adj (φ Y) (φ (φ.symm z)) ↔
            (G.induce {x}ᶜ).Adj Y (φ.symm z) := φ.map_rel_iff
        simpa only [φ.apply_symm_apply] using hh
      _ ↔ (G.induce {x}ᶜ).degree (φ.symm z) = d := patG.2 _ hpre
      _ ↔ (H.induce {σ x}ᶜ).degree z = d := by
        have h : (H.induce {σ x}ᶜ).degree (φ (φ.symm z)) =
            (G.induce {x}ᶜ).degree (φ.symm z) := iso_degree φ (φ.symm z)
        rw [φ.apply_symm_apply z] at h
        rw [h]
      _ ↔ _ := (patH.2 z h2).symm
  obtain ⟨f,hf⟩ := swap_twins (φ Y) YH twin
  let e : G.induce {x}ᶜ ≃g H.induce {σ x}ᶜ := φ.trans f
  have alignY : e Y = YH := hf
  apply reattach e
  intro u
  by_cases same : u = Y
  · subst u
    rw [alignY]
    exact iff_of_true adj adjH
  · have hu : u.val ≠ y := fun h => same (Subtype.ext h)
    have huH : (e u).val ≠ σ y := by
      intro h
      have hh : e u = YH := Subtype.ext h
      exact same (e.injective (hh.trans alignY.symm))
    have low := low_of_not_pair types pair u.property hu
    have lowH := low_of_not_pair typesH pairH (e u).property huH
    have degG : (G.induce {x}ᶜ).degree u + (if G.Adj u x then 1 else 0) = d :=
      (induce_degree G x u).trans low
    have degH : (H.induce {σ x}ᶜ).degree (e u) + (if H.Adj (e u) (σ x) then 1 else 0) = d :=
      (induce_degree H (σ x) (e u)).trans lowH
    have eq : (H.induce {σ x}ᶜ).degree (e u) = (G.induce {x}ᶜ).degree u := iso_degree e u
    have einc : (if G.Adj u x then 1 else 0 : ℕ) =
        (if H.Adj (e u) (σ x) then 1 else 0) := by
      apply Nat.add_left_cancel (n := (G.induce {x}ᶜ).degree u)
      calc
        _ = d := degG
        _ = (H.induce {σ x}ᶜ).degree (e u) + (if H.Adj (e u) (σ x) then 1 else 0) := degH.symm
        _ = _ := congrArg (fun j : ℕ => j + (if H.Adj (e u) (σ x) then 1 else 0)) eq
    by_cases huG : G.Adj u x <;> by_cases huH : H.Adj (e u) (σ x)
      <;> simp only [huG,huH,if_true,if_false,iff_self] at einc ⊢
    all_goals omega
private theorem complement_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : Nonempty (Gᶜ ≃g Hᶜ) := by
  refine ⟨⟨f.toEquiv,?_⟩⟩
  intro a b
  change (f a ≠ f b ∧ ¬H.Adj (f a) (f b)) ↔ (a ≠ b ∧ ¬G.Adj a b)
  exact and_congr (not_congr f.injective.eq_iff) (not_congr f.map_rel_iff)

private theorem complement_hypomorphic {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (hyp : Hypomorphic G H) : Hypomorphic Gᶜ Hᶜ := by
  have induced {X : Type} (K : SimpleGraph X) (S : Set X) :
      Kᶜ.induce S = (K.induce S)ᶜ := by
    ext a b
    change (a.val ≠ b.val ∧ ¬ K.Adj a b) ↔ (a ≠ b ∧ ¬ K.Adj a b)
    exact and_congr (not_congr Subtype.val_injective.eq_iff) Iff.rfl
  obtain ⟨σ,cards⟩ := hyp
  refine ⟨σ,fun v => ?_⟩
  obtain ⟨f⟩ := cards v
  rw [induced,induced]
  exact complement_iso f


/-- Two upper-degree vertices that share a lower-degree neighbor. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ) (x y : V), G.Connected →
      Gᶜ.Connected → Hypomorphic G H → x ≠ y → G.Adj y x →
      (∀ v, G.degree v=d ∨ G.degree v=d+1) →
      (∀ v, G.degree v=d+1 ↔ v=x ∨ v=y) →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ G.Adj w v) →
      (∃ u, G.degree u=d ∧ G.Adj u x ∧ G.Adj u y) → Nonempty (G ≃g H)

/-- Both consecutive degree classes have at least three vertices. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ), G.Connected →
      Gᶜ.Connected → Hypomorphic G H →
      (∀ v, G.degree v=d ∨ G.degree v=d+1) →
      (∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧
          G.Adj u v ∧ ¬ G.Adj w v) →
      (∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.degree x=d+1 ∧ G.degree y=d+1 ∧ G.degree z=d+1) →
      (∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.degree x=d ∧ G.degree y=d ∧ G.degree z=d) →
      Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1.H1 := by
  intro small large
  have resolve_orientation
      {V W : Type} [Fintype V] [Fintype W] (hV : 3 ≤ Fintype.card V)
      (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ)
      (conn : G.Connected) (cconn : Gᶜ.Connected) (hyp : Hypomorphic G H)
      (types : ∀ v, G.degree v=d ∨ G.degree v=d+1)
      (collide : ∀ v : V, ∃ u w : ({v}ᶜ : Set V),
        (G.induce {v}ᶜ).degree u = (G.induce {v}ᶜ).degree w ∧ G.Adj u v ∧ ¬G.Adj w v)
      (balance :
        (∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.degree x=d+1 ∧ G.degree y=d+1 ∧ G.degree z=d+1) →
        (∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.degree x=d ∧ G.degree y=d ∧ G.degree z=d)) :
      Nonempty (G ≃g H) := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    obtain ⟨x,hx,_⟩ := (collision_witnesses types collide v).1
    obtain ⟨y,hy,adj⟩ := (collision_witnesses types collide x).1
    have hxy : x ≠ y := adj.ne.symm
    by_cases third : ∃ z, G.degree z = d+1 ∧ z ≠ x ∧ z ≠ y
    · obtain ⟨z,hz,hzx,hzy⟩ := third
      have three : ∃ x y z : V,
          x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.degree x=d+1 ∧ G.degree y=d+1 ∧ G.degree z=d+1 :=
        ⟨x,y,z,hxy,hzx.symm,hzy.symm,hx,hy,hz⟩
      exact large hV G H d conn cconn hyp types collide three (balance three)
    have pair (w : V) : G.degree w=d+1 ↔ w=x ∨ w=y := by
      constructor
      · intro h
        by_contra! no
        exact third ⟨w,h,no.1,no.2⟩
      · rintro (rfl|rfl)
        · exact hx
        · exact hy
    by_cases shared : ∃ v, G.degree v=d ∧ G.Adj v x ∧ G.Adj v y
    · exact small hV G H d x y conn cconn hyp hxy adj types pair collide shared
    apply reconstruct_two_high hV G H hyp hxy types pair adj
    intro w hw
    constructor
    · intro hX hY
      exact shared ⟨w,hw,hX,hY⟩
    · intro hY
      obtain ⟨u,hu,edge⟩ := (collision_witnesses types collide w).1
      rcases (pair u).mp hu with rfl|rfl
      · exact edge.symm
      · exact (hY edge.symm).elim
  intro V W _ _ hV G H _ conn cconn hyp collide two
  obtain ⟨d,types⟩ := consecutive_degrees G (by omega) collide two
  by_cases threeLow : ∃ x y z : V,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.degree x=d ∧ G.degree y=d ∧ G.degree z=d
  · exact resolve_orientation hV G H d conn cconn hyp types collide (fun _ => threeLow)
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨z,hz,_⟩ := (collision_witnesses types collide v).1
  have high_lt : d+1 < Fintype.card V := hz ▸ G.degree_lt_card_verts z
  let K : SimpleGraph V := Gᶜ
  let L : SimpleGraph W := Hᶜ
  let : DecidableRel K.Adj := fun _ _ => Classical.propDecidable _
  let e : ℕ := Fintype.card V - (d + 2)
  have mirror (w : V) : K.degree w = Fintype.card V - 1 - G.degree w := degree_compl G w
  have mirrorHi (w : V) : K.degree w = e + 1 ↔ G.degree w=d := by
    rw [mirror]; dsimp [e]
    rcases types w with h|h <;> omega
  have mirrorLow (w : V) : K.degree w=e ↔ G.degree w=d+1 := by
    rw [mirror]; dsimp [e]
    rcases types w with h|h <;> omega
  have mirrorTypes (w : V) : K.degree w=e ∨ K.degree w=e+1 := by
    rcases types w with h|h
    · exact Or.inr ((mirrorHi w).mpr h)
    · exact Or.inl ((mirrorLow w).mpr h)
  have mirrorCollide (v : V) : ∃ u w : ({v}ᶜ : Set V),
      (K.induce {v}ᶜ).degree u = (K.induce {v}ᶜ).degree w ∧
        K.Adj u v ∧ ¬ K.Adj w v := by
    obtain ⟨⟨u,hu,adj⟩,⟨w,hw,hne,notAdj⟩⟩ := collision_witnesses types collide v
    let Wc : ({v}ᶜ : Set V) := ⟨w,hne⟩
    let Uc : ({v}ᶜ : Set V) := ⟨u,adj.ne⟩
    have edge : K.Adj Wc v := ⟨hne,notAdj⟩
    have no : ¬K.Adj Uc v := fun h => h.2 adj
    refine ⟨Wc,Uc,?_,edge,no⟩
    have h1 := induce_degree K v Wc
    have h2 := induce_degree K v Uc
    change (K.induce {v}ᶜ).degree Wc + (if K.Adj Wc v then 1 else 0) = K.degree w at h1
    change (K.induce {v}ᶜ).degree Uc + (if K.Adj Uc v then 1 else 0) = K.degree u at h2
    rw [if_pos edge,(mirrorHi w).mpr hw] at h1
    rw [if_neg no,add_zero,(mirrorLow u).mpr hu] at h2
    omega
  have reverseBalance :
      (∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        K.degree x=e+1 ∧ K.degree y=e+1 ∧ K.degree z=e+1) →
      (∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        K.degree x=e ∧ K.degree y=e ∧ K.degree z=e) := by
    rintro ⟨x,y,z,hxy,hxz,hyz,hx,hy,hz⟩
    exact (threeLow ⟨x,y,z,hxy,hxz,hyz,(mirrorHi x).mp hx,(mirrorHi y).mp hy,(mirrorHi z).mp hz⟩).elim
  have hK : Kᶜ.Connected := by simpa only [K,compl_compl] using conn
  obtain ⟨f⟩ := resolve_orientation hV K L e cconn hK
    (complement_hypomorphic hyp) mirrorTypes mirrorCollide reverseBalance
  simpa only [K,L,compl_compl] using complement_iso f

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R1_H1_R1
