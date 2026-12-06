import OMAStatements.S_mo_501609

namespace OMA.S_mo_501609

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
noncomputable def nb (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ.filter (fun v => v ∉ S ∧ ∃ s ∈ S, G.Adj s v)

lemma mem_nb {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ nb G S ↔ v ∉ S ∧ ∃ s ∈ S, G.Adj s v := by
  unfold nb; simp

noncomputable def cl (G : SimpleGraph V) (S : Finset V) : Finset V := S ∪ nb G S

lemma mem_cl {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ cl G S ↔ v ∈ S ∨ ∃ s ∈ S, G.Adj s v := by
  unfold cl; rw [mem_union, mem_nb]; tauto

def Flap (G : SimpleGraph V) (k : ℕ) (L : Finset V) : Prop :=
  ∃ X : Finset V, X.card < k ∧ IsComponentOf G X (L : Set V)

inductive Q (G : SimpleGraph V) (k : ℕ) (P : Finset V → Prop) : Finset V → Prop
  | empty : Q G k P ∅
  | leaf {L : Finset V} : Flap G k L → P L → Q G k P L
  | split {R1 R2 : Finset V} : Q G k P R1 → Q G k P R2 → Disjoint R1 R2 →
      (∀ x ∈ R1, ∀ y ∈ R2, ¬ G.Adj x y) → (nb G (R1 ∪ R2)).card < k → Q G k P (R1 ∪ R2)
  | place {R : Finset V} {v : V} : v ∈ R → (nb G R).card + 1 < k → Q G k P (R.erase v) →
      Q G k P R

variable {G : SimpleGraph V} {k : ℕ}

lemma comp_iff {X : Finset V} {C : Finset V} (h : IsComponentOf G X (C : Set V)) :
    ∃ c, ∃ hc : c ∉ X, ∀ x, x ∈ C ↔ ∃ hx : x ∉ X,
      (G.induce {x | x ∉ X}).Reachable ⟨c, hc⟩ ⟨x, hx⟩ := by
  obtain ⟨c, hc, hC⟩ := h
  refine ⟨c, hc, fun x => ?_⟩
  have := Set.ext_iff.1 hC x
  simpa using this

lemma comp_closed {X C : Finset V} (h : IsComponentOf G X (C : Set V)) {x y : V}
    (hx : x ∈ C) (hy : y ∉ X) (hxy : G.Adj x y) : y ∈ C := by
  obtain ⟨c, hc, hC⟩ := comp_iff h
  obtain ⟨hx', r⟩ := (hC x).1 hx
  refine (hC y).2 ⟨hy, r.trans ?_⟩
  exact SimpleGraph.Adj.reachable (by simpa using hxy)

lemma comp_disj {X C : Finset V} (h : IsComponentOf G X (C : Set V)) {x : V}
    (hx : x ∈ C) : x ∉ X := by
  obtain ⟨c, hc, hC⟩ := comp_iff h
  exact ((hC x).1 hx).1

lemma comp_nonempty {X C : Finset V} (h : IsComponentOf G X (C : Set V)) : C.Nonempty := by
  obtain ⟨c, hc, hC⟩ := comp_iff h
  exact ⟨c, (hC c).2 ⟨hc, SimpleGraph.Reachable.refl _⟩⟩

lemma comp_nb {X C : Finset V} (h : IsComponentOf G X (C : Set V)) : nb G C ⊆ X := by
  intro v hv
  rw [mem_nb] at hv
  obtain ⟨hvC, s, hs, hsv⟩ := hv
  by_contra hvX
  exact hvC (comp_closed h hs hvX hsv)

lemma comp_sub {Y C R : Finset V} (h : IsComponentOf G Y (C : Set V)) {x : V}
    (hx : x ∈ C) (hxR : x ∈ R) (hR : nb G R ⊆ Y) : C ⊆ R := by
  obtain ⟨c, hc, hC⟩ := comp_iff h
  intro w hw
  obtain ⟨hx', rx⟩ := (hC x).1 hx
  obtain ⟨hw', rw⟩ := (hC w).1 hw
  obtain ⟨p⟩ := rx.symm.trans rw
  have key : ∀ (u w : ({x | x ∉ Y} : Set V)) (p : (G.induce {x | x ∉ Y}).Walk u w),
      u.1 ∈ R → w.1 ∈ R := by
    intro u w p
    induction p with
    | nil => exact id
    | cons h p ih =>
      intro hu
      apply ih
      rename_i a b c
      by_contra hb
      have hadj : G.Adj a.1 b.1 := by simpa using h
      have : b.1 ∈ nb G R := mem_nb.2 ⟨hb, a.1, hu, hadj⟩
      exact b.2 (hR this)
  exact key _ _ p hxR

open Classical in
noncomputable def compAt (G : SimpleGraph V) (X : Finset V) (v : V) (hv : v ∉ X) : Finset V :=
  Finset.univ.filter (fun w => ∃ hw : w ∉ X,
    (G.induce {x | x ∉ X}).Reachable ⟨v, hv⟩ ⟨w, hw⟩)

lemma compAt_comp (X : Finset V) (v : V) (hv : v ∉ X) :
    IsComponentOf G X (compAt G X v hv : Set V) := by
  refine ⟨v, hv, ?_⟩
  ext w; simp [compAt]

lemma mem_compAt_self (X : Finset V) (v : V) (hv : v ∉ X) : v ∈ compAt G X v hv := by
  simp only [compAt, mem_filter, mem_univ, true_and]
  exact ⟨hv, SimpleGraph.Reachable.refl _⟩

lemma flap_nb {L : Finset V} (h : Flap G k L) : (nb G L).card < k := by
  obtain ⟨X, hX, hc⟩ := h
  exact lt_of_le_of_lt (card_le_card (comp_nb hc)) hX

lemma flap_nonempty {L : Finset V} (h : Flap G k L) : L.Nonempty := by
  obtain ⟨X, hX, hc⟩ := h
  exact comp_nonempty hc


lemma Q.mono {P P' : Finset V → Prop} {R : Finset V} (h : Q G k P R)
    (hP : ∀ L, Flap G k L → P L → P' L) : Q G k P' R := by
  induction h with
  | empty => exact Q.empty
  | leaf hf hp => exact Q.leaf hf (hP _ hf hp)
  | split _ _ hd ha hc ih1 ih2 => exact Q.split ih1 ih2 hd ha hc
  | place hv hc _ ih => exact Q.place hv hc ih

lemma Q.comp {P P' : Finset V → Prop} {R : Finset V} (h : Q G k P R)
    (hP : ∀ L, Flap G k L → P L → Q G k P' L) : Q G k P' R := by
  induction h with
  | empty => exact Q.empty
  | leaf hf hp => exact hP _ hf hp
  | split _ _ hd ha hc ih1 ih2 => exact Q.split ih1 ih2 hd ha hc
  | place hv hc _ ih => exact Q.place hv hc ih

lemma nb_erase_sub (R : Finset V) (v : V) : nb G (R.erase v) ⊆ insert v (nb G R) := by
  intro x hx
  rw [mem_nb] at hx
  obtain ⟨hxR, s, hs, hsx⟩ := hx
  rw [mem_insert]
  by_cases hxv : x = v
  · exact Or.inl hxv
  · right
    refine mem_nb.2 ⟨fun h => hxR (mem_erase.2 ⟨hxv, h⟩), s, mem_of_mem_erase hs, hsx⟩

lemma nb_sdiff_sub {R X : Finset V} (h : nb G R ⊆ X) : nb G (R \ X) ⊆ X := by
  intro x hx
  rw [mem_nb] at hx
  obtain ⟨hxR, s, hs, hsx⟩ := hx
  rw [mem_sdiff] at hs hxR
  by_cases hx : x ∈ R
  · by_contra hX; exact hxR ⟨hx, hX⟩
  · exact h (mem_nb.2 ⟨hx, s, hs.1, hsx⟩)

lemma placeSet {P : Finset V → Prop} {X : Finset V} (hX : X.card < k) :
    ∀ n, ∀ R : Finset V, (R ∩ X).card = n → nb G R ⊆ X → Q G k P (R \ X) → Q G k P R := by
  intro n
  induction n with
  | zero =>
    intro R hn _ hQ
    have : R \ X = R := by
      rw [card_eq_zero] at hn
      ext x; simp only [mem_sdiff]
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, fun hx => ?_⟩
        have : x ∈ R ∩ X := mem_inter.2 ⟨h, hx⟩
        rw [hn] at this; simp at this
    rw [this] at hQ; exact hQ
  | succ n ih =>
    intro R hn hnb hQ
    have hne : (R ∩ X).Nonempty := by rw [← card_pos, hn]; omega
    obtain ⟨v, hv⟩ := hne
    rw [mem_inter] at hv
    have hvnb : v ∉ nb G R := fun h => (mem_nb.1 h).1 hv.1
    have hsub : nb G R ⊆ X.erase v := fun x hx =>
      mem_erase.2 ⟨fun h => hvnb (h ▸ hx), hnb hx⟩
    have hc : (nb G R).card + 1 < k := by
      have := card_le_card hsub
      rw [card_erase_of_mem hv.2] at this
      have : 0 < X.card := card_pos.2 ⟨v, hv.2⟩
      omega
    refine Q.place hv.1 hc ?_
    apply ih
    · have : (R.erase v ∩ X) = (R ∩ X).erase v := by
        ext x; simp [mem_erase, mem_inter]
      rw [this, card_erase_of_mem (mem_inter.2 hv)]; omega
    · intro x hx
      have := nb_erase_sub R v hx
      rw [mem_insert] at this
      rcases this with h | h
      · exact h ▸ hv.2
      · exact hnb h
    · have : R.erase v \ X = R \ X := by
        ext x; simp only [mem_sdiff, mem_erase]
        constructor
        · exact fun h => ⟨h.1.2, h.2⟩
        · intro h; exact ⟨⟨fun e => h.2 (e ▸ hv.2), h.1⟩, h.2⟩
      rw [this]; exact hQ

lemma decomp {X : Finset V} (hX : X.card < k) :
    ∀ n, ∀ T : Finset V, T.card = n → Disjoint T X → nb G T ⊆ X →
      Q G k (fun L => IsComponentOf G X (L : Set V) ∧ L ⊆ T) T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn hd hnb
  rcases T.eq_empty_or_nonempty with hT | ⟨t, ht⟩
  · subst hT; exact Q.empty
  have htX : t ∉ X := fun h => disjoint_left.1 hd ht h
  set C := compAt G X t htX with hCdef
  have hCc : IsComponentOf G X (C : Set V) := compAt_comp X t htX
  have htC : t ∈ C := mem_compAt_self X t htX
  have hCT : C ⊆ T := comp_sub hCc htC ht hnb
  have hTX : ∀ x ∈ T, x ∉ X := fun x hx h => disjoint_left.1 hd hx h
  have hsplit : T = C ∪ (T \ C) := (union_sdiff_of_subset hCT).symm
  have hQ2 : Q G k (fun L => IsComponentOf G X (L : Set V) ∧ L ⊆ T) (T \ C) := by
    have h1 := ih (T \ C).card (by
      rw [← hn]; exact card_lt_card (sdiff_ssubset hCT ⟨t, htC⟩)) (T \ C) rfl
      (disjoint_of_subset_left sdiff_subset hd) (by
        intro x hx
        rw [mem_nb] at hx
        obtain ⟨hxR, s, hs, hsx⟩ := hx
        rw [mem_sdiff] at hs
        by_cases hxC : x ∈ C
        · exact absurd (comp_closed hCc hxC (hTX s hs.1) hsx.symm) hs.2
        · have hxT : x ∉ T := fun h => hxR (mem_sdiff.2 ⟨h, hxC⟩)
          exact hnb (mem_nb.2 ⟨hxT, s, hs.1, hsx⟩))
    exact h1.mono (fun L _ hL => ⟨hL.1, hL.2.trans sdiff_subset⟩)
  have key : Q G k (fun L => IsComponentOf G X (L : Set V) ∧ L ⊆ T) (C ∪ (T \ C)) := by
    refine Q.split (Q.leaf ⟨X, hX, hCc⟩ ⟨hCc, hCT⟩) hQ2 disjoint_sdiff ?_ ?_
    · intro x hx y hy hxy
      rw [mem_sdiff] at hy
      exact hy.2 (comp_closed hCc hx (hTX y hy.1) hxy)
    · rw [← hsplit]; exact lt_of_le_of_lt (card_le_card hnb) hX
  rwa [← hsplit] at key

lemma star {X : Finset V} (hX : X.card < k) (R : Finset V)
    (hR : nb G R ⊆ X) : Q G k (fun L => IsComponentOf G X (L : Set V) ∧ L ⊆ R) R := by
  refine placeSet hX _ R rfl hR ?_
  have := decomp (G := G) hX (R \ X).card (R \ X) rfl sdiff_disjoint (nb_sdiff_sub hR)
  exact this.mono (fun L _ hL => ⟨hL.1, hL.2.trans sdiff_subset⟩)

lemma disj_nb (T : Finset V) : Disjoint T (nb G T) :=
  disjoint_left.2 (fun _ hx hn => (mem_nb.1 hn).1 hx)

lemma nb_inter_closed {R D : Finset V}
    (hcl : ∀ x ∈ R, x ∈ D → ∀ y ∈ R, y ∉ D → ¬ G.Adj x y) : nb G (R ∩ D) ⊆ nb G R := by
  intro x hx
  rw [mem_nb] at hx
  obtain ⟨hxRD, s, hs, hsx⟩ := hx
  rw [mem_inter] at hs
  by_cases hxR : x ∈ R
  · have hxD : x ∉ D := fun h => hxRD (mem_inter.2 ⟨hxR, h⟩)
    exact absurd hsx (hcl s hs.1 hs.2 x hxR hxD)
  · exact mem_nb.2 ⟨hxR, s, hs.1, hsx⟩

lemma decomp_self {T : Finset V} (hT : (nb G T).card < k) :
    Q G k (fun L => IsComponentOf G (nb G T) (L : Set V) ∧ L ⊆ T) T :=
  decomp hT T.card T rfl (disj_nb T) subset_rfl

lemma restrict {P : Finset V → Prop} {R : Finset V} (h : Q G k P R) :
    ∀ D : Finset V, (∀ x ∈ R, x ∈ D → ∀ y ∈ R, y ∉ D → ¬ G.Adj x y) →
      Q G k (fun L => ∃ L0, Flap G k L0 ∧ P L0 ∧ L ⊆ L0) (R ∩ D) := by
  induction h with
  | empty => intro D _; rw [empty_inter]; exact Q.empty
  | @leaf L hf hp =>
    intro D hcl
    have hc : (nb G (L ∩ D)).card < k :=
      lt_of_le_of_lt (card_le_card (nb_inter_closed hcl)) (flap_nb hf)
    exact (decomp_self hc).mono (fun L' _ hL' => ⟨L, hf, hp, hL'.2.trans inter_subset_left⟩)
  | @split R1 R2 _ _ hd ha hc ih1 ih2 =>
    intro D hcl
    rw [union_inter_distrib_right]
    refine Q.split (ih1 D ?_) (ih2 D ?_) ?_ ?_ ?_
    · intro x hx hxD y hy hyD
      exact hcl x (mem_union_left _ hx) hxD y (mem_union_left _ hy) hyD
    · intro x hx hxD y hy hyD
      exact hcl x (mem_union_right _ hx) hxD y (mem_union_right _ hy) hyD
    · exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left hd)
    · intro x hx y hy
      exact ha x (mem_inter.1 hx).1 y (mem_inter.1 hy).1
    · rw [← union_inter_distrib_right]
      exact lt_of_le_of_lt (card_le_card (nb_inter_closed hcl)) hc
  | @place R v hv hc _ ih =>
    intro D hcl
    have hcl' : ∀ x ∈ R.erase v, x ∈ D → ∀ y ∈ R.erase v, y ∉ D → ¬ G.Adj x y :=
      fun x hx hxD y hy hyD => hcl x (mem_of_mem_erase hx) hxD y (mem_of_mem_erase hy) hyD
    by_cases hvD : v ∈ D
    · refine Q.place (mem_inter.2 ⟨hv, hvD⟩) ?_ ?_
      · exact lt_of_le_of_lt (Nat.add_le_add_right (card_le_card (nb_inter_closed hcl)) 1) hc
      · have : (R ∩ D).erase v = R.erase v ∩ D := by
          ext x; simp only [mem_erase, mem_inter]; tauto
        rw [this]; exact ih D hcl'
    · have : R.erase v ∩ D = R ∩ D := by
        ext x; simp only [mem_erase, mem_inter]
        constructor
        · exact fun h => ⟨h.1.2, h.2⟩
        · exact fun h => ⟨⟨fun e => hvD (e ▸ h.2), h.1⟩, h.2⟩
      rw [← this]; exact ih D hcl'

lemma card_cl (S : Finset V) : (cl G S).card = S.card + (nb G S).card := by
  unfold cl; exact card_union_eq_card_add_card.2 (disj_nb S)

lemma cl_union (T U : Finset V) : cl G (T ∪ U) = cl G T ∪ cl G U := by
  ext x; simp only [mem_union, mem_cl]
  constructor
  · rintro ((h | h) | ⟨s, hs, hsx⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · rcases hs with hs | hs
      · exact Or.inl (Or.inr ⟨s, hs, hsx⟩)
      · exact Or.inr (Or.inr ⟨s, hs, hsx⟩)
  · rintro ((h | ⟨s, hs, hsx⟩) | (h | ⟨s, hs, hsx⟩))
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨s, Or.inl hs, hsx⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨s, Or.inr hs, hsx⟩

lemma cl_mono {S S' : Finset V} (h : S ⊆ S') : cl G S ⊆ cl G S' := by
  intro x hx; rw [mem_cl] at hx ⊢
  rcases hx with hx | ⟨s, hs, hsx⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨s, h hs, hsx⟩

lemma submod (T U : Finset V) :
    (nb G (T ∩ U)).card + (nb G (T ∪ U)).card ≤ (nb G T).card + (nb G U).card := by
  have h1 := card_cl (G := G) (T ∩ U)
  have h2 := card_cl (G := G) (T ∪ U)
  have h3 := card_cl (G := G) T
  have h4 := card_cl (G := G) U
  have h5 := card_union_add_card_inter T U
  have h6 := card_union_add_card_inter (cl G T) (cl G U)
  have h7 : (cl G (T ∩ U)).card ≤ (cl G T ∩ cl G U).card :=
    card_le_card (subset_inter (cl_mono inter_subset_left) (cl_mono inter_subset_right))
  rw [cl_union] at h2
  omega

lemma proj_ineq {A B U : Finset V} (hA : A ⊆ U)
    (hmin : ∀ U', A ⊆ U' → Disjoint (cl G U') B → (nb G U).card ≤ (nb G U').card)
    (hU : Disjoint (cl G U) B) {T : Finset V} (hT : Disjoint (cl G T) B) :
    (nb G (T ∩ U)).card ≤ (nb G T).card := by
  have h1 := submod (G := G) T U
  have h2 := hmin (T ∪ U) (hA.trans subset_union_right) (by
    rw [cl_union]; exact disjoint_union_left.2 ⟨hT, hU⟩)
  omega

lemma project {A B U : Finset V} (hA : A ⊆ U)
    (hmin : ∀ U', A ⊆ U' → Disjoint (cl G U') B → (nb G U).card ≤ (nb G U').card)
    (hU : Disjoint (cl G U) B) {P : Finset V → Prop} {T : Finset V} (h : Q G k P T) :
    Disjoint (cl G T) B → Q G k (fun L => ∃ L0, Flap G k L0 ∧ P L0 ∧ L ⊆ L0) (T ∩ U) := by
  induction h with
  | empty => intro _; rw [empty_inter]; exact Q.empty
  | @leaf L hf hp =>
    intro hT
    have hc : (nb G (L ∩ U)).card < k :=
      lt_of_le_of_lt (proj_ineq hA hmin hU hT) (flap_nb hf)
    exact (decomp_self hc).mono (fun L' _ hL' => ⟨L, hf, hp, hL'.2.trans inter_subset_left⟩)
  | @split R1 R2 _ _ hd ha hc ih1 ih2 =>
    intro hT
    rw [union_inter_distrib_right]
    refine Q.split (ih1 (disjoint_of_subset_left (cl_mono subset_union_left) hT))
      (ih2 (disjoint_of_subset_left (cl_mono subset_union_right) hT)) ?_ ?_ ?_
    · exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left hd)
    · intro x hx y hy
      exact ha x (mem_inter.1 hx).1 y (mem_inter.1 hy).1
    · rw [← union_inter_distrib_right]
      exact lt_of_le_of_lt (proj_ineq hA hmin hU hT) hc
  | @place R v hv hc _ ih =>
    intro hT
    have hT' := disjoint_of_subset_left (cl_mono (erase_subset v R)) hT
    by_cases hvD : v ∈ U
    · refine Q.place (mem_inter.2 ⟨hv, hvD⟩) ?_ ?_
      · exact lt_of_le_of_lt (Nat.add_le_add_right (proj_ineq hA hmin hU hT) 1) hc
      · have : (R ∩ U).erase v = R.erase v ∩ U := by
          ext x; simp only [mem_erase, mem_inter]; tauto
        rw [this]; exact ih hT'
    · have : R.erase v ∩ U = R ∩ U := by
        ext x; simp only [mem_erase, mem_inter]
        constructor
        · exact fun h => ⟨h.1.2, h.2⟩
        · exact fun h => ⟨⟨fun e => hvD (e ▸ h.2), h.1⟩, h.2⟩
      rw [← this]; exact ih hT'


lemma nb_union_sub (A B : Finset V) : nb G (A ∪ B) ⊆ nb G A ∪ nb G B := by
  intro x hx
  rw [mem_nb] at hx
  obtain ⟨hxAB, s, hs, hsx⟩ := hx
  rw [mem_union] at hxAB hs ⊢
  push_neg at hxAB
  rcases hs with hs | hs
  · exact Or.inl (mem_nb.2 ⟨hxAB.1, s, hs, hsx⟩)
  · exact Or.inr (mem_nb.2 ⟨hxAB.2, s, hs, hsx⟩)

lemma nb_compl (Z : Finset V) : nb G (univ \ cl G Z) ⊆ nb G Z := by
  intro x hx
  rw [mem_nb] at hx
  obtain ⟨hxR, s, hs, hsx⟩ := hx
  simp only [mem_sdiff, mem_univ, true_and, not_not] at hxR hs
  rw [mem_cl] at hs
  push_neg at hs
  rw [cl, mem_union] at hxR
  rcases hxR with h | h
  · exact absurd hsx.symm (hs.2 x h)
  · exact h

lemma nb_split_left {R1 R2 : Finset V} (ha : ∀ x ∈ R1, ∀ y ∈ R2, ¬ G.Adj x y) :
    nb G R1 ⊆ nb G (R1 ∪ R2) := by
  intro x hx
  rw [mem_nb] at hx ⊢
  obtain ⟨hx1, s, hs, hsx⟩ := hx
  refine ⟨fun h => ?_, s, mem_union_left _ hs, hsx⟩
  rcases mem_union.1 h with h | h
  · exact hx1 h
  · exact ha s hs x h hsx

lemma nb_split_right {R1 R2 : Finset V} (ha : ∀ x ∈ R1, ∀ y ∈ R2, ¬ G.Adj x y) :
    nb G R2 ⊆ nb G (R1 ∪ R2) := by
  rw [union_comm]
  exact nb_split_left (fun x hx y hy h => ha y hy x hx h.symm)

lemma cl_compl_disj (Z : Finset V) : Disjoint (cl G (univ \ cl G Z)) Z := by
  rw [disjoint_left]
  intro x hx hxZ
  rw [cl, mem_union] at hx
  rcases hx with h | h
  · simp only [mem_sdiff, mem_univ, true_and] at h
    exact h (mem_union_left _ hxZ)
  · exact disjoint_left.1 (disj_nb Z) hxZ (nb_compl Z h)

lemma nb_empty' : nb G (∅ : Finset V) = ∅ := by
  ext x; simp [mem_nb]

lemma nb_univ' : nb G (univ : Finset V) = ∅ := by
  ext x; simp [mem_nb]

lemma Q.sub {P : Finset V → Prop} {R : Finset V} (h : Q G k P R) :
    Q G k (fun L => P L ∧ L ⊆ R) R := by
  induction h with
  | empty => exact Q.empty
  | leaf hf hp => exact Q.leaf hf ⟨hp, subset_rfl⟩
  | split _ _ hd ha hc ih1 ih2 =>
    exact Q.split (ih1.mono (fun L _ h => ⟨h.1, h.2.trans subset_union_left⟩))
      (ih2.mono (fun L _ h => ⟨h.1, h.2.trans subset_union_right⟩)) hd ha hc
  | place hv hc _ ih =>
    exact Q.place hv hc (ih.mono (fun L _ h => ⟨h.1, h.2.trans (erase_subset _ _)⟩))

lemma split_aux {P : Finset V → Prop} {R1 R2 : Finset V} (h2 : Q G k P R2)
    (hd : Disjoint R1 R2) (ha : ∀ x ∈ R1, ∀ y ∈ R2, ¬ G.Adj x y)
    (hc : (nb G (R1 ∪ R2)).card < k) (hQ : Q G k P (univ \ cl G (R1 ∪ R2))) :
    Q G k P (univ \ cl G R1) := by
  refine placeSet hc _ _ rfl ((nb_compl R1).trans (nb_split_left ha)) ?_
  have e : (univ \ cl G R1) \ nb G (R1 ∪ R2) = (univ \ cl G (R1 ∪ R2)) ∪ R2 := by
    ext x
    have f1 : x ∈ nb G R1 → x ∈ nb G (R1 ∪ R2) := fun h => nb_split_left ha h
    have f2 : x ∈ R2 → x ∉ R1 := fun h h' => disjoint_left.1 hd h' h
    have f3 : x ∈ R2 → x ∉ nb G R1 := fun h h' => by
      obtain ⟨_, s, hs, hsx⟩ := mem_nb.1 h'
      exact ha s hs x h hsx
    have f4 : x ∈ R2 → x ∉ nb G (R1 ∪ R2) := fun h h' =>
      (mem_nb.1 h').1 (mem_union_right _ h)
    simp only [mem_sdiff, mem_univ, true_and, mem_union, cl]
    tauto
  rw [e]
  refine Q.split hQ h2 ?_ ?_ ?_
  · rw [disjoint_left]; intro x hx hx2
    simp only [mem_sdiff, mem_univ, true_and] at hx
    exact hx (mem_union_left _ (mem_union_right _ hx2))
  · intro x hx y hy hxy
    simp only [mem_sdiff, mem_univ, true_and] at hx
    exact hx (mem_union_right _ (mem_nb.2 ⟨fun h => hx (mem_union_left _ h), y,
      mem_union_right _ hy, hxy.symm⟩))
  · refine lt_of_le_of_lt (card_le_card ?_) hc
    intro x hx
    rcases mem_union.1 (nb_union_sub _ _ hx) with h | h
    · exact nb_compl _ h
    · exact nb_split_right ha h

lemma reroot {P : Finset V → Prop} {B : Finset V} {T : Finset V} (h : Q G k P T) :
    ¬ Q G k (fun L => P L ∧ L ≠ B) T → Q G k P (univ \ cl G T) → Q G k P (univ \ cl G B) := by
  induction h with
  | empty => intro hn; exact absurd Q.empty hn
  | @leaf L hf hp =>
    intro hn hQ
    by_cases hLB : L = B
    · subst hLB; exact hQ
    · exact absurd (Q.leaf hf ⟨hp, hLB⟩) hn
  | @split R1 R2 h1 h2 hd ha hc ih1 ih2 =>
    intro hn hQ
    by_cases hn1 : Q G k (fun L => P L ∧ L ≠ B) R1
    · by_cases hn2 : Q G k (fun L => P L ∧ L ≠ B) R2
      · exact absurd (Q.split hn1 hn2 hd ha hc) hn
      · apply ih2 hn2
        rw [union_comm] at hc hQ
        exact split_aux h1 hd.symm (fun x hx y hy h => ha y hy x hx h.symm) hc hQ
    · exact ih1 hn1 (split_aux h2 hd ha hc hQ)
  | @place R v hv hc h ih =>
    intro hn hQ
    have hn' : ¬ Q G k (fun L => P L ∧ L ≠ B) (R.erase v) := fun h' => hn (Q.place hv hc h')
    apply ih hn'
    have hX : (insert v (nb G R)).card < k := lt_of_le_of_lt (card_insert_le _ _) hc
    refine placeSet hX _ _ rfl ((nb_compl _).trans (nb_erase_sub R v)) ?_
    have e : (univ \ cl G (R.erase v)) \ insert v (nb G R) = univ \ cl G R := by
      ext x
      have f1 : x ∈ nb G (R.erase v) → x = v ∨ x ∈ nb G R := fun h' =>
        mem_insert.1 (nb_erase_sub R v h')
      have f2 : x = v → x ∈ R := fun e => e ▸ hv
      simp only [mem_sdiff, mem_univ, true_and, cl, mem_union, mem_insert, mem_erase]
      tauto
    rw [e]; exact hQ

lemma beta_fin {X : Finset V} {S : Set V} (h : IsComponentOf G X S) :
    ∃ C : Finset V, (C : Set V) = S ∧ IsComponentOf G X (C : Set V) := by
  classical
  exact ⟨S.toFinset, by simp, by simpa using h⟩

lemma haven2_noQ {β : Finset V → Set V} (hβ : IsHaven2 G k β) (hk : 0 < k)
    {P : Finset V → Prop} (hP : ∀ L, Flap G k L → ¬ P L) {T : Finset V} (h : Q G k P T) :
    (nb G T).card < k ∧ ¬ (β (nb G T) ⊆ (T : Set V)) := by
  induction h with
  | empty =>
    rw [nb_empty']
    refine ⟨by simpa using hk, fun hsub => ?_⟩
    obtain ⟨C, hCe, hC⟩ := beta_fin (hβ.1 (∅ : Finset V) (by simpa using hk))
    obtain ⟨c, hcC⟩ := comp_nonempty hC
    have : c ∈ β ∅ := by rw [← hCe]; exact hcC
    simpa using hsub this
  | leaf hf hp => exact absurd hp (hP _ hf)
  | @split R1 R2 _ _ hd ha hc ih1 ih2 =>
    refine ⟨hc, fun hsub => ?_⟩
    obtain ⟨C, hCe, hC⟩ := beta_fin (hβ.1 _ hc)
    obtain ⟨c, hcC⟩ := comp_nonempty hC
    have hcβ : c ∈ β (nb G (R1 ∪ R2)) := by rw [← hCe]; exact hcC
    have hcT : c ∈ R1 ∪ R2 := by exact_mod_cast hsub hcβ
    rcases mem_union.1 hcT with h1 | h1
    · have hm := hβ.2 _ _ (nb_split_left ha) hc
      obtain ⟨C1, hC1e, hC1⟩ := beta_fin (hβ.1 _ ih1.1)
      have hcC1 : c ∈ C1 := by
        have : c ∈ (C1 : Set V) := by rw [hC1e]; exact hm hcβ
        exact_mod_cast this
      have := comp_sub hC1 hcC1 h1 subset_rfl
      exact ih1.2 (by rw [← hC1e]; exact_mod_cast this)
    · have hm := hβ.2 _ _ (nb_split_right ha) hc
      obtain ⟨C1, hC1e, hC1⟩ := beta_fin (hβ.1 _ ih2.1)
      have hcC1 : c ∈ C1 := by
        have : c ∈ (C1 : Set V) := by rw [hC1e]; exact hm hcβ
        exact_mod_cast this
      have := comp_sub hC1 hcC1 h1 subset_rfl
      exact ih2.2 (by rw [← hC1e]; exact_mod_cast this)
  | @place R v hv hc _ ih =>
    refine ⟨by omega, fun hsub => ?_⟩
    have hY : (insert v (nb G R)).card < k := lt_of_le_of_lt (card_insert_le _ _) hc
    obtain ⟨C, hCe, hC⟩ := beta_fin (hβ.1 _ hY)
    obtain ⟨c, hcC⟩ := comp_nonempty hC
    have hcβ : c ∈ β (insert v (nb G R)) := by rw [← hCe]; exact hcC
    have hcR : c ∈ R := by
      have := hsub (hβ.2 _ _ (subset_insert _ _) hY hcβ)
      exact_mod_cast this
    have hcv : c ≠ v := fun e => comp_disj hC hcC (e ▸ mem_insert_self _ _)
    have hm := hβ.2 _ _ (nb_erase_sub R v) hY
    obtain ⟨C1, hC1e, hC1⟩ := beta_fin (hβ.1 _ ih.1)
    have hcC1 : c ∈ C1 := by
      have : c ∈ (C1 : Set V) := by rw [hC1e]; exact hm hcβ
      exact_mod_cast this
    have := comp_sub hC1 hcC1 (mem_erase.2 ⟨hcv, hcR⟩) subset_rfl
    exact ih.2 (by rw [← hC1e]; exact_mod_cast this)

def UC (F : Finset (Finset V)) : Prop := ∀ L ∈ F, ∀ M, L ⊆ M → M ∈ F

def Good (G : SimpleGraph V) (k : ℕ) (F : Finset (Finset V)) : Prop :=
  ¬ Q G k (fun L => L ∉ F) univ

lemma not_touch_disj {A B : Finset V} (h : ¬ Touch G (A : Set V) (B : Set V)) :
    Disjoint (cl G A) B := by
  rw [disjoint_left]
  intro x hx hxB
  rw [mem_cl] at hx
  rcases hx with hx | ⟨s, hs, hsx⟩
  · exact h ⟨x, hx, x, hxB, Or.inl rfl⟩
  · exact h ⟨s, hs, x, hxB, Or.inr hsx⟩

lemma inter_compl_eq {U B : Finset V} (hU : Disjoint (cl G U) B) :
    (univ \ cl G B) ∩ U = U := by
  ext x
  simp only [mem_inter, mem_sdiff, mem_univ, true_and, and_iff_right_iff_imp]
  intro hx hcl
  rw [mem_cl] at hcl
  rcases hcl with h | ⟨b, hb, hbx⟩
  · exact disjoint_left.1 hU (mem_union_left _ hx) h
  · have hbU : b ∉ U := fun h => disjoint_left.1 hU (mem_union_left _ h) hb
    exact disjoint_left.1 hU (mem_union_right _ (mem_nb.2 ⟨hbU, x, hx, hbx.symm⟩)) hb

lemma touch_min {F : Finset (Finset V)} (hUC : UC F) (hG : Good G k F)
    (hmin : ∀ F', UC F' → Good G k F' → F.card ≤ F'.card)
    {A B : Finset V} (hA : A ∈ F) (hAm : ∀ A' ∈ F, A' ⊆ A → A' = A)
    (hB : B ∈ F) (hBm : ∀ B' ∈ F, B' ⊆ B → B' = B) :
    Touch G (A : Set V) (B : Set V) := by
  -- decompositions from minimality
  have hD : ∀ A ∈ F, (∀ A' ∈ F, A' ⊆ A → A' = A) →
      Q G k (fun L => L ∉ F.erase A) univ ∧ Flap G k A := by
    intro A hA hAm
    have hUC' : UC (F.erase A) := by
      intro L hL M hLM
      have hL' := mem_of_mem_erase hL
      refine mem_erase.2 ⟨fun e => ?_, hUC L hL' M hLM⟩
      subst e
      exact (mem_erase.1 hL).1 (hAm L hL' hLM)
    have hQ : Q G k (fun L => L ∉ F.erase A) univ := by
      by_contra hc
      have := hmin _ hUC' hc
      rw [card_erase_of_mem hA] at this
      have : 0 < F.card := card_pos.2 ⟨A, hA⟩
      omega
    refine ⟨hQ, ?_⟩
    by_contra hf
    exact hG (hQ.mono (fun L hL hLn hLF => hLn (mem_erase.2 ⟨fun e => hf (e ▸ hL), hLF⟩)))
  obtain ⟨hQA, hfA⟩ := hD A hA hAm
  obtain ⟨hQB, hfB⟩ := hD B hB hBm
  by_contra hT
  have hAB := not_touch_disj hT
  -- non-free decompositions
  have hnf : ∀ A ∈ F, ¬ Q G k (fun L => L ∉ F.erase A ∧ L ≠ A) univ := by
    intro A _ h
    exact hG (h.mono (fun L _ hL hLF => hL.1 (mem_erase.2 ⟨hL.2, hLF⟩)))
  have hRA := reroot hQA (hnf A hA) (by simpa [cl, nb_univ'] using (Q.empty : Q G k _ ∅))
  have hRB := reroot hQB (hnf B hB) (by simpa [cl, nb_univ'] using (Q.empty : Q G k _ ∅))
  -- minimal separator
  classical
  obtain ⟨U, hUs, hUmin⟩ := exists_min_image
    (univ.filter (fun U : Finset V => A ⊆ U ∧ Disjoint (cl G U) B)) (fun U => (nb G U).card)
    ⟨A, mem_filter.2 ⟨mem_univ _, subset_rfl, hAB⟩⟩
  obtain ⟨-, hAU, hUB⟩ := mem_filter.1 hUs
  have hmU : ∀ U', A ⊆ U' → Disjoint (cl G U') B → (nb G U).card ≤ (nb G U').card :=
    fun U' h1 h2 => hUmin U' (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
  have hS : (nb G U).card < k := lt_of_le_of_lt (hmU A subset_rfl hAB) (flap_nb hfA)
  set W := univ \ cl G U with hW
  have hBW : B ⊆ W := by
    intro x hx
    simp only [hW, mem_sdiff, mem_univ, true_and]
    exact fun h => disjoint_left.1 hUB h hx
  have hWA : Disjoint (cl G W) A := by
    refine disjoint_of_subset_right hAU ?_
    exact cl_compl_disj U
  have hmW : ∀ U', B ⊆ U' → Disjoint (cl G U') A → (nb G W).card ≤ (nb G U').card := by
    intro U' h1 h2
    have h3 : A ⊆ univ \ cl G U' := by
      intro x hx
      simp only [mem_sdiff, mem_univ, true_and]
      exact fun h => disjoint_left.1 h2 h hx
    have h4 : Disjoint (cl G (univ \ cl G U')) B :=
      disjoint_of_subset_right h1 (cl_compl_disj U')
    have := hmU _ h3 h4
    have h5 := card_le_card (nb_compl (G := G) U')
    have h6 : (nb G W).card ≤ (nb G U).card := card_le_card (nb_compl (G := G) U)
    omega
  -- project
  have hPU := (project hAU hmU hUB hRB (cl_compl_disj B)).sub
  rw [inter_compl_eq hUB] at hPU
  have hWA' : Disjoint (cl G W) A := hWA
  have hPW := (project hBW hmW hWA' hRA (cl_compl_disj A)).sub
  rw [inter_compl_eq hWA'] at hPW
  have hQU : Q G k (fun L => L ∉ F) U := hPU.mono (by
    rintro L hfL ⟨⟨L0, _, hL0, hLL0⟩, hLU⟩ hLF
    by_cases e : L0 = B
    · subst e
      obtain ⟨x, hx⟩ := flap_nonempty hfL
      exact disjoint_left.1 hUB (mem_union_left _ (hLU hx)) (hLL0 hx)
    · exact hL0 (mem_erase.2 ⟨e, hUC L hLF L0 hLL0⟩))
  have hQW : Q G k (fun L => L ∉ F) W := hPW.mono (by
    rintro L hfL ⟨⟨L0, _, hL0, hLL0⟩, hLW⟩ hLF
    by_cases e : L0 = A
    · subst e
      obtain ⟨x, hx⟩ := flap_nonempty hfL
      exact disjoint_left.1 hWA' (mem_union_left _ (hLW hx)) (hLL0 hx)
    · exact hL0 (mem_erase.2 ⟨e, hUC L hLF L0 hLL0⟩))
  apply hG
  refine placeSet hS _ univ rfl (by rw [nb_univ']; exact empty_subset _) ?_
  have e : univ \ nb G U = U ∪ W := by
    ext x
    have f : x ∈ U → x ∉ nb G U := fun h h' => (mem_nb.1 h').1 h
    simp only [hW, mem_sdiff, mem_univ, true_and, mem_union, cl]
    tauto
  rw [e]
  refine Q.split hQU hQW ?_ ?_ ?_
  · rw [disjoint_left]; intro x hx hxW
    simp only [hW, mem_sdiff, mem_univ, true_and] at hxW
    exact hxW (mem_union_left _ hx)
  · intro x hx y hy hxy
    simp only [hW, mem_sdiff, mem_univ, true_and] at hy
    exact hy (mem_union_right _ (mem_nb.2 ⟨fun h => hy (mem_union_left _ h), x, hx, hxy⟩))
  · refine lt_of_le_of_lt (card_le_card ?_) hS
    intro x hx
    rcases mem_union.1 (nb_union_sub _ _ hx) with h | h
    · exact h
    · exact nb_compl _ h

end OMA.S_mo_501609

theorem OMA.solution : type_of% @OMA.S_mo_501609.main := by
  intro V _ _ G k ⟨β, hβ⟩
  open OMA.S_mo_501609 in
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact ⟨fun _ => ∅, fun X h => absurd h (Nat.not_lt_zero _),
      fun X Y h => absurd h (Nat.not_lt_zero _)⟩
  have hG0 : Good G k (Finset.univ : Finset (Finset V)) := fun h =>
    (haven2_noQ hβ hk (P := fun L => L ∉ (Finset.univ : Finset (Finset V)))
      (fun L _ h => h (Finset.mem_univ _)) h).2 (by simp)
  obtain ⟨F, hFs, hFmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun F : Finset (Finset V) => UC F ∧ Good G k F)) Finset.card
    ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun _ _ _ _ => Finset.mem_univ _, hG0⟩⟩
  obtain ⟨-, hUC, hG⟩ := Finset.mem_filter.1 hFs
  have hmin : ∀ F', UC F' → Good G k F' → F.card ≤ F'.card :=
    fun F' h1 h2 => hFmin F' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)
  have hex : ∀ X : Finset V, X.card < k → ∃ L, L ∈ F ∧ IsComponentOf G X (L : Set V) := by
    intro X hX
    by_contra hc
    push_neg at hc
    apply hG
    exact (star hX Finset.univ (by rw [nb_univ']; exact Finset.empty_subset _)).mono
      (fun L _ hL hLF => hc L hLF hL.1)
  have hmel : ∀ C ∈ F, ∃ A ∈ F, A ⊆ C ∧ ∀ A' ∈ F, A' ⊆ A → A' = A := by
    intro C hC
    obtain ⟨A, hAs, hAmin⟩ := Finset.exists_min_image (F.filter (· ⊆ C)) Finset.card
      ⟨C, Finset.mem_filter.2 ⟨hC, subset_rfl⟩⟩
    obtain ⟨hA, hAC⟩ := Finset.mem_filter.1 hAs
    refine ⟨A, hA, hAC, fun A' hA' hA'A => ?_⟩
    exact Finset.eq_of_subset_of_card_le hA'A
      (hAmin A' (Finset.mem_filter.2 ⟨hA', hA'A.trans hAC⟩))
  choose f hf using hex
  refine ⟨fun X => if h : X.card < k then (f X h : Set V) else ∅, ?_, ?_⟩
  · intro X h
    simp only [dif_pos h]
    exact (hf X h).2
  · intro X Y hX hY
    simp only [dif_pos hX, dif_pos hY]
    obtain ⟨A, hA, hAC, hAm⟩ := hmel _ (hf X hX).1
    obtain ⟨B, hB, hBC, hBm⟩ := hmel _ (hf Y hY).1
    obtain ⟨a, ha, b, hb, hab⟩ := touch_min hUC hG hmin hA hAm hB hBm
    exact ⟨a, Finset.mem_coe.2 (hAC ha), b, Finset.mem_coe.2 (hBC hb), hab⟩
