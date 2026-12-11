import OMAReductions.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1
import Mathlib

namespace OMA.P_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H1

open OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes
open SimpleGraph

/-! ### Pair lists and fixed-point-free involutions -/

private def pairVerts {α : Type*} (L : List (α × α)) : List α :=
  L.flatMap (fun p => [p.1, p.2])

@[simp]
private lemma pairVerts_nil {α : Type*} : pairVerts ([] : List (α × α)) = [] := rfl

@[simp]
private lemma pairVerts_cons {α : Type*} (p : α × α) (L : List (α × α)) :
    pairVerts (p :: L) = p.1 :: p.2 :: pairVerts L := rfl

private lemma pairVerts_append {α : Type*} (L₁ L₂ : List (α × α)) :
    pairVerts (L₁ ++ L₂) = pairVerts L₁ ++ pairVerts L₂ := by
  unfold pairVerts
  exact List.flatMap_append

private lemma disjoint_of_nodup_append {α : Type*} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Nodup) : List.Disjoint l₁ l₂ := by
  intro x hx1 hx2
  exact (List.nodup_append.mp h).2.2 x hx1 x hx2 rfl

private lemma pairVerts_sublist {α : Type*} {l₁ l₂ : List (α × α)}
    (h : List.Sublist l₁ l₂) : List.Sublist (pairVerts l₁) (pairVerts l₂) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons _ _ ih =>
      simp only [pairVerts_cons]
      exact List.Sublist.cons _ (List.Sublist.cons _ ih)
  | cons_cons _ _ ih =>
      simp only [pairVerts_cons]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ ih)

private lemma eq_of_flatMap_nodup {α β : Type*} {L : List α} {f : α → List β}
    (hnd : (L.flatMap f).Nodup) {s₁ s₂ : α} (h1 : s₁ ∈ L) (h2 : s₂ ∈ L)
    {x : β} (hx1 : x ∈ f s₁) (hx2 : x ∈ f s₂) : s₁ = s₂ := by
  induction L with
  | nil => cases h1
  | cons _ _ ih =>
      rw [List.flatMap_cons] at hnd
      have hd := disjoint_of_nodup_append hnd
      have has_nd := (List.nodup_append.mp hnd).2.1
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact False.elim (hd hx1 (List.mem_flatMap.mpr ⟨s₂, h2', hx2⟩))
      · exact False.elim (hd hx2 (List.mem_flatMap.mpr ⟨s₁, h1', hx1⟩))
      · exact ih has_nd h1' h2'

private lemma mem_pairVerts_iff {α : Type*} {x : α} {L : List (α × α)} :
    x ∈ pairVerts L ↔ ∃ p ∈ L, x = p.1 ∨ x = p.2 := by
  induction L with
  | nil => simp
  | cons p ps ih =>
      simp only [pairVerts_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | ⟨q, hq, hxq⟩)
        · exact ⟨p, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨p, Or.inl rfl, Or.inr rfl⟩
        · exact ⟨q, Or.inr hq, hxq⟩
      · rintro ⟨q, rfl | hq, hxq⟩
        · rcases hxq with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨q, hq, hxq⟩)

private lemma map_pairVerts_fst_ne_snd {α β : Type*} {L : List α} {g₁ g₂ : α → β}
    (hnd : (pairVerts (L.map (fun s => (g₁ s, g₂ s)))).Nodup)
    {s t : α} (hs : s ∈ L) (ht : t ∈ L) : g₁ s ≠ g₂ t := by
  induction L with
  | nil => cases hs
  | cons _ _ ih =>
      simp only [List.map_cons, pairVerts_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨ha12, ha1_rest⟩, ha2_rest, has_nd⟩
      rcases List.mem_cons.mp hs with rfl | hs' <;> rcases List.mem_cons.mp ht with rfl | ht'
      · exact ha12
      · intro heq
        apply ha1_rest
        rw [heq]
        exact mem_pairVerts_iff.mpr ⟨(g₁ t, g₂ t), List.mem_map_of_mem ht', Or.inr rfl⟩
      · intro heq
        apply ha2_rest
        rw [← heq]
        exact mem_pairVerts_iff.mpr ⟨(g₁ s, g₂ s), List.mem_map_of_mem hs', Or.inl rfl⟩
      · exact ih has_nd hs' ht'

private lemma length_pairVerts {α : Type*} (L : List (α × α)) :
    (pairVerts L).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons _ ps ih =>
      simp only [pairVerts_cons, List.length_cons, ih]
      omega

private def pairList {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairList rest
  | _ => []

private lemma pairVerts_pairList {α : Type*} :
    ∀ {xs : List α}, Even xs.length → pairVerts (pairList xs) = xs
  | [], _ => rfl
  | [_], h => by
      rcases h with ⟨k, hk⟩
      simp at hk
      omega
  | a :: b :: rest, h => by
      have hrest : Even rest.length := by
        rcases h with ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        simp only [List.length_cons] at hk
        omega
      simp [pairList, pairVerts_pairList hrest]

private def swapPairs {α : Type*} [DecidableEq α] : List (α × α) → α → α
  | [], x => x
  | (a, b) :: ps, x => if x = a then b else if x = b then a else swapPairs ps x

private lemma swapPairs_not_mem {α : Type*} [DecidableEq α] :
    ∀ (ps : List (α × α)) {x : α}, x ∉ pairVerts ps → swapPairs ps x = x
  | [], _, _ => rfl
  | (a, b) :: ps, x, hx => by
      simp only [pairVerts_cons, List.mem_cons, not_or] at hx
      rcases hx with ⟨hxa, hxb, hxps⟩
      simp [swapPairs, hxa, hxb, swapPairs_not_mem ps hxps]

private lemma swapPairs_spec {α : Type*} [DecidableEq α] :
    ∀ {ps : List (α × α)}, (pairVerts ps).Nodup →
      ∀ {x : α}, x ∈ pairVerts ps →
        swapPairs ps x ∈ pairVerts ps ∧
        swapPairs ps x ≠ x ∧
        swapPairs ps (swapPairs ps x) = x ∧
        ((x, swapPairs ps x) ∈ ps ∨ (swapPairs ps x, x) ∈ ps)
  | [], _, _, hx => by simp at hx
  | (a, b) :: qs, hn, x, hx => by
      simp only [pairVerts_cons, List.nodup_cons, List.mem_cons, not_or] at hn
      rcases hn with ⟨⟨hab, ha_not⟩, hb_not, hqs_nd⟩
      have hab' : a ≠ b := hab
      simp only [pairVerts_cons, List.mem_cons] at hx
      by_cases hxa : x = a
      · subst hxa
        have h1 : swapPairs ((x, b) :: qs) x = b := by simp [swapPairs]
        have h2 : swapPairs ((x, b) :: qs) b = x := by simp [swapPairs, hab'.symm]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [h1]; simp
        · rw [h1]; exact hab'.symm
        · rw [h1, h2]
        · rw [h1]; exact Or.inl (List.mem_cons_self ..)
      · by_cases hxb : x = b
        · subst hxb
          have h1 : swapPairs ((a, x) :: qs) x = a := by simp [swapPairs, hxa]
          have h2 : swapPairs ((a, x) :: qs) a = x := by simp [swapPairs]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [h1]; simp
          · rw [h1]; exact hab'
          · rw [h1, h2]
          · rw [h1]; exact Or.inr (List.mem_cons_self ..)
        · have hx_qs : x ∈ pairVerts qs := by
            rcases hx with rfl | rfl | h
            · exact False.elim (hxa rfl)
            · exact False.elim (hxb rfl)
            · exact h
          obtain ⟨hy_mem, hy_ne, hy_inv, hy_pair⟩ := swapPairs_spec hqs_nd hx_qs
          have hya : swapPairs qs x ≠ a := fun h => ha_not (h ▸ hy_mem)
          have hyb : swapPairs qs x ≠ b := fun h => hb_not (h ▸ hy_mem)
          have h1 : swapPairs ((a, b) :: qs) x = swapPairs qs x := by
            simp [swapPairs, hxa, hxb]
          have h2 : swapPairs ((a, b) :: qs) (swapPairs qs x) = swapPairs qs (swapPairs qs x) := by
            simp [swapPairs, hya, hyb]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [h1]; simp [hy_mem]
          · rw [h1]; exact hy_ne
          · rw [h1, h2, hy_inv]
          · rw [h1]
            rcases hy_pair with hp | hp
            · exact Or.inl (List.mem_cons_of_mem _ hp)
            · exact Or.inr (List.mem_cons_of_mem _ hp)

private lemma even_card_of_fpf {α : Type*} [DecidableEq α] (S : Finset α) (g : α → α)
    (hmem : ∀ x ∈ S, g x ∈ S) (hinv : ∀ x ∈ S, g (g x) = x) (hne : ∀ x ∈ S, g x ≠ x) :
    Even S.card := by
  have aux : ∀ n : ℕ, ∀ T : Finset α, T.card = n →
      (∀ x ∈ T, g x ∈ T) → (∀ x ∈ T, g (g x) = x) → (∀ x ∈ T, g x ≠ x) → Even T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hT hTm hTi hTn
      by_cases hemp : T = ∅
      · subst hemp; simp
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let y := g x
        have hy : y ∈ T := hTm x hx
        have hyx : y ≠ x := hTn x hx
        have hgy : g y = x := hTi x hx
        let T' := (T.erase y).erase x
        have hx_ey : x ∈ T.erase y := Finset.mem_erase.mpr ⟨hyx.symm, hx⟩
        have hcard : T'.card + 2 = n := by
          have c1 : (T.erase y).card + 1 = T.card := Finset.card_erase_add_one hy
          have c2 : T'.card + 1 = (T.erase y).card := Finset.card_erase_add_one hx_ey
          omega
        have hT'm : ∀ z ∈ T', g z ∈ T' := by
          intro z hz
          have hz1 := Finset.mem_erase.mp hz
          have hz2 := Finset.mem_erase.mp hz1.2
          have hgz_T : g z ∈ T := hTm z hz2.2
          have hgz_x : g z ≠ x := by
            intro h
            have : z = y := by rw [← hTi z hz2.2, h]
            exact hz2.1 this
          have hgz_y : g z ≠ y := by
            intro h
            have : z = x := by rw [← hTi z hz2.2, h, hgy]
            exact hz1.1 this
          exact Finset.mem_erase.mpr ⟨hgz_x, Finset.mem_erase.mpr ⟨hgz_y, hgz_T⟩⟩
        have hsub : T' ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hev := ih T'.card (by omega) T' rfl hT'm
          (fun z hz => hTi z (hsub hz)) (fun z hz => hTn z (hsub hz))
        rcases hev with ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        omega
  exact aux S.card S rfl hmem hinv hne

/-! ### Alternating Fink cycles and chain links -/

private def ChainLinks {V : Type*} (G : SimpleGraph V) : V → List (V × V) → V → Prop
  | u, [], v => G.Adj u v
  | u, q :: qs, v => G.Adj u q.1 ∧ ChainLinks G q.2 qs v

private lemma chainLinks_append {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (m₁ : List (V × V)) (p : V × V) (m₂ : List (V × V)) (v : V),
      ChainLinks G u (m₁ ++ p :: m₂) v ↔ ChainLinks G u m₁ p.1 ∧ ChainLinks G p.2 m₂ v
  | u, [], p, m₂, v => Iff.rfl
  | u, q :: qs, p, m₂, v => by
      simp only [List.cons_append, ChainLinks, chainLinks_append q.2 qs p m₂ v, and_assoc]

private lemma chainLinks_reverse {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (m : List (V × V)) (v : V),
      ChainLinks G u ((m.map Prod.swap).reverse) v ↔ ChainLinks G v m u
  | u, [], v => G.adj_comm u v
  | u, (q₁, q₂) :: qs, v => by
      simp only [List.map_cons, List.reverse_cons, Prod.swap_prod_mk]
      rw [chainLinks_append u ((qs.map Prod.swap).reverse) (q₂, q₁) [] v]
      simp only [ChainLinks, chainLinks_reverse u qs q₂, G.adj_comm q₁ v, and_comm]

private lemma chainLinks_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : V → W) (hφ : ∀ x y, G.Adj x y → H.Adj (φ x) (φ y)) :
    ∀ (u : V) (m : List (V × V)) (v : V),
      ChainLinks G u m v → ChainLinks H (φ u) (m.map (Prod.map φ φ)) (φ v)
  | u, [], v, h => hφ u v h
  | u, q :: qs, v, ⟨h1, h2⟩ => ⟨hφ u q.1 h1, chainLinks_map φ hφ q.2 qs v h2⟩

private def CycleLinks {V : Type*} (G : SimpleGraph V) : List (V × V) → Prop
  | [] => False
  | p :: ps => ChainLinks G p.2 ps p.1

private structure IsFinkCycle {V : Type*} (G : SimpleGraph V) (f : V → V)
    (L : List (V × V)) : Prop where
  nonempty : L ≠ []
  f_eq : ∀ p ∈ L, f p.1 = p.2
  nodup : (pairVerts L).Nodup
  complete : ∀ x : V, x ∈ pairVerts L
  links : CycleLinks G L

private lemma isFinkCycle_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W) (he : ∀ x y, G.Adj x y → H.Adj (e x) (e y))
    {f : V → V} {L : List (V × V)} (hL : IsFinkCycle G f L) :
    IsFinkCycle H (e ∘ f ∘ e.symm) (L.map (Prod.map e e)) := by
  have hpv : pairVerts (L.map (Prod.map e e)) = (pairVerts L).map e := by
    clear hL
    induction L with
    | nil => rfl
    | cons p ps ih => simp [pairVerts_cons, ih]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hL.nonempty (List.map_eq_nil_iff.mp h)
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    simp [hL.f_eq p hp]
  · rw [hpv]
    exact hL.nodup.map e.injective
  · intro y
    rw [hpv, List.mem_map]
    exact ⟨e.symm y, hL.complete (e.symm y), e.apply_symm_apply y⟩
  · rcases L with _ | ⟨p, ps⟩
    · exact False.elim (hL.nonempty rfl)
    · exact chainLinks_map e he p.2 ps p.1 hL.links

private lemma nodup_append_comm {α : Type*} {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) :
    (l₂ ++ l₁).Nodup :=
  List.Perm.nodup List.perm_append_comm h

private lemma isFinkCycle_rotate {V : Type*} {G : SimpleGraph V} {f : V → V}
    {A B : List (V × V)} {p₀ : V × V} (hL : IsFinkCycle G f (A ++ p₀ :: B)) :
    IsFinkCycle G f (p₀ :: (B ++ A)) := by
  have hpv : List.Perm (pairVerts (A ++ p₀ :: B)) (pairVerts (p₀ :: (B ++ A))) := by
    change List.Perm (pairVerts (A ++ (p₀ :: B))) (pairVerts ((p₀ :: B) ++ A))
    rw [pairVerts_append, pairVerts_append]
    exact List.perm_append_comm
  refine ⟨List.cons_ne_nil _ _, ?_, hpv.nodup_iff.mp hL.nodup,
    fun x => hpv.mem_iff.mp (hL.complete x), ?_⟩
  · intro q hq
    apply hL.f_eq q
    simp only [List.mem_cons, List.mem_append] at hq ⊢
    tauto
  · rcases A with _ | ⟨a, as⟩
    · simpa using hL.links
    · have hl : ChainLinks G a.2 (as ++ p₀ :: B) a.1 := hL.links
      rw [chainLinks_append] at hl
      change ChainLinks G p₀.2 (B ++ a :: as) p₀.1
      rw [chainLinks_append]
      exact ⟨hl.2, hl.1⟩

/-! ### Splitting a cycle along crossing pairs -/

private structure Seg (V : Type*) where
  start : V
  mids : List (V × V)
  stop : V

private def segVerts {V : Type*} (S : Seg V) : List V :=
  S.start :: (pairVerts S.mids ++ [S.stop])

private def Seg.rev {V : Type*} (S : Seg V) : Seg V :=
  ⟨S.stop, (S.mids.map Prod.swap).reverse, S.start⟩

private lemma pairVerts_map_swap_reverse {α : Type*} (m : List (α × α)) :
    pairVerts ((m.map Prod.swap).reverse) = (pairVerts m).reverse := by
  induction m with
  | nil => rfl
  | cons q qs ih =>
      rcases q with ⟨q₁, q₂⟩
      simp only [List.map_cons, List.reverse_cons, Prod.swap_prod_mk, pairVerts_append,
        pairVerts_cons, pairVerts_nil, ih]
      simp [List.append_assoc]

private lemma segVerts_rev {V : Type*} (S : Seg V) :
    segVerts S.rev = (segVerts S).reverse := by
  unfold segVerts Seg.rev
  simp [pairVerts_map_swap_reverse]

private def buildSegs {V : Type*} (Cross : V → Bool) :
    V → List (V × V) → List (V × V) → V → List (Seg V)
  | cur, acc, [], final => [⟨cur, acc.reverse, final⟩]
  | cur, acc, q :: qs, final =>
      if Cross q.1 then
        ⟨cur, acc.reverse, q.1⟩ :: buildSegs Cross q.2 [] qs final
      else
        buildSegs Cross cur (q :: acc) qs final

private lemma buildSegs_flatMap_segVerts {V : Type*} (Cross : V → Bool) :
    ∀ (rem : List (V × V)) (cur : V) (acc : List (V × V)) (final : V),
      (buildSegs Cross cur acc rem final).flatMap segVerts =
        cur :: (pairVerts acc.reverse ++ pairVerts rem ++ [final])
  | [], cur, acc, final => by
      simp [buildSegs, segVerts]
  | q :: qs, cur, acc, final => by
      simp only [buildSegs]
      split_ifs with hq
      · simp only [List.flatMap_cons, segVerts, buildSegs_flatMap_segVerts Cross qs q.2 [] final,
          List.reverse_nil, pairVerts_nil, List.nil_append, pairVerts_cons]
        simp [List.append_assoc]
      · rw [buildSegs_flatMap_segVerts Cross qs cur (q :: acc) final]
        simp [List.reverse_cons, pairVerts_append, pairVerts_cons, List.append_assoc]

private structure SegValid {V : Type*} (G : SimpleGraph V) (Cross : V → Bool)
    (f₀ : V → V) (S : Seg V) : Prop where
  start_cross : Cross S.start = true
  stop_cross : Cross S.stop = true
  mids_stay : ∀ q ∈ S.mids, Cross q.1 = false ∧ Cross q.2 = false ∧ f₀ q.1 = q.2
  chain : ChainLinks G S.start S.mids S.stop

private lemma buildSegs_valid {V : Type*} {G : SimpleGraph V} {Cross : V → Bool} {f₀ : V → V}
    (hCinv : ∀ x, Cross (f₀ x) = Cross x) :
    ∀ (rem : List (V × V)) (cur : V) (acc : List (V × V)) (final : V),
      Cross cur = true → Cross final = true →
      (∀ q ∈ acc, Cross q.1 = false ∧ f₀ q.1 = q.2) →
      (∀ q ∈ rem, f₀ q.1 = q.2) →
      ChainLinks G cur (acc.reverse ++ rem) final →
      ∀ S ∈ buildSegs Cross cur acc rem final, SegValid G Cross f₀ S
  | [], cur, acc, final, hcur, hfin, hacc, _, hch => by
      intro S hS
      simp only [buildSegs, List.mem_singleton] at hS
      subst hS
      refine ⟨hcur, hfin, ?_, by simpa using hch⟩
      intro q hq
      have hqa := hacc q (List.mem_reverse.mp hq)
      have hc2 : Cross q.2 = false := by rw [← hqa.2, hCinv, hqa.1]
      exact ⟨hqa.1, hc2, hqa.2⟩
  | q :: qs, cur, acc, final, hcur, hfin, hacc, hrem, hch => by
      have hqf : f₀ q.1 = q.2 := hrem q (List.mem_cons_self ..)
      have hqs_f : ∀ r ∈ qs, f₀ r.1 = r.2 := fun r hr => hrem r (List.mem_cons_of_mem _ hr)
      simp only [buildSegs]
      split_ifs with hq
      · rw [chainLinks_append] at hch
        have hq2 : Cross q.2 = true := by rw [← hqf, hCinv, hq]
        intro S hS
        rcases List.mem_cons.mp hS with rfl | hS
        · refine ⟨hcur, hq, ?_, hch.1⟩
          intro r hr
          have hra := hacc r (List.mem_reverse.mp hr)
          have hc2 : Cross r.2 = false := by rw [← hra.2, hCinv, hra.1]
          exact ⟨hra.1, hc2, hra.2⟩
        · exact buildSegs_valid hCinv qs q.2 [] final hq2 hfin (by simp) hqs_f
            (by simpa using hch.2) S hS
      · have hq' : Cross q.1 = false := by
          cases h : Cross q.1
          · rfl
          · exact False.elim (hq h)
        have hacc' : ∀ r ∈ q :: acc, Cross r.1 = false ∧ f₀ r.1 = r.2 := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨hq', hqf⟩
          · exact hacc r hr
        have hch' : ChainLinks G cur ((q :: acc).reverse ++ qs) final := by
          simpa [List.reverse_cons, List.append_assoc] using hch
        exact buildSegs_valid hCinv qs cur (q :: acc) final hcur hfin hacc' hqs_f hch'

private lemma filter_cross_pairVerts_mids {V : Type*} {Cross : V → Bool} {m : List (V × V)}
    (hm : ∀ q ∈ m, Cross q.1 = false ∧ Cross q.2 = false) :
    (pairVerts m).filter (fun z => Cross z) = [] := by
  induction m with
  | nil => rfl
  | cons q qs ih =>
      have hq := hm q (List.mem_cons_self ..)
      have hqs := fun r hr => hm r (List.mem_cons_of_mem _ hr)
      simp [pairVerts_cons, hq.1, hq.2, ih hqs]

private lemma filter_cross_segVerts {V : Type*} {G : SimpleGraph V} {Cross : V → Bool}
    {f₀ : V → V} {S : Seg V} (hS : SegValid G Cross f₀ S) :
    (segVerts S).filter (fun z => Cross z) = [S.start, S.stop] := by
  unfold segVerts
  have hm : ∀ q ∈ S.mids, Cross q.1 = false ∧ Cross q.2 = false :=
    fun q hq => ⟨(hS.mids_stay q hq).1, (hS.mids_stay q hq).2.1⟩
  simp [hS.start_cross, hS.stop_cross, List.filter_append, filter_cross_pairVerts_mids hm]

/-! ### Lifting segments from `V` to `Bool × V` -/

private def liftGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Bool × V) where
  Adj u v := u.1 = v.1 ∧ G.Adj u.2 v.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => G.loopless.irrefl _ h⟩

@[simp]
private lemma liftGraph_adj {V : Type*} {G : SimpleGraph V} {u v : Bool × V} :
    (liftGraph G).Adj u v ↔ u.1 = v.1 ∧ G.Adj u.2 v.2 := Iff.rfl

private def liftSeg {V : Type*} (F : Bool × V → Bool × V) (S : Seg V) :
    List ((Bool × V) × (Bool × V)) :=
  ((true, (F (false, S.start)).2), (false, S.start)) ::
    (S.mids.map (fun q => ((false, q.1), (false, q.2))) ++
      [((false, S.stop), (true, (F (false, S.stop)).2))])

private def findExpand {V : Type*} [DecidableEq V] (F : Bool × V → Bool × V) :
    List (Seg V) → V × V → List ((Bool × V) × (Bool × V))
  | [], (w, z) => [((true, w), (true, z))]
  | S :: ss, (w, z) =>
      if (F (false, S.start)).2 = w then liftSeg F S
      else if (F (false, S.stop)).2 = w then liftSeg F S.rev
      else findExpand F ss (w, z)

private lemma pairVerts_liftSeg {V : Type*} (F : Bool × V → Bool × V) (S : Seg V) :
    pairVerts (liftSeg F S) =
      (true, (F (false, S.start)).2) ::
        ((segVerts S).map (fun x => (false, x)) ++ [(true, (F (false, S.stop)).2)]) := by
  have hm : ∀ m : List (V × V),
      pairVerts (m.map (fun q => ((false, q.1), (false, q.2)))) =
        (pairVerts m).map (fun x => (false, x)) := by
    intro m
    induction m with
    | nil => rfl
    | cons q qs ih => simp [pairVerts_cons, ih]
  unfold liftSeg segVerts
  simp [pairVerts_cons, pairVerts_append, hm, List.append_assoc]

private def BlockChain {W : Type*} (H : SimpleGraph W) (u v : W) : List (W × W) → Prop
  | [] => False
  | r :: rs => r.1 = u ∧ ∀ nextW, H.Adj v nextW → ChainLinks H r.2 rs nextW

private structure BlockSpec {W : Type*} (H : SimpleGraph W) (F : W → W)
    (u v : W) (blk : List (W × W)) : Prop where
  nonempty : blk ≠ []
  f_eq : ∀ P ∈ blk, F P.1 = P.2
  nodup : (pairVerts blk).Nodup
  chain : BlockChain H u v blk

private lemma chainLinks_of_blocks {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {F : W → W} (ι : V → W) (hι : ∀ x y, G.Adj x y → H.Adj (ι x) (ι y))
    (exp : V × V → List (W × W)) :
    ∀ (ps : List (V × V)) (r_cur : W) (rs_cur : List (W × W)) (end_cur : V) (end_all : V),
      (∀ nextW, H.Adj (ι end_cur) nextW → ChainLinks H r_cur rs_cur nextW) →
      (∀ q ∈ ps, BlockSpec H F (ι q.1) (ι q.2) (exp q)) →
      ChainLinks G end_cur ps end_all →
      ChainLinks H r_cur (rs_cur ++ ps.flatMap exp) (ι end_all)
  | [], r_cur, rs_cur, end_cur, end_all, hcur, _, hG => by
      simpa using hcur (ι end_all) (hι end_cur end_all hG)
  | q :: qs, r_cur, rs_cur, end_cur, end_all, hcur, hblks, ⟨hG1, hG2⟩ => by
      have hq := hblks q (List.mem_cons_self ..)
      have hqs := fun p hp => hblks p (List.mem_cons_of_mem _ hp)
      rcases hqe : exp q with _ | ⟨rq, rsq⟩
      · exact False.elim (hq.nonempty hqe)
      · have hrq : rq.1 = ι q.1 ∧ ∀ nextW, H.Adj (ι q.2) nextW → ChainLinks H rq.2 rsq nextW := by
          have hc := hq.chain
          rw [hqe] at hc
          exact hc
        simp only [List.flatMap_cons, hqe]
        have hassoc : rs_cur ++ (rq :: rsq ++ qs.flatMap exp) =
            rs_cur ++ rq :: (rsq ++ qs.flatMap exp) := by simp
        rw [hassoc, chainLinks_append]
        refine ⟨?_, ?_⟩
        · rw [hrq.1]
          exact hcur (ι q.1) (hι end_cur q.1 hG1)
        · exact chainLinks_of_blocks ι hι exp qs rq.2 rsq q.2 end_all hrq.2 hqs hG2

/-! ### Doubling step: `V` to `Bool × V` -/

private lemma fink_double {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (heven : Even (Fintype.card V))
    (ih : ∀ f : V → V, Function.Involutive f → (∀ x, f x ≠ x) →
      ∃ L : List (V × V), IsFinkCycle G f L)
    (F : Bool × V → Bool × V) (hFinv : Function.Involutive F) (hFne : ∀ X, F X ≠ X)
    (hcross_ex : ∃ x₀ : V, (F (false, x₀)).1 = true) :
    ∃ L : List ((Bool × V) × (Bool × V)), IsFinkCycle (liftGraph G) F L := by
  classical
  let Cross₀ : V → Bool := fun x => (F (false, x)).1
  let Cross₁ : V → Bool := fun w => !(F (true, w)).1
  let π : V → V := fun x => (F (false, x)).2
  let ρ : V → V := fun w => (F (true, w)).2
  have hπ_true : ∀ {x : V}, Cross₀ x = true → F (false, x) = (true, π x) :=
    fun hx => Prod.ext hx rfl
  have hπ_false : ∀ {x : V}, Cross₀ x = false → F (false, x) = (false, π x) :=
    fun hx => Prod.ext hx rfl
  have hρ_cross : ∀ {w : V}, Cross₁ w = true → F (true, w) = (false, ρ w) := by
    intro w hw
    have hw' : (F (true, w)).1 = false := by
      dsimp [Cross₁] at hw
      cases h : (F (true, w)).1 <;> simp_all
    exact Prod.ext hw' rfl
  have hρ_stay : ∀ {w : V}, Cross₁ w = false → F (true, w) = (true, ρ w) := by
    intro w hw
    have hw' : (F (true, w)).1 = true := by
      dsimp [Cross₁] at hw
      cases h : (F (true, w)).1 <;> simp_all
    exact Prod.ext hw' rfl
  have hρπ : ∀ {x : V}, Cross₀ x = true → Cross₁ (π x) = true ∧ ρ (π x) = x := by
    intro x hx
    have h1 : F (true, π x) = (false, x) := by
      rw [← hπ_true hx, hFinv (false, x)]
    refine ⟨?_, ?_⟩
    · dsimp [Cross₁]; rw [h1]; rfl
    · dsimp [ρ]; rw [h1]
  have hπρ : ∀ {w : V}, Cross₁ w = true → Cross₀ (ρ w) = true ∧ π (ρ w) = w := by
    intro w hw
    have h1 : F (false, ρ w) = (true, w) := by
      rw [← hρ_cross hw, hFinv (true, w)]
    refine ⟨?_, ?_⟩
    · dsimp [Cross₀]; rw [h1]
    · dsimp [π]; rw [h1]
  -- Parity of Cross₀
  let StaySet : Finset V := Finset.univ.filter (fun x => Cross₀ x = false)
  let CrossSet : Finset V := Finset.univ.filter (fun x => Cross₀ x = true)
  have hStay_even : Even StaySet.card := by
    refine even_card_of_fpf StaySet π ?_ ?_ ?_
    · intro x hx
      have hxc : Cross₀ x = false := (Finset.mem_filter.mp hx).2
      have h1 : F (false, π x) = (false, x) := by
        rw [← hπ_false hxc, hFinv (false, x)]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [Cross₀]; rw [h1]
    · intro x hx
      have hxc : Cross₀ x = false := (Finset.mem_filter.mp hx).2
      have h1 : F (false, π x) = (false, x) := by
        rw [← hπ_false hxc, hFinv (false, x)]
      dsimp [π]; rw [h1]
    · intro x hx
      have hxc : Cross₀ x = false := (Finset.mem_filter.mp hx).2
      intro heq
      have : F (false, x) = (false, x) := by
        rw [hπ_false hxc, heq]
      exact hFne (false, x) this
  have hpart : StaySet.card + CrossSet.card = Fintype.card V := by
    have hdisj : Disjoint StaySet CrossSet := by
      refine Finset.disjoint_left.mpr (fun x h1 h2 => ?_)
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      rw [c1] at c2; cases c2
    have hunion : StaySet ∪ CrossSet = Finset.univ := by
      ext x
      simp only [StaySet, CrossSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases Cross₀ x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hCross_even : Even CrossSet.card := by
    rcases heven with ⟨k1, hk1⟩
    rcases hStay_even with ⟨k2, hk2⟩
    refine ⟨k1 - k2, ?_⟩
    omega
  -- Build f₀ on the false layer
  let crossList : List V := CrossSet.toList
  have hcl_nd : crossList.Nodup := Finset.nodup_toList CrossSet
  have hcl_len : Even crossList.length := by
    rw [Finset.length_toList]
    exact hCross_even
  let ps₀ : List (V × V) := pairList crossList
  have hps₀_pv : pairVerts ps₀ = crossList := pairVerts_pairList hcl_len
  have hps₀_nd : (pairVerts ps₀).Nodup := by rwa [hps₀_pv]
  have hps₀_mem : ∀ x : V, x ∈ pairVerts ps₀ ↔ Cross₀ x = true := by
    intro x
    rw [hps₀_pv, Finset.mem_toList, Finset.mem_filter]
    simp
  let f₀ : V → V := fun x => if Cross₀ x then swapPairs ps₀ x else π x
  have hf₀_cross : ∀ x : V, Cross₀ (f₀ x) = Cross₀ x := by
    intro x
    dsimp only [f₀]
    by_cases hc : Cross₀ x = true
    · rw [if_pos hc]
      have hx_mem : x ∈ pairVerts ps₀ := (hps₀_mem x).mpr hc
      have hy_mem := (swapPairs_spec hps₀_nd hx_mem).1
      rw [(hps₀_mem _).mp hy_mem, hc]
    · have hcf : Cross₀ x = false := by cases h : Cross₀ x <;> simp_all
      rw [if_neg hc, hcf]
      have h1 : F (false, π x) = (false, x) := by
        rw [← hπ_false hcf, hFinv (false, x)]
      dsimp [Cross₀]; rw [h1]
  have hf₀_inv : Function.Involutive f₀ := by
    intro x
    dsimp only [f₀]
    by_cases hc : Cross₀ x = true
    · have hx_mem : x ∈ pairVerts ps₀ := (hps₀_mem x).mpr hc
      have hy_mem := (swapPairs_spec hps₀_nd hx_mem).1
      have hc2 : (Cross₀ (swapPairs ps₀ x) = true) := (hps₀_mem _).mp hy_mem
      simp [hc, hc2, (swapPairs_spec hps₀_nd hx_mem).2.2.1]
    · have hcf : Cross₀ x = false := by cases h : Cross₀ x <;> simp_all
      have h1 : F (false, π x) = (false, x) := by
        rw [← hπ_false hcf, hFinv (false, x)]
      have hc2 : ¬ (Cross₀ (π x) = true) := by
        dsimp [Cross₀]; rw [h1]; simp
      simp [hc, hc2]
      dsimp [π]; rw [h1]
  have hf₀_ne : ∀ x : V, f₀ x ≠ x := by
    intro x
    dsimp only [f₀]
    by_cases hc : Cross₀ x = true
    · rw [if_pos hc]
      exact (swapPairs_spec hps₀_nd ((hps₀_mem x).mpr hc)).2.1
    · rw [if_neg hc]
      have hcf : Cross₀ x = false := by cases h : Cross₀ x <;> simp_all
      intro heq
      exact hFne (false, x) (by rw [hπ_false hcf, heq])
  -- Apply IH to f₀ and rotate so head pair is in Cross₀
  obtain ⟨L₀_raw, hL₀_raw⟩ := ih f₀ hf₀_inv hf₀_ne
  obtain ⟨x₀, hx₀⟩ := hcross_ex
  change Cross₀ x₀ = true at hx₀
  have hx₀_mem : x₀ ∈ pairVerts L₀_raw := hL₀_raw.complete x₀
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := mem_pairVerts_iff.mp hx₀_mem
  have hp₀_c1 : Cross₀ p₀.1 = true := by
    rcases hp₀_eq with rfl | rfl
    · exact hx₀
    · have hf := hL₀_raw.f_eq p₀ hp₀_mem
      rw [← hf, hf₀_cross] at hx₀
      exact hx₀
  have hp₀_c2 : Cross₀ p₀.2 = true := by
    rw [← hL₀_raw.f_eq p₀ hp₀_mem, hf₀_cross, hp₀_c1]
  obtain ⟨A₀, B₀, hAB₀⟩ := List.append_of_mem hp₀_mem
  rw [hAB₀] at hL₀_raw
  have hL₀ : IsFinkCycle G f₀ (p₀ :: (B₀ ++ A₀)) := isFinkCycle_rotate hL₀_raw
  let rest₀ := B₀ ++ A₀
  let segs := buildSegs Cross₀ p₀.2 [] rest₀ p₀.1
  have hsegs_fv : segs.flatMap segVerts = p₀.2 :: (pairVerts rest₀ ++ [p₀.1]) := by
    simpa using buildSegs_flatMap_segVerts Cross₀ rest₀ p₀.2 [] p₀.1
  have hsegs_nd : (segs.flatMap segVerts).Nodup := by
    rw [hsegs_fv]
    have hnd := hL₀.nodup
    simp only [pairVerts_cons] at hnd
    have hperm : List.Perm (p₀.1 :: p₀.2 :: pairVerts rest₀)
        (p₀.2 :: (pairVerts rest₀ ++ [p₀.1])) := by
      change List.Perm ([p₀.1] ++ (p₀.2 :: pairVerts rest₀))
        ((p₀.2 :: pairVerts rest₀) ++ [p₀.1])
      exact List.perm_append_comm
    exact hperm.nodup_iff.mp hnd
  have hsegs_all : ∀ x : V, x ∈ segs.flatMap segVerts := by
    intro x
    rw [hsegs_fv]
    have hm := hL₀.complete x
    simp only [pairVerts_cons, List.mem_cons] at hm
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    tauto
  have hsegs_val : ∀ S ∈ segs, SegValid G Cross₀ f₀ S :=
    buildSegs_valid hf₀_cross rest₀ p₀.2 [] p₀.1 hp₀_c2 hp₀_c1 (by simp)
      (fun q hq => hL₀.f_eq q (List.mem_cons_of_mem _ hq)) hL₀.links
  -- Segmentvalid also holds for S.rev
  have hrev_val : ∀ {S : Seg V}, SegValid G Cross₀ f₀ S → SegValid G Cross₀ f₀ S.rev := by
    intro S hS
    refine ⟨hS.stop_cross, hS.start_cross, ?_, ?_⟩
    · intro q hq
      rw [Seg.rev, List.mem_reverse, List.mem_map] at hq
      rcases hq with ⟨r, hr, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hS.mids_stay r hr
      refine ⟨h2, h1, ?_⟩
      change f₀ r.2 = r.1
      rw [← h3, hf₀_inv]
    · exact (chainLinks_reverse S.stop S.mids S.start).mpr hS.chain
  -- True-layer induced pairs ps₁
  let ps₁ : List (V × V) := segs.map (fun S => (π S.start, π S.stop))
  have hps₁_pv : pairVerts ps₁ = ((segs.flatMap segVerts).filter (fun z => Cross₀ z)).map π := by
    have h1 : pairVerts ps₁ = (segs.flatMap (fun S => [S.start, S.stop])).map π := by
      dsimp only [ps₁]
      clear * -
      induction segs with
      | nil => rfl
      | cons S ss ih => simp [pairVerts_cons, ih]
    have h2 : (segs.flatMap segVerts).filter (fun z => Cross₀ z) =
        segs.flatMap (fun S => [S.start, S.stop]) := by
      rw [List.filter_flatMap]
      refine List.flatMap_congr (fun S hS => filter_cross_segVerts (hsegs_val S hS))
    rw [h1, h2]
  have hps₁_nd : (pairVerts ps₁).Nodup := by
    rw [hps₁_pv]
    refine List.Nodup.map_on ?_ (hsegs_nd.filter _)
    intro x hx y hy hxy
    have hcx : Cross₀ x = true := by simpa using (List.mem_filter.mp hx).2
    have hcy : Cross₀ y = true := by simpa using (List.mem_filter.mp hy).2
    rw [← (hρπ hcx).2, ← (hρπ hcy).2, hxy]
  have hps₁_mem : ∀ w : V, w ∈ pairVerts ps₁ ↔ Cross₁ w = true := by
    intro w
    rw [hps₁_pv, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hcx : Cross₀ x = true := by simpa using (List.mem_filter.mp hx).2
      exact (hρπ hcx).1
    · intro hw
      obtain ⟨hcρ, hπρw⟩ := hπρ hw
      refine ⟨ρ w, List.mem_filter.mpr ⟨hsegs_all (ρ w), by simpa using hcρ⟩, hπρw⟩
  -- Build f₁ on the true layer
  let f₁ : V → V := fun w => if Cross₁ w then swapPairs ps₁ w else ρ w
  have hf₁_cross : ∀ w : V, Cross₁ (f₁ w) = Cross₁ w := by
    intro w
    dsimp only [f₁]
    by_cases hc : Cross₁ w = true
    · rw [if_pos hc]
      have hw_mem : w ∈ pairVerts ps₁ := (hps₁_mem w).mpr hc
      have hz_mem := (swapPairs_spec hps₁_nd hw_mem).1
      rw [(hps₁_mem _).mp hz_mem, hc]
    · have hcf : Cross₁ w = false := by cases h : Cross₁ w <;> simp_all
      rw [if_neg hc, hcf]
      have h1 : F (true, ρ w) = (true, w) := by
        rw [← hρ_stay hcf, hFinv (true, w)]
      dsimp [Cross₁]; rw [h1]; rfl
  have hf₁_inv : Function.Involutive f₁ := by
    intro w
    dsimp only [f₁]
    by_cases hc : Cross₁ w = true
    · have hw_mem : w ∈ pairVerts ps₁ := (hps₁_mem w).mpr hc
      have hz_mem := (swapPairs_spec hps₁_nd hw_mem).1
      have hc2 : Cross₁ (swapPairs ps₁ w) = true := (hps₁_mem _).mp hz_mem
      simp [hc, hc2, (swapPairs_spec hps₁_nd hw_mem).2.2.1]
    · have hcf : Cross₁ w = false := by cases h : Cross₁ w <;> simp_all
      have h1 : F (true, ρ w) = (true, w) := by
        rw [← hρ_stay hcf, hFinv (true, w)]
      have hc2 : ¬ (Cross₁ (ρ w) = true) := by
        dsimp [Cross₁]; rw [h1]; simp
      simp [hc, hc2]
      dsimp [ρ]; rw [h1]
  have hf₁_ne : ∀ w : V, f₁ w ≠ w := by
    intro w
    dsimp only [f₁]
    by_cases hc : Cross₁ w = true
    · rw [if_pos hc]
      exact (swapPairs_spec hps₁_nd ((hps₁_mem w).mpr hc)).2.1
    · rw [if_neg hc]
      have hcf : Cross₁ w = false := by cases h : Cross₁ w <;> simp_all
      intro heq
      exact hFne (true, w) (by rw [hρ_stay hcf, heq])
  -- Apply IH to f₁ on the true layer
  obtain ⟨L₁, hL₁⟩ := ih f₁ hf₁_inv hf₁_ne
  -- Properties of liftSeg for any valid segment S
  have hlift_spec : ∀ {S : Seg V}, SegValid G Cross₀ f₀ S →
      (segVerts S).Nodup →
      BlockSpec (liftGraph G) F (true, π S.start) (true, π S.stop) (liftSeg F S) := by
    intro S hS hSnd
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · intro P hP
      unfold liftSeg at hP
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | ⟨q, hq, rfl⟩ | rfl
      · rw [← hπ_true hS.start_cross, hFinv]
      · obtain ⟨hc1, _, hfq⟩ := hS.mids_stay q hq
        have hπq : π q.1 = q.2 := by
          dsimp [f₀] at hfq
          rw [if_neg (by simp [hc1])] at hfq
          exact hfq
        rw [hπ_false hc1, hπq]
      · exact hπ_true hS.stop_cross
    · rw [pairVerts_liftSeg]
      have hab : π S.start ≠ π S.stop := by
        have hne_ss : S.start ≠ S.stop := by
          unfold segVerts at hSnd
          rw [List.nodup_cons] at hSnd
          intro heq
          apply hSnd.1
          rw [heq]
          simp
        intro heq
        apply hne_ss
        rw [← (hρπ hS.start_cross).2, ← (hρπ hS.stop_cross).2, heq]
      have hmid_nd : ((segVerts S).map (fun x => (false, x))).Nodup :=
        hSnd.map (fun _ _ h => (Prod.mk.inj h).2)
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · dsimp only [π] at hab
        simp [hab]
      · rw [List.nodup_append]
        refine ⟨hmid_nd, List.nodup_singleton _, ?_⟩
        intro X hX1 Y hY2
        rcases List.mem_map.mp hX1 with ⟨u, _, rfl⟩
        rw [List.mem_singleton] at hY2
        subst hY2
        simp
    · unfold liftSeg
      refine ⟨rfl, fun nextW hnext => ?_⟩
      rw [chainLinks_append]
      refine ⟨?_, hnext⟩
      exact chainLinks_map (H := liftGraph G) (fun x => (false, x))
        (fun _ _ h => liftGraph_adj.mpr ⟨rfl, h⟩) S.start S.mids S.stop hS.chain
  -- Exact lookup behavior of findExpand on segs
  have hfind_not : ∀ (ss : List (Seg V)) (w z : V),
      w ∉ pairVerts (ss.map (fun S => (π S.start, π S.stop))) →
      findExpand F ss (w, z) = [((true, w), (true, z))] := by
    intro ss w z hw
    induction ss with
    | nil => rfl
    | cons S rest ih =>
        simp only [List.map_cons, pairVerts_cons, List.mem_cons, not_or] at hw
        rcases hw with ⟨h1, h2, h3⟩
        have h1' : π S.start ≠ w := Ne.symm h1
        have h2' : π S.stop ≠ w := Ne.symm h2
        simp [findExpand, π, h1', h2', ih h3]
  have hfind_hit : ∀ (ss : List (Seg V)),
      (pairVerts (ss.map (fun S => (π S.start, π S.stop)))).Nodup →
      ∀ {S : Seg V}, S ∈ ss →
        findExpand F ss (π S.start, π S.stop) = liftSeg F S ∧
        findExpand F ss (π S.stop, π S.start) = liftSeg F S.rev := by
    intro ss hnd S hS
    induction ss with
    | nil => simp at hS
    | cons T rest ih =>
        simp only [List.map_cons, pairVerts_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        rcases hnd with ⟨⟨hTne, hT1_not⟩, hT2_not, hrest_nd⟩
        rcases List.mem_cons.mp hS with rfl | hS_rest
        · refine ⟨?_, ?_⟩
          · simp [findExpand, π]
          · have hne' : π S.start ≠ π S.stop := hTne
            simp [findExpand, π, hne']
        · have hmem1 : π S.start ∈ pairVerts (rest.map (fun R => (π R.start, π R.stop))) := by
            apply mem_pairVerts_iff.mpr
            exact ⟨(π S.start, π S.stop), List.mem_map_of_mem hS_rest, Or.inl rfl⟩
          have hmem2 : π S.stop ∈ pairVerts (rest.map (fun R => (π R.start, π R.stop))) := by
            apply mem_pairVerts_iff.mpr
            exact ⟨(π S.start, π S.stop), List.mem_map_of_mem hS_rest, Or.inr rfl⟩
          have h1a : π T.start ≠ π S.start := fun h => hT1_not (h ▸ hmem1)
          have h1b : π T.stop ≠ π S.start := fun h => hT2_not (h ▸ hmem1)
          have h2a : π T.start ≠ π S.stop := fun h => hT1_not (h ▸ hmem2)
          have h2b : π T.stop ≠ π S.stop := fun h => hT2_not (h ▸ hmem2)
          obtain ⟨ih1, ih2⟩ := ih hrest_nd hS_rest
          refine ⟨?_, ?_⟩
          · simp [findExpand, π, h1a, h1b, ih1]
          · simp [findExpand, π, h2a, h2b, ih2]
  -- Sublist nodup for each S ∈ segs
  have hseg_nd : ∀ S ∈ segs, (segVerts S).Nodup := by
    intro S hS
    obtain ⟨pre, suf, hps⟩ := List.append_of_mem hS
    have hnd := hsegs_nd
    rw [hps, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
    exact (List.nodup_append.mp hnd.2.1).1
  -- Characterize findExpand F segs p for every p ∈ L₁
  have hexp_cases : ∀ p ∈ L₁,
      (Cross₁ p.1 = false ∧ findExpand F segs p = [((true, p.1), (true, p.2))]) ∨
      (∃ S ∈ segs,
        (p = (π S.start, π S.stop) ∧ findExpand F segs p = liftSeg F S) ∨
        (p = (π S.stop, π S.start) ∧ findExpand F segs p = liftSeg F S.rev)) := by
    intro p hp
    have hfp : f₁ p.1 = p.2 := hL₁.f_eq p hp
    rcases p with ⟨w, z⟩
    change f₁ w = z at hfp
    by_cases hc : Cross₁ w = true
    · right
      have hw_mem : w ∈ pairVerts ps₁ := (hps₁_mem w).mpr hc
      have hfz : swapPairs ps₁ w = z := by
        dsimp [f₁] at hfp
        rwa [if_pos hc] at hfp
      have hpair := (swapPairs_spec hps₁_nd hw_mem).2.2.2
      rw [hfz] at hpair
      rcases hpair with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨S, hS, hSeq⟩
        refine ⟨S, hS, Or.inl ⟨hSeq.symm, ?_⟩⟩
        rw [← hSeq]
        exact (hfind_hit segs hps₁_nd hS).1
      · rcases List.mem_map.mp h2 with ⟨S, hS, hSeq⟩
        have hzw : (w, z) = (π S.stop, π S.start) := by
          have := Prod.mk.inj hSeq
          exact Prod.ext this.2.symm this.1.symm
        refine ⟨S, hS, Or.inr ⟨hzw, ?_⟩⟩
        rw [hzw]
        exact (hfind_hit segs hps₁_nd hS).2
    · left
      have hcf : Cross₁ w = false := by cases h : Cross₁ w <;> simp_all
      have hnot : w ∉ pairVerts ps₁ := fun hm => hc ((hps₁_mem w).mp hm)
      exact ⟨hcf, hfind_not segs w z hnot⟩
  -- BlockSpec holds for every p ∈ L₁
  have hexp_spec : ∀ p ∈ L₁,
      BlockSpec (liftGraph G) F (true, p.1) (true, p.2) (findExpand F segs p) := by
    intro p hp
    have hfp : f₁ p.1 = p.2 := hL₁.f_eq p hp
    rcases hexp_cases p hp with ⟨hcf, heq⟩ | ⟨S, hS, ⟨hp_eq, heq⟩ | ⟨hp_eq, heq⟩⟩
    · rw [heq]
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ⟨rfl, fun _ h => h⟩⟩
      · intro P hP
        rw [List.mem_singleton] at hP
        subst hP
        have hρp : ρ p.1 = p.2 := by
          dsimp [f₁] at hfp
          rwa [if_neg (by simp [hcf])] at hfp
        rw [hρ_stay hcf, hρp]
      · have hne : p.1 ≠ p.2 := by
          rw [← hfp]; exact (hf₁_ne p.1).symm
        simp [pairVerts_cons, hne]
    · rw [heq, hp_eq]
      exact hlift_spec (hsegs_val S hS) (hseg_nd S hS)
    · rw [heq, hp_eq]
      have hnd_rev : (segVerts S.rev).Nodup := by
        rw [segVerts_rev]; exact List.nodup_reverse.mpr (hseg_nd S hS)
      exact hlift_spec (hrev_val (hsegs_val S hS)) hnd_rev
  -- Construct L_full
  let exp := findExpand F segs
  let L_full := L₁.flatMap exp
  refine ⟨L_full, ?_, ?_, ?_, ?_, ?_⟩
  · -- nonempty
    rcases L₁ with _ | ⟨p₁, ps₁'⟩
    · exact False.elim (hL₁.nonempty rfl)
    · intro h
      simp only [L_full, List.flatMap_cons, List.append_eq_nil_iff] at h
      exact (hexp_spec p₁ (List.mem_cons_self ..)).nonempty h.1
  · -- f_eq
    intro P hP
    rcases List.mem_flatMap.mp hP with ⟨p, hp, hPp⟩
    exact (hexp_spec p hp).f_eq P hPp
  · -- nodup
    have hpv_flat : pairVerts L_full = L₁.flatMap (fun p => pairVerts (exp p)) := by
      dsimp only [L_full]
      clear * -
      induction L₁ with
      | nil => rfl
      | cons p ps ih => simp [List.flatMap_cons, pairVerts_append, ih]
    rw [hpv_flat, List.nodup_flatMap]
    refine ⟨fun p hp => (hexp_spec p hp).nodup, ?_⟩
    -- Pairwise disjointness of pairVerts (exp p) across L₁
    rw [List.pairwise_iff_forall_sublist]
    intro p q hsub
    have hp_mem : p ∈ L₁ := hsub.subset (List.mem_cons_self ..)
    have hq_mem : q ∈ L₁ := hsub.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    -- Disjointness of {p.1, p.2} and {q.1, q.2} from (pairVerts L₁).Nodup
    have hpq_true_disj : List.Disjoint [p.1, p.2] [q.1, q.2] :=
      disjoint_of_nodup_append ((pairVerts_sublist hsub).nodup hL₁.nodup)
    -- Helper: true vertices in pairVerts (exp r) are [r.1, r.2], false vertices come from segVerts S
    have hmem_classify : ∀ {r : V × V} (hr : r ∈ L₁) {X : Bool × V},
        X ∈ pairVerts (exp r) →
        (X.1 = true ∧ (X.2 = r.1 ∨ X.2 = r.2)) ∨
        (X.1 = false ∧ ∃ S ∈ segs, (r.1 = π S.start ∨ r.1 = π S.stop) ∧ X.2 ∈ segVerts S) := by
      intro r hr X hX
      rcases hexp_cases r hr with ⟨_, heq⟩ | ⟨S, hS, ⟨hr_eq, heq⟩ | ⟨hr_eq, heq⟩⟩
      · dsimp only [exp] at hX
        rw [heq] at hX
        simp only [pairVerts_cons, pairVerts_nil, List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | rfl
        · exact Or.inl ⟨rfl, Or.inl rfl⟩
        · exact Or.inl ⟨rfl, Or.inr rfl⟩
      · dsimp only [exp] at hX
        rw [heq, pairVerts_liftSeg] at hX
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | ⟨u, hu, rfl⟩ | rfl
        · exact Or.inl ⟨rfl, Or.inl (congrArg Prod.fst hr_eq).symm⟩
        · exact Or.inr ⟨rfl, S, hS, Or.inl (congrArg Prod.fst hr_eq), hu⟩
        · exact Or.inl ⟨rfl, Or.inr (congrArg Prod.snd hr_eq).symm⟩
      · dsimp only [exp] at hX
        rw [heq, pairVerts_liftSeg] at hX
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | ⟨u, hu, rfl⟩ | rfl
        · exact Or.inl ⟨rfl, Or.inl (congrArg Prod.fst hr_eq).symm⟩
        · rw [segVerts_rev, List.mem_reverse] at hu
          exact Or.inr ⟨rfl, S, hS, Or.inr (congrArg Prod.fst hr_eq), hu⟩
        · exact Or.inl ⟨rfl, Or.inr (congrArg Prod.snd hr_eq).symm⟩
    intro X hXp hXq
    rcases hmem_classify hp_mem hXp with ⟨hXt1, hXr1⟩ | ⟨hXf1, S₁, hS₁, hpS₁, hu₁⟩ <;>
    rcases hmem_classify hq_mem hXq with ⟨hXt2, hXr2⟩ | ⟨hXf2, S₂, hS₂, hqS₂, hu₂⟩
    · apply hpq_true_disj (a := X.2)
      · simp [hXr1]
      · simp [hXr2]
    · rw [hXt1] at hXf2; cases hXf2
    · rw [hXf1] at hXt2; cases hXt2
    · -- Both in false layer: S₁ ∈ segs and S₂ ∈ segs share X.2 ∈ segVerts S₁ ∩ segVerts S₂
      have hS_eq : S₁ = S₂ := eq_of_flatMap_nodup hsegs_nd hS₁ hS₂ hu₁ hu₂
      subst hS_eq
      -- Now both p.1 and q.1 are in {π S₁.start, π S₁.stop}
      have hf1_swap : f₁ (π S₁.start) = π S₁.stop ∧ f₁ (π S₁.stop) = π S₁.start := by
        have hmem_pair : (π S₁.start, π S₁.stop) ∈ ps₁ := List.mem_map_of_mem hS₁
        have hm1 : π S₁.start ∈ pairVerts ps₁ :=
          mem_pairVerts_iff.mpr ⟨_, hmem_pair, Or.inl rfl⟩
        have hc1 : Cross₁ (π S₁.start) = true := (hps₁_mem _).mp hm1
        have hsw : swapPairs ps₁ (π S₁.start) = π S₁.stop := by
          rcases (swapPairs_spec hps₁_nd hm1).2.2.2 with hp1 | hp2
          · rcases List.mem_map.mp hp1 with ⟨T, hT, hTeq⟩
            have hTs : π T.start = π S₁.start := (Prod.mk.inj hTeq).1
            have hstart_eq : T.start = S₁.start := by
              have hvT := hsegs_val T hT
              have hvS := hsegs_val S₁ hS₁
              rw [← (hρπ hvT.start_cross).2, ← (hρπ hvS.start_cross).2, hTs]
            have hTS : T = S₁ :=
              eq_of_flatMap_nodup hsegs_nd hT hS₁ (List.mem_cons_self ..)
                (hstart_eq ▸ List.mem_cons_self ..)
            subst hTS
            exact (Prod.mk.inj hTeq).2.symm
          · rcases List.mem_map.mp hp2 with ⟨T, hT, hTeq⟩
            exfalso
            have hTs : π T.stop = π S₁.start := (Prod.mk.inj hTeq).2
            exact map_pairVerts_fst_ne_snd hps₁_nd hS₁ hT hTs.symm
        have h1 : f₁ (π S₁.start) = π S₁.stop := by
          dsimp [f₁]; rw [if_pos hc1, hsw]
        refine ⟨h1, ?_⟩
        rw [← h1, hf₁_inv]
      have hp2 : p.2 = f₁ p.1 := (hL₁.f_eq p hp_mem).symm
      rcases hpS₁ with hp1 | hp1 <;> rcases hqS₂ with hq1 | hq1
      · apply hpq_true_disj (a := p.1) (by simp) (by simp [hp1, hq1])
      · apply hpq_true_disj (a := p.2) (by simp) (by simp [hp2, hp1, hf1_swap.1, hq1])
      · apply hpq_true_disj (a := p.2) (by simp) (by simp [hp2, hp1, hf1_swap.2, hq1])
      · apply hpq_true_disj (a := p.1) (by simp) (by simp [hp1, hq1])
  · -- complete
    rintro ⟨b, u⟩
    have hpv_flat : pairVerts L_full = L₁.flatMap (fun p => pairVerts (exp p)) := by
      dsimp only [L_full]
      clear * -
      induction L₁ with
      | nil => rfl
      | cons p ps ih => simp [List.flatMap_cons, pairVerts_append, ih]
    rw [hpv_flat, List.mem_flatMap]
    cases b
    · -- (false, u)
      have hu_seg : u ∈ segs.flatMap segVerts := hsegs_all u
      rcases List.mem_flatMap.mp hu_seg with ⟨S, hS, huS⟩
      have ha_mem : π S.start ∈ pairVerts L₁ := hL₁.complete (π S.start)
      obtain ⟨p, hp, hpa⟩ := mem_pairVerts_iff.mp ha_mem
      refine ⟨p, hp, ?_⟩
      -- Determine swapPairs ps₁ (π S.start) = π S.stop via hexp_cases
      rcases hexp_cases p hp with ⟨hcf, _⟩ | ⟨T, hT, ⟨hp_eq, heq⟩ | ⟨hp_eq, heq⟩⟩
      · exfalso
        have hcS : Cross₁ (π S.start) = true := (hρπ (hsegs_val S hS).start_cross).1
        rcases hpa with h1 | h2
        · rw [← h1] at hcf; rw [hcS] at hcf; cases hcf
        · have hc2 : Cross₁ p.2 = false := by
            rw [← hL₁.f_eq p hp, hf₁_cross, hcf]
          rw [← h2] at hc2; rw [hcS] at hc2; cases hc2
      · -- p = (π T.start, π T.stop), and π S.start ∈ {π T.start, π T.stop} => T = S
        have hTS : T = S := by
          rcases hpa with h1 | h2
          · have hvS := hsegs_val S hS
            have hvT := hsegs_val T hT
            have hst : S.start = T.start := by
              have : π S.start = π T.start := h1.trans (congrArg Prod.fst hp_eq)
              rw [← (hρπ hvS.start_cross).2, ← (hρπ hvT.start_cross).2, this]
            exact eq_of_flatMap_nodup hsegs_nd hT hS (List.mem_cons_self ..)
              (hst.symm ▸ List.mem_cons_self ..)
          · exfalso
            have heq_π : π S.start = π T.stop := h2.trans (congrArg Prod.snd hp_eq)
            exact map_pairVerts_fst_ne_snd hps₁_nd hS hT heq_π
        subst hTS
        dsimp only [exp]
        rw [heq, pairVerts_liftSeg]
        simp [huS]
      · -- p = (π T.stop, π T.start), and π S.start ∈ {π T.stop, π T.start} => T = S
        have hTS : T = S := by
          rcases hpa with h1 | h2
          · exfalso
            have heq_π : π S.start = π T.stop := h1.trans (congrArg Prod.fst hp_eq)
            exact map_pairVerts_fst_ne_snd hps₁_nd hS hT heq_π
          · have hvS := hsegs_val S hS
            have hvT := hsegs_val T hT
            have hst : S.start = T.start := by
              have : π S.start = π T.start := h2.trans (congrArg Prod.snd hp_eq)
              rw [← (hρπ hvS.start_cross).2, ← (hρπ hvT.start_cross).2, this]
            exact eq_of_flatMap_nodup hsegs_nd hT hS (List.mem_cons_self ..)
              (hst.symm ▸ List.mem_cons_self ..)
        subst hTS
        dsimp only [exp]
        rw [heq, pairVerts_liftSeg, segVerts_rev]
        simp [huS]
    · -- (true, u)
      obtain ⟨p, hp, hpu⟩ := mem_pairVerts_iff.mp (hL₁.complete u)
      refine ⟨p, hp, ?_⟩
      rcases hexp_cases p hp with ⟨_, heq⟩ | ⟨S, _, ⟨hp_eq, heq⟩ | ⟨hp_eq, heq⟩⟩
      · dsimp only [exp]
        rw [heq]
        rcases hpu with rfl | rfl <;> simp
      · dsimp only [exp]
        rw [heq, pairVerts_liftSeg]
        rcases hpu with rfl | rfl
        · have : p.1 = π S.start := congrArg Prod.fst hp_eq
          rw [this]; simp [π]
        · have : p.2 = π S.stop := congrArg Prod.snd hp_eq
          rw [this]; simp [π]
      · dsimp only [exp]
        rw [heq, pairVerts_liftSeg]
        rcases hpu with rfl | rfl
        · have : p.1 = π S.stop := congrArg Prod.fst hp_eq
          rw [this]; simp [Seg.rev, π]
        · have : p.2 = π S.start := congrArg Prod.snd hp_eq
          rw [this]; simp [Seg.rev, π]
  · -- links
    rcases hL₁_eq : L₁ with _ | ⟨p₁, ps₁'⟩
    · exact False.elim (hL₁.nonempty hL₁_eq)
    · have hp₁_spec := hexp_spec p₁ (by simp [hL₁_eq])
      have hps_spec : ∀ q ∈ ps₁', BlockSpec (liftGraph G) F (true, q.1) (true, q.2) (exp q) :=
        fun q hq => hexp_spec q (by simp [hL₁_eq, hq])
      rcases he₁ : exp p₁ with _ | ⟨r₁, rs₁⟩
      · exact False.elim (hp₁_spec.nonempty he₁)
      · have hr₁ : r₁.1 = (true, p₁.1) ∧
            ∀ nextW, (liftGraph G).Adj (true, p₁.2) nextW →
              ChainLinks (liftGraph G) r₁.2 rs₁ nextW := by
          have hc := hp₁_spec.chain
          have he₁' : findExpand F segs p₁ = r₁ :: rs₁ := he₁
          rw [he₁'] at hc
          exact hc
        have hhead : L_full = r₁ :: (rs₁ ++ ps₁'.flatMap exp) := by
          simp [L_full, hL₁_eq, he₁]
        rw [hhead]
        dsimp only [CycleLinks]
        rw [hr₁.1]
        have hlinks₁ : ChainLinks G p₁.2 ps₁' p₁.1 := by
          have hl := hL₁.links
          rw [hL₁_eq] at hl
          exact hl
        exact chainLinks_of_blocks (H := liftGraph G) (fun w => (true, w))
          (fun _ _ h => liftGraph_adj.mpr ⟨rfl, h⟩)
          exp ps₁' r₁.2 rs₁ p₁.2 p₁.1 hr₁.2 hps_spec hlinks₁

/-! ### Hypercube geometry and base case `d = 2` -/

private abbrev Cube (d : ℕ) := Fin d → Bool

private lemma hypercube_adj {d : ℕ} {x y : Cube d} :
    (hypercube d).Adj x y ↔ hammingDist x y = 1 := by
  unfold hypercube
  rw [SimpleGraph.fromRel_adj, hammingDist_comm y x, or_self]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro heq
  rw [heq, hammingDist_self] at h
  cases h

private def permEquiv {d : ℕ} (σ : Equiv.Perm (Fin d)) : Cube d ≃ Cube d where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private lemma hammingDist_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (x y : Cube d) :
    hammingDist (permEquiv σ x) (permEquiv σ y) = hammingDist x y := by
  unfold hammingDist permEquiv
  dsimp only
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i _ j _ hij
    exact σ.injective hij
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp [hj]

private def consCubeEquiv (d : ℕ) : Bool × Cube d ≃ Cube (d + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun z := (z 0, Fin.tail z)
  left_inv p := by
    rcases p with ⟨b, x⟩
    simp
  right_inv z := Fin.cons_self_tail z

private lemma liftGraph_adj_cons {d : ℕ} {u v : Bool × Cube d}
    (h : (liftGraph (hypercube d)).Adj u v) :
    (hypercube (d + 1)).Adj (consCubeEquiv d u) (consCubeEquiv d v) := by
  rcases u with ⟨b₁, x⟩
  rcases v with ⟨b₂, y⟩
  obtain ⟨hb, hxy⟩ := liftGraph_adj.mp h
  dsimp only at hb hxy
  subst hb
  rw [hypercube_adj] at hxy ⊢
  refine Eq.trans ?_ hxy
  unfold hammingDist consCubeEquiv
  dsimp only
  refine Finset.card_bij (fun (i : Fin (d + 1)) hi =>
      i.pred (by
        intro h0
        subst h0
        simp at hi)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      simp at hi
    simp only [Equiv.coe_fn_mk] at hi
    have hsucc : (i.pred hi0).succ = i := Fin.succ_pred i hi0
    rw [← hsucc, Fin.cons_succ, Fin.cons_succ] at hi
    exact hi
  · intro _ _ _ _ hij
    exact Fin.pred_inj.mp hij
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨k.succ, ?_, Fin.pred_succ k⟩
    simp [hk]

private def v00 : Cube 2 := ![false, false]
private def v01 : Cube 2 := ![false, true]
private def v11 : Cube 2 := ![true, true]
private def v10 : Cube 2 := ![true, false]

private lemma cube2_exhaust (x : Cube 2) :
    x = v00 ∨ x = v01 ∨ x = v11 ∨ x = v10 := by
  have h0 : x 0 = false ∨ x 0 = true := by cases x 0 <;> simp
  have h1 : x 1 = false ∨ x 1 = true := by cases x 1 <;> simp
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; ext i; fin_cases i <;> simp [v00, h0, h1]
  · right; left; ext i; fin_cases i <;> simp [v01, h0, h1]
  · right; right; right; ext i; fin_cases i <;> simp [v10, h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [v11, h0, h1]

private lemma cube2_distinct :
    v00 ≠ v01 ∧ v00 ≠ v11 ∧ v00 ≠ v10 ∧ v01 ≠ v11 ∧ v01 ≠ v10 ∧ v11 ≠ v10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrFun h 1; simp [v00, v01] at this
  · intro h; have := congrFun h 0; simp [v00, v11] at this
  · intro h; have := congrFun h 0; simp [v00, v10] at this
  · intro h; have := congrFun h 0; simp [v01, v11] at this
  · intro h; have := congrFun h 0; simp [v01, v10] at this
  · intro h; have := congrFun h 1; simp [v11, v10] at this

private lemma cube2_adjs :
    (hypercube 2).Adj v00 v01 ∧ (hypercube 2).Adj v01 v11 ∧
    (hypercube 2).Adj v11 v10 ∧ (hypercube 2).Adj v10 v00 := by
  simp only [hypercube_adj]
  refine ⟨by decide, by decide, by decide, by decide⟩

private lemma fink_base (f : Cube 2 → Cube 2) (hinv : Function.Involutive f)
    (hne : ∀ x, f x ≠ x) :
    ∃ L : List (Cube 2 × Cube 2), IsFinkCycle (hypercube 2) f L := by
  obtain ⟨d01, d02, d03, d12, d13, d23⟩ := cube2_distinct
  obtain ⟨a01, a12, a23, a30⟩ := cube2_adjs
  rcases cube2_exhaust (f v00) with h | h | h | h
  · exact False.elim (hne v00 h)
  · -- f v00 = v01 => f v11 = v10
    have hf01 : f v01 = v00 := by rw [← h, hinv]
    have hf11 : f v11 = v10 := by
      rcases cube2_exhaust (f v11) with h' | h' | h' | h'
      · exfalso; have := congrArg f h'; rw [hinv, h] at this; exact d12.symm this
      · exfalso; have := congrArg f h'; rw [hinv, hf01] at this; exact d02.symm this
      · exact False.elim (hne v11 h')
      · exact h'
    refine ⟨[(v00, v01), (v11, v10)], List.cons_ne_nil _ _, ?_, ?_, ?_, ⟨a12, a30⟩⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · rw [List.mem_singleton] at hp; subst hp; exact hf11
    · simp [pairVerts_cons, d01, d02, d03, d12, d13, d23]
    · intro x
      rcases cube2_exhaust x with rfl | rfl | rfl | rfl <;> simp [pairVerts_cons]
  · -- f v00 = v11 => f v10 = v01
    have hf11 : f v11 = v00 := by rw [← h, hinv]
    have hf10 : f v10 = v01 := by
      rcases cube2_exhaust (f v10) with h' | h' | h' | h'
      · exfalso; have := congrArg f h'; rw [hinv, h] at this; exact d23.symm this
      · exact h'
      · exfalso; have := congrArg f h'; rw [hinv, hf11] at this; exact d03.symm this
      · exact False.elim (hne v10 h')
    refine ⟨[(v00, v11), (v10, v01)], List.cons_ne_nil _ _, ?_, ?_, ?_, ⟨a23, a01.symm⟩⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · rw [List.mem_singleton] at hp; subst hp; exact hf10
    · simp [pairVerts_cons, d01, d02, d03, d23, d12.symm, d13.symm]
    · intro x
      rcases cube2_exhaust x with rfl | rfl | rfl | rfl <;> simp [pairVerts_cons]
  · -- f v00 = v10 => f v01 = v11
    have hf10 : f v10 = v00 := by rw [← h, hinv]
    have hf01 : f v01 = v11 := by
      rcases cube2_exhaust (f v01) with h' | h' | h' | h'
      · exfalso; have := congrArg f h'; rw [hinv, h] at this; exact d13 this
      · exact False.elim (hne v01 h')
      · exact h'
      · exfalso; have := congrArg f h'; rw [hinv, hf10] at this; exact d01.symm this
    refine ⟨[(v10, v00), (v01, v11)], List.cons_ne_nil _ _, ?_, ?_, ?_, ⟨a01, a23⟩⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hf10
      · rw [List.mem_singleton] at hp; subst hp; exact hf01
    · simp [pairVerts_cons, d01, d02, d12, d03.symm, d13.symm, d23.symm]
    · intro x
      rcases cube2_exhaust x with rfl | rfl | rfl | rfl <;> simp [pairVerts_cons]

/-! ### Main induction over dimension `d ≥ 2` -/

private lemma even_card_cube {d : ℕ} (hd : 1 ≤ d) : Even (Fintype.card (Cube d)) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine ⟨2 ^ k, ?_⟩
  rw [pow_succ']
  omega

private theorem fink_complete :
    ∀ {d : ℕ}, 2 ≤ d →
      ∀ (f : Cube d → Cube d), Function.Involutive f → (∀ x, f x ≠ x) →
        ∃ L : List (Cube d × Cube d), IsFinkCycle (hypercube d) f L := by
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  clear hd
  induction k with
  | zero => exact fink_base
  | succ k ih =>
      intro f hinv hne
      -- Pick a coordinate i₀ where f (fun _ => false) differs from false
      let z₀ : Cube (k + 2 + 1) := fun _ => false
      have hz₀ : f z₀ ≠ z₀ := hne z₀
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz₀
      have hi₀_true : (f z₀) i₀ = true := Bool.eq_true_of_not_eq_false hi₀
      -- Conjugate by permEquiv (Equiv.swap 0 i₀) and consCubeEquiv (k + 2)
      let σ : Equiv.Perm (Fin (k + 2 + 1)) := Equiv.swap 0 i₀
      let e : Bool × Cube (k + 2) ≃ Cube (k + 2 + 1) :=
        (consCubeEquiv (k + 2)).trans (permEquiv σ)
      have he_adj : ∀ u v : Bool × Cube (k + 2),
          (liftGraph (hypercube (k + 2))).Adj u v → (hypercube (k + 2 + 1)).Adj (e u) (e v) := by
        intro u v huv
        have h1 := liftGraph_adj_cons huv
        rw [hypercube_adj] at h1 ⊢
        dsimp only [e, Equiv.trans_apply]
        rwa [hammingDist_perm]
      let F : Bool × Cube (k + 2) → Bool × Cube (k + 2) := e.symm ∘ f ∘ e
      have hFinv : Function.Involutive F := by
        intro X
        dsimp [F]
        rw [e.apply_symm_apply, hinv, e.symm_apply_apply]
      have hFne : ∀ X, F X ≠ X := by
        intro X h
        dsimp [F] at h
        have h' := congrArg e h
        rw [e.apply_symm_apply] at h'
        exact hne (e X) h'
      have hcross_ex : ∃ x₀ : Cube (k + 2), (F (false, x₀)).1 = true := by
        refine ⟨fun _ => false, ?_⟩
        have he0 : e (false, fun _ => false) = z₀ := by
          ext j
          dsimp [e, permEquiv, consCubeEquiv, z₀]
          rcases Fin.eq_zero_or_eq_succ (σ j) with h0 | ⟨m, hm⟩
          · rw [h0]; rfl
          · rw [hm]; rfl
        have hsymm : (F (false, fun _ => false)).1 = (f z₀) (σ.symm 0) := by
          change (e.symm (f (e (false, fun _ => false)))).1 = (f z₀) (σ.symm 0)
          rw [he0]
          rfl
        rw [hsymm]
        change (f z₀) ((Equiv.swap 0 i₀).symm 0) = true
        rw [Equiv.symm_swap, Equiv.swap_apply_left]
        exact hi₀_true
      obtain ⟨L_bool, hL_bool⟩ :=
        fink_double (even_card_cube (by omega)) ih F hFinv hFne hcross_ex
      have hmapped := isFinkCycle_map e he_adj hL_bool
      have hfeq : (e ∘ F ∘ e.symm) = f := by
        funext z
        dsimp [F]
        rw [e.apply_symm_apply, e.apply_symm_apply]
      rw [hfeq] at hmapped
      exact ⟨L_bool.map (Prod.map e e), hmapped⟩

/-! ### Converting an `IsFinkCycle` into a `Walk` and `IsHamiltonianCycle` -/

private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (m : List (V × V)) (v : V),
      ChainLinks G u m v → (∀ q ∈ m, G.Adj q.1 q.2) → G.Walk u v
  | _, [], _, hch, _ => Walk.cons hch Walk.nil
  | _, q :: qs, v, ⟨h1, h2⟩, hq_adj =>
      Walk.cons h1 (Walk.cons (hq_adj q (List.mem_cons_self ..))
        (walkOfChain q.2 qs v h2 (fun r hr => hq_adj r (List.mem_cons_of_mem _ hr))))

private lemma support_walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (m : List (V × V)) (v : V) (hch : ChainLinks G u m v)
      (hq : ∀ q ∈ m, G.Adj q.1 q.2),
      (walkOfChain u m v hch hq).support = u :: (pairVerts m ++ [v])
  | _, [], _, _, _ => rfl
  | _, q :: qs, v, ⟨_, h2⟩, _ => by
      simp [walkOfChain, support_walkOfChain q.2 qs v h2, pairVerts_cons]

private lemma mem_edges_walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (m : List (V × V)) (v : V) (hch : ChainLinks G u m v)
      (hq : ∀ q ∈ m, G.Adj q.1 q.2) {p : V × V},
      p ∈ m → s(p.1, p.2) ∈ (walkOfChain u m v hch hq).edges
  | _, [], _, _, _, _, hp => by simp at hp
  | _, q :: qs, v, ⟨_, h2⟩, _, p, hp => by
      simp only [walkOfChain, Walk.edges_cons, List.mem_cons]
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_edges_walkOfChain q.2 qs v h2 _ hp'))

private lemma not_mem_edges_walkOfChain {V : Type*} {G : SimpleGraph V}
    (p₀ : V × V) (q₁ : V × V) (qs : List (V × V))
    (hch : ChainLinks G p₀.2 (q₁ :: qs) p₀.1)
    (hq : ∀ q ∈ q₁ :: qs, G.Adj q.1 q.2)
    (hnd : ((walkOfChain p₀.2 (q₁ :: qs) p₀.1 hch hq).support).Nodup) :
    s(p₀.1, p₀.2) ∉ (walkOfChain p₀.2 (q₁ :: qs) p₀.1 hch hq).edges := by
  have hnd_supp : (p₀.2 :: q₁.1 :: q₁.2 :: (pairVerts qs ++ [p₀.1])).Nodup := by
    have h := hnd
    rw [support_walkOfChain, pairVerts_cons] at h
    exact h
  rcases hch with ⟨h1, h2⟩
  rw [List.nodup_cons] at hnd_supp
  have hp02_not : p₀.2 ∉ q₁.1 :: q₁.2 :: (pairVerts qs ++ [p₀.1]) := hnd_supp.1
  have hq1_nd := List.nodup_cons.mp hnd_supp.2
  have hq1_ne_p01 : q₁.1 ≠ p₀.1 := by
    intro h
    apply hq1_nd.1
    rw [h]; simp
  simp only [walkOfChain, Walk.edges_cons, List.mem_cons, not_or]
  refine ⟨?_, ?_, ?_⟩
  · intro he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨hEq1, hEq2⟩ | ⟨hEq1, _⟩
    · exact hq1_ne_p01 (hEq1.trans hEq2).symm
    · exact hq1_ne_p01 hEq1.symm
  · intro he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨_, hEq2⟩ | ⟨_, hEq2⟩
    · exact hp02_not (by simp [hEq2])
    · exact hp02_not (by simp [hEq2])
  · intro he
    have hp2_in : p₀.2 ∈
        (walkOfChain q₁.2 qs p₀.1 h2 (fun r hr => hq r (List.mem_cons_of_mem _ hr))).support :=
      Walk.snd_mem_support_of_mem_edges _ he
    rw [support_walkOfChain] at hp2_in
    exact hp02_not (List.mem_cons_of_mem q₁.1 hp2_in)

private lemma card_cube_ge_four {d : ℕ} (hd : 2 ≤ d) : 4 ≤ Fintype.card (Cube d) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd

private theorem h1_proof :
    ∀ d : ℕ, 2 ≤ d → ∀ M : (hypercube d).Subgraph, M.IsMatching →
      (∃ P : (hypercube d).Subgraph, P.IsPerfectMatching ∧ M ≤ P) →
      ∃ (a : Fin d → Bool) (p : (hypercube d).Walk a a), p.IsHamiltonianCycle ∧
        ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  classical
  intro d hd M _ ⟨P, ⟨hPM, hPspan⟩, hMP⟩
  have hex : ∀ x : Cube d, ∃! y : Cube d, P.Adj x y := fun x => hPM (hPspan x)
  let f : Cube d → Cube d := fun x => (hex x).choose
  have hf_Padj : ∀ x : Cube d, P.Adj x (f x) := fun x => (hex x).choose_spec.1
  have hf_unique : ∀ {x y : Cube d}, P.Adj x y → f x = y :=
    fun hxy => ((hex _).choose_spec.2 _ hxy).symm
  have hf_Gadj : ∀ x : Cube d, (hypercube d).Adj x (f x) :=
    fun x => P.adj_sub (hf_Padj x)
  have hf_inv : Function.Involutive f :=
    fun x => hf_unique (hf_Padj x).symm
  have hf_ne : ∀ x : Cube d, f x ≠ x :=
    fun x h => (hypercube d).ne_of_adj (hf_Gadj x) h.symm
  obtain ⟨L, hL⟩ := fink_complete hd f hf_inv hf_ne
  rcases L with _ | ⟨p₀, ps⟩
  · exact False.elim (hL.nonempty rfl)
  have hp₀_f : f p₀.1 = p₀.2 := hL.f_eq p₀ (List.mem_cons_self ..)
  have hp₀_adj : (hypercube d).Adj p₀.1 p₀.2 := by rw [← hp₀_f]; exact hf_Gadj p₀.1
  have hps_adj : ∀ q ∈ ps, (hypercube d).Adj q.1 q.2 := by
    intro q hq
    rw [← hL.f_eq q (List.mem_cons_of_mem _ hq)]
    exact hf_Gadj q.1
  have hlinks : ChainLinks (hypercube d) p₀.2 ps p₀.1 := hL.links
  have hpv_len : (pairVerts (p₀ :: ps)).length = Fintype.card (Cube d) := by
    have htf : (pairVerts (p₀ :: ps)).toFinset = Finset.univ := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      exact hL.complete x
    rw [← List.toFinset_card_of_nodup hL.nodup, htf, Finset.card_univ]
  rcases ps with _ | ⟨q₁, qs'⟩
  · exfalso
    have hcard := card_cube_ge_four hd
    rw [← hpv_len] at hcard
    simp [pairVerts_cons] at hcard
  let wTail : (hypercube d).Walk p₀.2 p₀.1 :=
    walkOfChain p₀.2 (q₁ :: qs') p₀.1 hlinks hps_adj
  let W : (hypercube d).Walk p₀.1 p₀.1 := Walk.cons hp₀_adj wTail
  have hwTail_supp : wTail.support = p₀.2 :: (pairVerts (q₁ :: qs') ++ [p₀.1]) :=
    support_walkOfChain p₀.2 (q₁ :: qs') p₀.1 hlinks hps_adj
  have hwTail_nd : wTail.support.Nodup := by
    rw [hwTail_supp]
    have hnd := hL.nodup
    simp only [pairVerts_cons] at hnd ⊢
    have hperm : List.Perm (p₀.1 :: p₀.2 :: q₁.1 :: q₁.2 :: pairVerts qs')
        (p₀.2 :: (q₁.1 :: q₁.2 :: pairVerts qs' ++ [p₀.1])) := by
      change List.Perm ([p₀.1] ++ (p₀.2 :: q₁.1 :: q₁.2 :: pairVerts qs'))
        ((p₀.2 :: q₁.1 :: q₁.2 :: pairVerts qs') ++ [p₀.1])
      exact List.perm_append_comm
    exact hperm.nodup_iff.mp hnd
  have hwTail_path : wTail.IsPath := Walk.IsPath.mk' hwTail_nd
  have hnot_edge : s(p₀.1, p₀.2) ∉ wTail.edges :=
    not_mem_edges_walkOfChain p₀ q₁ qs' hlinks hps_adj hwTail_nd
  have hW_cycle : W.IsCycle := (Walk.cons_isCycle_iff wTail hp₀_adj).mpr ⟨hwTail_path, hnot_edge⟩
  have hW_len : W.length = Fintype.card (Cube d) := by
    have hsupp_len : W.support.length = W.length + 1 := Walk.length_support W
    have hW_supp : W.support = p₀.1 :: p₀.2 :: (pairVerts (q₁ :: qs') ++ [p₀.1]) := by
      simp [W, hwTail_supp]
    rw [hW_supp] at hsupp_len
    simp only [pairVerts_cons, List.length_cons, List.length_append, List.length_nil] at hsupp_len
    simp only [pairVerts_cons, List.length_cons] at hpv_len
    omega
  have hW_ham : W.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hW_cycle, hW_len⟩
  refine ⟨p₀.1, W, hW_ham, ?_⟩
  intro e heM
  have heP : e ∈ P.edgeSet := Subgraph.edgeSet_mono hMP heM
  induction e using Sym2.ind with
  | _ u v =>
    have huvP : P.Adj u v := heP
    have hfu : f u = v := hf_unique huvP
    obtain ⟨q, hq_mem, huq⟩ := mem_pairVerts_iff.mp (hL.complete u)
    have hfq : f q.1 = q.2 := hL.f_eq q hq_mem
    have he_eq : s(u, v) = s(q.1, q.2) := by
      rcases huq with rfl | rfl
      · rw [← hfu, hfq]
      · have hq1 : f q.2 = q.1 := by rw [← hfq, hf_inv]
        rw [← hfu, hq1, Sym2.eq_swap]
    rw [he_eq]
    rcases List.mem_cons.mp hq_mem with rfl | hq_ps
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _
        (mem_edges_walkOfChain p₀.2 (q₁ :: qs') p₀.1 hlinks hps_adj hq_ps)

end OMA.P_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H1

theorem OMA.solution : OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1.H1 :=
  OMA.P_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H1.h1_proof
