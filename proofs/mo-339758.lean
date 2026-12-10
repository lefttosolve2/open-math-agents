import OMAStatements.S_mo_339758

open OMA.S_mo_339758

namespace OMA.P_mo_339758
open Set
open scoped Classical

def HS (a b c : Plane) (r : ℝ) : Set ℝ := {t | hit a b c r t}

lemma HS_sub (a b c : Plane) (r : ℝ) : HS a b c r ⊆ Icc 0 1 := fun _ h => h.1

lemma HS_oc (a b c : Plane) (r : ℝ) : (HS a b c r).OrdConnected := by
  have h : Convex ℝ (HS a b c r) :=
    (convex_Icc (0:ℝ) 1).inter ((convex_closedBall c r).affine_preimage (AffineMap.lineMap a b))
  exact convex_iff_ordConnected.1 h

lemma sInf_mem_Icc (S : Set ℝ) (hS : S ⊆ Icc 0 1) : sInf S ∈ Icc (0:ℝ) 1 := by
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · subst h; simp
  · exact ⟨le_csInf ⟨x, hx⟩ fun y hy => (hS hy).1,
      (csInf_le ⟨0, fun y hy => (hS hy).1⟩ hx).trans (hS hx).2⟩

lemma sSup_mem_Icc (S : Set ℝ) (hS : S ⊆ Icc 0 1) : sSup S ∈ Icc (0:ℝ) 1 := by
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · subst h; simp
  · exact ⟨(hS hx).1.trans (le_csSup ⟨1, fun y hy => (hS hy).2⟩ hx),
      csSup_le ⟨x, hx⟩ fun y hy => (hS hy).2⟩

lemma key (S : Set ℝ) (hc : S.OrdConnected) (hS : S ⊆ Icc 0 1) {p q x y : ℝ}
    (hx : x ∈ Ioo p q) (hy : y ∈ Ioo p q) (hl : sInf S ∉ Ioo p q) (hr : sSup S ∉ Ioo p q)
    (hxS : x ∈ S) : y ∈ S := by
  have hb : BddBelow S := ⟨0, fun z hz => (hS hz).1⟩
  have ha : BddAbove S := ⟨1, fun z hz => (hS hz).2⟩
  have h1 : sInf S ≤ x := csInf_le hb hxS
  have h2 : x ≤ sSup S := le_csSup ha hxS
  have h3 : sInf S < y := by
    by_contra h
    push_neg at h
    exact hl ⟨lt_of_lt_of_le hy.1 h, lt_of_le_of_lt h1 hx.2⟩
  have h4 : y < sSup S := by
    by_contra h
    push_neg at h
    exact hr ⟨lt_of_lt_of_le hx.1 h2, lt_of_le_of_lt h hy.2⟩
  obtain ⟨u, huS, hu⟩ := exists_lt_of_csInf_lt ⟨x, hxS⟩ h3
  obtain ⟨v, hvS, hv⟩ := exists_lt_of_lt_csSup ⟨x, hxS⟩ h4
  exact hc.out huS hvS ⟨hu.le, hv.le⟩

noncomputable def EE {m : ℕ} (a b : Plane) (center : Fin m → Plane) (r : Fin m → ℝ) :
    Finset ℝ :=
  (Finset.univ.image fun j => sInf (HS a b (center j) (r j))) ∪
    (Finset.univ.image fun j => sSup (HS a b (center j) (r j))) ∪ {0, 1}

noncomputable def nxt (E : Finset ℝ) (e : ℝ) : ℝ :=
  if h : (E.filter (fun x => e < x)).Nonempty then (E.filter (fun x => e < x)).min' h else 0

noncomputable def smp (E : Finset ℝ) : Finset ℝ :=
  E ∪ (E.erase 1).image (fun e => (e + nxt E e) / 2)

lemma EE_card {m : ℕ} (a b : Plane) (center : Fin m → Plane) (r : Fin m → ℝ) :
    (EE a b center r).card ≤ 2 * m + 2 := by
  unfold EE
  have h1 := Finset.card_union_le
    ((Finset.univ.image fun j => sInf (HS a b (center j) (r j))) ∪
      (Finset.univ.image fun j => sSup (HS a b (center j) (r j)))) ({0, 1} : Finset ℝ)
  have h2 := Finset.card_union_le
    (Finset.univ.image fun j => sInf (HS a b (center j) (r j)))
    (Finset.univ.image fun j => sSup (HS a b (center j) (r j)))
  have h3 : (Finset.univ.image fun j => sInf (HS a b (center j) (r j))).card ≤ m :=
    Finset.card_image_le.trans (by simp)
  have h4 : (Finset.univ.image fun j => sSup (HS a b (center j) (r j))).card ≤ m :=
    Finset.card_image_le.trans (by simp)
  have h5 : ({0, 1} : Finset ℝ).card ≤ 2 := Finset.card_le_two
  omega

lemma EE_sub {m : ℕ} (a b : Plane) (center : Fin m → Plane) (r : Fin m → ℝ) :
    ∀ x ∈ EE a b center r, x ∈ Icc (0:ℝ) 1 := by
  intro x hx
  unfold EE at hx
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | rfl | rfl
  · exact sInf_mem_Icc _ (HS_sub _ _ _ _)
  · exact sSup_mem_Icc _ (HS_sub _ _ _ _)
  · simp
  · simp

lemma EE_zero {m : ℕ} (a b : Plane) (center : Fin m → Plane) (r : Fin m → ℝ) :
    (0:ℝ) ∈ EE a b center r := by
  unfold EE; simp

lemma EE_one {m : ℕ} (a b : Plane) (center : Fin m → Plane) (r : Fin m → ℝ) :
    (1:ℝ) ∈ EE a b center r := by
  unfold EE; simp

lemma nxt_mem (E : Finset ℝ) (hE : ∀ x ∈ E, x ∈ Icc (0:ℝ) 1) (e : ℝ) : nxt E e ∈ Icc (0:ℝ) 1 := by
  unfold nxt
  split_ifs with h
  · exact hE _ (Finset.mem_filter.1 (Finset.min'_mem _ h)).1
  · simp

lemma smp_card (E : Finset ℝ) (h1 : (1:ℝ) ∈ E) : (smp E).card ≤ 2 * E.card - 1 := by
  unfold smp
  have a1 := Finset.card_union_le E ((E.erase 1).image (fun e => (e + nxt E e) / 2))
  have a2 : ((E.erase 1).image (fun e => (e + nxt E e) / 2)).card ≤ (E.erase 1).card :=
    Finset.card_image_le
  have a3 := Finset.card_erase_of_mem h1
  have a4 : 1 ≤ E.card := Finset.card_pos.2 ⟨1, h1⟩
  omega

lemma smp_sub (E : Finset ℝ) (hE : ∀ x ∈ E, x ∈ Icc (0:ℝ) 1) : ∀ t ∈ smp E, t ∈ Icc (0:ℝ) 1 := by
  intro t ht
  unfold smp at ht
  rcases Finset.mem_union.1 ht with h | h
  · exact hE t h
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
    have h1 := hE e (Finset.mem_of_mem_erase he)
    have h2 := nxt_mem E hE e
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma gap (E : Finset ℝ) (hE : ∀ x ∈ E, x ∈ Icc (0:ℝ) 1) (h0 : (0:ℝ) ∈ E) (h1 : (1:ℝ) ∈ E)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hts : t ∉ smp E) :
    ∃ p q, t ∈ Ioo p q ∧ (p + q) / 2 ∈ Ioo p q ∧ (p + q) / 2 ∈ smp E ∧ ∀ x ∈ E, x ∉ Ioo p q := by
  have htE : t ∉ E := fun h => hts (Finset.mem_union_left _ h)
  have hL : (E.filter (fun x => x ≤ t)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, ht.1⟩⟩
  set p := (E.filter (fun x => x ≤ t)).max' hL with hp
  have hpm := Finset.mem_filter.1 (Finset.max'_mem _ hL)
  rw [← hp] at hpm
  have hpt : p < t := lt_of_le_of_ne hpm.2 (fun h => htE (h ▸ hpm.1))
  have hp1 : p ≠ 1 := fun h => by linarith [ht.2]
  have hF : (E.filter (fun x => p < x)).Nonempty := ⟨1, Finset.mem_filter.2 ⟨h1, by linarith [ht.2]⟩⟩
  have hq : nxt E p = (E.filter (fun x => p < x)).min' hF := by
    unfold nxt; rw [dif_pos hF]
  set q := nxt E p with hqdef
  have hqm := Finset.mem_filter.1 (Finset.min'_mem _ hF)
  rw [← hq] at hqm
  have htq : t < q := by
    by_contra h
    push_neg at h
    have : q ≤ p := Finset.le_max' _ q (Finset.mem_filter.2 ⟨hqm.1, h⟩)
    linarith [hqm.2]
  refine ⟨p, q, ⟨hpt, htq⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · unfold smp
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, Finset.mem_erase.2 ⟨hp1, hpm.1⟩, rfl⟩)
  · intro x hx hxi
    have : q ≤ x := by
      rw [hq]; exact Finset.min'_le _ x (Finset.mem_filter.2 ⟨hx, hxi.1⟩)
    linarith [hxi.2]

end OMA.P_mo_339758

open OMA.P_mo_339758 in
theorem OMA.solution : type_of% @OMA.S_mo_339758.main := by
  intro k m a b center r
  classical
  let E : Fin k → Finset ℝ := fun i => EE (a i) (b i) center r
  have hE : ∀ i, ∀ x ∈ E i, x ∈ Set.Icc (0:ℝ) 1 := fun i => EE_sub _ _ _ _
  have hiff : ∀ chosen, preserves a b center r chosen ↔
      passes a b center r (fun i => smp (E i)) chosen := by
    intro chosen
    constructor
    · intro hp i t _ hex
      exact hp i t hex
    · intro hps i t ⟨j0, hj0⟩
      by_cases hts : t ∈ smp (E i)
      · exact hps i t hts ⟨j0, hj0⟩
      obtain ⟨p, q, htI, hsI, hsS, hno⟩ :=
        gap (E i) (hE i) (EE_zero _ _ _ _) (EE_one _ _ _ _) hj0.1 hts
      have hl : ∀ j, sInf (HS (a i) (b i) (center j) (r j)) ∉ Set.Ioo p q := fun j =>
        hno _ (by
          show _ ∈ EE (a i) (b i) center r
          unfold EE; simp)
      have hr : ∀ j, sSup (HS (a i) (b i) (center j) (r j)) ∉ Set.Ioo p q := fun j =>
        hno _ (by
          show _ ∈ EE (a i) (b i) center r
          unfold EE; simp)
      have hs0 : (p + q) / 2 ∈ HS (a i) (b i) (center j0) (r j0) :=
        key _ (HS_oc _ _ _ _) (HS_sub _ _ _ _) htI hsI (hl j0) (hr j0) hj0
      obtain ⟨j, hjc, hj⟩ := hps i _ hsS ⟨j0, hs0⟩
      exact ⟨j, hjc, key _ (HS_oc _ _ _ _) (HS_sub _ _ _ _) hsI htI (hl j) (hr j) hj⟩
  refine ⟨fun i => smp (E i), fun i => ⟨?_, smp_sub _ (hE i)⟩, hiff, ?_⟩
  · have h1 := smp_card (E i) (EE_one _ _ _ _)
    have h2 := EE_card (a i) (b i) center r
    show (smp (E i)).card ≤ 4 * m + 3
    have : (E i).card ≤ 2 * m + 2 := h2
    omega
  · have hne : (Finset.univ.filter (fun c : Finset (Fin m) => preserves a b center r c)).Nonempty :=
      ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun i t ⟨j, hj⟩ => ⟨j, Finset.mem_univ _, hj⟩⟩⟩
    obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image _ Finset.card hne
    exact ⟨c, (hiff c).1 (Finset.mem_filter.1 hc).2,
      fun o ho => hmin o (Finset.mem_filter.2 ⟨Finset.mem_univ _, ho⟩)⟩
