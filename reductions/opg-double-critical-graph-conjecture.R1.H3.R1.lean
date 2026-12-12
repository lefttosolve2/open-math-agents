import OMAReductions.R_opg_double_critical_graph_conjecture_R1

/-!
Reduction of `opg-double-critical-graph-conjecture.R1.H3` (`χ(G) ≥ 6`) by proving three
structural invariants of every non-complete double-critical graph and splitting off the
smallest open case `χ(G) = 6`.

We prove unconditionally that every non-complete finite double-critical graph `G` with
`χ(G) = k ≥ 6` satisfies:
1. Minimum degree bound `∀ v, k - 1 ≤ G.degree v` (a vertex of degree `≤ k - 2` extends a
   `(k - 2)`-colouring of `G - {u, v}` to a `(k - 1)`-colouring of `G`).
2. Clique-freeness `G.CliqueFree k` (a `k`-clique with an outgoing edge leaves a `(k - 1)`-clique
   in `G - {u, v}`, contradicting `χ(G - {u, v}) + 2 = k`).
3. Order lower bound `k + 2 ≤ Fintype.card V` (on `≤ k + 1` vertices, `K_k`-freeness and
   `δ(G) ≥ k - 1` yield a `(k - 1)`-colouring).

The remaining open frontier splits into `χ(G) = 6` (`H1`) and `χ(G) ≥ 7` (`H2`).
-/

namespace OMA.R_opg_double_critical_graph_conjecture_R1_H3_R1

open OMA.S_opg_double_critical_graph_conjecture SimpleGraph
open scoped Classical

private lemma chromaticNumber_eq_nat {V : Type} [Fintype V] (G : SimpleGraph V)
    (h6 : (6 : ℕ∞) ≤ G.chromaticNumber) :
    ∃ k : ℕ, 6 ≤ k ∧ G.chromaticNumber = (k : ℕ∞) := by
  have hcol : G.Colorable (Fintype.card V) :=
    ⟨⟨Fintype.equivFin V, fun h => (Fintype.equivFin V).injective.ne (G.ne_of_adj h)⟩⟩
  have hle : G.chromaticNumber ≤ (Fintype.card V : ℕ∞) := hcol.chromaticNumber_le
  have hne_top : G.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  refine ⟨G.chromaticNumber.toNat, ?_, ?_⟩
  · have hcast : ((G.chromaticNumber.toNat : ℕ) : ℕ∞) = G.chromaticNumber :=
      ENat.natCast_toNat hne_top
    exact ENat.natCast_le_natCast.mp (hcast.symm ▸ h6)
  · exact (ENat.natCast_toNat hne_top).symm

private lemma colorable_of_remove_edge {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hd : IsDoubleCritical G) (hchi : G.chromaticNumber = (k : ℕ∞)) (hk : 2 ≤ k)
    {u v : V} (huv : G.Adj u v) :
    (G.induce ({u, v} : Set V)ᶜ).Colorable (k - 2) := by
  have hsub := hd.2 u v huv
  rw [hchi] at hsub
  have hle : (G.induce ({u, v} : Set V)ᶜ).chromaticNumber ≤ ((k - 2 : ℕ) : ℕ∞) := by
    have hcast : ((k - 2 : ℕ) : ℕ∞) + 2 = (k : ℕ∞) := by
      norm_cast; omega
    rw [← hcast] at hsub
    exact le_of_eq (WithTop.add_right_cancel (by simp : (2 : ℕ∞) ≠ ⊤) hsub)
  exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hle

private lemma min_degree_ge {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hd : IsDoubleCritical G) (hchi : G.chromaticNumber = (k : ℕ∞)) (hk : 6 ≤ k) :
    ∀ v : V, k - 1 ≤ G.degree v := by
  intro v
  by_contra hlt
  have hdeg : G.degree v ≤ k - 2 := by omega
  have hex_adj : ∃ u : V, G.Adj v u := by
    by_contra hno
    push Not at hno
    have hcard1 : Fintype.card V ≤ 1 := by
      by_contra hgt
      have hne : ∃ w : V, w ≠ v := by
        by_contra hall
        push Not at hall
        have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
        omega
      obtain ⟨w, hw⟩ := hne
      obtain ⟨p⟩ := hd.1.preconnected v w
      cases p with
      | nil => exact hw rfl
      | cons hadj _ => exact hno _ hadj
    have hcol1 : G.Colorable 1 :=
      ⟨⟨fun _ => 0, fun {a b} h => by
        exact absurd (Fintype.card_le_one_iff.mp hcard1 a b) (G.ne_of_adj h)⟩⟩
    have hle1 : G.chromaticNumber ≤ ((1 : ℕ) : ℕ∞) := hcol1.chromaticNumber_le
    rw [hchi] at hle1
    have : k ≤ 1 := ENat.natCast_le_natCast.mp hle1
    omega
  obtain ⟨u, hvu⟩ := hex_adj
  obtain ⟨f⟩ := colorable_of_remove_edge hd hchi (by omega) hvu
  let S : Finset V := (G.neighborFinset v).erase u
  have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hvu
  have hScard : S.card ≤ k - 3 := by
    have h1 : S.card + 1 = (G.neighborFinset v).card := Finset.card_erase_add_one hu_mem
    rw [G.card_neighborFinset_eq_degree] at h1
    omega
  let used : Finset (Fin (k - 2)) :=
    S.attach.image (fun x => f ⟨x.1, by
      have hx_er := Finset.mem_erase.mp x.2
      have hxv : x.1 ≠ v := (G.ne_of_adj ((G.mem_neighborFinset v x.1).mp hx_er.2)).symm
      simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hxv, hx_er.1]⟩)
  have hused_lt : used.card < Fintype.card (Fin (k - 2)) := by
    calc
      used.card ≤ S.attach.card := Finset.card_image_le
      _ = S.card := Finset.card_attach
      _ ≤ k - 3 := hScard
      _ < k - 2 := by omega
      _ = Fintype.card (Fin (k - 2)) := by simp
  have hex_free : ∃ c : Fin (k - 2), c ∉ used := by
    by_contra hall
    push Not at hall
    have : Finset.univ ⊆ used := fun c _ => hall c
    have hle := Finset.card_le_card this
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨cv, hcv⟩ := hex_free
  let col : V → Fin (k - 1) := fun x =>
    if hx : x = u then ⟨k - 2, by omega⟩
    else if hxv : x = v then ⟨cv.val, by omega⟩
    else ⟨(f ⟨x, by simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hx, hxv]⟩).val,
      by omega⟩
  have hcol_valid : ∀ a b, G.Adj a b → col a ≠ col b := by
    intro a b hab
    by_cases hau : a = u
    · subst hau
      have hbu : b ≠ a := (G.ne_of_adj hab).symm
      by_cases hbv : b = v
      · subst hbv
        simp only [col, dif_neg hbu, dite_true]
        intro hEq
        have hv1 := congrArg Fin.val hEq
        dsimp only at hv1
        have hcv_lt := cv.isLt
        omega
      · simp only [col, dif_neg hbu, dif_neg hbv, dite_true]
        intro hEq
        have hv1 := congrArg Fin.val hEq
        dsimp only at hv1
        have hltf := (f ⟨b, by simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hbu, hbv]⟩).isLt
        omega
    · by_cases hbu : b = u
      · subst hbu
        by_cases hav : a = v
        · subst hav
          simp only [col, dif_neg hau, dite_true]
          intro hEq
          have hv1 := congrArg Fin.val hEq
          dsimp only at hv1
          have hcv_lt := cv.isLt
          omega
        · simp only [col, dif_neg hau, dif_neg hav, dite_true]
          intro hEq
          have hv1 := congrArg Fin.val hEq
          dsimp only at hv1
          have hltf := (f ⟨a, by simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hau, hav]⟩).isLt
          omega
      · by_cases hav : a = v
        · subst hav
          have hbv : b ≠ a := (G.ne_of_adj hab).symm
          simp only [col, dif_neg hau, dif_neg hbu, dif_neg hbv, dite_true]
          intro hEq
          have hval : cv = f ⟨b, by simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hbu, hbv]⟩ :=
            Fin.ext (by simpa using congrArg Fin.val hEq)
          have hbS : b ∈ S := Finset.mem_erase.mpr ⟨hbu, (G.mem_neighborFinset a b).mpr hab⟩
          exact hcv (Finset.mem_image.mpr ⟨⟨b, hbS⟩, Finset.mem_attach _ _, hval.symm⟩)
        · by_cases hbv : b = v
          · subst hbv
            simp only [col, dif_neg hau, dif_neg hav, dif_neg hbu, dite_true]
            intro hEq
            have hval : f ⟨a, by simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hau, hav]⟩ = cv :=
              Fin.ext (by simpa using congrArg Fin.val hEq)
            have haS : a ∈ S := Finset.mem_erase.mpr ⟨hau, (G.mem_neighborFinset b a).mpr hab.symm⟩
            exact hcv (Finset.mem_image.mpr ⟨⟨a, haS⟩, Finset.mem_attach _ _, hval⟩)
          · simp only [col, dif_neg hau, dif_neg hav, dif_neg hbu, dif_neg hbv]
            intro hEq
            have hval : f ⟨a, by simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hau, hav]⟩ =
                f ⟨b, by simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hbu, hbv]⟩ :=
              Fin.ext (by simpa using congrArg Fin.val hEq)
            exact f.valid (show (G.induce ({v, u} : Set V)ᶜ).Adj
              ⟨a, by simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hau, hav]⟩
              ⟨b, by simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hbu, hbv]⟩ from hab) hval
  have hcolk : G.Colorable (k - 1) := ⟨⟨col, fun h => hcol_valid _ _ h⟩⟩
  have hle : G.chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞) := hcolk.chromaticNumber_le
  rw [hchi] at hle
  have : k ≤ k - 1 := ENat.natCast_le_natCast.mp hle
  omega

private lemma cliqueFree_of_ne_top {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hd : IsDoubleCritical G) (hchi : G.chromaticNumber = (k : ℕ∞)) (hk : 6 ≤ k)
    (hne_top : G ≠ ⊤) : G.CliqueFree k := by
  intro S hS
  have hS_not_univ : S ≠ Finset.univ := by
    intro hEq
    apply hne_top
    ext a b
    simp only [top_adj]
    constructor
    · exact fun h => G.ne_of_adj h
    · intro hab
      exact hS.1 (hEq.symm ▸ Finset.mem_univ a) (hEq.symm ▸ Finset.mem_univ b) hab
  have hex_out : ∃ w : V, w ∉ S := by
    by_contra hall
    push Not at hall
    exact hS_not_univ (Finset.eq_univ_iff_forall.mpr hall)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS.2]; omega)
  obtain ⟨u₀, hu₀⟩ := hS_ne
  obtain ⟨w₀, hw₀⟩ := hex_out
  obtain ⟨p⟩ := hd.1.preconnected u₀ w₀
  have hex_cross : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
    clear hS hne_top hS_not_univ
    induction p with
    | nil => exact absurd hu₀ hw₀
    | @cons a b c hab p' ih =>
      by_cases hb : b ∈ S
      · exact ih hb hw₀
      · exact ⟨a, hu₀, b, hb, hab⟩
  obtain ⟨u, huS, v, hvS, huv⟩ := hex_cross
  obtain ⟨f⟩ := colorable_of_remove_edge hd hchi (by omega) huv
  let T : Finset {x : V // x ∈ ({u, v} : Set V)ᶜ} :=
    (S.erase u).attach.image (fun x => ⟨x.1, by
      have hx_er := Finset.mem_erase.mp x.2
      have hxv : x.1 ≠ v := fun hEq => hvS (hEq ▸ hx_er.2)
      simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hx_er.1, hxv]⟩)
  have hTcard : T.card = k - 1 := by
    have hinj : Function.Injective (fun x : {x // x ∈ S.erase u} =>
        (⟨x.1, by
          have hx_er := Finset.mem_erase.mp x.2
          have hxv : x.1 ≠ v := fun hEq => hvS (hEq ▸ hx_er.2)
          simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hx_er.1, hxv]⟩ :
          {x : V // x ∈ ({u, v} : Set V)ᶜ})) := by
      intro a b h
      exact Subtype.ext (congrArg (Subtype.val : {x : V // x ∈ ({u, v} : Set V)ᶜ} → V) h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_erase_of_mem huS, hS.2]
  have hfinj : Set.InjOn f (T : Set {x : V // x ∈ ({u, v} : Set V)ᶜ}) := by
    intro a ha b hb hEq
    by_contra hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    have hxy_ne : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hxS : x.1 ∈ S := Finset.mem_of_mem_erase x.2
    have hyS : y.1 ∈ S := Finset.mem_of_mem_erase y.2
    have hadj : (G.induce ({u, v} : Set V)ᶜ).Adj
        ⟨x.1, by
          have hx_er := Finset.mem_erase.mp x.2
          have hxv : x.1 ≠ v := fun hEq => hvS (hEq ▸ hx_er.2)
          simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hx_er.1, hxv]⟩
        ⟨y.1, by
          have hy_er := Finset.mem_erase.mp y.2
          have hyv : y.1 ≠ v := fun hEq => hvS (hEq ▸ hy_er.2)
          simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hy_er.1, hyv]⟩ :=
      hS.1 hxS hyS hxy_ne
    exact f.valid hadj hEq
  have hle : T.card ≤ Fintype.card (Fin (k - 2)) := by
    calc
      T.card = (T.image f).card := (Finset.card_image_of_injOn hfinj).symm
      _ ≤ (Finset.univ : Finset (Fin (k - 2))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Fin (k - 2)) := Finset.card_univ
  simp only [Fintype.card_fin, hTcard] at hle
  omega

private lemma card_ge_add_two {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hchi : G.chromaticNumber = (k : ℕ∞)) (hk : 6 ≤ k)
    (hdeg : ∀ v : V, k - 1 ≤ G.degree v) (hcf : G.CliqueFree k) (hne_top : G ≠ ⊤) :
    k + 2 ≤ Fintype.card V := by
  have hex_nonedge : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra hall
    push Not at hall
    apply hne_top
    ext a b
    simp only [top_adj]
    exact ⟨fun h => G.ne_of_adj h, hall a b⟩
  obtain ⟨a, b, hab, hnab⟩ := hex_nonedge
  have hle_col : ∀ (m : ℕ), G.Colorable m → k ≤ m := by
    intro m hm
    have h := hm.chromaticNumber_le
    rw [hchi] at h
    exact ENat.natCast_le_natCast.mp h
  have hcard_gt_k : k < Fintype.card V := by
    by_contra hle
    have hle' : Fintype.card V ≤ k := by omega
    let S : Finset V := Finset.univ.erase b
    have hScard : S.card ≤ k - 1 := by
      have h1 : S.card + 1 = Fintype.card V := by
        simpa [S] using Finset.card_erase_add_one (Finset.mem_univ b)
      omega
    have hcardS : Fintype.card S = S.card := Fintype.card_coe S
    let eS := Fintype.equivFin S
    have haS : a ∈ S := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
    let col : V → Fin (k - 1) := fun x =>
      if hx : x ∈ S then ⟨(eS ⟨x, hx⟩).val, by
        have := (eS ⟨x, hx⟩).isLt; omega⟩
      else ⟨(eS ⟨a, haS⟩).val, by
        have := (eS ⟨a, haS⟩).isLt; omega⟩
    have hvalid : ∀ x y, G.Adj x y → col x ≠ col y := by
      intro x y hxy
      by_cases hx : x ∈ S
      · by_cases hy : y ∈ S
        · simp only [col, dif_pos hx, dif_pos hy]
          intro hEq
          have hval : (eS ⟨x, hx⟩).val = (eS ⟨y, hy⟩).val := congrArg (Fin.val : Fin (k - 1) → ℕ) hEq
          have := eS.injective (Fin.ext hval)
          exact G.ne_of_adj hxy (congrArg Subtype.val this)
        · have hyb : y = b := by
            by_contra hne; exact hy (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
          subst hyb
          simp only [col, dif_pos hx, dif_neg hy]
          intro hEq
          have hval : (eS ⟨x, hx⟩).val = (eS ⟨a, haS⟩).val := congrArg (Fin.val : Fin (k - 1) → ℕ) hEq
          have := eS.injective (Fin.ext hval)
          have hxa : x = a := congrArg Subtype.val this
          exact hnab (hxa ▸ hxy)
      · have hxb : x = b := by
          by_contra hne; exact hx (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
        subst hxb
        have hy : y ∈ S := Finset.mem_erase.mpr ⟨(G.ne_of_adj hxy).symm, Finset.mem_univ y⟩
        simp only [col, dif_neg hx, dif_pos hy]
        intro hEq
        have hval : (eS ⟨a, haS⟩).val = (eS ⟨y, hy⟩).val := congrArg (Fin.val : Fin (k - 1) → ℕ) hEq
        have := eS.injective (Fin.ext hval)
        have hya : a = y := congrArg Subtype.val this
        exact hnab (hya ▸ hxy.symm)
    have := hle_col (k - 1) ⟨⟨col, fun h => hvalid _ _ h⟩⟩
    omega
  by_contra hlt
  have hcard_eq : Fintype.card V = k + 1 := by omega
  let U : Finset V := Finset.univ.erase a
  have hUcard : U.card = k := by
    have h1 : U.card + 1 = Fintype.card V := by
      simpa [U] using Finset.card_erase_add_one (Finset.mem_univ a)
    omega
  have hnot_clique : ¬ G.IsNClique k U := hcf U
  have hex_nonedge_U : ∃ c ∈ U, ∃ d ∈ U, c ≠ d ∧ ¬ G.Adj c d := by
    by_contra hall
    push Not at hall
    exact hnot_clique ⟨fun x hx y hy hxy => hall x hx y hy hxy, hUcard⟩
  obtain ⟨c, hcU, d, hdU, hcd, hncd⟩ := hex_nonedge_U
  have hca : c ≠ a := (Finset.mem_erase.mp hcU).1
  have hda : d ≠ a := (Finset.mem_erase.mp hdU).1
  by_cases hbc : b = c
  · subst hbc
    have hsub : G.neighborFinset b ⊆ ((Finset.univ.erase b).erase a).erase d := by
      intro x hx
      have hbx := (G.mem_neighborFinset b x).mp hx
      refine Finset.mem_erase.mpr ⟨fun hEq => hncd (hEq ▸ hbx), ?_⟩
      refine Finset.mem_erase.mpr ⟨fun hEq => hnab (hEq ▸ hbx.symm), ?_⟩
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hbx).symm, Finset.mem_univ x⟩
    have hle_deg := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hda, Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_univ d⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, hcard_eq] at hle_deg
    have := hdeg b
    omega
  · by_cases hbd : b = d
    · subst hbd
      have hsub : G.neighborFinset b ⊆ ((Finset.univ.erase b).erase a).erase c := by
        intro x hx
        have hbx := (G.mem_neighborFinset b x).mp hx
        refine Finset.mem_erase.mpr ⟨fun hEq => hncd (hEq ▸ hbx.symm), ?_⟩
        refine Finset.mem_erase.mpr ⟨fun hEq => hnab (hEq ▸ hbx.symm), ?_⟩
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hbx).symm, Finset.mem_univ x⟩
      have hle_deg := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hca, Finset.mem_erase.mpr ⟨hcd, Finset.mem_univ c⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
        Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, hcard_eq] at hle_deg
      have := hdeg b
      omega
    · let R : Finset V := (Finset.univ.erase b).erase d
      have hRcard : R.card = k - 1 := by
        have hd_mem : d ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨Ne.symm hbd, Finset.mem_univ d⟩
        rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem (Finset.mem_univ b),
          Finset.card_univ, hcard_eq]
        omega
      let eR := Fintype.equivFinOfCardEq (show Fintype.card R = k - 1 by rw [Fintype.card_coe, hRcard])
      have haR : a ∈ R := Finset.mem_erase.mpr ⟨hda.symm, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩⟩
      have hcR : c ∈ R := Finset.mem_erase.mpr ⟨hcd, Finset.mem_erase.mpr ⟨Ne.symm hbc, Finset.mem_univ c⟩⟩
      let rep : V → R := fun x =>
        if hx : x ∈ R then ⟨x, hx⟩
        else if x = b then ⟨a, haR⟩
        else ⟨c, hcR⟩
      have hrep_inj_adj : ∀ x y, G.Adj x y → rep x ≠ rep y := by
        intro x y hxy hEq
        have hval := congrArg Subtype.val hEq
        have hdb : d ≠ b := Ne.symm hbd
        have hnotR : ∀ z, z ∉ R → z = b ∨ z = d := by
          intro z hz
          by_contra h
          push Not at h
          exact hz (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ z⟩⟩)
        by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
        · simp only [rep, dif_pos hx, dif_pos hy] at hval
          exact G.ne_of_adj hxy hval
        · rcases hnotR y hy with hyb | hyd
          · subst hyb
            simp only [rep, dif_pos hx, dif_neg hy, ite_true] at hval
            rw [hval] at hxy
            exact hnab hxy
          · subst hyd
            simp only [rep, dif_pos hx, dif_neg hy, if_neg hdb] at hval
            rw [hval] at hxy
            exact hncd hxy
        · rcases hnotR x hx with hxb | hxd
          · subst hxb
            simp only [rep, dif_neg hx, dif_pos hy, ite_true] at hval
            rw [← hval] at hxy
            exact hnab hxy.symm
          · subst hxd
            simp only [rep, dif_neg hx, dif_pos hy, if_neg hdb] at hval
            rw [← hval] at hxy
            exact hncd hxy.symm
        · rcases hnotR x hx with hxb | hxd <;> rcases hnotR y hy with hyb | hyd
          · subst hxb; subst hyb; exact G.ne_of_adj hxy rfl
          · subst hxb; subst hyd
            simp only [rep, dif_neg hx, dif_neg hy, ite_true, if_neg hdb] at hval
            exact hca hval.symm
          · subst hxd; subst hyb
            simp only [rep, dif_neg hx, dif_neg hy, ite_true, if_neg hdb] at hval
            exact hca hval
          · subst hxd; subst hyd; exact G.ne_of_adj hxy rfl
      have := hle_col (k - 1) ⟨⟨fun x => eR (rep x), fun h => eR.injective.ne (hrep_inj_adj _ _ h)⟩⟩
      omega

/-- The smallest open case `χ(G) = 6`, equipped with `K_6`-freeness, minimum degree at least
`5`, and at least `8` vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsDoubleCritical G →
    G.chromaticNumber = 6 → G.CliqueFree 6 →
    (∀ v : V, 5 ≤ G.degree v) → 8 ≤ Fintype.card V → G = ⊤

/-- Higher chromatic numbers `χ(G) = k ≥ 7`, equipped with `K_k`-freeness, minimum degree at
least `k - 1`, and at least `k + 2` vertices. -/
def H2 : Prop :=
  ∀ (k : ℕ), 7 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsDoubleCritical G →
    G.chromaticNumber = (k : ℕ∞) → G.CliqueFree k →
    (∀ v : V, k - 1 ≤ G.degree v) → k + 2 ≤ Fintype.card V → G = ⊤

theorem main : H1 → H2 → OMA.R_opg_double_critical_graph_conjecture_R1.H3 := by
  intro h6 h7 V _ G hd hge
  by_contra hne_top
  obtain ⟨k, hk6, hchi⟩ := chromaticNumber_eq_nat G hge
  have hdeg := min_degree_ge hd hchi hk6
  have hcf := cliqueFree_of_ne_top hd hchi hk6 hne_top
  have hcard := card_ge_add_two hchi hk6 hdeg hcf hne_top
  rcases eq_or_lt_of_le hk6 with rfl | hk7
  · exact hne_top (h6 V G hd hchi hcf hdeg hcard)
  · exact hne_top (h7 k hk7 V G hd hchi hcf hdeg hcard)

end OMA.R_opg_double_critical_graph_conjecture_R1_H3_R1
