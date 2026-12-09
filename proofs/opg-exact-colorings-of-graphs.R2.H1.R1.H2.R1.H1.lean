import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1_H2_R1

/-!
Proof of `opg-exact-colorings-of-graphs.R2.H1.R1.H2.R1.H1`.

We generalize `graphSides` via `transfer` to `graphSidesPlus`, adding two optional
zero-drop colors: one on all pairs of distinct vertices in the right part `Fin b`
(present whenever `|T| ≥ 2`) and one on all non-edges of the graph `adj` on `Fin a`
(present whenever `S` contains a non-edge, automatic for `|S| ≥ 3` when `adj` is
triangle-free). Combining 11 small 4- and 5-vertex graphs with these zero-drop
shifts covers all 60 residue classes of `(c - 1) mod 60` whenever `c - m ≥ 24` or
`c - m = 12 ∧ c ≥ 35`, leaving only 8 finite pairs `(c, c - 12)` (`27 ≤ c ≤ 34`),
which are discharged directly from the `twoSides` and `splitSides` hypotheses.
-/

open scoped Sym2
open Finset
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1_H2_R1

namespace OMA.Proof_opg_exact_colorings_of_graphs_R2_H1_R1_H2_R1_H1

private def edgeSet {a : ℕ} (adj : Fin a → Fin a → Bool) : Finset (Fin a × Fin a) :=
  (univ ×ˢ univ).filter fun p => p.1.val < p.2.val ∧ adj p.1 p.2 = true

private def dropVal {a r : ℕ} (adj : Fin a → Fin a → Bool) (left : Fin a → Option (Fin r))
    (S : Finset (Fin a)) : ℕ :=
  ((edgeSet adj).card - ((edgeSet adj).filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card) +
    (r - (S.image left).eraseNone.card)

private theorem graphSidesPlus {a b r s c m : ℕ} (hasB hasN : Bool) (hn : a + b ≤ 2 * c)
    (adj : Fin a → Fin a → Bool)
    (hsym : ∀ i j, adj i j = adj j i)
    (hc : c = (edgeSet adj).card + a * b + (r + s) +
      (if hasB then 1 else 0) + (if hasN then 1 else 0) + 1)
    (left : Fin a → Option (Fin r)) (right : Fin b → Option (Fin s))
    (lf : (univ.image left).eraseNone = univ) (rf : (univ.image right).eraseNone = univ)
    (hB : hasB = true → 2 ≤ b)
    (hN : hasN = true → ∃ i j : Fin a, i ≠ j ∧ adj i j = false)
    (ok : ∀ (S : Finset (Fin a)) (T : Finset (Fin b)),
      ((edgeSet adj).filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card +
      S.card * T.card + ((S.image left).eraseNone.card + (T.image right).eraseNone.card) +
      (if hasB = true ∧ 2 ≤ T.card then 1 else 0) +
      (if hasN = true ∧ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ adj i j = false then 1 else 0) + 1 ≠ m) :
    ¬ P c m := by
  classical
  let E := edgeSet adj
  have hcardC : Fintype.card
      (Option (((↥E ⊕ (Fin a × Fin b)) ⊕ (Fin r ⊕ Fin s)) ⊕
        (Fin (if hasB then 1 else 0) ⊕ Fin (if hasN then 1 else 0)))) = c := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, Fintype.card_prod,
      Fintype.card_fin, E]
    omega
  let leftColor (i : Fin a) :
      Option (((↥E ⊕ (Fin a × Fin b)) ⊕ (Fin r ⊕ Fin s)) ⊕
        (Fin (if hasB then 1 else 0) ⊕ Fin (if hasN then 1 else 0))) :=
    (left i).map fun z => .inl (.inr (.inl z))
  let rightColor (j : Fin b) :
      Option (((↥E ⊕ (Fin a × Fin b)) ⊕ (Fin r ⊕ Fin s)) ⊕
        (Fin (if hasB then 1 else 0) ⊕ Fin (if hasN then 1 else 0))) :=
    (right j).map fun z => .inl (.inr (.inr z))
  let innerColor (i j : Fin a) :
      Option (((↥E ⊕ (Fin a × Fin b)) ⊕ (Fin r ⊕ Fin s)) ⊕
        (Fin (if hasB then 1 else 0) ⊕ Fin (if hasN then 1 else 0))) :=
    if h1 : i.val < j.val ∧ adj i j = true then
      some (.inl (.inl (.inl ⟨(i, j), mem_filter.mpr ⟨mem_univ _, h1⟩⟩)))
    else if h2 : j.val < i.val ∧ adj j i = true then
      some (.inl (.inl (.inl ⟨(j, i), mem_filter.mpr ⟨mem_univ _, h2⟩⟩)))
    else if h3 : i ≠ j ∧ hasN = true then
      some (.inr (.inr ⟨0, by simp [h3.2]⟩))
    else none
  let rightInnerColor (j j' : Fin b) :
      Option (((↥E ⊕ (Fin a × Fin b)) ⊕ (Fin r ⊕ Fin s)) ⊕
        (Fin (if hasB then 1 else 0) ⊕ Fin (if hasN then 1 else 0))) :=
    if h : j ≠ j' ∧ hasB = true then
      some (.inr (.inl ⟨0, by simp [h.2]⟩))
    else none
  have hinner_sym (i j : Fin a) : innerColor i j = innerColor j i := by
    dsimp only [innerColor]
    by_cases h1 : i.val < j.val ∧ adj i j = true
    · have h2 : ¬ (j.val < i.val ∧ adj j i = true) := by omega
      rw [dif_pos h1, dif_neg h2, dif_pos h1]
    · by_cases h2 : j.val < i.val ∧ adj j i = true
      · rw [dif_neg h1, dif_pos h2, dif_pos h2]
      · rw [dif_neg h1, dif_neg h2, dif_neg h2, dif_neg h1]
        by_cases h3 : i ≠ j ∧ hasN = true
        · have h3' : j ≠ i ∧ hasN = true := ⟨h3.1.symm, h3.2⟩
          rw [dif_pos h3, dif_pos h3']
        · have h3' : ¬ (j ≠ i ∧ hasN = true) := fun h => h3 ⟨h.1.symm, h.2⟩
          rw [dif_neg h3, dif_neg h3']
  have hright_sym (j j' : Fin b) : rightInnerColor j j' = rightInnerColor j' j := by
    dsimp only [rightInnerColor]
    by_cases h : j ≠ j' ∧ hasB = true
    · have h' : j' ≠ j ∧ hasB = true := ⟨h.1.symm, h.2⟩
      rw [dif_pos h, dif_pos h']
    · have h' : ¬ (j' ≠ j ∧ hasB = true) := fun h0 => h ⟨h0.1.symm, h0.2⟩
      rw [dif_neg h, dif_neg h']
  let edge : Option (Fin a ⊕ Fin b) → Option (Fin a ⊕ Fin b) →
      Option (((↥E ⊕ (Fin a × Fin b)) ⊕ (Fin r ⊕ Fin s)) ⊕
        (Fin (if hasB then 1 else 0) ⊕ Fin (if hasN then 1 else 0)))
    | some (.inl i), some (.inl j) => innerColor i j
    | some (.inl i), some (.inr j) => some (.inl (.inl (.inr (i, j))))
    | some (.inr j), some (.inl i) => some (.inl (.inl (.inr (i, j))))
    | some (.inr j), some (.inr j') => rightInnerColor j j'
    | none, some (.inl i) | some (.inl i), none => leftColor i
    | none, some (.inr j) | some (.inr j), none => rightColor j
    | none, none => none
  have hsymE (u v) : edge u v = edge v u := by
    rcases u with _ | (i | j) <;> rcases v with _ | (i' | j') <;>
      first | rfl | exact hinner_sym _ _ | exact hright_sym _ _
  apply avoid_iff_finite.mpr
  apply transfer (V := Fin a ⊕ Fin b) (by simpa using hn) hcardC edge hsymE
  let pal := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    insert (edge none none)
      (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
  let L := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    univ.filter fun i : Fin a => some (.inl i) ∈ U
  let R := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    univ.filter fun j : Fin b => some (.inr j) ∈ U
  let subE := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    (univ : Finset ↥E).filter fun e => e.val.1 ∈ L U ∧ e.val.2 ∈ L U
  let subB := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    if 2 ≤ (R U).card then (univ : Finset (Fin (if hasB then 1 else 0))) else ∅
  let subN := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    if ∃ i ∈ L U, ∃ j ∈ L U, i ≠ j ∧ adj i j = false then
      (univ : Finset (Fin (if hasN then 1 else 0)))
    else ∅
  let G := fun U : Finset (Option (Fin a ⊕ Fin b)) =>
    ((((subE U).disjSum (L U ×ˢ R U)).disjSum
      (((L U).image left).eraseNone.disjSum ((R U).image right).eraseNone)).disjSum
      ((subB U).disjSum (subN U))).insertNone
  have colors (U : Finset (Option (Fin a ⊕ Fin b))) (hU : none ∈ U) : pal U = G U := by
    ext k
    change k ∈ insert _ _ ↔ k ∈ G U
    rw [pal_mem edge]
    constructor
    · rintro (rfl | ⟨u, hu, v, hv, _, rfl⟩)
      · exact none_mem_insertNone
      · have sl (i : Fin a) (hi : some (.inl i : Fin a ⊕ Fin b) ∈ U) : leftColor i ∈ G U := by
          cases h : left i with
          | none => simpa only [leftColor, h, Option.map_none] using (none_mem_insertNone (s := _))
          | some z =>
            simp only [leftColor, h, Option.map_some, G, some_mem_insertNone, inl_mem_disjSum,
              inr_mem_disjSum, mem_eraseNone, mem_image]
            exact ⟨i, by simpa [L] using hi, h⟩
        have sr (j : Fin b) (hj : some (.inr j : Fin a ⊕ Fin b) ∈ U) : rightColor j ∈ G U := by
          cases h : right j with
          | none => simpa only [rightColor, h, Option.map_none] using (none_mem_insertNone (s := _))
          | some z =>
            simp only [rightColor, h, Option.map_some, G, some_mem_insertNone, inl_mem_disjSum,
              inr_mem_disjSum, mem_eraseNone, mem_image]
            exact ⟨j, by simpa [R] using hj, h⟩
        have cross (i : Fin a) (j : Fin b) (hi : some (.inl i : Fin a ⊕ Fin b) ∈ U)
            (hj : some (.inr j : Fin a ⊕ Fin b) ∈ U) :
            some (.inl (.inl (.inr (i, j)))) ∈ G U := by
          simp [G, L, R, hi, hj]
        have inner (i i' : Fin a) (hi : some (.inl i : Fin a ⊕ Fin b) ∈ U)
            (hi' : some (.inl i' : Fin a ⊕ Fin b) ∈ U) : innerColor i i' ∈ G U := by
          dsimp only [innerColor]
          by_cases h1 : i.val < i'.val ∧ adj i i' = true
          · rw [dif_pos h1]
            simp [G, subE, L, hi, hi']
          · rw [dif_neg h1]
            by_cases h2 : i'.val < i.val ∧ adj i' i = true
            · rw [dif_pos h2]
              simp [G, subE, L, hi, hi']
            · rw [dif_neg h2]
              by_cases h3 : i ≠ i' ∧ hasN = true
              · rw [dif_pos h3]
                have hfalse : adj i i' = false := by
                  cases hval : adj i i' with
                  | false => rfl
                  | true =>
                    have hne : i.val ≠ i'.val := fun heq => h3.1 (Fin.ext heq)
                    rcases lt_or_gt_of_ne hne with hlt | hgt
                    · exact absurd ⟨hlt, hval⟩ h1
                    · exact absurd ⟨hgt, by rw [hsym, hval]⟩ h2
                have hex : ∃ p ∈ L U, ∃ q ∈ L U, p ≠ q ∧ adj p q = false :=
                  ⟨i, by simpa [L] using hi, i', by simpa [L] using hi', h3.1, hfalse⟩
                simp [G, subN, hex]
              · rw [dif_neg h3]
                exact none_mem_insertNone
        have rinner (j j' : Fin b) (hj : some (.inr j : Fin a ⊕ Fin b) ∈ U)
            (hj' : some (.inr j' : Fin a ⊕ Fin b) ∈ U) : rightInnerColor j j' ∈ G U := by
          dsimp only [rightInnerColor]
          by_cases h : j ≠ j' ∧ hasB = true
          · rw [dif_pos h]
            have h2 : 2 ≤ (R U).card := by
              have hlt : 1 < (R U).card :=
                Finset.one_lt_card.mpr ⟨j, by simpa [R] using hj, j', by simpa [R] using hj', h.1⟩
              omega
            simp [G, subB, h2]
          · rw [dif_neg h]
            exact none_mem_insertNone
        rcases u with _ | (i | j) <;> rcases v with _ | (i' | j') <;>
          first | exact none_mem_insertNone | exact sl _ hu | exact sl _ hv
                | exact sr _ hu | exact sr _ hv | exact cross _ _ hu hv
                | exact cross _ _ hv hu | exact inner _ _ hu hv | exact rinner _ _ hu hv
    · intro hk
      rcases k with _ | (((e | ⟨i, j⟩) | (q | q)) | (z | z))
      · exact Or.inl rfl
      · have he : e.val.1 ∈ L U ∧ e.val.2 ∈ L U := by
          simpa only [G, some_mem_insertNone, inl_mem_disjSum, subE, mem_filter, mem_univ,
            true_and] using hk
        have h1 : some (.inl e.val.1 : Fin a ⊕ Fin b) ∈ U := (mem_filter.mp he.1).2
        have h2 : some (.inl e.val.2 : Fin a ⊕ Fin b) ∈ U := (mem_filter.mp he.2).2
        have hmem : e.val.1.val < e.val.2.val ∧ adj e.val.1 e.val.2 = true :=
          (mem_filter.mp e.property).2
        have hne : (some (.inl e.val.1) : Option (Fin a ⊕ Fin b)) ≠ some (.inl e.val.2) := by
          intro h
          have : e.val.1 = e.val.2 := Sum.inl.inj (Option.some.inj h)
          omega
        refine Or.inr ⟨_, h1, _, h2, hne, ?_⟩
        simp only [edge, innerColor, dif_pos hmem]
      · obtain ⟨hi, hj⟩ : some (.inl i : Fin a ⊕ Fin b) ∈ U ∧ some (.inr j : Fin a ⊕ Fin b) ∈ U := by
          simpa only [G, some_mem_insertNone, inl_mem_disjSum, inr_mem_disjSum, mem_product,
            L, R, mem_filter, mem_univ, true_and] using hk
        exact Or.inr ⟨_, hi, _, hj, by simp, rfl⟩
      · simp only [G, some_mem_insertNone, inl_mem_disjSum, inr_mem_disjSum, mem_eraseNone,
          mem_image, L, mem_filter, mem_univ, true_and] at hk
        obtain ⟨i, hi, e⟩ := hk
        exact Or.inr ⟨none, hU, _, hi, by simp, by simp [edge, leftColor, e]⟩
      · simp only [G, some_mem_insertNone, inl_mem_disjSum, inr_mem_disjSum, mem_eraseNone,
          mem_image, R, mem_filter, mem_univ, true_and] at hk
        obtain ⟨j, hj, e⟩ := hk
        exact Or.inr ⟨none, hU, _, hj, by simp, by simp [edge, rightColor, e]⟩
      · have hz : z ∈ subB U := by
          simpa only [G, some_mem_insertNone, inr_mem_disjSum, inl_mem_disjSum] using hk
        have hBtrue : hasB = true := by
          cases hb : hasB with
          | true => rfl
          | false =>
            have hlt := z.isLt
            simp [hb] at hlt
        have h2 : 2 ≤ (R U).card := by
          by_contra hlt
          simp [subB, hlt] at hz
        obtain ⟨j, hj, j', hj', hne⟩ := Finset.one_lt_card.mp (show 1 < (R U).card by omega)
        have hjU : some (.inr j : Fin a ⊕ Fin b) ∈ U := (mem_filter.mp hj).2
        have hj'U : some (.inr j' : Fin a ⊕ Fin b) ∈ U := (mem_filter.mp hj').2
        have hne' : (some (.inr j) : Option (Fin a ⊕ Fin b)) ≠ some (.inr j') := by
          intro h; exact hne (Sum.inr.inj (Option.some.inj h))
        have hcond : j ≠ j' ∧ hasB = true := ⟨hne, hBtrue⟩
        refine Or.inr ⟨_, hjU, _, hj'U, hne', ?_⟩
        have hz0 : z = ⟨0, by simp [hBtrue]⟩ := by
          apply Fin.ext
          change z.val = 0
          have hlt := z.isLt
          simp only [hBtrue, ↓reduceIte] at hlt
          omega
        rw [hz0]
        change rightInnerColor j j' = _
        dsimp only [rightInnerColor]
        rw [dif_pos hcond]
      · have hz : z ∈ subN U := by
          simpa only [G, some_mem_insertNone, inr_mem_disjSum] using hk
        have hNtrue : hasN = true := by
          cases hn0 : hasN with
          | true => rfl
          | false =>
            have hlt := z.isLt
            simp [hn0] at hlt
        have hex : ∃ i ∈ L U, ∃ j ∈ L U, i ≠ j ∧ adj i j = false := by
          by_contra hno
          simp [subN, hno] at hz
        obtain ⟨i, hi, j, hj, hne, hfalse⟩ := hex
        have hiU : some (.inl i : Fin a ⊕ Fin b) ∈ U := (mem_filter.mp hi).2
        have hjU : some (.inl j : Fin a ⊕ Fin b) ∈ U := (mem_filter.mp hj).2
        have hne' : (some (.inl i) : Option (Fin a ⊕ Fin b)) ≠ some (.inl j) := by
          intro h; exact hne (Sum.inl.inj (Option.some.inj h))
        have h1 : ¬ (i.val < j.val ∧ adj i j = true) := by simp [hfalse]
        have h2 : ¬ (j.val < i.val ∧ adj j i = true) := by rw [hsym]; simp [hfalse]
        have h3 : i ≠ j ∧ hasN = true := ⟨hne, hNtrue⟩
        refine Or.inr ⟨_, hiU, _, hjU, hne', ?_⟩
        have hz0 : z = ⟨0, by simp [hNtrue]⟩ := by
          apply Fin.ext
          change z.val = 0
          have hlt := z.isLt
          simp only [hNtrue, ↓reduceIte] at hlt
          omega
        rw [hz0]
        change innerColor i j = _
        dsimp only [innerColor]
        rw [dif_neg h1, dif_neg h2, dif_pos h3]
  have hsubE_card (U : Finset (Option (Fin a ⊕ Fin b))) :
      (subE U).card = (E.filter fun p => p.1 ∈ L U ∧ p.2 ∈ L U).card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1
    ext p
    simp only [mem_map, subE, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨q, hq⟩, hmem, rfl⟩
      exact ⟨hq, hmem⟩
    · rintro ⟨hp, hmem⟩
      exact ⟨⟨p, hp⟩, hmem, rfl⟩
  have hsubB_card (U : Finset (Option (Fin a ⊕ Fin b))) :
      (subB U).card = if hasB = true ∧ 2 ≤ (R U).card then 1 else 0 := by
    dsimp only [subB]
    cases hasB <;> by_cases h2 : 2 ≤ (R U).card <;> simp [h2]
  have hsubN_card (U : Finset (Option (Fin a ⊕ Fin b))) :
      (subN U).card = if hasN = true ∧ ∃ i ∈ L U, ∃ j ∈ L U, i ≠ j ∧ adj i j = false then 1 else 0 := by
    dsimp only [subN]
    cases hasN <;> by_cases hex : ∃ i ∈ L U, ∃ j ∈ L U, i ≠ j ∧ adj i j = false <;> simp [hex]
  change pal univ = univ ∧ ∀ U, none ∈ U → (pal U).card ≠ m
  constructor
  · rw [colors _ (mem_univ _)]
    have hL : L univ = univ := by ext; simp [L]
    have hR : R univ = univ := by ext; simp [R]
    have hsubEu : subE univ = univ := by ext; simp [subE, hL]
    have hsubBu : subB univ = univ := by
      ext z
      have hBt : hasB = true := by
        cases hb : hasB with
        | true => rfl
        | false =>
          have hlt := z.isLt
          simp [hb] at hlt
      have h2 : 2 ≤ (R univ).card := by simp [hR, hB hBt]
      simp [subB, h2]
    have hsubNu : subN univ = univ := by
      ext z
      have hNt : hasN = true := by
        cases hn0 : hasN with
        | true => rfl
        | false =>
          have hlt := z.isLt
          simp [hn0] at hlt
      obtain ⟨i, j, hne, hf⟩ := hN hNt
      have hex : ∃ i ∈ L univ, ∃ j ∈ L univ, i ≠ j ∧ adj i j = false :=
        ⟨i, by simp [hL], j, by simp [hL], hne, hf⟩
      simp [subN, hex]
    ext k
    rcases k with _ | (((e | ⟨i, j⟩) | (q | q)) | (z | z))
    · simp only [G, none_mem_insertNone, mem_univ]
    · simp only [G, some_mem_insertNone, inl_mem_disjSum, hsubEu, mem_univ]
    · simp only [G, some_mem_insertNone, inl_mem_disjSum, inr_mem_disjSum, mem_product,
        hL, hR, mem_univ, and_self]
    · simp only [G, some_mem_insertNone, inl_mem_disjSum, inr_mem_disjSum, hL, lf, mem_univ]
    · simp only [G, some_mem_insertNone, inl_mem_disjSum, inr_mem_disjSum, hR, rf, mem_univ]
    · simp only [G, some_mem_insertNone, inr_mem_disjSum, inl_mem_disjSum, hsubBu, mem_univ]
    · simp only [G, some_mem_insertNone, inr_mem_disjSum, hsubNu, mem_univ]
  · intro U hU
    rw [colors U hU]
    simp only [G, card_insertNone, card_disjSum, card_product, hsubE_card, hsubB_card, hsubN_card]
    have hok := ok (L U) (R U)
    dsimp only [E] at hok ⊢
    omega

private theorem elim_a5 {r c m b b12 : ℕ} (hasS hasB hasN : Bool)
    (adj : Fin 5 → Fin 5 → Bool) (left : Fin 5 → Option (Fin r))
    (hsym : ∀ i j, adj i j = adj j i)
    (hlf : (univ.image left).eraseNone = univ)
    (hnoTri : hasN = true → ∀ S : Finset (Fin 5), 3 ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ adj i j = false)
    (h12 : 12 ∣ (c - m)) (hn5 : ¬ 5 ∣ (c - m))
    (hE : c = (edgeSet adj).card + 5 * b + (r + (if hasS then 1 else 0)) +
      (if hasB then 1 else 0) + (if hasN then 1 else 0) + 1)
    (hb2 : 2 ≤ b) (h3b : c - m < 3 * b)
    (hm_big : (edgeSet adj).card + r + (if hasS then 1 else 0) +
      (if hasB then 1 else 0) + (if hasN then 1 else 0) + 6 < m)
    (hb12 : b % 12 = b12)
    (hd4 : ∀ S : Finset (Fin 5), S.card = 4 → (dropVal adj left S + b12) % 4 ≠ 0)
    (hd3 : ∀ S : Finset (Fin 5), S.card = 3 → (dropVal adj left S + 2 * b12) % 3 ≠ 0) :
    ¬ P c m := by
  let right : Fin b → Option (Fin (if hasS then 1 else 0)) :=
    if h : hasS = true then fun _ => some ⟨0, by simp [h]⟩ else fun _ => none
  have hrf : (univ.image right).eraseNone = univ := by
    ext z
    by_cases hs : hasS = true
    · simp only [mem_eraseNone, mem_image, mem_univ, true_and, iff_true, right, dif_pos hs]
      refine ⟨⟨0, by omega⟩, ?_⟩
      congr 1
      apply Fin.ext
      change 0 = z.val
      have hlt := z.isLt
      simp only [hs, ↓reduceIte] at hlt
      omega
    · have hlt := z.isLt
      simp [hs] at hlt
  have hright_card (T : Finset (Fin b)) (hT : 1 ≤ T.card) :
      (T.image right).eraseNone.card = if hasS then 1 else 0 := by
    by_cases hs : hasS = true
    · have hEq : (T.image right).eraseNone = univ := by
        ext z
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        simp only [mem_eraseNone, mem_image, mem_univ, iff_true, right, dif_pos hs]
        refine ⟨j, hj, ?_⟩
        congr 1
        apply Fin.ext
        change 0 = z.val
        have hlt := z.isLt
        simp only [hs, ↓reduceIte] at hlt
        omega
      rw [hEq, card_univ, Fintype.card_fin]
    · have hEq : (T.image right).eraseNone = ∅ := by
        ext z
        have hlt := z.isLt
        simp [hs] at hlt
      rw [hEq, card_empty]
      simp [hs]
  have hN : hasN = true → ∃ i j : Fin 5, i ≠ j ∧ adj i j = false := by
    intro hNt
    obtain ⟨i, _, j, _, hne, hf⟩ := hnoTri hNt univ (by decide)
    exact ⟨i, j, hne, hf⟩
  apply graphSidesPlus (a := 5) (b := b) (r := r) (s := if hasS then 1 else 0) (c := c) (m := m)
    hasB hasN (by omega) adj hsym hE left right hlf hrf (fun _ => hb2) hN
  intro S T hEq
  have hEsub : ((edgeSet adj).filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card ≤ (edgeSet adj).card :=
    card_filter_le _ _
  have hLsub : (S.image left).eraseNone.card ≤ r := by
    calc (S.image left).eraseNone.card ≤ (univ : Finset (Fin r)).card := card_le_univ _
      _ = r := by simp
  have hRsub : (T.image right).eraseNone.card ≤ if hasS then 1 else 0 := by
    calc (T.image right).eraseNone.card ≤ (univ : Finset (Fin (if hasS then 1 else 0))).card :=
          card_le_univ _
      _ = if hasS then 1 else 0 := by simp
  have hTle : T.card ≤ b := by simpa using card_le_univ T
  have hSle : S.card ≤ 5 := by simpa using card_le_univ S
  by_cases hT1 : T.card ≤ 1
  · have hSc : S.card * T.card ≤ 5 := by nlinarith
    have hB0 : (if hasB = true ∧ 2 ≤ T.card then 1 else 0) ≤ (if hasB then 1 else 0) := by
      cases hasB <;> by_cases h2 : 2 ≤ T.card <;> simp [h2]
    have hN0 : (if hasN = true ∧ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ adj i j = false then 1 else 0) ≤
        (if hasN then 1 else 0) := by
      cases hasN <;> by_cases hex : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ adj i j = false <;> simp [hex]
    omega
  · have hT2 : 2 ≤ T.card := by omega
    have hrc : (T.image right).eraseNone.card = if hasS then 1 else 0 := hright_card T (by omega)
    have hBc : (if hasB = true ∧ 2 ≤ T.card then 1 else 0) = if hasB then 1 else 0 := by
      cases hasB <;> simp [hT2]
    rw [hrc, hBc] at hEq
    by_cases hS2 : S.card ≤ 2
    · have hSc : S.card * T.card ≤ 2 * b := by nlinarith
      have hN0 : (if hasN = true ∧ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ adj i j = false then 1 else 0) ≤
          (if hasN then 1 else 0) := by
        cases hasN <;> by_cases hex : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ adj i j = false <;> simp [hex]
      omega
    · have hS3 : 3 ≤ S.card := by omega
      have hNc : (if hasN = true ∧ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ adj i j = false then 1 else 0) =
          if hasN then 1 else 0 := by
        cases hn0 : hasN with
        | false => simp
        | true => simp [hnoTri hn0 S hS3]
      rw [hNc] at hEq
      have hScases : S.card = 5 ∨ S.card = 4 ∨ S.card = 3 := by omega
      rcases hScases with hS5 | hS4 | hS3'
      · have hSu : S = univ := Finset.eq_univ_of_card S (by simpa using hS5)
        subst hSu
        have hEf : ((edgeSet adj).filter fun p => p.1 ∈ (univ : Finset (Fin 5)) ∧ p.2 ∈ univ).card =
            (edgeSet adj).card := by simp
        have hLf : ((univ : Finset (Fin 5)).image left).eraseNone.card = r := by
          rw [hlf, card_univ, Fintype.card_fin]
        rw [hEf, hLf] at hEq
        have hmul5 : 5 * (b - T.card) = 5 * b - 5 * T.card := Nat.mul_sub 5 b T.card
        have h5u : (univ : Finset (Fin 5)).card = 5 := by simp
        rw [h5u] at hEq
        have hd5 : c - m = 5 * (b - T.card) := by omega
        exact hn5 ⟨b - T.card, hd5⟩
      · have h4d : 4 ∣ (c - m) := dvd_trans (by decide : 4 ∣ 12) h12
        have hmul4 : 4 * (b - T.card) = 4 * b - 4 * T.card := Nat.mul_sub 4 b T.card
        have hd4eq : c - m = dropVal adj left S + b + 4 * (b - T.card) := by
          dsimp only [dropVal]
          rw [hS4] at hEq
          omega
        have hmod : (dropVal adj left S + b12) % 4 = 0 := by
          have h0 : (c - m) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4d
          omega
        exact hd4 S hS4 hmod
      · have h3d : 3 ∣ (c - m) := dvd_trans (by decide : 3 ∣ 12) h12
        have hmul3 : 3 * (b - T.card) = 3 * b - 3 * T.card := Nat.mul_sub 3 b T.card
        have hd3eq : c - m = dropVal adj left S + 2 * b + 3 * (b - T.card) := by
          dsimp only [dropVal]
          rw [hS3'] at hEq
          omega
        have hmod : (dropVal adj left S + 2 * b12) % 3 = 0 := by
          have h0 : (c - m) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3d
          omega
        exact hd3 S hS3' hmod

private theorem elim_a4 {r c m b b12 : ℕ} (hasB : Bool)
    (adj : Fin 4 → Fin 4 → Bool) (left : Fin 4 → Option (Fin r))
    (hsym : ∀ i j, adj i j = adj j i)
    (hlf : (univ.image left).eraseNone = univ)
    (h12 : 12 ∣ (c - m)) (hn5 : ¬ 5 ∣ (c - m))
    (hE : c = (edgeSet adj).card + 4 * b + (r + b) + (if hasB then 1 else 0) + 0 + 1)
    (hb2 : 2 ≤ b) (h3b : c - m < 3 * b)
    (hm_big : (edgeSet adj).card + r + (if hasB then 1 else 0) + 6 < m)
    (hb12 : b % 12 = b12)
    (hd3 : ∀ S : Finset (Fin 4), S.card = 3 → (dropVal adj left S + b12) % 4 ≠ 0)
    (hd2 : ∀ S : Finset (Fin 4), S.card = 2 → (dropVal adj left S + 2 * b12) % 3 ≠ 0) :
    ¬ P c m := by
  let right : Fin b → Option (Fin b) := some
  have hrf : (univ.image right).eraseNone = univ := by
    ext z; simp [right]
  have hright_card (T : Finset (Fin b)) : (T.image right).eraseNone.card = T.card := by
    have hEq : (T.image right).eraseNone = T := by ext z; simp [right]
    rw [hEq]
  apply graphSidesPlus (a := 4) (b := b) (r := r) (s := b) (c := c) (m := m) hasB false
    (by omega) adj hsym hE left right hlf hrf (fun _ => hb2) (by simp)
  intro S T hEq
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at hEq
  rw [hright_card T] at hEq
  have hEsub : ((edgeSet adj).filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card ≤ (edgeSet adj).card :=
    card_filter_le _ _
  have hLsub : (S.image left).eraseNone.card ≤ r := by
    calc (S.image left).eraseNone.card ≤ (univ : Finset (Fin r)).card := card_le_univ _
      _ = r := by simp
  have hTle : T.card ≤ b := by simpa using card_le_univ T
  have hSle : S.card ≤ 4 := by simpa using card_le_univ S
  by_cases hT1 : T.card ≤ 1
  · have hSc : S.card * T.card ≤ 4 := by nlinarith
    have hB0 : (if hasB = true ∧ 2 ≤ T.card then 1 else 0) ≤ (if hasB then 1 else 0) := by
      cases hasB <;> by_cases h2 : 2 ≤ T.card <;> simp [h2]
    omega
  · have hT2 : 2 ≤ T.card := by omega
    have hBc : (if hasB = true ∧ 2 ≤ T.card then 1 else 0) = if hasB then 1 else 0 := by
      cases hasB <;> simp [hT2]
    rw [hBc] at hEq
    by_cases hS1 : S.card ≤ 1
    · have hSc : S.card * T.card ≤ b := by nlinarith
      omega
    · have hScases : S.card = 4 ∨ S.card = 3 ∨ S.card = 2 := by omega
      rcases hScases with hS4 | hS3 | hS2
      · have hSu : S = univ := Finset.eq_univ_of_card S (by simpa using hS4)
        subst hSu
        have hEf : ((edgeSet adj).filter fun p => p.1 ∈ (univ : Finset (Fin 4)) ∧ p.2 ∈ univ).card =
            (edgeSet adj).card := by simp
        have hLf : ((univ : Finset (Fin 4)).image left).eraseNone.card = r := by
          rw [hlf, card_univ, Fintype.card_fin]
        rw [hEf, hLf] at hEq
        have hmul5 : 5 * (b - T.card) = 5 * b - 5 * T.card := Nat.mul_sub 5 b T.card
        have h4u : (univ : Finset (Fin 4)).card = 4 := by simp
        rw [h4u] at hEq
        have hd5 : c - m = 5 * (b - T.card) := by omega
        exact hn5 ⟨b - T.card, hd5⟩
      · have h4d : 4 ∣ (c - m) := dvd_trans (by decide : 4 ∣ 12) h12
        have hmul4 : 4 * (b - T.card) = 4 * b - 4 * T.card := Nat.mul_sub 4 b T.card
        have hd4eq : c - m = dropVal adj left S + b + 4 * (b - T.card) := by
          dsimp only [dropVal]
          rw [hS3] at hEq
          omega
        have hmod : (dropVal adj left S + b12) % 4 = 0 := by
          have h0 : (c - m) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4d
          omega
        exact hd3 S hS3 hmod
      · have h3d : 3 ∣ (c - m) := dvd_trans (by decide : 3 ∣ 12) h12
        have hmul3 : 3 * (b - T.card) = 3 * b - 3 * T.card := Nat.mul_sub 3 b T.card
        have hd3eq : c - m = dropVal adj left S + 2 * b + 3 * (b - T.card) := by
          dsimp only [dropVal]
          rw [hS2] at hEq
          omega
        have hmod : (dropVal adj left S + 2 * b12) % 3 = 0 := by
          have h0 : (c - m) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3d
          omega
        exact hd2 S hS2 hmod

-- The 11 small base graphs (adj and left coloring)

private def adj0 : Fin 5 → Fin 5 → Bool := fun _ _ => false
private def left0 : Fin 5 → Option (Fin 0) := fun _ => none

private def adj1 : Fin 5 → Fin 5 → Bool := fun i j =>
  (i = 0 ∧ (j = 2 ∨ j = 4)) ∨ (j = 0 ∧ (i = 2 ∨ i = 4)) ∨
  (i = 1 ∧ (j = 2 ∨ j = 3)) ∨ (j = 1 ∧ (i = 2 ∨ i = 3))
private def left1 : Fin 5 → Option (Fin 2)
  | 3 => some 0
  | 4 => some 1
  | _ => none

private def adj2 : Fin 4 → Fin 4 → Bool := fun i j =>
  i ≠ j ∧ i.val < 3 ∧ j.val < 3
private def left2 : Fin 4 → Option (Fin 1)
  | 3 => some 0
  | _ => none

private def adj3 : Fin 4 → Fin 4 → Bool := fun i j => decide (i ≠ j)
private def left3 : Fin 4 → Option (Fin 0) := fun _ => none

private def adj4 : Fin 5 → Fin 5 → Bool := fun _ _ => false
private def left4 : Fin 5 → Option (Fin 1)
  | 0 => none
  | 1 => none
  | _ => some 0

private def adj5 : Fin 5 → Fin 5 → Bool := fun i j =>
  (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2))
private def left5 : Fin 5 → Option (Fin 3)
  | 0 => some 0
  | 1 => some 1
  | 2 => some 1
  | 3 => some 2
  | 4 => some 2

private def adj6 : Fin 4 → Fin 4 → Bool := fun i j => decide (i ≠ j)
private def left6 : Fin 4 → Option (Fin 1)
  | 0 => none
  | _ => some 0

private def adj7 : Fin 4 → Fin 4 → Bool := fun i j =>
  i ≠ j ∧ i.val < 3 ∧ j.val < 3
private def left7 : Fin 4 → Option (Fin 1)
  | 2 => some 0
  | 3 => some 0
  | _ => none

private def adj8 : Fin 4 → Fin 4 → Bool := fun i j =>
  (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (j = 0 ∧ (i = 1 ∨ i = 3)) ∨
  (i = 1 ∧ j = 2) ∨ (j = 1 ∧ i = 2)
private def left8 : Fin 4 → Option (Fin 2)
  | 2 => some 0
  | 3 => some 1
  | _ => none

private def adj9 : Fin 4 → Fin 4 → Bool := fun i j =>
  i ≠ j ∧ ¬ (i = 2 ∧ j = 3) ∧ ¬ (i = 3 ∧ j = 2)
private def left9 : Fin 4 → Option (Fin 0) := fun _ => none

private def adj10 : Fin 4 → Fin 4 → Bool := fun i j =>
  i ≠ j ∧ ¬ (i = 2 ∧ j = 3) ∧ ¬ (i = 3 ∧ j = 2)
private def left10 : Fin 4 → Option (Fin 4) := fun i => some i

-- Helper lemmas certifying each graph's finite properties once via decide

private lemma g0_props :
    (∀ i j, adj0 i j = adj0 j i) ∧
    (univ.image left0).eraseNone = univ ∧
    (edgeSet adj0).card = 0 ∧
    (∀ S : Finset (Fin 5), 3 ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ adj0 i j = false) ∧
    (∀ b12 ∈ ({1, 2, 5, 7, 10, 11} : Finset ℕ),
      (∀ S : Finset (Fin 5), S.card = 4 → (dropVal adj0 left0 S + b12) % 4 ≠ 0) ∧
      (∀ S : Finset (Fin 5), S.card = 3 → (dropVal adj0 left0 S + 2 * b12) % 3 ≠ 0)) := by
  decide

private lemma g1_props :
    (∀ i j, adj1 i j = adj1 j i) ∧
    (univ.image left1).eraseNone = univ ∧
    (edgeSet adj1).card = 4 ∧
    (∀ S : Finset (Fin 5), 3 ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ adj1 i j = false) ∧
    (∀ b12 ∈ ({5, 8, 11} : Finset ℕ),
      (∀ S : Finset (Fin 5), S.card = 4 → (dropVal adj1 left1 S + b12) % 4 ≠ 0) ∧
      (∀ S : Finset (Fin 5), S.card = 3 → (dropVal adj1 left1 S + 2 * b12) % 3 ≠ 0)) := by
  decide

private lemma g2_props :
    (∀ i j, adj2 i j = adj2 j i) ∧
    (univ.image left2).eraseNone = univ ∧
    (edgeSet adj2).card = 3 ∧
    (∀ b12 ∈ ({1, 4, 5, 8} : Finset ℕ),
      (∀ S : Finset (Fin 4), S.card = 3 → (dropVal adj2 left2 S + b12) % 4 ≠ 0) ∧
      (∀ S : Finset (Fin 4), S.card = 2 → (dropVal adj2 left2 S + 2 * b12) % 3 ≠ 0)) := by
  decide

private lemma g3_props :
    (∀ i j, adj3 i j = adj3 j i) ∧
    (univ.image left3).eraseNone = univ ∧
    (edgeSet adj3).card = 6 ∧
    (∀ b12 ∈ ({3, 7} : Finset ℕ),
      (∀ S : Finset (Fin 4), S.card = 3 → (dropVal adj3 left3 S + b12) % 4 ≠ 0) ∧
      (∀ S : Finset (Fin 4), S.card = 2 → (dropVal adj3 left3 S + 2 * b12) % 3 ≠ 0)) := by
  decide

private lemma g4_props :
    (∀ i j, adj4 i j = adj4 j i) ∧
    (univ.image left4).eraseNone = univ ∧
    (edgeSet adj4).card = 0 ∧
    (∀ S : Finset (Fin 5), 3 ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ adj4 i j = false) ∧
    (∀ b12 ∈ ({2, 7, 10, 11} : Finset ℕ),
      (∀ S : Finset (Fin 5), S.card = 4 → (dropVal adj4 left4 S + b12) % 4 ≠ 0) ∧
      (∀ S : Finset (Fin 5), S.card = 3 → (dropVal adj4 left4 S + 2 * b12) % 3 ≠ 0)) := by
  decide

private lemma g5_props :
    (∀ i j, adj5 i j = adj5 j i) ∧
    (univ.image left5).eraseNone = univ ∧
    (edgeSet adj5).card = 2 ∧
    (∀ S : Finset (Fin 5), 3 ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ adj5 i j = false) ∧
    ((∀ S : Finset (Fin 5), S.card = 4 → (dropVal adj5 left5 S + 2) % 4 ≠ 0) ∧
      (∀ S : Finset (Fin 5), S.card = 3 → (dropVal adj5 left5 S + 2 * 2) % 3 ≠ 0)) := by
  decide

private lemma g6_props :
    (∀ i j, adj6 i j = adj6 j i) ∧
    (univ.image left6).eraseNone = univ ∧
    (edgeSet adj6).card = 6 ∧
    (∀ b12 ∈ ({3, 7} : Finset ℕ),
      (∀ S : Finset (Fin 4), S.card = 3 → (dropVal adj6 left6 S + b12) % 4 ≠ 0) ∧
      (∀ S : Finset (Fin 4), S.card = 2 → (dropVal adj6 left6 S + 2 * b12) % 3 ≠ 0)) := by
  decide

private lemma g7_props :
    (∀ i j, adj7 i j = adj7 j i) ∧
    (univ.image left7).eraseNone = univ ∧
    (edgeSet adj7).card = 3 ∧
    ((∀ S : Finset (Fin 4), S.card = 3 → (dropVal adj7 left7 S + 7) % 4 ≠ 0) ∧
      (∀ S : Finset (Fin 4), S.card = 2 → (dropVal adj7 left7 S + 2 * 7) % 3 ≠ 0)) := by
  decide

private lemma g8_props :
    (∀ i j, adj8 i j = adj8 j i) ∧
    (univ.image left8).eraseNone = univ ∧
    (edgeSet adj8).card = 3 ∧
    ((∀ S : Finset (Fin 4), S.card = 3 → (dropVal adj8 left8 S + 11) % 4 ≠ 0) ∧
      (∀ S : Finset (Fin 4), S.card = 2 → (dropVal adj8 left8 S + 2 * 11) % 3 ≠ 0)) := by
  decide

private lemma g9_props :
    (∀ i j, adj9 i j = adj9 j i) ∧
    (univ.image left9).eraseNone = univ ∧
    (edgeSet adj9).card = 5 ∧
    ((∀ S : Finset (Fin 4), S.card = 3 → (dropVal adj9 left9 S + 3) % 4 ≠ 0) ∧
      (∀ S : Finset (Fin 4), S.card = 2 → (dropVal adj9 left9 S + 2 * 3) % 3 ≠ 0)) := by
  decide

private lemma g10_props :
    (∀ i j, adj10 i j = adj10 j i) ∧
    (univ.image left10).eraseNone = univ ∧
    (edgeSet adj10).card = 5 ∧
    ((∀ S : Finset (Fin 4), S.card = 3 → (dropVal adj10 left10 S + 2) % 4 ≠ 0) ∧
      (∀ S : Finset (Fin 4), S.card = 2 → (dropVal adj10 left10 S + 2 * 2) % 3 ≠ 0)) := by
  decide

private lemma cover60 : ∀ x : Fin 60,
    (x.val ∈ ({5, 10, 25, 35, 50, 55} : Finset ℕ)) ∨
    (x.val ∈ ({6, 11, 26, 36, 51, 56} : Finset ℕ)) ∨
    (x.val ∈ ({7, 12, 27, 37, 52, 57} : Finset ℕ)) ∨
    (x.val ∈ ({8, 13, 28, 38, 53, 58} : Finset ℕ)) ∨
    (x.val ∈ ({1, 31, 46} : Finset ℕ)) ∨
    (x.val ∈ ({2, 32, 47} : Finset ℕ)) ∨
    (x.val ∈ ({3, 33, 48} : Finset ℕ)) ∨
    (x.val ∈ ({4, 34, 49} : Finset ℕ)) ∨
    (x.val ∈ ({9, 24, 29, 44} : Finset ℕ)) ∨
    (x.val ∈ ({30, 45} : Finset ℕ)) ∨
    (x.val ∈ ({21, 41} : Finset ℕ)) ∨
    (x.val ∈ ({22, 42} : Finset ℕ)) ∨
    (x.val ∈ ({14, 39, 54, 59} : Finset ℕ)) ∨
    (x.val = 15) ∨ (x.val = 16) ∨ (x.val = 17) ∨ (x.val = 18) ∨
    (x.val ∈ ({23, 43} : Finset ℕ)) ∨
    (x.val = 40) ∨ (x.val = 0) ∨ (x.val = 20) ∨ (x.val = 19) := by decide

private lemma h3_bound_aux {c m off : ℕ} (hgap : c + 2 < 2 * m)
    (hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c))
    (hoff : off ≤ 9) (hmod : (c - 1 - off) % 5 = 0) :
    c - m < 3 * ((c - 1 - off) / 5) := by
  rcases hbig with hd24 | ⟨hd12, hc35⟩
  · have : 2 * (c - m) + 2 ≤ c - 1 := by omega
    omega
  · omega

private lemma hb2_bound_aux {c m off : ℕ} (hgap : c + 2 < 2 * m)
    (hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c)) (hoff : off ≤ 9) :
    2 ≤ (c - 1 - off) / 5 := by
  rcases hbig with hd24 | ⟨hd12, hc35⟩ <;> omega

private lemma hm_ge_aux {c m : ℕ} (hgap : c + 2 < 2 * m)
    (hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c)) : 23 ≤ m := by
  rcases hbig with hd24 | ⟨hd12, hc35⟩ <;> omega

private lemma useG0_aux {c m : ℕ} (hgap : c + 2 < 2 * m) (h12 : 12 ∣ (c - m)) (hn5 : ¬ 5 ∣ (c - m))
    (hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c))
    (hasS hasB hasN : Bool) (off : ℕ)
    (hoff_eq : off = (if hasS then 1 else 0) + (if hasB then 1 else 0) + (if hasN then 1 else 0))
    (hmod : (c - 1 - off) % 5 = 0)
    (hmem : ((c - 1 - off) / 5) % 12 ∈ ({1, 2, 5, 7, 10, 11} : Finset ℕ)) : ¬ P c m := by
  obtain ⟨hsym, hlf, hcard, hnt, hgood⟩ := g0_props
  have hm_ge := hm_ge_aux hgap hbig
  have hoff : off ≤ 9 := by subst hoff_eq; cases hasS <;> cases hasB <;> cases hasN <;> decide
  exact elim_a5 hasS hasB hasN adj0 left0 hsym hlf (fun _ => hnt) h12 hn5
    (by rw [hcard]; omega) (hb2_bound_aux hgap hbig hoff) (h3_bound_aux hgap hbig hoff hmod)
    (by rw [hcard]; omega) rfl (hgood _ hmem).1 (hgood _ hmem).2

private lemma useG1_aux {c m : ℕ} (hgap : c + 2 < 2 * m) (h12 : 12 ∣ (c - m)) (hn5 : ¬ 5 ∣ (c - m))
    (hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c))
    (hasS hasB hasN : Bool) (off : ℕ)
    (hoff_eq : off = 6 + (if hasS then 1 else 0) + (if hasB then 1 else 0) + (if hasN then 1 else 0))
    (hmod : (c - 1 - off) % 5 = 0)
    (hmem : ((c - 1 - off) / 5) % 12 ∈ ({5, 8, 11} : Finset ℕ)) : ¬ P c m := by
  obtain ⟨hsym, hlf, hcard, hnt, hgood⟩ := g1_props
  have hm_ge := hm_ge_aux hgap hbig
  have hoff : off ≤ 9 := by subst hoff_eq; cases hasS <;> cases hasB <;> cases hasN <;> decide
  exact elim_a5 hasS hasB hasN adj1 left1 hsym hlf (fun _ => hnt) h12 hn5
    (by rw [hcard]; omega) (hb2_bound_aux hgap hbig hoff) (h3_bound_aux hgap hbig hoff hmod)
    (by rw [hcard]; omega) rfl (hgood _ hmem).1 (hgood _ hmem).2

private lemma useG2_aux {c m : ℕ} (hgap : c + 2 < 2 * m) (h12 : 12 ∣ (c - m)) (hn5 : ¬ 5 ∣ (c - m))
    (hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c))
    (hasB : Bool) (off : ℕ) (hoff_eq : off = 4 + (if hasB then 1 else 0))
    (hmod : (c - 1 - off) % 5 = 0)
    (hmem : ((c - 1 - off) / 5) % 12 ∈ ({1, 4, 5, 8} : Finset ℕ)) : ¬ P c m := by
  obtain ⟨hsym, hlf, hcard, hgood⟩ := g2_props
  have hm_ge := hm_ge_aux hgap hbig
  have hoff : off ≤ 9 := by subst hoff_eq; cases hasB <;> decide
  exact elim_a4 hasB adj2 left2 hsym hlf h12 hn5
    (by rw [hcard]; omega) (hb2_bound_aux hgap hbig hoff) (h3_bound_aux hgap hbig hoff hmod)
    (by rw [hcard]; omega) rfl (hgood _ hmem).1 (hgood _ hmem).2

private lemma useG3_aux {c m : ℕ} (hgap : c + 2 < 2 * m) (h12 : 12 ∣ (c - m)) (hn5 : ¬ 5 ∣ (c - m))
    (hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c))
    (hasB : Bool) (off : ℕ) (hoff_eq : off = 6 + (if hasB then 1 else 0))
    (hmod : (c - 1 - off) % 5 = 0)
    (hmem : ((c - 1 - off) / 5) % 12 ∈ ({3, 7} : Finset ℕ)) : ¬ P c m := by
  obtain ⟨hsym, hlf, hcard, hgood⟩ := g3_props
  have hm_ge := hm_ge_aux hgap hbig
  have hoff : off ≤ 9 := by subst hoff_eq; cases hasB <;> decide
  exact elim_a4 hasB adj3 left3 hsym hlf h12 hn5
    (by rw [hcard]; omega) (hb2_bound_aux hgap hbig hoff) (h3_bound_aux hgap hbig hoff hmod)
    (by rw [hcard]; omega) rfl (hgood _ hmem).1 (hgood _ hmem).2

private lemma useG4_aux {c m : ℕ} (hgap : c + 2 < 2 * m) (h12 : 12 ∣ (c - m)) (hn5 : ¬ 5 ∣ (c - m))
    (hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c))
    (hmod : (c - 1 - 4) % 5 = 0)
    (hmem : ((c - 1 - 4) / 5) % 12 ∈ ({2, 7, 10, 11} : Finset ℕ)) : ¬ P c m := by
  obtain ⟨hsym, hlf, hcard, hnt, hgood⟩ := g4_props
  have hm_ge := hm_ge_aux hgap hbig
  exact elim_a5 true true true adj4 left4 hsym hlf (fun _ => hnt) h12 hn5
    (by rw [hcard]; simp only [↓reduceIte]; omega)
    (hb2_bound_aux hgap hbig (by omega)) (h3_bound_aux hgap hbig (by omega) hmod)
    (by rw [hcard]; simp only [↓reduceIte]; omega) rfl (hgood _ hmem).1 (hgood _ hmem).2

private lemma useG5_aux {c m : ℕ} (hgap : c + 2 < 2 * m) (h12 : 12 ∣ (c - m)) (hn5 : ¬ 5 ∣ (c - m))
    (hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c))
    (hasS hasB hasN : Bool) (off : ℕ)
    (hoff_eq : off = 5 + (if hasS then 1 else 0) + (if hasB then 1 else 0) + (if hasN then 1 else 0))
    (hmod : (c - 1 - off) % 5 = 0) (hb12 : ((c - 1 - off) / 5) % 12 = 2) : ¬ P c m := by
  obtain ⟨hsym, hlf, hcard, hnt, hgood⟩ := g5_props
  have hm_ge := hm_ge_aux hgap hbig
  have hoff : off ≤ 9 := by subst hoff_eq; cases hasS <;> cases hasB <;> cases hasN <;> decide
  exact elim_a5 hasS hasB hasN adj5 left5 hsym hlf (fun _ => hnt) h12 hn5
    (by rw [hcard]; omega) (hb2_bound_aux hgap hbig hoff) (h3_bound_aux hgap hbig hoff hmod)
    (by rw [hcard]; omega) hb12 hgood.1 hgood.2

private lemma useG6_aux {c m : ℕ} (hgap : c + 2 < 2 * m) (h12 : 12 ∣ (c - m)) (hn5 : ¬ 5 ∣ (c - m))
    (hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c))
    (hmod : (c - 1 - 8) % 5 = 0)
    (hmem : ((c - 1 - 8) / 5) % 12 ∈ ({3, 7} : Finset ℕ)) : ¬ P c m := by
  obtain ⟨hsym, hlf, hcard, hgood⟩ := g6_props
  have hm_ge := hm_ge_aux hgap hbig
  exact elim_a4 true adj6 left6 hsym hlf h12 hn5
    (by rw [hcard]; simp only [↓reduceIte]; omega)
    (hb2_bound_aux hgap hbig (by omega)) (h3_bound_aux hgap hbig (by omega) hmod)
    (by rw [hcard]; simp only [↓reduceIte]; omega) rfl (hgood _ hmem).1 (hgood _ hmem).2

private lemma useG7_10_aux {c m : ℕ} (hgap : c + 2 < 2 * m) (h12 : 12 ∣ (c - m)) (hn5 : ¬ 5 ∣ (c - m))
    (hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c))
    (hr : (c - 1) % 60 = 40 ∨ (c - 1) % 60 = 0 ∨ (c - 1) % 60 = 20 ∨ (c - 1) % 60 = 19) :
    ¬ P c m := by
  have hm_ge := hm_ge_aux hgap hbig
  have hE_ge : 34 ≤ c - 1 := by rcases hbig with hd24 | ⟨hd12, hc35⟩ <;> omega
  rcases hr with h | h | h | h
  · obtain ⟨hsym, hlf, hcard, hgood⟩ := g7_props
    exact elim_a4 true adj7 left7 hsym hlf h12 hn5
      (by rw [hcard]; simp only [↓reduceIte]; omega)
      (hb2_bound_aux (off := 5) hgap hbig (by omega))
      (h3_bound_aux (off := 5) hgap hbig (by omega) (by omega))
      (by rw [hcard]; simp only [↓reduceIte]; omega) (by omega) hgood.1 hgood.2
  · obtain ⟨hsym, hlf, hcard, hgood⟩ := g8_props
    exact elim_a4 false adj8 left8 hsym hlf h12 hn5
      (by rw [hcard]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (hb2_bound_aux (off := 5) hgap hbig (by omega))
      (h3_bound_aux (off := 5) hgap hbig (by omega) (by omega))
      (by rw [hcard]; simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by omega) hgood.1 hgood.2
  · obtain ⟨hsym, hlf, hcard, hgood⟩ := g9_props
    exact elim_a4 false adj9 left9 hsym hlf h12 hn5
      (by rw [hcard]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (hb2_bound_aux (off := 5) hgap hbig (by omega))
      (h3_bound_aux (off := 5) hgap hbig (by omega) (by omega))
      (by rw [hcard]; simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by omega) hgood.1 hgood.2
  · obtain ⟨hsym, hlf, hcard, hgood⟩ := g10_props
    exact elim_a4 false adj10 left10 hsym hlf h12 hn5
      (by rw [hcard]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (hb2_bound_aux (off := 9) hgap hbig (by omega))
      (h3_bound_aux (off := 9) hgap hbig (by omega) (by omega))
      (by rw [hcard]; simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by omega) hgood.1 hgood.2

private theorem elim_large {c m : ℕ} (hgap : c + 2 < 2 * m)
    (h12 : 12 ∣ (c - m)) (hn5 : ¬ 5 ∣ (c - m))
    (hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c)) : ¬ P c m := by
  have hE_ge : 34 ≤ c - 1 := by rcases hbig with hd24 | ⟨hd12, hc35⟩ <;> omega
  have hcov := cover60 ⟨(c - 1) % 60, Nat.mod_lt _ (by omega)⟩
  dsimp only at hcov
  rcases hcov with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simp only [mem_insert, mem_singleton] at h
    exact useG0_aux hgap h12 hn5 hbig false false false 0 rfl (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG0_aux hgap h12 hn5 hbig true false false 1 rfl (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG0_aux hgap h12 hn5 hbig true true false 2 rfl (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG0_aux hgap h12 hn5 hbig true true true 3 rfl (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG1_aux hgap h12 hn5 hbig false false false 6 rfl (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG1_aux hgap h12 hn5 hbig true false false 7 rfl (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG1_aux hgap h12 hn5 hbig true true false 8 rfl (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG1_aux hgap h12 hn5 hbig true true true 9 rfl (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG2_aux hgap h12 hn5 hbig false 4 rfl (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG2_aux hgap h12 hn5 hbig true 5 rfl (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG3_aux hgap h12 hn5 hbig false 6 rfl (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG3_aux hgap h12 hn5 hbig true 7 rfl (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG4_aux hgap h12 hn5 hbig (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · exact useG5_aux hgap h12 hn5 hbig false false false 5 rfl (by omega) (by omega)
  · exact useG5_aux hgap h12 hn5 hbig true false false 6 rfl (by omega) (by omega)
  · exact useG5_aux hgap h12 hn5 hbig true true false 7 rfl (by omega) (by omega)
  · exact useG5_aux hgap h12 hn5 hbig true true true 8 rfl (by omega) (by omega)
  · simp only [mem_insert, mem_singleton] at h
    exact useG6_aux hgap h12 hn5 hbig (by omega)
      (by simp only [mem_insert, mem_singleton]; omega)
  · exact useG7_10_aux hgap h12 hn5 hbig (Or.inl h)
  · exact useG7_10_aux hgap h12 hn5 hbig (Or.inr (Or.inl h))
  · exact useG7_10_aux hgap h12 hn5 hbig (Or.inr (Or.inr (Or.inl h)))
  · exact useG7_10_aux hgap h12 hn5 hbig (Or.inr (Or.inr (Or.inr h)))

private lemma no_two (a b r s m : ℕ)
    (h : ¬ ∃ i ∈ Finset.range (a + 1), ∃ j ∈ Finset.range (b + 1),
      ∃ u ∈ Finset.range (r + 1), ∃ v ∈ Finset.range (s + 1),
        u ≤ i ∧ i + r ≤ a + u ∧ v ≤ j ∧ j + s ≤ b + v ∧ i * j + (u + v) + 1 = m) :
    ¬ ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ,
      (u ≤ i ∧ u ≤ r ∧ i + r ≤ a + u) ∧ (v ≤ j ∧ v ≤ s ∧ j + s ≤ b + v) ∧
      i * j + (u + v) + 1 = m := by
  rintro ⟨i, hi, j, hj, u, v, ⟨hu1, hu2, hu3⟩, ⟨hv1, hv2, hv3⟩, heq⟩
  exact h ⟨i, Finset.mem_range.mpr (by omega), j, Finset.mem_range.mpr (by omega),
    u, Finset.mem_range.mpr (by omega), v, Finset.mem_range.mpr (by omega),
    hu1, hu3, hv1, hv3, heq⟩

private lemma no_split (a b r s m : ℕ)
    (h : ¬ ∃ i ∈ Finset.range (a + 1), ∃ j ∈ Finset.range (b + 1),
      ∃ u ∈ Finset.range (r + 1), ∃ v ∈ Finset.range (s + 1),
        u ≤ i ∧ i + r ≤ a + u ∧ v ≤ j ∧ j + s ≤ b + v ∧
        i * (i - 1) / 2 + i * j + (u + v) + 1 = m) :
    ¬ ∃ i ≤ a, ∃ j ≤ b, ∃ u v : ℕ,
      (u ≤ i ∧ u ≤ r ∧ i + r ≤ a + u) ∧ (v ≤ j ∧ v ≤ s ∧ j + s ≤ b + v) ∧
      i * (i - 1) / 2 + i * j + (u + v) + 1 = m := by
  rintro ⟨i, hi, j, hj, u, v, ⟨hu1, hu2, hu3⟩, ⟨hv1, hv2, hv3⟩, heq⟩
  exact h ⟨i, Finset.mem_range.mpr (by omega), j, Finset.mem_range.mpr (by omega),
    u, Finset.mem_range.mpr (by omega), v, Finset.mem_range.mpr (by omega),
    hu1, hu3, hv1, hv3, heq⟩

end OMA.Proof_opg_exact_colorings_of_graphs_R2_H1_R1_H2_R1_H1

open OMA.Proof_opg_exact_colorings_of_graphs_R2_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1_H2_R1.H1 := by
  intro c m _ _ hlt hgap h12 hn5 _ _ htwo hsp
  have hd_pos : 0 < c - m := by omega
  obtain ⟨k, hk⟩ := h12
  have hk_pos : 1 ≤ k := by omega
  by_cases hbig : 24 ≤ c - m ∨ (c - m = 12 ∧ 35 ≤ c)
  · exact elim_large hgap ⟨k, hk⟩ hn5 hbig
  · have hd12 : c - m = 12 := by omega
    have hc_range : c = 27 ∨ c = 28 ∨ c = 29 ∨ c = 30 ∨ c = 31 ∨ c = 32 ∨ c = 33 ∨ c = 34 := by
      omega
    rcases hc_range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hm : m = 15 := by omega
      subst hm
      have hres := htwo 4 5 1 5 false false (by omega) (by omega) (by omega) (by omega)
        (by omega) (by simp) (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      exact False.elim (no_two 4 5 1 5 15 (by decide) hres)
    · have hm : m = 16 := by omega
      subst hm
      have hres := htwo 5 5 1 1 false false (by omega) (by omega) (by omega) (by omega)
        (by omega) (by simp) (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      exact False.elim (no_two 5 5 1 1 16 (by decide) hres)
    · have hm : m = 17 := by omega
      subst hm
      have hres := hsp 6 1 6 1 false false (by omega) (by omega) (by omega)
        (by omega) (by simp) (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      exact False.elim (no_split 6 1 6 1 17 (by decide) hres)
    · have hm : m = 18 := by omega
      subst hm
      have hres := hsp 6 2 0 2 false false (by omega) (by omega) (by omega)
        (by omega) (by simp) (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      exact False.elim (no_split 6 2 0 2 18 (by decide) hres)
    · have hm : m = 19 := by omega
      subst hm
      have hres := hsp 6 2 1 2 false false (by omega) (by omega) (by omega)
        (by omega) (by simp) (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      exact False.elim (no_split 6 2 1 2 19 (by decide) hres)
    · have hm : m = 20 := by omega
      subst hm
      have hres := hsp 6 2 2 2 false false (by omega) (by omega) (by omega)
        (by omega) (by simp) (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      exact False.elim (no_split 6 2 2 2 20 (by decide) hres)
    · have hm : m = 21 := by omega
      subst hm
      have hres := htwo 4 6 3 5 false false (by omega) (by omega) (by omega) (by omega)
        (by omega) (by simp) (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      exact False.elim (no_two 4 6 3 5 21 (by decide) hres)
    · have hm : m = 22 := by omega
      subst hm
      have hres := htwo 4 6 3 6 false false (by omega) (by omega) (by omega) (by omega)
        (by omega) (by simp) (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      exact False.elim (no_two 4 6 3 6 22 (by decide) hres)
