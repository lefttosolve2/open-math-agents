import OMAStatements.S_arxiv_1907_03194

open OMA.S_arxiv_1907_03194
open scoped List

private def graph (i j : Fin 7) : Bool :=
  (i.val < 3 && 3 ≤ j.val) || (j.val < 3 && 3 ≤ i.val) ||
    (3 ≤ i.val && 3 ≤ j.val && (i.val + 2 == j.val || j.val + 2 == i.val))

private def D₀ : List (ZMod 15) := [0, 1, 2, 4, 5, 8, 10]
private def residues : List (ZMod 15) := (List.range 15).map Nat.cast
private def offsets : List (ZMod 15) := (List.range' 1 7).map Nat.cast
private def slopes : List (ZMod 15) := [1, 2, 4, 7, 8, 11, 13, 14]

private def listCount (D : List (ZMod 15)) (δ : ZMod 15) : ℕ :=
  (D.product D).countP fun p => decide (p.1 - p.2 = δ)

private def possibleSet (D : List (ZMod 15)) : Bool :=
  offsets.all fun δ => listCount D δ == 3

private def orbitContains (D : List (ZMod 15)) : Bool :=
  slopes.any fun a => residues.any fun b => D₀.all fun z => D.contains (a * z + b)

private def goodSets (initial rest : List (ZMod 15)) (k : ℕ) : Bool :=
  (rest.sublistsLen k).all fun D =>
    !(possibleSet (initial ++ D)) || orbitContains (initial ++ D)

private lemma goodSets_step (initial : List (ZMod 15)) (a : ZMod 15) (rest : List (ZMod 15))
    (k : ℕ) :
    goodSets initial rest (k + 1) = true →
    goodSets (initial ++ [a]) rest k = true →
    goodSets initial (a :: rest) (k + 1) = true := by
  intro h₁ h₂
  rw [goodSets, List.sublistsLen_succ_cons, List.all_append, List.all_map, Bool.and_eq_true]
  exact ⟨h₁, by
    change (rest.sublistsLen k).all (fun D =>
      !(possibleSet (initial ++ a :: D)) || orbitContains (initial ++ a :: D)) = true
    simpa only [goodSets, List.append_assoc, List.singleton_append] using h₂⟩

private lemma goodSets_nil (initial : List (ZMod 15)) (k : ℕ) :
    goodSets initial [] (k + 1) = true := by
  simp [goodSets, List.sublistsLen_succ_nil]

-- All seven-element difference sets in the group of order 15 are
-- affine images of the displayed Singer set.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma classify_computation : goodSets [] residues 7 = true := by
  change goodSets [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 7 = true
  iterate 5 (all_goals apply goodSets_step)
  all_goals decide +kernel

private lemma listCount_eq (D : List (ZMod 15)) (hn : D.Nodup) (δ : ZMod 15) :
    listCount D δ = setDifferenceCount D.toFinset δ := by
  rw [listCount, setDifferenceCount, ← show (D.product D).toFinset = D.toFinset.product D.toFinset by
    ext ⟨a, b⟩
    simp]
  exact ((List.Nodup.product hn hn).card_eq_countP
    (P := fun p : ZMod 15 × ZMod 15 => p.1 - p.2 = δ)).symm

private lemma all_residues : residues.toFinset = (Finset.univ : Finset (ZMod 15)) := by
  decide +kernel

private lemma residues_nodup : residues.Nodup := by decide +kernel

private lemma offsets_nonzero : ∀ a ∈ offsets, a ≠ (0 : ZMod 15) := by decide +kernel

private lemma slopes_are_units : ∀ a ∈ slopes, ∃ b : ZMod 15, b * a = 1 := by
  intro a ha
  simp [slopes] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ⟨1, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨13, rfl⟩ |
      exact ⟨2, rfl⟩ | exact ⟨11, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨14, rfl⟩

private lemma classify (D : Finset (ZMod 15)) (hc : D.card = 7)
    (hd : ∀ δ : ZMod 15, δ ≠ 0 → setDifferenceCount D δ = 3) :
    ∃ a t b : ZMod 15, t * a = 1 ∧ ∀ z ∈ D₀, a * z + b ∈ D := by
  let l := residues.filter fun z => decide (z ∈ D)
  have hl : l.toFinset = D := by
    ext z
    have hz : z ∈ residues := by
      rw [← List.mem_toFinset, all_residues]
      exact Finset.mem_univ _
    simp [l, hz]
  have hn : l.Nodup := residues_nodup.filter _
  have hlen : l.length = 7 := by
    rw [← List.toFinset_card_of_nodup hn, hl, hc]
  have hmem : l ∈ residues.sublistsLen 7 :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist, hlen⟩
  have hcheck := classify_computation
  unfold goodSets at hcheck
  have hok := List.all_eq_true.mp hcheck l hmem
  have hpos : possibleSet l = true := by
    apply List.all_eq_true.mpr
    intro a ha
    simp [listCount_eq l hn, hl, hd a (offsets_nonzero a ha)]
  simp only [List.nil_append, hpos, Bool.not_true, Bool.false_or] at hok
  obtain ⟨a, ha, hA⟩ := List.any_eq_true.mp hok
  obtain ⟨b, _, hB⟩ := List.any_eq_true.mp hA
  obtain ⟨t, ht⟩ := slopes_are_units a ha
  refine ⟨a, t, b, ht, fun z hz => ?_⟩
  rw [← hl, List.mem_toFinset]
  simpa using List.all_eq_true.mp hB z hz

private def edges : List (Fin 7 × Fin 7) :=
  ((List.finRange 7).product (List.finRange 7)).filter fun p => graph p.1 p.2

private def countEdges (l : List (ZMod 15)) (δ : ZMod 15) : ℕ :=
  edges.countP fun p => decide (l[p.1.val]! - l[p.2.val]! = δ)

private def coversOffsets (l : List (ZMod 15)) : Bool :=
  offsets.all fun δ => countEdges l δ == 2

private def noLabelling : ℕ → List (ZMod 15) → List (ZMod 15) → Bool
  | 0, initial, _ => !(coversOffsets initial)
  | n + 1, initial, rest =>
      rest.all fun a => noLabelling n (initial ++ [a]) (rest.erase a)

private lemma noLabelling_sound (l rest initial : List (ZMod 15)) (hperm : l ~ rest)
    (hcheck : noLabelling l.length initial rest = true) :
    coversOffsets (initial ++ l) = false := by
  induction l generalizing rest initial with
  | nil =>
      simpa [noLabelling] using hcheck
  | cons a l ih =>
      have ha : a ∈ rest := hperm.mem_iff.mp (by simp)
      simp only [List.length_cons, noLabelling] at hcheck
      have hstep := List.all_eq_true.mp hcheck a ha
      have hp := hperm.erase a
      rw [List.erase_cons_head] at hp
      simpa only [List.append_assoc, List.singleton_append] using ih _ _ hp hstep

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma graph_computation : noLabelling 7 [] D₀ = true := by
  change noLabelling 7 [] [0, 1, 2, 4, 5, 8, 10] = true
  rw [noLabelling]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private lemma countEdges_eq (f : Fin 7 → ZMod 15) (δ : ZMod 15) :
    countEdges (List.ofFn f) δ = edgeDifferenceCount graph f δ := by
  have hn : edges.Nodup := by decide +kernel
  have hE : edges.toFinset =
      ((Finset.univ : Finset (Fin 7)).product Finset.univ).filter
        (fun p => graph p.1 p.2 = true) := by decide +kernel
  rw [countEdges, edgeDifferenceCount, show
    ((Finset.univ : Finset (Fin 7)).product Finset.univ).filter
        (fun p => graph p.1 p.2 = true ∧ f p.1 - f p.2 = δ) =
      edges.toFinset.filter (fun p => f p.1 - f p.2 = δ) by
    rw [hE, Finset.filter_filter]]
  rw [hn.card_eq_countP]
  congr 1
  funext p
  have hi (i : Fin 7) : (List.ofFn f)[i.val]! = f i := by
    have hb : i.val < (List.ofFn f).length := by simpa using i.isLt
    calc
      (List.ofFn f)[i.val]! = (List.ofFn f)[i.val]'hb :=
        getElem!_pos (List.ofFn f) i.val hb
      _ = f i := List.getElem_ofFn hb
  rw [hi, hi]

private lemma no_canonical (f : Fin 7 → ZMod 15) (hf : Function.Injective f)
    (hD : ∀ i, f i ∈ D₀) (hG : ∀ δ : ZMod 15, δ ≠ 0 → edgeDifferenceCount graph f δ = 2) :
    False := by
  let l := List.ofFn f
  have hn : l.Nodup := List.nodup_ofFn.mpr hf
  have h₀ : D₀.Nodup := by decide +kernel
  have hsubset : l.toFinset ⊆ D₀.toFinset := by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hz)
    exact List.mem_toFinset.mpr (hD i)
  have hfin : l.toFinset = D₀.toFinset :=
    Finset.eq_of_subset_of_card_le hsubset (by
      rw [List.toFinset_card_of_nodup hn, List.toFinset_card_of_nodup h₀]
      simp [l, D₀])
  have hperm : l ~ D₀ := List.perm_of_nodup_nodup_toFinset_eq hn h₀ hfin
  have hcheck : noLabelling l.length [] D₀ = true := by
    simpa [l] using graph_computation
  have hlo := noLabelling_sound l D₀ [] hperm hcheck
  have hgood : coversOffsets l = true := by
    apply List.all_eq_true.mpr
    intro a ha
    change (countEdges (List.ofFn f) a == 2) = true
    rw [countEdges_eq, hG a (offsets_nonzero a ha)]
    rfl
  simp [hgood] at hlo

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1907_03194.main) := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hsel : ∃ (D : Finset (ZMod 15)) (f : Fin 7 → ZMod 15),
      (D.card = 7 ∧ ∀ δ : ZMod 15, δ ≠ 0 → setDifferenceCount D δ = 3) ∧
      Function.Injective f ∧ (∀ i, f i ∈ D) ∧
      ∀ δ : ZMod 15, δ ≠ 0 → edgeDifferenceCount graph f δ = 2 := by
    have hirr : ∀ u : Fin 7, graph u u = false := by decide +kernel
    have hsym : ∀ u w : Fin 7, graph u w = graph w u := by decide +kernel
    have hreg : ∀ u : Fin 7, (Finset.univ.filter fun w => graph u w = true).card = 4 := by
      decide +kernel
    obtain ⟨D, f, hS, hFinj, hfD, hfG⟩ :=
      h (ZMod 2) 2 4 2 hcard (by decide) (by decide) graph hirr hsym hreg
    exact ⟨D, f, ⟨hS.1, hS.2.1⟩, hFinj, hfD, hfG⟩
  obtain ⟨D, f, hs, hFinj, hfD, hfG⟩ := hsel
  obtain ⟨a, t, b, ht, hfit⟩ := classify D hs.1 hs.2
  let f' (i : Fin 7) : ZMod 15 := t * (f i - b)
  have hta : a * t = 1 := by rwa [mul_comm]
  have hfinj : Function.Injective f' := by
    intro i j hj
    apply hFinj
    have he := congrArg (fun x => a * x) hj
    simpa [f', ← mul_assoc, hta] using he
  have hmap : D₀.toFinset.image (fun x => a * x + b) = D := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact hfit x (List.mem_toFinset.mp hx)
    · have hi : Function.Injective (fun x : ZMod 15 => a * x + b) := by
        intro x y he
        have he' := congrArg (fun x => t * (x - b)) he
        simpa [← mul_assoc, ht] using he'
      rw [Finset.card_image_of_injective _ hi, hs.1]
      decide +kernel
  apply no_canonical f' hfinj
  · intro i
    have hm := hfD i
    rw [← hmap] at hm
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hm
    have h' : f' i = z := by simp [f', ← he, ← mul_assoc, ht]
    simpa [h'] using List.mem_toFinset.mp hz
  · intro δ hδ
    have hδ' : a * δ ≠ 0 := by
      intro hzero
      apply hδ
      have h' := congrArg (fun x => t * x) hzero
      simpa [← mul_assoc, ht] using h'
    rw [← hfG (a * δ) hδ']
    unfold edgeDifferenceCount
    congr 1
    apply Finset.filter_congr
    intro ⟨i, j⟩ _
    apply and_congr_right'
    constructor
    · intro he
      have h' := congrArg (fun x => a * x) he
      simpa [f', ← mul_sub, ← mul_assoc, hta, sub_sub_sub_cancel_right] using h'
    · intro he
      have h' := congrArg (fun x => t * x) he
      simpa [f', ← mul_sub, ← mul_assoc, ht, sub_sub_sub_cancel_right] using h'
