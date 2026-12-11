import OMAStatements.S_mo_177242
import Mathlib

open OMA.S_mo_177242
open Finset

namespace OMA.P_mo_177242

abbrev E := Finset (Fin 6)
abbrev Family := Finset E

def lines : Fin 6 → Family
  | 0 => ∅
  | 1 => {{0, 1, 2}}
  | 2 => {{0, 1, 2}, {0, 3, 4}}
  | 3 => {{0, 1, 2}, {0, 3, 4}, {2, 3, 5}}
  | 4 => {{0, 1, 2}, {0, 3, 4}, {1, 4, 5}, {2, 3, 5}}
  | 5 => {{0, 1, 2}, {3, 4, 5}}

def step : Fin 6 → E → Fin 6 × (Fin 6 → Fin 6)
  | 0, A =>
    if A = {0, 1, 2} then (1, ![0, 1, 2, 3, 4, 5]) else
    if A = {0, 1, 3} then (1, ![0, 1, 3, 2, 4, 5]) else
    if A = {0, 1, 4} then (1, ![0, 1, 3, 4, 2, 5]) else
    if A = {0, 1, 5} then (1, ![0, 1, 3, 4, 5, 2]) else
    if A = {0, 2, 3} then (1, ![0, 3, 1, 2, 4, 5]) else
    if A = {0, 2, 4} then (1, ![0, 3, 1, 4, 2, 5]) else
    if A = {0, 2, 5} then (1, ![0, 3, 1, 4, 5, 2]) else
    if A = {0, 3, 4} then (1, ![0, 3, 4, 1, 2, 5]) else
    if A = {0, 3, 5} then (1, ![0, 3, 4, 1, 5, 2]) else
    if A = {0, 4, 5} then (1, ![0, 3, 4, 5, 1, 2]) else
    if A = {1, 2, 3} then (1, ![3, 0, 1, 2, 4, 5]) else
    if A = {1, 2, 4} then (1, ![3, 0, 1, 4, 2, 5]) else
    if A = {1, 2, 5} then (1, ![3, 0, 1, 4, 5, 2]) else
    if A = {1, 3, 4} then (1, ![3, 0, 4, 1, 2, 5]) else
    if A = {1, 3, 5} then (1, ![3, 0, 4, 1, 5, 2]) else
    if A = {1, 4, 5} then (1, ![3, 0, 4, 5, 1, 2]) else
    if A = {2, 3, 4} then (1, ![3, 4, 0, 1, 2, 5]) else
    if A = {2, 3, 5} then (1, ![3, 4, 0, 1, 5, 2]) else
    if A = {2, 4, 5} then (1, ![3, 4, 0, 5, 1, 2]) else
    if A = {3, 4, 5} then (1, ![3, 4, 5, 0, 1, 2]) else
    (0, id)
  | 1, A =>
    if A = {0, 3, 4} then (2, ![0, 1, 2, 3, 4, 5]) else
    if A = {0, 3, 5} then (2, ![0, 1, 2, 3, 5, 4]) else
    if A = {0, 4, 5} then (2, ![0, 1, 2, 5, 3, 4]) else
    if A = {1, 3, 4} then (2, ![1, 0, 2, 3, 4, 5]) else
    if A = {1, 3, 5} then (2, ![1, 0, 2, 3, 5, 4]) else
    if A = {1, 4, 5} then (2, ![1, 0, 2, 5, 3, 4]) else
    if A = {2, 3, 4} then (2, ![1, 2, 0, 3, 4, 5]) else
    if A = {2, 3, 5} then (2, ![1, 2, 0, 3, 5, 4]) else
    if A = {2, 4, 5} then (2, ![1, 2, 0, 5, 3, 4]) else
    if A = {3, 4, 5} then (5, ![0, 1, 2, 3, 4, 5]) else
    (0, id)
  | 2, A =>
    if A = {1, 3, 5} then (3, ![0, 2, 1, 3, 4, 5]) else
    if A = {1, 4, 5} then (3, ![0, 2, 1, 4, 3, 5]) else
    if A = {2, 3, 5} then (3, ![0, 1, 2, 3, 4, 5]) else
    if A = {2, 4, 5} then (3, ![0, 1, 2, 4, 3, 5]) else
    (0, id)
  | 3, A =>
    if A = {1, 4, 5} then (4, ![0, 1, 2, 3, 4, 5]) else
    (0, id)
  | 4, A =>
    (0, id)
  | 5, A =>
    (0, id)

def good (F : Family) : Prop :=
  (∀ A ∈ F, A.card = 3) ∧ (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma step_ok : ∀ i : Fin 6, ∀ A : E,
    A.card = 3 → A ∉ lines i → (∀ B ∈ lines i, (A ∩ B).card ≤ 1) →
    (∀ x y, (step i A).2 x = (step i A).2 y → x = y) ∧
    (insert A (lines i)).image (fun B => B.image (step i A).2) = lines (step i A).1 := by
  decide +kernel

lemma classify_lines (F : Family) (h : good F) :
    ∃ i : Fin 6, ∃ f : Fin 6 → Fin 6, Function.Injective f ∧
      F.image (fun A => A.image f) = lines i := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, id, fun _ _ h => h, rfl⟩
  | @insert A F hA ih =>
    obtain ⟨i, f, hf, he⟩ := ih
      ⟨fun B hB => h.1 B (mem_insert_of_mem hB),
       fun B hB C hC hn => h.2 B (mem_insert_of_mem hB) C (mem_insert_of_mem hC) hn⟩
    have ha : (A.image f).card = 3 := by rw [card_image_of_injective _ hf]; exact h.1 A (mem_insert_self _ _)
    have hn : A.image f ∉ lines i := by
      rw [← he]
      intro hh
      obtain ⟨B, hB, hBA⟩ := mem_image.mp hh
      exact hA ((image_injective hf hBA) ▸ hB)
    have hb : ∀ B ∈ lines i, (A.image f ∩ B).card ≤ 1 := by
      rw [← he]
      intro B hB
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hB
      rw [← image_inter _ _ hf, card_image_of_injective _ hf]
      exact h.2 A (mem_insert_self _ _) C (mem_insert_of_mem hC) (fun e => hA (e ▸ hC))
    obtain ⟨hp, hs⟩ := step_ok i (A.image f) ha hn hb
    refine ⟨(step i (A.image f)).1, (step i (A.image f)).2 ∘ f, fun a b hab => hf (hp _ _ hab), ?_⟩
    rw [← hs, ← he, ← image_insert, image_image]
    congr 1
    funext B
    exact (image_image).symm

def lr (F : Family) (A : E) : ℕ :=
  if A.card ≤ 2 then A.card else if A.card = 3 ∧ A ∈ F then 2 else 3

def idx (i : Fin 6) : Fin 8 := ⟨i.val + 2, by omega⟩

lemma lr_eq : ∀ (i : Fin 6) (A : E), lr (lines i) A = sixElementCatalog (idx i) A := by
  decide +kernel

lemma iso_of_injective {n : ℕ} {r s : Finset (Fin n) → ℕ} (f : Fin n → Fin n)
    (hf : Function.Injective f) (h : ∀ A, s (A.image f) = r A) : IsIso r s := by
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  exact ⟨f, p.symm, p.left_inv, p.right_inv, h⟩

lemma classify_lr (F : Family) (h : good F) : ∃ i : Fin 8, IsIso (lr F) (sixElementCatalog i) := by
  obtain ⟨i, f, hf, he⟩ := classify_lines F h
  refine ⟨idx i, iso_of_injective f hf (fun A => ?_)⟩
  rw [← lr_eq, ← he]
  have hm : A.image f ∈ F.image (fun B => B.image f) ↔ A ∈ F := by
    simp only [mem_image]
    constructor
    · rintro ⟨B, hB, hBA⟩
      exact (image_injective hf hBA) ▸ hB
    · exact fun hA => ⟨A, hA, rfl⟩
  simp [lr, card_image_of_injective _ hf, hm]

lemma comp_card (A : E) : (univ \ A).card = 6 - A.card := by
  rw [card_sdiff_of_subset (subset_univ A)]
  rfl

lemma comp_comp (A : E) : (univ \ (univ \ A)) = A :=
  Finset.sdiff_sdiff_eq_self (subset_univ A)

lemma classify_sc (r : E → ℕ) (hr : IsRankMatroid r) (hs : IsSimple r) (hc : IsCosimple r) :
    ∃ i : Fin 8, IsIso r (sixElementCatalog i) := by
  have large : ∀ A : E, 4 ≤ A.card → r A = r univ := by
    intro A hA
    have := hc (univ \ A) (by rw [comp_card]; omega)
    rw [dualRank, comp_comp] at this
    have hm := hr.2.1 A univ (subset_univ _)
    have hpos : 0 < (univ \ A).card ∨ A = univ := by
      have h := comp_card A
      have ht := card_finset_fin_le A
      by_cases he : A = univ
      · exact Or.inr he
      · have : A.card < 6 := by
          have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, he⟩)
          simpa using hh
        omega
    rcases hpos with hpos | rfl
    · omega
    · rfl
  have h2 : r ({0, 1} : E) = 2 := hs _ (by decide)
  have h4 : r ({0, 1, 2, 3} : E) = r univ := large _ (by decide)
  have hmin := hr.2.1 ({0, 1} : E) univ (subset_univ _)
  have hmax := hr.1 ({0, 1, 2, 3} : E)
  have hcard4 : ({0, 1, 2, 3} : E).card = 4 := by decide
  rw [h2] at hmin
  rw [h4, hcard4] at hmax
  have triple : ∀ A : E, A.card = 3 → 2 ≤ r A ∧ r A ≤ 3 ∧ r univ ≤ r A + 1 := by
    intro A hA
    obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (s := A) (n := 2) (by omega)
    have hmon := hr.2.1 B A hBA
    have hbound := hr.1 A
    have hsmall := hs B (by omega)
    have hlt : A.card < (univ : E).card := by rw [hA]; decide
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hbig := large (insert x A) (by rw [card_insert_of_notMem hx, hA])
    have hsub := hr.2.2 A {x}
    have hu : A ∪ {x} = insert x A := by ext y; simp [or_comm]
    have hb := hr.1 ({x} : E)
    rw [hu, hbig] at hsub
    rw [hB] at hsmall
    simp at hb
    omega
  rcases (show r univ = 2 ∨ r univ = 3 ∨ r univ = 4 by omega) with hr2 | hr3 | hr4
  · refine ⟨0, iso_of_injective id (fun _ _ h => h) (fun A => ?_)⟩
    rw [image_id]
    change min A.card 2 = r A
    by_cases hA : A.card ≤ 2
    · rw [hs _ hA, min_eq_left hA]
    · rw [min_eq_right (by omega)]
      have h := hr.2.1 A univ (subset_univ _)
      by_cases ht : A.card = 3
      · have := triple A ht; omega
      · rw [large A (by omega), hr2]
  · let F : Family := univ.filter (fun A : E => A.card = 3 ∧ r A = 2)
    have he : r = lr F := by
      funext A
      by_cases hA : A.card ≤ 2
      · simp [lr, hA, hs _ hA]
      · by_cases ht : A.card = 3
        · have := triple A ht
          simp only [lr, hA, if_false, ht, true_and, F, mem_filter, mem_univ]
          by_cases hh : r A = 2 <;> simp [hh] <;> omega
        · rw [large A (by omega), hr3]
          simp [lr, hA, ht]
    have hg : good F := by
      constructor
      · intro A ha
        exact (mem_filter.mp ha).2.1
      · intro A ha B hb hn
        obtain ⟨hA, hRA⟩ := (mem_filter.mp ha).2
        obtain ⟨hB, hRB⟩ := (mem_filter.mp hb).2
        have hi := card_le_card (inter_subset_left : A ∩ B ⊆ A)
        have hi' : (A ∩ B).card < 3 := by
          by_contra! hh
          have ha' := eq_of_subset_of_card_le (inter_subset_left : A ∩ B ⊆ A) (by omega)
          have hb' := eq_of_subset_of_card_le (inter_subset_right : A ∩ B ⊆ B) (by omega)
          exact hn (ha'.symm.trans hb')
        have hu := card_union_add_card_inter A B
        have hsub := hr.2.2 A B
        rw [large (A ∪ B) (by omega), hr3, hs _ (by omega), hRA, hRB] at hsub
        omega
    rw [he]
    exact classify_lr F hg
  · refine ⟨1, iso_of_injective id (fun _ _ h => h) (fun A => ?_)⟩
    rw [image_id]
    change min A.card 4 = r A
    by_cases hA : A.card ≤ 2
    · rw [hs _ hA, min_eq_left (by omega)]
    · by_cases ht : A.card = 3
      · have := triple A ht
        rw [ht]
        omega
      · rw [min_eq_right (by omega), large A (by omega), hr4]

lemma conn_sc (r : E → ℕ) (hr : IsRankMatroid r) (hc : Is3Connected r) :
    IsSimple r ∧ IsCosimple r := by
  have H : ∀ A : E, A.card ≤ 2 → r A = A.card ∧ r (univ \ A) = r univ := by
    intro A hA
    have h1 := hr.1 A
    have h2 := hr.2.1 (univ \ A) univ (subset_univ _)
    rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega) with h | h | h
    · have he := card_eq_zero.mp h
      subst A
      simp at *
      omega
    · have := hc.1 A (by omega) (by omega)
      omega
    · have := hc.2 A (by omega) (by omega)
      omega
  exact ⟨fun A hA => (H A hA).1, fun A hA => by
    rw [dualRank, (H A hA).2]
    omega⟩

def sig {n : ℕ} (r : Finset (Fin n) → ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (r univ, (univ.filter fun A => A.card = 3 ∧ r A = 2).card,
    (univ.filter fun A => A.card = 3 ∧ r A = 2 ∧ r (univ \ A) = 2).card,
    (univ.filter fun A => A.card = 4 ∧ r A = 3).card)

lemma iso_sig {n : ℕ} {r s : Finset (Fin n) → ℕ} (h : IsIso r s) : sig r = sig s := by
  obtain ⟨f, g, hfg, hgf, hr⟩ := h
  have hf : Function.Injective f := fun a b hab => by rw [← hfg a, ← hfg b, hab]
  have hsur : Function.Surjective f := fun b => ⟨g b, hgf b⟩
  have hu := image_univ_of_surjective hsur
  have hcomp (A : Finset (Fin n)) : (univ \ A).image f = univ \ A.image f := by rw [image_sdiff _ _ hf, hu]
  have hbij : Function.Bijective (fun A : Finset (Fin n) => A.image f) :=
    Finite.injective_iff_bijective.mp (image_injective hf)
  have count (P : ℕ → ℕ → ℕ → Prop) [DecidablePred (fun A : Finset (Fin n) => P A.card (r A) (r (univ \ A)))]
      [DecidablePred (fun A : Finset (Fin n) => P A.card (s A) (s (univ \ A)))] :
      (univ.filter (fun A => P A.card (r A) (r (univ \ A)))).card =
      (univ.filter (fun A => P A.card (s A) (s (univ \ A)))).card := by
    apply card_bijective _ hbij
    intro A
    simp only [mem_filter, mem_univ, true_and, card_image_of_injective _ hf, hr, ← hcomp]
  unfold sig
  rw [← hr univ, hu, count (fun a b _ => a = 3 ∧ b = 2),
    count (fun a b c => a = 3 ∧ b = 2 ∧ c = 2), count (fun a b _ => a = 4 ∧ b = 3)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma distinct_sig : ∀ i j : Fin 8, i ≠ j → sig (sixElementCatalog i) ≠ sig (sixElementCatalog j) := by
  decide +kernel

lemma rankR6_not_conn : ¬ Is3Connected rankR6 := by
  intro h
  have hh := h.2 ({0, 1, 2} : E) (by decide) (by decide)
  have hb : ¬ (rankR6 univ + 2 ≤ rankR6 {0, 1, 2} + rankR6 (univ \ {0, 1, 2})) := by decide
  exact hb hh

lemma rankR6_iso_not_conn (r : E → ℕ) (h : IsIso r rankR6) : ¬ Is3Connected r := by
  obtain ⟨f, g, hfg, hgf, hr⟩ := h
  have hf : Function.Injective f := fun a b hab => by rw [← hfg a, ← hfg b, hab]
  have hu := image_univ_of_surjective (f := f) (fun b => ⟨g b, hgf b⟩)
  intro hc
  apply rankR6_not_conn
  constructor <;> intro A ha hb
  all_goals
    have hA : (A.image g).image f = A := by
      rw [image_image]
      simp [Function.comp_def, hgf, image_id']
    have hcard := card_image_of_injective (A.image g) hf
    rw [hA] at hcard
    have hrA := hr (A.image g)
    have hrC := hr (univ \ A.image g)
    rw [hA] at hrA
    rw [image_sdiff _ _ hf, hu, hA] at hrC
    have hrU := hr univ
    rw [hu] at hrU
  · have := hc.1 (A.image g) (by omega) (by omega)
    omega
  · have := hc.2 (A.image g) (by omega) (by omega)
    omega

lemma classify_conn (r : E → ℕ) (hr : IsRankMatroid r) (hc : Is3Connected r) :
    ∃ i : Fin 7, IsIso r (sixElementCatalog i.castSucc) := by
  obtain ⟨hs, hd⟩ := conn_sc r hr hc
  obtain ⟨i, hi⟩ := classify_sc r hr hs hd
  have hn : i.val < 7 := by
    by_contra! hh
    have he : i = 7 := Fin.ext (by omega)
    subst i
    exact rankR6_iso_not_conn r hi hc
  exact ⟨⟨i.val, hn⟩, hi⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma catalog_valid : ∀ i : Fin 8, IsRankMatroid (sixElementCatalog i) ∧
      IsSimple (sixElementCatalog i) ∧ IsCosimple (sixElementCatalog i) := by
  unfold IsRankMatroid IsCosimple IsSimple
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma catalog_conn : ∀ i : Fin 7, Is3Connected (sixElementCatalog i.castSucc) := by
  unfold Is3Connected
  decide +kernel

lemma dual_0 : IsIso (dualRank (uniformRank 3 6)) (uniformRank 3 6) := by
  apply iso_of_injective ![0, 1, 2, 3, 4, 5]
  · decide
  · decide +kernel

lemma dual_1 : IsIso (dualRank rankP6) rankP6 := by
  apply iso_of_injective ![3, 4, 5, 0, 1, 2]
  · decide
  · decide +kernel

lemma dual_2 : IsIso (dualRank rankQ6) rankQ6 := by
  apply iso_of_injective ![5, 1, 2, 3, 4, 0]
  · decide
  · decide +kernel

lemma dual_3 : IsIso (dualRank rankW3) rankW3 := by
  apply iso_of_injective ![1, 0, 4, 5, 2, 3]
  · decide
  · decide +kernel

lemma dual_4 : IsIso (dualRank rankMK4) rankMK4 := by
  apply iso_of_injective ![0, 1, 4, 3, 2, 5]
  · decide
  · decide +kernel

lemma dual_5 : IsIso (dualRank rankR6) rankR6 := by
  apply iso_of_injective ![0, 1, 2, 3, 4, 5]
  · decide
  · decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma graph_eq : rankMK4 = graphicRankK4 := by
  funext A
  exact (by decide +kernel : ∀ B : E, rankMK4 B = graphicRankK4 B) A

lemma relax_mk : relaxRank rankMK4 {1, 4, 5} = rankW3 := by
  funext A
  exact (by decide +kernel : ∀ B : E, relaxRank rankMK4 {1, 4, 5} B = rankW3 B) A

lemma dual_uniform : dualRank (uniformRank 2 6) = uniformRank 4 6 := by
  funext A
  exact (by decide +kernel : ∀ B : E, dualRank (uniformRank 2 6) B = uniformRank 4 6 B) A

lemma relax_f : relaxRank rankF7 {2, 4, 5} = rankF7Minus := by
  funext A
  exact (by decide +kernel : ∀ B : Finset (Fin 7), relaxRank rankF7 {2, 4, 5} B = rankF7Minus B) A

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma fano_valid : IsRankMatroid rankF7 ∧ Is3Connected rankF7 ∧
    IsCircuitHyperplane rankF7 {2, 4, 5} := by
  unfold IsRankMatroid Is3Connected IsCircuitHyperplane
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma fminus_valid : IsRankMatroid rankF7Minus ∧ Is3Connected rankF7Minus ∧
    IsRankMatroid (dualRank rankF7Minus) ∧ Is3Connected (dualRank rankF7Minus) := by
  unfold IsRankMatroid Is3Connected
  decide +kernel

lemma noniso {n : ℕ} {r s : Finset (Fin n) → ℕ} (h : sig r ≠ sig s) : ¬ IsIso r s :=
  fun hi => h (iso_sig hi)

end OMA.P_mo_177242

open OMA.P_mo_177242

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_177242.main := by
  refine ⟨catalog_valid, catalog_conn, rankR6_not_conn, fun i j hij => noniso (distinct_sig i j hij),
    classify_conn, classify_sc, ⟨graph_eq, ?_, relax_mk, dual_uniform, dual_0, dual_1,
      dual_2, dual_5, dual_3, dual_4⟩, ?_⟩
  · unfold IsCircuitHyperplane
    decide +kernel
  · exact ⟨fano_valid.1, fano_valid.2.1, fano_valid.2.2, relax_f, fminus_valid.1,
      fminus_valid.2.1, fminus_valid.2.2.1, fminus_valid.2.2.2, noniso (by decide +kernel),
      noniso (by decide +kernel), noniso (by decide +kernel), noniso (by decide +kernel),
      noniso (by decide +kernel)⟩
