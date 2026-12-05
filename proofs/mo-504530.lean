import OMAStatements.S_mo_504530
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

-- Problem: mo-504530 (An explicit easily computable-and-invertible mapping between permutations?)
-- Upstream: statements/mo-504530.lean (declaration OMA.S_mo_504530.main)
--
-- Proof outline.  Consider the bipartite graph whose left vertices are the ordered rows
-- `a : Fin 27 ↪ Fin 52` and whose right vertices are the pairs `(i, b)` with `i : Fin 27` and
-- `b : Fin 26 → Fin 52`, with `a` adjacent to `(i, fun j => a (i.succAbove j))` for each `i`.
--
-- (1) Every left vertex has exactly 27 neighbours, since the first coordinate of the neighbour
--     remembers `i`.
-- (2) Every right vertex `(i, b)` has at most 26 neighbours: if `b = fun j => a (i.succAbove j)`
--     then `b` is injective and `a i` is a card missing from `b`, so `a ↦ a i` injects the fibre
--     into the 52 - 26 = 26 cards outside the range of `b`.
-- (3) Hall's condition follows by double counting the edges from a set `s` of left vertices:
--     27 * #s is at most 26 times the size of the neighbourhood, hence `#s <= #(neighbourhood)`.
-- (4) Hall's theorem gives an injective `f` with `f a` a neighbour of `a`.  The assistant hides
--     the position `(f a).1`; the magician, seeing `(i, b)`, looks for the unique row `a` with
--     `f a = (i, b)` and announces `a i`.  Injectivity of `f` makes this well defined, and for the
--     row `a` itself the search finds `a`, so the announcement is `a (assistant a)`.

/-!
# The 27-card trick with a 52-card deck

Bipartite graph between ordered rows `a : Fin 27 ↪ Fin 52` (left) and what the magician sees,
`(i, fun j => a (i.succAbove j))` (right).  Every left vertex has degree 27, every right vertex
has degree at most 26, so Hall's condition holds by double counting and a matching saturating the
left side exists.  The matching gives the assistant's choice, and its injectivity makes the
magician's announcement well defined.
-/

open Finset

namespace mo504530

abbrev Lft := Fin 27 ↪ Fin 52

abbrev Rgt := Fin 27 × (Fin 26 → Fin 52)

/-- What the magician sees when the assistant hides position `i` of the row `a`. -/
noncomputable def nb (a : Lft) : Finset Rgt :=
  Finset.univ.image (fun i : Fin 27 => (i, fun j : Fin 26 => a (i.succAbove j)))

lemma nb_card (a : Lft) : #(nb a) = 27 := by
  have hinj : Function.Injective (fun i : Fin 27 => (i, fun j : Fin 26 => a (i.succAbove j))) :=
    fun i i' h => congrArg Prod.fst h
  unfold nb
  rw [Finset.card_image_of_injective _ hinj]
  simp

lemma mem_nb {a : Lft} {i : Fin 27} {b : Fin 26 → Fin 52} :
    (i, b) ∈ nb a ↔ ∀ j, a (i.succAbove j) = b j := by
  unfold nb
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i', hi', h⟩
    rw [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    intro j
    exact congrFun h2 j
  · intro h
    exact ⟨i, Finset.mem_univ _, by rw [Prod.mk.injEq]; exact ⟨rfl, funext h⟩⟩

set_option maxRecDepth 10000 in
/-- A right vertex has at most 26 preimages: the hidden card is not among the visible ones. -/
lemma fibre_card_le (i : Fin 27) (b : Fin 26 → Fin 52) :
    #(Finset.univ.filter (fun a : Lft => (i, b) ∈ nb a)) ≤ 26 := by
  classical
  by_cases hne : (Finset.univ.filter (fun a : Lft => (i, b) ∈ nb a)).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    rw [Finset.mem_filter] at ha₀
    have hb0 : ∀ j, b j = a₀ (i.succAbove j) := fun j => ((mem_nb.mp ha₀.2) j).symm
    have hb_inj : Function.Injective b := by
      intro j j' hjj
      have h1 : a₀ (i.succAbove j) = a₀ (i.succAbove j') := by
        rw [← hb0 j, ← hb0 j']
        exact hjj
      exact (Fin.succAboveEmb i).injective (a₀.injective h1)
    have himg : #(Finset.univ.image b) = 26 := by
      rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
    have hmap : ∀ a ∈ (Finset.univ.filter (fun a : Lft => (i, b) ∈ nb a)),
        a i ∈ (Finset.univ \ Finset.univ.image b) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨j, hjmem, hj⟩ := hmem
      have h1 : a (i.succAbove j) = a i := by
        rw [mem_nb.mp ha.2]
        exact hj
      exact Fin.succAbove_ne i j (a.injective h1)
    have hinj_on : Set.InjOn (fun a : Lft => a i)
        ↑(Finset.univ.filter (fun a : Lft => (i, b) ∈ nb a)) := by
      intro a ha a' ha' heq
      rw [Finset.mem_coe, Finset.mem_filter] at ha ha'
      have h1 : ∀ j, a (i.succAbove j) = a' (i.succAbove j) := by
        intro j
        rw [mem_nb.mp ha.2, mem_nb.mp ha'.2]
      have hall : ∀ k : Fin 27, a k = a' k := by
        rw [Fin.forall_iff_succAbove i]
        exact ⟨heq, h1⟩
      exact Function.Embedding.ext hall
    calc #(Finset.univ.filter (fun a : Lft => (i, b) ∈ nb a))
        ≤ #(Finset.univ \ Finset.univ.image b) :=
          Finset.card_le_card_of_injOn (fun a : Lft => a i) hmap hinj_on
      _ = 26 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), himg, Finset.card_univ,
            Fintype.card_fin]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

/-- Hall's condition: double counting the edges between `s` and its neighbourhood. -/
lemma hall_cond (s : Finset Lft) : #s ≤ #(s.biUnion nb) := by
  classical
  set E : Finset (Lft × Rgt) := (s.product Finset.univ).filter (fun p => p.2 ∈ nb p.1) with hE
  have hmemE : ∀ p : Lft × Rgt, p ∈ E ↔ (p.1 ∈ s ∧ p.2 ∈ nb p.1) := by
    rintro ⟨p1, p2⟩
    rw [hE]
    simp
  have hfib : ∀ a ∈ s, #(E.filter (fun p : Lft × Rgt => p.1 = a)) = 27 := by
    intro a ha
    have hset : E.filter (fun p : Lft × Rgt => p.1 = a) = (nb a).image (fun y => (a, y)) := by
      ext p
      rw [Finset.mem_filter, hmemE, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨p.2, h3 ▸ h2, Prod.ext h3.symm rfl⟩
      · rintro ⟨y, hy, hpy⟩
        rw [← hpy]
        exact ⟨⟨ha, hy⟩, rfl⟩
    rw [hset, Finset.card_image_of_injective _ (fun y y' h => by simpa using h), nb_card a]
  have hEfib : ∀ y ∈ s.biUnion nb, #(E.filter (fun p : Lft × Rgt => p.2 = y)) ≤ 26 := by
    intro y hy
    have hset : E.filter (fun p : Lft × Rgt => p.2 = y)
        = (s.filter (fun a => y ∈ nb a)).image (fun a => (a, y)) := by
      ext p
      rw [Finset.mem_filter, hmemE, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨p.1, Finset.mem_filter.2 ⟨h1, h3 ▸ h2⟩, Prod.ext rfl h3.symm⟩
      · rintro ⟨a, ha, hpa⟩
        rw [Finset.mem_filter] at ha
        rw [← hpa]
        exact ⟨⟨ha.1, ha.2⟩, rfl⟩
    rw [hset, Finset.card_image_of_injective _ (fun y y' h => by simpa using h)]
    exact (Finset.card_le_card (Finset.filter_subset_filter (p := fun a : Lft => y ∈ nb a)
      (Finset.subset_univ s))).trans (fibre_card_le y.1 y.2)
  have hA : #E = #s * 27 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := s)
      (fun p hp => ((hmemE p).1 hp).1)]
    exact Finset.sum_const_nat hfib
  have hB : #E ≤ 26 * #(s.biUnion nb) := by
    have hmaps : Set.MapsTo Prod.snd (↑E : Set (Lft × Rgt)) ↑(s.biUnion nb) := by
      intro p hp
      rw [Finset.mem_coe, hmemE] at hp
      exact Finset.mem_biUnion.2 ⟨p.1, hp.1, hp.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ y ∈ s.biUnion nb, #(E.filter (fun p : Lft × Rgt => p.2 = y))
        ≤ ∑ y ∈ s.biUnion nb, 26 := Finset.sum_le_sum hEfib
      _ = #(s.biUnion nb) * 26 := Finset.sum_const_nat (fun a ha => rfl)
      _ = 26 * #(s.biUnion nb) := Nat.mul_comm _ _
  omega

/-- The magician's announcement: from what he sees, the hidden card is forced by injectivity. -/
noncomputable def mkMagician (f : Lft → Rgt) (i : Fin 27) (b : Fin 26 → Fin 52) : Fin 52 :=
  if h : ∃ a : Lft, f a = (i, b) then (Classical.choose h) i else 0

lemma mkMagician_spec {f : Lft → Rgt} (hf : Function.Injective f) {a : Lft} {i : Fin 27}
    {b : Fin 26 → Fin 52} (h : f a = (i, b)) : mkMagician f i b = a i := by
  classical
  have hne : ∃ a' : Lft, f a' = (i, b) := ⟨a, h⟩
  unfold mkMagician
  rw [dif_pos hne]
  have hc : Classical.choose hne = a := hf (by rw [Classical.choose_spec hne, h])
  rw [hc]

theorem main_thm :
    ∃ (assistant : (Fin 27 ↪ Fin 52) → Fin 27) (magician : Fin 27 → (Fin 26 → Fin 52) → Fin 52),
      ∀ a : Fin 27 ↪ Fin 52,
        magician (assistant a) (fun j => a ((assistant a).succAbove j)) = a (assistant a) := by
  classical
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nb).mp hall_cond
  refine ⟨fun a => (f a).1, mkMagician f, ?_⟩
  intro a
  change mkMagician f (f a).1 (fun j : Fin 26 => a ((f a).1.succAbove j)) = a (f a).1
  have hb : (fun j : Fin 26 => a ((f a).1.succAbove j)) = (f a).2 := by
    funext j
    exact mem_nb.mp (hf_mem a) j
  rw [hb]
  exact mkMagician_spec hf_inj rfl

end mo504530

/-- The 27-card trick with a 52-card deck: existence of an assistant and a magician. -/
theorem OMA.solution : type_of% @OMA.S_mo_504530.main := mo504530.main_thm
