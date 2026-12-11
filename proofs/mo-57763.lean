import OMAStatements.S_mo_57763
import Mathlib

namespace OMA.Sol57763
open OMA.S_mo_57763

theorem prefix_self (s : Stem) : StemPrefix s s := ⟨[], by simp⟩

theorem same_stem_compat {F : Baire → Prop} (hdir : IsDirected F) (p q : HechlerCond F)
    (h : p.stem = q.stem) : Compatible (HechlerLe (F := F)) p q := by
  obtain ⟨b, hb, hpb, hqb⟩ := hdir p.bound q.bound p.bound_mem q.bound_mem
  refine ⟨⟨p.stem, b, hb⟩, ⟨prefix_self _, hpb, fun n hn h' => absurd hn (by simp; omega)⟩,
    ⟨⟨[], by simp [h]⟩, hqb, fun n hn h' => absurd hn (by simp [h]; omega)⟩⟩

theorem supList_ge (f0 : Baire) : ∀ (es : List Baire) (e : Baire), (e = f0 ∨ e ∈ es) →
    ∀ n, e n ≤ supList f0 es n
  | [], e, h, n => by
    rcases h with rfl | h
    · exact le_refl _
    · simp at h
  | a :: es, e, h, n => by
    simp only [supList, ptMax]
    rcases h with h | h
    · rw [h]; exact le_trans (supList_ge f0 es f0 (Or.inl rfl) n) (le_max_right _ _)
    · rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (supList_ge f0 es e (Or.inr h) n) (le_max_right _ _)

theorem supList_le (f0 : Baire) (n c : Nat) : ∀ (es : List Baire),
    (∀ e : Baire, (e = f0 ∨ e ∈ es) → e n ≤ c) → supList f0 es n ≤ c
  | [], h => h f0 (Or.inl rfl)
  | a :: es, h => by
    simp only [supList, ptMax]
    exact max_le (h a (Or.inr (List.mem_cons_self))) (supList_le f0 n c es
      (fun e he => h e (he.imp id (fun h' => List.mem_cons_of_mem _ h'))))

theorem supList_lt (f0 : Baire) (n c : Nat) (es : List Baire)
    (h : ∀ e : Baire, (e = f0 ∨ e ∈ es) → e n < c) : supList f0 es n < c := by
  have := supList_le f0 n (c - 1) es (fun e he => by have := h e he; omega)
  have := h f0 (Or.inl rfl)
  omega

theorem mem_iff {F : Baire → Prop} (p : JechCond F) (e : Baire) :
    (e = p.head.val ∨ e ∈ p.tail.map Subtype.val) ↔ ∃ he : F e, JechMem ⟨e, he⟩ p := by
  constructor
  · rintro (rfl | h)
    · exact ⟨p.head.property, Or.inl rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact ⟨x.property, Or.inr hx⟩
  · rintro ⟨he, h | h⟩
    · left; rw [← h]
    · right; exact List.mem_map.2 ⟨_, h, rfl⟩

theorem jech_mono {F : Baire → Prop} (hmax : ClosedUnderMax F) (p q : JechCond F)
    (h : JechLe q p) : HechlerLe (jechToHechler hmax q) (jechToHechler hmax p) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun n => ?_, fun n hn hlen => ?_⟩
  · apply supList_le
    intro e he
    obtain ⟨hF, hm⟩ := (mem_iff p e).1 he
    exact supList_ge _ _ e ((mem_iff q e).2 ⟨hF, h2 _ hm⟩) n
  · apply supList_lt
    intro e he
    obtain ⟨hF, hm⟩ := (mem_iff p e).1 he
    exact h3 ⟨e, hF⟩ hm n hn hlen

theorem jech_compat {F : Baire → Prop} (hmax : ClosedUnderMax F) (p q : JechCond F) :
    Compatible (JechLe (F := F)) p q ↔
      Compatible (HechlerLe (F := F)) (jechToHechler hmax p) (jechToHechler hmax q) := by
  constructor
  · rintro ⟨r, h1, h2⟩
    exact ⟨_, jech_mono hmax _ _ h1, jech_mono hmax _ _ h2⟩
  · rintro ⟨r, h1, h2⟩
    let r' : JechCond F := ⟨r.stem, p.head, p.tail ++ (q.head :: q.tail)⟩
    have memp : ∀ e, JechMem e p → JechMem e r' := by
      rintro e (h | h)
      · exact Or.inl h
      · exact Or.inr (List.mem_append_left _ h)
    have memq : ∀ e, JechMem e q → JechMem e r' := by
      rintro e (h | h)
      · exact Or.inr (List.mem_append_right _ (h ▸ List.mem_cons_self))
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    refine ⟨r', ⟨h1.1, memp, fun e he n hn hlen => ?_⟩, ⟨h2.1, memq, fun e he n hn hlen => ?_⟩⟩
    · have := h1.2.2 n hn hlen
      have hle := supList_ge p.head.val (p.tail.map Subtype.val) e.val
        ((mem_iff p e.val).2 ⟨e.property, he⟩) n
      exact lt_of_le_of_lt hle this
    · have := h2.2.2 n hn hlen
      have hle := supList_ge q.head.val (q.tail.map Subtype.val) e.val
        ((mem_iff q e.val).2 ⟨e.property, he⟩) n
      exact lt_of_le_of_lt hle this

theorem ext_stem (s : Stem) (f : Baire) (m : Nat) (hm : s.length ≤ m) (t : Stem)
    (ht : t = s ++ (List.range (m + 1 - s.length)).map (fun i => f (s.length + i) + 1)) :
    t.length = m + 1 ∧ ∀ n (hn : n < t.length), s.length ≤ n → t[n] = f n + 1 := by
  subst ht
  refine ⟨by simp; omega, fun n hn hle => ?_⟩
  rw [List.getElem_append_right (by omega)]
  simp only [List.getElem_map, List.getElem_range]
  congr 2
  omega

end OMA.Sol57763

open OMA.Sol57763 in
/-- Same-stem conditions are compatible under directedness (so antichains inject into stems);
Jech's poset maps onto D(F) via finite suprema; boundedness / countable density obstruct
dominating reals by diagonalization; the concrete families are checked directly. -/
theorem OMA.solution : type_of% @OMA.S_mo_57763.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro F hdir
    refine ⟨fun s f g hf hg => same_stem_compat hdir ⟨s, f, hf⟩ ⟨s, g, hg⟩ rfl, ?_⟩
    intro A hA
    refine ⟨fun p => Encodable.encode p.1.stem, ?_⟩
    intro p q h
    have hs : p.1.stem = q.1.stem := Encodable.encode_injective h
    by_contra hne
    exact hA p.1 q.1 p.2 q.2 (fun e => hne (Subtype.ext e)) (same_stem_compat hdir _ _ hs)
  · intro F hmax
    refine ⟨fun p q h => jech_mono hmax p q h, fun p q => jech_compat hmax p q, ?_⟩
    intro r
    refine ⟨⟨r.stem, ⟨r.bound, r.bound_mem⟩, []⟩, ?_⟩
    cases r
    rfl
  · intro F b hb p N
    obtain ⟨N', hN'⟩ := hb p.bound p.bound_mem
    let m := max (max N N') p.stem.length
    set t := p.stem ++ (List.range (m + 1 - p.stem.length)).map
      (fun i => p.bound (p.stem.length + i) + 1) with ht
    obtain ⟨hlen, hget⟩ := ext_stem p.stem p.bound m (le_max_right _ _) t ht
    refine ⟨⟨t, p.bound, p.bound_mem⟩, m, by simp only [hlen]; omega, ?_, le_trans
      (le_max_left _ _) (le_max_left _ _), ?_⟩
    · refine ⟨⟨_, ht⟩, fun n => le_refl _, fun n hn hle => ?_⟩
      rw [hget n hn hle]; omega
    · rw [hget m (by simp only [hlen]; omega) (le_max_right _ _)]
      have := hN' m (le_trans (le_max_right _ _) (le_max_left _ _)) trivial
      omega
  · intro F enum henum
    refine ⟨fun n => (Finset.range (n + 1)).sup (fun i => enum i n), ?_⟩
    intro f hf
    obtain ⟨i, rfl⟩ := henum f hf
    exact ⟨i, fun n hn _ => Finset.le_sup (f := fun i => enum i n)
      (Finset.mem_range.2 (by omega))⟩
  · intro P p0 le d D htrans hD hFD
    choose qf kf hqf using fun i n => d.dense n (D i)
    let g : OMA.S_mo_57763.Baire := fun n => (Finset.range (n + 1)).sup (fun i => kf i n) + 1
    obtain ⟨q, N, _, hdom⟩ := hFD g p0
    obtain ⟨i, hi⟩ := hD q
    let n := max N i
    have h1 := hdom n (kf i n) (qf i n) (le_max_left _ _) (htrans _ _ _ (hqf i n).1 hi)
      (hqf i n).2
    have h2 : kf i n ≤ (Finset.range (n + 1)).sup (fun i => kf i n) :=
      Finset.le_sup (f := fun i => kf i n) (Finset.mem_range.2 (by omega))
    have h3 : g n = (Finset.range (n + 1)).sup (fun i => kf i n) + 1 := rfl
    omega
  · intro F A hdir _ hdomA g p
    obtain ⟨f, hfF, N, hN⟩ := hdomA g
    obtain ⟨h, hhF, hfh, hph⟩ := hdir f p.bound hfF p.bound_mem
    refine ⟨⟨p.stem, h, hhF⟩, N, ⟨prefix_self _, hph, fun n hn h' => absurd hn (by simp; omega)⟩,
      ?_⟩
    intro r m hm hrq hNm hpm hAm
    have := hrq.2.2 m hm hpm
    exact lt_of_le_of_lt (le_trans (hN m hNm hAm) (hfh m)) this
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g hf hg
      refine ⟨OMA.S_mo_57763.ptMax f g, ?_, fun n => le_max_left _ _, fun n => le_max_right _ _⟩
      intro M
      obtain ⟨N1, h1⟩ := hf M
      obtain ⟨N2, h2⟩ := hg M
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have a := h1 n (le_trans (le_max_left _ _) hn)
      have b := h2 n (le_trans (le_max_right _ _) hn)
      simp only [OMA.S_mo_57763.ptMax]
      rcases le_total (f n) (g n) with hfg | hfg
      · rw [max_eq_right hfg]; exact b
      · rw [max_eq_left hfg]; exact a
    · intro f g hg hfg M
      obtain ⟨N, hN⟩ := hg M
      exact ⟨N, fun n hn => le_trans (Nat.add_le_add_right (hfg n) M) (hN n hn)⟩
    · intro f hf
      obtain ⟨N, hN⟩ := hf 1
      refine ⟨fun n => if n = N then f n + 1 else f n, ?_, fun n => ?_, N, by simp⟩
      · intro M
        obtain ⟨N', hN'⟩ := hf M
        refine ⟨max N' (N + 1), fun n hn => ?_⟩
        have : n ≠ N := by omega
        simp only [this, if_false]
        exact hN' n (le_trans (le_max_left _ _) hn)
      · show f n ≤ (if n = N then f n + 1 else f n)
        split <;> omega
    · intro f hf
      obtain ⟨N, hN⟩ := hf 0
      exact ⟨N, fun n hn _ => by have := hN n hn; simp at this ⊢; omega⟩
  · refine ⟨fun f g _ _ => ⟨OMA.S_mo_57763.ptMax f g, trivial, fun n => le_max_left _ _,
      fun n => le_max_right _ _⟩, fun _ _ _ _ => trivial, fun g => ⟨g, trivial, 0,
      fun n _ _ => le_refl _⟩⟩
