import OMAStatements.S_mo_57763
import Mathlib

open OMA.S_mo_57763

namespace OMA.P_mo_57763

lemma common {F : Baire → Prop} (hd : IsDirected F) (p q : HechlerCond F)
    (hs : p.stem = q.stem) : Compatible HechlerLe p q := by
  obtain ⟨h, hh, hp, hq⟩ := hd p.bound q.bound p.bound_mem q.bound_mem
  refine ⟨⟨p.stem, h, hh⟩, ⟨⟨[], by simp⟩, hp, ?_⟩, ⟨⟨[], by simp [hs]⟩, hq, ?_⟩⟩
  · intro n hn hl
    simp at hn
    omega
  · intro n hn hl
    simp at hn
    rw [← hs] at hl
    omega

lemma sup_le_iff' (f : Baire) (l : List Baire) (n k : Nat) :
    supList f l n ≤ k ↔ f n ≤ k ∧ ∀ e ∈ l, e n ≤ k := by
  induction l with
  | nil => simp [supList]
  | cons e es ih =>
    simp only [supList, ptMax, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

lemma sup_lt_iff' (f : Baire) (l : List Baire) (n k : Nat) :
    supList f l n < k ↔ f n < k ∧ ∀ e ∈ l, e n < k := by
  induction l with
  | nil => simp [supList]
  | cons e es ih =>
    simp only [supList, ptMax, max_lt_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

lemma bound_le {F : Baire → Prop} (hm : ClosedUnderMax F) (p : JechCond F) (n k : Nat) :
    (jechToHechler hm p).bound n ≤ k ↔ ∀ e, JechMem e p → e.val n ≤ k := by
  change supList p.head.val (p.tail.map Subtype.val) n ≤ k ↔ _
  rw [sup_le_iff']
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨h, ht⟩ e (rfl | he)
    · exact h
    · exact ht e he
  · intro h
    exact ⟨h _ (Or.inl rfl), fun e he => h e (Or.inr he)⟩

lemma bound_lt {F : Baire → Prop} (hm : ClosedUnderMax F) (p : JechCond F) (n k : Nat) :
    (jechToHechler hm p).bound n < k ↔ ∀ e, JechMem e p → e.val n < k := by
  change supList p.head.val (p.tail.map Subtype.val) n < k ↔ _
  rw [sup_lt_iff']
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨h, ht⟩ e (rfl | he)
    · exact h
    · exact ht e he
  · intro h
    exact ⟨h _ (Or.inl rfl), fun e he => h e (Or.inr he)⟩

lemma preserves {F : Baire → Prop} (hm : ClosedUnderMax F) (p q : JechCond F)
    (h : JechLe q p) : HechlerLe (jechToHechler hm q) (jechToHechler hm p) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro n
    apply (bound_le hm p n _).2
    intro e he
    exact (bound_le hm q n _).1 (Nat.le_refl _) e (h.2.1 e he)
  · intro n hn hl
    exact (bound_lt hm p n _).2 (fun e he => h.2.2 e he n hn hl)

lemma diagonal (enum : Nat → Baire) :
    ∃ b : Baire, ∀ i n : Nat, i ≤ n → enum i n ≤ b n := by
  refine ⟨fun n => (Finset.range (n+1)).sup (fun i => enum i n), ?_⟩
  intro i n hi
  exact Finset.le_sup (f := fun i => enum i n) (Finset.mem_range.mpr (by omega))

end OMA.P_mo_57763

open OMA.P_mo_57763

theorem OMA.solution : type_of% @OMA.S_mo_57763.main := by
  classical
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro F hd
    constructor
    · intro s f g hf hg
      exact common hd ⟨s, f, hf⟩ ⟨s, g, hg⟩ rfl
    · intro A ha
      refine ⟨fun p => Encodable.encode p.val.stem, ?_⟩
      intro p q he
      apply Subtype.ext
      by_contra hne
      exact ha p.val q.val p.property q.property hne (common hd _ _ (Encodable.encode_injective he))
  · intro F hm
    refine ⟨preserves hm, ?_, ?_⟩
    · intro p q
      constructor
      · rintro ⟨r, hrp, hrq⟩
        exact ⟨jechToHechler hm r, preserves hm p r hrp, preserves hm q r hrq⟩
      · rintro ⟨r, hp, hq⟩
        let t : JechCond F := ⟨r.stem, p.head, p.tail ++ q.head :: q.tail⟩
        refine ⟨t, ⟨hp.1, ?_, ?_⟩, ⟨hq.1, ?_, ?_⟩⟩
        · intro e he
          rcases he with he | he
          · exact Or.inl he
          · exact Or.inr (List.mem_append_left _ he)
        · intro e he n hn hl
          exact (bound_lt hm p n _).1 (hp.2.2 n hn hl) e he
        · intro e he
          exact Or.inr (List.mem_append_right _ (by simpa [JechMem] using he))
        · intro e he n hn hl
          exact (bound_lt hm q n _).1 (hq.2.2 n hn hl) e he
    · intro r
      cases r with
      | mk s f hf => exact ⟨⟨s, ⟨f, hf⟩, []⟩, rfl⟩
  · intro F b hb p N
    obtain ⟨K, hK⟩ := hb p.bound p.bound_mem
    let m := max (max K N) p.stem.length
    have hmK : K ≤ m := by dsimp [m]; omega
    have hmN : N ≤ m := by dsimp [m]; omega
    have hmL : p.stem.length ≤ m := by dsimp [m]; omega
    let l := (List.range (m+1-p.stem.length)).map (fun i => p.bound (p.stem.length+i)+1)
    let q : HechlerCond F := ⟨p.stem ++ l, p.bound, p.bound_mem⟩
    have hlen : q.stem.length = m+1 := by simp [q, l]; omega
    have hv (n : Nat) (hn : n < q.stem.length) (hl : p.stem.length ≤ n) :
        q.stem[n] = p.bound n + 1 := by
      change (p.stem ++ l)[n] = _
      rw [List.getElem_append_right hl]
      simp [l, Nat.add_sub_of_le hl]
    refine ⟨q, m, by omega, ⟨⟨l, rfl⟩, fun n => le_rfl, ?_⟩, hmN, ?_⟩
    · intro n hn hl
      rw [hv n hn hl]
      omega
    · rw [hv m (by omega) hmL]
      have := hK m hmK trivial
      omega
  · intro F enum he
    obtain ⟨b, hb⟩ := diagonal enum
    refine ⟨b, fun f hf => ?_⟩
    obtain ⟨i, rfl⟩ := he f hf
    exact ⟨i, fun n hn _ => hb i n hn⟩
  · intro P p0 le d D ht hd hdom
    choose r k hr hk using fun i n => d.dense n (D i)
    obtain ⟨b, hb⟩ := diagonal k
    obtain ⟨q, N, hq, hforce⟩ := hdom (fun n => b n + 1) p0
    obtain ⟨i, hi⟩ := hd q
    let n := max i N
    have h := hforce n (k i n) (r i n) (by dsimp [n]; omega) (ht _ _ _ (hr i n) hi) (hk i n)
    have h' := hb i n (by dsimp [n]; omega)
    omega
  · intro F A hd hi ha g p
    obtain ⟨f, hf, N, hN⟩ := ha g
    obtain ⟨h, hh, hp, hfh⟩ := hd p.bound f p.bound_mem hf
    let q : HechlerCond F := ⟨p.stem, h, hh⟩
    refine ⟨q, N, ⟨⟨[], by simp [q]⟩, hp, ?_⟩, ?_⟩
    · intro n hn hl
      simp [q] at hn
      omega
    · intro r m hm hr hn hl hA
      exact lt_of_le_of_lt ((hN m hn hA).trans (hfh m)) (hr.2.2 m hm hl)
  · intro f g hf hg
    refine ⟨ptMax f g, ?_, fun n => le_max_left _ _, fun n => le_max_right _ _⟩
    intro M
    obtain ⟨N, hN⟩ := hf M
    obtain ⟨K, hK⟩ := hg M
    refine ⟨max N K, fun n hn => ?_⟩
    have h1 := hN n (by omega)
    have h2 := hK n (by omega)
    dsimp [ptMax, id] at *
    omega
  · intro f g hg hfg M
    obtain ⟨N, hN⟩ := hg M
    exact ⟨N, fun n hn => (Nat.add_le_add_right (hfg n) M).trans (hN n hn)⟩
  · intro f hf
    refine ⟨fun n => f n + 1, ?_, fun n => by dsimp; omega, ⟨0, by dsimp; omega⟩⟩
    intro M
    obtain ⟨N, hN⟩ := hf (M+1)
    exact ⟨N, fun n hn => by have := hN n hn; dsimp [id] at *; omega⟩
  · intro f hf
    obtain ⟨N, hN⟩ := hf 0
    exact ⟨N, fun n hn _ => by simpa using hN n hn⟩
  · intro f g _ _
    exact ⟨ptMax f g, trivial, fun n => le_max_left _ _, fun n => le_max_right _ _⟩
  · intro f g _ _
    trivial
  · intro g
    exact ⟨g, trivial, 0, fun _ _ _ => le_rfl⟩
