import OMAStatements.S_mo_457629
import Mathlib

namespace P457629
open OMA.S_mo_457629

lemma star_simple {m : ℕ} (x a b c : Vertex m) (r : Rest m) (hA : Allowed x a b c r)
    (hr : SimpleEdges (triangle a b c r.val)) : SimpleEdges (star x a b c r.val) := by
  obtain ⟨hab, hbc, hca, hxa, hxb, hxc, hx⟩ := hA
  unfold triangle at hr
  unfold OMA.S_mo_457629.star
  obtain ⟨hnd, hdiag⟩ := hr
  simp only [Multiset.nodup_cons, Multiset.mem_cons] at hnd
  have hxa' : s(x, a) ∉ r.val := fun h => hx _ h (Sym2.mem_mk_left x a)
  have hxb' : s(x, b) ∉ r.val := fun h => hx _ h (Sym2.mem_mk_left x b)
  have hxc' : s(x, c) ∉ r.val := fun h => hx _ h (Sym2.mem_mk_left x c)
  refine ⟨?_, ?_⟩
  · simp only [Multiset.nodup_cons, Multiset.mem_cons]
    refine ⟨?_, ?_, hxc', hnd.2.2.2⟩
    · rintro (h | h | h)
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact hab h
        · exact hxb h
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact hca h.symm
        · exact hxc h
      · exact hxa' h
    · rintro (h | h)
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact hbc h
        · exact hxc h
      · exact hxb' h
  · intro p hp
    simp only [Multiset.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hp
    · simpa using hxa
    · simpa using hxb
    · simpa using hxc
    · exact hdiag p (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hp)))

lemma triangle_simple {m : ℕ} (x a b c : Vertex m) (r : Rest m) (hA : Allowed x a b c r)
    (hr : SimpleEdges (star x a b c r.val))
    (h1 : s(a, b) ∉ r.val) (h2 : s(b, c) ∉ r.val) (h3 : s(c, a) ∉ r.val) :
    SimpleEdges (triangle a b c r.val) := by
  obtain ⟨hab, hbc, hca, hxa, hxb, hxc, hx⟩ := hA
  unfold OMA.S_mo_457629.star at hr
  unfold triangle
  obtain ⟨hnd, hdiag⟩ := hr
  simp only [Multiset.nodup_cons, Multiset.mem_cons] at hnd
  refine ⟨?_, ?_⟩
  · simp only [Multiset.nodup_cons, Multiset.mem_cons]
    refine ⟨?_, ?_, h3, hnd.2.2.2⟩
    · rintro (h | h | h)
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hab h
        · exact hca h.symm
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h, _⟩ | ⟨_, h⟩
        · exact hca h.symm
        · exact hbc h
      · exact h1 h
    · rintro (h | h)
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hbc h
        · exact hab h.symm
      · exact h2 h
  · intro p hp
    simp only [Multiset.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hp
    · simpa using hab
    · simpa using hbc
    · simpa using hca
    · exact hdiag p (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hp)))

lemma reach_of_walk {m : ℕ} (A B : SimpleState m) (h : (simpleMoves m).Reachable A B) :
    Relation.ReflTransGen Move A.val B.val := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons hadj _ ih => exact Relation.ReflTransGen.head hadj.2 ih

end P457629

open OMA.S_mo_457629 P457629 in
theorem OMA.solution : type_of% @OMA.S_mo_457629.main := by
  intro m G
  constructor
  · intro hp
    unfold passes at hp
    split_ifs at hp with hG
    rw [decide_eq_true_iff] at hp
    have key : ∀ H, Relation.ReflTransGen Move G H →
        ∃ hH : Simple H, (simpleMoves m).Reachable ⟨G, hG⟩ ⟨H, hH⟩ := by
      intro H hH
      induction hH with
      | refl => exact ⟨hG, SimpleGraph.Reachable.refl _⟩
      | @tail B C _ hmove ih =>
        obtain ⟨hB, hreach⟩ := ih
        have hC : Simple C := by
          rcases hmove with ⟨x, a, b, c, r, hA, h1, h2⟩ | ⟨x, a, b, c, r, hA, h1, h2⟩
          · show SimpleEdges C.val
            rw [h2]
            apply star_simple _ _ _ _ _ hA
            rw [← h1]
            exact hB
          · by_cases hob : (s(a,b) ∈ r.val ∨ s(b,c) ∈ r.val ∨ s(c,a) ∈ r.val)
            · exfalso
              have hob' : Obstruction B := ⟨x, a, b, c, r, hA, h2, hob⟩
              obtain ⟨p, hp'⟩ := hreach.exists_isPath
              have hlt := hp'.length_lt
              exact hp ⟨B, hB⟩ ⟨p.length, hlt⟩
                ⟨p, (SimpleGraph.mem_finsetWalkLength_iff).2 rfl⟩ hob'
            · simp only [not_or] at hob
              show SimpleEdges C.val
              rw [h1]
              apply triangle_simple x _ _ _ _ hA _ hob.1 hob.2.1 hob.2.2
              rw [← h2]
              exact hB
        refine ⟨hC, ?_⟩
        by_cases heq : (⟨B, hB⟩ : SimpleState m) = ⟨C, hC⟩
        · rw [← heq]
          exact hreach
        · exact hreach.trans (SimpleGraph.Adj.reachable ⟨heq, hmove⟩)
    intro H hH
    exact (key H hH).1
  · intro h
    have hG : Simple G := h G Relation.ReflTransGen.refl
    unfold passes
    rw [dif_pos hG, decide_eq_true_iff]
    rintro H k ⟨w, _⟩ ⟨x, a, b, c, r, hA, h2, hob⟩
    have hreach : Relation.ReflTransGen Move G H.val := reach_of_walk ⟨G, hG⟩ H ⟨w⟩
    have hcard : Multiset.card (triangle a b c r.val) = m := by
      have := H.val.2
      rw [h2] at this
      simpa [triangle, OMA.S_mo_457629.star] using this
    have hmove : Move H.val ⟨triangle a b c r.val, hcard⟩ :=
      Or.inr ⟨x, a, b, c, r, hA, rfl, h2⟩
    have hs := h _ (hreach.tail hmove)
    have hnd : (triangle a b c r.val).Nodup := hs.1
    unfold triangle at hnd
    simp only [Multiset.nodup_cons, Multiset.mem_cons] at hnd
    rcases hob with h | h | h
    · exact hnd.1 (Or.inr (Or.inr h))
    · exact hnd.2.1 (Or.inr h)
    · exact hnd.2.2.1 h
