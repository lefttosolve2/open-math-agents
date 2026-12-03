import OMAStatements.S_mo_457629

namespace D8DeltaY
open OMA.S_mo_457629
open scoped Sym2

lemma rest_triangle {m : ℕ} (a b c : Vertex m) (r : Multiset (Edge m))
    (h : SimpleEdges (triangle a b c r)) : SimpleEdges r := by
  have hn := h.1
  simp only [triangle,Multiset.nodup_cons] at hn
  refine ⟨hn.2.2.2,?_⟩
  intro p hp
  exact h.2 p (by simp [triangle,hp])

lemma rest_star {m : ℕ} (x a b c : Vertex m) (r : Multiset (Edge m))
    (h : SimpleEdges (OMA.S_mo_457629.star x a b c r)) : SimpleEdges r := by
  have hn := h.1
  simp only [OMA.S_mo_457629.star,Multiset.nodup_cons] at hn
  refine ⟨hn.2.2.2,?_⟩
  intro p hp
  exact h.2 p (by simp [OMA.S_mo_457629.star,hp])

lemma three_simple {m : ℕ} (e f g : Edge m) (r : Multiset (Edge m))
    (hr : SimpleEdges r) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (he : e ∉ r) (hf : f ∉ r) (hg : g ∉ r)
    (hde : ¬e.IsDiag) (hdf : ¬f.IsDiag) (hdg : ¬g.IsDiag) :
    SimpleEdges (e ::ₘ f ::ₘ g ::ₘ r) := by
  constructor
  · simp [Multiset.nodup_cons,Multiset.mem_cons,hef,heg,hfg,he,hf,hg,hr.1]
  · intro p hp
    simp only [Multiset.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | hp
    · exact hde
    · exact hdf
    · exact hdg
    · exact hr.2 p hp

lemma star_simple {m : ℕ} (x a b c : Vertex m) (r : Rest m)
    (ha : Allowed x a b c r) (hr : SimpleEdges r.val) : SimpleEdges (OMA.S_mo_457629.star x a b c r.val) := by
  rcases ha with ⟨hab,hbc,hca,hxa,hxb,hxc,hxr⟩
  have hna : s(x,a) ∉ r.val := fun h => hxr _ h (Sym2.mem_mk_left x a)
  have hnb : s(x,b) ∉ r.val := fun h => hxr _ h (Sym2.mem_mk_left x b)
  have hnc : s(x,c) ∉ r.val := fun h => hxr _ h (Sym2.mem_mk_left x c)
  exact three_simple _ _ _ _ hr
    (by simp [Sym2.eq_iff,hab,hxb])
    (by simp [Sym2.eq_iff,Ne.symm hca,hxc])
    (by simp [Sym2.eq_iff,hbc,hxc]) hna hnb hnc
    (by simpa only [Sym2.mk_isDiag_iff] using hxa)
    (by simpa only [Sym2.mk_isDiag_iff] using hxb)
    (by simpa only [Sym2.mk_isDiag_iff] using hxc)

lemma triangle_simple {m : ℕ} (x a b c : Vertex m) (r : Rest m)
    (ha : Allowed x a b c r) (hr : SimpleEdges r.val)
    (hn : ¬(s(a,b) ∈ r.val ∨ s(b,c) ∈ r.val ∨ s(c,a) ∈ r.val)) :
    SimpleEdges (triangle a b c r.val) := by
  rcases ha with ⟨hab,hbc,hca,hxa,hxb,hxc,hxr⟩
  exact three_simple _ _ _ _ hr
    (by simp [Sym2.eq_iff,hab,Ne.symm hca])
    (by simp [Sym2.eq_iff,Ne.symm hca,hbc])
    (by simp [Sym2.eq_iff,hbc,Ne.symm hab])
    (fun he => hn (Or.inl he)) (fun he => hn (Or.inr (Or.inl he)))
    (fun he => hn (Or.inr (Or.inr he)))
    (by simpa only [Sym2.mk_isDiag_iff] using hab)
    (by simpa only [Sym2.mk_isDiag_iff] using hbc)
    (by simpa only [Sym2.mk_isDiag_iff] using hca)

lemma safe_move {m : ℕ} (A B : Graph m) (hA : Simple A) (hn : ¬Obstruction A)
    (h : Move A B) : Simple B := by
  change SimpleEdges A.val at hA
  rcases h with h | h
  · obtain ⟨x,a,b,c,r,ha,hAt,hBs⟩ := h
    change SimpleEdges B.val
    rw [hBs]
    apply star_simple x a b c r ha
    apply rest_triangle a b c r.val
    simpa only [hAt] using hA
  · obtain ⟨x,a,b,c,r,ha,hBt,hAs⟩ := h
    change SimpleEdges B.val
    rw [hBt]
    apply triangle_simple x a b c r ha
    · apply rest_star x a b c r.val
      simpa only [hAs] using hA
    · intro hbad
      exact hn ⟨x,a,b,c,r,ha,hAs,hbad⟩
end D8DeltaY

namespace D8DeltaY
open OMA.S_mo_457629
open scoped Sym2

lemma obstruction_bad {m : ℕ} (A : Graph m) (h : Obstruction A) :
    ∃ B : Graph m,Move A B ∧ ¬Simple B := by
  obtain ⟨x,a,b,c,r,ha,hAs,hbad⟩ := h
  have hcardA : A.val.card=m := A.property
  have hcardR : r.val.card=m-3 := r.property
  have hm : m=3+(m-3) := by
    have he := congrArg Multiset.card hAs
    simp only [OMA.S_mo_457629.star,Multiset.card_cons,hcardA,hcardR] at he
    omega
  have hct : (triangle a b c r.val).card=m := by
    simp only [triangle,Multiset.card_cons,hcardR]
    omega
  let B : Graph m := ⟨triangle a b c r.val,hct⟩
  refine ⟨B,Or.inr ⟨x,a,b,c,r,ha,rfl,hAs⟩,?_⟩
  intro hB
  have hn : (s(a,b) ::ₘ s(b,c) ::ₘ s(c,a) ::ₘ r.val).Nodup := hB.1
  rcases hbad with hab | hbc | hca
  · exact (Multiset.nodup_cons.mp hn).1
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hab))
  · have hn' := (Multiset.nodup_cons.mp hn).2
    exact (Multiset.nodup_cons.mp hn').1 (Multiset.mem_cons_of_mem hbc)
  · have hn' := (Multiset.nodup_cons.mp (Multiset.nodup_cons.mp hn).2).2
    exact (Multiset.nodup_cons.mp hn').1 hca

lemma reachable_to_moves {m : ℕ} (A B : SimpleState m)
    (h : (simpleMoves m).Reachable A B) : Relation.ReflTransGen Move A.val B.val := by
  have hr := (SimpleGraph.reachable_iff_reflTransGen (G := simpleMoves m) A B).mp h
  exact Relation.ReflTransGen.lift (fun P : SimpleState m => P.val)
    (fun _ _ h => h.2) A B hr

lemma passes_iff {m : ℕ} (G : Graph m) : passes G=true ↔
    ∃ hG : Simple G,∀ H : SimpleState m,(simpleMoves m).Reachable ⟨G,hG⟩ H → ¬Obstruction H.val := by
  classical
  by_cases hG : Simple G
  · simp only [passes,dif_pos hG,decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨hG,?_⟩
      intro H hr
      obtain ⟨n,hn⟩ := (SimpleGraph.reachable_iff_exists_finsetWalkLength_nonempty
        (simpleMoves m) ⟨G,hG⟩ H).mp hr
      exact h H n hn
    · rintro ⟨hG',h⟩
      intro H n hn
      apply h H
      exact (SimpleGraph.reachable_iff_exists_finsetWalkLength_nonempty
        (simpleMoves m) ⟨G,hG⟩ H).mpr ⟨n,hn⟩
  · simp [passes,hG]
end D8DeltaY

namespace D8DeltaY
open OMA.S_mo_457629
lemma whole : ∀ (m : ℕ) (G : Graph m),passes G=true ↔
    ∀ H : Graph m,Relation.ReflTransGen Move G H → Simple H := by
  intro m G
  constructor
  · intro hp
    obtain ⟨hG,hno⟩ := (passes_iff G).mp hp
    intro H hr
    have hs : ∃ hH : Simple H,(simpleMoves m).Reachable ⟨G,hG⟩ ⟨H,hH⟩ := by
      induction hr with
      | refl => exact ⟨hG,SimpleGraph.Reachable.refl _⟩
      | @tail A B hr hAB ih =>
        obtain ⟨hA,hGA⟩ := ih
        have hB : Simple B := safe_move A B hA (hno ⟨A,hA⟩ hGA) hAB
        refine ⟨hB,?_⟩
        by_cases he : A=B
        · subst B
          exact hGA
        · apply hGA.trans
          apply SimpleGraph.Adj.reachable
          refine ⟨?_,hAB⟩
          intro he'
          exact he (congrArg Subtype.val he')
    exact hs.choose
  · intro hall
    have hG : Simple G := hall G Relation.ReflTransGen.refl
    apply (passes_iff G).mpr
    refine ⟨hG,?_⟩
    intro H hr hbad
    have hGH := reachable_to_moves ⟨G,hG⟩ H hr
    obtain ⟨B,hB,hns⟩ := obstruction_bad H.val hbad
    exact hns (hall B (hGH.tail hB))
end D8DeltaY

theorem OMA.solution : type_of% @OMA.S_mo_457629.main := D8DeltaY.whole
