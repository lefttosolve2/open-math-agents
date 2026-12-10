import OMAReductions.R_opg_linial_berge_path_partition_duality_R3
import Mathlib

/-!
Proof of Gallai-Milgram (1960), discharging the k = 1 case of Linial-Berge path partition duality.
-/

open OMA.S_opg_linial_berge_path_partition_duality
open scoped Classical

private def IsDPath {V : Type} (D : Digraph V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ L.IsChain D.Adj

private def IsPart {V : Type} (D : Digraph V) (U : Finset V) (P : List (List V)) : Prop :=
  (∀ L ∈ P, IsDPath D L) ∧ P.flatten.Nodup ∧ ∀ v : V, v ∈ P.flatten ↔ v ∈ U

private noncomputable def heads {V : Type} (P : List (List V)) : Finset V :=
  (P.filterMap List.head?).toFinset

private def IsIndep {V : Type} (D : Digraph V) (U S : Finset V) : Prop :=
  S ⊆ U ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ D.Adj u v

private lemma mem_heads_iff {V : Type} {P : List (List V)} {v : V} :
    v ∈ heads P ↔ ∃ L ∈ P, L.head? = some v := by
  simp [heads, List.mem_filterMap]

private lemma head?_mem {V : Type} {L : List V} {v : V} (h : L.head? = some v) : v ∈ L := by
  cases L with
  | nil => simp at h
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp

private lemma head_mem_U {V : Type} {D : Digraph V} {U : Finset V} {P : List (List V)}
    (hP : IsPart D U P) {v : V} (hv : v ∈ heads P) : v ∈ U := by
  obtain ⟨L, hLP, hhd⟩ := mem_heads_iff.mp hv
  exact (hP.2.2 v).mp (List.mem_flatten.mpr ⟨L, hLP, head?_mem hhd⟩)

private lemma filterMap_head?_length {V : Type} {P : List (List V)}
    (hne : ∀ L ∈ P, L ≠ []) : (P.filterMap List.head?).length = P.length := by
  induction P with
  | nil => simp
  | cons L rest ih =>
    have hL : L ≠ [] := hne L (by simp)
    cases L with
    | nil => exact (hL rfl).elim
    | cons a t =>
      simp only [List.filterMap_cons, List.head?_cons, List.length_cons]
      rw [ih (fun M hM => hne M (by simp [hM]))]

private lemma filterMap_head?_nodup {V : Type} {P : List (List V)}
    (hflat : P.flatten.Nodup) : (P.filterMap List.head?).Nodup := by
  induction P with
  | nil => simp
  | cons L rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hflat
    cases L with
    | nil =>
      simp only [List.filterMap_cons, List.head?_nil]
      exact ih hflat.2.1
    | cons a t =>
      simp only [List.filterMap_cons, List.head?_cons, List.nodup_cons]
      refine ⟨?_, ih hflat.2.1⟩
      intro ha
      obtain ⟨M, hM, hhd⟩ := List.mem_filterMap.mp ha
      exact hflat.2.2 a (by simp) a (List.mem_flatten.mpr ⟨M, hM, head?_mem hhd⟩) rfl

private lemma card_heads {V : Type} {D : Digraph V} {U : Finset V} {P : List (List V)}
    (hP : IsPart D U P) : (heads P).card = P.length := by
  rw [heads, List.toFinset_card_of_nodup (filterMap_head?_nodup hP.2.1)]
  exact filterMap_head?_length (fun L hL => (hP.1 L hL).1)

private lemma isDPath_cons {V : Type} {D : Digraph V} {x y : V} {L : List V}
    (hL : IsDPath D L) (hhd : L.head? = some y) (hxy : D.Adj x y) (hxL : x ∉ L) :
    IsDPath D (x :: L) := by
  cases L with
  | nil => simp at hhd
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hxL, hL.2.1⟩, ?_⟩
    exact List.isChain_cons_cons.mpr ⟨hxy, hL.2.2⟩

private lemma isDPath_tail {V : Type} {D : Digraph V} {x z : V} {r : List V}
    (h : IsDPath D (x :: z :: r)) : IsDPath D (z :: r) := by
  refine ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp h.2.1).2, ?_⟩
  exact (List.isChain_cons_cons.mp h.2.2).2

private lemma list_split_of_mem {α : Type*} {L : List α} {a : α} (ha : a ∈ L) :
    ∃ A B : List α, L = A ++ a :: B := List.append_of_mem ha

private lemma replace_one_part {V : Type} {D : Digraph V} {U U' : Finset V}
    {A B : List (List V)} {M M' : List V}
    (hP : IsPart D U (A ++ M :: B))
    (hM' : IsDPath D M')
    (hdisj : ∀ v ∈ M', v ∉ A.flatten ∧ v ∉ B.flatten)
    (hU : ∀ v : V, v ∈ M' ∨ v ∈ A.flatten ∨ v ∈ B.flatten ↔ v ∈ U') :
    IsPart D U' (A ++ M' :: B) := by
  have hflat : (A ++ M :: B).flatten.Nodup := hP.2.1
  rw [List.flatten_append, List.flatten_cons, List.nodup_append, List.nodup_append] at hflat
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    simp only [List.mem_append, List.mem_cons] at hL
    rcases hL with hA | rfl | hB
    · exact hP.1 L (by simp [hA])
    · exact hM'
    · exact hP.1 L (by simp [hB])
  · rw [List.flatten_append, List.flatten_cons, List.nodup_append, List.nodup_append]
    refine ⟨hflat.1, ⟨hM'.2.1, hflat.2.1.2.1, fun a ha b hb hab => ?_⟩, fun a ha b hb hab => ?_⟩
    · subst hab
      exact (hdisj a ha).2 hb
    · subst hab
      rcases List.mem_append.mp hb with hbM | hbB
      · exact (hdisj a hbM).1 ha
      · exact hflat.2.2 a ha a (List.mem_append_right M hbB) rfl
  · intro v
    rw [List.flatten_append, List.flatten_cons, List.mem_append, List.mem_append]
    simpa [or_assoc, or_left_comm, or_comm] using hU v

private lemma heads_replace_sub {V : Type} {A B : List (List V)} {M M' : List V} {u w : V}
    (hM : M.head? = some u) (hM' : M'.head? = some w)
    (hnd : ((A ++ M :: B).filterMap List.head?).Nodup) :
    heads (A ++ M' :: B) ⊆ insert w ((heads (A ++ M :: B)).erase u) := by
  intro v hv
  obtain ⟨L, hL, hhd⟩ := mem_heads_iff.mp hv
  simp only [List.mem_append, List.mem_cons] at hL
  rcases hL with hA | rfl | hB
  · have hvu : v ≠ u := by
      rw [List.filterMap_append, List.filterMap_cons, hM, List.nodup_append, List.nodup_cons] at hnd
      intro heq
      subst heq
      exact hnd.2.2 v (List.mem_filterMap.mpr ⟨L, hA, hhd⟩) v (by simp) rfl
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvu,
      mem_heads_iff.mpr ⟨L, by simp [hA], hhd⟩⟩)
  · rw [hM'] at hhd
    simp only [Option.some.injEq] at hhd
    subst hhd
    exact Finset.mem_insert_self w _
  · have hvu : v ≠ u := by
      rw [List.filterMap_append, List.filterMap_cons, hM, List.nodup_append, List.nodup_cons] at hnd
      intro heq
      subst heq
      exact hnd.2.1.1 (List.mem_filterMap.mpr ⟨L, hB, hhd⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvu,
      mem_heads_iff.mpr ⟨L, by simp [hB], hhd⟩⟩)

private lemma gallai_milgram_step {V : Type} (D : Digraph V) (hloop : ∀ v, ¬ D.Adj v v) :
    ∀ (n : ℕ) (U : Finset V), U.card = n →
      ∀ (P : List (List V)), IsPart D U P →
        (∃ S : Finset V, IsIndep D U S ∧ P.length ≤ S.card) ∨
        (∃ Q : List (List V), IsPart D U Q ∧ Q.length < P.length ∧ heads Q ⊆ heads P) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hUn P hP
    by_cases hind : ∀ u ∈ heads P, ∀ v ∈ heads P, ¬ D.Adj u v
    · refine Or.inl ⟨heads P, ⟨fun v hv => head_mem_U hP hv, hind⟩, ?_⟩
      rw [card_heads hP]
    · push Not at hind
      obtain ⟨x, hxH, y, hyH, hxy⟩ := hind
      have hxy_ne : x ≠ y := fun h => hloop x (h ▸ hxy)
      obtain ⟨L₁, hL₁P, hL₁hd⟩ := mem_heads_iff.mp hxH
      cases hL₁eq : L₁ with
      | nil => exact ((hP.1 L₁ hL₁P).1 hL₁eq).elim
      | cons a t₁ =>
        rw [hL₁eq] at hL₁hd hL₁P
        simp only [List.head?_cons, Option.some.injEq] at hL₁hd
        subst a
        obtain ⟨A, B, hPeq⟩ := list_split_of_mem hL₁P
        cases t₁ with
        | nil =>
          -- Subcase 2a: L₁ = [x]. Remove [x] and prepend x to L₂ (whose head is y)!
          have hP' : IsPart D (U.erase x) (A ++ B) := by
            have hflat := hP.2.1
            rw [hPeq, List.flatten_append, List.flatten_cons, List.singleton_append,
              List.nodup_append, List.nodup_cons] at hflat
            refine ⟨fun L hL => hP.1 L (by rw [hPeq]; simp only [List.mem_append, List.mem_cons] at hL ⊢; tauto), ?_, ?_⟩
            · rw [List.flatten_append, List.nodup_append]
              exact ⟨hflat.1, hflat.2.1.2, fun u hu v hv huv =>
                hflat.2.2 u hu v (List.mem_cons_of_mem x hv) huv⟩
            · intro v
              rw [Finset.mem_erase, ← hP.2.2 v, hPeq, List.flatten_append, List.flatten_append,
                List.flatten_cons, List.singleton_append]
              simp only [List.mem_append, List.mem_cons]
              constructor
              · intro hv
                have hvx : v ≠ x := by
                  intro heq
                  subst heq
                  rcases hv with hA | hB
                  · exact hflat.2.2 v hA v (by simp) rfl
                  · exact hflat.2.1.1 hB
                exact ⟨hvx, by tauto⟩
              · rintro ⟨hvx, hA | rfl | hB⟩
                · exact Or.inl hA
                · exact (hvx rfl).elim
                · exact Or.inr hB
          have hyH' : y ∈ heads (A ++ B) := by
            obtain ⟨L₂, hL₂P, hL₂hd⟩ := mem_heads_iff.mp hyH
            rw [hPeq] at hL₂P
            simp only [List.mem_append, List.mem_cons] at hL₂P
            rcases hL₂P with hA | rfl | hB
            · exact mem_heads_iff.mpr ⟨L₂, List.mem_append_left _ hA, hL₂hd⟩
            · simp at hL₂hd
              exact (hxy_ne hL₂hd).elim
            · exact mem_heads_iff.mpr ⟨L₂, List.mem_append_right _ hB, hL₂hd⟩
          obtain ⟨L₂, hL₂AB, hL₂hd⟩ := mem_heads_iff.mp hyH'
          obtain ⟨C, E, hABeq⟩ := list_split_of_mem hL₂AB
          have hx_not_AB : x ∉ (C ++ L₂ :: E).flatten := by
            rw [← hABeq, hP'.2.2]
            simp
          have hxL₂ : x ∉ L₂ := fun h => hx_not_AB (List.mem_flatten.mpr ⟨L₂, by simp, h⟩)
          have hxC : x ∉ C.flatten := fun h => hx_not_AB (by rw [List.flatten_append]; exact List.mem_append_left _ h)
          have hxE : x ∉ E.flatten := fun h => hx_not_AB (by rw [List.flatten_append, List.flatten_cons]; simp [h])
          have hP'eq : IsPart D (U.erase x) (C ++ L₂ :: E) := hABeq ▸ hP'
          have hflatAB := hP'eq.2.1
          rw [List.flatten_append, List.flatten_cons, List.nodup_append, List.nodup_append] at hflatAB
          have hQ : IsPart D U (C ++ (x :: L₂) :: E) := by
            apply replace_one_part hP'eq (isDPath_cons (hP'eq.1 L₂ (by simp)) hL₂hd hxy hxL₂)
            · intro v hv
              rcases List.mem_cons.mp hv with rfl | hvL₂
              · exact ⟨hxC, hxE⟩
              · exact ⟨fun hC => hflatAB.2.2 v hC v (List.mem_append_left _ hvL₂) rfl,
                  fun hE => hflatAB.2.1.2.2 v hvL₂ v hE rfl⟩
            · intro v
              have hmem := hP'eq.2.2 v
              rw [List.flatten_append, List.flatten_cons, List.mem_append, List.mem_append,
                Finset.mem_erase] at hmem
              have hxU : x ∈ U := head_mem_U hP hxH
              simp only [List.mem_cons]
              constructor
              · rintro ((rfl | h1) | h2 | h3)
                · exact hxU
                · exact (hmem.mp (Or.inr (Or.inl h1))).2
                · exact (hmem.mp (Or.inl h2)).2
                · exact (hmem.mp (Or.inr (Or.inr h3))).2
              · intro hvU
                by_cases hvx : v = x
                · exact Or.inl (Or.inl hvx)
                · rcases hmem.mpr ⟨hvx, hvU⟩ with hC | hL₂ | hE
                  · exact Or.inr (Or.inl hC)
                  · exact Or.inl (Or.inr hL₂)
                  · exact Or.inr (Or.inr hE)
          refine Or.inr ⟨C ++ (x :: L₂) :: E, hQ, ?_, ?_⟩
          · have hlenAB : (A ++ B).length = C.length + 1 + E.length := by
              rw [hABeq]; simp; omega
            rw [hPeq]
            simp only [List.length_append, List.length_cons] at hlenAB ⊢
            omega
          · have hsub1 := heads_replace_sub (A := C) (B := E) hL₂hd (List.head?_cons (a := x) (l := L₂))
              (filterMap_head?_nodup hP'eq.2.1)
            intro v hv
            have hv1 := hsub1 hv
            rcases Finset.mem_insert.mp hv1 with rfl | hv2
            · exact hxH
            · obtain ⟨L, hL, hhd⟩ := mem_heads_iff.mp (Finset.mem_erase.mp hv2).2
              rw [← hABeq] at hL
              exact mem_heads_iff.mpr ⟨L, by rw [hPeq]; simp only [List.mem_append, List.mem_cons] at hL ⊢; tauto, hhd⟩
        | cons z r₁ =>
          -- Subcase 2b: L₁ = x :: z :: r₁. Delete x and apply IH on U.erase x!
          have hxU : x ∈ U := head_mem_U hP hxH
          have hPeq' : IsPart D U (A ++ (x :: z :: r₁) :: B) := hPeq ▸ hP
          have hflatP := hPeq'.2.1
          rw [List.flatten_append, List.flatten_cons, List.nodup_append, List.nodup_append] at hflatP
          have hxz : D.Adj x z := (List.isChain_cons_cons.mp (hPeq'.1 (x :: z :: r₁) (by simp)).2.2).1
          have hP' : IsPart D (U.erase x) (A ++ (z :: r₁) :: B) := by
            apply replace_one_part hPeq' (isDPath_tail (hPeq'.1 (x :: z :: r₁) (by simp)))
            · intro v hv
              have hv' : v ∈ x :: z :: r₁ := List.mem_cons_of_mem x hv
              exact ⟨fun hA => hflatP.2.2 v hA v (List.mem_append_left _ hv') rfl,
                fun hB => hflatP.2.1.2.2 v hv' v hB rfl⟩
            · intro v
              have hmem := hPeq'.2.2 v
              rw [List.flatten_append, List.flatten_cons, List.mem_append, List.mem_append] at hmem
              rw [Finset.mem_erase]
              have hx_not_zr : x ∉ z :: r₁ := (List.nodup_cons.mp hflatP.2.1.1).1
              have hx_not_A : x ∉ A.flatten := fun hA => hflatP.2.2 x hA x (by simp) rfl
              have hx_not_B : x ∉ B.flatten := fun hB => hflatP.2.1.2.2 x (by simp) x hB rfl
              constructor
              · rintro (h1 | h2 | h3)
                · exact ⟨fun h => hx_not_zr (h ▸ h1), hmem.mp (Or.inr (Or.inl (List.mem_cons_of_mem x h1)))⟩
                · exact ⟨fun h => hx_not_A (h ▸ h2), hmem.mp (Or.inl h2)⟩
                · exact ⟨fun h => hx_not_B (h ▸ h3), hmem.mp (Or.inr (Or.inr h3))⟩
              · rintro ⟨hvx, hvU⟩
                rcases hmem.mpr hvU with hA | hL | hB
                · exact Or.inr (Or.inl hA)
                · rcases List.mem_cons.mp hL with rfl | hzr
                  · exact (hvx rfl).elim
                  · exact Or.inl hzr
                · exact Or.inr (Or.inr hB)
          have hcard' : (U.erase x).card < n := by
            rw [Finset.card_erase_of_mem hxU, hUn]
            have : 0 < U.card := Finset.card_pos.mpr ⟨x, hxU⟩
            omega
          have hlen_eq : (A ++ (z :: r₁) :: B).length = P.length := by
            rw [hPeq]; simp
          have hheadsP' : heads (A ++ (z :: r₁) :: B) ⊆ insert z ((heads P).erase x) := by
            rw [hPeq]
            exact heads_replace_sub (A := A) (B := B)
              (List.head?_cons (a := x) (l := z :: r₁))
              (List.head?_cons (a := z) (l := r₁))
              (filterMap_head?_nodup hPeq'.2.1)
          rcases ih (U.erase x).card hcard' (U.erase x) rfl (A ++ (z :: r₁) :: B) hP' with
            ⟨S, hSind, hSlen⟩ | ⟨Q, hQ, hQlen, hQheads⟩
          · exact Or.inl ⟨S, ⟨hSind.1.trans (Finset.erase_subset x U), hSind.2⟩, hlen_eq ▸ hSlen⟩
          · -- Helper: prepend x to a path M ∈ Q whose head w satisfies D.Adj x w
            have prepend_x : ∀ (w : V), w ∈ heads Q → D.Adj x w →
                (heads Q).erase w ⊆ heads P →
                ∃ Q' : List (List V), IsPart D U Q' ∧ Q'.length < P.length ∧ heads Q' ⊆ heads P := by
              intro w hwQ hxw hsub_erase
              obtain ⟨M, hMQ, hMhd⟩ := mem_heads_iff.mp hwQ
              obtain ⟨C, E, hQeq⟩ := list_split_of_mem hMQ
              have hQeq' : IsPart D (U.erase x) (C ++ M :: E) := hQeq ▸ hQ
              have hx_not_Q : x ∉ (C ++ M :: E).flatten := by rw [hQeq'.2.2]; simp
              have hxM : x ∉ M := fun h => hx_not_Q (List.mem_flatten.mpr ⟨M, by simp, h⟩)
              have hxC : x ∉ C.flatten := fun h => hx_not_Q (by rw [List.flatten_append]; exact List.mem_append_left _ h)
              have hxE : x ∉ E.flatten := fun h => hx_not_Q (by rw [List.flatten_append, List.flatten_cons]; simp [h])
              have hflatQ := hQeq'.2.1
              rw [List.flatten_append, List.flatten_cons, List.nodup_append, List.nodup_append] at hflatQ
              have hQ' : IsPart D U (C ++ (x :: M) :: E) := by
                apply replace_one_part hQeq' (isDPath_cons (hQeq'.1 M (by simp)) hMhd hxw hxM)
                · intro v hv
                  rcases List.mem_cons.mp hv with rfl | hvM
                  · exact ⟨hxC, hxE⟩
                  · exact ⟨fun hC => hflatQ.2.2 v hC v (List.mem_append_left _ hvM) rfl,
                      fun hE => hflatQ.2.1.2.2 v hvM v hE rfl⟩
                · intro v
                  have hmem := hQeq'.2.2 v
                  rw [List.flatten_append, List.flatten_cons, List.mem_append, List.mem_append,
                    Finset.mem_erase] at hmem
                  simp only [List.mem_cons]
                  constructor
                  · rintro ((rfl | h1) | h2 | h3)
                    · exact hxU
                    · exact (hmem.mp (Or.inr (Or.inl h1))).2
                    · exact (hmem.mp (Or.inl h2)).2
                    · exact (hmem.mp (Or.inr (Or.inr h3))).2
                  · intro hvU
                    by_cases hvx : v = x
                    · exact Or.inl (Or.inl hvx)
                    · rcases hmem.mpr ⟨hvx, hvU⟩ with hC | hM | hE
                      · exact Or.inr (Or.inl hC)
                      · exact Or.inl (Or.inr hM)
                      · exact Or.inr (Or.inr hE)
              refine ⟨C ++ (x :: M) :: E, hQ', ?_, ?_⟩
              · rw [hQeq, hlen_eq] at hQlen
                simp only [List.length_append, List.length_cons] at hQlen ⊢
                omega
              · have hsub1 := heads_replace_sub (A := C) (B := E) hMhd
                  (List.head?_cons (a := x) (l := M)) (filterMap_head?_nodup hQeq'.2.1)
                rw [← hQeq] at hsub1
                intro v hv
                rcases Finset.mem_insert.mp (hsub1 hv) with rfl | hv'
                · exact hxH
                · exact hsub_erase hv'
            by_cases hzQ : z ∈ heads Q
            · refine Or.inr (prepend_x z hzQ hxz ?_)
              intro v hv
              have hv1 := hheadsP' (hQheads (Finset.mem_erase.mp hv).2)
              rcases Finset.mem_insert.mp hv1 with rfl | hv2
              · exact ((Finset.mem_erase.mp hv).1 rfl).elim
              · exact (Finset.mem_erase.mp hv2).2
            · have hQsub : heads Q ⊆ (heads P).erase x := by
                intro v hv
                rcases Finset.mem_insert.mp (hheadsP' (hQheads hv)) with rfl | hv2
                · exact (hzQ hv).elim
                · exact hv2
              by_cases hyQ : y ∈ heads Q
              · refine Or.inr (prepend_x y hyQ hxy ?_)
                intro v hv
                exact (Finset.mem_erase.mp (hQsub (Finset.mem_erase.mp hv).2)).2
              · -- Neither z nor y is in heads Q! Add [x] :: Q!
                have hQsub2 : heads Q ⊆ ((heads P).erase x).erase y := by
                  intro v hv
                  exact Finset.mem_erase.mpr ⟨fun h => hyQ (h ▸ hv), hQsub hv⟩
                have hQcard_le : Q.length + 1 < P.length := by
                  have h1 : Q.length = (heads Q).card := (card_heads hQ).symm
                  have h2 : (heads Q).card ≤ (((heads P).erase x).erase y).card :=
                    Finset.card_le_card hQsub2
                  have hy_er : y ∈ (heads P).erase x := Finset.mem_erase.mpr ⟨hxy_ne.symm, hyH⟩
                  have h3 : (((heads P).erase x).erase y).card + 1 = ((heads P).erase x).card :=
                    Finset.card_erase_add_one hy_er
                  have h4 : ((heads P).erase x).card + 1 = (heads P).card :=
                    Finset.card_erase_add_one hxH
                  have h5 : (heads P).card = P.length := card_heads hP
                  omega
                have hx_not_Q : x ∉ Q.flatten := by rw [hQ.2.2]; simp
                have hQ' : IsPart D U ([x] :: Q) := by
                  refine ⟨?_, ?_, ?_⟩
                  · intro L hL
                    rcases List.mem_cons.mp hL with rfl | hLQ
                    · exact ⟨List.cons_ne_nil _ _, List.nodup_singleton x, List.isChain_singleton x⟩
                    · exact hQ.1 L hLQ
                  · rw [List.flatten_cons, List.nodup_append]
                    refine ⟨List.nodup_singleton x, hQ.2.1, fun a ha b hb hab => ?_⟩
                    simp only [List.mem_singleton] at ha
                    subst ha hab
                    exact hx_not_Q hb
                  · intro v
                    rw [List.flatten_cons, List.mem_append, List.mem_singleton, hQ.2.2, Finset.mem_erase]
                    constructor
                    · rintro (rfl | ⟨_, hvU⟩)
                      · exact hxU
                      · exact hvU
                    · intro hvU
                      by_cases hvx : v = x
                      · exact Or.inl hvx
                      · exact Or.inr ⟨hvx, hvU⟩
                refine Or.inr ⟨[x] :: Q, hQ', by simpa using hQcard_le, ?_⟩
                intro v hv
                obtain ⟨L, hL, hhd⟩ := mem_heads_iff.mp hv
                rcases List.mem_cons.mp hL with rfl | hLQ
                · simp only [List.head?_cons, Option.some.injEq] at hhd
                  subst hhd
                  exact hxH
                · exact (Finset.mem_erase.mp (hQsub (mem_heads_iff.mpr ⟨L, hLQ, hhd⟩))).2

private lemma gallai_milgram_list {V : Type} [Fintype V] (D : Digraph V)
    (hloop : ∀ v, ¬ D.Adj v v) :
    ∃ (P : List (List V)) (S : Finset V),
      IsPart D Finset.univ P ∧ IsIndep D Finset.univ S ∧ P.length ≤ S.card := by
  have hdesc : ∀ (m : ℕ) (P : List (List V)), IsPart D Finset.univ P → P.length = m →
      ∃ (Q : List (List V)) (S : Finset V),
        IsPart D Finset.univ Q ∧ IsIndep D Finset.univ S ∧ Q.length ≤ S.card := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro P hP hPm
      rcases gallai_milgram_step D hloop (Finset.univ : Finset V).card Finset.univ rfl P hP with
        ⟨S, hS, hle⟩ | ⟨Q, hQ, hQlt, _⟩
      · exact ⟨P, S, hP, hS, hle⟩
      · exact ih Q.length (hPm ▸ hQlt) Q hQ rfl
  let P₀ : List (List V) := (Finset.univ : Finset V).toList.map (fun v => [v])
  have hP₀ : IsPart D Finset.univ P₀ := by
    have hflat : P₀.flatten = (Finset.univ : Finset V).toList := by
      dsimp [P₀]
      induction (Finset.univ : Finset V).toList with
      | nil => simp
      | cons a t ih => simp [ih]
    refine ⟨?_, ?_, ?_⟩
    · intro L hL
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hL
      exact ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩
    · rw [hflat]
      exact Finset.nodup_toList _
    · intro v
      rw [hflat, Finset.mem_toList]
  exact hdesc P₀.length P₀ hP₀ rfl

private lemma nodup_flatten_get_inj {α : Type*} {P : List (List α)} (hnd : P.flatten.Nodup) :
    ∀ {j₁ j₂ : Fin P.length} {i₁ : Fin (P.get j₁).length} {i₂ : Fin (P.get j₂).length},
      (P.get j₁).get i₁ = (P.get j₂).get i₂ →
      (⟨j₁, i₁⟩ : Σ j : Fin P.length, Fin (P.get j).length) = ⟨j₂, i₂⟩ := by
  induction P with
  | nil =>
    intro j₁
    exact Fin.elim0 j₁
  | cons L rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    intro j₁ j₂ i₁ i₂ heq
    cases j₁ using Fin.cases with
    | zero =>
      cases j₂ using Fin.cases with
      | zero =>
        simp only [List.get_eq_getElem] at heq
        have hi : i₁ = i₂ := List.nodup_iff_injective_getElem.mp hnd.1 heq
        subst hi
        rfl
      | succ j₂ =>
        exfalso
        have h1 : ((L :: rest).get 0).get i₁ ∈ L := List.get_mem _ _
        have h2 : ((L :: rest).get j₂.succ).get i₂ ∈ rest.flatten :=
          List.mem_flatten.mpr ⟨rest.get j₂, List.get_mem _ _, List.get_mem _ _⟩
        exact hnd.2.2 _ h1 _ h2 heq
    | succ j₁ =>
      cases j₂ using Fin.cases with
      | zero =>
        exfalso
        have h1 : ((L :: rest).get j₁.succ).get i₁ ∈ rest.flatten :=
          List.mem_flatten.mpr ⟨rest.get j₁, List.get_mem _ _, List.get_mem _ _⟩
        have h2 : ((L :: rest).get 0).get i₂ ∈ L := List.get_mem _ _
        exact hnd.2.2 _ h2 _ h1 heq.symm
      | succ j₂ =>
        have hrec := ih hnd.2.1 (j₁ := j₁) (j₂ := j₂) (i₁ := i₁) (i₂ := i₂) heq
        cases hrec
        rfl

theorem OMA.solution : OMA.R_opg_linial_berge_path_partition_duality_R3.H1 := by
  intro V _ D hloop k hk
  subst hk
  obtain ⟨P, S, hP, hS, hle⟩ := gallai_milgram_list D hloop
  let N : ℕ := P.length
  let len : Fin N → ℕ := fun j => (P.get j).length - 1
  have hlen (j : Fin N) : len j + 1 = (P.get j).length := by
    have hne : P.get j ≠ [] := (hP.1 (P.get j) (List.get_mem P j)).1
    have hpos : 0 < (P.get j).length := List.length_pos_of_ne_nil hne
    change (P.get j).length - 1 + 1 = (P.get j).length
    omega
  let p : ∀ j : Fin N, Fin (len j + 1) → V := fun j i => (P.get j).get (i.cast (hlen j))
  refine ⟨N, len, p, ?_, ?_, S, fun _ => 0, ?_, ?_⟩
  · intro j
    have hdp : IsDPath D (P.get j) := hP.1 (P.get j) (List.get_mem P j)
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h1 := List.nodup_iff_injective_get.mp hdp.2.1 hab
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    · intro i
      have hchain := List.isChain_iff_getElem.mp hdp.2.2 i.val (by
        have := i.isLt
        have := hlen j
        omega)
      simpa [p, List.get_eq_getElem] using hchain
  · intro v
    have hv : v ∈ P.flatten := (hP.2.2 v).mpr (Finset.mem_univ v)
    obtain ⟨L, hLP, hvL⟩ := List.mem_flatten.mp hv
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hLP
    obtain ⟨i', hi'⟩ := List.mem_iff_get.mp hvL
    let i : Fin (len j + 1) := i'.cast (hlen j).symm
    refine ⟨⟨j, i⟩, by simpa [p, i] using hi', ?_⟩
    rintro ⟨j₂, i₂⟩ heq
    have h1 : (P.get j₂).get (i₂.cast (hlen j₂)) = (P.get j).get (i.cast (hlen j)) := by
      simpa [p, i] using heq.trans hi'.symm
    have h2 := nodup_flatten_get_inj hP.2.1 h1
    have hj_eq : j₂ = j := congrArg Sigma.fst h2
    subst hj_eq
    have hcast : i₂.cast (hlen j₂) = i.cast (hlen j₂) := by
      exact eq_of_heq (Sigma.mk.inj h2).2
    have hi_eq : i₂ = i := Fin.ext (by simpa using congrArg Fin.val hcast)
    subst hi_eq
    rfl
  · intro u hu v hv huv
    exact (hS.2 u hu v hv huv).elim
  · have hsum : ∑ j : Fin N, min (len j + 1) 1 = N := by
      calc
        ∑ j : Fin N, min (len j + 1) 1 = ∑ _j : Fin N, 1 := by
          apply Finset.sum_congr rfl
          intro j _
          omega
        _ = N := by simp
    rw [hsum]
    exact hle
