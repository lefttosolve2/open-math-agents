import OMAStatements.S_mo_364816
import Mathlib

/-!
Every table is enumerated by `tuples`, so the candidates are exactly the valid tables. Being
isomorphic is an equivalence relation. A table is kept iff it is the first candidate isomorphic
to itself; two first occurrences of related predicates coincide, which gives both coverage and
uniqueness of the representatives.
-/

open OMA.S_mo_364816 in
theorem OMA.solution : type_of% @OMA.S_mo_364816.main := by
  have hT : ∀ (α : Type) (values : List α) (n : ℕ) (f : Fin n → α),
      (∀ i, f i ∈ values) → f ∈ tuples values n := by
    intro α values n
    induction n with
    | zero =>
      intro f _
      rw [tuples, List.mem_singleton]
      exact funext fun i => i.elim0
    | succ n ih =>
      intro f hf
      rw [tuples]
      exact List.mem_flatMap.2 ⟨f 0, hf 0,
        List.mem_map.2 ⟨Fin.tail f, ih _ (fun i => hf i.succ), Fin.cons_self_tail f⟩⟩
  have hF : ∀ (β : Type) (p q : β → Bool) (l : List β) (a b : β), l.find? p = some a →
      l.find? q = some b → q a = true → p b = true → a = b := by
    intro β p q l
    induction l with
    | nil => intro a b ha; simp at ha
    | cons x l ih =>
      intro a b ha hb hqa hpb
      by_cases hpx : p x = true
      · rw [List.find?_cons_of_pos hpx] at ha
        by_cases hqx : q x = true
        · rw [List.find?_cons_of_pos hqx] at hb
          exact (Option.some.inj ha).symm.trans (Option.some.inj hb)
        · have : x = a := Option.some.inj ha
          subst this
          exact absurd hqa hqx
      · rw [List.find?_cons_of_neg hpx] at ha
        by_cases hqx : q x = true
        · rw [List.find?_cons_of_pos hqx] at hb
          have : x = b := Option.some.inj hb
          subst this
          exact absurd hpb hpx
        · rw [List.find?_cons_of_neg hqx] at hb
          exact ih a b ha hb hqa hpb
  intro n R respectData representatives
  have hM : ∀ t, t ∈ representatives ↔ t ∈ candidates R ∧
      (candidates R).find? (fun u => decide (Isomorphic R respectData t u)) = some t := by
    intro t
    show t ∈ ((candidates R).filter fun t => decide ((candidates R).find?
      (fun u => decide (Isomorphic R respectData t u)) = some t)).dedup ↔ _
    rw [List.mem_dedup, List.mem_filter, decide_eq_true_eq]
  have hC : ∀ t : Table n, t ∈ candidates R ↔ Valid R t := by
    intro t
    unfold candidates
    rw [List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨hT _ _ n t fun i => hT _ _ n (t i) fun j => ?_, h⟩
      cases t i j <;> simp
  have hrefl : ∀ t, Isomorphic R respectData t t :=
    fun _ => ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩
  have hsymm : ∀ t u, Isomorphic R respectData t u → Isomorphic R respectData u t := by
    rintro t u ⟨σ, h1, h2⟩
    refine ⟨σ.symm, fun a b => ?_, fun hr a b j m => ?_⟩
    · rw [h1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [h2 hr (σ.symm a) (σ.symm b) (σ.symm j) (σ.symm m)]
      simp only [Equiv.apply_symm_apply]
  have htrans : ∀ t u w, Isomorphic R respectData t u → Isomorphic R respectData u w →
      Isomorphic R respectData t w := by
    rintro t u w ⟨σ, h1, h2⟩ ⟨τ, k1, k2⟩
    refine ⟨σ.trans τ, fun a b => ?_, fun hr a b j m => ?_⟩
    · simp only [Equiv.trans_apply]
      rw [h1, k1]
    · simp only [Equiv.trans_apply]
      exact (h2 hr a b j m).trans (k2 hr _ _ _ _)
  refine ⟨List.nodup_dedup _, fun t ht => (hC t).1 ((hM t).1 ht).1, fun t ht => ?_,
    fun t ht u hu htu => ?_⟩
  · have htv := (hC t).2 ht
    have hs : ((candidates R).find? (fun u => decide (Isomorphic R respectData t u))).isSome :=
      List.find?_isSome.2 ⟨t, htv, decide_eq_true (hrefl t)⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
    have huv := List.mem_of_find?_eq_some hu
    have htu' := List.find?_some hu
    have htu : Isomorphic R respectData t u := of_decide_eq_true htu'
    have hs2 : ((candidates R).find? (fun w => decide (Isomorphic R respectData u w))).isSome :=
      List.find?_isSome.2 ⟨u, huv, decide_eq_true (hrefl u)⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs2
    have huw'' := List.find?_some hw
    have huw : Isomorphic R respectData u w := of_decide_eq_true huw''
    have huw' : u = w := hF _ _ _ _ u w hu hw (decide_eq_true (hrefl u))
      (decide_eq_true (htrans _ _ _ htu huw))
    subst huw'
    exact ⟨u, (hM u).2 ⟨huv, hw⟩, htu⟩
  · exact hF _ _ _ _ t u ((hM t).1 ht).2 ((hM u).1 hu).2 (decide_eq_true (hsymm _ _ htu))
      (decide_eq_true htu)
