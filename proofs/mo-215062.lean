import OMAStatements.S_mo_215062
import Mathlib

open Finset

/-- The coupons of `Fin T ⊕ Fin S` outside the numbered coupons in `J`. -/
def OMA.mo215062Avail (T S : ℕ) (J : Finset (Fin T)) : Finset (Fin T ⊕ Fin S) :=
  (univ : Finset (Fin T ⊕ Fin S)) \ J.map Function.Embedding.inl

theorem OMA.mo215062_card_avail (T S : ℕ) (J : Finset (Fin T)) :
    #(OMA.mo215062Avail T S J) = T - #J + S := by
  unfold OMA.mo215062Avail
  rw [card_sdiff_of_subset (subset_univ _), card_map, card_univ, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  have : #J ≤ T := by
    simpa using card_le_univ J
  omega

theorem OMA.mo215062_inner (T S N k : ℕ) (J : Finset (Fin T)) :
    (∑ x ∈ J.inf (fun j : Fin T => (univ : Finset (Fin k → Finset (Fin T ⊕ Fin S))).filter
        (fun x => ∀ t, Sum.inl j ∉ x t)),
      (if ∀ t, (x t).card = N then (1 : ℤ) else 0)) =
      ((T - #J + S).choose N : ℤ) ^ k := by
  classical
  rw [← sum_filter]
  have hset : (J.inf (fun j : Fin T => (univ : Finset (Fin k → Finset (Fin T ⊕ Fin S))).filter
        (fun x => ∀ t, Sum.inl j ∉ x t))).filter (fun x => ∀ t, (x t).card = N) =
      Fintype.piFinset (fun _ : Fin k => (OMA.mo215062Avail T S J).powersetCard N) := by
    ext x
    simp only [mem_filter, mem_inf, mem_univ, true_and, Fintype.mem_piFinset, mem_powersetCard,
      OMA.mo215062Avail]
    constructor
    · rintro ⟨h1, h2⟩ t
      refine ⟨?_, h2 t⟩
      intro b hb
      simp only [mem_sdiff, mem_univ, true_and, mem_map, Function.Embedding.inl_apply, not_exists,
        not_and]
      intro j hj hjb
      exact h1 j hj t (hjb ▸ hb)
    · intro h
      refine ⟨?_, fun t => (h t).2⟩
      intro j hj t hjt
      have := (h t).1 hjt
      simp only [mem_sdiff, mem_univ, true_and, mem_map, Function.Embedding.inl_apply,
        not_exists, not_and] at this
      exact this j hj rfl
  rw [hset, sum_const, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    card_powersetCard, OMA.mo215062_card_avail]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_215062.main := by
  intro T S N k
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hgood : ((univ : Finset (Fin k → Finset (Fin T ⊕ Fin S))).filter
      (fun x => OMA.S_mo_215062.Good T S N k x)) =
      ((univ : Finset (Fin T)).inf (fun j : Fin T =>
        ((univ : Finset (Fin k → Finset (Fin T ⊕ Fin S))).filter
          (fun x => ∀ t, Sum.inl j ∉ x t))ᶜ)).filter (fun x => ∀ t, (x t).card = N) := by
    ext x
    rw [mem_filter, mem_filter]
    simp only [OMA.S_mo_215062.Good, mem_univ, true_and, mem_inf, mem_compl, mem_filter,
      forall_const, not_forall, not_not]
    tauto
  rw [hgood, card_filter, Nat.cast_sum]
  have h := inclusion_exclusion_sum_inf_compl (G := ℤ) (univ : Finset (Fin T))
    (fun j : Fin T => (univ : Finset (Fin k → Finset (Fin T ⊕ Fin S))).filter
      (fun x => ∀ t, Sum.inl j ∉ x t))
    (fun x => if ∀ t, (x t).card = N then (1 : ℤ) else 0)
  have h' : (∑ x ∈ (univ : Finset (Fin T)).inf (fun j : Fin T =>
        ((univ : Finset (Fin k → Finset (Fin T ⊕ Fin S))).filter
          (fun x => ∀ t, Sum.inl j ∉ x t))ᶜ),
        (((if ∀ t, (x t).card = N then 1 else 0 : ℕ)) : ℤ)) =
      ∑ x ∈ (univ : Finset (Fin T)).inf (fun j : Fin T =>
        ((univ : Finset (Fin k → Finset (Fin T ⊕ Fin S))).filter
          (fun x => ∀ t, Sum.inl j ∉ x t))ᶜ),
        (if ∀ t, (x t).card = N then (1 : ℤ) else 0) := by
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [h', h]
  simp_rw [OMA.mo215062_inner]
  rw [sum_powerset_apply_card (fun m => (-1 : ℤ) ^ m • ((T - m + S).choose N : ℤ) ^ k),
    card_univ, Fintype.card_fin]
  refine sum_congr rfl fun i _ => ?_
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring
