import OMAStatements.S_mo_165782

open OMA.S_mo_165782

lemma OMAH165782.per {P : Type*} [DecidableEq P] (s H : Finset P) (h : s.card = 3) :
    ((s ∩ H).card = 1 ∨ s ⊆ H) ↔
      (Finset.sum s (fun v => if v ∈ H then (0 : ZMod 2) else 1)) = 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
    ZMod.natCast_eq_zero_iff]
  have hc := Finset.card_filter_add_card_filter_not (s := s) (fun v => v ∈ H)
  rw [Finset.filter_mem_eq_inter] at hc
  have hsub : s ⊆ H ↔ (s.filter fun v => v ∉ H).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro hs x hx hn; exact hn (hs hx)
    · intro hs x hx; by_contra hn; exact hs hx hn
  rw [hsub]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_165782.main := by
  intro P L _ _ _ _ line h3 H
  unfold IsHyperplane
  exact forall_congr' fun l => OMAH165782.per (line l) H (h3 l)
