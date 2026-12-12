import OMAReductions.R_Erdos87_erdos_87_parts_ii_R2
-- Step Erdos87.erdos_87.parts.ii.R2.H1: hypothesis H1 of reduction Erdos87.erdos_87.parts.ii.R2
-- Credit: @ehsanmok

/-! Erdos union bound. For every `m ≤ n`, encode a graph on `Fin m` as a Boolean function on
`Sym2 (Fin m)`. For each injective map `f : W → Fin m` the colorings making the image of `H`
monochromatic in a fixed color number `2 ^ (N - e)`, so at most `2 * n ^ |W| * 2 ^ (N - e) < 2 ^ N`
colorings are bad and a good one exists. Ramsey existence (`ramsey_nonempty`, by rickmanelius,
reused from the reduction file) then gives `n < R(H)`. -/

namespace OMA.Erdos87_ii_R2_H1
open SimpleGraph Finset

/-- Number of Boolean functions forced to a value `b` on a finite set `T`. -/
lemma card_forced {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) (b : Bool) :
    (Fintype.piFinset (fun a : α => if a ∈ T then ({b} : Finset Bool) else univ)).card
      * 2 ^ T.card = 2 ^ Fintype.card α := by
  rw [Fintype.card_piFinset]
  have h1 : ∀ a, ((if a ∈ T then ({b} : Finset Bool) else univ)).card
      = if a ∈ T then 1 else 2 := fun a => by split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.prod_ite, prod_const_one, prod_const, one_mul, ← pow_add]
  congr 1
  have h2 : (univ.filter (fun x => x ∉ T)).card = Tᶜ.card := by
    congr 1; ext; simp
  rw [h2, card_compl]
  have := card_le_univ T
  omega

lemma exists_good {W : Type} [Fintype W] (H : SimpleGraph W) (m : ℕ)
    (h : 2 * m ^ Fintype.card W < 2 ^ Nat.card H.edgeSet) :
    ∃ C : SimpleGraph (Fin m), ¬ H ⊑ C ∧ ¬ H ⊑ Cᶜ := by
  classical
  set e := Nat.card H.edgeSet with he
  have hE : H.edgeFinset.card = e := by
    rw [he, Nat.card_eq_fintype_card, edgeFinset_card]
  let T : (W → Fin m) → Finset (Sym2 (Fin m)) := fun f => H.edgeFinset.image (Sym2.map f)
  let A : (W → Fin m) → Bool → Finset (Sym2 (Fin m) → Bool) := fun f b =>
    Fintype.piFinset (fun a => if a ∈ T f then ({b} : Finset Bool) else univ)
  let inj : Finset (W → Fin m) := univ.filter Function.Injective
  let B : Finset (Sym2 (Fin m) → Bool) := inj.biUnion (fun f => A f true ∪ A f false)
  have hT : ∀ f ∈ inj, (T f).card = e := by
    intro f hf
    rw [← hE]
    exact Finset.card_image_of_injective _ (Sym2.map.injective (mem_filter.mp hf).2)
  have hA : ∀ f ∈ inj, ∀ b, (A f b).card * 2 ^ e = 2 ^ Fintype.card (Sym2 (Fin m)) := by
    intro f hf b
    rw [← hT f hf]
    exact card_forced _ b
  have hinj : inj.card ≤ m ^ Fintype.card W := by
    calc inj.card ≤ (univ : Finset (W → Fin m)).card := card_filter_le _ _
      _ = m ^ Fintype.card W := by simp
  have hB : B.card < 2 ^ Fintype.card (Sym2 (Fin m)) := by
    have h1 : B.card * 2 ^ e ≤ inj.card * (2 * 2 ^ Fintype.card (Sym2 (Fin m))) := by
      calc B.card * 2 ^ e ≤ (∑ f ∈ inj, ((A f true).card + (A f false).card)) * 2 ^ e := by
            gcongr
            exact (card_biUnion_le).trans (sum_le_sum fun f _ => card_union_le _ _)
        _ = ∑ f ∈ inj, (2 * 2 ^ Fintype.card (Sym2 (Fin m))) := by
            rw [sum_mul]
            refine sum_congr rfl fun f hf => ?_
            rw [add_mul, hA f hf true, hA f hf false]; ring
        _ = _ := by rw [sum_const, smul_eq_mul]
    have h2 : inj.card * (2 * 2 ^ Fintype.card (Sym2 (Fin m)))
        < 2 ^ e * 2 ^ Fintype.card (Sym2 (Fin m)) := by
      calc inj.card * (2 * 2 ^ Fintype.card (Sym2 (Fin m)))
          ≤ m ^ Fintype.card W * (2 * 2 ^ Fintype.card (Sym2 (Fin m))) := by gcongr
        _ = (2 * m ^ Fintype.card W) * 2 ^ Fintype.card (Sym2 (Fin m)) := by ring
        _ < 2 ^ e * 2 ^ Fintype.card (Sym2 (Fin m)) := by gcongr
    have h3 := lt_of_le_of_lt h1 h2
    rw [mul_comm (2 ^ e)] at h3
    exact lt_of_mul_lt_mul_right h3 (Nat.zero_le _)
  obtain ⟨c, -, hc⟩ : ∃ c ∈ (univ : Finset (Sym2 (Fin m) → Bool)), c ∉ B := by
    by_contra! hall
    have : (univ : Finset (Sym2 (Fin m) → Bool)) ⊆ B := hall
    have := card_le_card this
    rw [card_univ, Fintype.card_fun, Fintype.card_bool] at this
    omega
  let C : SimpleGraph (Fin m) := fromEdgeSet {x | c x = true}
  refine ⟨C, ?_, ?_⟩
  · rintro ⟨g⟩
    apply hc
    refine mem_biUnion.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, g.injective⟩, mem_union_left _ ?_⟩
    refine Fintype.mem_piFinset.mpr fun a => ?_
    split_ifs with ha
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      induction x using Sym2.ind with
      | _ u v =>
        have hadj : H.Adj u v := by simpa using hx
        have := g.toHom.map_rel hadj
        simp only [C, fromEdgeSet_adj, Set.mem_ofPred_eq] at this
        simpa using this.1
    · exact mem_univ _
  · rintro ⟨g⟩
    apply hc
    refine mem_biUnion.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, g.injective⟩, mem_union_right _ ?_⟩
    refine Fintype.mem_piFinset.mpr fun a => ?_
    split_ifs with ha
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      induction x using Sym2.ind with
      | _ u v =>
        have hadj : H.Adj u v := by simpa using hx
        have := g.toHom.map_rel hadj
        simp only [C, compl_adj, fromEdgeSet_adj, Set.mem_ofPred_eq] at this
        have hne := this.1
        have := this.2
        simp only [hne, ne_eq, not_false_eq_true, and_true, Bool.not_eq_true] at this
        simpa using this
    · exact mem_univ _

end OMA.Erdos87_ii_R2_H1

open SimpleGraph in
theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_ii_R2.H1 := by
  intro W _ H n h
  have hne := OMA.R_Erdos87_erdos_87_parts_ii_R2.ramsey_nonempty H
  unfold diagonalGraphRamsey graphRamsey
  by_contra hle
  rw [not_lt] at hle
  have hmem := Nat.sInf_mem hne
  set m := sInf {n : ℕ | ∀ C : SimpleGraph (Fin n), H ⊑ C ∨ H ⊑ Cᶜ}
  have hm : 2 * m ^ Fintype.card W < 2 ^ Nat.card H.edgeSet :=
    lt_of_le_of_lt (by gcongr) h
  obtain ⟨C, h1, h2⟩ := OMA.Erdos87_ii_R2_H1.exists_good H m hm
  rcases hmem C with h3 | h3
  · exact h1 h3
  · exact h2 h3
