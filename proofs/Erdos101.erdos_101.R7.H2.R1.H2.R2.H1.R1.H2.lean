import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R2_H1_R1

-- Credit: @NathanNT
open Finset

-- Order only one representative edge. Its label vectors will index the blocks.
private lemma enumerate_by {α : Type} {K : ℕ} (V : Finset α) (hV : V.card = 4)
    (f : α → Fin K) (hf : Set.InjOn f V) :
    ∃ r : Fin 4 ≃ ↥V, StrictMono fun j => f (r j) := by
  classical
  have hc : (V.image f).card = 4 := (card_image_of_injOn hf).trans hV
  let g : Fin 4 ↪o Fin K := (V.image f).orderEmbOfFin hc
  have ex (j : Fin 4) : ∃ a : ↥V, f a = g j := by
    obtain ⟨p,hp,he⟩ := mem_image.mp (orderEmbOfFin_mem (V.image f) hc j)
    exact ⟨⟨p,hp⟩,he⟩
  choose r hr using ex
  have hm : StrictMono fun j => f (r j) := by
    intro j k hjk
    change f (r j) < f (r k)
    rw [hr,hr]
    exact g.strictMono hjk
  have hb : Function.Bijective r := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h => hm.injective (congrArg (fun a : ↥V => f a) h), by simp [hV]⟩
  exact ⟨Equiv.ofBijective r hb, hm⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  intro K
  let S := Finset (Fin 4 → Fin K)
  have hc : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨1 / (Fintype.card S : ℝ), by positivity, ?_⟩
  intro α ι W G v b hv hi
  rcases G.eq_empty_or_nonempty with h | h
  · subst G
    refine ⟨fun _ => ∅, ∅, fun _ => Equiv.refl _, ?_⟩
    simp
  let label (p : α) (i : Fin 4) := b i p
  let code (e : ι) : S := (v e).image label
  let fiber (s : S) := G.filter fun e => code e = s
  obtain ⟨s,_,hs⟩ := (univ : Finset S).exists_max_image (fun z => (fiber z).card) univ_nonempty
  have bound : G.card ≤ (fiber s).card * Fintype.card S := by
    calc
      _ = ∑ z, (fiber z).card := card_eq_sum_card_fiberwise (fun e _ => mem_univ (code e))
      _ ≤ ∑ _z : S, (fiber s).card := sum_le_sum hs
      _ = _ := by simp [Nat.mul_comm]
  have hne : (fiber s).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, card_empty, zero_mul] at bound
    exact (not_lt_of_ge bound) (card_pos.mpr h)
  obtain ⟨d,hd⟩ := hne
  obtain ⟨hG,hsig⟩ := mem_filter.mp hd
  choose r hr using fun i => enumerate_by (v d) (hv d hG).2 (b i) (hi d hG i)
  let σ (i : Fin 4) := (r i).trans (r 0).symm
  let A (j : Fin 4) := W.filter fun p => label p = label (r 0 j)
  refine ⟨A,fiber s,σ,fun _ => filter_subset _ _,?_,?_,filter_subset _ _,?_,?_⟩
  · simp [σ]
  · intro i j k hjk p hp q hq
    have ep := congrFun (mem_filter.mp hp).2 i
    have eq := congrFun (mem_filter.mp hq).2 i
    change label p i < label q i
    rw [ep,eq]
    simpa only [σ,Equiv.trans_apply,Equiv.apply_symm_apply,label] using hr i hjk
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc]
    exact_mod_cast bound
  intro e he j
  obtain ⟨heG,hes⟩ := mem_filter.mp he
  have hm : label (r 0 j) ∈ code e := by
    rw [hes,← hsig]
    exact mem_image_of_mem label (r 0 j).property
  obtain ⟨p,hp,ep⟩ := mem_image.mp hm
  exact ⟨p,mem_filter.mpr ⟨(hv e heG).1 hp,ep⟩,hp⟩
