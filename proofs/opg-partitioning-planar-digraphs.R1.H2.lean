import OMAReductions.R_opg_partitioning_planar_digraphs_R1

-- Step opg-partitioning-planar-digraphs.R1.H2: hypothesis H2 of reduction opg-partitioning-planar-digraphs.R1
-- Credit: @xor2k

open scoped Classical

namespace OMA.Proof_opg_partitioning_planar_digraphs_R1_H2

open OMA.S_opg_partitioning_planar_digraphs

private def flipFin2 (i : Fin 2) : Fin 2 :=
  if i = 0 then 1 else 0

private lemma flipFin2_ne (i : Fin 2) : flipFin2 i ≠ i := by
  fin_cases i <;> decide

private lemma transGen_ne_left_of_no_out {V : Type} {R : V → V → Prop} {v a b : V}
    (hno : ∀ u, ¬ R v u) (h : Relation.TransGen R a b) : a ≠ v := by
  induction h with
  | single hab =>
    intro hav
    subst hav
    exact hno _ hab
  | tail _ _ ih => exact ih

private lemma transGen_ne_right_of_no_in {V : Type} {R : V → V → Prop} {v a b : V}
    (hno : ∀ u, ¬ R u v) (h : Relation.TransGen R a b) : b ≠ v := by
  cases h with
  | single hab =>
    intro hbv
    subst hbv
    exact hno _ hab
  | tail _ hstep =>
    intro hbv
    subst hbv
    exact hno _ hstep

private lemma lift_transGen_of_no_out {V : Type} (G : Digraph V) (v : V) (c : {x : V // x ≠ v} → Fin 2)
    (cv : Fin 2) (i : Fin 2)
    (hno_out : ∀ u, (if hv : v = v then cv else c ⟨v, hv⟩) = i →
      (if hu : u = v then cv else c ⟨u, hu⟩) = i → ¬ G.Adj v u)
    {a b : V}
    (h : Relation.TransGen (fun x y =>
      (if hx : x = v then cv else c ⟨x, hx⟩) = i ∧
      (if hy : y = v then cv else c ⟨y, hy⟩) = i ∧ G.Adj x y) a b)
    (ha : a ≠ v) (hb : b ≠ v) :
    Relation.TransGen (fun x y : {x : V // x ≠ v} =>
      c x = i ∧ c y = i ∧ G.Adj x.1 y.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | single hab =>
    obtain ⟨h1, h2, h3⟩ := hab
    simp only [dif_neg ha, dif_neg hb] at h1 h2
    exact Relation.TransGen.single ⟨h1, h2, h3⟩
  | @tail y z hyz hstep ih =>
    have hy : y ≠ v := by
      intro hyv
      subst hyv
      exact hno_out z hstep.1 hstep.2.1 hstep.2.2
    have h1 := ih hy
    obtain ⟨hs1, hs2, hs3⟩ := hstep
    simp only [dif_neg hy, dif_neg hb] at hs1 hs2
    exact Relation.TransGen.tail h1 ⟨hs1, hs2, hs3⟩

private lemma lift_transGen_of_no_in {V : Type} (G : Digraph V) (v : V) (c : {x : V // x ≠ v} → Fin 2)
    (cv : Fin 2) (i : Fin 2)
    (hno_in : ∀ u, (if hu : u = v then cv else c ⟨u, hu⟩) = i →
      (if hv : v = v then cv else c ⟨v, hv⟩) = i → ¬ G.Adj u v)
    {a b : V}
    (h : Relation.TransGen (fun x y =>
      (if hx : x = v then cv else c ⟨x, hx⟩) = i ∧
      (if hy : y = v then cv else c ⟨y, hy⟩) = i ∧ G.Adj x y) a b)
    (ha : a ≠ v) (hb : b ≠ v) :
    Relation.TransGen (fun x y : {x : V // x ≠ v} =>
      c x = i ∧ c y = i ∧ G.Adj x.1 y.1) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h using Relation.TransGen.head_induction_on with
  | single hab =>
    obtain ⟨h1, h2, h3⟩ := hab
    simp only [dif_neg ha, dif_neg hb] at h1 h2
    exact Relation.TransGen.single ⟨h1, h2, h3⟩
  | @head x y hstep hyz ih =>
    have hy : y ≠ v := by
      intro hyv
      subst hyv
      exact hno_in x hstep.1 hstep.2.1 hstep.2.2
    have h2 := ih hy
    obtain ⟨hs1, hs2, hs3⟩ := hstep
    simp only [dif_neg ha, dif_neg hy] at hs1 hs2
    exact Relation.TransGen.head ⟨hs1, hs2, hs3⟩ h2

end OMA.Proof_opg_partitioning_planar_digraphs_R1_H2

theorem OMA.solution : OMA.R_opg_partitioning_planar_digraphs_R1.H2 := by
  intro V _ G v ho hdeg ⟨c, hc⟩
  open OMA.Proof_opg_partitioning_planar_digraphs_R1_H2 in
  have hno_loop : ∀ u, ¬ G.Adj u u := fun u h => ho u u h h
  rcases hdeg with hout | hin
  · let cv : Fin 2 :=
      if h : ∃ w, G.Adj v w then
        flipFin2 (c ⟨Classical.choose h, fun heq => by
          have hs := Classical.choose_spec h
          rw [heq] at hs
          exact hno_loop v hs⟩)
      else 0
    let c' : V → Fin 2 := fun x => if hx : x = v then cv else c ⟨x, hx⟩
    have hno_out : ∀ i u, c' v = i → c' u = i → ¬ G.Adj v u := by
      intro i u hcv hcu hvu
      have hex : ∃ w, G.Adj v w := ⟨u, hvu⟩
      have hu_eq : u = Classical.choose hex := hout u _ hvu (Classical.choose_spec hex)
      have hu_ne : u ≠ v := fun heq => by rw [heq] at hvu; exact hno_loop v hvu
      have hch_ne : Classical.choose hex ≠ v := fun heq => by
        have hs := Classical.choose_spec hex
        rw [heq] at hs
        exact hno_loop v hs
      have h1 : c' v = flipFin2 (c ⟨Classical.choose hex, hch_ne⟩) := by
        dsimp only [c', cv]
        rw [dif_pos rfl, dif_pos hex]
      have h2 : c' u = c ⟨Classical.choose hex, hch_ne⟩ := by
        dsimp only [c']
        rw [dif_neg hu_ne]
        congr 1
        exact Subtype.ext hu_eq
      exact flipFin2_ne _ (h1.symm.trans (hcv.trans (hcu.symm.trans h2)))
    refine ⟨c', fun i x hx hcyc => ?_⟩
    by_cases hxv : x = v
    · exact transGen_ne_left_of_no_out (fun u hu => hno_out i u hu.1 hu.2.1 hu.2.2) hcyc hxv
    · have hsub := lift_transGen_of_no_out G v c cv i (hno_out i) hcyc hxv hxv
      have hx' : c ⟨x, hxv⟩ = i := by
        simpa [c', dif_neg hxv] using hx
      exact hc i ⟨x, hxv⟩ hx' hsub
  · let cv : Fin 2 :=
      if h : ∃ w, G.Adj w v then
        flipFin2 (c ⟨Classical.choose h, fun heq => by
          have hs := Classical.choose_spec h
          rw [heq] at hs
          exact hno_loop v hs⟩)
      else 0
    let c' : V → Fin 2 := fun x => if hx : x = v then cv else c ⟨x, hx⟩
    have hno_in : ∀ i u, c' u = i → c' v = i → ¬ G.Adj u v := by
      intro i u hcu hcv huv
      have hex : ∃ w, G.Adj w v := ⟨u, huv⟩
      have hu_eq : u = Classical.choose hex := hin u _ huv (Classical.choose_spec hex)
      have hu_ne : u ≠ v := fun heq => by rw [heq] at huv; exact hno_loop v huv
      have hch_ne : Classical.choose hex ≠ v := fun heq => by
        have hs := Classical.choose_spec hex
        rw [heq] at hs
        exact hno_loop v hs
      have h1 : c' v = flipFin2 (c ⟨Classical.choose hex, hch_ne⟩) := by
        dsimp only [c', cv]
        rw [dif_pos rfl, dif_pos hex]
      have h2 : c' u = c ⟨Classical.choose hex, hch_ne⟩ := by
        dsimp only [c']
        rw [dif_neg hu_ne]
        congr 1
        exact Subtype.ext hu_eq
      exact flipFin2_ne _ (h1.symm.trans (hcv.trans (hcu.symm.trans h2)))
    refine ⟨c', fun i x hx hcyc => ?_⟩
    by_cases hxv : x = v
    · exact transGen_ne_right_of_no_in (fun u hu => hno_in i u hu.1 hu.2.1 hu.2.2) hcyc hxv
    · have hsub := lift_transGen_of_no_in G v c cv i (hno_in i) hcyc hxv hxv
      have hx' : c ⟨x, hxv⟩ = i := by
        simpa [c', dif_neg hxv] using hx
      exact hc i ⟨x, hxv⟩ hx' hsub
