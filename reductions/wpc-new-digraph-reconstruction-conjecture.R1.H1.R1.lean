import OMAReductions.R_wpc_new_digraph_reconstruction_conjecture_R1

namespace OMA.R_wpc_new_digraph_reconstruction_conjecture_R1_H1_R1

/-!
Reverse all arcs if necessary so that indegrees are the separated spectrum.
At a vertex-deleted card, every isomorphism preserves each surviving vertex's
original indegree and the arc from the deleted vertex to it. The remaining
incidence is ambiguous only if two surviving vertices of equal indegree
and consecutive outdegrees have the same card outdegree. This follows by
counting how the permutation induced by the card and deck correspondences
moves across a threshold in each indegree class.
-/

open OMA.S_wpc_new_digraph_reconstruction_conjecture
open scoped Classical
open scoped BigOperators

private theorem permutationCross {U : Type} [Fintype U] (g : U ≃ U) (P : U → Prop)
    (a : U) (ha : P a) (hna : ¬ P (g a)) : ∃ b, ¬ P b ∧ P (g b) := by
  classical
  by_contra h
  let S := Finset.univ.filter P
  let T := Finset.univ.filter (fun b => P (g b))
  have hcard : T.card = S.card := by
    simpa only [S, T, Finset.sum_boole, Nat.cast_id] using
      g.sum_comp (fun b => if P b then (1 : ℕ) else 0)
  have hsub : T ⊆ S := by
    intro x hx
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_contra hx'
    exact h ⟨x,hx',hx⟩
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hm : a ∈ T := by rw [heq]; simp [S,ha]
  exact hna (by simpa [T] using hm)

private theorem recoverIncidences {U : Type} [Fintype U] (g : U ≃ U) (o i : U → ℕ)
    (P Q : U → Prop) [DecidablePred P] [DecidablePred Q]
    (fixed : ∀ x, i x = i (g x))
    (update : ∀ x, o x + (if Q x then 1 else 0) = o (g x) + (if P x then 1 else 0))
    (clean : ¬ ∃ a b, i a = i b ∧ o a = o b + 1 ∧ P a ∧ ¬ P b) : ∀ x, P x ↔ Q x := by
  classical
  have crosses (d k : ℕ) (a b : U)
      (ha : i a = d ∧ k ≤ o a) (hga : ¬ (i (g a) = d ∧ k ≤ o (g a)))
      (hb : ¬ (i b = d ∧ k ≤ o b)) (hgb : i (g b) = d ∧ k ≤ o (g b)) : False := by
    have hia := (fixed a).symm.trans ha.1
    have hib := (fixed b).trans hgb.1
    have highSmall : o (g a) < k := lt_of_not_ge fun h => hga ⟨hia,h⟩
    have lowSmall : o b < k := lt_of_not_ge fun h => hb ⟨hib,h⟩
    have high : o a = k ∧ P a := by
      have h := update a
      have := ha.2
      by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp,hq] at h ⊢ <;> omega
    have low : o b + 1 = k ∧ ¬ P b := by
      have h := update b
      have := hgb.2
      by_cases hp : P b <;> by_cases hq : Q b <;> simp [hp,hq] at h ⊢ <;> omega
    exact clean ⟨a,b,ha.1.trans hib.symm,high.1.trans low.1.symm,high.2,low.2⟩
  intro a
  constructor
  · intro hp
    by_contra hq
    have h := update a
    simp only [hp,hq,if_true,if_false,Nat.add_zero] at h
    let cut (x : U) := i x = i a ∧ o a ≤ o x
    have ha : cut a := ⟨rfl,le_rfl⟩
    have hga : ¬ cut (g a) := fun hga => by have := hga.2; omega
    obtain ⟨b,hb,hgb⟩ := permutationCross g cut a ha hga
    exact crosses (i a) (o a) a b ha hga hb hgb
  · intro hq
    by_contra hp
    have h := update a
    simp only [hp,hq,if_true,if_false,Nat.add_zero] at h
    let cut (x : U) := i x = i a ∧ o (g a) ≤ o x
    have ha : ¬ cut a := fun ha => by have := ha.2; omega
    have hga : cut (g a) := ⟨(fixed a).symm,le_rfl⟩
    obtain ⟨b,hb,hgb⟩ := permutationCross g (fun x => ¬ cut x) a ha (not_not_intro hga)
    exact crosses (i a) (o (g a)) b a (not_not.mp hb) hgb ha hga

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/120175 (via LTS Wiki)
private theorem eraseCount {V : Type} [Fintype V] (P : V → Prop) (v : V) :
    (Finset.univ.filter P).card = (if P v then 1 else 0) + ∑ a : {x // x ≠ v}, if P a then 1 else 0 := by
  classical
  have h := (Equiv.optionSubtypeNe v).sum_comp (fun x => if P x then (1 : ℕ) else 0)
  rw [Fintype.sum_option] at h
  simpa using h.symm

private theorem degreeBalance {V W : Type} [Fintype V] [Fintype W] (v : V) (w : W)
    (e : {x // x ≠ v} ≃ {y // y ≠ w}) (P : V → Prop) (Q : W → Prop)
    (hp : ∀ x, P x.val ↔ Q (e x).val) :
    (Finset.univ.filter P).card + (if Q w then 1 else 0) =
      (Finset.univ.filter Q).card + (if P v then 1 else 0) := by
  classical
  have h := e.sum_comp (fun a => if Q a.val then (1 : ℕ) else 0)
  simp_rw [← hp] at h
  rw [eraseCount P v, eraseCount Q w, h]
  omega

private theorem recoverCard {V W : Type} [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W)
    (hd : ∀ v, ¬ D.Adj v v) (he : ∀ w, ¬ E.Adj w w)
    (hin : ¬ ∃ a b, inDeg D a = inDeg D b + 1) (f : V ≃ W)
    (h : ∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v))
    (r : V) (clean : ¬ ∃ a b : V, a ≠ r ∧ b ≠ r ∧ inDeg D a = inDeg D b ∧
      outDeg D a = outDeg D b + 1 ∧ D.Adj a r ∧ ¬ D.Adj b r) : Nonempty (D.Adj ≃r E.Adj) := by
  classical
  let e := (h r).1.some
  let f' : {v // v ≠ r} ≃ {w // w ≠ f r} := f.subtypeEquiv (fun _ => f.injective.ne_iff.symm)
  let g := e.toEquiv.trans f'.symm
  have hv (a : {v // v ≠ r}) : f (g a).val = (e a).val := by
    change (f' (g a)).val = (e a).val
    simp [g]
  have outMatch (a : {v // v ≠ r}) : outDeg D (g a).val = outDeg E (e a).val := by
    simpa only [hv] using (h (g a).val).2.1
  have inMatch (a : {v // v ≠ r}) : inDeg D (g a).val = inDeg E (e a).val := by
    simpa only [hv] using (h (g a).val).2.2
  have inStep (a : {v // v ≠ r}) :
      inDeg D a.val + (if E.Adj (f r) (e a).val then 1 else 0) =
        inDeg D (g a).val + (if D.Adj r a.val then 1 else 0) := by
    rw [inMatch]
    exact degreeBalance r (f r) e.toEquiv (fun b => D.Adj b a.val)
      (fun b => E.Adj b (e a).val) (fun _ => e.map_rel_iff.symm)
  have outgoing (a : {v // v ≠ r}) : D.Adj r a.val ↔ E.Adj (f r) (e a).val := by
    have balance := inStep a
    constructor
    · intro har
      by_contra her
      apply hin
      exact ⟨a.val,(g a).val,by simpa [har,her] using balance⟩
    · intro her
      by_contra har
      apply hin
      exact ⟨(g a).val,a.val,by simpa [har,her] using balance.symm⟩
  have fixed (a : {v // v ≠ r}) : inDeg D a.val = inDeg D (g a).val := by
    have balance := inStep a
    by_cases ha : D.Adj r a.val
    · simpa [ha, (outgoing a).mp ha] using balance
    · have he : ¬ E.Adj (f r) (e a).val := fun hb => ha ((outgoing a).mpr hb)
      simpa [ha,he] using balance
  have outStep (a : {v // v ≠ r}) :
      outDeg D a.val + (if E.Adj (e a).val (f r) then 1 else 0) =
        outDeg D (g a).val + (if D.Adj a.val r then 1 else 0) := by
    rw [outMatch]
    exact degreeBalance r (f r) e.toEquiv (D.Adj a.val)
      (E.Adj (e a).val) (fun _ => e.map_rel_iff.symm)
  have incoming := recoverIncidences g (fun a => outDeg D a.val) (fun a => inDeg D a.val)
    (fun a => D.Adj a.val r) (fun a => E.Adj (e a).val (f r)) fixed outStep
    (fun ⟨a,b,hi,ho,ha,hb⟩ => clean ⟨a.val,b.val,a.property,b.property,hi,ho,ha,hb⟩)
  let F := ((Equiv.optionSubtypeNe r).symm.trans e.toEquiv.optionCongr).trans (Equiv.optionSubtypeNe (f r))
  have self : F r = f r := by simp [F]
  have other (a : {x // x ≠ r}) : F a.val = (e a).val := by
    simp [F, Equiv.optionSubtypeNe_symm_of_ne a.property]
  refine ⟨{ toEquiv := F, map_rel_iff' := ?_ }⟩
  intro a b
  by_cases ha : a = r <;> by_cases hb : b = r
  · simp [ha,hb,self,hd,he]
  · subst a; rw [self,other ⟨b,hb⟩]; exact (outgoing ⟨b,hb⟩).symm
  · subst b; rw [self,other ⟨a,ha⟩]; exact (incoming ⟨a,ha⟩).symm
  · rw [other ⟨a,ha⟩,other ⟨b,hb⟩]; exact e.map_rel_iff

/-- The normalized case of constant indegree, with an ambiguous pair on every card. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W),
    (∀ v, ¬ D.Adj v v) → (∀ w, ¬ E.Adj w w) →
    (∀ a b, inDeg D a = inDeg D b) →
    (∀ r, ∃ a b : V, a ≠ r ∧ b ≠ r ∧ inDeg D a = inDeg D b ∧
      outDeg D a = outDeg D b + 1 ∧ D.Adj a r ∧ ¬ D.Adj b r) →
    (∀ r, ∃ a b : W, a ≠ r ∧ b ≠ r ∧ inDeg E a = inDeg E b ∧
      outDeg E a = outDeg E b + 1 ∧ E.Adj a r ∧ ¬ E.Adj b r) →
    ∀ f : V ≃ W, (∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v)) →
    Nonempty (D.Adj ≃r E.Adj)

/-- At least two indegree values with gaps, and an ambiguous pair on every card. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W),
    (∀ v, ¬ D.Adj v v) → (∀ w, ¬ E.Adj w w) →
    (¬ ∃ a b, inDeg D a = inDeg D b + 1) → (∃ a b, inDeg D a ≠ inDeg D b) →
    (∀ r, ∃ a b : V, a ≠ r ∧ b ≠ r ∧ inDeg D a = inDeg D b ∧
      outDeg D a = outDeg D b + 1 ∧ D.Adj a r ∧ ¬ D.Adj b r) →
    (∀ r, ∃ a b : W, a ≠ r ∧ b ≠ r ∧ inDeg E a = inDeg E b ∧
      outDeg E a = outDeg E b + 1 ∧ E.Adj a r ∧ ¬ E.Adj b r) →
    ∀ f : V ≃ W, (∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v)) →
    Nonempty (D.Adj ≃r E.Adj)

theorem main : H1 → H2 → OMA.R_wpc_new_digraph_reconstruction_conjecture_R1.H1 := by
  intro regular varied
  have norm (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W)
      (hd : ∀ v, ¬ D.Adj v v) (he : ∀ w, ¬ E.Adj w w)
      (hin : ¬ ∃ a b, inDeg D a = inDeg D b + 1) (f : V ≃ W)
      (h : ∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v)) :
      Nonempty (D.Adj ≃r E.Adj) := by
    classical
    by_cases hclean : ∃ r, ¬ ∃ a b : V, a ≠ r ∧ b ≠ r ∧ inDeg D a = inDeg D b ∧
      outDeg D a = outDeg D b + 1 ∧ D.Adj a r ∧ ¬ D.Adj b r
    · obtain ⟨r, hr⟩ := hclean
      exact recoverCard D E hd he hin f h r hr
    by_cases hcleanE : ∃ r, ¬ ∃ a b : W, a ≠ r ∧ b ≠ r ∧ inDeg E a = inDeg E b ∧
      outDeg E a = outDeg E b + 1 ∧ E.Adj a r ∧ ¬ E.Adj b r
    · obtain ⟨r, hr⟩ := hcleanE
      have hinE : ¬ ∃ a b, inDeg E a = inDeg E b + 1 := by
        rintro ⟨a,b,hab⟩
        obtain ⟨a,rfl⟩ := f.surjective a
        obtain ⟨b,rfl⟩ := f.surjective b
        exact hin ⟨a,b,by simpa only [← (h a).2.2, ← (h b).2.2] using hab⟩
      have hs (w : W) : CardsIso E D w (f.symm w) ∧
          outDeg E w = outDeg D (f.symm w) ∧ inDeg E w = inDeg D (f.symm w) := by
        obtain ⟨v,rfl⟩ := f.surjective w
        obtain ⟨⟨e⟩,ho,hi⟩ := h v
        rw [f.symm_apply_apply]
        exact ⟨⟨e.symm⟩,ho.symm,hi.symm⟩
      exact ⟨(recoverCard E D he hd hinE f.symm hs r hr).some.symm⟩
    have hall (r : V) : ∃ a b : V, a ≠ r ∧ b ≠ r ∧ inDeg D a = inDeg D b ∧
        outDeg D a = outDeg D b + 1 ∧ D.Adj a r ∧ ¬ D.Adj b r :=
      not_not.mp (fun hr => hclean ⟨r,hr⟩)
    have hallE (r : W) : ∃ a b : W, a ≠ r ∧ b ≠ r ∧ inDeg E a = inDeg E b ∧
        outDeg E a = outDeg E b + 1 ∧ E.Adj a r ∧ ¬ E.Adj b r :=
      not_not.mp (fun hr => hcleanE ⟨r,hr⟩)
    by_cases hreg : ∀ a b, inDeg D a = inDeg D b
    · exact regular V W D E hd he hreg hall hallE f h
    · push Not at hreg
      exact varied V W D E hd he hin hreg hall hallE f h
  intro V W _ _ D E hd he hxor f h
  rcases hxor with ⟨_,hin⟩ | ⟨_,hout⟩
  · exact norm V W D E hd he hin f h
  let DR : Digraph V := ⟨fun a b => D.Adj b a⟩
  let ER : Digraph W := ⟨fun a b => E.Adj b a⟩
  have hrev (v : V) : CardsIso DR ER v (f v) ∧
      outDeg DR v = outDeg ER (f v) ∧ inDeg DR v = inDeg ER (f v) := by
    obtain ⟨⟨e⟩, ho, hi⟩ := h v
    exact ⟨⟨{ toEquiv := e.toEquiv, map_rel_iff' := fun {_ _} => e.map_rel_iff }⟩,hi,ho⟩
  obtain ⟨e⟩ := norm V W DR ER hd he hout f hrev
  exact ⟨{ toEquiv := e.toEquiv, map_rel_iff' := fun {_ _} => e.map_rel_iff }⟩

end OMA.R_wpc_new_digraph_reconstruction_conjecture_R1_H1_R1
