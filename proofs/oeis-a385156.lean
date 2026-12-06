import OMAStatements.S_oeis_a385156

namespace OMA.P_oeis_a385156

open OMA.S_oeis_a385156
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

private def Satisfies {X : Type} (r : X → X → Prop) (f : X → Bool) : Prop :=
  ∀ i j, r i j → f i = f j

private def table (G : SimpleGraph (V n)) : Key n → Bool
  | .inl (u,v) => decide (G.Adj u v)
  | .inr b => b

@[simp] private theorem table_pin (G : SimpleGraph (V n)) (b : Bool) :
    table G (pin b) = b := rfl

private def GraphOf (f : Key n → Bool) (hf : Satisfies (shape (n := n)) f)
    (h0 : f (pin false) = false) : SimpleGraph (V n) where
  Adj u v := f (edge u v) = true
  symm := by
    constructor
    intro u v huv
    exact (hf _ _ (Or.inr ⟨u,v,rfl,rfl⟩)).symm.trans huv
  loopless := by
    constructor
    intro u hu
    have h := hf _ _ (Or.inl ⟨u,rfl,rfl⟩)
    rw [h0, hu] at h
    contradiction

private theorem table_shape (G : SimpleGraph (V n)) : Satisfies shape (table G) := by
  rintro _ _ (⟨u,rfl,rfl⟩ | ⟨u,v,rfl,rfl⟩)
  · simp [table]
  · simp only [table, decide_eq_decide]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

private theorem table_GraphOf (f : Key n → Bool) (hs : Satisfies shape f)
    (hp : ∀ b, f (pin b) = b) : table (GraphOf f hs (hp false)) = f := by
  funext i
  cases i with
  | inl p => obtain ⟨u,v⟩ := p; cases h : f (edge u v) <;> simp [table, GraphOf, h]
  | inr b => exact (hp b).symm

private theorem table_injective : Function.Injective (table (n := n)) := by
  intro G H h
  ext u v
  have he := congrFun h (edge u v)
  simpa [table] using he

private theorem table_side (G : SimpleGraph (V n)) {u v : V n} (h : u ≠ v)
    (b : Bool) (P : Prop) :
    table G (edge u v) = (if P then b else !b) ↔ ((Side G b).Adj u v ↔ P) := by
  classical
  cases b <;> by_cases ha : G.Adj u v <;> by_cases hd : P <;>
    simp [table, Side, SimpleGraph.compl_adj, h, ha, hd]

private theorem module_event (G : SimpleGraph (V n)) (s : Modules n) :
    Satisfies (event (.inl s)) (table G) ↔ Module G s.val := by
  constructor
  · intro h w hw u hu v hv
    simpa [table] using h _ _ ⟨w,hw,u,hu,v,hv,rfl,rfl⟩
  · rintro h _ _ ⟨w,hw,u,hu,v,hv,rfl,rfl⟩
    simpa [table] using h w hw u hu v hv

private theorem split_event (G : SimpleGraph (V n)) (s : Finset (V n)) :
    Satisfies (event (.inr (.inl s))) (table G) ↔
      G.IsClique (s : Set (V n)) ∧ G.IsIndepSet ((s : Set (V n))ᶜ) := by
  constructor
  · intro h
    constructor
    · intro u hu v hv huv
      simpa [table] using h _ _ ⟨u,v,huv,rfl,Or.inl ⟨hu,hv,rfl⟩⟩
    · intro u hu v hv huv
      simpa [table] using h _ _ ⟨u,v,huv,rfl,Or.inr ⟨hu,hv,rfl⟩⟩
  · rintro ⟨hc,hi⟩ _ _ ⟨u,v,huv,rfl,⟨hu,hv,rfl⟩ | ⟨hu,hv,rfl⟩⟩
    · simpa [table] using hc hu hv huv
    · simpa [table] using hi hu hv huv

private theorem leaf_event (G : SimpleGraph (V n)) (p : NamedNeighbor n) (b : Bool) :
    Satisfies (event (.inr (.inr (.inl (p,b))))) (table G) ↔
      ∀ w, (Side G b).Adj p.val.1 w ↔ w = p.val.2 := by
  constructor
  · intro h w
    by_cases hne : w = p.val.1
    · subst w
      simp [p.property]
    · apply (table_side G (Ne.symm hne) b (w = p.val.2)).mp
      have h' := h _ _ ⟨w,hne,rfl,rfl⟩
      by_cases hw : w = p.val.2 <;> simpa only [table_pin, hw, if_true, if_false] using h'
  · rintro h _ _ ⟨w,hw,rfl,rfl⟩
    have h' := (table_side G (Ne.symm hw) b (w = p.val.2)).mpr (h w)
    by_cases hwv : w = p.val.2 <;> simpa only [table_pin, hwv, if_true, if_false] using h'

private theorem path_event (G : SimpleGraph (V n)) (e : Fin 5 ↪ V n) (b : Bool) :
    Satisfies (event (.inr (.inr (.inr (e,b))))) (table G) ↔
      ∀ u v, (Side G b).Adj (e u) (e v) ↔ (SimpleGraph.pathGraph 5).Adj u v := by
  constructor
  · intro h u v
    by_cases he : u = v
    · subst v; simp
    · apply (table_side G (fun h => he (e.injective h)) b _).mp
      exact (h _ _ ⟨u,v,he,rfl,rfl⟩).trans rfl
  · rintro h _ _ ⟨u,v,he,rfl,rfl⟩
    exact ((table_side G (fun h => he (e.injective h)) b _).mpr (h u v)).trans rfl

private theorem avoids_iff (G : SimpleGraph (V n)) :
    (∀ b : Events n, ¬ Satisfies (event b) (table G)) ↔ Good G := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs hu hm
      exact h (.inl ⟨s,hs,hu⟩) ((module_event G ⟨s,hs,hu⟩).mpr hm)
    · rintro ⟨s,hc,hi⟩
      exact h (.inr (.inl s)) ((split_event G s).mpr ⟨hc,hi⟩)
    · rintro b v ⟨w,hw,huniq⟩
      let p : NamedNeighbor n := ⟨(v,w), (Side G b).ne_of_adj hw⟩
      exact h (.inr (.inr (.inl (p,b)))) ((leaf_event G p b).mpr
        fun z => ⟨huniq z, fun hz => hz ▸ hw⟩)
    · rintro b ⟨e⟩
      exact h (.inr (.inr (.inr (e.toEmbedding,b))))
        ((path_event G e.toEmbedding b).mpr fun _ _ => e.map_rel_iff)
  · rintro ⟨hm,hs,hl,hp⟩ b h
    rcases b with s | (s | (⟨p,b⟩ | ⟨e,b⟩))
    · exact hm s.val s.prop.1 s.prop.2 ((module_event G s).mp h)
    · exact hs ⟨s,(split_event G s).mp h⟩
    · have hh := (leaf_event G p b).mp h
      exact hl b p.val.1 ⟨p.val.2,(hh _).mpr rfl,fun z => (hh z).mp⟩
    · have hh := (path_event G e b).mp h
      exact hp b ⟨⟨e, fun {u v} => hh u v⟩⟩

private theorem iso_good {G H : SimpleGraph (V n)} (e : G ≃g H) (h : Good G) : Good H := by
  classical
  obtain ⟨hm,hs,hl,hp⟩ := h
  have hmapp (s : Finset (V n)) (u : V n) :
      u ∈ s.map e.symm.toEquiv.toEmbedding ↔ e u ∈ s := by
    constructor
    · rintro hu
      obtain ⟨w,hw,hew⟩ := Finset.mem_map.mp hu
      have hew' : e.symm w = u := hew
      exact (congrArg e hew' ▸ (by simpa using hw : e (e.symm w) ∈ s))
    · intro hu
      exact Finset.mem_map.mpr ⟨e u,hu,e.symm_apply_apply u⟩
  have hside (b : Bool) (u v : V n) :
      (Side H b).Adj (e u) (e v) ↔ (Side G b).Adj u v := by
    cases b
    · simp [Side, SimpleGraph.compl_adj, e.injective.ne_iff, e.map_adj_iff]
    · simpa [Side] using (e.map_adj_iff : H.Adj (e u) (e v) ↔ G.Adj u v)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs' hs'' hmod
    let t := s.map e.symm.toEquiv.toEmbedding
    apply hm t (by simpa [t] using hs') (by simpa [t] using hs'')
    intro w hw u hu v hv
    rw [← e.map_adj_iff, ← e.map_adj_iff]
    exact hmod (e w) (mt (hmapp s w).mpr hw) (e u) ((hmapp s u).mp hu)
      (e v) ((hmapp s v).mp hv)
  · rintro ⟨s,hc,hi⟩
    refine hs ⟨s.map e.symm.toEquiv.toEmbedding,?_,?_⟩
    · intro u hu v hv huv
      exact e.map_adj_iff.mp (hc ((hmapp _ _).mp hu) ((hmapp _ _).mp hv)
        (fun h => huv (e.injective h)))
    · intro u hu v hv huv hav
      exact hi (mt (hmapp _ _).mpr hu) (mt (hmapp _ _).mpr hv)
        (fun h => huv (e.injective h)) (e.map_adj_iff.mpr hav)
  · rintro b v ⟨w,hw,huniq⟩
    refine hl b (e.symm v) ⟨e.symm w,?_,?_⟩
    · apply (hside b _ _).mp
      simpa using hw
    · intro z hz
      have hzz := (hside b _ _).mpr hz
      have hz' : (Side H b).Adj v (e z) := by simpa using hzz
      simpa using congrArg e.symm (huniq (e z) hz')
  · rintro b ⟨f⟩
    apply hp b
    refine ⟨⟨f.toEmbedding.trans e.symm.toEquiv.toEmbedding, ?_⟩⟩
    intro u v
    change (Side G b).Adj (e.symm (f u)) (e.symm (f v)) ↔ _
    rw [← hside b, e.apply_symm_apply, e.apply_symm_apply]
    exact f.map_rel_iff

private def relabel (p : Equiv.Perm (V n)) (G : SimpleGraph (V n)) : SimpleGraph (V n) where
  Adj u v := G.Adj (p.symm u) (p.symm v)
  symm := by constructor; intro u v h; exact h.symm
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

private def relabel_iso (p : Equiv.Perm (V n)) (G : SimpleGraph (V n)) :
    G ≃g relabel p G :=
  ⟨p, by intro u v; simp [relabel]⟩

private instance admissibleAction (n : ℕ) : MulAction (Equiv.Perm (V n)) (Admissible n) where
  smul p G := ⟨relabel p G.val, iso_good (relabel_iso p G.val) G.prop⟩
  one_smul G := by apply Subtype.ext; rfl
  mul_smul p q G := by apply Subtype.ext; rfl

private theorem iso_eq_orbit (n : ℕ) :
    isoSetoid n = MulAction.orbitRel (Equiv.Perm (V n)) (Admissible n) := by
  ext G H
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  change Nonempty (G.val ≃g H.val) ↔ ∃ p : Equiv.Perm (V n), p • H = G
  constructor
  · rintro ⟨f⟩
    refine ⟨f.symm.toEquiv, Subtype.ext ?_⟩
    ext u v
    change H.val.Adj (f u) (f v) ↔ G.val.Adj u v
    exact f.map_adj_iff
  · rintro ⟨p, rfl⟩
    exact ⟨(relabel_iso p H.val).symm⟩

private theorem table_perm_iff (G : SimpleGraph (V n)) (p : Equiv.Perm (V n)) :
    Satisfies (permutation p) (table G) ↔ relabel p G = G := by
  constructor
  · intro h
    ext u v
    change G.Adj (p.symm u) (p.symm v) ↔ G.Adj u v
    simpa [table] using h _ _ ⟨p.symm u,p.symm v,rfl,rfl⟩
  · rintro h _ _ ⟨u,v,rfl,rfl⟩
    have hh := congrArg (fun G : SimpleGraph (V n) => G.Adj (p u) (p v)) h
    simpa [relabel,table] using hh

private def Pinned (f : Key n → Bool) : Prop := ∀ b, f (pin b) = b
private abbrev Fit (p : Equiv.Perm (V n)) :=
  {f : Key n → Bool // Pinned f ∧ Satisfies shape f ∧ Satisfies (permutation p) f}

private theorem equations_iff (p : Equiv.Perm (V n)) (s : Finset (Events n))
    (f : Key n → Bool) :
    Satisfies (equations p s) f ↔
      Satisfies shape f ∧ Satisfies (permutation p) f ∧ ∀ b ∈ s, Satisfies (event b) f := by
  constructor
  · intro h
    exact ⟨fun i j hij => h i j (Or.inl hij),
      fun i j hij => h i j (Or.inr (Or.inl hij)),
      fun b hb i j hij => h i j (Or.inr (Or.inr ⟨b,hb,hij⟩))⟩
  · rintro ⟨h₁,h₂,h₃⟩ i j (h | (h | ⟨b,hb,h⟩))
    · exact h₁ i j h
    · exact h₂ i j h
    · exact h₃ b hb i j h

private theorem respects_closure {X : Type} {r : X → X → Prop} {f : X → Bool}
    (hf : Satisfies r f) {u v} (h : Relation.EqvGen r u v) : f u = f v := by
  induction h with
  | rel a b h => exact hf a b h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private abbrev Matching (p : Equiv.Perm (V n)) (s : Finset (Events n)) :=
  {f : Key n → Bool // Pinned f ∧ Satisfies (equations p s) f}

private abbrev piece {p : Equiv.Perm (V n)} {s : Finset (Events n)}
    (i : Key n) : Components p s := Quotient.mk _ i

private def fill {p : Equiv.Perm (V n)} {s : Finset (Events n)}
    (_h : piece (p := p) (s := s) (pin false) ≠ piece (pin true))
    (g : freeComponents p s → Bool) (c : Components p s) : Bool :=
  if h0 : c = piece (pin false) then false else
    if h1 : c = piece (pin true) then true else g ⟨c,h0,h1⟩

private def componentEquiv (p : Equiv.Perm (V n)) (s : Finset (Events n))
    (h : piece (p := p) (s := s) (pin false) ≠ piece (pin true)) :
    Matching p s ≃ (freeComponents p s → Bool) where
  toFun f c := Quotient.lift f.val (fun _ _ hab => respects_closure f.prop.2 hab) c.val
  invFun g := ⟨fun i => fill h g (piece i), by
    constructor
    · intro b
      cases b <;> simp [fill, Ne.symm h]
    · intro i j hij
      have he : piece (p := p) (s := s) i = piece j :=
        Quotient.sound (Relation.EqvGen.rel i j hij)
      exact congrArg (fill h g) he⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    change fill h (fun c => Quotient.lift f.val _ c.val) (piece i) = f.val i
    by_cases h0 : piece (p := p) (s := s) i = piece (pin false)
    · rw [fill, dif_pos h0]
      rw [← f.prop.1 false]
      exact (respects_closure f.prop.2 (Quotient.exact h0)).symm
    · by_cases h1 : piece (p := p) (s := s) i = piece (pin true)
      · rw [fill, dif_neg h0, dif_pos h1]
        rw [← f.prop.1 true]
        exact (respects_closure f.prop.2 (Quotient.exact h1)).symm
      · simp [fill, h0, h1]
  right_inv g := by
    funext c
    obtain ⟨c,h0,h1⟩ := c
    induction c using Quotient.inductionOn with
    | _ i => simp [fill, h0, h1]

private theorem matching_card (p : Equiv.Perm (V n)) (s : Finset (Events n)) :
    Nat.card (Matching p s) = fittingCount p s := by
  unfold fittingCount
  split
  · rename_i h
    have empty : IsEmpty (Matching p s) :=
      ⟨fun f => by
        have hh := respects_closure f.prop.2 (Quotient.exact h)
        rw [f.prop.1 false, f.prop.1 true] at hh
        contradiction⟩
    exact Nat.card_eq_zero.mpr (Or.inl empty)
  · rename_i h
    let : Finite (Components p s) := Finite.of_surjective (piece (p := p) (s := s))
      Quotient.mk_surjective
    let : Finite (freeComponents p s) := Subtype.finite
    rw [Nat.card_congr (componentEquiv p s h), Nat.card_fun]
    simp

private abbrev AvoidFit (p : Equiv.Perm (V n)) :=
  {f : Fit p // ∀ b : Events n, ¬ Satisfies (event b) f.val}

private def fixedEquiv (p : Equiv.Perm (V n)) :
    MulAction.fixedBy (Admissible n) p ≃ AvoidFit p where
  toFun G := ⟨⟨table G.val.val,fun _ => rfl,table_shape _,(table_perm_iff _ _).mpr
    (congrArg Subtype.val G.prop)⟩,(avoids_iff _).mpr G.val.prop⟩
  invFun f := by
    let G := GraphOf f.val.val f.val.prop.2.1 (f.val.prop.1 false)
    have he : table G = f.val.val := table_GraphOf _ _ f.val.prop.1
    have hg : Good G := (avoids_iff G).mp (he ▸ f.prop)
    have hp : relabel p G = G := (table_perm_iff _ _).mp (he ▸ f.val.prop.2.2)
    exact ⟨⟨G,hg⟩,Subtype.ext hp⟩
  left_inv G := by
    apply Subtype.ext
    apply Subtype.ext
    apply table_injective
    exact table_GraphOf (table G.val.val) (table_shape G.val.val) (fun _ => rfl)
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    exact table_GraphOf f.val.val f.val.prop.2.1 f.val.prop.1

private instance fitFintype (p : Equiv.Perm (V n)) : Fintype (Fit p) := Fintype.ofFinite _

private def eventSet (p : Equiv.Perm (V n)) (b : Events n) : Finset (Fit p) :=
  Finset.univ.filter fun f => Satisfies (event b) f.val

private theorem mem_all (p : Equiv.Perm (V n)) (s : Finset (Events n)) (f : Fit p) :
    f ∈ s.inf (eventSet p) ↔ ∀ b ∈ s, Satisfies (event b) f.val := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => simp [eventSet, ih]

private theorem mem_avoided (p : Equiv.Perm (V n)) (s : Finset (Events n)) (f : Fit p) :
    f ∈ s.inf (fun b => (eventSet p b)ᶜ) ↔ ∀ b ∈ s, ¬ Satisfies (event b) f.val := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.inf_insert]
    change f ∈ (eventSet p b)ᶜ ∩ s.inf (fun b => (eventSet p b)ᶜ) ↔ _
    rw [Finset.mem_inter,ih]
    simp [eventSet]

private def matchEquiv (p : Equiv.Perm (V n)) (s : Finset (Events n)) :
    ↥(s.inf (eventSet p)) ≃ Matching p s where
  toFun f := ⟨f.val.val,f.val.prop.1,(equations_iff p s _).mpr
    ⟨f.val.prop.2.1, f.val.prop.2.2,(mem_all _ _ _).mp f.prop⟩⟩
  invFun f := by
    let h := (equations_iff p s _).mp f.prop.2
    exact ⟨⟨f.val,f.prop.1,h.1,h.2.1⟩,(mem_all _ _ _).mpr h.2.2⟩
  left_inv f := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv f := by apply Subtype.ext; rfl

private def avoidEquiv (p : Equiv.Perm (V n)) :
    ↥((Finset.univ : Finset (Events n)).inf (fun b => (eventSet p b)ᶜ)) ≃ AvoidFit p where
  toFun f := ⟨f.val,fun b => (mem_avoided _ _ _).mp f.prop b (Finset.mem_univ b)⟩
  invFun f := ⟨f.val,(mem_avoided _ _ _).mpr fun b _ => f.prop b⟩
  left_inv f := by apply Subtype.ext; rfl
  right_inv f := by apply Subtype.ext; rfl

private theorem fixed_count (p : Equiv.Perm (V n)) :
    (Nat.card (MulAction.fixedBy (Admissible n) p) : ℤ) =
      ∑ s ∈ (Finset.univ : Finset (Events n)).powerset,
        (-1 : ℤ) ^ s.card * (fittingCount p s : ℤ) := by
  have hc (s : Finset (Events n)) : (s.inf (eventSet p)).card = fittingCount p s := by
    rw [← matching_card, ← Nat.card_congr (matchEquiv p s), Nat.card_eq_fintype_card]
    exact (Fintype.card_coe _).symm
  rw [Nat.card_congr (fixedEquiv p), ← Nat.card_congr (avoidEquiv p),
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl
  intro s _
  rw [hc s]

theorem answer (n : ℕ) : ((n.factorial * a n : ℕ) : ℤ) = formula n := by
  let (p : Equiv.Perm (V n)) : Fintype (MulAction.fixedBy (Admissible n) p) := Fintype.ofFinite _
  let : Fintype (Quotient (MulAction.orbitRel (Equiv.Perm (V n)) (Admissible n))) :=
    Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (V n)) (Admissible n)
  simp only [← Nat.card_eq_fintype_card, ← iso_eq_orbit n, Nat.card_perm, Nat.card_fin] at h
  unfold formula
  simp_rw [← fixed_count]
  rw [← Nat.cast_sum, h, a, Nat.mul_comm]

end
end OMA.P_oeis_a385156

theorem OMA.solution : type_of% @OMA.S_oeis_a385156.main := OMA.P_oeis_a385156.answer
