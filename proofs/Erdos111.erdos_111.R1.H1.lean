import OMAReductions.R_Erdos111_erdos_111_R1

open Filter SimpleGraph Set
open scoped Classical

namespace Racer111

def tag {α : Type} [LinearOrder α] (p : α × α) : Sym2 α × Bool :=
  (s(p.1,p.2),decide (p.1 ≤ p.2))

theorem tag_inj {α : Type} [LinearOrder α] : Function.Injective (tag (α:=α)) := by
  intro x y ht
  have ep := congrArg Prod.fst ht
  change s(x.1,x.2)=s(y.1,y.2) at ep
  rcases Sym2.mk_eq_mk_iff.mp ep with e | e
  · exact e
  · subst x
    obtain ⟨a,b⟩ := y
    have h := congrArg Prod.snd ht
    change decide (b≤a)=decide (a≤b) at h
    rcases lt_trichotomy a b with hh | hh | hh
    · simp [hh.le,hh.not_ge] at h
    · subst b; rfl
    · simp [hh.le,hh.not_ge] at h

theorem bot_witness {X : Type} (K : SimpleGraph X) :
    K.edgeSet.ncard ∈ {m : ℕ | ∃ H : SimpleGraph X, H≤K ∧ H.IsBipartite ∧
      (K.edgeSet \ H.edgeSet).ncard=m} := by
  refine ⟨⊥,bot_le,⟨Coloring.mk (fun _ => (0 : Fin 2)) (fun h => h.elim)⟩,?_⟩
  simp

theorem bounded {V : Type} (G : SimpleGraph V) (n : ℕ) (hn : 0<n) :
    BddAbove {k : ℕ | ∃ S : Set V, S.ncard = n ∧ Erdos111.bipartiteDistance (G.induce S)=k} := by
  classical
  refine ⟨n.choose 2,?_⟩
  rintro k ⟨S,hS,rfl⟩
  have hsf := Set.finite_of_ncard_pos (hS ▸ hn)
  letI : Fintype S := hsf.fintype
  let K := G.induce S
  have bound : Erdos111.bipartiteDistance K ≤ K.edgeSet.ncard := Nat.sInf_le (bot_witness K)
  apply bound.trans
  have nf : Fintype.card S=n := by rw [← Set.toFinset_card,← Set.ncard_eq_toFinset_card',hS]
  simpa only [← nf,← Set.ncard_coe_finset,coe_edgeFinset] using K.card_edgeFinset_le_card_choose_two

theorem lower {V : Type} (G : SimpleGraph V) (S : Finset V) (M : ℕ)
    (force : ∀ f : V → Bool, 2*M < ((S ×ˢ S).filter fun t => G.Adj t.1 t.2 ∧ f t.1=f t.2).card) :
    M < Erdos111.bipartiteDistance (G.induce (S : Set V)) := by
  classical
  let K := G.induce (S : Set V)
  let B := Erdos111.bipartiteDistance K
  have sat : ∃ H : SimpleGraph ↥S, H ≤ K ∧ H.IsBipartite ∧ (K.edgeSet \ H.edgeSet).ncard=B :=
    Nat.sInf_mem ⟨_,bot_witness K⟩
  obtain ⟨H,hK,⟨col⟩,hB⟩ := sat
  let c (x : V) : Bool := if hx : x∈S then finTwoEquiv (col ⟨x,hx⟩) else false
  have extc (x : ↥S) : c x=finTwoEquiv (col x) := by simp [c,x.property]
  let P := (S ×ˢ S).filter fun t => G.Adj t.1 t.2 ∧ c t.1=c t.2
  let D := (K.edgeSet \ H.edgeSet).toFinset
  let f (t : ↥P) : ↥S × ↥S :=
    (⟨t.val.1,(Finset.mem_product.mp (Finset.mem_filter.mp t.property).1).1⟩,
      ⟨t.val.2,(Finset.mem_product.mp (Finset.mem_filter.mp t.property).1).2⟩)
  letI : LinearOrder ↥S := LinearOrder.lift' (Fintype.equivFin ↥S) (Fintype.equivFin ↥S).injective
  have cnt : P.attach.card ≤ (D ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun t => tag (f t))
    · intro t _
      apply Finset.mem_product.mpr
      refine ⟨?_,Finset.mem_univ _⟩
      have spec := (Finset.mem_filter.mp t.property).2
      change s((f t).1,(f t).2) ∈ (K.edgeSet \ H.edgeSet).toFinset
      apply Set.mem_toFinset.mpr
      refine ⟨spec.1,fun hadj => ?_⟩
      have eq : finTwoEquiv (col (f t).1)=finTwoEquiv (col (f t).2) := by
        rw [← extc,← extc]
        exact spec.2
      exact col.valid hadj (finTwoEquiv.injective eq)
    · intro t _ u _ he
      have hu := tag_inj he
      apply Subtype.ext
      exact Prod.ext (congrArg (fun z : ↥S × ↥S => z.1.val) hu) (congrArg (fun z : ↥S × ↥S => z.2.val) hu)
  have hd : D.card=B := by simpa only [D,← Set.ncard_eq_toFinset_card'] using hB
  have final := (force c).trans_le ((Finset.card_attach (s:=P)) ▸ cnt)
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_bool,hd] at final
  change M < B
  omega

end Racer111

theorem OMA.solution : OMA.R_Erdos111_erdos_111_R1.H1 := by
  classical
  intro h V G hG
  apply tendsto_atTop.2
  intro c
  obtain ⟨C,hC⟩ := exists_nat_gt c
  obtain ⟨N,hN⟩ := h V G hG C
  apply eventually_atTop.2
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨S,hS,force⟩ := hN n (by omega)
  have lb := Racer111.lower G S (C*n) (by simpa only [Nat.mul_assoc] using force)
  have upper : Erdos111.bipartiteDistance (G.induce (S : Set V)) ≤ Erdos111.hG G n := by
    apply le_csSup (Racer111.bounded G n (by omega))
    exact ⟨(S : Set V),(Set.ncard_coe_finset S).trans hS,rfl⟩
  apply hC.le.trans
  apply (le_div_iff₀ (by exact_mod_cast (show 0<n by omega) : (0:ℝ)<n)).2
  exact_mod_cast (lb.trans_le upper).le
