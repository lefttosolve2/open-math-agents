import OMAStatements.S_oeis_a269565
open SimpleGraph

open OMA.S_oeis_a269565

abbrev Labels (n m : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin m)

def relabel {n m : ℕ} (g : Labels n m) (p : HamPath n m) : HamPath n m := by
  let e := g.1.prodCongr g.2
  refine ⟨p.1.map e, ?_, List.Nodup.map e.injective p.2.2.1, ?_⟩
  · rw [List.isChain_map]
    exact p.2.1.imp fun v w h => by simpa [e, rook, boxProd_adj, top_adj] using h
  · exact fun v => e.apply_symm_apply v ▸ (List.mem_map_of_mem (f := e) (p.2.2.2 (e.symm v)))

private instance {n m : ℕ} : MulAction (Labels n m) (HamPath n m) where
  smul := relabel
  one_smul p := Subtype.ext <| by
    change p.1.map _ = p.1
    simp
  mul_smul g h p := Subtype.ext <| by
    change p.1.map _ = (p.1.map _).map _
    rw [List.map_map]
    rfl

lemma free {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (p : HamPath n m) :
    MulAction.stabilizer (Labels n m) p = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  have h := congrArg (fun t : HamPath n m => t.1) (hg : g • p = p)
  change p.1.map (g.1.prodCongr g.2) = p.1 at h
  have h' v : (g.1.prodCongr g.2) v = v :=
    List.map_inj_left.1 (show p.1.map (g.1.prodCongr g.2) = p.1.map id by simpa using h) v (p.2.2.2 v)
  exact Prod.ext (Equiv.ext fun i => congrArg Prod.fst (h' (i, ⟨0, by omega⟩)))
    (Equiv.ext fun j => congrArg Prod.snd (h' (⟨0, by omega⟩, j)))

theorem OMA.solution : type_of% @OMA.S_oeis_a269565.main := fun n m hn hm => by
  let G := Labels n m
  let P := HamPath n m
  have e : P ≃ Quotient (MulAction.orbitRel G P) × G := (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G P).trans
    (Equiv.sigmaEquivProdOfEquiv fun q => by
      rw [free hn hm q.out]
      exact QuotientGroup.quotientBot.toEquiv)
  change _ ∣ Nat.card P
  rw [Nat.card_congr e, Nat.card_prod, show Nat.card G = n.factorial * m.factorial by
    simp [G, Labels, Nat.card_eq_fintype_card, Fintype.card_perm]]
  apply dvd_mul_left
