import OMAStatements.S_mo_435750
open Finset

open scoped BigOperators

private lemma sum_tr {p : ℕ} (c : ZMod p) (m : Multiset (ZMod p)) :
    (m.map (· + c)).sum = m.sum + m.card * c := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih => simp [ih]; ring

private def tr_eqv {p k : ℕ} [Fact p.Prime] (hk : (k : ZMod p) ≠ 0) (s t : ZMod p) :
    {m : Sym (ZMod p) k // m.1.sum = s} ≃ {m : Sym (ZMod p) k // m.1.sum = t} :=
  let c := (t - s) / k
  have hc : (k : ZMod p) * c = t - s := by dsimp [c]; field_simp
  { toFun m := ⟨m.1.map (· + c), by
      change (m.1.1.map (· + c)).sum = t; rw [sum_tr, m.1.2, m.2, hc]; ring⟩
    invFun m := ⟨m.1.map (· + -c), by
      change (m.1.1.map (· + -c)).sum = s; rw [sum_tr, m.1.2, m.2, mul_neg, hc]; ring⟩
    left_inv m := Subtype.ext <| by
      change (m.1.map (· + c)).map (· + -c) = m.1; simp [Sym.map_map, add_assoc]
    right_inv m := Subtype.ext <| by
      change (m.1.map (· + -c)).map (· + c) = m.1; simp [Sym.map_map, add_assoc] }

private def rem_eqv {p k : ℕ} (T : Finset (ZMod p)) (hT : T.card ≤ k) (s : ZMod p) :
    {m : Sym (ZMod p) k // T.val ≤ m.1 ∧ m.1.sum = s} ≃
      {m : Sym (ZMod p) (k - T.card) // m.1.sum = s - T.val.sum} where
  toFun m := ⟨⟨m.1.1 - T.val, by rw [Multiset.card_sub m.2.1, m.1.2, card_def]⟩, by
    have h := congrArg Multiset.sum (Multiset.sub_add_cancel m.2.1)
    rw [Multiset.sum_add, m.2.2] at h
    exact eq_sub_of_add_eq h⟩
  invFun m := ⟨⟨m.1.1 + T.val, by rw [Multiset.card_add, m.1.2, ← card_def, Nat.sub_add_cancel hT]⟩,
    Multiset.le_add_left _ _, by rw [Multiset.sum_add, m.2, sub_add_cancel]⟩
  left_inv m := Subtype.ext (Sym.ext (Multiset.sub_add_cancel m.2.1))
  right_inv _ := Subtype.ext (Sym.ext Multiset.add_sub_cancel_right)

theorem OMA.solution : type_of% @OMA.S_mo_435750.main := by
  intro p hp A k ha hk s
  have same (t : ZMod p) :
      ((A.sym k).filter fun m => m.1.sum = t).card = ((A.sym k).filter fun m => m.1.sum = s).card := by
    let B := Aᶜ
    let G (x : ZMod p) : Finset (Sym (ZMod p) k) := univ.filter (x ∈ ·)
    have hmem {U : Finset (ZMod p)} {H : ZMod p → Finset (Sym (ZMod p) k)} {m} :
        m ∈ U.inf H ↔ ∀ x ∈ U, m ∈ H x := by simp [← singleton_subset_iff, le_inf_iff]
    have hsup : B.inf (fun b => (G b)ᶜ) = A.sym k := by
      ext m; simp only [hmem, mem_compl, G, B, mem_filter, mem_univ,
        true_and, mem_sym_iff]
      exact ⟨fun hm x hx => by by_contra hn; exact hm x hn hx, fun hm x hx hxm => hx (hm x hxm)⟩
    have hex (u : ZMod p) : (((A.sym k).filter fun m => m.1.sum = u).card : ℤ) =
        ∑ T ∈ B.powerset, (-1 : ℤ) ^ T.card • (((T.inf G).filter fun m => m.1.sum = u).card : ℤ) := by
      simp only [natCast_card_filter, ← hsup]
      exact inclusion_exclusion_sum_inf_compl B G _
    have hc (T : Finset (ZMod p)) (u : ZMod p) :
        ((T.inf G).filter fun m => m.1.sum = u).card =
          Nat.card {m : Sym (ZMod p) k // T.val ≤ m.1 ∧ m.1.sum = u} := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr <| Equiv.subtypeEquivRight fun m => by
        simp only [mem_filter, hmem, G, mem_univ, true_and, Multiset.le_iff_subset T.nodup]
        rfl
    suffices (((A.sym k).filter fun m => m.1.sum = t).card : ℤ) =
        ((A.sym k).filter fun m => m.1.sum = s).card by exact_mod_cast this
    rw [hex, hex]
    refine sum_congr rfl fun T hT => ?_
    have hTk : T.card < k := (card_le_card (mem_powerset.mp hT)).trans_lt
      (by rw [show B.card = p - A.card by rw [card_compl, ZMod.card]]; exact ha)
    have hn : ((k - T.card : ℕ) : ZMod p) ≠ 0 := fun hd =>
      not_le_of_gt (by omega : k - T.card < p)
        (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hd))
    rw [hc, hc, Nat.card_congr ((rem_eqv T hTk.le t).trans
      ((tr_eqv hn _ _).trans (rem_eqv T hTk.le s).symm))]
  have hf := card_eq_sum_card_fiberwise
    (f := fun m : Sym (ZMod p) k => m.1.sum) (s := A.sym k) (t := univ) fun _ _ => mem_univ _
  have hsum : (A.sym k).card = p * ((A.sym k).filter fun m => m.1.sum = s).card := by
    rw [hf]; simp_rw [same]; simp [ZMod.card]
  have hsym : (A.sym k).card = (k + A.card - 1).choose k := by
    have hm : (univ : Finset A).map (Function.Embedding.subtype _) = A := by
      rw [univ_eq_attach, attach_map_val]
    conv_lhs => rw [← hm, sym_map, card_map, sym_univ, card_univ]
    rw [Sym.card_sym_eq_choose, Fintype.card_coe, Nat.add_comm]
  exact hsum.symm.trans hsym
