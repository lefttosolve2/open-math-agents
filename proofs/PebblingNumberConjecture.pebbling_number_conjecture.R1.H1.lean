import OMAReductions.R_PebblingNumberConjecture_pebbling_number_conjecture_R1

-- Step PebblingNumberConjecture.pebbling_number_conjecture.R1.H1: hypothesis H1 of reduction PebblingNumberConjecture.pebbling_number_conjecture.R1
-- Credit: @raineyjanella22-jpg
-- Proves Milans-Clark orderability for directed move multisets on finite simple graphs by strong
-- induction on F.card: base case F = 0, source move along an edge with in-degree 0, or minimal
-- directed cycle removal when every active vertex has positive in-degree.

private def pebblePath_trans {α : Type} {r : α → α → Prop} {a b c : α}
    (p : PebblingNumberConjecture.PebblePath r a b)
    (q : PebblingNumberConjecture.PebblePath r b c) :
    PebblingNumberConjecture.PebblePath r a c :=
  match q with
  | .refl _ => p
  | .step q' h => .step (pebblePath_trans p q') h

private lemma isReachable_of_move_trans {U : Type} [DecidableEq U] {G : SimpleGraph U}
    {A B C : PebblingNumberConjecture.PebbleDistribution U}
    (hAB : PebblingNumberConjecture.IsPebblingMove G A B)
    (hBC : PebblingNumberConjecture.IsReachable G B C) :
    PebblingNumberConjecture.IsReachable G A C := by
  rcases hBC with ⟨q⟩
  exact ⟨pebblePath_trans (.step (.refl A) hAB) q⟩

private lemma exists_cycle_multiset {U : Type} [Fintype U] [DecidableEq U]
    (F : Multiset (U × U)) (hFne : F ≠ 0)
    (hnosrc : ∀ u : U, 0 < (F.map Prod.fst).count u → 0 < (F.map Prod.snd).count u) :
    ∃ C : Multiset (U × U), 0 < C.card ∧ C ≤ F ∧ C.map Prod.fst = C.map Prod.snd := by
  have hpred : ∀ u : U, 0 < (F.map Prod.fst).count u → ∃ w : U, (w, u) ∈ F := by
    intro u hu
    have hin : u ∈ F.map Prod.snd := Multiset.count_pos.mp (hnosrc u hu)
    rcases Multiset.mem_map.mp hin with ⟨⟨w, u'⟩, hmem, rfl⟩
    exact ⟨w, hmem⟩
  let pred : U → U := fun u =>
    if h : ∃ w : U, (w, u) ∈ F then Classical.choose h else u
  have hpred_mem : ∀ u : U, 0 < (F.map Prod.fst).count u → (pred u, u) ∈ F := by
    intro u hu
    have hex := hpred u hu
    dsimp only [pred]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  obtain ⟨e₀, he₀⟩ := Multiset.exists_mem_of_ne_zero hFne
  let seq : ℕ → U := fun k => pred^[k] e₀.1
  have hseq_out : ∀ k : ℕ, 0 < (F.map Prod.fst).count (seq k) := by
    intro k
    induction k with
    | zero =>
      exact Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨e₀, he₀, rfl⟩)
    | succ k ih =>
      have hmem : (pred (seq k), seq k) ∈ F := hpred_mem (seq k) ih
      have heq : seq (k + 1) = pred (seq k) := Function.iterate_succ_apply' pred k e₀.1
      rw [heq]
      exact Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨(pred (seq k), seq k), hmem, rfl⟩)
  have hseq_edge : ∀ k : ℕ, (seq (k + 1), seq k) ∈ F := by
    intro k
    have heq : seq (k + 1) = pred (seq k) := Function.iterate_succ_apply' pred k e₀.1
    rw [heq]
    exact hpred_mem (seq k) (hseq_out k)
  have hrepeat : ∃ j : ℕ, ∃ i : ℕ, i < j ∧ seq i = seq j := by
    have hlt : Fintype.card U < Fintype.card (Fin (Fintype.card U + 1)) := by
      simp
    obtain ⟨x, y, hxy, hEq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card U + 1) => seq i.1) hlt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
    · exact ⟨y.1, x.1, h, hEq⟩
    · exact ⟨x.1, y.1, h, hEq.symm⟩
  classical
  let b : ℕ := Nat.find hrepeat
  have hb_spec : ∃ i : ℕ, i < b ∧ seq i = seq b := Nat.find_spec hrepeat
  obtain ⟨a, hab, hseq_ab⟩ := hb_spec
  have hseq_inj : ∀ x y : ℕ, x < b → y < b → seq x = seq y → x = y := by
    intro x y hx hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Nat.find_min hrepeat hy ⟨x, hlt, hxy⟩
    · exact Nat.find_min hrepeat hx ⟨y, hlt, hxy.symm⟩
  let m : ℕ := b - a - 1
  have hba : b - a = m + 1 := by omega
  have hamb : a + m + 1 = b := by omega
  let L : List (U × U) := (List.range (m + 1)).map (fun k => (seq (a + k + 1), seq (a + k)))
  refine ⟨↑L, ?_, ?_, ?_⟩
  · simp [L]
  · have hL_nodup : L.Nodup := by
      apply List.Nodup.map_on _ List.nodup_range
      intro k₁ hk₁ k₂ hk₂ heq
      rw [List.mem_range] at hk₁ hk₂
      have hsnd : seq (a + k₁) = seq (a + k₂) := congrArg Prod.snd heq
      have hidx : a + k₁ = a + k₂ := hseq_inj (a + k₁) (a + k₂) (by omega) (by omega) hsnd
      omega
    rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hL_nodup)]
    intro e he
    rw [Multiset.mem_coe, List.mem_map] at he
    rcases he with ⟨k, _, rfl⟩
    exact hseq_edge (a + k)
  · rw [Multiset.map_coe, Multiset.map_coe]
    have hfst : L.map Prod.fst =
        (List.range m).map (fun k => seq (a + k + 1)) ++ [seq a] := by
      dsimp only [L]
      rw [List.map_map, List.range_succ, List.map_append, List.map_singleton]
      simp only [Function.comp_def, hamb, hseq_ab]
    have hsnd : L.map Prod.snd =
        seq a :: (List.range m).map (fun k => seq (a + k + 1)) := by
      dsimp only [L]
      rw [List.map_map, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Function.comp_def, Nat.add_zero]
      rfl
    rw [hfst, hsnd]
    rw [← Multiset.coe_add, add_comm]
    rfl

theorem OMA.solution : OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R1.H1 := by
  intro U _ _ G D T F
  induction hcard : F.card using Nat.strong_induction_on generalizing D F with
  | _ n ih =>
    intro hadj hbal
    by_cases hF0 : F = 0
    · subst hF0
      refine ⟨D, PebblingNumberConjecture.IsReachable.refl G D, fun v => ?_⟩
      simpa using hbal v
    · by_cases hsrc : ∃ u : U, 0 < (F.map Prod.fst).count u ∧ (F.map Prod.snd).count u = 0
      · rcases hsrc with ⟨u, hout, hin⟩
        have hDu : 2 ≤ D u := by
          have h := hbal u
          omega
        have hu_mem : u ∈ F.map Prod.fst := Multiset.count_pos.mp hout
        rcases Multiset.mem_map.mp hu_mem with ⟨⟨u', w⟩, hmem, rfl⟩
        have huw : G.Adj u' w := hadj (u', w) hmem
        have hne : u' ≠ w := G.ne_of_adj huw
        let F' : Multiset (U × U) := F.erase (u', w)
        have hcons : (u', w) ::ₘ F' = F := Multiset.cons_erase hmem
        let D' : U → ℕ := fun x =>
          if x = w then D x + 1
          else if x = u' then D x - 2
          else D x
        have hmove : PebblingNumberConjecture.IsPebblingMove G D D' :=
          ⟨u', w, hDu, huw, rfl⟩
        have hcard' : F'.card < n := by
          rw [← hcard, ← hcons, Multiset.card_cons]
          omega
        have hadj' : ∀ e ∈ F', G.Adj e.1 e.2 := by
          intro e he
          exact hadj e (hcons ▸ Multiset.mem_cons_of_mem he)
        have hbal' : ∀ v : U,
            T v + 2 * (F'.map Prod.fst).count v ≤ D' v + (F'.map Prod.snd).count v := by
          intro v
          have hv := hbal v
          rw [← hcons, Multiset.map_cons, Multiset.map_cons] at hv
          dsimp only [D']
          dsimp only at hv
          by_cases hvw : v = w
          · subst hvw
            rw [if_pos rfl]
            rw [Multiset.count_cons_of_ne hne.symm, Multiset.count_cons_self] at hv
            omega
          · by_cases hvu : v = u'
            · subst hvu
              rw [if_neg hne, if_pos rfl]
              rw [Multiset.count_cons_self, Multiset.count_cons_of_ne hne] at hv
              omega
            · rw [if_neg hvw, if_neg hvu]
              rw [Multiset.count_cons_of_ne hvu, Multiset.count_cons_of_ne hvw] at hv
              omega
        obtain ⟨B, hreach, hTB⟩ := ih F'.card hcard' D' F' rfl hadj' hbal'
        exact ⟨B, isReachable_of_move_trans hmove hreach, hTB⟩
      · have hnosrc : ∀ u : U,
            0 < (F.map Prod.fst).count u → 0 < (F.map Prod.snd).count u := by
          intro u hout
          by_contra hin0
          exact hsrc ⟨u, hout, by omega⟩
        obtain ⟨C, hCpos, hCF, hCbal⟩ := exists_cycle_multiset F hF0 hnosrc
        let F' : Multiset (U × U) := F - C
        have hadd : F' + C = F := tsub_add_cancel_of_le hCF
        have hcard' : F'.card < n := by
          rw [← hcard, ← hadd, Multiset.card_add]
          omega
        have hadj' : ∀ e ∈ F', G.Adj e.1 e.2 := by
          intro e he
          exact hadj e (hadd ▸ Multiset.mem_add.mpr (Or.inl he))
        have hbal' : ∀ v : U,
            T v + 2 * (F'.map Prod.fst).count v ≤ D v + (F'.map Prod.snd).count v := by
          intro v
          have hv := hbal v
          rw [← hadd, Multiset.map_add, Multiset.map_add,
            Multiset.count_add, Multiset.count_add, hCbal] at hv
          omega
        exact ih F'.card hcard' D F' rfl hadj' hbal'
