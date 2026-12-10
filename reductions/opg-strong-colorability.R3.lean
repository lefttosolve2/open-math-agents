import OMAStatements.S_opg_strong_colorability
import Mathlib

/-!
Reduction of the strong colorability conjecture (`opg-strong-colorability`) via complete
resolution of `Δ = 1` and `(2Δ)`-core peeling for `Δ ≥ 2`.

We prove unconditionally:
1. For `Δ = 1`, every graph is strongly `2`-colorable: on the conflict graph of `G` and the
   partition (a union of two matchings), peeling vertices of conflict degree `≤ 1` reduces any
   finite subset `S` to a subset where both `G` and the partition induce fixed-point-free
   involutions with disjoint edges; every alternating orbit has even length and is closed under
   both involutions, yielding a proper `2`-coloring by induction on `|S|`.
2. For every `Δ ≥ 2` and partition into blocks of size `≤ 2Δ`, greedy `(2Δ - 1)`-degeneracy
   peeling reduces strong `2Δ`-colorability of `G` to coloring a nonempty `(2Δ)`-core `S ⊆ V`
   in which every vertex `u ∈ S` satisfies:
   - at least `2Δ` conflicts in `S` (hence `2Δ + 1 ≤ S.card`, automatically discharging `|V| ≤ 2Δ`),
   - block size in `S` strictly exceeding `Δ` (`Δ + 1 ≤ |B_S(u)|`, automatically discharging
     partitions into blocks of size `≤ Δ`), and
   - at least one `G`-neighbor inside `S` (`1 ≤ deg_S(u)`).

The remaining open frontier splits cleanly into `Δ = 2` (`H1`) and `Δ ≥ 3` (`H2`).
-/

namespace OMA.R_opg_strong_colorability_R3

open OMA.S_opg_strong_colorability SimpleGraph

private lemma conflict_color_of_peel {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → V) (r : ℕ)
    (S : Finset V) (v : V) (hv : v ∈ S)
    (hlt : (S.filter (fun w => G.Adj v w ∨ (part v = part w ∧ v ≠ w))).card < r)
    (hc : ∃ c : V → Fin r, ∀ a ∈ S.erase v, ∀ b ∈ S.erase v,
      (G.Adj a b ∨ (part a = part b ∧ a ≠ b)) → c a ≠ c b) :
    ∃ c : V → Fin r, ∀ a ∈ S, ∀ b ∈ S,
      (G.Adj a b ∨ (part a = part b ∧ a ≠ b)) → c a ≠ c b := by
  obtain ⟨c, hc⟩ := hc
  let nbrs := S.filter (fun w => G.Adj v w ∨ (part v = part w ∧ v ≠ w))
  let used : Finset (Fin r) := nbrs.image c
  have hused : used.card < Fintype.card (Fin r) := by
    calc
      used.card ≤ nbrs.card := Finset.card_image_le
      _ < r := hlt
      _ = Fintype.card (Fin r) := (Fintype.card_fin r).symm
  have hex : ∃ col : Fin r, col ∉ used := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin r)) ⊆ used := fun x _ => hall x
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨col, hcol⟩ := hex
  refine ⟨fun x => if x = v then col else c x, ?_⟩
  intro a ha b hb hbad
  have hne : a ≠ b := hbad.elim G.ne_of_adj And.right
  by_cases hav : a = v
  · subst hav
    have hbv : b ≠ a := hne.symm
    simp only [ite_true, if_neg hbv]
    intro hEq
    have hmem : b ∈ nbrs := Finset.mem_filter.mpr ⟨hb, hbad⟩
    exact hcol (Finset.mem_image.mpr ⟨b, hmem, hEq.symm⟩)
  · by_cases hbv : b = v
    · subst hbv
      simp only [if_neg hav, ite_true]
      intro hEq
      have hbad' : G.Adj b a ∨ (part b = part a ∧ b ≠ a) :=
        hbad.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)
      have hmem : a ∈ nbrs := Finset.mem_filter.mpr ⟨ha, hbad'⟩
      exact hcol (Finset.mem_image.mpr ⟨a, hmem, hEq⟩)
    · simp only [if_neg hav, if_neg hbv]
      exact hc a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hbad

private lemma two_coloring_union_matchings {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg1 : G.maxDegree ≤ 1)
    (part : V → V) (hpart : ∀ x, (Finset.univ.filter (fun v => part v = x)).card ≤ 2) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      ∃ c : V → Fin 2, ∀ a ∈ S, ∀ b ∈ S,
        (G.Adj a b ∨ (part a = part b ∧ a ≠ b)) → c a ≠ c b := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard
    by_cases hSempty : S = ∅
    · subst hSempty
      exact ⟨fun _ => 0, fun _ ha => absurd ha (Finset.notMem_empty _)⟩
    · by_cases hpeel : ∃ v ∈ S,
          (S.filter (fun w => G.Adj v w ∨ (part v = part w ∧ v ≠ w))).card < 2
      · obtain ⟨v, hvS, hlt⟩ := hpeel
        have hlt_card : (S.erase v).card < n := by
          have := Finset.card_erase_add_one hvS
          omega
        exact conflict_color_of_peel G part 2 S v hvS hlt (ih _ hlt_card (S.erase v) rfl)
      · push Not at hpeel
        have huniq_g : ∀ u ∈ S, ∃! w, w ∈ S ∧ G.Adj u w := by
          intro u hu
          have hcard2 := hpeel u hu
          have hsub_u : S.filter (fun w => G.Adj u w ∨ (part u = part w ∧ u ≠ w)) ⊆
              S.filter (fun w => G.Adj u w) ∪ S.filter (fun w => part u = part w ∧ u ≠ w) := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_union] at hw ⊢
            rcases hw.2 with h1 | h2
            · exact Or.inl ⟨hw.1, h1⟩
            · exact Or.inr ⟨hw.1, h2⟩
          have hp_le : (S.filter (fun w => part u = part w ∧ u ≠ w)).card ≤ 1 := by
            have hsubp : S.filter (fun w => part u = part w ∧ u ≠ w) ⊆
                (Finset.univ.filter (fun w => part w = part u)).erase u := by
              intro w hw
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hw ⊢
              exact ⟨hw.2.2.symm, hw.2.1.symm⟩
            have h1 := Finset.card_le_card hsubp
            have h2 := Finset.card_erase_add_one
              (show u ∈ Finset.univ.filter (fun w => part w = part u) by simp)
            have h3 := hpart (part u)
            omega
          have hg_le : (S.filter (fun w => G.Adj u w)).card ≤ 1 := by
            have hsubg : S.filter (fun w => G.Adj u w) ⊆ G.neighborFinset u := by
              intro w hw
              exact (G.mem_neighborFinset u w).mpr (Finset.mem_filter.mp hw).2
            have h1 := Finset.card_le_card hsubg
            rw [G.card_neighborFinset_eq_degree] at h1
            exact h1.trans ((G.degree_le_maxDegree u).trans hdeg1)
          have hunion := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
          have hge1 : 1 ≤ (S.filter (fun w => G.Adj u w)).card := by omega
          have heq1 : (S.filter (fun w => G.Adj u w)).card = 1 := by omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp heq1
          refine ⟨w, ?_, ?_⟩
          · have hmem : w ∈ S.filter (fun w => G.Adj u w) := by rw [hw]; simp
            exact Finset.mem_filter.mp hmem
          · intro y hy
            have hmem : y ∈ S.filter (fun w => G.Adj u w) := Finset.mem_filter.mpr hy
            rw [hw, Finset.mem_singleton] at hmem
            exact hmem
        have huniq_p : ∀ u ∈ S, ∃! w, w ∈ S ∧ part u = part w ∧ u ≠ w := by
          intro u hu
          have hcard2 := hpeel u hu
          have hsub_u : S.filter (fun w => G.Adj u w ∨ (part u = part w ∧ u ≠ w)) ⊆
              S.filter (fun w => G.Adj u w) ∪ S.filter (fun w => part u = part w ∧ u ≠ w) := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_union] at hw ⊢
            rcases hw.2 with h1 | h2
            · exact Or.inl ⟨hw.1, h1⟩
            · exact Or.inr ⟨hw.1, h2⟩
          have hp_le : (S.filter (fun w => part u = part w ∧ u ≠ w)).card ≤ 1 := by
            have hsubp : S.filter (fun w => part u = part w ∧ u ≠ w) ⊆
                (Finset.univ.filter (fun w => part w = part u)).erase u := by
              intro w hw
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hw ⊢
              exact ⟨hw.2.2.symm, hw.2.1.symm⟩
            have h1 := Finset.card_le_card hsubp
            have h2 := Finset.card_erase_add_one
              (show u ∈ Finset.univ.filter (fun w => part w = part u) by simp)
            have h3 := hpart (part u)
            omega
          have hg_le : (S.filter (fun w => G.Adj u w)).card ≤ 1 := by
            have hsubg : S.filter (fun w => G.Adj u w) ⊆ G.neighborFinset u := by
              intro w hw
              exact (G.mem_neighborFinset u w).mpr (Finset.mem_filter.mp hw).2
            have h1 := Finset.card_le_card hsubg
            rw [G.card_neighborFinset_eq_degree] at h1
            exact h1.trans ((G.degree_le_maxDegree u).trans hdeg1)
          have hunion := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
          have heq1 : (S.filter (fun w => part u = part w ∧ u ≠ w)).card = 1 := by omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp heq1
          refine ⟨w, ?_, ?_⟩
          · have hmem : w ∈ S.filter (fun w => part u = part w ∧ u ≠ w) := by rw [hw]; simp
            exact Finset.mem_filter.mp hmem
          · intro y hy
            have hmem : y ∈ S.filter (fun w => part u = part w ∧ u ≠ w) := Finset.mem_filter.mpr hy
            rw [hw, Finset.mem_singleton] at hmem
            exact hmem
        let f : V → V := fun u => if hu : u ∈ S then Classical.choose (huniq_g u hu) else u
        let g : V → V := fun u => if hu : u ∈ S then Classical.choose (huniq_p u hu) else u
        have hf_mem : ∀ u ∈ S, f u ∈ S := fun u hu => by
          simp only [f, dif_pos hu]
          exact (Classical.choose_spec (huniq_g u hu)).1.1
        have hf_adj : ∀ u ∈ S, G.Adj u (f u) := fun u hu => by
          simp only [f, dif_pos hu]
          exact (Classical.choose_spec (huniq_g u hu)).1.2
        have hf_eq : ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → w = f u := fun u hu w hw hadj => by
          simp only [f, dif_pos hu]
          exact (Classical.choose_spec (huniq_g u hu)).2 w ⟨hw, hadj⟩
        have hf_inv : ∀ u ∈ S, f (f u) = u := fun u hu =>
          (hf_eq (f u) (hf_mem u hu) u hu (hf_adj u hu).symm).symm
        have hf_ne : ∀ u ∈ S, f u ≠ u := fun u hu => (G.ne_of_adj (hf_adj u hu)).symm
        have hg_mem : ∀ u ∈ S, g u ∈ S := fun u hu => by
          simp only [g, dif_pos hu]
          exact (Classical.choose_spec (huniq_p u hu)).1.1
        have hg_part : ∀ u ∈ S, part u = part (g u) ∧ u ≠ g u := fun u hu => by
          simp only [g, dif_pos hu]
          exact (Classical.choose_spec (huniq_p u hu)).1.2
        have hg_eq : ∀ u ∈ S, ∀ w ∈ S, part u = part w → u ≠ w → w = g u :=
          fun u hu w hw hp hne => by
            simp only [g, dif_pos hu]
            exact (Classical.choose_spec (huniq_p u hu)).2 w ⟨hw, hp, hne⟩
        have hg_inv : ∀ u ∈ S, g (g u) = u := fun u hu =>
          (hg_eq (g u) (hg_mem u hu) u hu (hg_part u hu).1.symm (hg_part u hu).2.symm).symm
        have hg_ne : ∀ u ∈ S, g u ≠ u := fun u hu => (hg_part u hu).2.symm
        obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
        let seq : ℕ → V := Nat.rec x₀ (fun k x => if k % 2 = 0 then f x else g x)
        have hseq_mem : ∀ k, seq k ∈ S := by
          intro k
          induction k with
          | zero => exact hx₀
          | succ k ihk =>
            show (if k % 2 = 0 then f (seq k) else g (seq k)) ∈ S
            split_ifs
            · exact hf_mem _ ihk
            · exact hg_mem _ ihk
        have hseq_even : ∀ k, k % 2 = 0 → seq (k + 1) = f (seq k) := by
          intro k hk
          show (if k % 2 = 0 then f (seq k) else g (seq k)) = f (seq k)
          rw [if_pos hk]
        have hseq_odd : ∀ k, k % 2 = 1 → seq (k + 1) = g (seq k) := by
          intro k hk
          show (if k % 2 = 0 then f (seq k) else g (seq k)) = g (seq k)
          rw [if_neg (by omega)]
        have hex_rep : ∃ j : ℕ, ∃ i < j, seq i = seq j := by
          have hlt : Fintype.card S < Fintype.card (Fin (S.card + 1)) := by
            simp
          let phi : Fin (S.card + 1) → S := fun k => ⟨seq k.val, hseq_mem k.val⟩
          obtain ⟨a, b, hab, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt phi hlt
          have hval : seq a.val = seq b.val := congrArg Subtype.val hEq
          rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hltab | hltba
          · exact ⟨b.val, a.val, hltab, hval⟩
          · exact ⟨a.val, b.val, hltba, hval.symm⟩
        let m := @Nat.find (fun j => ∃ i < j, seq i = seq j) (Classical.decPred _) hex_rep
        have hm_spec : ∃ i < m, seq i = seq m :=
          @Nat.find_spec (fun j => ∃ i < j, seq i = seq j) (Classical.decPred _) hex_rep
        have hm_min : ∀ j < m, ∀ i < j, seq i ≠ seq j := by
          intro j hj i hij hEq
          exact @Nat.find_min (fun j => ∃ i < j, seq i = seq j) (Classical.decPred _) hex_rep
            j hj ⟨i, hij, hEq⟩
        obtain ⟨i₀, hi₀m, hEq_i0m⟩ := hm_spec
        have hm_pos : 0 < m := by omega
        have hm_even : m % 2 = 0 ∧ i₀ = 0 := by
          by_cases hmev : m % 2 = 0
          · refine ⟨hmev, ?_⟩
            by_contra hi₀_pos
            have hm1_odd : (m - 1) % 2 = 1 := by omega
            have hseqm : seq m = g (seq (m - 1)) := by
              have h1 := hseq_odd (m - 1) hm1_odd
              rwa [Nat.sub_add_cancel hm_pos] at h1
            by_cases hi₀ev : i₀ % 2 = 0
            · have hi1_odd : (i₀ - 1) % 2 = 1 := by omega
              have hseqi : seq i₀ = g (seq (i₀ - 1)) := by
                have h1 := hseq_odd (i₀ - 1) hi1_odd
                rwa [Nat.sub_add_cancel (by omega : 1 ≤ i₀)] at h1
              have hge : g (seq (i₀ - 1)) = g (seq (m - 1)) := hseqi.symm.trans (hEq_i0m.trans hseqm)
              have hEq_prev : seq (i₀ - 1) = seq (m - 1) := by
                have := congrArg g hge
                rwa [hg_inv _ (hseq_mem _), hg_inv _ (hseq_mem _)] at this
              exact hm_min (m - 1) (by omega) (i₀ - 1) (by omega) hEq_prev
            · have hi₀_odd : i₀ % 2 = 1 := by omega
              have hnext : seq (i₀ + 1) = g (seq i₀) := hseq_odd i₀ hi₀_odd
              have hEq_next : seq (i₀ + 1) = seq (m - 1) := by
                rw [hnext, hEq_i0m, hseqm, hg_inv _ (hseq_mem _)]
              by_cases h1 : i₀ + 1 = m
              · have : seq i₀ = g (seq i₀) := by rw [← hnext, h1, hEq_i0m]
                exact hg_ne _ (hseq_mem i₀) this.symm
              · exact hm_min (m - 1) (by omega) (i₀ + 1) (by omega) hEq_next
          · exfalso
            have hm1_ev : (m - 1) % 2 = 0 := by omega
            have hseqm : seq m = f (seq (m - 1)) := by
              have h1 := hseq_even (m - 1) hm1_ev
              rwa [Nat.sub_add_cancel hm_pos] at h1
            by_cases hi₀ev : i₀ % 2 = 0
            · have hnext : seq (i₀ + 1) = f (seq i₀) := hseq_even i₀ hi₀ev
              have hEq_next : seq (i₀ + 1) = seq (m - 1) := by
                rw [hnext, hEq_i0m, hseqm, hf_inv _ (hseq_mem _)]
              by_cases h1 : i₀ + 1 = m
              · have : seq i₀ = f (seq i₀) := by rw [← hnext, h1, hEq_i0m]
                exact hf_ne _ (hseq_mem i₀) this.symm
              · exact hm_min (m - 1) (by omega) (i₀ + 1) (by omega) hEq_next
            · have hi1_ev : (i₀ - 1) % 2 = 0 := by omega
              have hseqi : seq i₀ = f (seq (i₀ - 1)) := by
                have h1 := hseq_even (i₀ - 1) hi1_ev
                rwa [Nat.sub_add_cancel (by omega : 1 ≤ i₀)] at h1
              have hfe : f (seq (i₀ - 1)) = f (seq (m - 1)) := hseqi.symm.trans (hEq_i0m.trans hseqm)
              have hEq_prev : seq (i₀ - 1) = seq (m - 1) := by
                have := congrArg f hfe
                rwa [hf_inv _ (hseq_mem _), hf_inv _ (hseq_mem _)] at this
              exact hm_min (m - 1) (by omega) (i₀ - 1) (by omega) hEq_prev
        have hseqm0 : seq m = seq 0 := hm_even.2 ▸ hEq_i0m.symm
        let C : Finset V := (Finset.range m).image seq
        have hCsub : C ⊆ S := by
          intro x hx
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
          exact hseq_mem k
        have hCne : C.Nonempty := ⟨seq 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, rfl⟩⟩
        have hCclosed_f : ∀ x ∈ C, f x ∈ C := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_range] at hk
          by_cases hkev : k % 2 = 0
          · rw [← hseq_even k hkev]
            exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
          · have hk1 : (k - 1) % 2 = 0 := by omega
            have h1 : seq k = f (seq (k - 1)) := by
              have := hseq_even (k - 1) hk1
              rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
            rw [h1, hf_inv _ (hseq_mem _)]
            exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
        have hCclosed_g : ∀ x ∈ C, g x ∈ C := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_range] at hk
          by_cases hkev : k % 2 = 0
          · by_cases hk0 : k = 0
            · subst hk0
              have hm1 : (m - 1) % 2 = 1 := by omega
              have h1 : seq m = g (seq (m - 1)) := by
                have := hseq_odd (m - 1) hm1
                rwa [Nat.sub_add_cancel hm_pos] at this
              rw [← hseqm0, h1, hg_inv _ (hseq_mem _)]
              exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
            · have hk1 : (k - 1) % 2 = 1 := by omega
              have h1 : seq k = g (seq (k - 1)) := by
                have := hseq_odd (k - 1) hk1
                rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
              rw [h1, hg_inv _ (hseq_mem _)]
              exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
          · have hk_odd : k % 2 = 1 := by omega
            rw [← hseq_odd k hk_odd]
            by_cases hkm : k + 1 = m
            · rw [hkm, hseqm0]
              exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, rfl⟩
            · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
        have hlt_rest : (S \ C).card < n := by
          have h1 : (S \ C).card + C.card = S.card := Finset.card_sdiff_add_card_eq_card hCsub
          have h2 : 0 < C.card := Finset.card_pos.mpr hCne
          omega
        obtain ⟨cRest, hcRest⟩ := ih _ hlt_rest (S \ C) rfl
        have hseq_inj : ∀ a < m, ∀ b < m, seq a = seq b → a = b := by
          intro a ha b hb hEq
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact absurd hEq (hm_min b hb a hlt)
          · rfl
          · exact absurd hEq.symm (hm_min a ha b hgt)
        let idx : ∀ x, x ∈ C → ℕ := fun x hx =>
          Classical.choose (Finset.mem_image.mp hx)
        have hidx_lt : ∀ x (hx : x ∈ C), idx x hx < m := fun x hx =>
          Finset.mem_range.mp (Classical.choose_spec (Finset.mem_image.mp hx)).1
        have hidx_eq : ∀ x (hx : x ∈ C), seq (idx x hx) = x := fun x hx =>
          (Classical.choose_spec (Finset.mem_image.mp hx)).2
        let col : V → Fin 2 := fun x =>
          if hx : x ∈ C then ⟨(idx x hx) % 2, Nat.mod_lt _ (by omega)⟩ else cRest x
        refine ⟨col, ?_⟩
        intro a ha b hb hbad
        by_cases haC : a ∈ C
        · have hbC : b ∈ C := by
            rcases hbad with hadj | ⟨hp, hne⟩
            · rw [hf_eq a ha b hb hadj]; exact hCclosed_f a haC
            · rw [hg_eq a ha b hb hp hne]; exact hCclosed_g a haC
          simp only [col, dif_pos haC, dif_pos hbC]
          intro hEq
          have hmod : idx a haC % 2 = idx b hbC % 2 := congrArg Fin.val hEq
          let ka := idx a haC
          let kb := idx b hbC
          have hka : ka < m := hidx_lt a haC
          have hkb : kb < m := hidx_lt b hbC
          have hseqa : seq ka = a := hidx_eq a haC
          have hseqb : seq kb = b := hidx_eq b hbC
          rcases hbad with hadj | ⟨hp, hne⟩
          · have hbf : b = f a := hf_eq a ha b hb hadj
            by_cases hka_ev : ka % 2 = 0
            · have hseq_next : seq (ka + 1) = seq kb := by
                rw [hseq_even ka hka_ev, hseqa, ← hbf, hseqb]
              have : ka + 1 = kb := hseq_inj (ka + 1) (by omega) kb hkb hseq_next
              omega
            · have hka1 : (ka - 1) % 2 = 0 := by omega
              have h1 : seq ka = f (seq (ka - 1)) := by
                have := hseq_even (ka - 1) hka1
                rwa [Nat.sub_add_cancel (by omega : 1 ≤ ka)] at this
              have hseq_prev : seq (ka - 1) = seq kb := by
                rw [← hf_inv _ (hseq_mem (ka - 1)), ← h1, hseqa, ← hbf, hseqb]
              have : ka - 1 = kb := hseq_inj (ka - 1) (by omega) kb hkb hseq_prev
              omega
          · have hbg : b = g a := hg_eq a ha b hb hp hne
            by_cases hka_ev : ka % 2 = 0
            · by_cases hka0 : ka = 0
              · have hm1 : (m - 1) % 2 = 1 := by omega
                have h1 : seq m = g (seq (m - 1)) := by
                  have := hseq_odd (m - 1) hm1
                  rwa [Nat.sub_add_cancel hm_pos] at this
                have hseq_prev : seq (m - 1) = seq kb := by
                  rw [← hg_inv _ (hseq_mem (m - 1)), ← h1, hseqm0, ← hka0, hseqa, ← hbg, hseqb]
                have : m - 1 = kb := hseq_inj (m - 1) (by omega) kb hkb hseq_prev
                omega
              · have hka1 : (ka - 1) % 2 = 1 := by omega
                have h1 : seq ka = g (seq (ka - 1)) := by
                  have := hseq_odd (ka - 1) hka1
                  rwa [Nat.sub_add_cancel (by omega : 1 ≤ ka)] at this
                have hseq_prev : seq (ka - 1) = seq kb := by
                  rw [← hg_inv _ (hseq_mem (ka - 1)), ← h1, hseqa, ← hbg, hseqb]
                have : ka - 1 = kb := hseq_inj (ka - 1) (by omega) kb hkb hseq_prev
                omega
            · have hka_odd : ka % 2 = 1 := by omega
              by_cases hkam : ka + 1 = m
              · have hseq_next : seq 0 = seq kb := by
                  rw [← hseqm0, ← hkam, hseq_odd ka hka_odd, hseqa, ← hbg, hseqb]
                have : 0 = kb := hseq_inj 0 hm_pos kb hkb hseq_next
                omega
              · have hseq_next : seq (ka + 1) = seq kb := by
                  rw [hseq_odd ka hka_odd, hseqa, ← hbg, hseqb]
                have : ka + 1 = kb := hseq_inj (ka + 1) (by omega) kb hkb hseq_next
                omega
        · have hbC : b ∉ C := by
            intro hbC
            apply haC
            rcases hbad with hadj | ⟨hp, hne⟩
            · rw [hf_eq b hb a ha hadj.symm]; exact hCclosed_f b hbC
            · rw [hg_eq b hb a ha hp.symm hne.symm]; exact hCclosed_g b hbC
          simp only [col, dif_neg haC, dif_neg hbC]
          exact hcRest a (Finset.mem_sdiff.mpr ⟨ha, haC⟩) b (Finset.mem_sdiff.mpr ⟨hb, hbC⟩) hbad

private lemma reduce_to_core {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → V) (Δ : ℕ)
    (hΔ : G.maxDegree = Δ) (hΔpos : 1 ≤ Δ)
    (hpart : ∀ x, (Finset.univ.filter (fun v => part v = x)).card ≤ 2 * Δ)
    (hcore : ∀ S : Finset V, 2 * Δ + 1 ≤ S.card →
      (∀ u ∈ S, 2 * Δ ≤ (S.filter (fun w => G.Adj u w ∨ (part u = part w ∧ u ≠ w))).card) →
      (∀ u ∈ S, Δ + 1 ≤ (S.filter (fun w => part w = part u)).card) →
      (∀ u ∈ S, 1 ≤ (S.filter (fun w => G.Adj u w)).card) →
      ∃ c : V → Fin (2 * Δ), ∀ a ∈ S, ∀ b ∈ S,
        (G.Adj a b ∨ (part a = part b ∧ a ≠ b)) → c a ≠ c b) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      ∃ c : V → Fin (2 * Δ), ∀ a ∈ S, ∀ b ∈ S,
        (G.Adj a b ∨ (part a = part b ∧ a ≠ b)) → c a ≠ c b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard
    by_cases hSempty : S = ∅
    · subst hSempty
      exact ⟨fun _ => ⟨0, by omega⟩, fun _ ha => absurd ha (Finset.notMem_empty _)⟩
    · by_cases hpeel : ∃ v ∈ S,
          (S.filter (fun w => G.Adj v w ∨ (part v = part w ∧ v ≠ w))).card < 2 * Δ
      · obtain ⟨v, hvS, hlt⟩ := hpeel
        have hlt_card : (S.erase v).card < n := by
          have := Finset.card_erase_add_one hvS
          omega
        exact conflict_color_of_peel G part (2 * Δ) S v hvS hlt (ih _ hlt_card (S.erase v) rfl)
      · push Not at hpeel
        obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
        have hScard_ge : 2 * Δ + 1 ≤ S.card := by
          have hsub : S.filter (fun w => G.Adj u₀ w ∨ (part u₀ = part w ∧ u₀ ≠ w)) ⊆ S.erase u₀ := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
            exact ⟨(hw.2.elim G.ne_of_adj And.right).symm, hw.1⟩
          have h1 := (hpeel u₀ hu₀).trans (Finset.card_le_card hsub)
          have h2 := Finset.card_erase_add_one hu₀
          omega
        have hblock_ge : ∀ u ∈ S, Δ + 1 ≤ (S.filter (fun w => part w = part u)).card := by
          intro u hu
          have hsub : S.filter (fun w => G.Adj u w ∨ (part u = part w ∧ u ≠ w)) ⊆
              S.filter (fun w => G.Adj u w) ∪ (S.filter (fun w => part w = part u)).erase u := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase] at hw ⊢
            rcases hw.2 with h1 | ⟨hp, hne⟩
            · exact Or.inl ⟨hw.1, h1⟩
            · exact Or.inr ⟨hne.symm, hw.1, hp.symm⟩
          have hg_le : (S.filter (fun w => G.Adj u w)).card ≤ Δ := by
            have hsubg : S.filter (fun w => G.Adj u w) ⊆ G.neighborFinset u := by
              intro w hw
              exact (G.mem_neighborFinset u w).mpr (Finset.mem_filter.mp hw).2
            have h1 := Finset.card_le_card hsubg
            rw [G.card_neighborFinset_eq_degree] at h1
            exact h1.trans (hΔ ▸ G.degree_le_maxDegree u)
          have hu_in_b : u ∈ S.filter (fun w => part w = part u) :=
            Finset.mem_filter.mpr ⟨hu, rfl⟩
          have herase := Finset.card_erase_add_one hu_in_b
          have hunion := (hpeel u hu).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
          omega
        have hdeg_ge : ∀ u ∈ S, 1 ≤ (S.filter (fun w => G.Adj u w)).card := by
          intro u hu
          have hsub : S.filter (fun w => G.Adj u w ∨ (part u = part w ∧ u ≠ w)) ⊆
              S.filter (fun w => G.Adj u w) ∪ (S.filter (fun w => part w = part u)).erase u := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase] at hw ⊢
            rcases hw.2 with h1 | ⟨hp, hne⟩
            · exact Or.inl ⟨hw.1, h1⟩
            · exact Or.inr ⟨hne.symm, hw.1, hp.symm⟩
          have hb_le : (S.filter (fun w => part w = part u)).card ≤ 2 * Δ := by
            have hsubb : S.filter (fun w => part w = part u) ⊆
                Finset.univ.filter (fun w => part w = part u) :=
              Finset.filter_subset_filter _ (Finset.subset_univ S)
            exact (Finset.card_le_card hsubb).trans (hpart (part u))
          have hu_in_b : u ∈ S.filter (fun w => part w = part u) :=
            Finset.mem_filter.mpr ⟨hu, rfl⟩
          have herase := Finset.card_erase_add_one hu_in_b
          have hunion := (hpeel u hu).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
          omega
        exact hcore S hScard_ge hpeel hblock_ge hdeg_ge

/-- The `Δ = 2` core case (strong `4`-colorability on a nonempty `4`-core `S` where every vertex
has block size `3` or `4` inside `S`, at least one `G`-neighbor inside `S`, and `|S| ≥ 5`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 2 →
    ∀ (part : V → V), (∀ x, (Finset.univ.filter (fun v => part v = x)).card ≤ 4) →
    ∀ (S : Finset V), 5 ≤ S.card →
      (∀ u ∈ S, 4 ≤ (S.filter (fun w => G.Adj u w ∨ (part u = part w ∧ u ≠ w))).card) →
      (∀ u ∈ S, 3 ≤ (S.filter (fun w => part w = part u)).card) →
      (∀ u ∈ S, 1 ≤ (S.filter (fun w => G.Adj u w)).card) →
      ∃ c : V → Fin 4, ∀ a ∈ S, ∀ b ∈ S,
        (G.Adj a b ∨ (part a = part b ∧ a ≠ b)) → c a ≠ c b

/-- The `Δ ≥ 3` core case (strong `2Δ`-colorability on a nonempty `2Δ`-core `S` where every vertex
has block size strictly exceeding `Δ` inside `S`, at least one `G`-neighbor inside `S`, and
`|S| ≥ 2Δ + 1`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree →
    ∀ (part : V → V), (∀ x, (Finset.univ.filter (fun v => part v = x)).card ≤ 2 * G.maxDegree) →
    ∀ (S : Finset V), 2 * G.maxDegree + 1 ≤ S.card →
      (∀ u ∈ S, 2 * G.maxDegree ≤
        (S.filter (fun w => G.Adj u w ∨ (part u = part w ∧ u ≠ w))).card) →
      (∀ u ∈ S, G.maxDegree + 1 ≤ (S.filter (fun w => part w = part u)).card) →
      (∀ u ∈ S, 1 ≤ (S.filter (fun w => G.Adj u w)).card) →
      ∃ c : V → Fin (2 * G.maxDegree), ∀ a ∈ S, ∀ b ∈ S,
        (G.Adj a b ∨ (part a = part b ∧ a ≠ b)) → c a ≠ c b

theorem main : H1 → H2 → type_of% @OMA.S_opg_strong_colorability.main := by
  intro h1 h2 V _ _ G _ hdeg part hpart
  rcases eq_or_lt_of_le hdeg with hdeg1 | hdeg2
  · rw [← hdeg1, mul_one] at hpart ⊢
    obtain ⟨c, hc⟩ := two_coloring_union_matchings G (le_of_eq hdeg1.symm) part hpart
      (Finset.univ : Finset V).card Finset.univ rfl
    exact ⟨c, fun u v huv => hc u (Finset.mem_univ _) v (Finset.mem_univ _) (Or.inl huv),
      fun u v hp hne => hc u (Finset.mem_univ _) v (Finset.mem_univ _) (Or.inr ⟨hp, hne⟩)⟩
  · have hcore : ∀ S : Finset V, 2 * G.maxDegree + 1 ≤ S.card →
        (∀ u ∈ S, 2 * G.maxDegree ≤
          (S.filter (fun w => G.Adj u w ∨ (part u = part w ∧ u ≠ w))).card) →
        (∀ u ∈ S, G.maxDegree + 1 ≤ (S.filter (fun w => part w = part u)).card) →
        (∀ u ∈ S, 1 ≤ (S.filter (fun w => G.Adj u w)).card) →
        ∃ c : V → Fin (2 * G.maxDegree), ∀ a ∈ S, ∀ b ∈ S,
          (G.Adj a b ∨ (part a = part b ∧ a ≠ b)) → c a ≠ c b := by
      rcases eq_or_lt_of_le (show 2 ≤ G.maxDegree by omega) with hdeg2eq | hdeg3
      · intro S hSc hmin hbl hdg
        have hEq4 : 2 * G.maxDegree = 4 := by omega
        have hpart4 : ∀ x, (Finset.univ.filter (fun v => part v = x)).card ≤ 4 := by
          intro x; simpa [hEq4] using hpart x
        obtain ⟨c, hc⟩ := h1 V G hdeg2eq.symm part hpart4 S (by omega)
          (fun u hu => by simpa [hEq4] using hmin u hu)
          (fun u hu => by have := hbl u hu; omega) hdg
        refine ⟨fun v => ⟨(c v).val, by omega⟩, fun a ha b hb hbad hEq => ?_⟩
        exact hc a ha b hb hbad (Fin.ext (congrArg (Fin.val : Fin (2 * G.maxDegree) → ℕ) hEq))
      · exact h2 V G hdeg3 part hpart
    obtain ⟨c, hc⟩ := reduce_to_core G part G.maxDegree rfl hdeg hpart hcore
      (Finset.univ : Finset V).card Finset.univ rfl
    exact ⟨c, fun u v huv => hc u (Finset.mem_univ _) v (Finset.mem_univ _) (Or.inl huv),
      fun u v hp hne => hc u (Finset.mem_univ _) v (Finset.mem_univ _) (Or.inr ⟨hp, hne⟩)⟩

end OMA.R_opg_strong_colorability_R3
