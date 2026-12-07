import OMAStatements.S_erdos_112
import Mathlib

open Finset

namespace E112

def Indep {V : Type} (G : Digraph V) (T : Finset V) : Prop := ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ G.Adj u v

def Q (n m N : ℕ) : Prop :=
  ∀ (V : Type) (G : Digraph V) (S : Finset V), N ≤ S.card →
    (∃ T ⊆ S, T.card = n ∧ Indep G T) ∨ (∃ l : List V, l.length = m ∧ l.Nodup ∧ l.Pairwise G.Adj ∧ ∀ x ∈ l, x ∈ S)

lemma Q_step {n m N : ℕ} (h : Q n m N) : Q n (m + 1) (2 * (n - 1) * (N - 1) + n) := by
  classical
  intro V G S hS
  obtain ⟨I, hI, hmax⟩ := (S.powerset.filter (Indep G)).exists_max_image card ⟨∅, by simp [Indep]⟩
  obtain ⟨hIS, hIind⟩ := (mem_filter.1 hI).imp mem_powerset.1 id
  by_cases hIc : n ≤ I.card
  · obtain ⟨T, hTI, hTc⟩ := exists_subset_card_eq hIc
    exact Or.inl ⟨T, hTI.trans hIS, hTc, fun u hu v hv => hIind u (hTI hu) v (hTI hv)⟩
  have hcover w (hw : w ∈ S \ I) : ∃ v ∈ I, G.Adj v w ∨ G.Adj w v := by
    obtain ⟨hwS, hwI⟩ := mem_sdiff.1 hw
    by_contra hcon
    have hind : Indep G (insert w I) := fun a ha b hb hab => by
      rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact fun h => hcon ⟨b, hb', Or.inr h⟩
      · rw [hb']; exact fun h => hcon ⟨a, ha', Or.inl h⟩
      · exact hIind a ha' b hb' hab
    have hle := hmax _ (mem_filter.2 ⟨mem_powerset.2 (insert_subset hwS hIS), hind⟩)
    rw [card_insert_of_notMem hwI] at hle; omega
  by_cases hbig : ∃ v ∈ I, N ≤ ((S \ I).filter (G.Adj v ·)).card ∨ N ≤ ((S \ I).filter (G.Adj · v)).card
  · obtain ⟨v, hvI, hv | hv⟩ := hbig
    · rcases h V G _ hv with ⟨T, hTS, hTc, hTI⟩ | ⟨l, hl, hnd, hp, hmem⟩
      · exact Or.inl ⟨T, hTS.trans ((filter_subset _ _).trans sdiff_subset), hTc, hTI⟩
      · refine Or.inr ⟨v :: l, by simp [hl], List.nodup_cons.2 ⟨fun hvl => (mem_sdiff.1 (mem_filter.1 (hmem v hvl)).1).2 hvI, hnd⟩,
          List.pairwise_cons.2 ⟨fun a ha => (mem_filter.1 (hmem a ha)).2, hp⟩,
          fun x hx => (List.mem_cons.1 hx).elim (· ▸ hIS hvI) fun hx => (mem_sdiff.1 (mem_filter.1 (hmem x hx)).1).1⟩
    · rcases h V G _ hv with ⟨T, hTS, hTc, hTI⟩ | ⟨l, hl, hnd, hp, hmem⟩
      · exact Or.inl ⟨T, hTS.trans ((filter_subset _ _).trans sdiff_subset), hTc, hTI⟩
      · refine Or.inr ⟨l ++ [v], by simp [hl],
          List.nodup_append.2 ⟨hnd, List.nodup_singleton v, fun a ha b hb e => (mem_sdiff.1 (mem_filter.1 (hmem a ha)).1).2 (e ▸ List.mem_singleton.1 hb ▸ hvI)⟩,
          List.pairwise_append.2 ⟨hp, List.pairwise_singleton _ _, fun a ha b hb => List.mem_singleton.1 hb ▸ (mem_filter.1 (hmem a ha)).2⟩,
          fun x hx => (List.mem_append.1 hx).elim (fun hx => (mem_sdiff.1 (mem_filter.1 (hmem x hx)).1).1) fun hx => List.mem_singleton.1 hx ▸ hIS hvI⟩
  · have h1 : S \ I ⊆ I.biUnion fun v => (S \ I).filter (G.Adj v ·) ∪ (S \ I).filter (G.Adj · v) := fun w hw =>
      let ⟨v, hvI, hadj⟩ := hcover w hw; mem_biUnion.2 ⟨v, hvI, mem_union.2 (hadj.imp (fun h => mem_filter.2 ⟨hw, h⟩) fun h => mem_filter.2 ⟨hw, h⟩)⟩
    have h2 : (S \ I).card ≤ I.card * (2 * (N - 1)) := (card_le_card h1).trans <| card_biUnion_le.trans <|
      (sum_le_sum (g := fun _ => 2 * (N - 1)) fun v hv => (card_union_le _ _).trans (by
        have : ¬ N ≤ ((S \ I).filter (G.Adj v ·)).card := fun hh => hbig ⟨v, hv, Or.inl hh⟩
        have : ¬ N ≤ ((S \ I).filter (G.Adj · v)).card := fun hh => hbig ⟨v, hv, Or.inr hh⟩
        omega)).trans_eq (by simp)
    have := le_card_sdiff I S; have := Nat.mul_le_mul_right (2 * (N - 1)) (show I.card ≤ n - 1 by omega)
    have : 2 * (n - 1) * (N - 1) = (n - 1) * (2 * (N - 1)) := by ring
    omega

lemma Q_three (n : ℕ) : Q n 3 (n ^ 2) := by
  classical
  induction n with
  | zero => exact fun _ _ _ _ => Or.inl ⟨∅, empty_subset _, rfl, by simp [Indep]⟩
  | succ n ih =>
    intro V G S hS
    obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le (by positivity) hS)
    set A := S.filter fun a => a ≠ v ∧ G.Adj v a
    set B := S.filter fun b => b ≠ v ∧ G.Adj b v
    by_cases h1 : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hadj⟩ := h1; simp only [A, mem_filter] at ha hb
      exact Or.inr ⟨[v, a, b], rfl, by simp [ha.2.1.symm, hb.2.1.symm, hab], by simp [ha.2.2, hb.2.2, hadj], by simp [hv, ha.1, hb.1]⟩
    by_cases h2 : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hadj⟩ := h2; simp only [B, mem_filter] at ha hb
      exact Or.inr ⟨[a, b, v], rfl, by simp [ha.2.1, hb.2.1, hab], by simp [ha.2.2, hb.2.2, hadj], by simp [hv, ha.1, hb.1]⟩
    by_cases hAc : n + 1 ≤ A.card
    · obtain ⟨T, hTA, hTc⟩ := exists_subset_card_eq hAc
      exact Or.inl ⟨T, hTA.trans (filter_subset _ _), hTc, fun a ha b hb hab hadj => h1 ⟨a, hTA ha, b, hTA hb, hab, hadj⟩⟩
    by_cases hBc : n + 1 ≤ B.card
    · obtain ⟨T, hTB, hTc⟩ := exists_subset_card_eq hBc
      exact Or.inl ⟨T, hTB.trans (filter_subset _ _), hTc, fun a ha b hb hab hadj => h2 ⟨a, hTB ha, b, hTB hb, hab, hadj⟩⟩
    set R := S \ insert v (A ∪ B)
    have hcard : n ^ 2 ≤ R.card := by
      have := card_insert_le v (A ∪ B); have := card_union_le A B; have := le_card_sdiff (insert v (A ∪ B)) S
      have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      dsimp [R]; omega
    rcases ih V G R hcard with ⟨T, hTR, hTc, hTI⟩ | ⟨l, hl, hnd, hp, hmem⟩
    · have hvT : v ∉ T := fun h => by have := hTR h; simp [R] at this
      refine Or.inl ⟨insert v T, insert_subset hv (hTR.trans sdiff_subset), by rw [card_insert_of_notMem hvT, hTc], fun u hu w hw huw => ?_⟩
      have key x (hx : x ∈ T) : ¬ G.Adj v x ∧ ¬ G.Adj x v := by
        have hxR := hTR hx; simp only [R, A, B, mem_sdiff, mem_insert, mem_union, mem_filter, not_or, not_and] at hxR
        exact ⟨hxR.2.2.1 hxR.1 hxR.2.1, hxR.2.2.2 hxR.1 hxR.2.1⟩
      rcases mem_insert.1 hu with hu' | hu' <;> rcases mem_insert.1 hw with hw' | hw'
      · exact absurd (hu'.trans hw'.symm) huw
      · rw [hu']; exact (key w hw').1
      · rw [hw']; exact (key u hu').2
      · exact hTI u hu' w hw' huw
    · exact Or.inr ⟨l, hl, hnd, hp, fun x hx => sdiff_subset (hmem x hx)⟩

lemma Q_forces {n m N : ℕ} (h : Q n m N) : OMA.S_erdos_112.Forces n m N := fun G =>
  (h (Fin N) G univ (by simp)).imp (fun ⟨T, _, hT, hI⟩ => ⟨T, hT, hI⟩) fun ⟨l, hl, hnd, hp, _⟩ => by
    subst hl; exact ⟨⟨l.get, List.nodup_iff_injective_get.1 hnd⟩, fun i j hij => List.pairwise_iff_get.1 hp i j hij⟩

def B (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 * (n - 1) * (B n j - 1) + n

lemma Q_B (n j : ℕ) : Q n (j + 1) (B n j) := by
  induction j with
  | zero => exact fun _ _ _ hS => let ⟨x, hx⟩ := card_pos.1 hS; Or.inr ⟨[x], rfl, List.nodup_singleton x, List.pairwise_singleton _ _, by simpa using hx⟩
  | succ j ih => exact Q_step ih

lemma B_closed (t j : ℕ) : (2 * t + 1) * B (t + 2) j = 2 ^ j * (t + 1) ^ (j + 1) + t := by
  induction j with
  | zero => simp [B]; ring
  | succ j ih =>
    have hpos : 1 ≤ B (t + 2) j := by cases j <;> simp [B]; omega
    have hih : (2 * (t : ℤ) + 1) * B (t + 2) j = 2 ^ j * (t + 1) ^ (j + 1) + t := by exact_mod_cast ih
    have hsub : ((t + 2 - 1 : ℕ) : ℤ) = t + 1 := by omega
    simp only [B]; zify [hpos]; rw [hsub]; linear_combination 2 * ((t : ℤ) + 1) * hih

end E112

open E112 in
theorem OMA.solution : type_of% @OMA.S_erdos_112.main :=
  ⟨fun n m _ hm => by
     obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
     exact Nat.sInf_mem (s := {K : ℕ | OMA.S_erdos_112.Forces n (j + 1) K}) ⟨B n j, Q_forces (Q_B n j)⟩,
   fun n m hn hm => by
     obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
     obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
     have hk := Nat.mul_le_mul_left (2 * t + 1) (Nat.sInf_le (s := {K : ℕ | OMA.S_erdos_112.Forces (t + 2) (j + 1) K}) (Q_forces (Q_B (t + 2) j)))
     rw [B_closed t j] at hk
     rw [show 2 * (t + 2) - 3 = 2 * t + 1 by omega, show j + 1 - 1 = j by omega, show t + 2 - 1 = t + 1 by omega]
     exact hk.trans (by omega),
   fun n _ => Nat.sInf_le (s := {K : ℕ | OMA.S_erdos_112.Forces n 3 K}) (Q_forces (Q_three n))⟩
