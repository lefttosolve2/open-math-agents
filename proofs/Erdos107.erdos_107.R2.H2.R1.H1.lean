import OMAReductions.R_Erdos107_erdos_107_R2_H2_R1

/-!
# Erdos-Szekeres cups-and-caps theorem (Erdos107.erdos_107.R2.H2.R1.H1)

Proof of hypothesis H1 of reduction Erdos107.erdos_107.R2.H2.R1 via double induction on `r + s`.
Credit: @jguo0513-gif
-/

namespace OMA.Proof_Erdos107_R2_H2_R1_H1

open Finset
open scoped Classical

private def orient (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - q.2) - (q.2 - p.2) * (r.1 - q.1)

private def IsCup {α : Type*} [LinearOrder α] (P : α → ℝ × ℝ) (C : Finset α) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k → 0 < orient (P i) (P j) (P k)

private def IsCap {α : Type*} [LinearOrder α] (P : α → ℝ × ℝ) (D : Finset α) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k → orient (P i) (P j) (P k) < 0

private lemma orient_cup_abd {p q r s : ℝ × ℝ}
    (hpq : p.1 < q.1) (hqr : q.1 < r.1) (hrs : r.1 < s.1)
    (h1 : 0 < orient p q r) (h2 : 0 < orient q r s) :
    0 < orient p q s := by
  unfold orient at *
  have hdx1 : 0 < q.1 - p.1 := sub_pos.mpr hpq
  have hdx2 : 0 < r.1 - q.1 := sub_pos.mpr hqr
  have hdx3 : 0 < s.1 - r.1 := sub_pos.mpr hrs
  have hprod :
      (r.1 - q.1) * ((q.1 - p.1) * (s.2 - q.2) - (q.2 - p.2) * (s.1 - q.1)) =
        ((r.1 - q.1) + (s.1 - r.1)) * ((q.1 - p.1) * (r.2 - q.2) - (q.2 - p.2) * (r.1 - q.1)) +
        (q.1 - p.1) * ((r.1 - q.1) * (s.2 - r.2) - (r.2 - q.2) * (s.1 - r.1)) := by ring
  nlinarith

private lemma orient_cup_acd {p q r s : ℝ × ℝ}
    (hpq : p.1 < q.1) (hqr : q.1 < r.1) (hrs : r.1 < s.1)
    (h1 : 0 < orient p q r) (h2 : 0 < orient q r s) :
    0 < orient p r s := by
  unfold orient at *
  have hdx1 : 0 < q.1 - p.1 := sub_pos.mpr hpq
  have hdx2 : 0 < r.1 - q.1 := sub_pos.mpr hqr
  have hdx3 : 0 < s.1 - r.1 := sub_pos.mpr hrs
  have hprod :
      (r.1 - q.1) * ((r.1 - p.1) * (s.2 - r.2) - (r.2 - p.2) * (s.1 - r.1)) =
        (s.1 - r.1) * ((q.1 - p.1) * (r.2 - q.2) - (q.2 - p.2) * (r.1 - q.1)) +
        ((q.1 - p.1) + (r.1 - q.1)) * ((r.1 - q.1) * (s.2 - r.2) - (r.2 - q.2) * (s.1 - r.1)) := by
    ring
  nlinarith

private lemma orient_cap_abd {p q r s : ℝ × ℝ}
    (hpq : p.1 < q.1) (hqr : q.1 < r.1) (hrs : r.1 < s.1)
    (h1 : orient p q r < 0) (h2 : orient q r s < 0) :
    orient p q s < 0 := by
  unfold orient at *
  have hdx1 : 0 < q.1 - p.1 := sub_pos.mpr hpq
  have hdx2 : 0 < r.1 - q.1 := sub_pos.mpr hqr
  have hdx3 : 0 < s.1 - r.1 := sub_pos.mpr hrs
  have hprod :
      (r.1 - q.1) * ((q.1 - p.1) * (s.2 - q.2) - (q.2 - p.2) * (s.1 - q.1)) =
        ((r.1 - q.1) + (s.1 - r.1)) * ((q.1 - p.1) * (r.2 - q.2) - (q.2 - p.2) * (r.1 - q.1)) +
        (q.1 - p.1) * ((r.1 - q.1) * (s.2 - r.2) - (r.2 - q.2) * (s.1 - r.1)) := by ring
  nlinarith

private lemma orient_cap_acd {p q r s : ℝ × ℝ}
    (hpq : p.1 < q.1) (hqr : q.1 < r.1) (hrs : r.1 < s.1)
    (h1 : orient p q r < 0) (h2 : orient q r s < 0) :
    orient p r s < 0 := by
  unfold orient at *
  have hdx1 : 0 < q.1 - p.1 := sub_pos.mpr hpq
  have hdx2 : 0 < r.1 - q.1 := sub_pos.mpr hqr
  have hdx3 : 0 < s.1 - r.1 := sub_pos.mpr hrs
  have hprod :
      (r.1 - q.1) * ((r.1 - p.1) * (s.2 - r.2) - (r.2 - p.2) * (s.1 - r.1)) =
        (s.1 - r.1) * ((q.1 - p.1) * (r.2 - q.2) - (q.2 - p.2) * (r.1 - q.1)) +
        ((q.1 - p.1) + (r.1 - q.1)) * ((r.1 - q.1) * (s.2 - r.2) - (r.2 - q.2) * (s.1 - r.1)) := by
    ring
  nlinarith

private lemma isCup_of_card_two {α : Type*} [LinearOrder α] (P : α → ℝ × ℝ)
    {C : Finset α} (hcard : C.card = 2) : IsCup P C := by
  intro i hi j hj k hk hij hjk
  have hsub : ({i, j, k} : Finset α) ⊆ C := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({i, j, k} : Finset α).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [ne_of_lt hjk]
    · simp [ne_of_lt hij, ne_of_lt (lt_trans hij hjk)]
  have hle := card_le_card hsub
  omega

private lemma isCap_of_card_two {α : Type*} [LinearOrder α] (P : α → ℝ × ℝ)
    {D : Finset α} (hcard : D.card = 2) : IsCap P D := by
  intro i hi j hj k hk hij hjk
  have hsub : ({i, j, k} : Finset α) ⊆ D := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({i, j, k} : Finset α).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [ne_of_lt hjk]
    · simp [ne_of_lt hij, ne_of_lt (lt_trans hij hjk)]
  have hle := card_le_card hsub
  omega

private lemma isCup_insert_gt {α : Type*} [LinearOrder α]
    {P : α → ℝ × ℝ} (hmono : StrictMono (fun i => (P i).1))
    {C : Finset α} (hC : IsCup P C)
    {a b c : α} (ha : a ∈ C) (hb : b ∈ C) (hab : a < b) (hbc : b < c)
    (hb_max : ∀ x ∈ C, x ≤ b) (ha_max : ∀ x ∈ C, x < b → x ≤ a)
    (hstep : 0 < orient (P a) (P b) (P c)) :
    IsCup P (insert c C) := by
  have h_xbc : ∀ x ∈ C, x < b → 0 < orient (P x) (P b) (P c) := by
    intro x hx hxb
    have hxa : x ≤ a := ha_max x hx hxb
    rcases lt_or_eq_of_le hxa with hlt | rfl
    · exact orient_cup_acd (hmono hlt) (hmono hab) (hmono hbc) (hC x hx a ha b hb hlt hab) hstep
    · exact hstep
  intro i hi j hj k hk hij hjk
  rw [mem_insert] at hi hj hk
  rcases hk with rfl | hkC
  · rcases hi with rfl | hiC
    · exact absurd (lt_trans hij hjk) (lt_irrefl _)
    · rcases hj with rfl | hjC
      · exact absurd hjk (lt_irrefl _)
      · have hjb : j ≤ b := hb_max j hjC
        rcases lt_or_eq_of_le hjb with hlt | rfl
        · exact orient_cup_abd (hmono hij) (hmono hlt) (hmono hbc)
            (hC i hiC j hjC b hb hij hlt) (h_xbc j hjC hlt)
        · exact h_xbc i hiC hij
  · rcases hi with rfl | hiC
    · exact absurd (lt_trans hij hjk) (not_lt_of_ge (le_trans (hb_max k hkC) (le_of_lt hbc)))
    · rcases hj with rfl | hjC
      · exact absurd hjk (not_lt_of_ge (le_trans (hb_max k hkC) (le_of_lt hbc)))
      · exact hC i hiC j hjC k hkC hij hjk

private lemma isCap_insert_lt {α : Type*} [LinearOrder α]
    {P : α → ℝ × ℝ} (hmono : StrictMono (fun i => (P i).1))
    {D : Finset α} (hD : IsCap P D)
    {a b c : α} (hb : b ∈ D) (hc : c ∈ D) (hab : a < b) (hbc : b < c)
    (hb_min : ∀ x ∈ D, b ≤ x) (hc_min : ∀ x ∈ D, b < x → c ≤ x)
    (hstep : orient (P a) (P b) (P c) < 0) :
    IsCap P (insert a D) := by
  have h_abx : ∀ x ∈ D, b < x → orient (P a) (P b) (P x) < 0 := by
    intro x hx hbx
    have hcx : c ≤ x := hc_min x hx hbx
    rcases lt_or_eq_of_le hcx with hlt | rfl
    · exact orient_cap_abd (hmono hab) (hmono hbc) (hmono hlt) hstep (hD b hb c hc x hx hbc hlt)
    · exact hstep
  intro i hi j hj k hk hij hjk
  rw [mem_insert] at hi hj hk
  rcases hi with rfl | hiD
  · rcases hj with rfl | hjD
    · exact absurd hij (lt_irrefl _)
    · rcases hk with rfl | hkD
      · exact absurd (lt_trans hij hjk) (lt_irrefl _)
      · have hbj : b ≤ j := hb_min j hjD
        rcases lt_or_eq_of_le hbj with hlt | rfl
        · exact orient_cap_acd (hmono hab) (hmono hlt) (hmono hjk)
            (h_abx j hjD hlt) (hD b hb j hjD k hkD hlt hjk)
        · exact h_abx k hkD hjk
  · rcases hj with rfl | hjD
    · exact absurd hij (not_lt_of_ge (le_trans (le_of_lt hab) (hb_min i hiD)))
    · rcases hk with rfl | hkD
      · exact absurd (lt_trans hij hjk) (not_lt_of_ge (le_trans (le_of_lt hab) (hb_min i hiD)))
      · exact hD i hiD j hjD k hkD hij hjk

private lemma erdos_szekeres_cups_caps {α : Type*} [LinearOrder α]
    (P : α → ℝ × ℝ) (hmono : StrictMono (fun i => (P i).1))
    (hgp : ∀ i j k : α, i < j → j < k → orient (P i) (P j) (P k) ≠ 0) :
    ∀ n : ℕ, ∀ r s : ℕ, r + s = n →
      ∀ S : Finset α, (r + s).choose r + 1 ≤ S.card →
        (∃ C ⊆ S, C.card = r + 2 ∧ IsCup P C) ∨
        (∃ D ⊆ S, D.card = s + 2 ∧ IsCap P D) := by
  intro n
  induction n with
  | zero =>
    intro r s hrs S hS
    have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    subst hr; subst hs
    have h2 : 2 ≤ S.card := by simpa using hS
    obtain ⟨C, hCS, hCcard⟩ := Finset.exists_subset_card_eq h2
    exact Or.inl ⟨C, hCS, hCcard, isCup_of_card_two P hCcard⟩
  | succ n ih =>
    intro r s hrs S hS
    cases r with
    | zero =>
      have h2 : 2 ≤ S.card := by simpa using hS
      obtain ⟨C, hCS, hCcard⟩ := Finset.exists_subset_card_eq h2
      exact Or.inl ⟨C, hCS, hCcard, isCup_of_card_two P hCcard⟩
    | succ r' =>
      cases s with
      | zero =>
        have h2 : 2 ≤ S.card := by simpa using hS
        obtain ⟨D, hDS, hDcard⟩ := Finset.exists_subset_card_eq h2
        exact Or.inr ⟨D, hDS, hDcard, isCap_of_card_two P hDcard⟩
      | succ s' =>
        let E : Finset α := S.filter (fun m =>
          ∃ C ⊆ S, C.card = r' + 2 ∧ IsCup P C ∧ ∃ hC : C.Nonempty, C.max' hC = m)
        let F : Finset α := S \ E
        have hES : E ⊆ S := filter_subset _ S
        have hFS : F ⊆ S := sdiff_subset
        have hEF : E.card + F.card = S.card := by
          rw [add_comm]
          exact Finset.card_sdiff_add_card_eq_card hES
        have hchoose :
            ((r' + 1) + (s' + 1)).choose (r' + 1) =
              (r' + (s' + 1)).choose r' + ((r' + 1) + s').choose (r' + 1) := by
          have h1 : (r' + 1) + (s' + 1) = (r' + s' + 1) + 1 := by omega
          have h2 : r' + (s' + 1) = r' + s' + 1 := by omega
          have h3 : (r' + 1) + s' = r' + s' + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        by_cases hF : (r' + (s' + 1)).choose r' + 1 ≤ F.card
        · rcases ih r' (s' + 1) (by omega) F hF with ⟨C, hCF, hCcard, hCcup⟩ | ⟨D, hDF, hDcard, hDcap⟩
          · have hCne : C.Nonempty := card_pos.mp (by omega)
            let m := C.max' hCne
            have hmC : m ∈ C := max'_mem C hCne
            have hmF : m ∈ F := hCF hmC
            have hmS : m ∈ S := hFS hmF
            have hmE : m ∈ E := mem_filter.mpr ⟨hmS, C, Subset.trans hCF hFS, hCcard, hCcup, hCne, rfl⟩
            exact absurd hmE (mem_sdiff.mp hmF).2
          · exact Or.inr ⟨D, Subset.trans hDF hFS, hDcard, hDcap⟩
        · have hE : ((r' + 1) + s').choose (r' + 1) + 1 ≤ E.card := by omega
          rcases ih (r' + 1) s' (by omega) E hE with ⟨C, hCE, hCcard, hCcup⟩ | ⟨D, hDE, hDcard, hDcap⟩
          · exact Or.inl ⟨C, Subset.trans hCE hES, hCcard, hCcup⟩
          · have hDne : D.Nonempty := card_pos.mp (by omega)
            let b := D.min' hDne
            have hbD : b ∈ D := min'_mem D hDne
            have hbE : b ∈ E := hDE hbD
            have hD'ne : (D.erase b).Nonempty := by
              rw [← card_pos, card_erase_of_mem hbD]
              omega
            let c := (D.erase b).min' hD'ne
            have hcD' : c ∈ D.erase b := min'_mem (D.erase b) hD'ne
            have hcD : c ∈ D := (mem_erase.mp hcD').2
            have hbc : b < c := lt_of_le_of_ne (min'_le D c hcD) (Ne.symm (mem_erase.mp hcD').1)
            have hc_min : ∀ x ∈ D, b < x → c ≤ x := by
              intro x hx hbx
              exact min'_le (D.erase b) x (mem_erase.mpr ⟨ne_of_gt hbx, hx⟩)
            obtain ⟨_, C, hCS, hCcard, hCcup, hCne, hCmax⟩ := mem_filter.mp hbE
            have hbC : b ∈ C := hCmax ▸ max'_mem C hCne
            have hb_max : ∀ x ∈ C, x ≤ b := by
              intro x hx
              exact hCmax ▸ le_max' C x hx
            have hC'ne : (C.erase b).Nonempty := by
              rw [← card_pos, card_erase_of_mem hbC]
              omega
            let a := (C.erase b).max' hC'ne
            have haC' : a ∈ C.erase b := max'_mem (C.erase b) hC'ne
            have haC : a ∈ C := (mem_erase.mp haC').2
            have hab : a < b := lt_of_le_of_ne (hb_max a haC) (mem_erase.mp haC').1
            have ha_max : ∀ x ∈ C, x < b → x ≤ a := by
              intro x hx hxb
              exact le_max' (C.erase b) x (mem_erase.mpr ⟨ne_of_lt hxb, hx⟩)
            rcases lt_or_gt_of_ne (hgp a b c hab hbc) with hneg | hpos
            · have haD : a ∉ D := fun h => not_lt_of_ge (min'_le D a h) hab
              refine Or.inr ⟨insert a D, insert_subset (hCS haC) (Subset.trans hDE hES), ?_, ?_⟩
              · rw [card_insert_of_notMem haD, hDcard]
              · exact isCap_insert_lt hmono hDcap hbD hcD hab hbc
                  (fun x hx => min'_le D x hx) hc_min hneg
            · have hcC : c ∉ C := fun h => not_lt_of_ge (hb_max c h) hbc
              refine Or.inl ⟨insert c C, insert_subset (hES (hDE hcD)) hCS, ?_, ?_⟩
              · rw [card_insert_of_notMem hcC, hCcard]
              · exact isCup_insert_gt hmono hCcup haC hbC hab hbc hb_max ha_max hpos

end OMA.Proof_Erdos107_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R2_H2_R1.H1 := by
  intro r s P hmono hgp
  have huniv : (r + s).choose r + 1 ≤ (Finset.univ : Finset (Fin ((r + s).choose r + 1))).card := by
    simp
  rcases OMA.Proof_Erdos107_R2_H2_R1_H1.erdos_szekeres_cups_caps P hmono hgp (r + s) r s rfl
      Finset.univ huniv with ⟨C, _, hCcard, hCcup⟩ | ⟨D, _, hDcard, hDcap⟩
  · exact Or.inl ⟨C, hCcard, hCcup⟩
  · exact Or.inr ⟨D, hDcard, hDcap⟩
