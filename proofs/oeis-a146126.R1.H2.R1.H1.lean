import OMAReductions.R_oeis_a146126_R1_H2_R1

-- Step oeis-a146126.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a146126.R1.H2.R1
-- Credit: @walterreade

open Finset OMA.S_oeis_a146126
open scoped Classical
open private SquareWindows.Point SquareWindows.window SquareWindows.cutConnected
  SquareWindows.goodNeighbours SquareWindows.linked SquareWindows.admissible
  SquareWindows.separated SquareWindows.axis_set SquareWindows.spread
  SquareWindows.linked_near SquareWindows.adj_bounds SquareWindows.Near
  SquareWindows.linked_sym from OMAReductions.R_oeis_a146126_R1

namespace OMA.P_oeis_a146126_R1_H2_R1_H1

private abbrev Axis := Fin 3 × Fin 3

private noncomputable abbrev T : Axis →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => 5

private noncomputable abbrev U (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  Finset.univ.filter fun a =>
    SquareWindows.cutConnected a ∧ a.card ≤ 5 ∧ SquareWindows.goodNeighbours a

private noncomputable abbrev w (n : ℕ) (a : Finset (Fin n × Fin n)) : Axis →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a ∩ SquareWindows.window n i.1 i.2).card

private abbrev hit {n : ℕ} (a b : Finset (Fin n × Fin n)) : Prop :=
  ∃ p ∈ a, ∃ q ∈ b, SquareWindows.linked p q

private lemma hit_symm {n : ℕ} {a b : Finset (Fin n × Fin n)} (h : hit a b) : hit b a := by
  obtain ⟨p, hp, q, hq, hl⟩ := h
  exact ⟨q, hq, p, hp, SquareWindows.linked_sym hl⟩

private lemma hit_self {n : ℕ} {a : Finset (Fin n × Fin n)} (ha : a.Nonempty) : hit a a := by
  obtain ⟨p, hp⟩ := ha
  exact ⟨p, hp, p, hp, Or.inl rfl⟩

private lemma T_apply (i : Axis) : T i = 5 := by
  simp [T]

private lemma w_apply (n : ℕ) (a : Finset (Fin n × Fin n)) (i : Axis) :
    w n a i = (a ∩ SquareWindows.window n i.1 i.2).card := by
  simp [w]

private lemma adj_ne {n : ℕ} {p q : Fin n × Fin n} (h : Adj p q) : p ≠ q := by
  rintro rfl
  rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega

private lemma exists_adj_mem {n : ℕ} {a : Finset (Fin n × Fin n)}
    (hg : SquareWindows.goodNeighbours a) {p : Fin n × Fin n} (hp : p ∈ a) :
    ∃ q ∈ a, Adj p q ∧ q ≠ p := by
  obtain ⟨q, hadj, hiff⟩ := hg p
  exact ⟨q, hiff.mpr hp, hadj, (adj_ne hadj).symm⟩

private lemma card_ge_two {n : ℕ} {a : Finset (Fin n × Fin n)} (ha : a ∈ U n) : 2 ≤ a.card := by
  have hm := (mem_filter.mp ha).2
  obtain ⟨p, hp⟩ := hm.1.1
  obtain ⟨q, hq, _, hne⟩ := exists_adj_mem hm.2.2 hp
  have hsub : ({p, q} : Finset (Fin n × Fin n)) ⊆ a := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  simpa [hne.symm] using card_le_card hsub

private lemma w_ne_zero {n : ℕ} (hn : 13 ≤ n) {a : Finset (Fin n × Fin n)} (ha : a ∈ U n) :
    w n a ≠ 0 := by
  have hm := (mem_filter.mp ha).2
  obtain ⟨p, hp⟩ := hm.1.1
  let r : Fin 3 := ⟨min 2 p.1.val, by omega⟩
  let c : Fin 3 := ⟨min 2 p.2.val, by omega⟩
  have hpw : p ∈ SquareWindows.window n r.val c.val := by
    simp only [SquareWindows.window, mem_filter, mem_univ, true_and, r, c]
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega
  intro hz
  have h0 : (a ∩ SquareWindows.window n r.val c.val).card = 0 := by
    rw [← w_apply n a (r, c), hz]; rfl
  have hpos : 0 < (a ∩ SquareWindows.window n r.val c.val).card :=
    card_pos.mpr ⟨p, mem_inter.mpr ⟨hp, hpw⟩⟩
  omega

private lemma mem_window_of_bounds {n : ℕ} {r c : ℕ} {p : Fin n × Fin n}
    (hr : r ≤ p.1.val ∧ p.1.val < r + (n - 2))
    (hc : c ≤ p.2.val ∧ p.2.val < c + (n - 2)) :
    p ∈ SquareWindows.window n r c := by
  simp only [SquareWindows.window, mem_filter, mem_univ, true_and]
  exact ⟨hr.1, hr.2, hc.1, hc.2⟩

private lemma no_triple_hit {n : ℕ} (hn : 13 ≤ n) {a b c : Finset (Fin n × Fin n)}
    (ha : a ∈ U n) (hb : b ∈ U n) (hc : c ∈ U n)
    (hab : hit b a) (hbc : hit b c) :
    ¬ (w n a + w n b + w n c ≤ T) := by
  intro hle
  have hma := (mem_filter.mp ha).2
  have hmb := (mem_filter.mp hb).2
  have hmc := (mem_filter.mp hc).2
  have hb_ge := card_ge_two hb
  have hb_le : b.card ≤ 5 := hmb.2.1
  have hb_conn := SquareWindows.connected_iff_cut.mpr hmb.1
  have hb_spread := SquareWindows.spread hb_conn.grown
  obtain ⟨p1, hp1, q1, hq1, hl1⟩ := hab
  obtain ⟨p2, hp2, q2, hq2, hl2⟩ := hbc
  obtain ⟨q1', hq1', hadj1, hne1⟩ := exists_adj_mem hma.2.2 hq1
  obtain ⟨q2', hq2', hadj2, hne2⟩ := exists_adj_mem hmc.2.2 hq2
  have hn1 := SquareWindows.linked_near hl1
  have hn2 := SquareWindows.linked_near hl2
  have ha1 := SquareWindows.adj_bounds hadj1
  have ha2 := SquareWindows.adj_bounds hadj2
  have hcontra : ∀ (S : Finset (Fin n × Fin n)), S.Nonempty →
      (∀ u ∈ S, ∀ v ∈ S, u.1.val ≤ v.1.val + 10 ∧ u.2.val ≤ v.2.val + 10) →
      (∀ W : Finset (Fin n × Fin n), S ⊆ W →
        6 ≤ (a ∩ W).card + (b ∩ W).card + (c ∩ W).card) → False := by
    intro S hSne hSbd hScard
    obtain ⟨r, hr, hr'⟩ := SquareWindows.axis_set hn S hSne Prod.fst (fun u hu v hv => (hSbd u hu v hv).1)
    obtain ⟨t, ht, ht'⟩ := SquareWindows.axis_set hn S hSne Prod.snd (fun u hu v hv => (hSbd u hu v hv).2)
    have hSW : S ⊆ SquareWindows.window n r t :=
      fun p hp => mem_window_of_bounds (hr' p hp) (ht' p hp)
    have h6 := hScard (SquareWindows.window n r t) hSW
    let idx : Axis := (⟨r, by omega⟩, ⟨t, by omega⟩)
    have hle_i := hle idx
    simp only [Finsupp.add_apply, w_apply, T_apply, idx] at hle_i
    omega
  by_cases hb5 : b.card = 5
  · refine hcontra (insert q1 b) ⟨q1, mem_insert_self _ _⟩ ?_ ?_
    · intro u hu v hv
      rcases mem_insert.mp hu with hue | hu <;> rcases mem_insert.mp hv with hve | hv
      · rw [hue, hve]; omega
      · rw [hue]; have hs := hb_spread p1 hp1 v hv
        unfold SquareWindows.Near at hn1; omega
      · rw [hve]; have hs := hb_spread u hu p1 hp1
        unfold SquareWindows.Near at hn1; omega
      · have hs := hb_spread u hu v hv
        omega
    · intro W hSW
      have hq1W : q1 ∈ a ∩ W := mem_inter.mpr ⟨hq1, hSW (mem_insert_self _ _)⟩
      have hbW : b ⊆ b ∩ W := fun x hx => mem_inter.mpr ⟨hx, hSW (mem_insert_of_mem hx)⟩
      have ha1' : 1 ≤ (a ∩ W).card := card_pos.mpr ⟨q1, hq1W⟩
      have hb1' : 5 ≤ (b ∩ W).card := hb5 ▸ card_le_card hbW
      omega
  · by_cases hb4 : b.card = 4
    · refine hcontra (insert q1' (insert q1 b)) ⟨q1', mem_insert_self _ _⟩ ?_ ?_
      · intro u hu v hv
        simp only [mem_insert] at hu hv
        unfold SquareWindows.Near at hn1
        rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
        · omega
        · omega
        · have hs := hb_spread p1 hp1 v hv; omega
        · omega
        · omega
        · have hs := hb_spread p1 hp1 v hv; omega
        · have hs := hb_spread u hu p1 hp1; omega
        · have hs := hb_spread u hu p1 hp1; omega
        · have hs := hb_spread u hu v hv; omega
      · intro W hSW
        have hpair : ({q1', q1} : Finset (Fin n × Fin n)) ⊆ a ∩ W := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.mpr ⟨hq1', hSW (by simp)⟩
          · exact mem_inter.mpr ⟨hq1, hSW (by simp)⟩
        have ha2' : 2 ≤ (a ∩ W).card := by simpa [hne1] using card_le_card hpair
        have hbW : b ⊆ b ∩ W := fun x hx => mem_inter.mpr ⟨hx, hSW (by simp [hx])⟩
        have hb4' : 4 ≤ (b ∩ W).card := hb4 ▸ card_le_card hbW
        omega
    · have hb3 : b.card ≤ 3 := by omega
      refine hcontra (insert q2' (insert q2 (insert q1' (insert q1 b))))
        ⟨q2', mem_insert_self _ _⟩ ?_ ?_
      · intro u hu v hv
        simp only [mem_insert] at hu hv
        unfold SquareWindows.Near at hn1 hn2
        have h12 := hb_spread p1 hp1 p2 hp2
        have h21 := hb_spread p2 hp2 p1 hp1
        rcases hu with rfl | rfl | rfl | rfl | hu <;> rcases hv with rfl | rfl | rfl | rfl | hv
        · omega
        · omega
        · omega
        · omega
        · have hs := hb_spread p2 hp2 v hv; omega
        · omega
        · omega
        · omega
        · omega
        · have hs := hb_spread p2 hp2 v hv; omega
        · omega
        · omega
        · omega
        · omega
        · have hs := hb_spread p1 hp1 v hv; omega
        · omega
        · omega
        · omega
        · omega
        · have hs := hb_spread p1 hp1 v hv; omega
        · have hs := hb_spread u hu p2 hp2; omega
        · have hs := hb_spread u hu p2 hp2; omega
        · have hs := hb_spread u hu p1 hp1; omega
        · have hs := hb_spread u hu p1 hp1; omega
        · have hs := hb_spread u hu v hv; omega
      · intro W hSW
        have hpA : ({q1', q1} : Finset (Fin n × Fin n)) ⊆ a ∩ W := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.mpr ⟨hq1', hSW (by simp)⟩
          · exact mem_inter.mpr ⟨hq1, hSW (by simp)⟩
        have hpC : ({q2', q2} : Finset (Fin n × Fin n)) ⊆ c ∩ W := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.mpr ⟨hq2', hSW (by simp)⟩
          · exact mem_inter.mpr ⟨hq2, hSW (by simp)⟩
        have hbW : b ⊆ b ∩ W := fun x hx => mem_inter.mpr ⟨hx, hSW (by simp [hx])⟩
        have ha2' : 2 ≤ (a ∩ W).card := by simpa [hne1] using card_le_card hpA
        have hc2' : 2 ≤ (c ∩ W).card := by simpa [hne2] using card_le_card hpC
        have hb2' : 2 ≤ (b ∩ W).card := hb_ge.trans (card_le_card hbW)
        omega

private noncomputable def Fam (n : ℕ) (s : Axis →₀ ℕ) :
    Finset (Finset (Finset (Fin n × Fin n))) :=
  (U n).powerset.filter fun F =>
    (∀ a ∈ F, ∀ b ∈ F, hit a b → a = b) ∧ (∑ a ∈ F, w n a) = s

private lemma mem_Fam {n : ℕ} {s : Axis →₀ ℕ} {F : Finset (Finset (Fin n × Fin n))} :
    F ∈ Fam n s ↔ F ⊆ U n ∧ (∀ a ∈ F, ∀ b ∈ F, hit a b → a = b) ∧ (∑ a ∈ F, w n a) = s := by
  simp [Fam, mem_filter, mem_powerset]

private lemma a_eq_card_Fam_T {n : ℕ} (hn : 13 ≤ n) :
    OMA.S_oeis_a146126.a n = (Fam n T).card := by
  rw [SquareWindows.source_admissible_count hn, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1
  ext F
  rw [mem_filter, and_iff_right (mem_univ _), mem_Fam]
  unfold SquareWindows.admissible SquareWindows.separated
  constructor
  · rintro ⟨hU, hsep, hsum⟩
    refine ⟨fun a ha => mem_filter.mpr ⟨mem_univ _, hU a ha⟩, ?_, ?_⟩
    · intro a ha b hb ⟨p, hp, q, hq, hl⟩
      exact hsep a ha b hb p hp q hq hl
    · ext ⟨r, t⟩
      rw [Finsupp.finsetSum_apply, T_apply]
      simpa only [w_apply] using hsum r.val (by omega) t.val (by omega)
  · rintro ⟨hU, hsep, hsum⟩
    refine ⟨fun a ha => (mem_filter.mp (hU ha)).2, ?_, ?_⟩
    · intro a ha b hb p hp q hq hl
      exact hsep a ha b hb ⟨p, hp, q, hq, hl⟩
    · intro r hr t ht
      have he := congrArg (fun f : Axis →₀ ℕ => f (⟨r, by omega⟩, ⟨t, by omega⟩)) hsum
      rw [Finsupp.finsetSum_apply, T_apply] at he
      simpa only [w_apply] using he

private lemma card_Fam_zero {n : ℕ} (hn : 13 ≤ n) : (Fam n 0).card = 1 := by
  have h : Fam n 0 = {∅} := by
    ext F
    simp only [mem_Fam, mem_singleton]
    constructor
    · rintro ⟨hU, _, hsum⟩
      by_contra hne
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hle : w n a ≤ ∑ b ∈ F, w n b := Finset.single_le_sum (fun _ _ => zero_le) ha
      rw [hsum] at hle
      exact w_ne_zero hn (hU ha) (le_antisymm hle zero_le)
    · rintro rfl
      simp
  rw [h, card_singleton]

private lemma finsupp_sub_add_cancel {a b : Axis →₀ ℕ} (h : a ≤ b) : b - a + a = b := by
  ext i
  have hi : a i ≤ b i := h i
  simp only [Finsupp.add_apply, Finsupp.tsub_apply]
  omega

private lemma finsupp_le_sub_of_add_le {a b s : Axis →₀ ℕ} (h : a + b ≤ s) : b ≤ s - a := by
  intro i
  have hi : a i + b i ≤ s i := by simpa using h i
  simp only [Finsupp.tsub_apply]
  omega

private lemma finsupp_sub_sub {a b s : Axis →₀ ℕ} : s - a - b = s - (a + b) := by
  ext i
  simp only [Finsupp.tsub_apply, Finsupp.add_apply]
  omega

private lemma finsupp_add_le_of_le_sub {a b s : Axis →₀ ℕ} (ha : a ≤ s) (hb : b ≤ s - a) :
    a + b ≤ s := by
  intro i
  have h1 : a i ≤ s i := ha i
  have h2 : b i ≤ s i - a i := by simpa using hb i
  simp only [Finsupp.add_apply]
  omega

private lemma card_filter_mem_eq_good {n : ℕ} {s : Axis →₀ ℕ} {a : Finset (Fin n × Fin n)}
    (ha : a ∈ U n) (hwa : w n a ≤ s) :
    ((Fam n s).filter fun F => a ∈ F).card =
      ((Fam n (s - w n a)).filter fun G => ∀ b ∈ G, ¬ hit a b).card := by
  apply Finset.card_bij (fun F _ => F.erase a)
  · intro F hF
    obtain ⟨hFam, haF⟩ := mem_filter.mp hF
    obtain ⟨hFU, hsep, hsum⟩ := mem_Fam.mp hFam
    refine mem_filter.mpr ⟨mem_Fam.mpr ⟨(erase_subset a F).trans hFU, ?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      exact hsep x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
    · have hadd := Finset.add_sum_erase F (w n) haF
      rw [hsum] at hadd
      ext i
      have hi := congrArg (fun f : Axis →₀ ℕ => f i) hadd
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hi ⊢
      omega
    · intro b hb hab
      obtain ⟨hbne, hbF⟩ := mem_erase.mp hb
      exact hbne (hsep a haF b hbF hab).symm
  · intro F1 hF1 F2 hF2 heq
    have ha1 := (mem_filter.mp hF1).2
    have ha2 := (mem_filter.mp hF2).2
    rw [← insert_erase ha1, ← insert_erase ha2, heq]
  · intro G hG
    obtain ⟨hGFam, hno⟩ := mem_filter.mp hG
    obtain ⟨hGU, hGsep, hGsum⟩ := mem_Fam.mp hGFam
    have haG : a ∉ G := fun haG =>
      hno a haG (hit_self (mem_filter.mp ha).2.1.1)
    refine ⟨insert a G, mem_filter.mpr ⟨mem_Fam.mpr ⟨insert_subset ha hGU, ?_, ?_⟩,
      mem_insert_self _ _⟩, erase_insert haG⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with hxe | hx <;> rcases mem_insert.mp hy with hye | hy
      · rw [hxe, hye]
      · rw [hxe] at hxy; exact False.elim (hno y hy hxy)
      · rw [hye] at hxy; exact False.elim (hno x hx (hit_symm hxy))
      · exact hGsep x hx y hy hxy
    · rw [sum_insert haG, hGsum, add_comm, finsupp_sub_add_cancel hwa]

private lemma card_filter_mem_eq_sub {n : ℕ} (hn : 13 ≤ n) {s : Axis →₀ ℕ} (hs : s ≤ T)
    {a b : Finset (Fin n × Fin n)} (ha : a ∈ U n) (hb : b ∈ U n) (hab : hit a b)
    (hwa : w n a ≤ s) :
    ((Fam n (s - w n a)).filter fun G => b ∈ G).card =
      if w n a + w n b ≤ s then (Fam n (s - (w n a + w n b))).card else 0 := by
  by_cases hwab : w n a + w n b ≤ s
  · rw [if_pos hwab]
    apply Finset.card_bij (fun G _ => G.erase b)
    · intro G hG
      obtain ⟨hGFam, hbG⟩ := mem_filter.mp hG
      obtain ⟨hGU, hGsep, hGsum⟩ := mem_Fam.mp hGFam
      refine mem_Fam.mpr ⟨(erase_subset b G).trans hGU, ?_, ?_⟩
      · intro x hx y hy hxy
        exact hGsep x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
      · have hadd := Finset.add_sum_erase G (w n) hbG
        rw [hGsum] at hadd
        ext i
        have hi := congrArg (fun f : Axis →₀ ℕ => f i) hadd
        have hwa_i : w n a i ≤ s i := hwa i
        simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hi ⊢
        omega
    · intro G1 hG1 G2 hG2 heq
      have hb1 := (mem_filter.mp hG1).2
      have hb2 := (mem_filter.mp hG2).2
      rw [← insert_erase hb1, ← insert_erase hb2, heq]
    · intro H hH
      obtain ⟨hHU, hHsep, hHsum⟩ := mem_Fam.mp hH
      have hno : ∀ c ∈ H, ¬ hit b c := by
        intro c hc hbc
        have hcw : w n c ≤ s - (w n a + w n b) :=
          hHsum ▸ Finset.single_le_sum (fun _ _ => zero_le) hc
        have hleT : w n a + w n b + w n c ≤ T :=
          (finsupp_add_le_of_le_sub hwab hcw).trans hs
        exact no_triple_hit hn ha hb (hHU hc) (hit_symm hab) hbc hleT
      have hbH : b ∉ H := fun hbH =>
        hno b hbH (hit_self (mem_filter.mp hb).2.1.1)
      refine ⟨insert b H, mem_filter.mpr ⟨mem_Fam.mpr ⟨insert_subset hb hHU, ?_, ?_⟩,
        mem_insert_self _ _⟩, erase_insert hbH⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with hxe | hx <;> rcases mem_insert.mp hy with hye | hy
        · rw [hxe, hye]
        · rw [hxe] at hxy; exact False.elim (hno y hy hxy)
        · rw [hye] at hxy; exact False.elim (hno x hx (hit_symm hxy))
        · exact hHsep x hx y hy hxy
      · rw [sum_insert hbH, hHsum, ← finsupp_sub_sub, add_comm,
          finsupp_sub_add_cancel (finsupp_le_sub_of_add_le hwab)]
  · rw [if_neg hwab, Finset.card_eq_zero]
    ext G
    simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro hGFam hbG
    obtain ⟨_, _, hGsum⟩ := mem_Fam.mp hGFam
    have hwb : w n b ≤ s - w n a :=
      hGsum ▸ Finset.single_le_sum (fun _ _ => zero_le) hbG
    exact hwab (finsupp_add_le_of_le_sub hwa hwb)

private lemma card_bad_eq_sum {n : ℕ} (hn : 13 ≤ n) {s : Axis →₀ ℕ} (hs : s ≤ T)
    {a : Finset (Fin n × Fin n)} (ha : a ∈ U n) (hwa : w n a ≤ s) :
    ((Fam n (s - w n a)).filter fun G => ∃ b ∈ G, hit a b).card =
      ∑ b ∈ (U n).filter (hit a),
        if w n a + w n b ≤ s then (Fam n (s - (w n a + w n b))).card else 0 := by
  let S := (U n).filter (hit a)
  let B (b : Finset (Fin n × Fin n)) := (Fam n (s - w n a)).filter fun G => b ∈ G
  have hunion : ((Fam n (s - w n a)).filter fun G => ∃ b ∈ G, hit a b) = S.biUnion B := by
    ext G
    rw [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hG, b, hbG, hab⟩
      exact ⟨b, mem_filter.mpr ⟨(mem_Fam.mp hG).1 hbG, hab⟩, mem_filter.mpr ⟨hG, hbG⟩⟩
    · rintro ⟨b, hbS, hGB⟩
      exact ⟨(mem_filter.mp hGB).1, b, (mem_filter.mp hGB).2, (mem_filter.mp hbS).2⟩
  have hdisj : (S : Set (Finset (Fin n × Fin n))).PairwiseDisjoint B := by
    intro b1 hb1 b2 hb2 hne
    change Disjoint (B b1) (B b2)
    rw [Finset.disjoint_left]
    intro G hG1 hG2
    obtain ⟨hGFam, hb1G⟩ := mem_filter.mp hG1
    have hb2G := (mem_filter.mp hG2).2
    obtain ⟨_, _, hGsum⟩ := mem_Fam.mp hGFam
    have hsub : ({b1, b2} : Finset (Finset (Fin n × Fin n))) ⊆ G := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum12 : w n b1 + w n b2 ≤ s - w n a := by
      have hle := Finset.sum_le_sum_of_subset hsub (f := w n)
      rw [Finset.sum_pair hne, hGsum] at hle
      exact hle
    have hleT : w n b1 + w n a + w n b2 ≤ T := by
      have h1 := finsupp_add_le_of_le_sub hwa hsum12
      have h2 : w n b1 + w n a + w n b2 = w n a + (w n b1 + w n b2) := by abel
      rw [h2]
      exact h1.trans hs
    exact no_triple_hit hn (mem_filter.mp hb1).1 ha (mem_filter.mp hb2).1
      (mem_filter.mp hb1).2 (mem_filter.mp hb2).2 hleT
  rw [hunion, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro b hb
  exact card_filter_mem_eq_sub hn hs ha (mem_filter.mp hb).1 (mem_filter.mp hb).2 hwa

private lemma per_component_eq {n : ℕ} (hn : 13 ≤ n) {s : Axis →₀ ℕ} (hs : s ≤ T)
    {a : Finset (Fin n × Fin n)} (ha : a ∈ U n) :
    ((Fam n s).filter fun F => a ∈ F).card +
      (∑ b ∈ (U n).filter (hit a),
        if w n a + w n b ≤ s then (Fam n (s - (w n a + w n b))).card else 0) =
      if w n a ≤ s then (Fam n (s - w n a)).card else 0 := by
  by_cases hwa : w n a ≤ s
  · rw [if_pos hwa, card_filter_mem_eq_good ha hwa, ← card_bad_eq_sum hn hs ha hwa]
    have hdisj : Disjoint
        ((Fam n (s - w n a)).filter fun G => ∀ b ∈ G, ¬ hit a b)
        ((Fam n (s - w n a)).filter fun G => ∃ b ∈ G, hit a b) := by
      rw [Finset.disjoint_left]
      intro G h1 h2
      obtain ⟨b, hbG, hab⟩ := (mem_filter.mp h2).2
      exact (mem_filter.mp h1).2 b hbG hab
    have hunion :
        ((Fam n (s - w n a)).filter fun G => ∀ b ∈ G, ¬ hit a b) ∪
          ((Fam n (s - w n a)).filter fun G => ∃ b ∈ G, hit a b) =
        Fam n (s - w n a) := by
      ext G
      rw [mem_union, mem_filter, mem_filter]
      by_cases h : ∀ b ∈ G, ¬ hit a b
      · exact ⟨fun x => x.elim And.left And.left, fun hG => Or.inl ⟨hG, h⟩⟩
      · push Not at h
        exact ⟨fun x => x.elim And.left And.left, fun hG => Or.inr ⟨hG, h⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  · rw [if_neg hwa]
    have hleft : ((Fam n s).filter fun F => a ∈ F).card = 0 := by
      rw [Finset.card_eq_zero]
      ext F
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hF haF
      have hle : w n a ≤ s := (mem_Fam.mp hF).2.2 ▸ Finset.single_le_sum (fun _ _ => zero_le) haF
      exact hwa hle
    have hright : (∑ b ∈ (U n).filter (hit a),
        if w n a + w n b ≤ s then (Fam n (s - (w n a + w n b))).card else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro hle
      exact hwa ((le_add_right le_rfl).trans hle)
    omega

private lemma double_count {n : ℕ} (s : Axis →₀ ℕ) (i : Axis) :
    s i * (Fam n s).card =
      ∑ a ∈ U n, w n a i * ((Fam n s).filter fun F => a ∈ F).card := by
  have h1 : s i * (Fam n s).card = ∑ F ∈ Fam n s, s i := by
    simp [Nat.mul_comm]
  rw [h1]
  have h2 : ∑ F ∈ Fam n s, s i = ∑ F ∈ Fam n s, ∑ a ∈ U n, if a ∈ F then w n a i else 0 := by
    apply Finset.sum_congr rfl
    intro F hF
    obtain ⟨hFU, _, hsum⟩ := mem_Fam.mp hF
    rw [← hsum, Finsupp.finsetSum_apply, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hFU]
  rw [h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

private lemma full_recurrence {n : ℕ} (hn : 13 ≤ n) {s : Axis →₀ ℕ} (hs : s ≤ T) (i : Axis) :
    s i * (Fam n s).card +
      (∑ a ∈ U n, w n a i * ∑ b ∈ (U n).filter (hit a),
        if w n a + w n b ≤ s then (Fam n (s - (w n a + w n b))).card else 0) =
      ∑ a ∈ U n, w n a i * if w n a ≤ s then (Fam n (s - w n a)).card else 0 := by
  rw [double_count s i, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Nat.mul_add]
  exact congrArg (w n a i * ·) (per_component_eq hn hs ha)

end OMA.P_oeis_a146126_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a146126_R1_H2_R1.H1 := by
  intro n hn13 _
  dsimp only
  refine ⟨fun s => (OMA.P_oeis_a146126_R1_H2_R1_H1.Fam n s).card,
    OMA.P_oeis_a146126_R1_H2_R1_H1.a_eq_card_Fam_T hn13,
    OMA.P_oeis_a146126_R1_H2_R1_H1.card_Fam_zero hn13, ?_⟩
  intro s hs i
  exact OMA.P_oeis_a146126_R1_H2_R1_H1.full_recurrence hn13 hs i
