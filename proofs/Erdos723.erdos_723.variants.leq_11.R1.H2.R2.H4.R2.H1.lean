import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2

/-! Proof of Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R2.H1:
Any primitive weight-19 vector in the row space of the extended GF(2) incidence matrix of a
projective plane of order 10 has support profile (n_1, n_3, n_5) = (68, 37, 6), point-degree
balance d_3(p) + 2 d_5(p) = 9 (for p in S) or 4 (for p not in S), and vanishes against every
codeword of the parity-check (row-orthogonal) space. -/

open Finset

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma zmod2_eq_ite {x : ZMod 2} : x = if x ≠ 0 then 1 else 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private lemma nat_eleven_zmod2 : ((11 : ℕ) : ZMod 2) = 1 := by decide

private lemma nat_twentynine_zmod2 : ((29 : ℕ) : ZMod 2) = 1 := by decide

private lemma filter_card_eq_one_of_existsUnique {α : Type*} [Fintype α] [DecidableEq α]
    {P : α → Prop} [DecidablePred P] (h : ∃! x, P x) :
    (Finset.univ.filter P).card = 1 := by
  obtain ⟨x, hx, huniq⟩ := h
  rw [Finset.card_eq_one]
  refine ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, ?_⟩⟩
  intro y hy
  exact huniq y (Finset.mem_filter.mp hy).2

private lemma sum_ite_const {α : Type*} (U : Finset α) (P : α → Prop) [DecidablePred P] (c : ℕ) :
    (∑ x ∈ U, if P x then c else 0) = c * (U.filter P).card := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2.H1 := by
  intro incidence hrows hcols hrowPairs hcolPairs k n d profile word wt a hwt hprim
  let M : Fin 111 → Fin 111 → ZMod 2 := fun l p => if incidence l p = true then 1 else 0
  let S : Finset (Fin 111) := Finset.univ.filter fun p => word a p.succ ≠ 0
  have hScard : S.card = 19 := by
    simpa [S, wt, hammingNorm] using hwt
  have hM_mul_sum : ∀ l l' : Fin 111, (∑ p : Fin 111, M l' p * M l p) = 1 := by
    intro l l'
    by_cases hll' : l' = l
    · subst hll'
      have hsq : ∀ p : Fin 111, M l' p * M l' p = M l' p := fun p =>
        OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.zmod2_mul_self _
      simp_rw [hsq, M, Finset.sum_boole]
      rw [hrows l']
      exact OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.nat_eleven_zmod2
    · have hpair : ∀ p : Fin 111, M l' p * M l p =
          if (incidence l' p = true ∧ incidence l p = true) then (1 : ZMod 2) else 0 := by
        intro p
        dsimp only [M]
        by_cases h1 : incidence l' p = true <;> by_cases h2 : incidence l p = true <;> simp [h1, h2]
      simp_rw [hpair, Finset.sum_boole]
      rw [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.filter_card_eq_one_of_existsUnique
        (hrowPairs l' l hll')]
      simp
  have hk_zmod : ∀ l : Fin 111, (k S l : ZMod 2) = ∑ l' : Fin 111, a l' := by
    intro l
    have hk_eq : (k S l : ZMod 2) = ∑ p : Fin 111, word a p.succ * M l p := by
      have hleft : (k S l : ZMod 2) = ∑ p ∈ S, M l p := by
        dsimp only [k, M]
        rw [Finset.sum_boole]
      rw [hleft]
      dsimp only [S]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hw : word a p.succ = if word a p.succ ≠ 0 then 1 else 0 :=
        OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.zmod2_eq_ite
      by_cases hp : word a p.succ ≠ 0
      · simp [show word a p.succ = 1 by rw [hw, if_pos hp]]
      · simp [show word a p.succ = 0 by rw [hw, if_neg hp]]
    rw [hk_eq]
    have hexpand : ∀ p : Fin 111, word a p.succ * M l p = ∑ l' : Fin 111, a l' * (M l' p * M l p) := by
      intro p
      change (∑ l' : Fin 111, a l' * M l' p) * M l p = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l' _ => mul_assoc _ _ _
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [← Finset.mul_sum, hM_mul_sum l l', mul_one]
  have hline_sum_pt : ∀ p₀ : Fin 111,
      (∑ l ∈ Finset.univ.filter (fun l => incidence l p₀ = true), k S l) =
        if p₀ ∈ S then 29 else 19 := by
    intro p₀
    let Lp := Finset.univ.filter (fun l : Fin 111 => incidence l p₀ = true)
    have hk_sum : ∑ l ∈ Lp, k S l = ∑ p ∈ S, (Lp.filter (fun l => incidence l p = true)).card := by
      dsimp only [k]
      calc
        ∑ l ∈ Lp, (S.filter fun p => incidence l p = true).card
          = ∑ l ∈ Lp, ∑ p ∈ S, (if incidence l p = true then 1 else 0) :=
            Finset.sum_congr rfl fun l _ => Finset.card_filter _ _
        _ = ∑ p ∈ S, ∑ l ∈ Lp, (if incidence l p = true then 1 else 0) := Finset.sum_comm
        _ = ∑ p ∈ S, (Lp.filter fun l => incidence l p = true).card :=
            Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm
    rw [hk_sum]
    by_cases hp₀ : p₀ ∈ S
    · rw [if_pos hp₀, ← Finset.add_sum_erase S _ hp₀]
      have hself : (Lp.filter (fun l => incidence l p₀ = true)).card = 11 := by
        rw [Finset.filter_true_of_mem (fun l hl => (Finset.mem_filter.mp hl).2)]
        exact hcols p₀
      have hrest : ∀ p ∈ S.erase p₀, (Lp.filter (fun l => incidence l p = true)).card = 1 := by
        intro p hp
        have hne : p₀ ≠ p := (Finset.mem_erase.mp hp).1.symm
        have hfilt : Lp.filter (fun l => incidence l p = true) =
            Finset.univ.filter (fun l : Fin 111 => incidence l p₀ = true ∧ incidence l p = true) := by
          ext l
          simp [Lp]
        rw [hfilt]
        exact OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.filter_card_eq_one_of_existsUnique
          (hcolPairs p₀ p hne)
      rw [hself, Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hp₀, hScard]
    · rw [if_neg hp₀]
      have hrest : ∀ p ∈ S, (Lp.filter (fun l => incidence l p = true)).card = 1 := by
        intro p hp
        have hne : p₀ ≠ p := fun heq => hp₀ (heq ▸ hp)
        have hfilt : Lp.filter (fun l => incidence l p = true) =
            Finset.univ.filter (fun l : Fin 111 => incidence l p₀ = true ∧ incidence l p = true) := by
          ext l
          simp [Lp]
        rw [hfilt]
        exact OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.filter_card_eq_one_of_existsUnique
          (hcolPairs p₀ p hne)
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul, mul_one, hScard]
  have hsum_a : (∑ l' : Fin 111, a l') = 1 := by
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₀, hp₀⟩ := hSne
    have h1 : ((∑ l ∈ Finset.univ.filter (fun l => incidence l p₀ = true), k S l : ℕ) : ZMod 2) = 1 := by
      rw [hline_sum_pt p₀, if_pos hp₀]
      exact OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.nat_twentynine_zmod2
    have h2 : ((∑ l ∈ Finset.univ.filter (fun l => incidence l p₀ = true), k S l : ℕ) : ZMod 2) =
        ∑ l' : Fin 111, a l' := by
      push_cast
      rw [Finset.sum_congr rfl (fun l _ => hk_zmod l), Finset.sum_const, hcols p₀, nsmul_eq_mul,
        OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.nat_eleven_zmod2, one_mul]
    exact h2.symm.trans h1
  have hk_odd : ∀ l : Fin 111, k S l % 2 = 1 := by
    intro l
    have hmod : (k S l : ZMod 2) = 1 := (hk_zmod l).trans hsum_a
    have hdvd : (2 : ℕ) ∣ k S l ∨ k S l % 2 = 1 := by omega
    rcases hdvd with h0 | h1
    · exfalso
      obtain ⟨m, hm⟩ := h0
      rw [hm] at hmod
      push_cast at hmod
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, zero_mul] at hmod
      exact absurd hmod (by decide)
    · exact h1
  have hk_le5 : ∀ l : Fin 111, k S l ≤ 5 := by
    intro l
    by_contra hgt
    have hkle11 : k S l ≤ 11 := by
      calc
        k S l ≤ (Finset.univ.filter (fun p => incidence l p = true)).card := by
          apply Finset.card_le_card
          intro p hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        _ = 11 := hrows l
    have hk_ge7 : 7 ≤ k S l := by have := hk_odd l; omega
    let b : Fin 111 → ZMod 2 := fun l' => if l' = l then 1 else 0
    let c : Fin 111 → ZMod 2 := a + b
    have hword_add : ∀ u v : Fin 111 → ZMod 2, word (u + v) = word u + word v := by
      intro u v
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [word, Finset.sum_add_distrib]
      · intro p
        dsimp only [word]
        simp only [Pi.add_apply, Fin.cons_succ]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l' _ => ?_
        change (u l' + v l') * M l' p = u l' * M l' p + v l' * M l' p
        exact add_mul _ _ _
    have hword_sum : word a = word b + word c := by
      have hab : a = b + c := by
        ext x
        change a x = b x + (a x + b x)
        rw [add_left_comm, OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.zmod2_add_self,
          add_zero]
      rw [hab, hword_add]
    have hwordb : ∀ p : Fin 111, word b p.succ = M l p := by
      intro p
      change (∑ l' : Fin 111, (if l' = l then (1 : ZMod 2) else 0) * M l' p) = M l p
      have hterm : ∀ l' : Fin 111,
          (if l' = l then (1 : ZMod 2) else 0) * M l' p = if l' = l then M l p else 0 := by
        intro l'
        by_cases h : l' = l
        · subst h; rw [if_pos rfl, if_pos rfl, one_mul]
        · rw [if_neg h, if_neg h, zero_mul]
      rw [Finset.sum_congr rfl (fun l' _ => hterm l'),
        Finset.sum_ite_eq' Finset.univ l (fun _ => M l p), if_pos (Finset.mem_univ l)]
    have hwb : wt b = 11 := by
      have hfilt : (Finset.univ.filter fun p : Fin 111 => word b p.succ ≠ 0) =
          Finset.univ.filter fun p : Fin 111 => incidence l p = true := by
        ext p
        rw [Finset.mem_filter, Finset.mem_filter, hwordb p]
        dsimp only [M]
        by_cases hinc : incidence l p = true <;> simp [hinc]
      dsimp only [wt, hammingNorm]
      rw [hfilt]
      exact hrows l
    have hwc : wt c = (19 - k S l) + (11 - k S l) := by
      have hwordc : ∀ p : Fin 111, word c p.succ = word a p.succ + M l p := by
        intro p
        have h1 : word (a + b) p.succ = word a p.succ + word b p.succ := by
          rw [hword_add]; rfl
        simpa only [c, hwordb p] using h1
      let L := Finset.univ.filter (fun p : Fin 111 => incidence l p = true)
      have hLcard : L.card = 11 := hrows l
      have hSLcard : (S ∩ L).card = k S l := by
        have hset : S ∩ L = S.filter (fun p => incidence l p = true) := by
          apply Finset.ext
          intro p
          have hpL : p ∈ L ↔ incidence l p = true := by
            change p ∈ Finset.univ.filter (fun p => incidence l p = true) ↔ _
            exact ⟨fun h => (Finset.mem_filter.mp h).2,
                   fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          exact ⟨fun h => Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h).1, hpL.mp (Finset.mem_inter.mp h).2⟩,
                 fun h => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h).1, hpL.mpr (Finset.mem_filter.mp h).2⟩⟩
        change (S ∩ L).card = (S.filter (fun p => incidence l p = true)).card
        rw [hset]
      have hfilt : (Finset.univ.filter fun p : Fin 111 => word c p.succ ≠ 0) =
          (S \ L) ∪ (L \ S) := by
        ext p
        rw [Finset.mem_filter, hwordc p, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
        have hwa : word a p.succ ≠ 0 ↔ p ∈ S := by
          dsimp only [S]
          rw [Finset.mem_filter]
          exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
        have hMp : M l p ≠ 0 ↔ p ∈ L := by
          dsimp only [M, L]
          rw [Finset.mem_filter]
          by_cases hinc : incidence l p = true
          · simp [hinc]
          · simp [hinc]
        have ha01 : word a p.succ = 0 ∨ word a p.succ = 1 :=
          OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.zmod2_eq_zero_or_one _
        have hM01 : M l p = 0 ∨ M l p = 1 :=
          OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.zmod2_eq_zero_or_one _
        constructor
        · intro ⟨_, hne⟩
          rcases ha01 with ha0 | ha1 <;> rcases hM01 with hm0 | hm1
          · rw [ha0, hm0, add_zero] at hne; exact absurd rfl hne
          · right; exact ⟨hMp.mp (by rw [hm1]; decide), fun hs => absurd ha0 (hwa.mpr hs)⟩
          · left; exact ⟨hwa.mp (by rw [ha1]; decide), fun hl => absurd hm0 (hMp.mpr hl)⟩
          · rw [ha1, hm1] at hne; exact absurd (by decide : (1 : ZMod 2) + 1 = 0) hne
        · rintro (⟨hs, hl⟩ | ⟨hl, hs⟩)
          · refine ⟨Finset.mem_univ _, ?_⟩
            have ha1 : word a p.succ = 1 := by
              have := hwa.mpr hs; rcases ha01 with h0 | h1; exact absurd h0 this; exact h1
            have hm0 : M l p = 0 := by
              by_contra hne; exact hl (hMp.mp hne)
            rw [ha1, hm0]; decide
          · refine ⟨Finset.mem_univ _, ?_⟩
            have ha0 : word a p.succ = 0 := by
              by_contra hne; exact hs (hwa.mp hne)
            have hm1 : M l p = 1 := by
              have := hMp.mpr hl; rcases hM01 with h0 | h1; exact absurd h0 this; exact h1
            rw [ha0, hm1]; decide
      have hdisj : Disjoint (S \ L) (L \ S) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hs1 : (S \ L).card + (S ∩ L).card = S.card := Finset.card_sdiff_add_card_inter S L
      have hs2 : (L \ S).card + (L ∩ S).card = L.card := Finset.card_sdiff_add_card_inter L S
      rw [Finset.inter_comm L S] at hs2
      dsimp only [wt, hammingNorm]
      rw [hfilt, Finset.card_union_of_disjoint hdisj]
      omega
    exact hprim b c (by omega) (by omega) hword_sum
  have hk_vals : ∀ l : Fin 111, k S l = 1 ∨ k S l = 3 ∨ k S l = 5 := by
    intro l
    have h1 := hk_odd l
    have h2 := hk_le5 l
    omega
  refine ⟨S, ⟨hScard, hk_vals, ?_, ?_⟩, ?_⟩
  · have hn_total : n S 1 + n S 3 + n S 5 = 111 := by
      have hval1 : ∀ l : Fin 111, (1 : ℕ) =
          (if k S l = 1 then 1 else 0) + (if k S l = 3 then 1 else 0) + (if k S l = 5 then 1 else 0) := by
        intro l
        rcases hk_vals l with h | h | h <;> simp [h]
      have h111 : (∑ _l : Fin 111, 1) = 111 := by simp
      calc
        n S 1 + n S 3 + n S 5
          = 1 * n S 1 + 1 * n S 3 + 1 * n S 5 := by omega
        _ = (∑ l : Fin 111, if k S l = 1 then 1 else 0) +
              (∑ l : Fin 111, if k S l = 3 then 1 else 0) +
              (∑ l : Fin 111, if k S l = 5 then 1 else 0) := by
          dsimp only [n]
          rw [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.sum_ite_const
                Finset.univ (fun l : Fin 111 => k S l = 1) 1,
              OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.sum_ite_const
                Finset.univ (fun l : Fin 111 => k S l = 3) 1,
              OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.sum_ite_const
                Finset.univ (fun l : Fin 111 => k S l = 5) 1]
        _ = ∑ l : Fin 111,
              ((if k S l = 1 then 1 else 0) + (if k S l = 3 then 1 else 0) +
                (if k S l = 5 then 1 else 0)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        _ = ∑ _l : Fin 111, 1 := (Finset.sum_congr rfl fun l _ => hval1 l).symm
        _ = 111 := h111
    have hsum_k : ∑ l : Fin 111, k S l = 209 := by
      calc
        ∑ l : Fin 111, k S l = ∑ l : Fin 111, ∑ p ∈ S, if incidence l p = true then 1 else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp only [k]
          rw [Finset.card_filter]
        _ = ∑ p ∈ S, ∑ l : Fin 111, if incidence l p = true then 1 else 0 := Finset.sum_comm
        _ = ∑ p ∈ S, 11 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.card_filter]
          exact hcols p
        _ = 209 := by rw [Finset.sum_const, hScard]; decide
    have hsum_k_by_n : ∑ l : Fin 111, k S l = 1 * n S 1 + 3 * n S 3 + 5 * n S 5 := by
      have hval : ∀ l : Fin 111, k S l =
          (if k S l = 1 then 1 else 0) + (if k S l = 3 then 3 else 0) + (if k S l = 5 then 5 else 0) := by
        intro l
        rcases hk_vals l with h | h | h <;> simp [h]
      calc
        ∑ l : Fin 111, k S l
          = ∑ l : Fin 111,
              ((if k S l = 1 then 1 else 0) + (if k S l = 3 then 3 else 0) +
                (if k S l = 5 then 5 else 0)) := Finset.sum_congr rfl fun l _ => hval l
        _ = (∑ l : Fin 111, if k S l = 1 then 1 else 0) +
              (∑ l : Fin 111, if k S l = 3 then 3 else 0) +
              (∑ l : Fin 111, if k S l = 5 then 5 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = 1 * n S 1 + 3 * n S 3 + 5 * n S 5 := by
          dsimp only [n]
          rw [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.sum_ite_const
                Finset.univ (fun l : Fin 111 => k S l = 1) 1,
              OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.sum_ite_const
                Finset.univ (fun l : Fin 111 => k S l = 3) 3,
              OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.sum_ite_const
                Finset.univ (fun l : Fin 111 => k S l = 5) 5]
    have hsum_pairs : ∑ l : Fin 111, k S l * (k S l - 1) = 342 := by
      calc
        ∑ l : Fin 111, k S l * (k S l - 1) =
            ∑ l : Fin 111, ((S.filter fun p => incidence l p = true).offDiag).card := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.offDiag_card]
          dsimp only [k]
          rw [Nat.mul_sub_left_distrib, mul_one]
        _ = ∑ l : Fin 111, ∑ x ∈ S.offDiag,
              if (incidence l x.1 = true ∧ incidence l x.2 = true) then 1 else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          have hset : (S.filter fun p => incidence l p = true).offDiag =
              S.offDiag.filter (fun x => incidence l x.1 = true ∧ incidence l x.2 = true) := by
            apply Finset.ext
            rintro ⟨p, q⟩
            constructor
            · intro h
              obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.mp h
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hpq⟩,
                  (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2⟩
            · intro h
              obtain ⟨hpq_off, hpl, hql⟩ := Finset.mem_filter.mp h
              obtain ⟨hpS, hqS, hpq⟩ := Finset.mem_offDiag.mp hpq_off
              exact Finset.mem_offDiag.mpr
                ⟨Finset.mem_filter.mpr ⟨hpS, hpl⟩, Finset.mem_filter.mpr ⟨hqS, hql⟩, hpq⟩
          rw [hset, Finset.card_filter]
        _ = ∑ x ∈ S.offDiag, ∑ l : Fin 111,
              if (incidence l x.1 = true ∧ incidence l x.2 = true) then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ S.offDiag, 1 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.card_filter]
          exact OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.filter_card_eq_one_of_existsUnique
            (hcolPairs x.1 x.2 (Finset.mem_offDiag.mp hx).2.2)
        _ = 342 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card, hScard]
    have hsum_pairs_by_n : ∑ l : Fin 111, k S l * (k S l - 1) = 6 * n S 3 + 20 * n S 5 := by
      have hval : ∀ l : Fin 111, k S l * (k S l - 1) =
          (if k S l = 3 then 6 else 0) + (if k S l = 5 then 20 else 0) := by
        intro l
        rcases hk_vals l with h | h | h <;> simp [h]
      calc
        ∑ l : Fin 111, k S l * (k S l - 1)
          = ∑ l : Fin 111,
              ((if k S l = 3 then 6 else 0) + (if k S l = 5 then 20 else 0)) :=
            Finset.sum_congr rfl fun l _ => hval l
        _ = (∑ l : Fin 111, if k S l = 3 then 6 else 0) +
              (∑ l : Fin 111, if k S l = 5 then 20 else 0) := Finset.sum_add_distrib
        _ = 6 * n S 3 + 20 * n S 5 := by
          dsimp only [n]
          rw [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.sum_ite_const
                Finset.univ (fun l : Fin 111 => k S l = 3) 6,
              OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.sum_ite_const
                Finset.univ (fun l : Fin 111 => k S l = 5) 20]
    omega
  · intro p
    let Lp := Finset.univ.filter (fun l : Fin 111 => incidence l p = true)
    have hsum1 : ∑ l ∈ Lp, (k S l - 1) = 2 * d S p 3 + 4 * d S p 5 := by
      have hval : ∀ l : Fin 111, k S l - 1 =
          (if k S l = 3 then 2 else 0) + (if k S l = 5 then 4 else 0) := by
        intro l
        rcases hk_vals l with h | h | h <;> simp [h]
      calc
        ∑ l ∈ Lp, (k S l - 1)
          = ∑ l ∈ Lp, ((if k S l = 3 then 2 else 0) + (if k S l = 5 then 4 else 0)) :=
            Finset.sum_congr rfl fun l _ => hval l
        _ = (∑ l ∈ Lp, if k S l = 3 then 2 else 0) +
              (∑ l ∈ Lp, if k S l = 5 then 4 else 0) := Finset.sum_add_distrib
        _ = 2 * (Lp.filter fun l => k S l = 3).card + 4 * (Lp.filter fun l => k S l = 5).card := by
          rw [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.sum_ite_const
                Lp (fun l : Fin 111 => k S l = 3) 2,
              OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.sum_ite_const
                Lp (fun l : Fin 111 => k S l = 5) 4]
        _ = 2 * d S p 3 + 4 * d S p 5 := by
          have hd3 : Lp.filter (fun l => k S l = 3) =
              Finset.univ.filter (fun l => k S l = 3 ∧ incidence l p = true) := by
            ext l; simp [Lp, and_comm]
          have hd5 : Lp.filter (fun l => k S l = 5) =
              Finset.univ.filter (fun l => k S l = 5 ∧ incidence l p = true) := by
            ext l; simp [Lp, and_comm]
          dsimp only [d]
          rw [hd3, hd5]
    have hsum2 : (∑ l ∈ Lp, (k S l - 1)) + Lp.card = ∑ l ∈ Lp, k S l := by
      have hcard_sum : Lp.card = ∑ _l ∈ Lp, 1 := by simp
      rw [hcard_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := hk_vals l
      omega
    have hLp : Lp.card = 11 := hcols p
    have hpt := hline_sum_pt p
    change ∑ l ∈ Lp, k S l = if p ∈ S then 29 else 19 at hpt
    split_ifs at hpt ⊢ <;> omega
  · intro z hz
    have hS_sum : ∑ p ∈ S, z p = ∑ p : Fin 111, word a p.succ * z p := by
      dsimp only [S]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hw : word a p.succ = if word a p.succ ≠ 0 then 1 else 0 :=
        OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R2_H1_Proof.zmod2_eq_ite
      by_cases hp : word a p.succ ≠ 0
      · simp [show word a p.succ = 1 by rw [hw, if_pos hp]]
      · simp [show word a p.succ = 0 by rw [hw, if_neg hp]]
    rw [hS_sum]
    have hexpand : ∀ p : Fin 111, word a p.succ * z p = ∑ l : Fin 111, a l * (M l p * z p) := by
      intro p
      change (∑ l : Fin 111, a l * M l p) * z p = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.mul_sum, hz l, mul_zero]
