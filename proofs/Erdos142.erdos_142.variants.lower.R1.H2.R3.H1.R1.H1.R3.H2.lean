import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3
import Mathlib

/-!
# Step H2 of the reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3

For a prime p, k >= 2 and A in ZMod p there is a subset B of A without k-term progressions of
nonzero step such that |A|^2 <= |B| T, where T counts all pairs (a, d), d = 0 included, whose
progression a, a + d, ..., a + (k - 1) d lies in A.

Let P be the set of counted pairs and P' the pairs with d nonzero. The pairs (a, 0) with a in A
give |A| + |P'| <= |P|.

* If p <= k, a progression of nonzero step and length k runs through all of ZMod p. So either
  A is everything (then T = p^2 and B = {0} works) or A itself has no such progression and
  B = A works because |A| <= T.
* If k < p, put c = k - 1, a nonzero element of ZMod p, and join the endpoints a and a + c d of
  each progression of P'. This gives a loopless set E0 of oriented edges, with |E0| <= |P'|,
  which is symmetric because the reversed progression (a + c d, -d) is again in P'. Keeping the
  orientation with increasing residues gives E with 2 |E| <= |E0|. Turan's bound (greedy
  minimum degree argument, proved below) yields B independent for E with
  |A|^2 <= (|A| + 2 |E|) |B| <= |P| |B|. A progression of nonzero step inside B would have
  both endpoints in B, in one of the two orientations an edge of E, which is impossible.
-/

namespace TuranIS

open Finset

lemma arith (a s m m' x : ℤ) (ha : 0 ≤ a) (hs : 0 ≤ s) (hm' : 0 ≤ m') (hx : 0 ≤ x)
    (h1 : a ^ 2 ≤ (a + 2 * m') * x) (h2 : 2 * m' + s * s ≤ 2 * m + s) :
    (s + a) ^ 2 ≤ (s + a + 2 * m) * (x + 1) := by
  have hP0 : 0 ≤ a + 2 * m' := by linarith
  have hD : a + 2 * m' + s ^ 2 ≤ s + a + 2 * m := by nlinarith
  have hD0 : 0 ≤ s + a + 2 * m := by nlinarith [sq_nonneg s]
  rcases hP0.eq_or_lt with hP | hP
  · have ha0 : a = 0 := by linarith
    subst ha0
    nlinarith [mul_nonneg hD0 hx]
  · have key : (a + 2 * m') * (s + a) ^ 2 ≤ (a + 2 * m') * ((s + a + 2 * m) * (x + 1)) := by
      nlinarith [sq_nonneg (a + 2 * m' - a * s),
        mul_nonneg (sub_nonneg.mpr hD) (add_nonneg (sq_nonneg a) hP.le),
        mul_le_mul_of_nonneg_left h1 hD0]
    exact le_of_mul_le_mul_left key hP

theorem indep (n : ℕ) : ∀ (V : Type) (A : Finset V) (E : Finset (V × V)), A.card = n →
    (∀ e ∈ E, e.1 ≠ e.2) →
    ∃ B ⊆ A, A.card ^ 2 ≤ (A.card + 2 * E.card) * B.card ∧ ∀ e ∈ E, e.1 ∈ B → e.2 ∉ B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V A E hn hE
    classical
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    obtain ⟨v, hvA, hmin⟩ := A.exists_min_image
      (fun u => (E.filter fun e => e.1 = u ∨ e.2 = u).card) hne
    let nb : V → Prop := fun u => u = v ∨ (v, u) ∈ E ∨ (u, v) ∈ E
    let inA' : V × V → Prop := fun e =>
      e.1 ∈ A.filter (fun u => ¬ nb u) ∧ e.2 ∈ A.filter (fun u => ¬ nb u)
    have hvS : v ∈ A.filter nb := mem_filter.mpr ⟨hvA, Or.inl rfl⟩
    have hcard : (A.filter nb).card + (A.filter fun u => ¬ nb u).card = A.card :=
      card_filter_add_card_filter_not nb
    have hEcard : (E.filter inA').card + (E.filter fun e => ¬ inA' e).card = E.card :=
      card_filter_add_card_filter_not inA'
    have hSpos : 0 < (A.filter nb).card := card_pos.mpr ⟨v, hvS⟩
    obtain ⟨B', hB'A, hB'card, hB'ind⟩ := ih (A.filter fun u => ¬ nb u).card (by omega) V
      (A.filter fun u => ¬ nb u) (E.filter inA') rfl (fun e he => hE e (mem_filter.mp he).1)
    have hvB' : v ∉ B' := fun h => (mem_filter.mp (hB'A h)).2 (Or.inl rfl)
    -- the closed neighbourhood of `v` has at most `deg v + 1` elements
    have hdegv : (A.filter nb).card ≤ (E.filter fun e => e.1 = v ∨ e.2 = v).card + 1 := by
      have hsub : A.filter nb ⊆ insert v ((E.filter fun e => e.1 = v ∨ e.2 = v).image
          fun e => if e.1 = v then e.2 else e.1) := by
        intro u hu
        rcases (mem_filter.mp hu).2 with rfl | h | h
        · exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_image.mpr ⟨(v, u), mem_filter.mpr ⟨h, Or.inl rfl⟩, ?_⟩)
          simp
        · refine mem_insert_of_mem (mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨h, Or.inr rfl⟩, ?_⟩)
          by_cases huv : u = v <;> simp [huv]
      calc (A.filter nb).card ≤ _ := card_le_card hsub
        _ ≤ ((E.filter fun e => e.1 = v ∨ e.2 = v).image
              fun e => if e.1 = v then e.2 else e.1).card + 1 := card_insert_le _ _
        _ ≤ _ := Nat.add_le_add_right card_image_le 1
    -- double counting of incidences between the neighbourhood and the deleted edges
    have hsum : (A.filter nb).card * (E.filter fun e => e.1 = v ∨ e.2 = v).card ≤
        2 * (E.filter fun e => ¬ inA' e).card := by
      calc (A.filter nb).card * (E.filter fun e => e.1 = v ∨ e.2 = v).card
          = (A.filter nb).card • (E.filter fun e => e.1 = v ∨ e.2 = v).card := by
            rw [smul_eq_mul]
        _ ≤ ∑ u ∈ A.filter nb, (E.filter fun e => e.1 = u ∨ e.2 = u).card :=
            card_nsmul_le_sum _ _ _ fun u hu => hmin u (mem_filter.mp hu).1
        _ = ∑ e ∈ E, ((A.filter nb).filter fun u => e.1 = u ∨ e.2 = u).card := by
            simp only [card_filter]
            exact sum_comm
        _ = ∑ e ∈ E.filter inA', ((A.filter nb).filter fun u => e.1 = u ∨ e.2 = u).card +
              ∑ e ∈ E.filter (fun e => ¬ inA' e),
                ((A.filter nb).filter fun u => e.1 = u ∨ e.2 = u).card :=
            (sum_filter_add_sum_filter_not E inA' _).symm
        _ ≤ 0 + ∑ _e ∈ E.filter (fun e => ¬ inA' e), 2 := by
            refine Nat.add_le_add (le_of_eq (sum_eq_zero fun e he => ?_))
              (sum_le_sum fun e _ => ?_)
            · rw [card_eq_zero, filter_eq_empty_iff]
              intro u hu h
              have hin : inA' e := (mem_filter.mp he).2
              rcases h with h | h
              · exact (mem_filter.mp hin.1).2 (h ▸ (mem_filter.mp hu).2)
              · exact (mem_filter.mp hin.2).2 (h ▸ (mem_filter.mp hu).2)
            · calc ((A.filter nb).filter fun u => e.1 = u ∨ e.2 = u).card
                  ≤ ({e.1, e.2} : Finset V).card := card_le_card fun u hu => by
                    rcases (mem_filter.mp hu).2 with h | h <;> simp [h.symm]
                _ ≤ 2 := card_le_two
        _ = 2 * (E.filter fun e => ¬ inA' e).card := by simp [mul_comm]
    refine ⟨insert v B', ?_, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | h
      · exact hvA
      · exact (mem_filter.mp (hB'A h)).1
    · rw [card_insert_of_notMem hvB', ← hcard]
      have h2 : 2 * (E.filter inA').card + (A.filter nb).card * (A.filter nb).card ≤
          2 * E.card + (A.filter nb).card := by
        have := Nat.mul_le_mul_left (A.filter nb).card hdegv
        nlinarith
      have := arith ((A.filter fun u => ¬ nb u).card) ((A.filter nb).card) (E.card)
        ((E.filter inA').card) (B'.card) (by positivity) (by positivity) (by positivity)
        (by positivity) (by exact_mod_cast hB'card) (by exact_mod_cast h2)
      exact_mod_cast this
    · intro e he h1 h2
      rcases mem_insert.mp h1 with h1v | h1B
      · rcases mem_insert.mp h2 with h2v | h2B
        · exact hE e he (h1v.trans h2v.symm)
        · have hmem : (v, e.2) ∈ E := by rw [← h1v]; exact he
          exact (mem_filter.mp (hB'A h2B)).2 (Or.inr (Or.inl hmem))
      · rcases mem_insert.mp h2 with h2v | h2B
        · have hmem : (e.1, v) ∈ E := by rw [← h2v]; exact he
          exact (mem_filter.mp (hB'A h1B)).2 (Or.inr (Or.inr hmem))
        · exact hB'ind e (mem_filter.mpr ⟨he, hB'A h1B, hB'A h2B⟩) h1B h2B

end TuranIS

namespace TuranAP

open Finset

theorem main (p : ℕ) (hp : p.Prime) [NeZero p] (k : ℕ) (hk : 2 ≤ k) (A : Finset (ZMod p)) :
    ∃ B ⊆ A, (∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ B) → d = 0) ∧
      A.card ^ 2 ≤ B.card * (univ.filter fun u : ZMod p × ZMod p =>
        ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hmemP : ∀ u : ZMod p × ZMod p,
      u ∈ (univ.filter fun u : ZMod p × ZMod p =>
        ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A) ↔
      ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A := by
    intro u
    simp only [mem_filter, mem_univ, true_and]
  generalize (univ.filter fun u : ZMod p × ZMod p =>
        ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A) = P at hmemP ⊢
  classical
  have hAP : A.card ≤ (P.filter (fun u => u.2 = 0)).card := by
    rw [← card_image_of_injective A (f := fun a : ZMod p => ((a, 0) : ZMod p × ZMod p))
      (fun a b h => (Prod.mk.inj h).1)]
    apply card_le_card
    intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    refine mem_filter.mpr ⟨(hmemP _).mpr fun i => ?_, rfl⟩
    simpa using ha
  have hsplit : (P.filter (fun u => u.2 = 0)).card + (P.filter (fun u => ¬ u.2 = 0)).card
      = P.card := card_filter_add_card_filter_not _
  rcases lt_or_ge k p with hkp | hpk
  · -- the main case: endpoints of progressions form a loopless symmetric graph
    obtain ⟨c, hcdef⟩ : ∃ c : ZMod p, c = ((k - 1 : ℕ) : ZMod p) := ⟨_, rfl⟩
    have hc : c ≠ 0 := by
      rw [hcdef, Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    obtain ⟨P', hP'def⟩ : ∃ P' : Finset (ZMod p × ZMod p),
        P' = P.filter (fun u => ¬ u.2 = 0) := ⟨_, rfl⟩
    rw [← hP'def] at hsplit
    have hmemP' : ∀ u : ZMod p × ZMod p,
        u ∈ P' ↔ (∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A) ∧ u.2 ≠ 0 := by
      intro u
      rw [hP'def, mem_filter, hmemP]
    obtain ⟨E0, hE0def⟩ : ∃ E0 : Finset (ZMod p × ZMod p),
        E0 = P'.image (fun u : ZMod p × ZMod p => (u.1, u.1 + c * u.2)) := ⟨_, rfl⟩
    have hmemE0 : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ A) → d ≠ 0 →
        (a, a + c * d) ∈ E0 := by
      intro a d h hd
      rw [hE0def]
      exact mem_image.mpr ⟨(a, d), (hmemP' _).mpr ⟨h, hd⟩, rfl⟩
    have hE0elim : ∀ e ∈ E0, ∃ a d : ZMod p,
        (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ A) ∧ d ≠ 0 ∧ e = (a, a + c * d) := by
      intro e he
      rw [hE0def] at he
      obtain ⟨u, hu, rfl⟩ := mem_image.mp he
      exact ⟨u.1, u.2, ((hmemP' u).mp hu).1, ((hmemP' u).mp hu).2, rfl⟩
    have hE0 : E0.card ≤ P'.card := by
      rw [hE0def]
      exact card_image_le
    have hloop : ∀ e ∈ E0, e.1 ≠ e.2 := by
      intro e he
      obtain ⟨a, d, -, hd, rfl⟩ := hE0elim e he
      intro h
      have h2 : a = a + c * d := h
      exact mul_ne_zero hc hd (by linear_combination -h2)
    have hsymm : ∀ e ∈ E0, (e.2, e.1) ∈ E0 := by
      intro e he
      obtain ⟨a, d, h, hd, rfl⟩ := hE0elim e he
      have key : (a + c * d, a + c * d + c * -d) ∈ E0 := by
        refine hmemE0 _ _ (fun i => ?_) (neg_ne_zero.mpr hd)
        have hilt := i.isLt
        have hi := h ⟨k - 1 - i.val, by omega⟩
        have hcast : ((k - 1 - i.val : ℕ) : ZMod p) = c - (i.val : ZMod p) := by
          rw [hcdef, Nat.cast_sub (by omega)]
        have e3 : a + c * d + (i.val : ZMod p) * -d
            = a + ((k - 1 - i.val : ℕ) : ZMod p) * d := by
          rw [hcast]
          ring
        rw [e3]
        exact hi
      have e2 : a + c * d + c * -d = a := by ring
      rw [e2] at key
      exact key
    obtain ⟨E, hEdef⟩ : ∃ E : Finset (ZMod p × ZMod p),
        E = E0.filter (fun e : ZMod p × ZMod p => e.1.val < e.2.val) := ⟨_, rfl⟩
    have hmemE : ∀ e : ZMod p × ZMod p, e ∈ E ↔ e ∈ E0 ∧ e.1.val < e.2.val := by
      intro e
      rw [hEdef, mem_filter]
    have h2E : 2 * E.card ≤ E0.card := by
      have hdisj : Disjoint E (E.image Prod.swap) := by
        rw [disjoint_left]
        intro e he he'
        obtain ⟨f, hf, rfl⟩ := mem_image.mp he'
        have h1 := ((hmemE _).mp he).2
        have h2 := ((hmemE _).mp hf).2
        simp only [Prod.fst_swap, Prod.snd_swap] at h1
        omega
      have hsub : E ∪ E.image Prod.swap ⊆ E0 := by
        intro e he
        rcases mem_union.mp he with h | h
        · exact ((hmemE _).mp h).1
        · obtain ⟨f, hf, rfl⟩ := mem_image.mp h
          exact hsymm f ((hmemE _).mp hf).1
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ Prod.swap_injective] at hle
      omega
    obtain ⟨B, hBA, hcard, hind⟩ := TuranIS.indep A.card (ZMod p) A E rfl
      (fun e he => hloop e ((hmemE e).mp he).1)
    refine ⟨B, hBA, ?_, ?_⟩
    · intro a d h
      by_contra hd
      have ha : a ∈ B := by
        have h0 := h ⟨0, by omega⟩
        simp only [Nat.cast_zero, zero_mul, add_zero] at h0
        exact h0
      have he : a + c * d ∈ B := by
        rw [hcdef]
        exact h ⟨k - 1, by omega⟩
      have hmem : (a, a + c * d) ∈ E0 := hmemE0 a d (fun i => hBA (h i)) hd
      have hne : a.val ≠ (a + c * d).val := fun hv => hloop _ hmem (ZMod.val_injective p hv)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hind (a, a + c * d) ((hmemE _).mpr ⟨hmem, hlt⟩) ha he
      · exact hind (a + c * d, a) ((hmemE _).mpr ⟨hsymm _ hmem, hgt⟩) he ha
    · calc A.card ^ 2 ≤ (A.card + 2 * E.card) * B.card := hcard
        _ ≤ P.card * B.card := Nat.mul_le_mul_right _ (by omega)
        _ = B.card * P.card := mul_comm _ _
  · -- a progression of nonzero step and length at least p covers everything
    have cover : ∀ a d : ZMod p, d ≠ 0 → (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ A) →
        ∀ y, y ∈ A := by
      intro a d hd h y
      have key := h ⟨((y - a) * d⁻¹).val, (ZMod.val_lt _).trans_le hpk⟩
      have e : a + (((y - a) * d⁻¹).val : ZMod p) * d = y := by
        rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hd]
        ring
      rw [← e]
      exact key
    by_cases hA : A = univ
    · refine ⟨{0}, by rw [hA]; exact subset_univ _, ?_, ?_⟩
      · intro a d h
        have h0 := h ⟨0, by omega⟩
        have h1 := h ⟨1, by omega⟩
        simp only [Nat.cast_zero, zero_mul, add_zero, mem_singleton] at h0
        simp only [Nat.cast_one, one_mul, mem_singleton] at h1
        rw [h0, zero_add] at h1
        exact h1
      · have hPu : P = univ := by
          ext u
          simp only [hmemP, hA, mem_univ, implies_true]
        rw [hPu, hA, card_singleton, one_mul, card_univ, card_univ, Fintype.card_prod, sq]
    · refine ⟨A, Subset.rfl, ?_, ?_⟩
      · intro a d h
        by_contra hd
        exact hA (eq_univ_iff_forall.mpr (cover a d hd h))
      · rw [sq]
        exact Nat.mul_le_mul_left _ (by omega)

end TuranAP

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3.H2 := by
  intro p hp k hk A
  exact @TuranAP.main p hp ⟨hp.ne_zero⟩ k hk A
