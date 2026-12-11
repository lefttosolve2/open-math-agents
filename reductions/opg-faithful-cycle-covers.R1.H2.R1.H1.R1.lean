import OMAReductions.R_opg_faithful_cycle_covers_R1_H2_R1

/-!
# Faithful covers by pairing edges within parallel classes

If no edge asks for more occurrences than all of its parallel companions
combined, each class can be covered by digons independently. We reuse the
pairing induction of @shc261392 in the parent reduction. With demands in
`{0, 2, 4}`, a class violating this condition contains a single positive edge
or contains exactly two positive edges of demands 4 and 2.
-/

open private OMA.R_opg_faithful_cycle_covers_R1_H2_R1.realize_pairs from
  OMAReductions.R_opg_faithful_cycle_covers_R1_H2_R1

namespace OMA.R_opg_faithful_cycle_covers_R1_H2_R1_H1_R1

open Finset OMA.S_opg_faithful_cycle_covers

private def Remaining (shape : ∀ {V E : Type}, (E → Sym2 V) → (E → ℤ) → Prop) : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    3 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
    ∀ p : E → ℤ, Admissible ends p → (∀ e, Even (p e)) →
    (∃ e, p e ≠ 2) →
    ¬ (∀ t : ℕ, IsEven ends (univ.filter fun e => 2 * ((t : ℤ) + 1) ≤ p e)) →
    (∀ e : E, p e ≤ 4) → shape ends p →
    ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e

/-- A class contains exactly one positive-demand edge. -/
def H1 : Prop := Remaining fun ends p =>
  ∃ e, 0 < p e ∧ ∀ f, ends f = ends e → f ≠ e → p f = 0

/-- A class contains exactly two positive-demand edges, with unequal demands. -/
def H2 : Prop := Remaining fun ends p =>
  ∃ e f, ends f = ends e ∧ p e = 4 ∧ p f = 2 ∧
    ∀ g, ends g = ends e → g ≠ e → g ≠ f → p g = 0

section

variable {V E : Type} [DecidableEq V] [DecidableEq E]

private def demand (ends : E → Sym2 V) (p : E → ℤ) (z : Sym2 V) (e : E) : ℤ :=
  if ends e = z then p e else 0

private theorem digon (ends : E → Sym2 V) {e f : E} (hef : e ≠ f) (h : ends e = ends f) :
    IsCycle ends ({e, f} : Finset E) := by
  have allAt (v : V) (hv : v ∈ ends e) (S : Finset E) (hS : S ⊆ {e, f}) :
      (S.filter fun x => v ∈ ends x) = S := by
    apply filter_true_of_mem
    intro x hx
    rcases mem_insert.mp (hS hx) with rfl | hx
    · exact hv
    · rwa [mem_singleton.mp hx, ← h]
  refine ⟨⟨e, mem_insert_self _ _⟩, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ ends e
    · rw [allAt v hv _ Subset.rfl, card_pair hef]
      exact ⟨1, rfl⟩
    · have hnone : ({e, f} : Finset E).filter (fun x => v ∈ ends x) = ∅ := by
        apply filter_false_of_mem
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hv
        · rwa [mem_singleton.mp hx, ← h]
      simp [hnone]
  · intro S hS hnon hev
    have hm : ∃ v : V, v ∈ ends e := by
      induction ends e using Sym2.ind with
      | h a b => exact ⟨a, Sym2.mem_iff.mpr (Or.inl rfl)⟩
    obtain ⟨v, hv⟩ := hm
    have hp := card_pos.mpr hnon
    have hle := card_le_card hS
    rw [card_pair hef] at hle
    obtain ⟨k, hk⟩ := hev v
    rw [allAt v hv S hS] at hk
    apply eq_of_subset_of_card_le hS
    rw [card_pair hef]
    omega

variable [Fintype E]

private theorem balanced_cover [Fintype V] (ends : E → Sym2 V) (p : E → ℤ)
    (hp : ∀ e, 0 ≤ p e) (hev : ∀ e, Even (p e))
    (hbal : ∀ e, 2 * p e ≤ ∑ f, demand ends p (ends e) f) :
    ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e := by
  classical
  have classes (z : Sym2 V) : ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = demand ends p z e := by
    let q (e : E) := (demand ends p z e).toNat
    have hd (e : E) : 0 ≤ demand ends p z e := by
      simp only [demand]
      split <;> simp [hp]
    have hc (e : E) : (q e : ℤ) = demand ends p z e := Int.toNat_of_nonneg (hd e)
    have hsum : (((∑ e, q e) : ℕ) : ℤ) = ∑ e, demand ends p z e := by
      simp only [Nat.cast_sum, hc]
    have hv (e : E) : Even (q e) := by
      have he : Even (demand ends p z e) := by
        simp only [demand]
        split <;> simp [hev]
      obtain ⟨k, hk⟩ := he
      have hq := hc e
      have hk0 : 0 ≤ k := by omega
      exact ⟨k.toNat, by omega⟩
    have hmod : (∑ e, q e) % 2 = 0 := by
      have hs (S : Finset E) : Even (∑ e ∈ S, q e) := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert e S he ih =>
          rw [sum_insert he]
          exact (hv e).add ih
      exact Nat.even_iff.mp (hs univ)
    have hq (e : E) : 2 * q e ≤ ∑ f, q f := by
      by_cases he : ends e = z
      · have h := hbal e
        rw [he, ← hsum] at h
        have hc' := hc e
        simp [demand, he] at hc'
        omega
      · simp [q, demand, he]
    obtain ⟨L, pairs, cnt⟩ :=
      OMA.R_opg_faithful_cycle_covers_R1_H2_R1.realize_pairs _ q rfl hmod hq
    have hz (C : Finset E) (hC : C ∈ L) (e : E) (he : e ∈ C) : ends e = z := by
      have hm : C ∈ L.filter (fun D => e ∈ D) := Multiset.mem_filter.mpr ⟨hC, he⟩
      have hpos : 0 < (L.filter fun D => e ∈ D).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨C, hm⟩
      rw [cnt] at hpos
      by_contra h
      simp [q, demand, h] at hpos
    refine ⟨L, ?_, fun e => (congrArg (fun n : ℕ => (n : ℤ)) (cnt e)).trans (hc e)⟩
    intro C hC
    obtain ⟨e, f, hef, rfl⟩ := pairs C hC
    exact digon ends hef ((hz _ hC e (by simp)).trans (hz _ hC f (by simp)).symm)
  have combine (S : Finset (Sym2 V)) : ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = if ends e ∈ S then p e else 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert z S hz ih =>
      obtain ⟨L, hL, cntL⟩ := ih
      obtain ⟨M, hM, cntM⟩ := classes z
      refine ⟨L + M, ?_, ?_⟩
      · intro C hC
        exact (Multiset.mem_add.mp hC).elim (hL C) (hM C)
      · intro e
        rw [Multiset.filter_add, Multiset.card_add, Nat.cast_add, cntL, cntM]
        by_cases he : ends e = z
        · simp [demand, he, hz]
        · simp [demand, he]
  obtain ⟨L, hL, cnt⟩ := combine univ
  exact ⟨L, hL, fun e => by simpa using cnt e⟩

private theorem deficient_shape (ends : E → Sym2 V) (p : E → ℤ) (hp : ∀ e, 0 ≤ p e)
    (hev : ∀ e, Even (p e)) (h4 : ∀ e, p e ≤ 4) {e : E}
    (hbad : (∑ f, demand ends p (ends e) f) < 2 * p e) :
    (0 < p e ∧ ∀ f, ends f = ends e → f ≠ e → p f = 0) ∨
    (∃ f, ends f = ends e ∧ p e = 4 ∧ p f = 2 ∧
      ∀ g, ends g = ends e → g ≠ e → g ≠ f → p g = 0) := by
  classical
  let q := demand ends p (ends e)
  let R := (univ : Finset E).erase e
  have hq (f : E) : 0 ≤ q f := by
    simp only [q, demand]
    split <;> simp [hp]
  have hsum : (∑ f ∈ R, q f) + p e = ∑ f, q f := by
    have heq : q e = p e := if_pos rfl
    rw [← heq]
    exact sum_erase_add univ q (mem_univ e)
  have hsmall : ∑ f ∈ R, q f < p e := by
    change (∑ f, q f) < 2 * p e at hbad
    omega
  have hpos : 0 < p e := (sum_nonneg fun f _ => hq f).trans_lt hsmall
  have values (f : E) : p f = 0 ∨ p f = 2 ∨ p f = 4 := by
    obtain ⟨k, hk⟩ := hev f
    have := hp f
    have := h4 f
    omega
  by_cases hsingle : ∀ f, ends f = ends e → f ≠ e → p f = 0
  · exact Or.inl ⟨hpos, hsingle⟩
  push Not at hsingle
  obtain ⟨f, hf, hfe, hfp⟩ := hsingle
  have hfR : f ∈ R := mem_erase.mpr ⟨hfe, mem_univ f⟩
  have hqf : q f = p f := if_pos hf
  have hqle := single_le_sum (f := q) (fun a _ => hq a) hfR
  have hve := values e
  have hvf := values f
  have he4 : p e = 4 := by omega
  have hf2 : p f = 2 := by omega
  refine Or.inr ⟨f, hf, he4, hf2, ?_⟩
  intro g hg hge hgf
  by_contra hgp
  have hg2 : 2 ≤ p g := by have := values g; omega
  have hqg : q g = p g := if_pos hg
  have hsub : ({f, g} : Finset E) ⊆ R := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hfR
    · exact mem_erase.mpr ⟨(mem_singleton.mp ha).symm ▸ hge, mem_univ _⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := q) hsub (fun a _ _ => hq a)
  rw [sum_pair hgf.symm, hqf, hqg] at hle
  omega

end

theorem main : H1 → H2 → OMA.R_opg_faithful_cycle_covers_R1_H2_R1.H1 := by
  intro h1 h2 V E _ _ _ _ ends hV hdiag p hadm hev hnot2 hlevels h4
  classical
  by_cases hb : ∀ e, 2 * p e ≤ ∑ f, demand ends p (ends e) f
  · exact balanced_cover ends p hadm.1 hev hb
  push Not at hb
  obtain ⟨e, he⟩ := hb
  rcases deficient_shape ends p hadm.1 hev h4 he with hsingle | hmixed
  · exact h1 V E ends hV hdiag p hadm hev hnot2 hlevels h4 ⟨e, hsingle⟩
  · obtain ⟨f, hf⟩ := hmixed
    exact h2 V E ends hV hdiag p hadm hev hnot2 hlevels h4 ⟨e, f, hf⟩

end OMA.R_opg_faithful_cycle_covers_R1_H2_R1_H1_R1
