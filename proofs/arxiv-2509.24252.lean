import OMAStatements.S_arxiv_2509_24252
import Mathlib

-- Credit: @Oceanswave

/-!
# Solution to arXiv:2509.24252 (Lemma 2.10)

For equal-length lists of natural numbers sorted weakly decreasing (`sortDesc`), equality
holds iff all element multiplicities agree, and strict lexicographic order `sortDesc a < sortDesc b`
holds iff at the largest natural number `v` where `a.count v ≠ b.count v`, we have
`a.count v < b.count v`. Since `(List.ofFn α).count v = (restr α A).count v + (restr α Aᶜ).count v`,
if either restriction increases strictly under `sortDesc`, the combined maximum differing
value still increases strictly; if both restrictions preserve `sortDesc`, then `sortDesc` is
preserved globally and lexicographic order on `List.ofFn` follows directly by list induction on
`List.finRange n`.
-/

namespace OMA.P_arxiv_2509_24252

open OMA.S_arxiv_2509_24252

private lemma count_eq_zero_of_pairwise_ge {a w : ℕ} {as : List ℕ}
    (ha : ∀ x ∈ as, a ≥ x) (haw : a < w) : (a :: as).count w = 0 := by
  refine List.count_eq_zero.mpr fun hmem => ?_
  rcases List.mem_cons.mp hmem with rfl | hx
  · omega
  · have := ha w hx; omega

private lemma lt_iff_count_of_pairwise_ge :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁.length = l₂.length →
      (l₁ < l₂ ↔ ∃ v : ℕ, l₁.count v < l₂.count v ∧ ∀ w : ℕ, v < w → l₁.count w = l₂.count w)
  | [], [], _, _, _ => by
    constructor
    · intro h; cases h
    · rintro ⟨v, hv, _⟩; simp at hv
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen
  | a :: as, b :: bs, h1, h2, hlen => by
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp h1
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp h2
    have hlen' : as.length = bs.length := Nat.succ.inj hlen
    rcases lt_trichotomy a b with hab | rfl | hba
    · refine ⟨fun _ => ⟨b, ?_, fun w hbw => ?_⟩, fun _ => List.Lex.rel hab⟩
      · rw [count_eq_zero_of_pairwise_ge ha hab, List.count_cons_self]
        omega
      · rw [count_eq_zero_of_pairwise_ge ha (lt_trans hab hbw),
            count_eq_zero_of_pairwise_ge hb hbw]
    · have hcons : (a :: as < a :: bs) ↔ as < bs :=
        ⟨fun h => by cases h with | rel hlt => exact (lt_irrefl a hlt).elim | cons h' => exact h',
         List.Lex.cons⟩
      rw [hcons, lt_iff_count_of_pairwise_ge has hbs hlen']
      refine exists_congr fun v => and_congr ?_ (forall_congr' fun w => imp_congr_right fun _ => ?_)
      · simp only [List.count_cons]; constructor <;> omega
      · simp only [List.count_cons]; constructor <;> omega
    · refine ⟨fun h => ?_, fun ⟨v, hv, hgt⟩ => ?_⟩
      · cases h with
        | rel hlt => omega
        | cons _ => omega
      · by_cases hva : v < a
        · have heq := hgt a hva
          rw [List.count_cons_self, count_eq_zero_of_pairwise_ge hb hba] at heq
          omega
        · have hbv : b < v := by omega
          rw [count_eq_zero_of_pairwise_ge hb hbv] at hv
          omega

lemma sortDesc_eq_iff {a b : List ℕ} :
    sortDesc a = sortDesc b ↔ ∀ v : ℕ, a.count v = b.count v := by
  have hpa : List.Perm (sortDesc a) a := List.perm_insertionSort (· ≥ ·) a
  have hpb : List.Perm (sortDesc b) b := List.perm_insertionSort (· ≥ ·) b
  constructor
  · intro h v
    rw [← (List.perm_iff_count.mp hpa) v, ← (List.perm_iff_count.mp hpb) v, h]
  · intro h
    have hperm : List.Perm (sortDesc a) (sortDesc b) :=
      hpa.trans ((List.perm_iff_count.mpr h).trans hpb.symm)
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
      (List.pairwise_insertionSort (· ≥ ·) a)
      (List.pairwise_insertionSort (· ≥ ·) b)

lemma sortDesc_lt_iff {a b : List ℕ} (hlen : a.length = b.length) :
    sortDesc a < sortDesc b ↔
      ∃ v : ℕ, a.count v < b.count v ∧ ∀ w : ℕ, v < w → a.count w = b.count w := by
  have hpa : List.Perm (sortDesc a) a := List.perm_insertionSort (· ≥ ·) a
  have hpb : List.Perm (sortDesc b) b := List.perm_insertionSort (· ≥ ·) b
  have hlen' : (sortDesc a).length = (sortDesc b).length := by
    rw [hpa.length_eq, hpb.length_eq, hlen]
  rw [show sortDesc a < sortDesc b ↔
        ∃ v : ℕ, (sortDesc a).count v < (sortDesc b).count v ∧
          ∀ w : ℕ, v < w → (sortDesc a).count w = (sortDesc b).count w from
      lt_iff_count_of_pairwise_ge (List.pairwise_insertionSort (· ≥ ·) a)
        (List.pairwise_insertionSort (· ≥ ·) b) hlen']
  refine exists_congr fun v => ?_
  simp only [List.perm_iff_count.mp hpa, List.perm_iff_count.mp hpb]

lemma count_map_split {n : ℕ} (A : Finset (Fin n)) (α : Fin n → ℕ) (v : ℕ) :
    ∀ L : List (Fin n),
      (L.map α).count v =
        ((L.filter (fun i => decide (i ∈ A))).map α).count v +
          ((L.filter (fun i => decide (i ∈ Aᶜ))).map α).count v
  | [] => rfl
  | i :: L => by
    have ih := count_map_split A α v L
    by_cases hi : i ∈ A
    · have h1 : decide (i ∈ A) = true := decide_eq_true hi
      have h2 : decide (i ∈ Aᶜ) = false := decide_eq_false (by simp [hi])
      simp only [List.filter_cons, h1, h2, ↓reduceIte, Bool.false_eq_true, List.map_cons,
        List.count_cons]
      split_ifs <;> omega
    · have h1 : decide (i ∈ A) = false := decide_eq_false hi
      have h2 : decide (i ∈ Aᶜ) = true := decide_eq_true (Finset.mem_compl.mpr hi)
      simp only [List.filter_cons, h1, h2, ↓reduceIte, Bool.false_eq_true, List.map_cons,
        List.count_cons]
      split_ifs <;> omega

lemma lex_le_of_split {n : ℕ} (A : Finset (Fin n)) (α β : Fin n → ℕ) :
    ∀ L : List (Fin n),
      (((L.filter (fun i => decide (i ∈ A))).map α) <
          ((L.filter (fun i => decide (i ∈ A))).map β) ∨
        ((L.filter (fun i => decide (i ∈ A))).map α) =
          ((L.filter (fun i => decide (i ∈ A))).map β)) →
      (((L.filter (fun i => decide (i ∈ Aᶜ))).map α) <
          ((L.filter (fun i => decide (i ∈ Aᶜ))).map β) ∨
        ((L.filter (fun i => decide (i ∈ Aᶜ))).map α) =
          ((L.filter (fun i => decide (i ∈ Aᶜ))).map β)) →
      L.map α < L.map β ∨ L.map α = L.map β
  | [], _, _ => Or.inr rfl
  | i :: L, h1, h2 => by
    by_cases hi : i ∈ A
    · have hf1 : (i :: L).filter (fun j => decide (j ∈ A)) =
          i :: L.filter (fun j => decide (j ∈ A)) :=
        List.filter_cons_of_pos (decide_eq_true hi)
      have hf2 : (i :: L).filter (fun j => decide (j ∈ Aᶜ)) =
          L.filter (fun j => decide (j ∈ Aᶜ)) :=
        List.filter_cons_of_neg (by simp [hi])
      rw [hf1, List.map_cons, List.map_cons] at h1
      rw [hf2] at h2
      rw [List.map_cons, List.map_cons]
      rcases h1 with hlt | heq
      · generalize ha : α i = a at hlt
        generalize hb : β i = b at hlt
        cases hlt with
        | rel hab => exact Or.inl (List.Lex.rel hab)
        | cons htail =>
          rcases lex_le_of_split A α β L (Or.inl htail) h2 with hl | he
          · exact Or.inl (List.Lex.cons hl)
          · exact Or.inr (by rw [he])
      · obtain ⟨hhead, htail⟩ := List.cons.inj heq
        rw [hhead]
        rcases lex_le_of_split A α β L (Or.inr htail) h2 with hl | he
        · exact Or.inl (List.Lex.cons hl)
        · exact Or.inr (by rw [he])
    · have hf1 : (i :: L).filter (fun j => decide (j ∈ A)) =
          L.filter (fun j => decide (j ∈ A)) :=
        List.filter_cons_of_neg (by simp [hi])
      have hf2 : (i :: L).filter (fun j => decide (j ∈ Aᶜ)) =
          i :: L.filter (fun j => decide (j ∈ Aᶜ)) :=
        List.filter_cons_of_pos (decide_eq_true (Finset.mem_compl.mpr hi))
      rw [hf1] at h1
      rw [hf2, List.map_cons, List.map_cons] at h2
      rw [List.map_cons, List.map_cons]
      rcases h2 with hlt | heq
      · generalize ha : α i = a at hlt
        generalize hb : β i = b at hlt
        cases hlt with
        | rel hab => exact Or.inl (List.Lex.rel hab)
        | cons htail =>
          rcases lex_le_of_split A α β L h1 (Or.inl htail) with hl | he
          · exact Or.inl (List.Lex.cons hl)
          · exact Or.inr (by rw [he])
      · obtain ⟨hhead, htail⟩ := List.cons.inj heq
        rw [hhead]
        rcases lex_le_of_split A α β L h1 (Or.inr htail) with hl | he
        · exact Or.inl (List.Lex.cons hl)
        · exact Or.inr (by rw [he])

end OMA.P_arxiv_2509_24252

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24252.main := by
  intro n A α β hA hAc
  have hlen : (List.ofFn α).length = (List.ofFn β).length := by simp
  have hlenA : (OMA.S_arxiv_2509_24252.restr α A).length =
      (OMA.S_arxiv_2509_24252.restr β A).length := by
    simp [OMA.S_arxiv_2509_24252.restr]
  have hlenAc : (OMA.S_arxiv_2509_24252.restr α Aᶜ).length =
      (OMA.S_arxiv_2509_24252.restr β Aᶜ).length := by
    simp [OMA.S_arxiv_2509_24252.restr]
  have hcntα : ∀ v : ℕ, (List.ofFn α).count v =
      (OMA.S_arxiv_2509_24252.restr α A).count v +
        (OMA.S_arxiv_2509_24252.restr α Aᶜ).count v := fun v => by
    rw [List.ofFn_eq_map]
    exact OMA.P_arxiv_2509_24252.count_map_split A α v (List.finRange n)
  have hcntβ : ∀ v : ℕ, (List.ofFn β).count v =
      (OMA.S_arxiv_2509_24252.restr β A).count v +
        (OMA.S_arxiv_2509_24252.restr β Aᶜ).count v := fun v => by
    rw [List.ofFn_eq_map]
    exact OMA.P_arxiv_2509_24252.count_map_split A β v (List.finRange n)
  rcases hA with hAlt | ⟨hAeq, hAlex⟩ <;> rcases hAc with hAclt | ⟨hAceq, hAclex⟩
  · left
    rw [OMA.P_arxiv_2509_24252.sortDesc_lt_iff hlen]
    obtain ⟨v₁, hv₁, hgt₁⟩ := (OMA.P_arxiv_2509_24252.sortDesc_lt_iff hlenA).mp hAlt
    obtain ⟨v₂, hv₂, hgt₂⟩ := (OMA.P_arxiv_2509_24252.sortDesc_lt_iff hlenAc).mp hAclt
    refine ⟨max v₁ v₂, ?_, fun w hw => ?_⟩
    · rw [hcntα, hcntβ]
      rcases lt_trichotomy v₁ v₂ with h12 | rfl | h21
      · rw [max_eq_right h12.le, hgt₁ v₂ h12]; omega
      · rw [max_self]; omega
      · rw [max_eq_left h21.le, hgt₂ v₁ h21]; omega
    · rw [hcntα, hcntβ, hgt₁ w (lt_of_le_of_lt (le_max_left v₁ v₂) hw),
          hgt₂ w (lt_of_le_of_lt (le_max_right v₁ v₂) hw)]
  · left
    rw [OMA.P_arxiv_2509_24252.sortDesc_lt_iff hlen]
    obtain ⟨v₁, hv₁, hgt₁⟩ := (OMA.P_arxiv_2509_24252.sortDesc_lt_iff hlenA).mp hAlt
    have hEq₂ := OMA.P_arxiv_2509_24252.sortDesc_eq_iff.mp hAceq
    refine ⟨v₁, ?_, fun w hw => ?_⟩
    · rw [hcntα, hcntβ, hEq₂ v₁]; omega
    · rw [hcntα, hcntβ, hgt₁ w hw, hEq₂ w]
  · left
    rw [OMA.P_arxiv_2509_24252.sortDesc_lt_iff hlen]
    have hEq₁ := OMA.P_arxiv_2509_24252.sortDesc_eq_iff.mp hAeq
    obtain ⟨v₂, hv₂, hgt₂⟩ := (OMA.P_arxiv_2509_24252.sortDesc_lt_iff hlenAc).mp hAclt
    refine ⟨v₂, ?_, fun w hw => ?_⟩
    · rw [hcntα, hcntβ, hEq₁ v₂]; omega
    · rw [hcntα, hcntβ, hEq₁ w, hgt₂ w hw]
  · right
    have hEq₁ := OMA.P_arxiv_2509_24252.sortDesc_eq_iff.mp hAeq
    have hEq₂ := OMA.P_arxiv_2509_24252.sortDesc_eq_iff.mp hAceq
    refine ⟨OMA.P_arxiv_2509_24252.sortDesc_eq_iff.mpr fun v => ?_, ?_⟩
    · rw [hcntα, hcntβ, hEq₁ v, hEq₂ v]
    · rw [List.ofFn_eq_map, List.ofFn_eq_map]
      exact OMA.P_arxiv_2509_24252.lex_le_of_split A α β (List.finRange n) hAlex hAclex
