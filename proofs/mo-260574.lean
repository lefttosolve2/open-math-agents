import OMAStatements.S_mo_260574

open Finset
open OMA.S_mo_260574

namespace Mo260574

/-! ### Part 1: Exact periodic P-position predicate on `(a, b, c)` -/

private def normA (a : ℕ) : ℕ := if a < 8 then a else 8 + a % 2
private def normB (b : ℕ) : ℕ := if b < 6 then b else 6 + b % 2
private def normC (c : ℕ) : ℕ := if c < 4 then c else 4 + c % 2

private def isExc (a b c : ℕ) : Bool :=
  match a with
  | 0 => b % 2 == 1 && c ≤ 1
  | 1 => b % 2 == 0 && c ≤ 1
  | 2 => (b == 0 && c ≤ 2) || (b == 1 && c == 1) || (2 ≤ b && b % 2 == 0 && c == 0)
  | 3 => (b == 0 && c == 1) || (b == 1 && c ≤ 2) || (b == 2 && c == 1) || (3 ≤ b && b % 2 == 1 && c == 0)
  | 4 => ((b == 1 || b == 3) && c ≤ 1) || (b == 2 && c == 0)
  | 5 => (b == 0 || b == 2 || b == 4) && c ≤ 1
  | 6 => b + c ≤ 2
  | 7 => (b == 0 && c == 1) || (b == 1 && c ≤ 2) || (b == 2 && c == 1) || (b == 3 && c == 0)
  | 8 => b + c ≤ 2
  | 9 => b + c ≤ 3
  | _ => false

private def isP (a b c : ℕ) : Bool :=
  let na := normA a
  let nb := normB b
  let nc := normC c
  ((na + nb + nc) % 2 == 0) != isExc na nb nc

private def hasPMove (a b c : ℕ) : Bool :=
  (2 ≤ a && isP (a - 2) (b + 1) c) ||
  (1 ≤ a && 1 ≤ b && isP (a - 1) (b - 1) (c + 1)) ||
  (1 ≤ a && 1 ≤ c && isP (a - 1) b c) ||
  (2 ≤ b && isP a (b - 2) (c + 1)) ||
  (1 ≤ b && 1 ≤ c && isP a (b - 1) c) ||
  (1 ≤ c && isP a b (c - 1))

private lemma normA_sub_two {a : ℕ} (ha : 10 ≤ a) : normA (a - 2) = normA a := by
  unfold normA; split_ifs <;> omega

private lemma normB_sub_two {b : ℕ} (hb : 8 ≤ b) : normB (b - 2) = normB b := by
  unfold normB; split_ifs <;> omega

private lemma normC_sub_two {c : ℕ} (hc : 6 ≤ c) : normC (c - 2) = normC c := by
  unfold normC; split_ifs <;> omega

private lemma isP_sub_a {a b c : ℕ} (ha : 10 ≤ a) : isP (a - 2) b c = isP a b c := by
  simp only [isP, normA_sub_two ha]

private lemma isP_sub_b {a b c : ℕ} (hb : 8 ≤ b) : isP a (b - 2) c = isP a b c := by
  simp only [isP, normB_sub_two hb]

private lemma isP_sub_c {a b c : ℕ} (hc : 6 ≤ c) : isP a b (c - 2) = isP a b c := by
  simp only [isP, normC_sub_two hc]

private lemma hasPMove_sub_a {a b c : ℕ} (ha : 12 ≤ a) :
    hasPMove (a - 2) b c = hasPMove a b c := by
  have h1 : 2 ≤ a := by omega
  have h2 : 1 ≤ a := by omega
  have h3 : 2 ≤ a - 2 := by omega
  have h4 : 1 ≤ a - 2 := by omega
  have ha0 : 10 ≤ a := by omega
  have ha1 : 10 ≤ a - 1 := by omega
  have ha2 : 10 ≤ a - 2 := by omega
  have e2 : a - 2 - 1 = (a - 1) - 2 := by omega
  simp only [hasPMove, h1, h2, h3, h4, decide_true, Bool.true_and, e2,
    isP_sub_a ha2, isP_sub_a ha1, isP_sub_a ha0]

private lemma hasPMove_sub_b {a b c : ℕ} (hb : 10 ≤ b) :
    hasPMove a (b - 2) c = hasPMove a b c := by
  have h1 : 2 ≤ b := by omega
  have h2 : 1 ≤ b := by omega
  have h3 : 2 ≤ b - 2 := by omega
  have h4 : 1 ≤ b - 2 := by omega
  have hb0 : 8 ≤ b := by omega
  have hb1 : 8 ≤ b - 1 := by omega
  have hb2 : 8 ≤ b - 2 := by omega
  have hbp : 8 ≤ b + 1 := by omega
  have e1 : b - 2 + 1 = (b + 1) - 2 := by omega
  have e2 : b - 2 - 1 = (b - 1) - 2 := by omega
  simp only [hasPMove, h1, h2, h3, h4, decide_true, Bool.true_and, Bool.and_true, e1, e2,
    isP_sub_b hbp, isP_sub_b hb1, isP_sub_b hb0, isP_sub_b hb2]

private lemma hasPMove_sub_c {a b c : ℕ} (hc : 8 ≤ c) :
    hasPMove a b (c - 2) = hasPMove a b c := by
  have h1 : 1 ≤ c := by omega
  have h2 : 1 ≤ c - 2 := by omega
  have hc0 : 6 ≤ c := by omega
  have hc1 : 6 ≤ c - 1 := by omega
  have hcp : 6 ≤ c + 1 := by omega
  have e1 : c - 2 + 1 = (c + 1) - 2 := by omega
  have e2 : c - 2 - 1 = (c - 1) - 2 := by omega
  simp only [hasPMove, h1, h2, decide_true, Bool.true_and, Bool.and_true, e1, e2,
    isP_sub_c hc0, isP_sub_c hcp, isP_sub_c hc1]

private lemma isP_spec_fin :
    ∀ a : Fin 12, ∀ b : Fin 10, ∀ c : Fin 8,
      isP a.1 b.1 c.1 = !hasPMove a.1 b.1 c.1 := by
  decide

private lemma isP_spec (a b c : ℕ) : isP a b c = !hasPMove a b c := by
  suffices h : ∀ s a b c, a + b + c = s → isP a b c = !hasPMove a b c from h _ a b c rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b c hs
    by_cases ha : 12 ≤ a
    · rw [← isP_sub_a (by omega), ← hasPMove_sub_a ha]
      exact ih (a - 2 + b + c) (by omega) (a - 2) b c rfl
    · by_cases hb : 10 ≤ b
      · rw [← isP_sub_b (by omega), ← hasPMove_sub_b hb]
        exact ih (a + (b - 2) + c) (by omega) a (b - 2) c rfl
      · by_cases hc : 8 ≤ c
        · rw [← isP_sub_c (by omega), ← hasPMove_sub_c hc]
          exact ih (a + b + (c - 2)) (by omega) a b (c - 2) rfl
        · exact isP_spec_fin ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩

private lemma isP_4m1 (m : ℕ) : isP (4 * m + 1) 0 0 = true := by
  rcases m with _ | _ | m
  · rfl
  · rfl
  · have h : normA (4 * (m + 2) + 1) = 9 := by unfold normA; split_ifs <;> omega
    simp only [isP, h]; rfl

private lemma isP_4m2 (m : ℕ) : isP (4 * m + 2) 0 0 = false := by
  rcases m with _ | _ | m
  · rfl
  · rfl
  · have h : normA (4 * (m + 2) + 2) = 8 := by unfold normA; split_ifs <;> omega
    simp only [isP, h]; rfl

/-! ### Part 2: Degree invariants and transition formulas -/

private def deg {n : ℕ} (E : Finset (Sym2 (Fin n))) (v : Fin n) : ℕ :=
  (E.filter fun e => v ∈ e).card

private def NoDiag {n : ℕ} (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ e ∈ E, ¬ e.IsDiag

private def V0 {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  univ.filter fun v => deg E v = 0

private def D1 {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  univ.filter fun v => deg E v = 1

private def K2 {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  E.filter fun e => ∀ v ∈ e, deg E v = 1

private def V1 {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  univ.filter fun v => ∃ e ∈ K2 E, v ∈ e

private def V2 {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  D1 E \ V1 E

private def cA {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ := (V0 E).card
private def cB {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ := (K2 E).card
private def cC {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ := (V2 E).card / 2

private lemma eq_mk_of_mem {α : Type*} {e : Sym2 α} {u v : α}
    (huv : u ≠ v) (hu : u ∈ e) (hv : v ∈ e) : e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl huv

private lemma sum_mem_edge {n : ℕ} {e : Sym2 (Fin n)} (hd : ¬ e.IsDiag) :
    (∑ v : Fin n, if v ∈ e then (1 : ℕ) else 0) = 2 := by
  induction e using Sym2.ind with
  | _ u w =>
    rw [Sym2.mk_isDiag_iff] at hd
    have hset : (univ.filter fun v : Fin n => v ∈ s(u, w)) = {u, w} := by
      ext v; simp [Sym2.mem_iff]
    rw [← Finset.card_filter, hset, Finset.card_pair hd]

private lemma deg_insert {n : ℕ} (E : Finset (Sym2 (Fin n))) {u v : Fin n}
    (huv : u ≠ v) (hne : s(u, v) ∉ E) (x : Fin n) :
    deg (insert s(u, v) E) x = deg E x + (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  unfold deg
  rw [Finset.filter_insert]
  by_cases hxu : x = u
  · subst hxu
    have hmem : x ∈ s(x, v) := by simp
    have hnot : s(x, v) ∉ E.filter fun e => x ∈ e := by simp [hne]
    simp [hmem, hnot, huv]
  · by_cases hxv : x = v
    · subst hxv
      have hmem : x ∈ s(u, x) := by simp
      have hnot : s(u, x) ∉ E.filter fun e => x ∈ e := by simp [hne]
      simp [hmem, hnot, hxu]
    · have hmem : x ∉ s(u, v) := by simp [Sym2.mem_iff, hxu, hxv]
      simp [hmem, hxu, hxv]

private lemma degOK_insert_iff {n : ℕ} {E : Finset (Sym2 (Fin n))} (hE : DegOK E)
    {u v : Fin n} (huv : u ≠ v) (hne : s(u, v) ∉ E) :
    DegOK (insert s(u, v) E) ↔ deg E u ≤ 1 ∧ deg E v ≤ 1 := by
  constructor
  · intro h
    have hu := h u; have hv := h v
    change deg (insert s(u, v) E) u ≤ 2 at hu
    change deg (insert s(u, v) E) v ≤ 2 at hv
    rw [deg_insert E huv hne u] at hu
    rw [deg_insert E huv hne v] at hv
    simp [huv, huv.symm] at hu hv
    exact ⟨by omega, by omega⟩
  · rintro ⟨hu, hv⟩ x
    change deg (insert s(u, v) E) x ≤ 2
    rw [deg_insert E huv hne x]
    have hx : deg E x ≤ 2 := hE x
    by_cases hxu : x = u
    · subst hxu; simp [huv]; omega
    · by_cases hxv : x = v
      · subst hxv; simp [hxu]; omega
      · simp [hxu, hxv, hx]

private lemma sum_deg {n : ℕ} {E : Finset (Sym2 (Fin n))} (hd : NoDiag E) :
    (∑ v : Fin n, deg E v) = 2 * E.card := by
  calc
    (∑ v : Fin n, deg E v)
        = ∑ v : Fin n, ∑ e ∈ E, if v ∈ e then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [deg, Finset.card_filter]
    _ = ∑ e ∈ E, ∑ v : Fin n, if v ∈ e then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ e ∈ E, 2 := Finset.sum_congr rfl fun e he => sum_mem_edge (hd e he)
    _ = 2 * E.card := by simp [mul_comm]

private lemma unique_edge_of_deg_eq_one {n : ℕ} {E : Finset (Sym2 (Fin n))} {v : Fin n}
    (hv : deg E v = 1) {e₁ e₂ : Sym2 (Fin n)} (h1 : e₁ ∈ E) (h2 : e₂ ∈ E)
    (hv1 : v ∈ e₁) (hv2 : v ∈ e₂) : e₁ = e₂ := by
  have hle : (E.filter fun e => v ∈ e).card ≤ 1 := by rw [← deg, hv]
  exact Finset.card_le_one.mp hle e₁ (mem_filter.mpr ⟨h1, hv1⟩) e₂ (mem_filter.mpr ⟨h2, hv2⟩)

private lemma V1_subset_D1 {n : ℕ} (E : Finset (Sym2 (Fin n))) : V1 E ⊆ D1 E := by
  intro v hv
  simp only [V1, K2, D1, mem_filter, mem_univ, true_and] at hv ⊢
  rcases hv with ⟨e, ⟨_, hdeg⟩, hve⟩
  exact hdeg v hve

private lemma card_K2_filter_mem {n : ℕ} (E : Finset (Sym2 (Fin n))) (v : Fin n) :
    ((K2 E).filter fun e => v ∈ e).card = if v ∈ V1 E then 1 else 0 := by
  by_cases hv : v ∈ V1 E
  · simp only [hv, ↓reduceIte]
    have hv' := hv
    simp only [V1, mem_filter, mem_univ, true_and] at hv'
    rcases hv' with ⟨e₀, he₀, hve₀⟩
    have hdeg : deg E v = 1 := (mem_filter.mp he₀).2 v hve₀
    have heq : ((K2 E).filter fun e => v ∈ e) = {e₀} := by
      ext e
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨he, hve⟩
        exact unique_edge_of_deg_eq_one hdeg (mem_filter.mp he).1 (mem_filter.mp he₀).1 hve hve₀
      · rintro rfl
        exact ⟨he₀, hve₀⟩
    rw [heq, card_singleton]
  · simp only [hv, ↓reduceIte]
    have heq : ((K2 E).filter fun e => v ∈ e) = ∅ := by
      ext e
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro he hve
      exact hv (by simp [V1]; exact ⟨e, he, hve⟩)
    rw [heq, card_empty]

private lemma card_V1 {n : ℕ} {E : Finset (Sym2 (Fin n))} (hd : NoDiag E) :
    (V1 E).card = 2 * cB E := by
  have h1 : (∑ v : Fin n, ∑ e ∈ K2 E, if v ∈ e then (1 : ℕ) else 0) = (V1 E).card := by
    calc
      (∑ v : Fin n, ∑ e ∈ K2 E, if v ∈ e then (1 : ℕ) else 0)
          = ∑ v : Fin n, ((K2 E).filter fun e => v ∈ e).card := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.card_filter]
      _ = ∑ v : Fin n, if v ∈ V1 E then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun v _ => card_K2_filter_mem E v
      _ = (V1 E).card := by rw [← Finset.card_filter]; simp
  have h2 : (∑ e ∈ K2 E, ∑ v : Fin n, if v ∈ e then (1 : ℕ) else 0) = 2 * cB E := by
    calc
      (∑ e ∈ K2 E, ∑ v : Fin n, if v ∈ e then (1 : ℕ) else 0)
          = ∑ e ∈ K2 E, 2 :=
            Finset.sum_congr rfl fun e he => sum_mem_edge (hd e (mem_filter.mp he).1)
      _ = 2 * cB E := by simp [cB, mul_comm]
  rw [← h1, Finset.sum_comm, h2]

private lemma degree_balance {n : ℕ} {E : Finset (Sym2 (Fin n))} (hd : NoDiag E) (hok : DegOK E) :
    2 * cA E + (D1 E).card + 2 * E.card = 2 * n := by
  have hsum : (∑ v : Fin n, (2 - deg E v)) + (∑ v : Fin n, deg E v) = 2 * n := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ v : Fin n, (2 - deg E v) + deg E v = 2 := fun v => Nat.sub_add_cancel (hok v)
    simp [hpt, mul_comm]
  have hrem : (∑ v : Fin n, (2 - deg E v)) = 2 * cA E + (D1 E).card := by
    have hpt : ∀ v : Fin n,
        2 - deg E v = (if deg E v = 0 then 2 else 0) + (if deg E v = 1 then 1 else 0) := by
      intro v
      have hv : deg E v ≤ 2 := hok v
      split_ifs <;> omega
    calc
      (∑ v : Fin n, (2 - deg E v))
          = (∑ v : Fin n, if deg E v = 0 then (2 : ℕ) else 0) +
            (∑ v : Fin n, if deg E v = 1 then (1 : ℕ) else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun v _ => hpt v
      _ = 2 * cA E + (D1 E).card := by
            have hA : (∑ v : Fin n, if deg E v = 0 then (2 : ℕ) else 0) = 2 * cA E := by
              have : (∑ v : Fin n, if deg E v = 0 then (2 : ℕ) else 0) =
                  ∑ v : Fin n, 2 * (if deg E v = 0 then (1 : ℕ) else 0) := by
                refine Finset.sum_congr rfl fun v _ => ?_; split_ifs <;> rfl
              rw [this, ← Finset.mul_sum, ← Finset.card_filter]; rfl
            have hD : (∑ v : Fin n, if deg E v = 1 then (1 : ℕ) else 0) = (D1 E).card := by
              rw [← Finset.card_filter]; rfl
            rw [hA, hD]
  rw [hrem, sum_deg hd] at hsum
  exact hsum

private lemma card_D1_eq {n : ℕ} {E : Finset (Sym2 (Fin n))} (hd : NoDiag E) (hok : DegOK E) :
    (D1 E).card = 2 * cB E + 2 * cC E ∧ cA E + cB E + cC E = n - E.card ∧ E.card ≤ n := by
  have hbal := degree_balance hd hok
  have hV1 := card_V1 hd
  have hsub := V1_subset_D1 E
  have hV2 : (V2 E).card + (V1 E).card = (D1 E).card := Finset.card_sdiff_add_card_eq_card hsub
  have hcC : cC E = (V2 E).card / 2 := rfl
  omega

private lemma card_eq_card_sdiff_pair {α : Type*} [DecidableEq α]
    (S : Finset α) {u v : α} (huv : u ≠ v) :
    S.card = (S \ {u, v}).card + (if u ∈ S then 1 else 0) + (if v ∈ S then 1 else 0) := by
  have h : (S \ {u, v}).card + (S ∩ {u, v}).card = S.card := Finset.card_sdiff_add_card_inter S {u, v}
  have hinter : (S ∩ {u, v}).card = (if u ∈ S then 1 else 0) + (if v ∈ S then 1 else 0) := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · have : S ∩ {u, v} = {u, v} := by
        ext x
        simp only [mem_inter, mem_insert, mem_singleton, and_iff_right_iff_imp]
        rintro (rfl | rfl) <;> assumption
      rw [this, Finset.card_pair huv]; simp [hu, hv]
    · have : S ∩ {u, v} = {u} := by
        ext x
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · rfl
          · exact absurd hx hv
        · rintro rfl; exact ⟨hu, Or.inl rfl⟩
      rw [this]; simp [hu, hv]
    · have : S ∩ {u, v} = {v} := by
        ext x
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · exact absurd hx hu
          · rfl
        · rintro rfl; exact ⟨hv, Or.inr rfl⟩
      rw [this]; simp [hu, hv]
    · have : S ∩ {u, v} = ∅ := by
        ext x
        simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        rintro hx (rfl | rfl)
        · exact hu hx
        · exact hv hx
      rw [this]; simp [hu, hv]
  omega

private lemma transition_formulas {n : ℕ} {E : Finset (Sym2 (Fin n))}
    (hd : NoDiag E) (hok : DegOK E) {u v : Fin n} (huv : u ≠ v) (hne : s(u, v) ∉ E)
    (hok' : DegOK (insert s(u, v) E)) :
    let E' := insert s(u, v) E
    cA E' + (if u ∈ V0 E then 1 else 0) + (if v ∈ V0 E then 1 else 0) = cA E ∧
    (D1 E').card + (if u ∈ D1 E then 1 else 0) + (if v ∈ D1 E then 1 else 0) =
      (D1 E).card + (if u ∈ V0 E then 1 else 0) + (if v ∈ V0 E then 1 else 0) ∧
    cB E' + (if u ∈ V1 E then 1 else 0) + (if v ∈ V1 E then 1 else 0) =
      cB E + (if u ∈ V0 E ∧ v ∈ V0 E then 1 else 0) := by
  intro E'
  have hdeg : deg E u ≤ 1 ∧ deg E v ≤ 1 := (degOK_insert_iff hok huv hne).mp hok'
  -- Part A: V0
  have hV0_diff : V0 E' \ {u, v} = V0 E \ {u, v} := by
    ext x
    simp only [V0, mem_sdiff, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨hx, hxu, hxv⟩
      rw [deg_insert E huv hne x] at hx
      simp [hxu, hxv] at hx
      exact ⟨hx, hxu, hxv⟩
    · rintro ⟨hx, hxu, hxv⟩
      rw [deg_insert E huv hne x]
      simp [hxu, hxv, hx]
  have huV0' : u ∉ V0 E' := by
    simp only [V0, mem_filter, mem_univ, true_and]
    rw [deg_insert E huv hne u]; simp [huv]
  have hvV0' : v ∉ V0 E' := by
    simp only [V0, mem_filter, mem_univ, true_and]
    rw [deg_insert E huv hne v]; simp [huv.symm]
  have hA : cA E' + (if u ∈ V0 E then 1 else 0) + (if v ∈ V0 E then 1 else 0) = cA E := by
    have h1 := card_eq_card_sdiff_pair (V0 E') huv
    have h2 := card_eq_card_sdiff_pair (V0 E) huv
    simp only [huV0', hvV0', ↓reduceIte, hV0_diff] at h1
    change (V0 E').card + _ + _ = (V0 E).card
    omega
  -- Part D1
  have hD1_diff : D1 E' \ {u, v} = D1 E \ {u, v} := by
    ext x
    simp only [D1, mem_sdiff, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨hx, hxu, hxv⟩
      rw [deg_insert E huv hne x] at hx
      simp [hxu, hxv] at hx
      exact ⟨hx, hxu, hxv⟩
    · rintro ⟨hx, hxu, hxv⟩
      rw [deg_insert E huv hne x]
      simp [hxu, hxv, hx]
  have huD1' : u ∈ D1 E' ↔ u ∈ V0 E := by
    simp only [D1, V0, mem_filter, mem_univ, true_and]
    rw [deg_insert E huv hne u]; simp [huv]
  have hvD1' : v ∈ D1 E' ↔ v ∈ V0 E := by
    simp only [D1, V0, mem_filter, mem_univ, true_and]
    rw [deg_insert E huv hne v]; simp [huv.symm]
  have hD1 : (D1 E').card + (if u ∈ D1 E then 1 else 0) + (if v ∈ D1 E then 1 else 0) =
      (D1 E).card + (if u ∈ V0 E then 1 else 0) + (if v ∈ V0 E then 1 else 0) := by
    have h1 := card_eq_card_sdiff_pair (D1 E') huv
    have h2 := card_eq_card_sdiff_pair (D1 E) huv
    simp only [huD1', hvD1', hD1_diff] at h1
    omega
  -- Part B: K2
  let K2rem := (K2 E).filter fun e => u ∉ e ∧ v ∉ e
  have hK2_old : (E.filter fun e => ∀ x ∈ e, deg E' x = 1) = K2rem := by
    ext e
    simp only [K2rem, K2, mem_filter]
    constructor
    · rintro ⟨he, h1⟩
      have hu_not : u ∉ e := by
        intro hue
        have hpos : 0 < deg E u := Finset.card_pos.mpr ⟨e, by simp [he, hue]⟩
        have h1u := h1 u hue
        rw [deg_insert E huv hne u] at h1u; simp [huv] at h1u; omega
      have hv_not : v ∉ e := by
        intro hve
        have hpos : 0 < deg E v := Finset.card_pos.mpr ⟨e, by simp [he, hve]⟩
        have h1v := h1 v hve
        rw [deg_insert E huv hne v] at h1v; simp [huv.symm] at h1v; omega
      refine ⟨⟨he, fun x hxe => ?_⟩, hu_not, hv_not⟩
      have hxu : x ≠ u := fun h => hu_not (h ▸ hxe)
      have hxv : x ≠ v := fun h => hv_not (h ▸ hxe)
      have h1x := h1 x hxe
      rw [deg_insert E huv hne x] at h1x; simp [hxu, hxv] at h1x; exact h1x
    · rintro ⟨⟨he, h1⟩, hu_not, hv_not⟩
      refine ⟨he, fun x hxe => ?_⟩
      have hxu : x ≠ u := fun h => hu_not (h ▸ hxe)
      have hxv : x ≠ v := fun h => hv_not (h ▸ hxe)
      rw [deg_insert E huv hne x]; simp [hxu, hxv, h1 x hxe]
  have hnew_iff : (∀ x ∈ s(u, v), deg E' x = 1) ↔ (u ∈ V0 E ∧ v ∈ V0 E) := by
    simp only [Sym2.mem_iff, V0, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have hu := h u (Or.inl rfl); have hv := h v (Or.inr rfl)
      rw [deg_insert E huv hne u] at hu; rw [deg_insert E huv hne v] at hv
      simp [huv, huv.symm] at hu hv
      exact ⟨hu, hv⟩
    · rintro ⟨hu, hv⟩ x (rfl | rfl)
      · rw [deg_insert E huv hne x]; simp [huv, hu]
      · rw [deg_insert E huv hne x]; simp [huv.symm, hv]
  have hK2'_card : cB E' = K2rem.card + (if u ∈ V0 E ∧ v ∈ V0 E then 1 else 0) := by
    change ((insert s(u, v) E).filter fun e => ∀ x ∈ e, deg E' x = 1).card = _
    rw [Finset.filter_insert, hK2_old]
    have hnot : s(u, v) ∉ K2rem := by
      intro h; exact hne (mem_filter.mp (mem_filter.mp h).1).1
    by_cases hcond : u ∈ V0 E ∧ v ∈ V0 E
    · have hcond' : ∀ x ∈ s(u, v), deg E' x = 1 := hnew_iff.mpr hcond
      rw [if_pos hcond', if_pos hcond, Finset.card_insert_of_notMem hnot]
    · have hcond' : ¬ ∀ x ∈ s(u, v), deg E' x = 1 := fun h => hcond (hnew_iff.mp h)
      rw [if_neg hcond', if_neg hcond, add_zero]
  have hsplit : K2rem.card + ((K2 E).filter fun e => ¬ (u ∉ e ∧ v ∉ e)).card = cB E :=
    Finset.card_filter_add_card_filter_not _
  have hunion : ((K2 E).filter fun e => ¬ (u ∉ e ∧ v ∉ e)) =
      ((K2 E).filter fun e => u ∈ e) ∪ ((K2 E).filter fun e => v ∈ e) := by
    ext e; simp; tauto
  have hdisj : Disjoint ((K2 E).filter fun e => u ∈ e) ((K2 E).filter fun e => v ∈ e) := by
    rw [Finset.disjoint_left]
    intro e heu hev
    have heE : e ∈ E := (mem_filter.mp (mem_filter.mp heu).1).1
    have hue : u ∈ e := (mem_filter.mp heu).2
    have hve : v ∈ e := (mem_filter.mp hev).2
    have heq : e = s(u, v) := eq_mk_of_mem huv hue hve
    exact hne (heq ▸ heE)
  have hloss : ((K2 E).filter fun e => ¬ (u ∉ e ∧ v ∉ e)).card =
      (if u ∈ V1 E then 1 else 0) + (if v ∈ V1 E then 1 else 0) := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, card_K2_filter_mem, card_K2_filter_mem]
  have hB : cB E' + (if u ∈ V1 E then 1 else 0) + (if v ∈ V1 E then 1 else 0) =
      cB E + (if u ∈ V0 E ∧ v ∈ V0 E then 1 else 0) := by omega
  exact ⟨hA, hD1, hB⟩

/-! ### Part 3: Local bisimulation between graph moves and abstract `(a, b, c)` moves -/

private lemma not_mem_of_deg_zero {n : ℕ} {E : Finset (Sym2 (Fin n))} {u v : Fin n}
    (hu : u ∈ V0 E) : s(u, v) ∉ E := by
  intro hmem
  have hpos : 0 < deg E u := Finset.card_pos.mpr ⟨s(u, v), by simp [hmem]⟩
  have h0 : deg E u = 0 := (mem_filter.mp hu).2
  omega

private lemma not_mem_of_V2 {n : ℕ} {E : Finset (Sym2 (Fin n))} {u v : Fin n}
    (hu : u ∈ V2 E) (hv : v ∈ D1 E) : s(u, v) ∉ E := by
  intro hmem
  have hdu : deg E u = 1 := (mem_filter.mp (mem_sdiff.mp hu).1).2
  have hdv : deg E v = 1 := (mem_filter.mp hv).2
  have hK2 : s(u, v) ∈ K2 E := by
    simp only [K2, mem_filter]
    refine ⟨hmem, fun x hx => ?_⟩
    rw [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have huV1 : u ∈ V1 E := by
    simp only [V1, mem_filter, mem_univ, true_and]
    exact ⟨s(u, v), hK2, by simp⟩
  exact (mem_sdiff.mp hu).2 huV1

private lemma move_to_hasPMove {n : ℕ} {E : Finset (Sym2 (Fin n))}
    (hd : NoDiag E) (hok : DegOK E) {e : Sym2 (Fin n)}
    (hed : ¬ e.IsDiag) (hne : e ∉ E) (hok' : DegOK (insert e E))
    (hp : isP (cA (insert e E)) (cB (insert e E)) (cC (insert e E)) = true) :
    hasPMove (cA E) (cB E) (cC E) = true := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff] at hed
    have hdeg := (degOK_insert_iff hok hed hne).mp hok'
    have hd' : NoDiag (insert s(u, v) E) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxE
      · rw [Sym2.mk_isDiag_iff]; exact hed
      · exact hd x hxE
    have htr := transition_formulas hd hok hed hne hok'
    have hE := card_D1_eq hd hok
    have hE' := card_D1_eq hd' hok'
    have hV1 := card_V1 hd
    have hV2 : (V2 E).card = 2 * cC E := by
      have : (V2 E).card + (V1 E).card = (D1 E).card :=
        Finset.card_sdiff_add_card_eq_card (V1_subset_D1 E)
      omega
    have hu_cls : u ∈ V0 E ∨ u ∈ V1 E ∨ u ∈ V2 E := by
      by_cases h0 : deg E u = 0
      · exact Or.inl (by simp [V0, h0])
      · have h1 : deg E u = 1 := by omega
        by_cases h1v : u ∈ V1 E
        · exact Or.inr (Or.inl h1v)
        · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨by simp [D1, h1], h1v⟩))
    have hv_cls : v ∈ V0 E ∨ v ∈ V1 E ∨ v ∈ V2 E := by
      by_cases h0 : deg E v = 0
      · exact Or.inl (by simp [V0, h0])
      · have h1 : deg E v = 1 := by omega
        by_cases h1v : v ∈ V1 E
        · exact Or.inr (Or.inl h1v)
        · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨by simp [D1, h1], h1v⟩))
    have hV0_D1 : ∀ x, x ∈ V0 E → x ∉ D1 E ∧ x ∉ V1 E := by
      intro x hx
      have h0 : deg E x = 0 := (mem_filter.mp hx).2
      refine ⟨by simp [D1, h0], fun h1 => ?_⟩
      have := (mem_filter.mp (V1_subset_D1 E h1)).2; omega
    have hV1_V0 : ∀ x, x ∈ V1 E → x ∉ V0 E ∧ x ∈ D1 E := by
      intro x hx
      have hd1 : x ∈ D1 E := V1_subset_D1 E hx
      have h1 : deg E x = 1 := (mem_filter.mp hd1).2
      exact ⟨by simp [V0, h1], hd1⟩
    have hV2_V0 : ∀ x, x ∈ V2 E → x ∉ V0 E ∧ x ∈ D1 E ∧ x ∉ V1 E := by
      intro x hx
      have hd1 : x ∈ D1 E := (mem_sdiff.mp hx).1
      have h1 : deg E x = 1 := (mem_filter.mp hd1).2
      exact ⟨by simp [V0, h1], hd1, (mem_sdiff.mp hx).2⟩
    rcases hu_cls with hu0 | hu1 | hu2 <;> rcases hv_cls with hv0 | hv1 | hv2
    · -- V0, V0
      have hge : 2 ≤ cA E := Finset.one_lt_card.mpr ⟨u, hu0, v, hv0, hed⟩
      have hu' := hV0_D1 u hu0; have hv' := hV0_D1 v hv0
      simp only [hu0, hv0, hu'.1, hu'.2, hv'.1, hv'.2, and_self, ↓reduceIte] at htr
      have heqA : cA (insert s(u, v) E) = cA E - 2 := by omega
      have heqB : cB (insert s(u, v) E) = cB E + 1 := by omega
      have heqC : cC (insert s(u, v) E) = cC E := by omega
      rw [heqA, heqB, heqC] at hp
      simp [hasPMove, hge, hp]
    · -- V0, V1
      have hgeA : 1 ≤ cA E := Finset.card_pos.mpr ⟨u, hu0⟩
      have hgeB : 1 ≤ cB E := by
        have : 0 < (V1 E).card := Finset.card_pos.mpr ⟨v, hv1⟩; omega
      have hu' := hV0_D1 u hu0; have hv' := hV1_V0 v hv1
      simp only [hu0, hv1, hu'.1, hu'.2, hv'.1, hv'.2, and_false, ↓reduceIte] at htr
      have heqA : cA (insert s(u, v) E) = cA E - 1 := by omega
      have heqB : cB (insert s(u, v) E) = cB E - 1 := by omega
      have heqC : cC (insert s(u, v) E) = cC E + 1 := by omega
      rw [heqA, heqB, heqC] at hp
      simp [hasPMove, hgeA, hgeB, hp]
    · -- V0, V2
      have hgeA : 1 ≤ cA E := Finset.card_pos.mpr ⟨u, hu0⟩
      have hgeC : 1 ≤ cC E := by
        have : 0 < (V2 E).card := Finset.card_pos.mpr ⟨v, hv2⟩; omega
      have hu' := hV0_D1 u hu0; have hv' := hV2_V0 v hv2
      simp only [hu0, hu'.1, hu'.2, hv'.1, hv'.2.1, hv'.2.2, and_false, ↓reduceIte] at htr
      have heqA : cA (insert s(u, v) E) = cA E - 1 := by omega
      have heqB : cB (insert s(u, v) E) = cB E := by omega
      have heqC : cC (insert s(u, v) E) = cC E := by omega
      rw [heqA, heqB, heqC] at hp
      simp [hasPMove, hgeA, hgeC, hp]
    · -- V1, V0
      have hgeA : 1 ≤ cA E := Finset.card_pos.mpr ⟨v, hv0⟩
      have hgeB : 1 ≤ cB E := by
        have : 0 < (V1 E).card := Finset.card_pos.mpr ⟨u, hu1⟩; omega
      have hu' := hV1_V0 u hu1; have hv' := hV0_D1 v hv0
      simp only [hu1, hv0, hu'.1, hu'.2, hv'.1, hv'.2, false_and, ↓reduceIte] at htr
      have heqA : cA (insert s(u, v) E) = cA E - 1 := by omega
      have heqB : cB (insert s(u, v) E) = cB E - 1 := by omega
      have heqC : cC (insert s(u, v) E) = cC E + 1 := by omega
      rw [heqA, heqB, heqC] at hp
      simp [hasPMove, hgeA, hgeB, hp]
    · -- V1, V1
      have hgeB : 2 ≤ cB E := by
        have hu1' := hu1; have hv1' := hv1
        simp only [V1, mem_filter, mem_univ, true_and] at hu1' hv1'
        rcases hu1' with ⟨e₁, he₁, hue₁⟩
        rcases hv1' with ⟨e₂, he₂, hve₂⟩
        have hne12 : e₁ ≠ e₂ := by
          rintro rfl
          have heq : e₁ = s(u, v) := eq_mk_of_mem hed hue₁ hve₂
          exact hne (heq ▸ (mem_filter.mp he₁).1)
        exact Finset.one_lt_card.mpr ⟨e₁, he₁, e₂, he₂, hne12⟩
      have hu' := hV1_V0 u hu1; have hv' := hV1_V0 v hv1
      simp only [hu1, hv1, hu'.1, hu'.2, hv'.1, hv'.2, and_self, ↓reduceIte] at htr
      have heqA : cA (insert s(u, v) E) = cA E := by omega
      have heqB : cB (insert s(u, v) E) = cB E - 2 := by omega
      have heqC : cC (insert s(u, v) E) = cC E + 1 := by omega
      rw [heqA, heqB, heqC] at hp
      simp [hasPMove, hgeB, hp]
    · -- V1, V2
      have hgeB : 1 ≤ cB E := by
        have : 0 < (V1 E).card := Finset.card_pos.mpr ⟨u, hu1⟩; omega
      have hgeC : 1 ≤ cC E := by
        have : 0 < (V2 E).card := Finset.card_pos.mpr ⟨v, hv2⟩; omega
      have hu' := hV1_V0 u hu1; have hv' := hV2_V0 v hv2
      simp only [hu1, hu'.1, hu'.2, hv'.1, hv'.2.1, hv'.2.2, and_self, ↓reduceIte] at htr
      have heqA : cA (insert s(u, v) E) = cA E := by omega
      have heqB : cB (insert s(u, v) E) = cB E - 1 := by omega
      have heqC : cC (insert s(u, v) E) = cC E := by omega
      rw [heqA, heqB, heqC] at hp
      simp [hasPMove, hgeB, hgeC, hp]
    · -- V2, V0
      have hgeA : 1 ≤ cA E := Finset.card_pos.mpr ⟨v, hv0⟩
      have hgeC : 1 ≤ cC E := by
        have : 0 < (V2 E).card := Finset.card_pos.mpr ⟨u, hu2⟩; omega
      have hu' := hV2_V0 u hu2; have hv' := hV0_D1 v hv0
      simp only [hv0, hu'.1, hu'.2.1, hu'.2.2, hv'.1, hv'.2, false_and, ↓reduceIte] at htr
      have heqA : cA (insert s(u, v) E) = cA E - 1 := by omega
      have heqB : cB (insert s(u, v) E) = cB E := by omega
      have heqC : cC (insert s(u, v) E) = cC E := by omega
      rw [heqA, heqB, heqC] at hp
      simp [hasPMove, hgeA, hgeC, hp]
    · -- V2, V1
      have hgeB : 1 ≤ cB E := by
        have : 0 < (V1 E).card := Finset.card_pos.mpr ⟨v, hv1⟩; omega
      have hgeC : 1 ≤ cC E := by
        have : 0 < (V2 E).card := Finset.card_pos.mpr ⟨u, hu2⟩; omega
      have hu' := hV2_V0 u hu2; have hv' := hV1_V0 v hv1
      simp only [hv1, hu'.1, hu'.2.1, hu'.2.2, hv'.1, hv'.2, and_self, ↓reduceIte] at htr
      have heqA : cA (insert s(u, v) E) = cA E := by omega
      have heqB : cB (insert s(u, v) E) = cB E - 1 := by omega
      have heqC : cC (insert s(u, v) E) = cC E := by omega
      rw [heqA, heqB, heqC] at hp
      simp [hasPMove, hgeB, hgeC, hp]
    · -- V2, V2
      have hgeC : 1 ≤ cC E := by
        have : 0 < (V2 E).card := Finset.card_pos.mpr ⟨u, hu2⟩; omega
      have hu' := hV2_V0 u hu2; have hv' := hV2_V0 v hv2
      simp only [hu'.1, hu'.2.1, hu'.2.2, hv'.1, hv'.2.1, hv'.2.2, and_self, ↓reduceIte] at htr
      have heqA : cA (insert s(u, v) E) = cA E := by omega
      have heqB : cB (insert s(u, v) E) = cB E := by omega
      have heqC : cC (insert s(u, v) E) = cC E - 1 := by omega
      rw [heqA, heqB, heqC] at hp
      simp [hasPMove, hgeC, hp]

private lemma exists_move_of_hasPMove {n : ℕ} {E : Finset (Sym2 (Fin n))}
    (hd : NoDiag E) (hok : DegOK E) (hpm : hasPMove (cA E) (cB E) (cC E) = true) :
    ∃ e : Sym2 (Fin n), ¬ e.IsDiag ∧ e ∉ E ∧ DegOK (insert e E) ∧
      isP (cA (insert e E)) (cB (insert e E)) (cC (insert e E)) = true := by
  have hE := card_D1_eq hd hok
  have hV1 := card_V1 hd
  have hcA : cA E = (V0 E).card := rfl
  have hcB : cB E = (K2 E).card := rfl
  have hV2 : (V2 E).card = 2 * cC E := by
    have : (V2 E).card + (V1 E).card = (D1 E).card :=
      Finset.card_sdiff_add_card_eq_card (V1_subset_D1 E)
    omega
  have hV0_D1 : ∀ x, x ∈ V0 E → x ∉ D1 E ∧ x ∉ V1 E := by
    intro x hx
    have h0 : deg E x = 0 := (mem_filter.mp hx).2
    refine ⟨by simp [D1, h0], fun h1 => ?_⟩
    have := (mem_filter.mp (V1_subset_D1 E h1)).2; omega
  have hV1_V0 : ∀ x, x ∈ V1 E → x ∉ V0 E ∧ x ∈ D1 E := by
    intro x hx
    have hd1 : x ∈ D1 E := V1_subset_D1 E hx
    have h1 : deg E x = 1 := (mem_filter.mp hd1).2
    exact ⟨by simp [V0, h1], hd1⟩
  have hV2_V0 : ∀ x, x ∈ V2 E → x ∉ V0 E ∧ x ∈ D1 E ∧ x ∉ V1 E := by
    intro x hx
    have hd1 : x ∈ D1 E := (mem_sdiff.mp hx).1
    have h1 : deg E x = 1 := (mem_filter.mp hd1).2
    exact ⟨by simp [V0, h1], hd1, (mem_sdiff.mp hx).2⟩
  have mk_step : ∀ u v : Fin n, u ≠ v → s(u, v) ∉ E → deg E u ≤ 1 → deg E v ≤ 1 →
      (cA (insert s(u, v) E) + (if u ∈ V0 E then 1 else 0) + (if v ∈ V0 E then 1 else 0) = cA E →
       (D1 (insert s(u, v) E)).card + (if u ∈ D1 E then 1 else 0) + (if v ∈ D1 E then 1 else 0) =
         (D1 E).card + (if u ∈ V0 E then 1 else 0) + (if v ∈ V0 E then 1 else 0) →
       cB (insert s(u, v) E) + (if u ∈ V1 E then 1 else 0) + (if v ∈ V1 E then 1 else 0) =
         cB E + (if u ∈ V0 E ∧ v ∈ V0 E then 1 else 0) →
       (D1 (insert s(u, v) E)).card = 2 * cB (insert s(u, v) E) + 2 * cC (insert s(u, v) E) →
       isP (cA (insert s(u, v) E)) (cB (insert s(u, v) E)) (cC (insert s(u, v) E)) = true) →
      ∃ e : Sym2 (Fin n), ¬ e.IsDiag ∧ e ∉ E ∧ DegOK (insert e E) ∧
        isP (cA (insert e E)) (cB (insert e E)) (cC (insert e E)) = true := by
    intro u v huv hne hdu hdv hgoal
    have hok' : DegOK (insert s(u, v) E) := (degOK_insert_iff hok huv hne).mpr ⟨hdu, hdv⟩
    have hd' : NoDiag (insert s(u, v) E) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxE
      · rw [Sym2.mk_isDiag_iff]; exact huv
      · exact hd x hxE
    have htr := transition_formulas hd hok huv hne hok'
    have hE' := card_D1_eq hd' hok'
    exact ⟨s(u, v), by rw [Sym2.mk_isDiag_iff]; exact huv, hne, hok',
      hgoal htr.1 htr.2.1 htr.2.2 hE'.1⟩
  simp only [hasPMove, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpm
  rcases hpm with (((((⟨h1, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) | ⟨⟨h1, h2⟩, hp⟩) | ⟨h1, hp⟩) | ⟨⟨h1, h2⟩, hp⟩) | ⟨h1, hp⟩)
  · -- Case 1: 2 ≤ cA E
    rcases Finset.one_lt_card.mp (by omega : 1 < (V0 E).card) with ⟨u, hu0, v, hv0, huv⟩
    have hdu : deg E u = 0 := (mem_filter.mp hu0).2
    have hdv : deg E v = 0 := (mem_filter.mp hv0).2
    refine mk_step u v huv (not_mem_of_deg_zero hu0) (by omega) (by omega) ?_
    intro hA hD hB hD'
    have hu' := hV0_D1 u hu0; have hv' := hV0_D1 v hv0
    simp only [hu0, hv0, hu'.1, hu'.2, hv'.1, hv'.2, and_self, ↓reduceIte] at hA hD hB
    have : cA (insert s(u, v) E) = cA E - 2 := by omega
    have : cB (insert s(u, v) E) = cB E + 1 := by omega
    have : cC (insert s(u, v) E) = cC E := by omega
    rwa [‹cA _ = _›, ‹cB _ = _›, ‹cC _ = _›]
  · -- Case 2: 1 ≤ cA E ∧ 1 ≤ cB E
    rcases Finset.card_pos.mp (by omega : 0 < (V0 E).card) with ⟨u, hu0⟩
    rcases Finset.card_pos.mp (by omega : 0 < (V1 E).card) with ⟨v, hv1⟩
    have hu' := hV0_D1 u hu0; have hv' := hV1_V0 v hv1
    have huv : u ≠ v := fun h => hv'.1 (h ▸ hu0)
    have hdu : deg E u = 0 := (mem_filter.mp hu0).2
    have hdv : deg E v = 1 := (mem_filter.mp hv'.2).2
    refine mk_step u v huv (not_mem_of_deg_zero hu0) (by omega) (by omega) ?_
    intro hA hD hB hD'
    simp only [hu0, hv1, hu'.1, hu'.2, hv'.1, hv'.2, and_false, ↓reduceIte] at hA hD hB
    have : cA (insert s(u, v) E) = cA E - 1 := by omega
    have : cB (insert s(u, v) E) = cB E - 1 := by omega
    have : cC (insert s(u, v) E) = cC E + 1 := by omega
    rwa [‹cA _ = _›, ‹cB _ = _›, ‹cC _ = _›]
  · -- Case 3: 1 ≤ cA E ∧ 1 ≤ cC E
    rcases Finset.card_pos.mp (by omega : 0 < (V0 E).card) with ⟨u, hu0⟩
    rcases Finset.card_pos.mp (by omega : 0 < (V2 E).card) with ⟨v, hv2⟩
    have hu' := hV0_D1 u hu0; have hv' := hV2_V0 v hv2
    have huv : u ≠ v := fun h => hv'.1 (h ▸ hu0)
    have hdu : deg E u = 0 := (mem_filter.mp hu0).2
    have hdv : deg E v = 1 := (mem_filter.mp hv'.2.1).2
    refine mk_step u v huv (not_mem_of_deg_zero hu0) (by omega) (by omega) ?_
    intro hA hD hB hD'
    simp only [hu0, hu'.1, hu'.2, hv'.1, hv'.2.1, hv'.2.2, and_false, ↓reduceIte] at hA hD hB
    have : cA (insert s(u, v) E) = cA E - 1 := by omega
    have : cB (insert s(u, v) E) = cB E := by omega
    have : cC (insert s(u, v) E) = cC E := by omega
    rwa [‹cA _ = _›, ‹cB _ = _›, ‹cC _ = _›]
  · -- Case 4: 2 ≤ cB E
    rcases Finset.one_lt_card.mp (by omega : 1 < (K2 E).card) with ⟨e₁, he₁, e₂, he₂, hne12⟩
    have ex_mem : ∀ e : Sym2 (Fin n), ∃ x : Fin n, x ∈ e := fun e => by
      induction e using Sym2.ind with | _ a b => exact ⟨a, by simp⟩
    rcases ex_mem e₁ with ⟨u, hue₁⟩
    rcases ex_mem e₂ with ⟨v, hve₂⟩
    have hu1 : u ∈ V1 E := by simp [V1]; exact ⟨e₁, he₁, hue₁⟩
    have hv1 : v ∈ V1 E := by simp [V1]; exact ⟨e₂, he₂, hve₂⟩
    have hu' := hV1_V0 u hu1; have hv' := hV1_V0 v hv1
    have hdu : deg E u = 1 := (mem_filter.mp hu'.2).2
    have hdv : deg E v = 1 := (mem_filter.mp hv'.2).2
    have huv : u ≠ v := by
      rintro rfl
      exact hne12 (unique_edge_of_deg_eq_one hdu (mem_filter.mp he₁).1 (mem_filter.mp he₂).1 hue₁ hve₂)
    have hne : s(u, v) ∉ E := by
      intro hmem
      have h1 : s(u, v) = e₁ :=
        unique_edge_of_deg_eq_one hdu hmem (mem_filter.mp he₁).1 (by simp) hue₁
      have h2 : s(u, v) = e₂ :=
        unique_edge_of_deg_eq_one hdv hmem (mem_filter.mp he₂).1 (by simp) hve₂
      exact hne12 (h1.symm.trans h2)
    refine mk_step u v huv hne (by omega) (by omega) ?_
    intro hA hD hB hD'
    simp only [hu1, hv1, hu'.1, hu'.2, hv'.1, hv'.2, and_self, ↓reduceIte] at hA hD hB
    have : cA (insert s(u, v) E) = cA E := by omega
    have : cB (insert s(u, v) E) = cB E - 2 := by omega
    have : cC (insert s(u, v) E) = cC E + 1 := by omega
    rwa [‹cA _ = _›, ‹cB _ = _›, ‹cC _ = _›]
  · -- Case 5: 1 ≤ cB E ∧ 1 ≤ cC E
    rcases Finset.card_pos.mp (by omega : 0 < (V1 E).card) with ⟨u, hu1⟩
    rcases Finset.card_pos.mp (by omega : 0 < (V2 E).card) with ⟨v, hv2⟩
    have hu' := hV1_V0 u hu1; have hv' := hV2_V0 v hv2
    have huv : u ≠ v := fun h => hv'.2.2 (h ▸ hu1)
    have hdu : deg E u = 1 := (mem_filter.mp hu'.2).2
    have hdv : deg E v = 1 := (mem_filter.mp hv'.2.1).2
    have hne : s(u, v) ∉ E := by
      rw [Sym2.eq_swap]; exact not_mem_of_V2 hv2 hu'.2
    refine mk_step u v huv hne (by omega) (by omega) ?_
    intro hA hD hB hD'
    simp only [hu1, hu'.1, hu'.2, hv'.1, hv'.2.1, hv'.2.2, and_self, ↓reduceIte] at hA hD hB
    have : cA (insert s(u, v) E) = cA E := by omega
    have : cB (insert s(u, v) E) = cB E - 1 := by omega
    have : cC (insert s(u, v) E) = cC E := by omega
    rwa [‹cA _ = _›, ‹cB _ = _›, ‹cC _ = _›]
  · -- Case 6: 1 ≤ cC E
    rcases Finset.one_lt_card.mp (by omega : 1 < (V2 E).card) with ⟨u, hu2, v, hv2, huv⟩
    have hu' := hV2_V0 u hu2; have hv' := hV2_V0 v hv2
    have hdu : deg E u = 1 := (mem_filter.mp hu'.2.1).2
    have hdv : deg E v = 1 := (mem_filter.mp hv'.2.1).2
    have hne : s(u, v) ∉ E := not_mem_of_V2 hu2 hv'.2.1
    refine mk_step u v huv hne (by omega) (by omega) ?_
    intro hA hD hB hD'
    simp only [hu'.1, hu'.2.1, hu'.2.2, hv'.1, hv'.2.1, hv'.2.2, and_self, ↓reduceIte] at hA hD hB
    have : cA (insert s(u, v) E) = cA E := by omega
    have : cB (insert s(u, v) E) = cB E := by omega
    have : cC (insert s(u, v) E) = cC E - 1 := by omega
    rwa [‹cA _ = _›, ‹cB _ = _›, ‹cC _ = _›]

/-! ### Part 4: Induction on lookahead and main theorem -/

private theorem wins_iff_not_isP {n : ℕ} :
    ∀ k (E : Finset (Sym2 (Fin n))),
      NoDiag E → DegOK E → n - E.card ≤ k →
      (wins k E ↔ isP (cA E) (cB E) (cC E) = false)
  | 0, E, hd, hok, hk => by
    have hE := card_D1_eq hd hok
    have hA : cA E = 0 := by omega
    have hB : cB E = 0 := by omega
    have hC : cC E = 0 := by omega
    simp [wins, hA, hB, hC, isP, normA, normB, normC, isExc]
  | k + 1, E, hd, hok, hk => by
    constructor
    · rintro ⟨e, hed, hne, hok', hnw⟩
      have hd' : NoDiag (insert e E) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxE
        · exact hed
        · exact hd x hxE
      have hcard' : (insert e E).card = E.card + 1 := Finset.card_insert_of_notMem hne
      have hE' := card_D1_eq hd' hok'
      have ih := wins_iff_not_isP k (insert e E) hd' hok' (by omega)
      have hp : isP (cA (insert e E)) (cB (insert e E)) (cC (insert e E)) = true := by
        cases h : isP (cA (insert e E)) (cB (insert e E)) (cC (insert e E))
        · exact absurd (ih.mpr h) hnw
        · rfl
      have hpm := move_to_hasPMove hd hok hed hne hok' hp
      rw [isP_spec, hpm]; rfl
    · intro hfalse
      have hpm : hasPMove (cA E) (cB E) (cC E) = true := by
        rw [isP_spec] at hfalse
        cases h : hasPMove (cA E) (cB E) (cC E)
        · rw [h] at hfalse; cases hfalse
        · rfl
      rcases exists_move_of_hasPMove hd hok hpm with ⟨e, hed, hne, hok', hp⟩
      refine ⟨e, hed, hne, hok', ?_⟩
      have hd' : NoDiag (insert e E) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxE
        · exact hed
        · exact hd x hxE
      have hcard' : (insert e E).card = E.card + 1 := Finset.card_insert_of_notMem hne
      have hE' := card_D1_eq hd' hok'
      have ih := wins_iff_not_isP k (insert e E) hd' hok' (by omega)
      intro hw
      have h1 := ih.mp hw
      rw [hp] at h1
      cases h1

private lemma firstWins_iff {n : ℕ} : FirstWins n ↔ isP n 0 0 = false := by
  have hd : NoDiag (∅ : Finset (Sym2 (Fin n))) := by simp [NoDiag]
  have hok : DegOK (∅ : Finset (Sym2 (Fin n))) := by simp [DegOK]
  have hk : n - (∅ : Finset (Sym2 (Fin n))).card ≤ n * n := by
    simp only [card_empty, Nat.sub_zero]
    rcases n with _ | n
    · omega
    · nlinarith
  have hA : cA (∅ : Finset (Sym2 (Fin n))) = n := by
    simp [cA, V0, deg]
  have hB : cB (∅ : Finset (Sym2 (Fin n))) = 0 := by
    simp [cB, K2]
  have hC : cC (∅ : Finset (Sym2 (Fin n))) = 0 := by
    simp [cC, V2, D1, deg]
  have h := wins_iff_not_isP (n * n) (∅ : Finset (Sym2 (Fin n))) hd hok hk
  rwa [hA, hB, hC] at h

end Mo260574

theorem OMA.solution : type_of% @OMA.S_mo_260574.main := by
  intro m
  constructor
  · rw [Mo260574.firstWins_iff, Mo260574.isP_4m1]; decide
  · rw [Mo260574.firstWins_iff, Mo260574.isP_4m2]
