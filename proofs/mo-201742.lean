import OMAStatements.S_mo_201742

open OMA.S_mo_201742

namespace OMA.P_mo_201742

-- ============================================================================
-- Section 1: Part 1 — Quotient Stack Groupoids [P^1 / mu_2] and P(2,2)
-- ============================================================================

section Part1Section

variable {R : Type} [CommRing R]

private theorem sq_eq_one_iff (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) (s : R) :
    s * s = 1 ↔ s = 1 ∨ s = -1 := by
  constructor
  · intro hsq
    have hfac : (s - 1) * (s + 1) = 0 := by
      calc (s - 1) * (s + 1)
          = s * s + s * 1 - (1 * s + 1 * 1) := by rw [sub_mul, mul_add, mul_add]
        _ = s * s + s - (s + 1) := by rw [mul_one, one_mul, mul_one]
        _ = 1 + s - (s + 1) := by rw [hsq]
        _ = 1 + s - (1 + s) := by rw [add_comm s 1]
        _ = 0 := sub_self (1 + s)
    rcases hdom (s - 1) (s + 1) hfac with h1 | h2
    · left
      calc s = s - 1 + 1 := (sub_add_cancel s 1).symm
        _ = 0 + 1 := by rw [h1]
        _ = 1 := zero_add 1
    · right
      calc s = s + 1 + -1 := (add_neg_cancel_right s 1).symm
        _ = 0 + -1 := by rw [h2]
        _ = -1 := zero_add (-1)
  · rintro (rfl | rfl)
    · exact mul_one 1
    · rw [neg_mul_neg, mul_one]

private theorem one_ne_neg_one (h2 : (1 + 1 : R) ≠ 0) : (1 : R) ≠ -1 := by
  intro h
  apply h2
  calc (1 + 1 : R) = 1 + -1 := by rw [← h]
    _ = 0 := add_neg_cancel 1

private theorem projEq_refl (p : R × R) : ProjEq p p :=
  ⟨1, 1, mul_one 1, (one_mul p.1).symm, (one_mul p.2).symm⟩

private theorem part1a_triv_gerbe
    (h2 : (1 + 1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (p : R × R) (_hp : IsNonZeroPair p) :
    (∀ ε : R, TrivGerbeHom p p ε ↔ (ε = 1 ∨ ε = -1)) ∧
    TrivGerbeHom p p 1 ∧ (1 : R) ≠ -1 := by
  refine ⟨fun ε => ?_, ⟨mul_one 1, projEq_refl p⟩, one_ne_neg_one h2⟩
  constructor
  · intro h
    exact (sq_eq_one_iff hdom ε).mp h.1
  · intro h
    exact ⟨(sq_eq_one_iff hdom ε).mpr h, projEq_refl p⟩

private theorem part1b_p22_groupoid
    (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (p : R × R) (hp : IsNonZeroPair p) :
    P22Hom p p 1 ∧
    (∀ q r s₁ s₂, P22Hom p q s₁ → P22Hom q r s₂ → P22Hom p r (s₂ * s₁)) ∧
    (∀ q s, P22Hom p q s → ∃ t, P22Hom q p t ∧ s * t = 1) ∧
    (∀ s : R, P22Hom p p s ↔ (s = 1 ∨ s = -1)) := by
  refine ⟨⟨⟨1, mul_one 1⟩, by rw [mul_one, one_mul], by rw [mul_one, one_mul]⟩, ?_, ?_, ?_⟩
  · intro q r s₁ s₂ ⟨⟨t₁, ht₁⟩, hq1, hq2⟩ ⟨⟨t₂, ht₂⟩, hr1, hr2⟩
    refine ⟨⟨t₁ * t₂, ?_⟩, ?_, ?_⟩
    · calc (s₂ * s₁) * (t₁ * t₂) = s₂ * (s₁ * (t₁ * t₂)) := mul_assoc _ _ _
        _ = s₂ * ((s₁ * t₁) * t₂) := by rw [← mul_assoc s₁]
        _ = s₂ * (1 * t₂) := by rw [ht₁]
        _ = s₂ * t₂ := by rw [one_mul]
        _ = 1 := ht₂
    · calc r.1 = (s₂ * s₂) * q.1 := hr1
        _ = (s₂ * s₂) * ((s₁ * s₁) * p.1) := by rw [hq1]
        _ = ((s₂ * s₂) * (s₁ * s₁)) * p.1 := (mul_assoc _ _ _).symm
        _ = ((s₂ * s₁) * (s₂ * s₁)) * p.1 := by
            congr 1
            calc s₂ * s₂ * (s₁ * s₁) = s₂ * (s₂ * s₁) * s₁ := by rw [mul_assoc, mul_assoc, mul_assoc]
              _ = s₂ * (s₁ * s₂) * s₁ := by rw [mul_comm s₂ s₁]
              _ = (s₂ * s₁) * (s₂ * s₁) := by rw [← mul_assoc, mul_assoc]
    · calc r.2 = (s₂ * s₂) * q.2 := hr2
        _ = (s₂ * s₂) * ((s₁ * s₁) * p.2) := by rw [hq2]
        _ = ((s₂ * s₂) * (s₁ * s₁)) * p.2 := (mul_assoc _ _ _).symm
        _ = ((s₂ * s₁) * (s₂ * s₁)) * p.2 := by
            congr 1
            calc s₂ * s₂ * (s₁ * s₁) = s₂ * (s₂ * s₁) * s₁ := by rw [mul_assoc, mul_assoc, mul_assoc]
              _ = s₂ * (s₁ * s₂) * s₁ := by rw [mul_comm s₂ s₁]
              _ = (s₂ * s₁) * (s₂ * s₁) := by rw [← mul_assoc, mul_assoc]
  · intro q s ⟨⟨t, ht⟩, hq1, hq2⟩
    have hts : t * s = 1 := by rw [mul_comm, ht]
    have hsq : (t * t) * (s * s) = 1 := by
      calc (t * t) * (s * s) = t * (t * (s * s)) := mul_assoc _ _ _
        _ = t * ((t * s) * s) := by rw [← mul_assoc t s]
        _ = t * (1 * s) := by rw [hts]
        _ = t * s := by rw [one_mul]
        _ = 1 := hts
    refine ⟨t, ⟨⟨s, hts⟩, ?_, ?_⟩, ht⟩
    · calc p.1 = 1 * p.1 := (one_mul p.1).symm
        _ = ((t * t) * (s * s)) * p.1 := by rw [hsq]
        _ = (t * t) * ((s * s) * p.1) := mul_assoc _ _ _
        _ = (t * t) * q.1 := by rw [hq1]
    · calc p.2 = 1 * p.2 := (one_mul p.2).symm
        _ = ((t * t) * (s * s)) * p.2 := by rw [hsq]
        _ = (t * t) * ((s * s) * p.2) := mul_assoc _ _ _
        _ = (t * t) * q.2 := by rw [hq2]
  · intro s
    constructor
    · intro ⟨_, hp1, hp2⟩
      have hsq : s * s = 1 := by
        rcases hp with h1 | h2
        · have hmul : (s * s - 1) * p.1 = 0 := by
            rw [sub_mul, one_mul, ← hp1, sub_self]
          rcases hdom _ _ hmul with h0 | h0
          · calc s * s = s * s - 1 + 1 := (sub_add_cancel _ _).symm
              _ = 0 + 1 := by rw [h0]
              _ = 1 := zero_add 1
          · exact absurd h0 h1
        · have hmul : (s * s - 1) * p.2 = 0 := by
            rw [sub_mul, one_mul, ← hp2, sub_self]
          rcases hdom _ _ hmul with h0 | h0
          · calc s * s = s * s - 1 + 1 := (sub_add_cancel _ _).symm
              _ = 0 + 1 := by rw [h0]
              _ = 1 := zero_add 1
          · exact absurd h0 h2
      exact (sq_eq_one_iff hdom s).mp hsq
    · intro hs
      have hsq : s * s = 1 := (sq_eq_one_iff hdom s).mpr hs
      refine ⟨⟨s, hsq⟩, ?_, ?_⟩
      · rw [hsq, one_mul]
      · rw [hsq, one_mul]

private theorem part1c_coarse_moduli
    (hqc : ∀ u : R, (∃ v : R, u * v = 1) → ∃ r : R, r * r = u)
    (p q : R × R) (_hp : IsNonZeroPair p) (_hq : IsNonZeroPair q) :
    (∃ s : R, P22Hom p q s) ↔ ProjEq p q := by
  constructor
  · rintro ⟨s, ⟨t, ht⟩, hq1, hq2⟩
    refine ⟨s * s, t * t, ?_, hq1, hq2⟩
    calc (s * s) * (t * t) = s * (s * (t * t)) := mul_assoc _ _ _
      _ = s * ((s * t) * t) := by rw [← mul_assoc s t]
      _ = s * (1 * t) := by rw [ht]
      _ = s * t := by rw [one_mul]
      _ = 1 := ht
  · rintro ⟨u, v, huv, hq1, hq2⟩
    rcases hqc u ⟨v, huv⟩ with ⟨s, hs⟩
    refine ⟨s, ⟨s * v, ?_⟩, ?_, ?_⟩
    · calc s * (s * v) = (s * s) * v := (mul_assoc _ _ _).symm
        _ = u * v := by rw [hs]
        _ = 1 := huv
    · rw [hs]; exact hq1
    · rw [hs]; exact hq2

end Part1Section

-- ============================================================================
-- Section 2: Part 2 — Laurent Polynomial Ring R[t, t^{-1}], Units, and Kummer Map
-- ============================================================================

section Part2Section

variable {R : Type} [CommRing R]

private theorem lCoeff_append (f g : RawLaurent R) (k : Int) :
    lCoeff (f ++ g) k = lCoeff f k + lCoeff g k := by
  induction f with
  | nil => simp only [List.nil_append, lCoeff, zero_add]
  | cons t rest ih =>
      change (if t.1 = k then t.2 else 0) + lCoeff (rest ++ g) k =
        ((if t.1 = k then t.2 else 0) + lCoeff rest k) + lCoeff g k
      rw [ih, add_assoc]

private theorem lCoeff_lMul_cons (t : Int × R) (rest g : RawLaurent R) (k : Int) :
    lCoeff (lMul (t :: rest) g) k =
      lCoeff (g.map fun t₂ => (t.1 + t₂.1, t.2 * t₂.2)) k + lCoeff (lMul rest g) k := by
  unfold lMul
  rw [List.flatMap_cons, lCoeff_append]

private theorem lCoeff_map_shift (t : Int × R) (g : RawLaurent R) (k : Int) :
    lCoeff (g.map fun t₂ => (t.1 + t₂.1, t.2 * t₂.2)) k = t.2 * lCoeff g (k - t.1) := by
  induction g with
  | nil => simp only [List.map_nil, lCoeff, mul_zero]
  | cons t₂ rest ih =>
      change (if t.1 + t₂.1 = k then t.2 * t₂.2 else 0) +
          lCoeff (rest.map fun s => (t.1 + s.1, t.2 * s.2)) k =
        t.2 * ((if t₂.1 = k - t.1 then t₂.2 else 0) + lCoeff rest (k - t.1))
      rw [ih, mul_add]
      congr 1
      by_cases h : t.1 + t₂.1 = k
      · have h' : t₂.1 = k - t.1 := by omega
        rw [if_pos h, if_pos h']
      · have h' : t₂.1 ≠ k - t.1 := by omega
        rw [if_neg h, if_neg h', mul_zero]

private theorem lMul_congr_right {f g₁ g₂ : RawLaurent R} (hg : LEq g₁ g₂) :
    LEq (lMul f g₁) (lMul f g₂) := by
  intro k
  induction f with
  | nil => rfl
  | cons t rest ih =>
      rw [lCoeff_lMul_cons, lCoeff_lMul_cons, lCoeff_map_shift, lCoeff_map_shift, hg, ih]

private theorem lMul_comm (f g : RawLaurent R) : LEq (lMul f g) (lMul g f) := by
  intro k
  induction f with
  | nil =>
      change 0 = lCoeff (lMul g []) k
      induction g with
      | nil => rfl
      | cons t rest ihg =>
          rw [lCoeff_lMul_cons, lCoeff_map_shift, ← ihg]
          change 0 = t.2 * 0 + 0
          rw [mul_zero, add_zero]
  | cons t₁ rest₁ ih₁ =>
      rw [lCoeff_lMul_cons, lCoeff_map_shift, ih₁]
      clear ih₁
      induction g with
      | nil => simp only [lCoeff, mul_zero, lMul, List.flatMap_nil, add_zero]
      | cons t₂ rest₂ ih₂ =>
          rw [lCoeff_lMul_cons, lCoeff_lMul_cons, List.map_cons]
          change t₁.2 * ((if t₂.1 = k - t₁.1 then t₂.2 else 0) + lCoeff rest₂ (k - t₁.1)) +
              (lCoeff (List.map (fun s => (t₂.1 + s.1, t₂.2 * s.2)) rest₁) k +
               lCoeff (lMul rest₂ rest₁) k) =
            ((if t₂.1 + t₁.1 = k then t₂.2 * t₁.2 else 0) +
              lCoeff (List.map (fun s => (t₂.1 + s.1, t₂.2 * s.2)) rest₁) k) +
              lCoeff (lMul rest₂ (t₁ :: rest₁)) k
          rw [mul_add, ← ih₂]
          have hterm : t₁.2 * (if t₂.1 = k - t₁.1 then t₂.2 else 0) =
              if t₂.1 + t₁.1 = k then t₂.2 * t₁.2 else 0 := by
            by_cases h : t₂.1 = k - t₁.1
            · have h' : t₂.1 + t₁.1 = k := by omega
              rw [if_pos h, if_pos h', mul_comm]
            · have h' : t₂.1 + t₁.1 ≠ k := by omega
              rw [if_neg h, if_neg h', mul_zero]
          rw [hterm]
          have hrearr : ∀ a b c d : R, (a + b) + (c + d) = (a + c) + (b + d) := by
            intro a b c d
            calc (a + b) + (c + d) = a + (b + (c + d)) := add_assoc _ _ _
              _ = a + ((b + c) + d) := by rw [add_assoc b c d]
              _ = a + ((c + b) + d) := by rw [add_comm b c]
              _ = a + (c + (b + d)) := by rw [add_assoc c b d]
              _ = (a + c) + (b + d) := (add_assoc _ _ _).symm
          exact hrearr _ _ _ _

private theorem lMul_congr_left {f₁ f₂ g : RawLaurent R} (hf : LEq f₁ f₂) :
    LEq (lMul f₁ g) (lMul f₂ g) := by
  intro k
  rw [lMul_comm f₁ g k, lMul_comm f₂ g k]
  exact lMul_congr_right hf k

private theorem lMul_congr {f₁ f₂ g₁ g₂ : RawLaurent R} (hf : LEq f₁ f₂) (hg : LEq g₁ g₂) :
    LEq (lMul f₁ g₁) (lMul f₂ g₂) := by
  intro k
  rw [lMul_congr_left hf k, lMul_congr_right hg k]

private theorem lMul_monomial (c₁ c₂ : R) (d₁ d₂ : Int) :
    LEq (lMul (lMonomial c₁ d₁) (lMonomial c₂ d₂)) (lMonomial (c₁ * c₂) (d₁ + d₂)) := by
  intro k
  unfold lMul lMonomial
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, lCoeff, add_zero]

private theorem lCoeff_monomial_self (c : R) (d : Int) :
    lCoeff (lMonomial c d) d = c := by
  unfold lMonomial
  change (if d = d then c else 0) + 0 = c
  rw [if_pos rfl, add_zero]

private theorem lCoeff_monomial_ne (c : R) (d k : Int) (hne : d ≠ k) :
    lCoeff (lMonomial c d) k = 0 := by
  unfold lMonomial
  change (if d = k then c else 0) + 0 = 0
  rw [if_neg hne, add_zero]

private theorem lCoeff_lOne_zero : lCoeff (lOne R) 0 = 1 :=
  lCoeff_monomial_self (1 : R) 0

private theorem lCoeff_lOne_ne (k : Int) (hk : k ≠ 0) : lCoeff (lOne R) k = 0 :=
  lCoeff_monomial_ne (1 : R) 0 k (Ne.symm hk)

private theorem mul_inv_prod {a b va vb : R} (ha : a * va = 1) (hb : b * vb = 1) :
    (a * b) * (va * vb) = 1 := by
  calc (a * b) * (va * vb) = a * (b * (va * vb)) := mul_assoc _ _ _
    _ = a * ((b * va) * vb) := by rw [← mul_assoc b]
    _ = a * ((va * b) * vb) := by rw [mul_comm b va]
    _ = a * (va * (b * vb)) := by rw [mul_assoc va]
    _ = a * (va * 1) := by rw [hb]
    _ = a * va := by rw [mul_one]
    _ = 1 := ha

private theorem leq_monomial_eq (h10 : (1 : R) ≠ 0) {c₁ c₂ v₁ : R} {d₁ d₂ : Int}
    (hc₁ : c₁ * v₁ = 1) (heq : LEq (lMonomial c₁ d₁) (lMonomial c₂ d₂)) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  have hd : d₁ = d₂ := by
    by_cases h : d₁ = d₂
    · exact h
    · have h0 := heq d₁
      rw [lCoeff_monomial_self, lCoeff_monomial_ne c₂ d₂ d₁ (Ne.symm h)] at h0
      have : (1 : R) = 0 := by rw [← hc₁, h0, zero_mul]
      exact absurd this h10
  subst hd
  have hc := heq d₁
  rw [lCoeff_monomial_self, lCoeff_monomial_self] at hc
  exact ⟨hc, rfl⟩

-- Pure constructive support-list and canonization machinery for Laurent units

private def listMax (a : Int) : List Int → Int
  | [] => a
  | x :: xs => listMax (if a ≤ x then x else a) xs

private def listMin (a : Int) : List Int → Int
  | [] => a
  | x :: xs => listMin (if x ≤ a then x else a) xs

private def dedupInt : List Int → List Int
  | [] => []
  | x :: xs => x :: (dedupInt xs).filter (fun y => decide (y ≠ x))

private theorem mem_dedupInt_iff (l : List Int) (z : Int) : z ∈ dedupInt l ↔ z ∈ l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      unfold dedupInt
      constructor
      · intro h
        cases h with
        | head => exact List.Mem.head xs
        | tail _ hmem =>
            have h' := List.mem_filter.mp hmem
            exact List.Mem.tail x (ih.mp h'.1)
      · intro h
        cases h with
        | head => exact List.Mem.head _
        | tail _ hmem =>
            by_cases hzx : z = x
            · subst hzx; exact List.Mem.head _
            · exact List.Mem.tail x (List.mem_filter.mpr ⟨ih.mpr hmem, by simp only [ne_eq, hzx, not_false_eq_true, decide_true]⟩)

private theorem dedupInt_nodup_head (x : Int) (xs : List Int) :
    x ∉ (dedupInt xs).filter (fun y => decide (y ≠ x)) := by
  intro h
  rw [List.mem_filter] at h
  simp only [ne_eq, not_true_eq_false, decide_false] at h
  exact Bool.false_ne_true h.2

private theorem listMax_ge_init (a : Int) (l : List Int) : a ≤ listMax a l := by
  induction l generalizing a with
  | nil => exact Int.le_refl a
  | cons x xs ih =>
      unfold listMax
      have h1 : a ≤ if a ≤ x then x else a := by split <;> omega
      exact Int.le_trans h1 (ih _)

private theorem listMax_ge_mem (a : Int) (l : List Int) (y : Int) (hy : y ∈ l) :
    y ≤ listMax a l := by
  induction l generalizing a with
  | nil => cases hy
  | cons x xs ih =>
      unfold listMax
      rcases List.mem_cons.mp hy with rfl | hmem
      · have h1 : y ≤ if a ≤ y then y else a := by split <;> omega
        exact Int.le_trans h1 (listMax_ge_init _ xs)
      · exact ih _ hmem

private theorem listMax_mem (a : Int) (l : List Int) : listMax a l ∈ a :: l := by
  induction l generalizing a with
  | nil => exact List.Mem.head []
  | cons x xs ih =>
      unfold listMax
      split
      · rcases List.mem_cons.mp (ih x) with heq | hm
        · rw [heq]; exact List.mem_cons_of_mem a (List.mem_cons_self)
        · exact List.mem_cons_of_mem a (List.mem_cons_of_mem x hm)
      · rcases List.mem_cons.mp (ih a) with heq | hm
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_cons_of_mem x hm)

private theorem listMin_le_init (a : Int) (l : List Int) : listMin a l ≤ a := by
  induction l generalizing a with
  | nil => exact Int.le_refl a
  | cons x xs ih =>
      unfold listMin
      have h1 : (if x ≤ a then x else a) ≤ a := by split <;> omega
      exact Int.le_trans (ih _) h1

private theorem listMin_le_mem (a : Int) (l : List Int) (y : Int) (hy : y ∈ l) :
    listMin a l ≤ y := by
  induction l generalizing a with
  | nil => cases hy
  | cons x xs ih =>
      unfold listMin
      rcases List.mem_cons.mp hy with rfl | hmem
      · have h1 : (if y ≤ a then y else a) ≤ y := by split <;> omega
        exact Int.le_trans (listMin_le_init _ xs) h1
      · exact ih _ hmem

private theorem listMin_mem (a : Int) (l : List Int) : listMin a l ∈ a :: l := by
  induction l generalizing a with
  | nil => exact List.Mem.head []
  | cons x xs ih =>
      unfold listMin
      split
      · rcases List.mem_cons.mp (ih x) with heq | hm
        · rw [heq]; exact List.mem_cons_of_mem a (List.mem_cons_self)
        · exact List.mem_cons_of_mem a (List.mem_cons_of_mem x hm)
      · rcases List.mem_cons.mp (ih a) with heq | hm
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_cons_of_mem x hm)

private theorem filter_ne_length_lt (l : List Int) (m : Int) (hm : m ∈ l) :
    (l.filter fun x => decide (x ≠ m)).length < l.length := by
  induction l with
  | nil => cases hm
  | cons x xs ih =>
      rcases List.mem_cons.mp hm with rfl | hmem
      · rw [List.filter_cons]
        have hd : decide (m ≠ m) = false := decide_eq_false (fun h => h rfl)
        rw [hd, if_neg Bool.false_ne_true]
        have hle := List.length_filter_le (fun y => decide (y ≠ m)) xs
        rw [List.length_cons]
        omega
      · have hlt := ih hmem
        rw [List.filter_cons, List.length_cons]
        by_cases hxm : x = m
        · have hd : decide (x ≠ m) = false := decide_eq_false (fun h => h hxm)
          rw [hd, if_neg Bool.false_ne_true]; omega
        · have hd : decide (x ≠ m) = true := decide_eq_true hxm
          rw [hd, if_pos rfl, List.length_cons]; omega

private theorem lCoeff_eq_zero_of_not_mem_fst (f : RawLaurent R) (k : Int)
    (hk : k ∉ f.map Prod.fst) : lCoeff f k = 0 := by
  induction f with
  | nil => rfl
  | cons t rest ih =>
      have hne : t.1 ≠ k := fun heq => hk (heq ▸ List.Mem.head _)
      have hrest : k ∉ rest.map Prod.fst := fun hm => hk (List.Mem.tail _ hm)
      change (if t.1 = k then t.2 else 0) + lCoeff rest k = 0
      rw [if_neg hne, ih hrest, add_zero]

private theorem lCoeff_map_nodup_eq (S : List Int) (f : RawLaurent R)
    (hnodup : ∀ (a : Int) (l₁ l₂ : List Int), S = l₁ ++ a :: l₂ → a ∉ l₂)
    (k : Int) :
    lCoeff (S.map fun d => (d, lCoeff f d)) k = if k ∈ S then lCoeff f k else 0 := by
  induction S with
  | nil => simp only [List.map_nil, lCoeff, List.not_mem_nil, if_false]
  | cons x xs ih =>
      have hxn : x ∉ xs := hnodup x [] xs rfl
      have hxs : ∀ (a : Int) (l₁ l₂ : List Int), xs = l₁ ++ a :: l₂ → a ∉ l₂ := by
        intro a l₁ l₂ heq
        exact hnodup a (x :: l₁) l₂ (by rw [heq]; rfl)
      rw [List.map_cons]
      change (if x = k then lCoeff f x else 0) + lCoeff (xs.map fun d => (d, lCoeff f d)) k =
        if k ∈ x :: xs then lCoeff f k else 0
      rw [ih hxs]
      by_cases hxk : x = k
      · subst hxk
        rw [if_pos rfl, if_neg hxn, add_zero, if_pos List.mem_cons_self]
      · rw [if_neg hxk, zero_add]
        by_cases hmem : k ∈ xs
        · rw [if_pos hmem, if_pos (List.mem_cons_of_mem x hmem)]
        · have hnot : k ∉ x :: xs := by
            intro hm; cases hm with
            | head => exact hxk rfl
            | tail _ h' => exact hmem h'
          rw [if_neg hmem, if_neg hnot]

private theorem dedupInt_nodup (S : List Int) :
    ∀ (a : Int) (l₁ l₂ : List Int), dedupInt S = l₁ ++ a :: l₂ → a ∉ l₂ := by
  induction S with
  | nil =>
      intro a l₁ l₂ h
      cases l₁ <;> cases h
  | cons x xs ih =>
      intro a l₁ l₂ h
      unfold dedupInt at h
      cases l₁ with
      | nil =>
          injection h with hax htail
          subst hax htail
          exact dedupInt_nodup_head x xs
      | cons y ys =>
          injection h with hxy htail
          intro ha
          have hsub : ∀ (l : List Int) (p : Int → Bool) (u v : List Int),
              l.filter p = u ++ a :: v → a ∈ v →
              ∃ u' v' : List Int, l = u' ++ a :: v' ∧ a ∈ v' := by
            intro l p
            induction l with
            | nil =>
                intro u v hf
                simp only [List.filter_nil] at hf
                cases u <;> cases hf
            | cons z zs ihz =>
                intro u v hf hav
                simp only [List.filter_cons] at hf
                cases hpz : p z with
                | false =>
                    rw [hpz] at hf
                    rcases ihz u v hf hav with ⟨u', v', heq, hm⟩
                    exact ⟨z :: u', v', by rw [heq]; rfl, hm⟩
                | true =>
                    rw [hpz] at hf
                    cases u with
                    | nil =>
                        injection hf with hza hfv
                        subst hza
                        have hm : z ∈ zs := (List.mem_filter.mp (hfv ▸ hav)).1
                        exact ⟨[], zs, rfl, hm⟩
                    | cons w ws =>
                        injection hf with hzw hfv
                        rcases ihz ws v hfv hav with ⟨u', v', heq, hm⟩
                        exact ⟨z :: u', v', by rw [heq]; rfl, hm⟩
          rcases hsub (dedupInt xs) (fun z => decide (z ≠ x)) ys l₂ htail ha with ⟨u', v', heq, hm⟩
          exact ih a u' v' heq hm

private theorem canonize_leq (S : List Int) (f : RawLaurent R)
    (hsupp : ∀ k : Int, k ∉ S → lCoeff f k = 0) :
    LEq f ((dedupInt S).map fun d => (d, lCoeff f d)) := by
  intro k
  rw [lCoeff_map_nodup_eq (dedupInt S) f (dedupInt_nodup S) k]
  by_cases hk : k ∈ S
  · rw [if_pos ((mem_dedupInt_iff S k).mpr hk)]
  · rw [if_neg (fun hm => hk ((mem_dedupInt_iff S k).mp hm)), hsupp k hk]

private theorem lCoeff_lMul_max (S : List Int) (f g : RawLaurent R) (M₁ M₂ : Int)
    (hsupp : ∀ k : Int, k ∉ S → lCoeff f k = 0)
    (hS : ∀ k : Int, k ∈ S → k ≤ M₁)
    (hg : ∀ j : Int, M₂ < j → lCoeff g j = 0) :
    lCoeff (lMul f g) (M₁ + M₂) = lCoeff f M₁ * lCoeff g M₂ := by
  have hcan := canonize_leq S f hsupp
  rw [lMul_congr_left hcan (M₁ + M₂)]
  have haux : ∀ L : List Int, (∀ k : Int, k ∈ L → k ≤ M₁) →
      lCoeff (lMul (L.map fun d => (d, lCoeff f d)) g) (M₁ + M₂) =
        lCoeff (L.map fun d => (d, lCoeff f d)) M₁ * lCoeff g M₂ := by
    intro L hL
    induction L with
    | nil => simp only [List.map_nil, lMul, List.flatMap_nil, lCoeff, zero_mul]
    | cons d ds ih =>
        rw [List.map_cons, lCoeff_lMul_cons, lCoeff_map_shift,
            ih (fun k hk => hL k (List.Mem.tail d hk))]
        change lCoeff f d * lCoeff g (M₁ + M₂ - d) +
            lCoeff (ds.map fun x => (x, lCoeff f x)) M₁ * lCoeff g M₂ =
          ((if d = M₁ then lCoeff f d else 0) +
            lCoeff (ds.map fun x => (x, lCoeff f x)) M₁) * lCoeff g M₂
        rw [add_mul]
        congr 1
        have hdle : d ≤ M₁ := hL d (List.Mem.head ds)
        by_cases hdeq : d = M₁
        · subst hdeq
          rw [if_pos rfl]
          have hsub : d + M₂ - d = M₂ := by omega
          rw [hsub]
        · rw [if_neg hdeq, zero_mul]
          have hgt : M₂ < M₁ + M₂ - d := by omega
          rw [hg _ hgt, mul_zero]
  rw [haux (dedupInt S) (fun k hk => hS k ((mem_dedupInt_iff S k).mp hk)), ← hcan M₁]

private theorem lCoeff_lMul_min (S : List Int) (f g : RawLaurent R) (m₁ m₂ : Int)
    (hsupp : ∀ k : Int, k ∉ S → lCoeff f k = 0)
    (hS : ∀ k : Int, k ∈ S → m₁ ≤ k)
    (hg : ∀ j : Int, j < m₂ → lCoeff g j = 0) :
    lCoeff (lMul f g) (m₁ + m₂) = lCoeff f m₁ * lCoeff g m₂ := by
  have hcan := canonize_leq S f hsupp
  rw [lMul_congr_left hcan (m₁ + m₂)]
  have haux : ∀ L : List Int, (∀ k : Int, k ∈ L → m₁ ≤ k) →
      lCoeff (lMul (L.map fun d => (d, lCoeff f d)) g) (m₁ + m₂) =
        lCoeff (L.map fun d => (d, lCoeff f d)) m₁ * lCoeff g m₂ := by
    intro L hL
    induction L with
    | nil => simp only [List.map_nil, lMul, List.flatMap_nil, lCoeff, zero_mul]
    | cons d ds ih =>
        rw [List.map_cons, lCoeff_lMul_cons, lCoeff_map_shift,
            ih (fun k hk => hL k (List.Mem.tail d hk))]
        change lCoeff f d * lCoeff g (m₁ + m₂ - d) +
            lCoeff (ds.map fun x => (x, lCoeff f x)) m₁ * lCoeff g m₂ =
          ((if d = m₁ then lCoeff f d else 0) +
            lCoeff (ds.map fun x => (x, lCoeff f x)) m₁) * lCoeff g m₂
        rw [add_mul]
        congr 1
        have hdge : m₁ ≤ d := hL d (List.Mem.head ds)
        by_cases hdeq : d = m₁
        · subst hdeq
          rw [if_pos rfl]
          have hsub : d + m₂ - d = m₂ := by omega
          rw [hsub]
        · rw [if_neg hdeq, zero_mul]
          have hlt : m₁ + m₂ - d < m₂ := by omega
          rw [hg _ hlt, mul_zero]
  rw [haux (dedupInt S) (fun k hk => hS k ((mem_dedupInt_iff S k).mp hk)), ← hcan m₁]

private theorem laurent_unit_monomial_aux
    (h10 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (f g : RawLaurent R) (hfg : LEq (lMul f g) (lOne R)) :
    ∀ (n : Nat) (S T : List Int), S.length + T.length ≤ n →
      (∀ k : Int, k ∉ S → lCoeff f k = 0) →
      (∀ j : Int, j ∉ T → lCoeff g j = 0) →
      ∃ (c v : R) (d : Int), c * v = 1 ∧ LEq f (lMonomial c d) := by
  intro n
  induction n with
  | zero =>
      intro S T hlen hS _
      have hSnil : S = [] := by
        cases S with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons] at hlen; omega
      subst hSnil
      have hf0 : LEq f [] := fun k => hS k (List.not_mem_nil)
      have h0 : (0 : R) = 1 := by
        have h := hfg 0
        rw [lMul_congr_left hf0 0] at h
        rw [lCoeff_lOne_zero] at h; exact h
      exact absurd h0.symm h10
  | succ n ih =>
      intro S T hlen hS hT
      cases S with
      | nil =>
          have hf0 : LEq f [] := fun k => hS k (List.not_mem_nil)
          have h0 : (0 : R) = 1 := by
            have h := hfg 0
            rw [lMul_congr_left hf0 0] at h
            rw [lCoeff_lOne_zero] at h; exact h
          exact absurd h0.symm h10
      | cons s₀ ss =>
          cases T with
          | nil =>
              have hg0 : LEq g [] := fun j => hT j (List.not_mem_nil)
              have h0 : (0 : R) = 1 := by
                have h := hfg 0
                rw [lMul_congr_right hg0 0, lMul_comm f [] 0] at h
                rw [lCoeff_lOne_zero] at h; exact h
              exact absurd h0.symm h10
          | cons t₀ ts =>
              let S' := s₀ :: ss
              let T' := t₀ :: ts
              let M₁ := listMax s₀ ss
              let m₁ := listMin s₀ ss
              let M₂ := listMax t₀ ts
              let m₂ := listMin t₀ ts
              have hM₁_mem : M₁ ∈ S' := listMax_mem s₀ ss
              have hm₁_mem : m₁ ∈ S' := listMin_mem s₀ ss
              have hM₂_mem : M₂ ∈ T' := listMax_mem t₀ ts
              have hm₂_mem : m₂ ∈ T' := listMin_mem t₀ ts
              have hS'_len : S'.length = (s₀ :: ss).length := rfl
              have hT'_len : T'.length = (t₀ :: ts).length := rfl
              have hS_max : ∀ k : Int, k ∈ S' → k ≤ M₁ := by
                intro k hk
                rcases List.mem_cons.mp hk with heq | hm
                · rw [heq]; exact listMax_ge_init s₀ ss
                · exact listMax_ge_mem s₀ ss k hm
              have hS_min : ∀ k : Int, k ∈ S' → m₁ ≤ k := by
                intro k hk
                rcases List.mem_cons.mp hk with heq | hm
                · rw [heq]; exact listMin_le_init s₀ ss
                · exact listMin_le_mem s₀ ss k hm
              have hT_max : ∀ j : Int, j ∈ T' → j ≤ M₂ := by
                intro j hj
                rcases List.mem_cons.mp hj with heq | hm
                · rw [heq]; exact listMax_ge_init t₀ ts
                · exact listMax_ge_mem t₀ ts j hm
              have hT_min : ∀ j : Int, j ∈ T' → m₂ ≤ j := by
                intro j hj
                rcases List.mem_cons.mp hj with heq | hm
                · rw [heq]; exact listMin_le_init t₀ ts
                · exact listMin_le_mem t₀ ts j hm
              have hg_gt : ∀ j : Int, M₂ < j → lCoeff g j = 0 := by
                intro j hj
                apply hT j
                intro hm
                have := hT_max j hm
                omega
              have hg_lt : ∀ j : Int, j < m₂ → lCoeff g j = 0 := by
                intro j hj
                apply hT j
                intro hm
                have := hT_min j hm
                omega
              by_cases hhi : 0 < M₁ + M₂
              · have hmul0 : lCoeff f M₁ * lCoeff g M₂ = 0 := by
                  rw [← lCoeff_lMul_max S' f g M₁ M₂ hS hS_max hg_gt, hfg (M₁ + M₂)]
                  exact lCoeff_lOne_ne (M₁ + M₂) (by omega)
                rcases hdom _ _ hmul0 with hf0 | hg0
                · let S'' := S'.filter fun x => decide (x ≠ M₁)
                  have hlt : S''.length < S'.length := filter_ne_length_lt S' M₁ hM₁_mem
                  apply ih S'' T' (by omega)
                  · intro k hk
                    by_cases hkeq : k = M₁
                    · subst hkeq; exact hf0
                    · apply hS k
                      intro hm
                      exact hk (List.mem_filter.mpr ⟨hm, by simp only [ne_eq, hkeq, not_false_eq_true, decide_true]⟩)
                  · exact hT
                · let T'' := T'.filter fun x => decide (x ≠ M₂)
                  have hlt : T''.length < T'.length := filter_ne_length_lt T' M₂ hM₂_mem
                  apply ih S' T'' (by omega) hS
                  · intro j hj
                    by_cases hjeq : j = M₂
                    · subst hjeq; exact hg0
                    · apply hT j
                      intro hm
                      exact hj (List.mem_filter.mpr ⟨hm, by simp only [ne_eq, hjeq, not_false_eq_true, decide_true]⟩)
              · by_cases hlo : m₁ + m₂ < 0
                · have hmul0 : lCoeff f m₁ * lCoeff g m₂ = 0 := by
                    rw [← lCoeff_lMul_min S' f g m₁ m₂ hS hS_min hg_lt, hfg (m₁ + m₂)]
                    exact lCoeff_lOne_ne (m₁ + m₂) (by omega)
                  rcases hdom _ _ hmul0 with hf0 | hg0
                  · let S'' := S'.filter fun x => decide (x ≠ m₁)
                    have hlt : S''.length < S'.length := filter_ne_length_lt S' m₁ hm₁_mem
                    apply ih S'' T' (by omega)
                    · intro k hk
                      by_cases hkeq : k = m₁
                      · subst hkeq; exact hf0
                      · apply hS k
                        intro hm
                        exact hk (List.mem_filter.mpr ⟨hm, by simp only [ne_eq, hkeq, not_false_eq_true, decide_true]⟩)
                    · exact hT
                  · let T'' := T'.filter fun x => decide (x ≠ m₂)
                    have hlt : T''.length < T'.length := filter_ne_length_lt T' m₂ hm₂_mem
                    apply ih S' T'' (by omega) hS
                    · intro j hj
                      by_cases hjeq : j = m₂
                      · subst hjeq; exact hg0
                      · apply hT j
                        intro hm
                        exact hj (List.mem_filter.mpr ⟨hm, by simp only [ne_eq, hjeq, not_false_eq_true, decide_true]⟩)
                · have hm1le : m₁ ≤ M₁ := hS_max m₁ hm₁_mem
                  have hm2le : m₂ ≤ M₂ := hT_max m₂ hm₂_mem
                  have heq1 : m₁ = M₁ := by omega
                  have hsum0 : M₁ + M₂ = 0 := by omega
                  have hprod1 : lCoeff f M₁ * lCoeff g M₂ = 1 := by
                    rw [← lCoeff_lMul_max S' f g M₁ M₂ hS hS_max hg_gt, hsum0, hfg 0]
                    exact lCoeff_lOne_zero
                  refine ⟨lCoeff f M₁, lCoeff g M₂, M₁, hprod1, ?_⟩
                  intro k
                  by_cases hk : k = M₁
                  · subst hk; rw [lCoeff_monomial_self]
                  · rw [lCoeff_monomial_ne _ _ _ (Ne.symm hk)]
                    apply hS k
                    intro hm
                    have h1 := hS_min k hm
                    have h2 := hS_max k hm
                    omega

private theorem isLaurentUnit_iff
    (h10 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (f : RawLaurent R) :
    IsLaurentUnit f ↔ ∃ (c v : R) (d : Int), c * v = 1 ∧ LEq f (lMonomial c d) := by
  constructor
  · rintro ⟨g, hfg⟩
    exact laurent_unit_monomial_aux h10 hdom f g hfg
      ((f.map Prod.fst).length + (g.map Prod.fst).length)
      (f.map Prod.fst) (g.map Prod.fst) (Nat.le_refl _)
      (lCoeff_eq_zero_of_not_mem_fst f) (lCoeff_eq_zero_of_not_mem_fst g)
  · rintro ⟨c, v, d, hcv, hf⟩
    refine ⟨lMonomial v (-d), ?_⟩
    intro k
    rw [lMul_congr_left hf k, lMul_monomial c v d (-d) k, hcv, Int.add_right_neg]
    rfl

private theorem isU0Unit_monomial
    (h10 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    {u : RawLaurent R} (hu : IsU0Unit u) :
    ∃ (c v : R), c * v = 1 ∧ LEq u (lMonomial c 0) := by
  rcases hu with ⟨hu0, g, hg0, hug⟩
  rcases (isLaurentUnit_iff h10 hdom u).mp ⟨g, hug⟩ with ⟨c, v, d, hcv, hu_eq⟩
  rcases (isLaurentUnit_iff h10 hdom g).mp ⟨u, fun k => by rw [lMul_comm g u k]; exact hug k⟩ with
    ⟨c', v', d', hcv', hg_eq⟩
  have h1 : LEq (lMonomial (c * c') (d + d')) (lMonomial (1 : R) 0) := by
    intro k
    rw [← lMul_monomial c c' d d' k, ← lMul_congr hu_eq hg_eq k]
    exact hug k
  have hprod : (c * c') * (v * v') = 1 := mul_inv_prod hcv hcv'
  have hdd' : d + d' = 0 := (leq_monomial_eq h10 hprod h1).2
  have hd_ge : 0 ≤ d := by
    by_cases hneg : d < 0
    · have h0 := hu0 d hneg
      rw [hu_eq d, lCoeff_monomial_self] at h0
      have : (1 : R) = 0 := by rw [← hcv, h0, zero_mul]
      exact absurd this h10
    · omega
  have hd'_ge : 0 ≤ d' := by
    by_cases hneg : d' < 0
    · have h0 := hg0 d' hneg
      rw [hg_eq d', lCoeff_monomial_self] at h0
      have : (1 : R) = 0 := by rw [← hcv', h0, zero_mul]
      exact absurd this h10
    · omega
  have hd0 : d = 0 := by omega
  subst hd0
  exact ⟨c, v, hcv, hu_eq⟩

private theorem isU1Unit_monomial
    (h10 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    {u : RawLaurent R} (hu : IsU1Unit u) :
    ∃ (c v : R), c * v = 1 ∧ LEq u (lMonomial c 0) := by
  rcases hu with ⟨hu1, g, hg1, hug⟩
  rcases (isLaurentUnit_iff h10 hdom u).mp ⟨g, hug⟩ with ⟨c, v, d, hcv, hu_eq⟩
  rcases (isLaurentUnit_iff h10 hdom g).mp ⟨u, fun k => by rw [lMul_comm g u k]; exact hug k⟩ with
    ⟨c', v', d', hcv', hg_eq⟩
  have h1 : LEq (lMonomial (c * c') (d + d')) (lMonomial (1 : R) 0) := by
    intro k
    rw [← lMul_monomial c c' d d' k, ← lMul_congr hu_eq hg_eq k]
    exact hug k
  have hprod : (c * c') * (v * v') = 1 := mul_inv_prod hcv hcv'
  have hdd' : d + d' = 0 := (leq_monomial_eq h10 hprod h1).2
  have hd_le : d ≤ 0 := by
    by_cases hpos : 0 < d
    · have h0 := hu1 d hpos
      rw [hu_eq d, lCoeff_monomial_self] at h0
      have : (1 : R) = 0 := by rw [← hcv, h0, zero_mul]
      exact absurd this h10
    · omega
  have hd'_le : d' ≤ 0 := by
    by_cases hpos : 0 < d'
    · have h0 := hg1 d' hpos
      rw [hg_eq d', lCoeff_monomial_self] at h0
      have : (1 : R) = 0 := by rw [← hcv', h0, zero_mul]
      exact absurd this h10
    · omega
  have hd0 : d = 0 := by omega
  subst hd0
  exact ⟨c, v, hcv, hu_eq⟩

private theorem isU0Unit_const {c v : R} (hcv : c * v = 1) : IsU0Unit (lMonomial c 0) := by
  refine ⟨?_, lMonomial v 0, ?_, ?_⟩
  · intro k hk; exact lCoeff_monomial_ne c 0 k (by omega)
  · intro k hk; exact lCoeff_monomial_ne v 0 k (by omega)
  · intro k; rw [lMul_monomial c v 0 0 k, hcv]; rfl

private theorem isU1Unit_const {c v : R} (hcv : c * v = 1) : IsU1Unit (lMonomial c 0) := by
  refine ⟨?_, lMonomial v 0, ?_, ?_⟩
  · intro k hk; exact lCoeff_monomial_ne c 0 k (by omega)
  · intro k hk; exact lCoeff_monomial_ne v 0 k (by omega)
  · intro k; rw [lMul_monomial c v 0 0 k, hcv]; rfl

private theorem pic_p1_classify
    (h10 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (g : RawLaurent R) (hg : IsLaurentUnit g) :
    ∃ d : Int, LineBundleIso g (lMonomial (1 : R) d) := by
  rcases (isLaurentUnit_iff h10 hdom g).mp hg with ⟨c, v, d, hcv, hgeq⟩
  refine ⟨d, lMonomial (1 : R) 0, lMonomial c 0, isU0Unit_const (mul_one (1 : R)), isU1Unit_const hcv, ?_⟩
  intro k
  rw [lMul_congr_left hgeq k, lMul_monomial c 1 d 0 k, lMul_monomial c 1 0 d k, Int.add_zero, Int.zero_add]

private theorem lineBundleIso_monomial_iff
    (h10 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (d₁ d₂ : Int) :
    LineBundleIso (lMonomial (1 : R) d₁) (lMonomial (1 : R) d₂) ↔ d₁ = d₂ := by
  constructor
  · rintro ⟨u₀, u₁, hu₀, hu₁, heq⟩
    rcases isU0Unit_monomial h10 hdom hu₀ with ⟨c₀, v₀, hcv₀, h0eq⟩
    rcases isU1Unit_monomial h10 hdom hu₁ with ⟨c₁, v₁, hcv₁, h1eq⟩
    have hm : LEq (lMonomial c₀ d₁) (lMonomial c₁ d₂) := by
      intro k
      have h1 := heq k
      rw [lMul_congr_right h0eq k, lMul_monomial 1 c₀ d₁ 0 k, one_mul, Int.add_zero] at h1
      rw [lMul_congr_left h1eq k, lMul_monomial c₁ 1 0 d₂ k, mul_one, Int.zero_add] at h1
      exact h1
    exact (leq_monomial_eq h10 hcv₀ hm).2
  · rintro rfl
    refine ⟨lMonomial (1 : R) 0, lMonomial (1 : R) 0,
      isU0Unit_const (mul_one (1 : R)), isU1Unit_const (mul_one (1 : R)), ?_⟩
    intro k
    rw [lMul_monomial 1 1 d₁ 0 k, lMul_monomial 1 1 0 d₁ k, Int.add_zero, Int.zero_add]

private theorem hasSquareRoot_iff_even
    (h10 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (d : Int) :
    HasSquareRootBundle (lMonomial (1 : R) d) ↔ ∃ k : Int, d = 2 * k := by
  constructor
  · rintro ⟨h, hh, u₀, u₁, hu₀, hu₁, heq⟩
    rcases (isLaurentUnit_iff h10 hdom h).mp hh with ⟨c, v, m, hcv, hheq⟩
    rcases isU0Unit_monomial h10 hdom hu₀ with ⟨c₀, v₀, hcv₀, h0eq⟩
    rcases isU1Unit_monomial h10 hdom hu₁ with ⟨c₁, v₁, hcv₁, h1eq⟩
    have hm : LEq (lMonomial (c * c * c₀) (m + m)) (lMonomial c₁ d) := by
      intro k
      have h1 := heq k
      have hsq : LEq (lMul h h) (lMonomial (c * c) (m + m)) := fun j => by
        rw [lMul_congr hheq hheq j, lMul_monomial c c m m j]
      rw [lMul_congr hsq h0eq k, lMul_monomial (c * c) c₀ (m + m) 0 k, Int.add_zero] at h1
      rw [lMul_congr_left h1eq k, lMul_monomial c₁ 1 0 d k, mul_one, Int.zero_add] at h1
      exact h1
    have hinv : (c * c * c₀) * (v * v * v₀) = 1 := mul_inv_prod (mul_inv_prod hcv hcv) hcv₀
    have hdeg := (leq_monomial_eq h10 hinv hm).2
    exact ⟨m, by omega⟩
  · rintro ⟨m, rfl⟩
    refine ⟨lMonomial (1 : R) m,
      (isLaurentUnit_iff h10 hdom _).mpr ⟨1, 1, m, mul_one 1, fun _ => rfl⟩,
      lMonomial (1 : R) 0, lMonomial (1 : R) 0,
      isU0Unit_const (mul_one (1 : R)), isU1Unit_const (mul_one (1 : R)), ?_⟩
    intro k
    have hsq : LEq (lMul (lMonomial (1 : R) m) (lMonomial (1 : R) m)) (lMonomial (1 : R) (2 * m)) := by
      intro j
      rw [lMul_monomial 1 1 m m j, mul_one]
      have h2m : m + m = 2 * m := by omega
      rw [h2m]
    rw [lMul_congr_left hsq k, lMul_monomial 1 1 (2 * m) 0 k, lMul_monomial 1 1 0 (2 * m) k,
        Int.add_zero, Int.zero_add]

private theorem gerbeClassEq_monomial_iff
    (h10 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (d₁ d₂ : Int) :
    GerbeClassEq (lMonomial (1 : R) d₁) (lMonomial (1 : R) d₂) ↔ ∃ k : Int, d₁ = 2 * k + d₂ := by
  constructor
  · rintro ⟨h, hh, u₀, u₁, hu₀, hu₁, heq⟩
    rcases (isLaurentUnit_iff h10 hdom h).mp hh with ⟨c, v, m, hcv, hheq⟩
    rcases isU0Unit_monomial h10 hdom hu₀ with ⟨c₀, v₀, hcv₀, h0eq⟩
    rcases isU1Unit_monomial h10 hdom hu₁ with ⟨c₁, v₁, hcv₁, h1eq⟩
    have hm : LEq (lMonomial c₀ d₁) (lMonomial (c₁ * (c * c)) (m + m + d₂)) := by
      intro k
      have h1 := heq k
      have hsq : LEq (lMul h h) (lMonomial (c * c) (m + m)) := fun j => by
        rw [lMul_congr hheq hheq j, lMul_monomial c c m m j]
      have hr : LEq (lMul (lMul h h) (lMonomial (1 : R) d₂)) (lMonomial (c * c) (m + m + d₂)) := fun j => by
        rw [lMul_congr_left hsq j, lMul_monomial (c * c) 1 (m + m) d₂ j, mul_one]
      rw [lMul_congr_right h0eq k, lMul_monomial 1 c₀ d₁ 0 k, one_mul, Int.add_zero] at h1
      rw [lMul_congr h1eq hr k, lMul_monomial c₁ (c * c) 0 (m + m + d₂) k, Int.zero_add] at h1
      exact h1
    have hdeg := (leq_monomial_eq h10 hcv₀ hm).2
    exact ⟨m, by omega⟩
  · rintro ⟨m, rfl⟩
    refine ⟨lMonomial (1 : R) m,
      (isLaurentUnit_iff h10 hdom _).mpr ⟨1, 1, m, mul_one 1, fun _ => rfl⟩,
      lMonomial (1 : R) 0, lMonomial (1 : R) 0,
      isU0Unit_const (mul_one (1 : R)), isU1Unit_const (mul_one (1 : R)), ?_⟩
    intro k
    have hr : LEq (lMul (lMul (lMonomial (1 : R) m) (lMonomial (1 : R) m)) (lMonomial (1 : R) d₂))
        (lMonomial (1 : R) (2 * m + d₂)) := by
      intro j
      have hsq : LEq (lMul (lMonomial (1 : R) m) (lMonomial (1 : R) m)) (lMonomial (1 : R) (2 * m)) := by
        intro r; rw [lMul_monomial 1 1 m m r, mul_one]; have h2m : m + m = 2 * m := by omega
        rw [h2m]
      rw [lMul_congr_left hsq j, lMul_monomial 1 1 (2 * m) d₂ j, mul_one]
    rw [lMul_congr_right hr k, lMul_monomial 1 1 (2 * m + d₂) 0 k, lMul_monomial 1 1 0 (2 * m + d₂) k,
        Int.add_zero, Int.zero_add]

private theorem gerbeClassEq_of_monomial_eq
    (h10 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    {g : RawLaurent R} {c v : R} {d e : Int} (hcv : c * v = 1) (hg : LEq g (lMonomial c d)) :
    GerbeClassEq g (lMonomial (1 : R) e) ↔ ∃ k : Int, d = 2 * k + e := by
  constructor
  · rintro ⟨h, hh, u₀, u₁, hu₀, hu₁, heq⟩
    have hmul : LEq (lMul (lMonomial (1 : R) d) (lMul (lMonomial c 0) u₀)) (lMul u₁ (lMul (lMul h h) (lMonomial (1 : R) e))) := by
      intro k
      have h1 : LEq (lMul (lMonomial (1 : R) d) (lMonomial c 0)) g := by
        intro j
        rw [lMul_monomial 1 c d 0 j, one_mul, Int.add_zero, hg j]
      have hassoc : LEq (lMul (lMonomial (1 : R) d) (lMul (lMonomial c 0) u₀))
          (lMul (lMul (lMonomial (1 : R) d) (lMonomial c 0)) u₀) := by
        intro j
        rcases isU0Unit_monomial h10 hdom hu₀ with ⟨c₀, v₀, _, h0eq⟩
        have h00 : (0 : Int) + 0 = 0 := rfl
        rw [lMul_congr_right (lMul_congr_right h0eq) j,
            lMul_congr_right (lMul_monomial c c₀ 0 0) j, h00,
            lMul_monomial 1 (c * c₀) d 0 j, one_mul, Int.add_zero]
        rw [lMul_congr (lMul_monomial 1 c d 0) h0eq j, one_mul, Int.add_zero,
            lMul_monomial c c₀ d 0 j, Int.add_zero]
      rw [hassoc k, lMul_congr_left h1 k]
      exact heq k
    have hu₀' : IsU0Unit (lMul (lMonomial c 0) u₀) := by
      rcases isU0Unit_monomial h10 hdom hu₀ with ⟨c₀, v₀, hcv₀, h0eq⟩
      have hprod : LEq (lMul (lMonomial c 0) u₀) (lMonomial (c * c₀) 0) := by
        intro j; rw [lMul_congr_right h0eq j, lMul_monomial c c₀ 0 0 j]; rfl
      refine ⟨fun j hj => by rw [hprod j]; exact lCoeff_monomial_ne _ 0 j (by omega),
        lMonomial (v * v₀) 0, fun j hj => lCoeff_monomial_ne _ 0 j (by omega), ?_⟩
      intro j
      rw [lMul_congr_left hprod j, lMul_monomial (c * c₀) (v * v₀) 0 0 j]
      have h1 : (c * c₀) * (v * v₀) = 1 := mul_inv_prod hcv hcv₀
      rw [h1]; rfl
    exact (gerbeClassEq_monomial_iff h10 hdom d e).mp ⟨h, hh, lMul (lMonomial c 0) u₀, u₁, hu₀', hu₁, hmul⟩
  · rintro ⟨m, rfl⟩
    refine ⟨lMonomial (1 : R) m,
      (isLaurentUnit_iff h10 hdom _).mpr ⟨1, 1, m, mul_one 1, fun _ => rfl⟩,
      lMonomial (1 : R) 0, lMonomial c 0,
      isU0Unit_const (mul_one (1 : R)), isU1Unit_const hcv, ?_⟩
    intro k
    have hr : LEq (lMul (lMul (lMonomial (1 : R) m) (lMonomial (1 : R) m)) (lMonomial (1 : R) e))
        (lMonomial (1 : R) (2 * m + e)) := by
      intro j
      have hsq : LEq (lMul (lMonomial (1 : R) m) (lMonomial (1 : R) m)) (lMonomial (1 : R) (2 * m)) := by
        intro r; rw [lMul_monomial 1 1 m m r, mul_one]; have h2m : m + m = 2 * m := by omega
        rw [h2m]
      rw [lMul_congr_left hsq j, lMul_monomial 1 1 (2 * m) e j, mul_one]
    rw [lMul_congr_left hg k, lMul_congr_right hr k,
        lMul_monomial c 1 (2 * m + e) 0 k, lMul_monomial c 1 0 (2 * m + e) k,
        Int.add_zero, Int.zero_add]

private theorem part2_laurent_kummer
    (h10 : (1 : R) ≠ 0) (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) :
    (∀ f : RawLaurent R, IsLaurentUnit f ↔
      ∃ (c v : R) (d : Int), c * v = 1 ∧ LEq f (lMonomial c d)) ∧
    (∀ g : RawLaurent R, IsLaurentUnit g →
      ∃ d : Int, LineBundleIso g (lMonomial (1 : R) d)) ∧
    (∀ d₁ d₂ : Int,
      LineBundleIso (lMonomial (1 : R) d₁) (lMonomial (1 : R) d₂) ↔ d₁ = d₂) ∧
    (∀ d : Int, HasSquareRootBundle (lMonomial (1 : R) d) ↔ ∃ k : Int, d = 2 * k) ∧
    HasSquareRootBundle (lMonomial (1 : R) 0) ∧
    ¬ HasSquareRootBundle (lMonomial (1 : R) 1) ∧
    ¬ GerbeClassEq (lMonomial (1 : R) 0) (lMonomial (1 : R) 1) ∧
    (∀ g : RawLaurent R, IsLaurentUnit g →
      (GerbeClassEq g (lMonomial (1 : R) 0) ∨ GerbeClassEq g (lMonomial (1 : R) 1)) ∧
      ¬ (GerbeClassEq g (lMonomial (1 : R) 0) ∧ GerbeClassEq g (lMonomial (1 : R) 1))) := by
  refine ⟨isLaurentUnit_iff h10 hdom, pic_p1_classify h10 hdom, lineBundleIso_monomial_iff h10 hdom,
    hasSquareRoot_iff_even h10 hdom, ?_, ?_, ?_, ?_⟩
  · exact (hasSquareRoot_iff_even h10 hdom 0).mpr ⟨0, by omega⟩
  · intro h
    rcases (hasSquareRoot_iff_even h10 hdom 1).mp h with ⟨k, hk⟩
    omega
  · intro h
    rcases (gerbeClassEq_monomial_iff h10 hdom 0 1).mp h with ⟨k, hk⟩
    omega
  · intro g hg
    rcases (isLaurentUnit_iff h10 hdom g).mp hg with ⟨c, v, d, hcv, hgeq⟩
    constructor
    · by_cases hev : d % 2 = 0
      · left
        exact (gerbeClassEq_of_monomial_eq h10 hdom hcv hgeq).mpr ⟨d / 2, by omega⟩
      · right
        exact (gerbeClassEq_of_monomial_eq h10 hdom hcv hgeq).mpr ⟨d / 2, by omega⟩
    · rintro ⟨h0, h1⟩
      rcases (gerbeClassEq_of_monomial_eq h10 hdom hcv hgeq).mp h0 with ⟨k₀, hk₀⟩
      rcases (gerbeClassEq_of_monomial_eq h10 hdom hcv hgeq).mp h1 with ⟨k₁, hk₁⟩
      omega

end Part2Section

-- ============================================================================
-- Section 3: Part 3 — Explicit Cech / Simplicial 2-Cocycles in H^2(S^2, mu_2)
-- ============================================================================

private theorem sphereIntegral_coboundary (β : Fin 6 → Bool) :
    sphereIntegral (cechCoboundary β) = false := by
  unfold sphereIntegral cechCoboundary
  dsimp only
  cases β ⟨0, by omega⟩ <;> cases β ⟨1, by omega⟩ <;> cases β ⟨2, by omega⟩ <;>
    cases β ⟨3, by omega⟩ <;> cases β ⟨4, by omega⟩ <;> cases β ⟨5, by omega⟩ <;> rfl

private theorem coboundary_iff_integral_false (α : Fin 4 → Bool) :
    (∃ β : Fin 6 → Bool, ∀ f : Fin 4, α f = cechCoboundary β f) ↔ sphereIntegral α = false := by
  constructor
  · rintro ⟨β, hβ⟩
    have hfun : α = cechCoboundary β := funext hβ
    rw [hfun]
    exact sphereIntegral_coboundary β
  · intro hint
    let β : Fin 6 → Bool := fun e =>
      match e.val with
      | 3 => α ⟨3, by omega⟩
      | 4 => α ⟨2, by omega⟩
      | 5 => α ⟨1, by omega⟩
      | _ => false
    refine ⟨β, ?_⟩
    intro f
    rcases f with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ =>
        unfold cechCoboundary
        dsimp only [β]
        unfold sphereIntegral at hint
        cases h0 : α ⟨0, by omega⟩ <;> cases h1 : α ⟨1, by omega⟩ <;>
          cases h2 : α ⟨2, by omega⟩ <;> cases h3 : α ⟨3, by omega⟩ <;>
          simp only [h0, h1, h2, h3] at hint ⊢ <;> cases hint <;> rfl
    | 1, _ =>
        unfold cechCoboundary
        dsimp only [β]
        cases α ⟨1, by omega⟩ <;> rfl
    | 2, _ =>
        unfold cechCoboundary
        dsimp only [β]
        cases α ⟨2, by omega⟩ <;> rfl
    | 3, _ =>
        unfold cechCoboundary
        dsimp only [β]
        cases α ⟨3, by omega⟩ <;> rfl

private theorem sphereIntegral_xor (α₁ α₂ : Fin 4 → Bool) :
    sphereIntegral (fun f => xor (α₁ f) (α₂ f)) = xor (sphereIntegral α₁) (sphereIntegral α₂) := by
  unfold sphereIntegral
  dsimp only
  cases α₁ ⟨0, by omega⟩ <;> cases α₁ ⟨1, by omega⟩ <;> cases α₁ ⟨2, by omega⟩ <;> cases α₁ ⟨3, by omega⟩ <;>
    cases α₂ ⟨0, by omega⟩ <;> cases α₂ ⟨1, by omega⟩ <;> cases α₂ ⟨2, by omega⟩ <;> cases α₂ ⟨3, by omega⟩ <;> rfl

private theorem cohomologous_iff_integral_eq (α₁ α₂ : Fin 4 → Bool) :
    Cohomologous α₁ α₂ ↔ sphereIntegral α₁ = sphereIntegral α₂ := by
  unfold Cohomologous
  rw [coboundary_iff_integral_false (fun f => xor (α₁ f) (α₂ f)), sphereIntegral_xor]
  cases sphereIntegral α₁ <;> cases sphereIntegral α₂ <;> simp

private theorem part3_cech_cocycles :
    (∀ α : Fin 4 → Bool,
      (∃ β : Fin 6 → Bool, ∀ f : Fin 4, α f = cechCoboundary β f) ↔ sphereIntegral α = false) ∧
    (∀ α₁ α₂ : Fin 4 → Bool, Cohomologous α₁ α₂ ↔ sphereIntegral α₁ = sphereIntegral α₂) ∧
    Cohomologous trivCocycle (fun _ => false) ∧
    ¬ Cohomologous trivCocycle p22Cocycle ∧
    (∀ α : Fin 4 → Bool,
      (Cohomologous α trivCocycle ∨ Cohomologous α p22Cocycle) ∧
      ¬ (Cohomologous α trivCocycle ∧ Cohomologous α p22Cocycle)) := by
  have htriv : sphereIntegral trivCocycle = false := rfl
  have hp22 : sphereIntegral p22Cocycle = true := rfl
  refine ⟨coboundary_iff_integral_false, cohomologous_iff_integral_eq, ?_, ?_, ?_⟩
  · exact (cohomologous_iff_integral_eq _ _).mpr rfl
  · intro h
    have heq := (cohomologous_iff_integral_eq _ _).mp h
    rw [htriv, hp22] at heq
    exact Bool.false_ne_true heq
  · intro α
    rw [cohomologous_iff_integral_eq α trivCocycle, cohomologous_iff_integral_eq α p22Cocycle, htriv, hp22]
    cases sphereIntegral α <;> simp

-- ============================================================================
-- Section 4: Part 4 — Concrete Non-Vacuity Witness (R = Int)
-- ============================================================================

private theorem part4_int_witness :
    ∃ (R : Type) (_ : CommRing R),
      (1 : R) ≠ 0 ∧ (1 + 1 : R) ≠ 0 ∧ (∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) := by
  let intRing : CommRing Int := {
    add := Int.add
    add_assoc := Int.add_assoc
    zero := 0
    zero_add := Int.zero_add
    add_zero := Int.add_zero
    nsmul := fun n a => (n : Int) * a
    nsmul_zero := Int.zero_mul
    nsmul_succ := fun n a => by
      change ((n + 1 : Nat) : Int) * a = (n : Int) * a + a
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    add_comm := Int.add_comm
    neg := Int.neg
    sub := Int.sub
    sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
    zsmul := Int.mul
    zsmul_zero' := Int.zero_mul
    zsmul_succ' := fun n a => by
      change ((n + 1 : Nat) : Int) * a = (n : Int) * a + a
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    zsmul_neg' := fun n a => by
      change (Int.negSucc n) * a = -(((n + 1 : Nat) : Int) * a)
      rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.natCast_one]
    neg_add_cancel := Int.add_left_neg
    mul := Int.mul
    left_distrib := Int.mul_add
    right_distrib := Int.add_mul
    zero_mul := Int.zero_mul
    mul_zero := Int.mul_zero
    mul_assoc := Int.mul_assoc
    one := 1
    one_mul := Int.one_mul
    mul_one := Int.mul_one
    mul_comm := Int.mul_comm
    npow := fun n a => Nat.repeat (fun y => y * a) n 1
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl
  }
  refine ⟨Int, intRing, ?_, ?_, ?_⟩
  · change (1 : Int) ≠ 0; omega
  · change (1 : Int) + 1 ≠ 0; omega
  · intro a b hab
    exact Int.mul_eq_zero.mp hab

-- ============================================================================
-- Section 5: Final Assembly of OMA.solution
-- ============================================================================

private theorem main_proof : type_of% @OMA.S_mo_201742.main := by
  refine ⟨?_, ?_, part3_cech_cocycles, part4_int_witness⟩
  · intro R _ _ h2 hdom
    exact ⟨part1a_triv_gerbe h2 hdom, part1b_p22_groupoid hdom, part1c_coarse_moduli⟩
  · intro R _ h10 hdom
    exact part2_laurent_kummer h10 hdom

end OMA.P_mo_201742

theorem OMA.solution : type_of% @OMA.S_mo_201742.main :=
  OMA.P_mo_201742.main_proof
