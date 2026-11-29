import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2.R3
-- Credit: @C3lly91
-- Two-shift alteration: average over shifts θ ∈ (ZMod P)², keep the points whose coloured
-- image lands in [0, l), bound the surviving progressions by arc counting, delete AP starts.

open Finset

namespace E142R3H1

theorem arc_step {P : ℕ} [NeZero P] (l : ℕ) (h2 : 2 * l ≤ P) (v e : ZMod P)
    (hv : v.val < l) (hw : (v + e).val < l) :
    (e.val ≤ P - e.val ∧ (v + e).val = v.val + e.val) ∨
    (P - e.val < e.val ∧ v.val = (v + e).val + (P - e.val)) := by
  have he : e.val < P := ZMod.val_lt e
  have hvP : v.val < P := ZMod.val_lt v
  have hadd := ZMod.val_add v e
  by_cases hs : v.val + e.val < P
  · rw [Nat.mod_eq_of_lt hs] at hadd
    omega
  · have : (v.val + e.val) % P = v.val + e.val - P := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this] at hadd
    omega

theorem card_single {P : ℕ} [NeZero P] (l : ℕ) (hl : l ≤ P) (t : ZMod P) :
    (univ.filter fun u : ZMod P => (t + u).val < l).card = l := by
  rw [← card_range l]
  refine card_bij' (fun u _ => (t + u).val) (fun k _ => (k : ZMod P) - t) ?_ ?_ ?_ ?_
  · intro u hu; simpa using hu
  · intro k hk
    simp only [mem_range] at hk
    simp [ZMod.val_cast_of_lt (lt_of_lt_of_le hk hl), hk]
  · intro u _; simp
  · intro k hk
    simp only [mem_range] at hk
    simp [ZMod.val_cast_of_lt (lt_of_lt_of_le hk hl)]

theorem card_pair {P : ℕ} [NeZero P] (l : ℕ) (h2 : 2 * l ≤ P) (t e : ZMod P) :
    (univ.filter fun u : ZMod P => (t + u).val < l ∧ (t + u + e).val < l).card
      ≤ l - min e.val (P - e.val) := by
  by_cases hc : e.val ≤ P - e.val
  · calc _ ≤ (range (l - min e.val (P - e.val))).card := by
          refine card_le_card_of_injOn (fun u => (t + u).val) ?_ ?_
          · intro u hu
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
            simp only [coe_range, Set.mem_Iio]
            rcases arc_step l h2 _ _ hu.1 hu.2 with h | h <;> omega
          · intro u _ u' _ h
            have := ZMod.val_injective P h
            simpa using this
      _ = _ := card_range _
  · calc _ ≤ (range (l - min e.val (P - e.val))).card := by
          refine card_le_card_of_injOn (fun u => (t + u + e).val) ?_ ?_
          · intro u hu
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
            simp only [coe_range, Set.mem_Iio]
            rcases arc_step l h2 _ _ hu.1 hu.2 with h | h <;> omega
          · intro u _ u' _ h
            have := ZMod.val_injective P h
            simpa using this
      _ = _ := card_range _

theorem card_triple {P : ℕ} [NeZero P] (l : ℕ) (h2 : 2 * l ≤ P) (t e : ZMod P) :
    (univ.filter fun u : ZMod P =>
        (t + u).val < l ∧ (t + u + e).val < l ∧ (t + u + e + e).val < l).card
      ≤ l - 2 * min e.val (P - e.val) := by
  by_cases hc : e.val ≤ P - e.val
  · calc _ ≤ (range (l - 2 * min e.val (P - e.val))).card := by
          refine card_le_card_of_injOn (fun u => (t + u).val) ?_ ?_
          · intro u hu
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
            simp only [coe_range, Set.mem_Iio]
            rcases arc_step l h2 _ _ hu.1 hu.2.1 with h | h <;>
            rcases arc_step l h2 _ _ hu.2.1 hu.2.2 with h' | h' <;> omega
          · intro u _ u' _ h
            have := ZMod.val_injective P h
            simpa using this
      _ = _ := card_range _
  · calc _ ≤ (range (l - 2 * min e.val (P - e.val))).card := by
          refine card_le_card_of_injOn (fun u => (t + u + e + e).val) ?_ ?_
          · intro u hu
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
            simp only [coe_range, Set.mem_Iio]
            rcases arc_step l h2 _ _ hu.1 hu.2.1 with h | h <;>
            rcases arc_step l h2 _ _ hu.2.1 hu.2.2 with h' | h' <;> omega
          · intro u _ u' _ h
            have := ZMod.val_injective P h
            simpa using this
      _ = _ := card_range _

/-- the shift coordinate used by colour `κ` -/
def T {P : ℕ} (κ : Bool) (θ : ZMod P × ZMod P) : ZMod P := if κ then θ.2 else θ.1

theorem card_T {P : ℕ} [NeZero P] (κ : Bool) (q : ZMod P → Prop) [DecidablePred q] :
    (univ.filter fun θ : ZMod P × ZMod P => q (T κ θ)).card = P * (univ.filter q).card := by
  cases κ
  · have : (univ.filter fun θ : ZMod P × ZMod P => q (T false θ))
        = (univ.filter q) ×ˢ (univ : Finset (ZMod P)) := by
      ext θ; simp [T]
    rw [this, card_product, card_univ, ZMod.card, Nat.mul_comm]
  · have : (univ.filter fun θ : ZMod P × ZMod P => q (T true θ))
        = (univ : Finset (ZMod P)) ×ˢ (univ.filter q) := by
      ext θ; simp [T]
    rw [this, card_product, card_univ, ZMod.card]

theorem card_T2 {P : ℕ} [NeZero P] (κ : Bool) (p q : ZMod P → Prop) [DecidablePred p]
    [DecidablePred q] :
    (univ.filter fun θ : ZMod P × ZMod P => p (T κ θ) ∧ q (T (!κ) θ)).card
      = (univ.filter p).card * (univ.filter q).card := by
  cases κ
  · have : (univ.filter fun θ : ZMod P × ZMod P => p (T false θ) ∧ q (T (!false) θ))
        = (univ.filter p) ×ˢ (univ.filter q) := by
      ext θ; simp [T]
    rw [this, card_product]
  · have : (univ.filter fun θ : ZMod P × ZMod P => p (T true θ) ∧ q (T (!true) θ))
        = (univ.filter q) ×ˢ (univ.filter p) := by
      ext θ; simp [T, and_comm]
    rw [this, card_product, Nat.mul_comm]


theorem bound_T {P : ℕ} [NeZero P] (κ : Bool) {X : ZMod P × ZMod P → Prop} [DecidablePred X]
    {q : ZMod P → Prop} [DecidablePred q] {m : ℕ} (hq : (univ.filter q).card ≤ m)
    (hX : ∀ θ, X θ → q (T κ θ)) : (univ.filter X).card ≤ P * m := by
  calc (univ.filter X).card ≤ (univ.filter fun θ : ZMod P × ZMod P => q (T κ θ)).card := by
        apply card_le_card
        intro θ hθ
        simp only [mem_filter, mem_univ, true_and] at hθ ⊢
        exact hX θ hθ
    _ = P * (univ.filter q).card := card_T κ q
    _ ≤ P * m := Nat.mul_le_mul_left _ hq

theorem bound_T2 {P : ℕ} [NeZero P] (κ : Bool) {X : ZMod P × ZMod P → Prop} [DecidablePred X]
    {p q : ZMod P → Prop} [DecidablePred p] [DecidablePred q] {m n : ℕ}
    (hp : (univ.filter p).card ≤ m) (hq : (univ.filter q).card ≤ n)
    (hX : ∀ θ, X θ → p (T κ θ) ∧ q (T (!κ) θ)) : (univ.filter X).card ≤ m * n := by
  calc (univ.filter X).card
        ≤ (univ.filter fun θ : ZMod P × ZMod P => p (T κ θ) ∧ q (T (!κ) θ)).card := by
        apply card_le_card
        intro θ hθ
        simp only [mem_filter, mem_univ, true_and] at hθ ⊢
        exact hX θ hθ
    _ = (univ.filter p).card * (univ.filter q).card := card_T2 κ p q
    _ ≤ m * n := Nat.mul_le_mul hp hq

/-- the per-progression weight from the hypothesis -/
def W {P : ℕ} (l : ℕ) (c : ℕ → Bool) (S : Bool → ZMod P) (a d : ℕ) : ℕ :=
  let r (x d : ℕ) := let v := (S (c x) * (d : ZMod P)).val; min v (P - v)
  let y := a + d; let z := y + d
  if c a = c y then (if c a = c z then P * (l - 2 * r a d) else l * (l - r a d))
  else if c a = c z then l * (l - r a (2 * d)) else l * (l - r y d)

theorem ap_count {P : ℕ} [NeZero P] (l : ℕ) (h2 : 2 * l ≤ P) (c : ℕ → Bool)
    (S : Bool → ZMod P) (a d : ℕ) :
    (univ.filter fun θ : ZMod P × ZMod P =>
        (S (c a) * (a : ZMod P) + T (c a) θ).val < l ∧
        (S (c (a + d)) * ((a + d : ℕ) : ZMod P) + T (c (a + d)) θ).val < l ∧
        (S (c (a + 2 * d)) * ((a + 2 * d : ℕ) : ZMod P) + T (c (a + 2 * d)) θ).val < l).card
      ≤ (let r (x d : ℕ) := let v := (S (c x) * (d : ZMod P)).val; min v (P - v)
         let y := a + d; let z := y + d
         if c a = c y then (if c a = c z then P * (l - 2 * r a d) else l * (l - r a d))
         else if c a = c z then l * (l - r a (2 * d)) else l * (l - r y d)) := by
  have hz : a + d + d = a + 2 * d := by omega
  simp only [hz]
  have hl : l ≤ P := by omega
  have ey : S (c a) * ((a + d : ℕ) : ZMod P) = S (c a) * (a : ZMod P) + S (c a) * (d : ZMod P) := by
    push_cast; ring
  split_ifs with h1 h2' h3
  · -- all one colour
    refine bound_T (c a) (card_triple l h2 (S (c a) * (a : ZMod P)) (S (c a) * (d : ZMod P))) ?_
    intro θ hθ
    rw [← h1, ← h2'] at hθ
    obtain ⟨h₁, h₂, h₃⟩ := hθ
    refine ⟨h₁, ?_, ?_⟩
    · convert h₂ using 2; rw [ey]; ring
    · convert h₃ using 2; push_cast; ring
  · -- a, y share a colour; z has the other
    have hz' : c (a + 2 * d) = !c a := by cases h : c a <;> cases h' : c (a + 2 * d) <;> simp_all
    rw [Nat.mul_comm l]
    refine bound_T2 (c a) (card_pair l h2 (S (c a) * (a : ZMod P)) (S (c a) * (d : ZMod P)))
      (card_single l hl (S (!c a) * ((a + 2 * d : ℕ) : ZMod P))).le ?_
    intro θ hθ
    rw [← h1, hz'] at hθ
    obtain ⟨h₁, h₂, h₃⟩ := hθ
    refine ⟨⟨h₁, ?_⟩, h₃⟩
    convert h₂ using 2; rw [ey]; ring
  · -- a, z share a colour; y has the other
    have hy' : c (a + d) = !c a := by cases h : c a <;> cases h' : c (a + d) <;> simp_all
    rw [Nat.mul_comm l]
    refine bound_T2 (c a)
      (card_pair l h2 (S (c a) * (a : ZMod P)) (S (c a) * ((2 * d : ℕ) : ZMod P)))
      (card_single l hl (S (!c a) * ((a + d : ℕ) : ZMod P))).le ?_
    intro θ hθ
    rw [← h3, hy'] at hθ
    obtain ⟨h₁, h₂, h₃⟩ := hθ
    refine ⟨⟨h₁, ?_⟩, h₂⟩
    convert h₃ using 2; push_cast; ring
  · -- y, z share the colour opposite to a
    have hy' : c (a + d) = !c a := by cases h : c a <;> cases h' : c (a + d) <;> simp_all
    have hz' : c (a + 2 * d) = c (a + d) := by
      cases h : c a <;> cases h' : c (a + 2 * d) <;> simp_all
    have hn : (!c (a + d)) = c a := by rw [hy', Bool.not_not]
    rw [Nat.mul_comm l]
    refine bound_T2 (c (a + d))
      (card_pair l h2 (S (c (a + d)) * ((a + d : ℕ) : ZMod P)) (S (c (a + d)) * (d : ZMod P)))
      (card_single l hl (S (c a) * (a : ZMod P))).le ?_
    intro θ hθ
    rw [hz'] at hθ
    obtain ⟨h₁, h₂, h₃⟩ := hθ
    refine ⟨⟨h₂, ?_⟩, by rw [hn]; exact h₁⟩
    convert h₃ using 2; push_cast; ring


theorem main {P : ℕ} [NeZero P] (N : ℕ) (A : Finset ℕ) (b l : ℕ) (h2 : 2 * l ≤ P)
    (c : ℕ → Bool) (S : Bool → ZMod P)
    (h : P ^ 2 * b + (∑ p ∈ (A ×ˢ Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A), W l c S p.1 p.2) ≤ P * A.card * l) :
    ∃ B ⊆ A, b ≤ B.card ∧
      ((B ×ˢ Icc 1 N).filter fun p => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B).card = 0 := by
  classical
  have hl : l ≤ P := by omega
  let keep : ZMod P × ZMod P → ℕ → Prop := fun θ x => (S (c x) * (x : ZMod P) + T (c x) θ).val < l
  let C : ZMod P × ZMod P → Finset ℕ := fun θ => A.filter (keep θ)
  let AP : Finset ℕ → Finset (ℕ × ℕ) := fun X =>
    (X ×ˢ Icc 1 N).filter fun p => p.1 + p.2 ∈ X ∧ p.1 + 2 * p.2 ∈ X
  have hC : ∑ θ, (C θ).card = P * A.card * l := by
    have hx : ∀ x ∈ A, (univ.filter fun θ : ZMod P × ZMod P => keep θ x).card = P * l := by
      intro x _
      have h' := card_T (c x) (fun u => (S (c x) * (x : ZMod P) + u).val < l)
      rw [card_single l hl] at h'
      convert h' using 2
    calc ∑ θ, (C θ).card
        = ∑ x ∈ A, (univ.filter fun θ : ZMod P × ZMod P => keep θ x).card := by
          simp only [C, card_filter]; exact sum_comm
      _ = ∑ x ∈ A, P * l := sum_congr rfl hx
      _ = P * A.card * l := by rw [sum_const, smul_eq_mul]; ring
  have hAP : ∑ θ, (AP (C θ)).card
      ≤ ∑ p ∈ AP A, W l c S p.1 p.2 := by
    calc ∑ θ, (AP (C θ)).card
        ≤ ∑ θ, ((AP A).filter fun p =>
            keep θ p.1 ∧ keep θ (p.1 + p.2) ∧ keep θ (p.1 + 2 * p.2)).card := by
          apply sum_le_sum
          intro θ _
          apply card_le_card
          intro p hp
          simp only [AP, C, mem_filter, mem_product] at hp ⊢
          exact ⟨⟨⟨hp.1.1.1, hp.1.2⟩, hp.2.1.1, hp.2.2.1⟩, hp.1.1.2, hp.2.1.2, hp.2.2.2⟩
      _ = ∑ p ∈ AP A, (univ.filter fun θ : ZMod P × ZMod P =>
            keep θ p.1 ∧ keep θ (p.1 + p.2) ∧ keep θ (p.1 + 2 * p.2)).card := by
          simp only [card_filter]; exact sum_comm
      _ ≤ _ := sum_le_sum fun p _ => ap_count l h2 c S p.1 p.2
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ (univ : Finset (ZMod P × ZMod P)),
      b + (AP (C θ)).card ≤ (C θ).card := by
    apply exists_le_of_sum_le univ_nonempty
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul, hC]
    calc P * P * b + ∑ θ, (AP (C θ)).card ≤ P ^ 2 * b + ∑ p ∈ AP A, W l c S p.1 p.2 := by
          rw [sq]; exact Nat.add_le_add_left hAP _
      _ ≤ _ := h
  set D := C θ with hD
  have hDA : D ⊆ A := filter_subset _ _
  let B := D.filter fun x => ∀ d ∈ Icc 1 N, ¬ (x + d ∈ D ∧ x + 2 * d ∈ D)
  have hBD : B ⊆ D := filter_subset _ _
  refine ⟨B, hBD.trans hDA, ?_, ?_⟩
  · have hsplit := card_filter_add_card_filter_not (s := D)
      (fun x => ∀ d ∈ Icc 1 N, ¬ (x + d ∈ D ∧ x + 2 * d ∈ D))
    have hbad : (D.filter fun x => ¬ ∀ d ∈ Icc 1 N, ¬ (x + d ∈ D ∧ x + 2 * d ∈ D)).card
        ≤ (AP D).card := by
      calc _ ≤ ((AP D).image Prod.fst).card := by
            apply card_le_card
            intro x hx
            simp only [mem_filter, not_forall, not_not] at hx
            obtain ⟨hxD, d, hd, hd'⟩ := hx
            simp only [mem_image]
            exact ⟨(x, d), by simp only [AP, mem_filter, mem_product]; exact ⟨⟨hxD, hd⟩, hd'⟩, rfl⟩
        _ ≤ _ := card_image_le
    have : B.card = (D.filter fun x => ∀ d ∈ Icc 1 N, ¬ (x + d ∈ D ∧ x + 2 * d ∈ D)).card := rfl
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro p hp hAPB
    simp only [mem_product] at hp
    have h1 := (mem_filter.mp hp.1).2 p.2 hp.2
    exact h1 ⟨hBD hAPB.1, hBD hAPB.2⟩

end E142R3H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R3.H1 := by
  intro N A P hp
  let := hp
  intro lo hi b s₀ s₁ _ h64 _ h
  exact E142R3H1.main N A b (P / 64) (by omega) (fun x => decide (x ∈ Icc lo hi))
    (fun κ => if κ then s₁ else s₀) h
