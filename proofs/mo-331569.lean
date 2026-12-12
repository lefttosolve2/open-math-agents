import OMAStatements.S_mo_331569
import Mathlib
-- Credit: @pankajarm

namespace OMA.X175w2b

open OMA.S_mo_331569

theorem quadNN (i k : ℕ) : 0 ≤ ((k : ℚ) - i) * ((k : ℚ) - i - 1) := by
  rcases le_or_gt k i with h | h
  · have : (k : ℚ) ≤ i := by exact_mod_cast h
    apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
  · have : (i : ℚ) + 1 ≤ k := by exact_mod_cast h
    apply mul_nonneg <;> linarith

theorem quadPos (i k : ℕ) (h : k < i) : 0 < ((k : ℚ) - i) * ((k : ℚ) - i - 1) := by
  have : (k : ℚ) + 1 ≤ i := by exact_mod_cast h
  apply mul_pos_of_neg_of_neg <;> linarith

theorem sgnDiv (E b : ℚ) (hb : b ≠ 0) (s : Bool) (h : if s then E ≤ 0 else 0 ≤ E) :
    0 ≤ (if xor s (decide (b < 0)) then (-1 : ℚ) else 1) * (E / b) := by
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have hd : decide (b < 0) = true := by simp [hneg]
    rw [hd]
    cases s
    · have : E / b ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by simpa using h) hneg.le
      simp; linarith
    · have : 0 ≤ E / b := div_nonneg_of_nonpos (by simpa using h) hneg.le
      simpa using this
  · have hd : decide (b < 0) = false := by simp; exact hpos.le
    rw [hd]
    cases s
    · have : 0 ≤ E / b := div_nonneg (by simpa using h) hpos.le
      simpa using this
    · have : E / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simpa using h) hpos.le
      simp; linarith

theorem sgn_cases (e : Bool) : (if e then (-1 : ℚ) else 1) = 1 ∨ (if e then (-1 : ℚ) else 1) = -1 := by
  cases e <;> simp

theorem part3b : ∀ (W : ℚ × ℚ × ℚ → Prop),
      (∀ p, W p → 0 < p.1) →
      ∀ (P : Fin 3 → ℚ × ℚ) (S : Fin 3 → Bool),
        (∀ idx, IsTangent3 W (P idx).1 (P idx).2 0 0 (S idx)) →
        ∃ i j : Fin 3, i ≠ j ∧
          ∀ p : ℚ × ℚ × ℚ,
            eval3 (P i).1 (P i).2 0 0 p = 0 ↔ eval3 (P j).1 (P j).2 0 0 p = 0 := by
  intro W hW P S hP
  have hb : ∀ idx, (P idx).2 ≠ 0 := by
    intro idx hb0
    obtain ⟨hab, ⟨p, hp, hp0⟩, _⟩ := hP idx
    have ha : (P idx).1 ≠ 0 := by
      rcases hab with h | h | h
      · exact h
      · exact absurd hb0 h
      · exact absurd rfl h
    have := hW p hp
    unfold eval3 at hp0
    rw [hb0] at hp0
    have : (P idx).1 * p.1 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact ha h
    · linarith
  have hev : ∀ idx q, eval3 (P idx).1 (P idx).2 0 0 q = (P idx).2 * (q.2.1 + (P idx).1 / (P idx).2 * q.1) := by
    intro idx q
    have := hb idx
    unfold eval3; field_simp; ring
  let f : Fin 3 → Bool := fun idx => xor (S idx) (decide ((P idx).2 < 0))
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  refine ⟨i, j, hij, ?_⟩
  have sg : ∀ idx q, W q → 0 ≤ (if f idx then (-1 : ℚ) else 1) * (q.2.1 + (P idx).1 / (P idx).2 * q.1) := by
    intro idx q hq
    have h := sgnDiv _ _ (hb idx) (S idx) ((hP idx).2.2 q hq)
    have e : eval3 (P idx).1 (P idx).2 0 0 q / (P idx).2 = q.2.1 + (P idx).1 / (P idx).2 * q.1 := by
      rw [hev]; field_simp [hb idx]
    rw [e] at h; exact h
  obtain ⟨_, ⟨p, hp, hp0⟩, _⟩ := hP i
  obtain ⟨_, ⟨p', hp', hp0'⟩, _⟩ := hP j
  rw [hev] at hp0 hp0'
  have z1 : p.2.1 + (P i).1 / (P i).2 * p.1 = 0 := by
    rcases mul_eq_zero.1 hp0 with h | h
    · exact absurd h (hb i)
    · exact h
  have z2 : p'.2.1 + (P j).1 / (P j).2 * p'.1 = 0 := by
    rcases mul_eq_zero.1 hp0' with h | h
    · exact absurd h (hb j)
    · exact h
  have s1 := sg j p hp
  have s2 := sg i p' hp'
  rw [hf] at s2
  have tc := sgn_cases (f j)
  set t := (if f j then (-1 : ℚ) else 1)
  set ui := (P i).1 / (P i).2
  set uj := (P j).1 / (P j).2
  have pp := hW p hp
  have pp' := hW p' hp'
  have hu : uj = ui := by
    have e1 : 0 ≤ t * ((uj - ui) * p.1) := by
      have : p.2.1 + uj * p.1 = (uj - ui) * p.1 := by linarith
      rw [← this]; exact s1
    have e2 : 0 ≤ t * ((ui - uj) * p'.1) := by
      have : p'.2.1 + ui * p'.1 = (ui - uj) * p'.1 := by linarith
      rw [← this]; exact s2
    rcases tc with ht | ht <;> rw [ht] at e1 e2 <;>
    rcases lt_trichotomy uj ui with h | h | h
    all_goals first | exact h | nlinarith
  have hu' : (P j).1 / (P j).2 = (P i).1 / (P i).2 := hu
  intro q
  rw [hev, hev, hu']
  simp [hb i, hb j]

theorem ev4v (i j k : ℕ) : eval4 (hyper4 i j).1.1 (hyper4 i j).1.2 (hyper4 i j).2.1.1
    (hyper4 i j).2.1.2 (hyper4 i j).2.2 (v4 k) =
    (((j : ℚ) + 1) * ((j : ℚ) + 2)) * (((k : ℚ) - i) * ((k : ℚ) - i - 1)) := by
  simp only [eval4, hyper4, v4]; ring

theorem ev4w (i j m : ℕ) : eval4 (hyper4 i j).1.1 (hyper4 i j).1.2 (hyper4 i j).2.1.1
    (hyper4 i j).2.1.2 (hyper4 i j).2.2 (w4 m) =
    (((i : ℚ) + 1) * ((i : ℚ) + 2)) * (((m : ℚ) - j) * ((m : ℚ) - j - 1)) := by
  simp only [eval4, hyper4, w4]; ring

theorem part4 : ∀ n : ℕ, 2 ≤ n →
      let V₁ : (ℚ × ℚ) × (ℚ × ℚ) → Prop := fun p => ∃ k : Fin n, p = v4 k.1
      let V₂ : (ℚ × ℚ) × (ℚ × ℚ) → Prop := fun p => ∃ m : Fin n, p = w4 m.1
      (∀ p, V₁ p → 1 ≤ p.1.1) ∧
      (∀ q, V₂ q → q.1.1 = 0) ∧
      (∀ i j : Fin (n - 1),
        let H := hyper4 i.1 j.1
        IsTangent4 V₁ H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 false ∧
        IsTangent4 V₂ H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 false ∧
        eval4 H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 (v4 i.1) = 0 ∧
        eval4 H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 (v4 (i.1 + 1)) = 0 ∧
        eval4 H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 (w4 j.1) = 0 ∧
        eval4 H.1.1 H.1.2 H.2.1.1 H.2.1.2 H.2.2 (w4 (j.1 + 1)) = 0 ∧
        v4 i.1 ≠ v4 (i.1 + 1) ∧ w4 j.1 ≠ w4 (j.1 + 1)) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin (n - 1), (i₁ ≠ i₂ ∨ j₁ ≠ j₂) →
        ∃ p : (ℚ × ℚ) × (ℚ × ℚ), (V₁ p ∨ V₂ p) ∧
          ¬ (eval4 (hyper4 i₁.1 j₁.1).1.1 (hyper4 i₁.1 j₁.1).1.2
                   (hyper4 i₁.1 j₁.1).2.1.1 (hyper4 i₁.1 j₁.1).2.1.2 (hyper4 i₁.1 j₁.1).2.2 p = 0 ↔
             eval4 (hyper4 i₂.1 j₂.1).1.1 (hyper4 i₂.1 j₂.1).1.2
                   (hyper4 i₂.1 j₂.1).2.1.1 (hyper4 i₂.1 j₂.1).2.1.2 (hyper4 i₂.1 j₂.1).2.2 p = 0)) := by
  intro n hn
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p ⟨k, rfl⟩
    simp only [v4]
    have : (0 : ℚ) ≤ k.1 := Nat.cast_nonneg _
    linarith
  · rintro p ⟨k, rfl⟩; rfl
  · intro i j
    have hi : i.1 < n := by have := i.2; omega
    have hj : j.1 < n := by have := j.2; omega
    have hnz : (hyper4 i.1 j.1).1.2 ≠ 0 := by simp only [hyper4]; positivity
    refine ⟨⟨Or.inr (Or.inl hnz), ⟨v4 i.1, ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩, ?_⟩,
      ⟨Or.inr (Or.inl hnz), ⟨w4 j.1, ⟨⟨j.1, hj⟩, rfl⟩, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ev4v]; ring
    · rintro p ⟨k, rfl⟩
      simp only [Bool.false_eq_true, if_false]
      rw [ev4v]; exact mul_nonneg (by positivity) (quadNN _ _)
    · rw [ev4w]; ring
    · rintro p ⟨k, rfl⟩
      simp only [Bool.false_eq_true, if_false]
      rw [ev4w]; exact mul_nonneg (by positivity) (quadNN _ _)
    · rw [ev4v]; ring
    · rw [ev4v]; push_cast; ring
    · rw [ev4w]; ring
    · rw [ev4w]; push_cast; ring
    · simp only [v4, ne_eq, Prod.mk.injEq, not_and]; intro h; push_cast at h; linarith
    · intro h
      have h2 := congrArg (fun x => x.2.1) h
      simp only [w4] at h2; push_cast at h2; linarith
  · intro i₁ j₁ i₂ j₂ hne
    have hi₁ : i₁.1 < n := by have := i₁.2; omega
    have hi₂ : i₂.1 < n := by have := i₂.2; omega
    have hj₁ : j₁.1 < n := by have := j₁.2; omega
    have hj₂ : j₂.1 < n := by have := j₂.2; omega
    rcases hne with h | h
    · have h' : i₁.1 ≠ i₂.1 := fun e => h (Fin.ext e)
      rcases lt_or_gt_of_ne h' with hl | hl
      · refine ⟨v4 i₁.1, Or.inl ⟨⟨i₁.1, hi₁⟩, rfl⟩, ?_⟩
        rw [ev4v, ev4v]
        have h1 := quadPos i₂.1 i₁.1 hl
        have h2 : (0 : ℚ) < ((j₂.1 : ℚ) + 1) * ((j₂.1 : ℚ) + 2) := by positivity
        intro hiff
        have := hiff.1 (by ring)
        nlinarith
      · refine ⟨v4 i₂.1, Or.inl ⟨⟨i₂.1, hi₂⟩, rfl⟩, ?_⟩
        rw [ev4v, ev4v]
        have h1 := quadPos i₁.1 i₂.1 hl
        have h2 : (0 : ℚ) < ((j₁.1 : ℚ) + 1) * ((j₁.1 : ℚ) + 2) := by positivity
        intro hiff
        have := hiff.2 (by ring)
        nlinarith
    · have h' : j₁.1 ≠ j₂.1 := fun e => h (Fin.ext e)
      rcases lt_or_gt_of_ne h' with hl | hl
      · refine ⟨w4 j₁.1, Or.inr ⟨⟨j₁.1, hj₁⟩, rfl⟩, ?_⟩
        rw [ev4w, ev4w]
        have h1 := quadPos j₂.1 j₁.1 hl
        have h2 : (0 : ℚ) < ((i₂.1 : ℚ) + 1) * ((i₂.1 : ℚ) + 2) := by positivity
        intro hiff
        have := hiff.1 (by ring)
        nlinarith
      · refine ⟨w4 j₂.1, Or.inr ⟨⟨j₂.1, hj₂⟩, rfl⟩, ?_⟩
        rw [ev4w, ev4w]
        have h1 := quadPos j₁.1 j₂.1 hl
        have h2 : (0 : ℚ) < ((i₁.1 : ℚ) + 1) * ((i₁.1 : ℚ) + 2) := by positivity
        intro hiff
        have := hiff.2 (by ring)
        nlinarith

theorem norm2 (V : ℚ × ℚ → Prop) (a b c : ℚ) (s : Bool) (h : IsTangent2 V a b c s) (hb : b ≠ 0) :
    (∃ p, V p ∧ p.2 + a / b * p.1 - c / b = 0) ∧
    ∀ q, V q → 0 ≤ (if xor s (decide (b < 0)) then (-1 : ℚ) else 1) * (q.2 + a / b * q.1 - c / b) := by
  obtain ⟨_, ⟨p, hp, hp0⟩, hall⟩ := h
  have key : ∀ q : ℚ × ℚ, q.2 + a / b * q.1 - c / b = eval2 a b c q / b := by
    intro q; unfold eval2; field_simp; ring
  refine ⟨⟨p, hp, by rw [key, hp0, zero_div]⟩, ?_⟩
  intro q hq
  have hq' := hall q hq
  rw [key]
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have hd : decide (b < 0) = true := by simp [hneg]
    rw [hd]
    cases s
    · have : eval2 a b c q / b ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by simpa using hq') hneg.le
      simp; linarith
    · have : 0 ≤ eval2 a b c q / b := div_nonneg_of_nonpos (by simpa using hq') hneg.le
      simpa using this
  · have hd : decide (b < 0) = false := by simp; exact hpos.le
    rw [hd]
    cases s
    · have : 0 ≤ eval2 a b c q / b := div_nonneg (by simpa using hq') hpos.le
      simpa using this
    · have : eval2 a b c q / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simpa using hq') hpos.le
      simp; linarith

theorem bne2 (V₁ V₂ : ℚ × ℚ → Prop) (h1 : ∀ p, V₁ p → p.1 < 0) (h2 : ∀ q, V₂ q → 0 < q.1)
    (a b c : ℚ) (s₁ s₂ : Bool) (h : IsBitangent2 V₁ V₂ a b c s₁ s₂) : b ≠ 0 := by
  intro hb
  obtain ⟨⟨hab, ⟨p, hp, hp0⟩, _⟩, ⟨_, ⟨q, hq, hq0⟩, _⟩⟩ := h
  have ha : a ≠ 0 := by rcases hab with h | h; exact h; exact absurd hb h
  have := h1 p hp
  have := h2 q hq
  unfold eval2 at hp0 hq0
  rw [hb] at hp0 hq0
  have : a * (p.1 - q.1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact ha h
  · linarith

theorem dsign (t D E x x' : ℚ) (ht : t = 1 ∨ t = -1) (h : 0 ≤ t * (D * x - E)) (h' : 0 ≤ -t * (D * x' - E)) :
    ∃ y y', (y = x ∨ y = x') ∧ (y' = x ∨ y' = x') ∧ E ≤ D * y ∧ D * y' ≤ E := by
  rcases ht with rfl | rfl
  · exact ⟨x, x', Or.inl rfl, Or.inr rfl, by linarith, by linarith⟩
  · exact ⟨x', x, Or.inr rfl, Or.inl rfl, by linarith, by linarith⟩

theorem keyDE (D E y1 y1' y2 y2' : ℚ) (a1 : y1 < 0) (a1' : y1' < 0) (a2 : 0 < y2) (a2' : 0 < y2')
    (b1 : E ≤ D * y1) (b1' : D * y1' ≤ E) (b2 : E ≤ D * y2) (b2' : D * y2' ≤ E) : D = 0 ∧ E = 0 := by
  rcases lt_trichotomy D 0 with hD | hD | hD
  · nlinarith
  · subst hD; constructor <;> linarith
  · nlinarith

theorem part1a : ∀ (V₁ V₂ : ℚ × ℚ → Prop),
      (∀ p, V₁ p → p.1 < 0) →
      (∀ q, V₂ q → 0 < q.1) →
      ∀ (L : Fin 5 → ℚ × ℚ × ℚ) (S : Fin 5 → Bool × Bool),
        (∀ idx, IsBitangent2 V₁ V₂ (L idx).1 (L idx).2.1 (L idx).2.2 (S idx).1 (S idx).2) →
        ∃ i j : Fin 5, i ≠ j ∧
          ∀ p : ℚ × ℚ,
            eval2 (L i).1 (L i).2.1 (L i).2.2 p = 0 ↔
            eval2 (L j).1 (L j).2.1 (L j).2.2 p = 0 := by
  intro V₁ V₂ h1 h2 L S hL
  let f : Fin 5 → Bool × Bool := fun idx =>
    (xor (S idx).1 (decide ((L idx).2.1 < 0)), xor (S idx).2 (decide ((L idx).2.1 < 0)))
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  refine ⟨i, j, hij, ?_⟩
  have hbi := bne2 V₁ V₂ h1 h2 _ _ _ _ _ (hL i)
  have hbj := bne2 V₁ V₂ h1 h2 _ _ _ _ _ (hL j)
  obtain ⟨⟨p1, hp1, hp1z⟩, hi1⟩ := norm2 _ _ _ _ _ (hL i).1 hbi
  obtain ⟨⟨q1, hq1, hq1z⟩, hi2⟩ := norm2 _ _ _ _ _ (hL i).2 hbi
  obtain ⟨⟨p2, hp2, hp2z⟩, hj1⟩ := norm2 _ _ _ _ _ (hL j).1 hbj
  obtain ⟨⟨q2, hq2, hq2z⟩, hj2⟩ := norm2 _ _ _ _ _ (hL j).2 hbj
  simp only [f, Prod.mk.injEq] at hf
  rw [hf.1] at hi1
  rw [hf.2] at hi2
  set t1 := (if xor (S j).1 (decide ((L j).2.1 < 0)) then (-1 : ℚ) else 1) with ht1
  set t2 := (if xor (S j).2 (decide ((L j).2.1 < 0)) then (-1 : ℚ) else 1) with ht2
  have t1c : t1 = 1 ∨ t1 = -1 := sgn_cases _
  have t2c : t2 = 1 ∨ t2 = -1 := sgn_cases _
  set ui := (L i).1 / (L i).2.1
  set wi := (L i).2.2 / (L i).2.1
  set uj := (L j).1 / (L j).2.1
  set wj := (L j).2.2 / (L j).2.1
  have A1 := hj1 p1 hp1
  have A2 := hi1 p2 hp2
  have B1 := hj2 q1 hq1
  have B2 := hi2 q2 hq2
  have e1 : 0 ≤ t1 * ((uj - ui) * p1.1 - (wj - wi)) := by
    have : p1.2 + uj * p1.1 - wj = (uj - ui) * p1.1 - (wj - wi) := by linarith
    rw [← this]; exact A1
  have e2 : 0 ≤ -t1 * ((uj - ui) * p2.1 - (wj - wi)) := by
    have : p2.2 + ui * p2.1 - wi = -((uj - ui) * p2.1 - (wj - wi)) := by linarith
    rw [neg_mul, ← mul_neg, ← this]; exact A2
  have e3 : 0 ≤ t2 * ((uj - ui) * q1.1 - (wj - wi)) := by
    have : q1.2 + uj * q1.1 - wj = (uj - ui) * q1.1 - (wj - wi) := by linarith
    rw [← this]; exact B1
  have e4 : 0 ≤ -t2 * ((uj - ui) * q2.1 - (wj - wi)) := by
    have : q2.2 + ui * q2.1 - wi = -((uj - ui) * q2.1 - (wj - wi)) := by linarith
    rw [neg_mul, ← mul_neg, ← this]; exact B2
  obtain ⟨y1, y1', hy1, hy1', c1, c1'⟩ := dsign _ _ _ _ _ t1c e1 e2
  obtain ⟨y2, y2', hy2, hy2', c2, c2'⟩ := dsign _ _ _ _ _ t2c e3 e4
  have n1 : y1 < 0 := by rcases hy1 with rfl | rfl; exact h1 _ hp1; exact h1 _ hp2
  have n1' : y1' < 0 := by rcases hy1' with rfl | rfl; exact h1 _ hp1; exact h1 _ hp2
  have n2 : 0 < y2 := by rcases hy2 with rfl | rfl; exact h2 _ hq1; exact h2 _ hq2
  have n2' : 0 < y2' := by rcases hy2' with rfl | rfl; exact h2 _ hq1; exact h2 _ hq2
  obtain ⟨hD, hE⟩ := keyDE _ _ _ _ _ _ n1 n1' n2 n2' c1 c1' c2 c2'
  have hu : uj = ui := by linarith
  have hw : wj = wi := by linarith
  intro p
  have ki : eval2 (L i).1 (L i).2.1 (L i).2.2 p = (L i).2.1 * (p.2 + ui * p.1 - wi) := by
    unfold eval2; simp only [ui, wi]; field_simp; ring
  have kj : eval2 (L j).1 (L j).2.1 (L j).2.2 p = (L j).2.1 * (p.2 + uj * p.1 - wj) := by
    unfold eval2; simp only [uj, wj]; field_simp; ring
  rw [ki, kj, hu, hw]
  simp [hbi, hbj]

theorem part1b : (∀ p, leftSquare p → p.1 < 0) ∧
     (∀ q, rightSquare q → 0 < q.1) ∧
     (∀ idx : Fin 4,
       IsBitangent2 leftSquare rightSquare
         (squareBitangent idx).1 (squareBitangent idx).2.1 (squareBitangent idx).2.2
         (squareBitangentSide idx).1 (squareBitangentSide idx).2) ∧
     (∀ i j : Fin 4, i ≠ j →
       ∃ p : ℚ × ℚ, (leftSquare p ∨ rightSquare p) ∧
         ¬ (eval2 (squareBitangent i).1 (squareBitangent i).2.1 (squareBitangent i).2.2 p = 0 ↔
            eval2 (squareBitangent j).1 (squareBitangent j).2.1 (squareBitangent j).2.2 p = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p (rfl | rfl | rfl | rfl) <;> norm_num
  · rintro p (rfl | rfl | rfl | rfl) <;> norm_num
  · intro idx
    fin_cases idx <;>
      refine ⟨⟨by norm_num [squareBitangent], ?_, ?_⟩, ⟨by norm_num [squareBitangent], ?_, ?_⟩⟩
    all_goals first
      | (rintro p (rfl | rfl | rfl | rfl) <;> norm_num [squareBitangent, squareBitangentSide, eval2])
      | (refine ⟨(-2, 0), ?_, ?_⟩ <;> norm_num [leftSquare, rightSquare, squareBitangent, eval2] <;> done)
      | (refine ⟨(-2, 1), ?_, ?_⟩ <;> norm_num [leftSquare, rightSquare, squareBitangent, eval2] <;> done)
      | (refine ⟨(-1, 0), ?_, ?_⟩ <;> norm_num [leftSquare, rightSquare, squareBitangent, eval2] <;> done)
      | (refine ⟨(-1, 1), ?_, ?_⟩ <;> norm_num [leftSquare, rightSquare, squareBitangent, eval2] <;> done)
      | (refine ⟨(1, 0), ?_, ?_⟩ <;> norm_num [leftSquare, rightSquare, squareBitangent, eval2] <;> done)
      | (refine ⟨(1, 1), ?_, ?_⟩ <;> norm_num [leftSquare, rightSquare, squareBitangent, eval2] <;> done)
      | (refine ⟨(2, 0), ?_, ?_⟩ <;> norm_num [leftSquare, rightSquare, squareBitangent, eval2] <;> done)
      | (refine ⟨(2, 1), ?_, ?_⟩ <;> norm_num [leftSquare, rightSquare, squareBitangent, eval2] <;> done)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
    first
      | (refine ⟨(-2, 1), Or.inl ?_, ?_⟩ <;> norm_num [leftSquare, squareBitangent, eval2] <;> done)
      | (refine ⟨(-2, 0), Or.inl ?_, ?_⟩ <;> norm_num [leftSquare, squareBitangent, eval2] <;> done)
      | (refine ⟨(-1, 0), Or.inl ?_, ?_⟩ <;> norm_num [leftSquare, squareBitangent, eval2] <;> done)

theorem dot_sub : ∀ {d : ℕ} (u v w : Fin d → ℚ), dot u (fun i => v i - w i) = dot u v - dot u w
  | 0, _, _, _ => by simp [dot]
  | d + 1, u, v, w => by
    simp only [dot]
    rw [dot_sub (fun i => u i.succ) (fun i => v i.succ) (fun i => w i.succ)]
    ring

theorem part2 : ∀ (d : ℕ) (V₁ V₂ : (Fin d → ℚ) → Prop) (u : Fin d → ℚ),
      (∃ c : ℚ, IsInnerBitangent V₁ V₂ u c) ↔ SupportsMinkowskiDiffAtZero V₁ V₂ u := by
  intro d V₁ V₂ u
  constructor
  · rintro ⟨c, hu, ⟨v, hv, hvc⟩, hall1, ⟨w, hw, hwc⟩, hall2⟩
    refine ⟨hu, ⟨v, w, hv, hw, ?_⟩, ?_⟩
    · rw [dot_sub]; linarith
    · intro v' w' hv' hw'
      rw [dot_sub]; linarith [hall1 v' hv', hall2 w' hw']
  · rintro ⟨hu, ⟨v, w, hv, hw, h0⟩, hall⟩
    rw [dot_sub] at h0
    refine ⟨dot u v, hu, ⟨v, hv, rfl⟩, ?_, ⟨w, hw, by linarith⟩, ?_⟩
    · intro v' hv'
      have := hall v' w hv' hw
      rw [dot_sub] at this; linarith
    · intro w' hw'
      have := hall v w' hv hw'
      rw [dot_sub] at this; linarith

theorem part3c : ∀ (V₁ V₂ : ℚ × ℚ × ℚ → Prop) (p₁ p₂ p₃ : ℚ × ℚ × ℚ),
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      (V₁ p₁ ∨ V₂ p₁) → (V₁ p₂ ∨ V₂ p₂) → (V₁ p₃ ∨ V₂ p₃) →
      (∃ x y, x ≠ y ∧ V₁ x ∧ V₁ y ∧ (x = p₁ ∨ x = p₂ ∨ x = p₃) ∧ (y = p₁ ∨ y = p₂ ∨ y = p₃)) ∨
      (∃ x y, x ≠ y ∧ V₂ x ∧ V₂ y ∧ (x = p₁ ∨ x = p₂ ∨ x = p₃) ∧ (y = p₁ ∨ y = p₂ ∨ y = p₃)) := by
  intro V₁ V₂ p₁ p₂ p₃ h12 h13 h23 a1 a2 a3
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3
  all_goals first
    | exact Or.inl ⟨p₁, p₂, h12, a1, a2, by tauto, by tauto⟩
    | exact Or.inl ⟨p₁, p₃, h13, a1, a3, by tauto, by tauto⟩
    | exact Or.inl ⟨p₂, p₃, h23, a2, a3, by tauto, by tauto⟩
    | exact Or.inr ⟨p₁, p₂, h12, a1, a2, by tauto, by tauto⟩
    | exact Or.inr ⟨p₁, p₃, h13, a1, a3, by tauto, by tauto⟩
    | exact Or.inr ⟨p₂, p₃, h23, a2, a3, by tauto, by tauto⟩

theorem ev3v (j k : ℕ) : eval3 (plane3 j).1 (plane3 j).2.1 (plane3 j).2.2.1 (plane3 j).2.2.2 (v3 k) =
    ((k : ℚ) - j) * ((k : ℚ) - j - 1) := by
  simp only [eval3, plane3, v3]; ring

theorem ev3w (j k : ℕ) : eval3 (plane3 j).1 (plane3 j).2.1 (plane3 j).2.2.1 (plane3 j).2.2.2 (w3 k) =
    ((k : ℚ) - j) * ((k : ℚ) - j - 1) := by
  simp only [eval3, plane3, w3]; ring

theorem part3a : ∀ n : ℕ, 2 ≤ n →
      let V₁ : ℚ × ℚ × ℚ → Prop := fun p => ∃ k : Fin n, p = v3 k.1
      let V₂ : ℚ × ℚ × ℚ → Prop := fun p => ∃ k : Fin n, p = w3 k.1
      (∀ p, V₁ p → p.2.2 = 0) ∧
      (∀ q, V₂ q → q.2.2 = 1) ∧
      (∀ i : Fin (n - 1),
        let H := plane3 i.1
        IsTangent3 V₁ H.1 H.2.1 H.2.2.1 H.2.2.2 false ∧
        IsTangent3 V₂ H.1 H.2.1 H.2.2.1 H.2.2.2 false ∧
        eval3 H.1 H.2.1 H.2.2.1 H.2.2.2 (v3 i.1) = 0 ∧
        eval3 H.1 H.2.1 H.2.2.1 H.2.2.2 (v3 (i.1 + 1)) = 0 ∧
        eval3 H.1 H.2.1 H.2.2.1 H.2.2.2 (w3 i.1) = 0 ∧
        eval3 H.1 H.2.1 H.2.2.1 H.2.2.2 (w3 (i.1 + 1)) = 0 ∧
        v3 i.1 ≠ v3 (i.1 + 1) ∧ w3 i.1 ≠ w3 (i.1 + 1)) ∧
      (∀ i j : Fin (n - 1), i ≠ j →
        ∃ p : ℚ × ℚ × ℚ, V₁ p ∧
          ¬ (eval3 (plane3 i.1).1 (plane3 i.1).2.1 (plane3 i.1).2.2.1 (plane3 i.1).2.2.2 p = 0 ↔
             eval3 (plane3 j.1).1 (plane3 j.1).2.1 (plane3 j.1).2.2.1 (plane3 j.1).2.2.2 p = 0)) := by
  intro n hn
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p ⟨k, rfl⟩; rfl
  · rintro p ⟨k, rfl⟩; rfl
  · intro i
    have hi : i.1 < n := by have := i.2; omega
    refine ⟨⟨Or.inr (Or.inl (by simp [plane3])), ⟨v3 i.1, ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩, ?_⟩,
      ⟨Or.inr (Or.inl (by simp [plane3])), ⟨w3 i.1, ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ev3v]; ring
    · rintro p ⟨k, rfl⟩
      simp only [Bool.false_eq_true, if_false]
      rw [ev3v]; exact quadNN _ _
    · rw [ev3w]; ring
    · rintro p ⟨k, rfl⟩
      simp only [Bool.false_eq_true, if_false]
      rw [ev3w]; exact quadNN _ _
    · rw [ev3v]; ring
    · rw [ev3v]; push_cast; ring
    · rw [ev3w]; ring
    · rw [ev3w]; push_cast; ring
    · simp only [v3, ne_eq, Prod.mk.injEq, not_and]; intro h; push_cast at h; linarith
    · simp only [w3, ne_eq, Prod.mk.injEq, not_and]; intro h; push_cast at h; linarith
  · intro i j hij
    have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    have hi : i.1 < n := by have := i.2; omega
    have hj : j.1 < n := by have := j.2; omega
    rcases lt_or_gt_of_ne hij' with h | h
    · refine ⟨v3 i.1, ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩
      rw [ev3v, ev3v]
      have := quadPos j.1 i.1 h
      intro hiff
      have : ((i.1 : ℚ) - j.1) * ((i.1 : ℚ) - j.1 - 1) = 0 := hiff.1 (by ring)
      linarith
    · refine ⟨v3 j.1, ⟨⟨j.1, hj⟩, rfl⟩, ?_⟩
      rw [ev3v, ev3v]
      have := quadPos i.1 j.1 h
      intro hiff
      have : ((j.1 : ℚ) - i.1) * ((j.1 : ℚ) - i.1 - 1) = 0 := hiff.2 (by ring)
      linarith

end OMA.X175w2b

theorem OMA.solution : type_of% @OMA.S_mo_331569.main :=
  ⟨OMA.X175w2b.part1a, OMA.X175w2b.part1b, OMA.X175w2b.part2, OMA.X175w2b.part3a,
    OMA.X175w2b.part3b, OMA.X175w2b.part3c, OMA.X175w2b.part4⟩
