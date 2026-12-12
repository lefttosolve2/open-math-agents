import OMAStatements.S_mo_488075
import Mathlib

namespace OMA.P_mo_488075

open OMA.S_mo_488075

theorem D_add : ∀ (n : Nat) (f g : KoszulChain n) (m : Vec Nat n) (S : Vec Bool n),
    koszulD n (fun m S => f m S + g m S) m S = koszulD n f m S + koszulD n g m S := by
  intro n
  induction n with
  | zero => intro f g m S; cases m; cases S; simp [koszulD]
  | succ n ih =>
    intro f g m S
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;> simp only [koszulD, ih] <;> ring

theorem D_neg : ∀ (n : Nat) (f : KoszulChain n) (m : Vec Nat n) (S : Vec Bool n),
    koszulD n (fun m S => - f m S) m S = - koszulD n f m S := by
  intro n
  induction n with
  | zero => intro f m S; cases m; cases S; simp [koszulD]
  | succ n ih =>
    intro f m S
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;> simp only [koszulD, ih] <;> ring

theorem D_zero : ∀ (n : Nat) (m : Vec Nat n) (S : Vec Bool n),
    koszulD n (fun _ _ => 0) m S = 0 := by
  intro n
  induction n with
  | zero => intro m S; cases m; cases S; simp [koszulD]
  | succ n ih =>
    intro m S
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;> simp only [koszulD, ih] <;> simp

theorem H_zero : ∀ (n : Nat) (m : Vec Nat n) (S : Vec Bool n),
    koszulH n (fun _ _ => 0) m S = 0 := by
  intro n
  induction n with
  | zero => intro m S; cases m; cases S; simp [koszulH]
  | succ n ih =>
    intro m S
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;> simp only [koszulH, ih]

theorem D_sq : ∀ (n : Nat) (f : KoszulChain n) (m : Vec Nat n) (S : Vec Bool n),
    koszulD n (koszulD n f) m S = 0 := by
  intro n
  induction n with
  | zero => intro f m S; cases m; cases S; simp [koszulD]
  | succ n ih =>
    intro f m S
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;> simp only [koszulD, D_add, D_neg, zero_add, ih] <;> ring

theorem DH : ∀ (n : Nat) (f : KoszulChain n) (m : Vec Nat n) (S : Vec Bool n),
    koszulD n (koszulH n f) m S + koszulH n (koszulD n f) m S =
      if isZeroVec m && isFalseVec S then 0 else f m S := by
  intro n
  induction n with
  | zero => intro f m S; cases m; cases S; simp [koszulD, koszulH, isZeroVec, isFalseVec]
  | succ n ih =>
    intro f m S
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;>
          simp only [koszulD, koszulH, D_add, D_neg, D_zero, zero_add, add_zero, ih,
            isZeroVec, isFalseVec] <;> simp <;> ring

theorem isZero_eq : ∀ (n : Nat) (m : Vec Nat n), isZeroVec m = true → m = zeroVec n := by
  intro n
  induction n with
  | zero => intro m _; cases m; rfl
  | succ n ih =>
    intro m h
    cases m with
    | cons a m =>
      simp [isZeroVec] at h
      rw [h.1, ih m h.2]; rfl

theorem isFalse_eq : ∀ (n : Nat) (S : Vec Bool n), isFalseVec S = true → S = falseVec n := by
  intro n
  induction n with
  | zero => intro S _; cases S; rfl
  | succ n ih =>
    intro S h
    cases S with
    | cons b S =>
      simp [isFalseVec] at h
      rw [h.1, ih S h.2]; rfl

theorem D_supp : ∀ (n : Nat) (w : Vec Nat n) (f : KoszulChain n) (m : Vec Nat n) (S : Vec Bool n),
    (∀ m' S', popcount S' = popcount S + 1 → wtDeg w m' S' = wtDeg w m S → f m' S' = 0) →
    koszulD n f m S = 0 := by
  intro n
  induction n with
  | zero => intro w f m S _; cases m; cases S; simp [koszulD]
  | succ n ih =>
    intro w f m S hf
    cases w with
    | cons w0 ws =>
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b
        · have h2 : koszulD n (fun m' S' => f (.cons a m') (.cons false S')) m S = 0 := by
            apply ih ws
            intro m' S' h1 h2
            apply hf
            · simp [popcount, h1]
            · simp only [wtDeg, dotNat, dotBool] at h2 ⊢; (try simp at h2 ⊢); linarith
          cases a with
          | zero => simp only [koszulD]; simpa using h2
          | succ a =>
            simp only [koszulD]
            rw [h2, add_zero]
            apply hf
            · simp [popcount]; omega
            · simp only [wtDeg, dotNat, dotBool]; simp; ring
        · have h3 : koszulD n (fun m' S' => f (.cons a m') (.cons true S')) m S = 0 := by
            apply ih ws
            intro m' S' h1 h2
            apply hf
            · simp [popcount] at h1 ⊢; omega
            · simp only [wtDeg, dotNat, dotBool] at h2 ⊢; (try simp at h2 ⊢); linarith
          cases a <;> simp only [koszulD] <;> rw [h3] <;> simp

theorem H_supp : ∀ (n : Nat) (w : Vec Nat n) (f : KoszulChain n) (m : Vec Nat n) (S : Vec Bool n),
    (∀ m' S', popcount S' + 1 = popcount S → wtDeg w m' S' = wtDeg w m S → f m' S' = 0) →
    koszulH n f m S = 0 := by
  intro n
  induction n with
  | zero => intro w f m S _; cases m; cases S; simp [koszulH]
  | succ n ih =>
    intro w f m S hf
    cases w with
    | cons w0 ws =>
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b
        · cases a with
          | zero =>
            simp only [koszulH]
            apply ih ws
            intro m' S' h1 h2
            apply hf
            · simp [popcount] at h1 ⊢; omega
            · simp only [wtDeg, dotNat, dotBool] at h2 ⊢; (try simp at h2 ⊢); linarith
          | succ a => simp only [koszulH]
        · simp only [koszulH]
          apply hf
          · simp [popcount]; omega
          · simp only [wtDeg, dotNat, dotBool]; simp; ring

theorem part1 :
    ((∀ (r : Nat) (f : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r),
        koszulD r (koszulD r f) m S = 0) ∧
     (∀ (r : Nat) (f : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r),
        koszulD r (koszulH r f) m S + koszulH r (koszulD r f) m S =
          if isZeroVec m && isFalseVec S then 0 else f m S) ∧
     (∀ (r : Nat) (f : KoszulChain r),
        (∀ m S, koszulD r f m S = 0) → f (zeroVec r) (falseVec r) = 0 →
        ∃ g : KoszulChain r, ∀ m S, koszulD r g m S = f m S) ∧
     (∀ (r : Nat) (w : Vec Nat r) (p q : Nat) (f : KoszulChain r),
        IsHomog w (p + 1) q f → IsHomog w p q (koszulD r f)) ∧
     (∀ (r : Nat) (w : Vec Nat r) (p q : Nat) (f : KoszulChain r),
        IsHomog w p q f → IsHomog w (p + 1) q (koszulH r f))) := by
  refine ⟨D_sq, DH, ?_, ?_, ?_⟩
  · intro r f hd h0
    refine ⟨koszulH r f, fun m S => ?_⟩
    have e := DH r f m S
    have hz : koszulD r f = fun _ _ => 0 := by funext m S; exact hd m S
    rw [hz, H_zero, add_zero] at e
    rw [e]
    split
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      rw [isZero_eq r m hc.1, isFalse_eq r S hc.2, h0]
    · rfl
  · intro r w p q f hf m S hc
    apply D_supp r w
    intro m' S' h1 h2
    apply hf
    rcases hc with hc | hc
    · left; omega
    · right; omega
  · intro r w p q f hf m S hc
    apply H_supp r w
    intro m' S' h1 h2
    apply hf
    rcases hc with hc | hc
    · left; omega
    · right; omega

theorem sumInt_eq : ∀ (n : Nat) (g : Nat → Int), sumInt n g = ∑ k ∈ Finset.range (n + 1), g k := by
  intro n g
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem sumNat_eq : ∀ (n : Nat) (g : Nat → Nat), sumNat n g = ∑ k ∈ Finset.range (n + 1), g k := by
  intro n g
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem extRank_big_p : ∀ (r : Nat) (w : Vec Nat r) (p q : Nat), r < p → extRank w p q = 0 := by
  intro r
  induction r with
  | zero => intro w p q h; cases w; simp [extRank]; omega
  | succ n ih =>
    intro w p q h
    cases w with
    | cons a ws =>
      simp only [extRank]
      rw [ih ws p q (by omega)]
      split_ifs
      · rw [ih ws _ _ (by omega)]
      · rfl

theorem extRank_big_q : ∀ (r : Nat) (w : Vec Nat r) (p q : Nat), sumVec w < q → extRank w p q = 0 := by
  intro r
  induction r with
  | zero => intro w p q h; cases w; simp [extRank, sumVec] at h ⊢; omega
  | succ n ih =>
    intro w p q h
    cases w with
    | cons a ws =>
      simp only [extRank, sumVec] at h ⊢
      rw [ih ws p q (by omega)]
      split_ifs
      · rw [ih ws _ _ (by omega)]
      · rfl

theorem sgn_succ (p : Nat) :
    (if (p + 1) % 2 = 0 then (1 : Int) else -1) = -(if p % 2 = 0 then (1 : Int) else -1) := by
  split_ifs <;> omega

theorem part2a : ∀ (r : Nat) (w : Vec Nat r) (n : Nat),
    extEuler w n = ∑ p ∈ Finset.range (r + 1),
      (if p % 2 = 0 then (1 : Int) else -1) * (extRank w p n : Int) := by
  intro r
  induction r with
  | zero => intro w n; cases w; simp [extEuler, extRank]
  | succ r ih =>
    intro w n
    cases w with
    | cons a ws =>
      have A : ∑ p ∈ Finset.range (r + 1 + 1),
          (if p % 2 = 0 then (1 : Int) else -1) * (extRank ws p n : Int) =
          ∑ p ∈ Finset.range (r + 1),
          (if p % 2 = 0 then (1 : Int) else -1) * (extRank ws p n : Int) := by
        rw [Finset.sum_range_succ, extRank_big_p r ws (r + 1) n (by omega)]; simp
      have B : ∑ p ∈ Finset.range (r + 1 + 1),
          (if p % 2 = 0 then (1 : Int) else -1) *
            (((if 1 ≤ p ∧ a ≤ n then extRank ws (p - 1) (n - a) else 0 : Nat)) : Int) =
          - (if a ≤ n then ∑ p ∈ Finset.range (r + 1),
            (if p % 2 = 0 then (1 : Int) else -1) * (extRank ws p (n - a) : Int) else 0) := by
        rw [Finset.sum_range_succ']
        by_cases h : a ≤ n
        · simp only [h, if_true, sgn_succ]
          simp [Finset.sum_neg_distrib]
        · simp [h]
      have C : ∑ p ∈ Finset.range (r + 1 + 1),
          (if p % 2 = 0 then (1 : Int) else -1) * (extRank (Vec.cons a ws) p n : Int) =
          ∑ p ∈ Finset.range (r + 1 + 1),
          (if p % 2 = 0 then (1 : Int) else -1) * (extRank ws p n : Int) +
          ∑ p ∈ Finset.range (r + 1 + 1),
          (if p % 2 = 0 then (1 : Int) else -1) *
            (((if 1 ≤ p ∧ a ≤ n then extRank ws (p - 1) (n - a) else 0 : Nat)) : Int) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        simp only [extRank]
        push_cast
        ring
      rw [C, A, B]
      simp only [extEuler]
      rw [ih ws n, ih ws (n - a)]
      split_ifs <;> ring

theorem part2b : ∀ (r : Nat) (p q : Nat), p ≠ q → extRank (onesVec r) p q = 0 := by
  intro r
  induction r with
  | zero => intro p q h; simp [onesVec, extRank]; omega
  | succ n ih =>
    intro p q h
    simp only [onesVec, extRank]
    rw [ih p q h]
    split_ifs
    · rw [ih _ _ (by omega)]
    · rfl

theorem part2c : ∀ (r : Nat) (w : Vec Nat r), AllGeTwo w → polyRank w 1 = 0 ∧ extRank w 1 1 = 0 := by
  intro r
  induction r with
  | zero => intro w _; cases w; simp [polyRank, extRank]
  | succ n ih =>
    intro w h
    cases w with
    | cons a ws =>
      simp only [AllGeTwo] at h
      have h1 : 1 / a = 0 := Nat.div_eq_of_lt (by omega)
      obtain ⟨i1, i2⟩ := ih ws h.2
      simp only [polyRank, extRank, h1, sumNat]
      refine ⟨?_, ?_⟩
      · split_ifs
        · rfl
        · simpa using i1
      · rw [i2]; split_ifs <;> first | rfl | omega

theorem sum_shift (w0 Q : Nat) (g : Nat → Nat) (h : w0 ≤ Q) :
    ∑ q ∈ Finset.range (Q + 1), (if w0 ≤ q then g (q - w0) else 0) =
      ∑ q ∈ Finset.range (Q - w0 + 1), g q := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show w0 + K + 1 = w0 + (K + 1) by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (fun q hq => by simp at hq; simp; omega)]
  simp

theorem total : ∀ (r : Nat) (w : Vec Nat r) (P Q : Nat), r ≤ P → sumVec w ≤ Q →
    ∑ p ∈ Finset.range (P + 1), ∑ q ∈ Finset.range (Q + 1), extRank w p q = 2 ^ r := by
  intro r
  induction r with
  | zero =>
    intro w P Q _ _
    cases w
    rw [Finset.sum_range_succ']
    simp [extRank]
  | succ n ih =>
    intro w P Q hP hQ
    cases w with
    | cons a ws =>
      simp only [sumVec] at hQ
      simp only [extRank, Finset.sum_add_distrib]
      rw [ih ws P Q (by omega) (by omega)]
      obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
      rw [Finset.sum_range_succ']
      have : ∀ p ∈ Finset.range (P' + 1),
          ∑ q ∈ Finset.range (Q + 1),
            (if 1 ≤ p + 1 ∧ a ≤ q then extRank ws (p + 1 - 1) (q - a) else 0) =
          ∑ q ∈ Finset.range (Q - a + 1), extRank ws p q := by
        intro p _
        rw [← sum_shift a Q (fun q => extRank ws p q) (by omega)]
        apply Finset.sum_congr rfl
        intro q _
        simp
      rw [Finset.sum_congr rfl this, ih ws P' (Q - a) (by omega) (by omega)]
      simp [pow_succ]
      ring

theorem part2d : ∀ (r : Nat) (w : Vec Nat r),
    sumNat r (fun p => sumNat (sumVec w) (fun q => extRank w p q)) = 2 ^ r := by
  intro r w
  simp only [sumNat_eq]
  exact total r w r (sumVec w) le_rfl le_rfl

theorem polyRank_cons (a : Nat) {n : Nat} (ws : Vec Nat n) (k : Nat) (ha : 0 < a) :
    polyRank (Vec.cons a ws) k =
      polyRank ws k + if a ≤ k then polyRank (Vec.cons a ws) (k - a) else 0 := by
  have ha' : a ≠ 0 := by omega
  simp only [polyRank, ha', if_false, sumNat_eq]
  by_cases h : a ≤ k
  · rw [if_pos h, Nat.div_eq_sub_div ha h, Finset.sum_range_succ']
    simp only [zero_mul, Nat.sub_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.sub_sub, show (i + 1) * a = a + i * a by ring]
  · rw [if_neg h, Nat.div_eq_of_lt (by omega)]
    simp

noncomputable def PS {r : Nat} (w : Vec Nat r) : PowerSeries Int :=
  PowerSeries.mk (fun n => (polyRank w n : Int))

noncomputable def ES {r : Nat} (w : Vec Nat r) : PowerSeries Int :=
  PowerSeries.mk (extEuler w)

theorem PS_cons (a : Nat) {n : Nat} (ws : Vec Nat n) (ha : 0 < a) :
    PS (Vec.cons a ws) * (1 - PowerSeries.X ^ a) = PS ws := by
  ext k
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp only [PS, PowerSeries.coeff_mk]
  rw [polyRank_cons a ws k ha]
  split_ifs <;> push_cast <;> ring

theorem ES_cons (a : Nat) {n : Nat} (ws : Vec Nat n) :
    ES (Vec.cons a ws) = ES ws * (1 - PowerSeries.X ^ a) := by
  ext k
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp only [ES, PowerSeries.coeff_mk, extEuler]

theorem PE : ∀ (r : Nat) (w : Vec Nat r), AllPos w → PS w * ES w = 1 := by
  intro r
  induction r with
  | zero =>
    intro w _
    cases w
    have h1 : PS (Vec.nil : Vec Nat 0) = 1 := by
      ext k
      rw [PowerSeries.coeff_one]
      simp only [PS, PowerSeries.coeff_mk, polyRank]
      split_ifs <;> simp
    have h2 : ES (Vec.nil : Vec Nat 0) = 1 := by
      ext k
      rw [PowerSeries.coeff_one]
      simp only [ES, PowerSeries.coeff_mk, extEuler]
    rw [h1, h2, one_mul]
  | succ n ih =>
    intro w h
    cases w with
    | cons a ws =>
      simp only [AllPos] at h
      rw [ES_cons, mul_comm (ES ws), ← mul_assoc, PS_cons a ws h.1, ih ws h.2]

theorem part3 : ∀ (r : Nat) (w : Vec Nat r), AllPos w →
      ∀ n : Nat, sumInt n (fun k => (polyRank w k : Int) * extEuler w (n - k)) =
        if n = 0 then 1 else 0 := by
  intro r w h n
  have e := congrArg (PowerSeries.coeff n) (PE r w h)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one] at e
  rw [sumInt_eq, ← e]
  simp [PS, ES]

theorem part4 :
    (AllPos gl2Weights ∧ AllGeTwo gl2Weights ∧
     polyRank gl2Weights 1 = 0 ∧
     polyRank gl2Weights 0 = 1 ∧ polyRank gl2Weights 2 = 1 ∧
     polyRank gl2Weights 4 = 2 ∧ polyRank gl2Weights 6 = 2 ∧
     extRank gl2Weights 1 2 = 1 ∧ extRank gl2Weights 1 4 = 1 ∧ extRank gl2Weights 2 6 = 1 ∧
     extEuler gl2Weights 0 = 1 ∧ extEuler gl2Weights 2 = -1 ∧
     extEuler gl2Weights 4 = -1 ∧ extEuler gl2Weights 6 = 1) := by
  refine ⟨by simp [AllPos, gl2Weights], by simp [AllGeTwo, gl2Weights], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end OMA.P_mo_488075

/-- Part 1 by induction on the rank (linearity of d, the first-active-index homotopy), Part 2-3 via
Finset sums and power series `P·(1-X^w)` telescoping, Part 4 by kernel evaluation. -/
theorem OMA.solution : type_of% @OMA.S_mo_488075.main := by
  refine ⟨OMA.P_mo_488075.part1, ⟨?_, OMA.P_mo_488075.part2b, OMA.P_mo_488075.part2c,
    OMA.P_mo_488075.part2d⟩, OMA.P_mo_488075.part3, OMA.P_mo_488075.part4⟩
  intro r w n
  rw [OMA.P_mo_488075.part2a r w n, OMA.P_mo_488075.sumInt_eq]
