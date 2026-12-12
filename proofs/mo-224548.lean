import OMAStatements.S_mo_224548
import Mathlib

/-!
The pairing is Mathlib's `Nat.pair`. Fuel monotonicity of `evalM` is proved one step at a time
by strong induction on the fuel, by cases on the tag. A diagonal language built from the
clocked diagonalizer (tag 1) gives the hierarchy theorem: a program deciding it within `f`, with
`f ≤ T` at an input `pair p y`, would be contradicted by the diagonalizer at that input. All
separations follow from it. `NP ⊆ EXP` uses the brute-force enumerator (tag 2) with an explicit
exponential clock, and closure under padding uses the wrapper (tag 3) with explicit polynomial
bounds.
-/

open OMA.S_mo_224548 in
theorem OMA.solution : type_of% @OMA.S_mo_224548.main := by
  have hpair : ∀ a b : ℕ, unpair (pair a b) = (a, b) := fun a b => Nat.unpair_pair a b
  have hmin : ∀ a b : ℕ, a ≤ b → Nat.min a b = a := fun _ _ h => Nat.min_eq_left h
  -- one step of fuel monotonicity
  have hstep : ∀ base t p x v, evalM base p x t = some v → evalM base p x (t + 1) = some v := by
    intro base t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro p x v h
      rcases t with _ | s
      · rw [evalM.eq_1] at h
        simp at h
      · rw [evalM.eq_2] at h
        rw [evalM.eq_2]
        dsimp only at h ⊢
        by_cases h0 : p % 4 = 0
        · rw [if_pos h0] at h ⊢
          simp only [runBase, h]
        · rw [if_neg h0] at h ⊢
          by_cases h1 : p % 4 = 1
          · rw [if_pos h1] at h ⊢
            rcases hB : evalM base (p / 4) x s with _ | B
            · rw [hB] at h
              simp at h
            · rw [hB] at h
              rw [ih s (by omega) _ _ _ hB]
              dsimp only at h ⊢
              by_cases hle : B + 1 ≤ s
              · rw [dif_pos hle] at h
                rw [dif_pos (show B + 1 ≤ s + 1 by omega)]
                exact h
              · rw [dif_neg hle] at h
                simp at h
          · rw [if_neg h1] at h ⊢
            by_cases h2 : p % 4 = 2
            · rw [if_pos h2] at h ⊢
              split_ifs at h with hc
              · split_ifs with hc'
                · rw [hmin _ _ hc.1] at h
                  rw [hmin _ _ hc'.1]
                  exact h
                · exact absurd ⟨Nat.le_succ_of_le hc.1, Nat.le_succ_of_le hc.2⟩ hc'
            · rw [if_neg h2] at h ⊢
              split_ifs at h ⊢ with hw
              · exact ih s (by omega) _ _ _ h
              · exact h
  have hmono : ∀ base p x t₁ t₂ v, t₁ ≤ t₂ → evalM base p x t₁ = some v →
      evalM base p x t₂ = some v := by
    intro base p x t₁ t₂ v hle h
    induction hle with
    | refl => exact h
    | step _ ih => exact hstep _ _ _ _ _ ih
  -- the three program shapes
  have hev1 : ∀ base p x t B, p % 4 = 1 → evalM base (p / 4) x t = some B → B + 1 ≤ t →
      evalM base p x (t + 1) =
        some ((evalM base (unpair x).1 x B).elim 0 (fun v => if v % 2 = 1 then 0 else 1)) := by
    intro base p x t B hp hB hle
    rw [evalM.eq_2]
    cases hc : evalM base (unpair x).1 x B <;> simp [hp, hB, hle, hc]
  have hev2 : ∀ base p x t pv q kw kt, p % 4 = 2 → unpair (p / 4) = (pv, q) →
      unpair q = (kw, kt) → x ^ kt + kt ≤ t → 2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) ≤ t →
      evalM base p x (t + 1) = some (scanWitness
        (fun w => evalM base pv (pair x w) (Nat.min (x ^ kt + kt) t)) (2 ^ (x ^ kw + kw))) := by
    intro base p x t pv q kw kt hp hu1 hu2 hV hW
    rw [evalM.eq_2]
    simp [hp, hu1, hu2, hV, hW]
  have hev3 : ∀ base p x w t pv kw, p % 4 = 3 → unpair (p / 4) = (pv, kw) →
      evalM base p (pair x w) (t + 1) =
        if w < 2 ^ ((pair x (x * x)) ^ kw + kw) then
          evalM base pv (pair (pair x (x * x)) w) t else some 0 := by
    intro base p x w t pv kw hp hu
    rw [evalM.eq_2]
    simp [hp, hu, hpair]
  -- witness scanning
  have hscan : ∀ (chk : ℕ → Option ℕ) (n : ℕ),
      scanWitness chk n % 2 = 1 ↔ ∃ w, w < n ∧ ∃ v, chk w = some v ∧ v % 2 = 1 := by
    intro chk n
    induction n with
    | zero => simp [scanWitness]
    | succ n ih =>
      rw [scanWitness]
      rcases hc : chk n with _ | v
      · dsimp only
        rw [ih]
        constructor
        · rintro ⟨w, hw, hv⟩
          exact ⟨w, by omega, hv⟩
        · rintro ⟨w, hw, u, hu, hodd⟩
          rcases (by omega : w < n ∨ w = n) with hw' | rfl
          · exact ⟨w, hw', u, hu, hodd⟩
          · rw [hc] at hu
            simp at hu
      · dsimp only
        by_cases hodd : v % 2 = 1
        · rw [if_pos hodd]
          exact ⟨fun _ => ⟨n, by omega, v, hc, hodd⟩, fun _ => rfl⟩
        · rw [if_neg hodd, ih]
          constructor
          · rintro ⟨w, hw, hv⟩
            exact ⟨w, by omega, hv⟩
          · rintro ⟨w, hw, u, hu, hodd'⟩
            rcases (by omega : w < n ∨ w = n) with hw' | rfl
            · exact ⟨w, hw', u, hu, hodd'⟩
            · rw [hc] at hu
              cases hu
              exact absurd hodd' hodd
  -- the diagonal language
  have H : ∀ base T, TimeConstructible base T → ∃ L : ℕ → Prop,
      InDTIME base (fun n => T n + 2) L ∧
      ∀ f : ℕ → ℕ, (∀ q, ∃ y, f (pair q y) ≤ T (pair q y)) → ¬ InDTIME base f L := by
    rintro base T ⟨pT, hT⟩
    have hd : ∀ x, evalM base (4 * pT + 1) x (T x + 1 + 1) =
        some ((evalM base (unpair x).1 x (T x)).elim 0 (fun v => if v % 2 = 1 then 0 else 1)) := by
      intro x
      refine hev1 base (4 * pT + 1) x (T x + 1) (T x) (by omega) ?_ (le_refl _)
      rw [show (4 * pT + 1) / 4 = pT by omega]
      exact hmono base pT x (T x) (T x + 1) (T x) (by omega) (hT x)
    refine ⟨fun x => ((evalM base (unpair x).1 x (T x)).elim 0
      (fun v => if v % 2 = 1 then 0 else 1)) % 2 = 1, ⟨4 * pT + 1, fun x => ⟨_, hd x, Iff.rfl⟩⟩, ?_⟩
    rintro f hf ⟨p, hp⟩
    obtain ⟨y, hy⟩ := hf p
    obtain ⟨v, hv, hiff⟩ := hp (pair p y)
    have h2 := hmono base p (pair p y) _ _ v hy hv
    by_cases hv2 : v % 2 = 1 <;> simp [hpair, h2, hv2] at hiff
  have hdom : ∀ q N, N ≤ pair q N := by
    intro q N
    unfold pair
    split_ifs
    · have := Nat.le_mul_self N
      omega
    · omega
  have hSP : ∀ T : ℕ → ℕ, SuperPoly T → ∀ k c q, ∃ y, (pair q y) ^ k + c ≤ T (pair q y) := by
    intro T hS k c q
    obtain ⟨N, hN⟩ := hS k c
    exact ⟨N, hN _ (hdom q N)⟩
  have h3a : ∀ base T, TimeConstructible base T → SuperPoly T →
      (∀ L, InDTIME base (fun n => T n + 2) L → InNP base L) →
      ∃ L, InNP base L ∧ ¬ InP base L := by
    intro base T hT hS hc
    obtain ⟨L, h1, h2⟩ := H base T hT
    exact ⟨L, hc L h1, fun ⟨k, c, hkc⟩ => h2 (fun n => n ^ k + c) (hSP T hS k c) hkc⟩
  -- NP ⊆ EXP
  have hbound : ∀ kw kt x : ℕ, 2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) + 1 ≤
      2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3)) := by
    intro kw kt x
    have h1 : x ^ kt + kt < 2 ^ (x ^ kt + kt) := Nat.lt_two_pow_self
    have h2 : x ^ kw + x ^ kt ≤ x ^ (kw + kt + 3) + 2 := by
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · have a : ∀ m, (0 : ℕ) ^ m ≤ 1 := fun m => by cases m <;> simp
        have := a kw
        have := a kt
        have hz : (0 : ℕ) ^ (kw + kt + 3) = 0 := by simp
        omega
      · have ha : 1 ≤ x ^ kw := Nat.one_le_pow _ _ hx
        have hb : 1 ≤ x ^ kt := Nat.one_le_pow _ _ hx
        have hK : x ^ (kw + kt + 3) = x ^ kw * x ^ kt * x ^ 3 := by rw [pow_add, pow_add]
        have p1 : x ^ kw * x ^ kt ≤ x ^ kw * x ^ kt * x ^ 3 :=
          Nat.le_mul_of_pos_right _ (by positivity)
        have p2 : x ^ kw + x ^ kt ≤ x ^ kw * x ^ kt + 1 := by nlinarith
        omega
    have h3 : 2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) ≤ 2 ^ (x ^ kw + kw + (x ^ kt + kt)) := by
      rw [pow_add 2 (x ^ kw + kw) (x ^ kt + kt)]
      exact Nat.mul_le_mul_left _ h1
    have h4 : 2 ^ (x ^ kw + kw + (x ^ kt + kt)) * 2 ≤ 2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3)) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 0 < 2 ^ (x ^ kw + kw + (x ^ kt + kt)) := by positivity
    omega
  have hNE : ∀ base L, InNP base L → InEXP base L := by
    rintro base L ⟨pv, kw, kt, -, hL⟩
    refine ⟨kw + kt + 3, 4 * pair pv (pair kw kt) + 2, fun x => ?_⟩
    have hb := hbound kw kt x
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3)) = t + 1 :=
      ⟨2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3)) - 1, by omega⟩
    have hW : 2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) ≤ t := by omega
    have hpos : 0 < 2 ^ (x ^ kw + kw) := by positivity
    have hV' := Nat.le_mul_of_pos_left (x ^ kt + kt + 1) hpos
    have hV : x ^ kt + kt ≤ t := by omega
    have he := hev2 base (4 * pair pv (pair kw kt) + 2) x t pv (pair kw kt) kw kt (by omega)
      (by rw [show (4 * pair pv (pair kw kt) + 2) / 4 = pair pv (pair kw kt) by omega]
          exact hpair _ _) (hpair _ _) hV hW
    rw [hmin _ _ hV] at he
    refine ⟨scanWitness (fun w => evalM base pv (pair x w) (x ^ kt + kt)) (2 ^ (x ^ kw + kw)),
      ?_, (hL x).trans (hscan _ _).symm⟩
    show evalM base _ x (2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3))) = _
    rw [ht]
    exact he
  -- padding
  have hpad : ∀ k x : ℕ, (pair x (x * x)) ^ k + k + 1 ≤
      x ^ (5 * k + 3 ^ k + k + 1) + (5 * k + 3 ^ k + k + 1) := by
    intro k x
    generalize hC : 3 ^ k = C
    rcases Nat.lt_or_ge x 2 with hx | hx
    · have hy : pair x (x * x) ≤ 3 := by
        interval_cases x <;> decide
      have := Nat.pow_le_pow_left hy k
      rw [hC] at this
      omega
    · have hy : pair x (x * x) ≤ x ^ 5 := by
        have hlt : x < x * x := by nlinarith
        unfold pair
        rw [if_pos hlt]
        have e : x ^ 5 = x * (x * x * (x * x)) := by ring
        rw [e]
        have hq : x ≤ x * x * (x * x) := by nlinarith
        nlinarith
      have h1 := Nat.pow_le_pow_left hy k
      have h2 : (x ^ 5) ^ k ≤ x ^ (5 * k + C + k + 1) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hPad : ∀ base L, InNP base L → InNP base (fun x => L (pair x (x * x))) := by
    rintro base L ⟨pv, kw, kt, htot, hL⟩
    have hm : (4 * pair pv kw + 3) % 4 = 3 := by omega
    have hu : unpair ((4 * pair pv kw + 3) / 4) = (pv, kw) := by
      rw [show (4 * pair pv kw + 3) / 4 = pair pv kw by omega]
      exact hpair _ _
    refine ⟨4 * pair pv kw + 3, 5 * kw + 3 ^ kw + kw + 1, 5 * kt + 3 ^ kt + kt + 1, ?_, ?_⟩
    · intro x w _
      obtain ⟨t, ht⟩ : ∃ t, x ^ (5 * kt + 3 ^ kt + kt + 1) + (5 * kt + 3 ^ kt + kt + 1) = t + 1 :=
        ⟨x ^ (5 * kt + 3 ^ kt + kt + 1) + (5 * kt + 3 ^ kt + kt), by ring⟩
      have hyt : (pair x (x * x)) ^ kt + kt ≤ t := by
        have := hpad kt x
        omega
      rw [ht, hev3 base _ x w t pv kw hm hu]
      split_ifs with hc
      · obtain ⟨v, hv⟩ := htot _ w hc
        exact ⟨v, hmono _ _ _ _ _ _ hyt hv⟩
      · exact ⟨0, rfl⟩
    · intro x
      show L (pair x (x * x)) ↔ _
      obtain ⟨t, ht⟩ : ∃ t, x ^ (5 * kt + 3 ^ kt + kt + 1) + (5 * kt + 3 ^ kt + kt + 1) = t + 1 :=
        ⟨x ^ (5 * kt + 3 ^ kt + kt + 1) + (5 * kt + 3 ^ kt + kt), by ring⟩
      have hyt : (pair x (x * x)) ^ kt + kt ≤ t := by
        have := hpad kt x
        omega
      rw [hL, ht]
      simp only [hev3 base _ x _ t pv kw hm hu]
      constructor
      · rintro ⟨w, hw, v, hv, hodd⟩
        refine ⟨w, lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num)
          (by have := hpad kw x; omega)), v, ?_, hodd⟩
        rw [if_pos hw]
        exact hmono _ _ _ _ _ _ hyt hv
      · rintro ⟨w, -, v, hv, hodd⟩
        split_ifs at hv with hc
        · obtain ⟨v', hv'⟩ := htot _ w hc
          have h' := hmono _ _ _ _ _ _ hyt hv'
          rw [h'] at hv
          obtain rfl := Option.some.inj hv
          exact ⟨w, hc, v', hv', hodd⟩
        · obtain rfl := Option.some.inj hv
          exact absurd hodd (by decide)
  refine ⟨⟨hpair, hmono⟩, ⟨fun base T f hT hf => ?_, fun base T hT hS => ?_⟩,
    ⟨h3a, ?_⟩, ⟨hNE, ?_⟩, ?_, hPad⟩
  · obtain ⟨L, h1, h2⟩ := H base T hT
    exact ⟨L, h1, h2 f hf⟩
  · obtain ⟨L, h1, h2⟩ := H base T hT
    exact ⟨L, h1, fun ⟨k, c, hkc⟩ => h2 (fun n => n ^ k + c) (hSP T hS k c) hkc⟩
  · intro base hPNP T hT hS hc
    obtain ⟨L, hL1, hL2⟩ := h3a base T hT hS hc
    exact hL2 (hPNP L hL1)
  · intro base T hT hE hc
    obtain ⟨L, h1, h2⟩ := H base T hT
    obtain ⟨k, hk⟩ := hNE base L (hc L h1)
    obtain ⟨N, hN⟩ := hE k
    exact h2 (fun n => 2 ^ (n ^ k + k)) (fun q => ⟨N, hN _ (hdom q N)⟩) hk
  · intro base T₀ T hNP hT hdomT hc
    obtain ⟨L, h1, h2⟩ := H base T hT
    exact h2 T₀ hdomT (hNP L (hc L h1))
