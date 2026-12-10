import OMAStatements.S_mo_48604
import Mathlib

-- Problem: mo-48604
-- Upstream: https://mathoverflow.net/questions/48604
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_48604
open OMA.S_mo_48604

theorem finSum_single {A : Type} (Rg : RingData A) (hz1 : ∀ x, Rg.add Rg.zero x = x)
    (hz2 : ∀ x, Rg.add x Rg.zero = x) (n : Nat) (f : (k : Nat) → k < n → A) (j : Nat)
    (hf : ∀ k hk, k ≠ j → f k hk = Rg.zero) :
    finSum Rg n f = if h : j < n then f j h else Rg.zero := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun k hk => f k (Nat.lt_succ_of_lt hk)) (fun k hk hkj => hf k _ hkj)]
    by_cases hjn : j < n
    · rw [dif_pos hjn, dif_pos (Nat.lt_succ_of_lt hjn), hf n _ (by omega), hz2]
    · rw [dif_neg hjn, hz1]
      by_cases hj : j = n
      · subst hj; rw [dif_pos (Nat.lt_succ_self j)]
      · rw [dif_neg (by omega), hf n _ (fun h => hj h.symm)]

theorem finSum_congr {A : Type} (Rg : RingData A) (n : Nat) (f g : (k : Nat) → k < n → A)
    (h : ∀ k hk, f k hk = g k hk) : finSum Rg n f = finSum Rg n g := by
  have : f = g := funext fun k => funext fun hk => h k hk
  rw [this]

theorem compat {A B : Type} (RA : RingData A) (phi : Nat → B → (Nat → A))
    (h2 : ∀ m b, trunc RA m (phi (m + 1) b) = phi m b) :
    ∀ m b k, k < m → phi m b k = phi (k + 1) b k := by
  intro m b k hk
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k < m
    · rw [← ih hkm]
      have := congrFun (h2 m b) k
      simp only [trunc, if_pos hkm] at this
      exact this
    · have : k = m := by omega
      subst this; rfl

theorem pow_T {A : Type} (RA : RingData A) (hR : IsRing RA) (m n : Nat) :
    fpsPow RA (fpsT RA) m n = if n = m then RA.one else RA.zero := by
  obtain ⟨hz1, hz2, -, hm1, -, hm0⟩ := hR
  induction m generalizing n with
  | zero => simp [fpsPow, fpsOne]
  | succ m ih =>
    simp only [fpsPow, fpsMul]
    rw [finSum_single RA hz1 hz2 (n + 1) _ (n - 1)]
    · rw [dif_pos (by omega), ih]
      by_cases hn : n = 0
      · subst hn
        simp [fpsT, hm0]
      · have : n - (n - 1) = 1 := by omega
        simp only [fpsT, this, if_true, hm1]
        by_cases h : n = m + 1
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
    · intro k hk hkj
      have : n - k ≠ 1 := by omega
      simp only [fpsT, if_neg this, hm0]

theorem int_mul_oneMinusT (p : Nat → Int) (n : Nat) :
    fpsMul intRing p oneMinusT (n + 1) = p (n + 1) - p n := by
  have hz1 : ∀ x, intRing.add intRing.zero x = x := fun x => zero_add x
  have hz2 : ∀ x, intRing.add x intRing.zero = x := fun x => add_zero x
  simp only [fpsMul, finSum]
  rw [finSum_single intRing hz1 hz2 n _ n]
  · rw [dif_neg (lt_irrefl n)]
    simp [intRing, oneMinusT]
    ring
  · intro k hk hkj
    have h1 : n + 1 - k ≠ 0 := by omega
    have h2 : n + 1 - k ≠ 1 := by omega
    simp [intRing, oneMinusT, h1, h2]

theorem int_mul_oneMinusT_zero (p : Nat → Int) :
    fpsMul intRing p oneMinusT 0 = p 0 := by
  simp [fpsMul, finSum, intRing, oneMinusT]

end OMA.Aux_mo_48604

theorem OMA.solution : type_of% @OMA.S_mo_48604.main := by
  open OMA.S_mo_48604 OMA.Aux_mo_48604 in
  refine ⟨?_, ?_, ?_⟩
  · intro A B RA RB hR
    refine ⟨fun m f g => ⟨?_, ?_⟩, ?_⟩
    · funext n
      by_cases h : n < m <;> simp [trunc, fpsAdd, h]
    · funext n
      by_cases h : n < m
      · simp only [trunc, fpsMul, if_pos h]
        apply finSum_congr
        intro k hk
        rw [if_pos (by omega), if_pos (by omega)]
      · simp [trunc, h]
    · intro phi h1 h2 hone hadd hmul
      have hc := compat RA phi h2
      refine ⟨fun b n => phi (n + 1) b n, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · funext n
        have := congrFun (hone (n + 1)) n
        simp only [trunc, if_pos (Nat.lt_succ_self n)] at this
        exact this
      · intro x y
        funext n
        have := congrFun (hadd (n + 1) x y) n
        simp only [trunc, if_pos (Nat.lt_succ_self n)] at this
        exact this
      · intro x y
        funext n
        have := congrFun (hmul (n + 1) x y) n
        simp only [trunc, if_pos (Nat.lt_succ_self n)] at this
        show phi (n + 1) (RB.mul x y) n =
          fpsMul RA (fun n => phi (n + 1) x n) (fun n => phi (n + 1) y n) n
        rw [this]
        simp only [fpsMul]
        apply finSum_congr
        intro k hk
        rw [hc (n + 1) x k hk, hc (n + 1) y (n - k) (by omega)]
      · intro m b
        funext n
        by_cases h : n < m
        · simp only [trunc, if_pos h]
          exact (hc m b n h).symm
        · have := congrFun (h1 m b) n
          simp only [trunc, if_neg h] at this ⊢
          exact this
      · intro Psi hPsi
        funext b n
        have := congrFun (hPsi (n + 1) b) n
        simp only [trunc, if_pos (Nat.lt_succ_self n)] at this
        exact this
  · intro A RA hR
    refine ⟨fun f hf0 => ?_, fun m => ?_⟩
    · obtain ⟨hz1, hz2, hneg, hm1, hm1', hm0⟩ := hR
      funext n
      rcases n with _ | n
      · simp [fpsMul, finSum, fpsInvUnit, fpsOne, hf0, hm1, hz1]
      · simp only [fpsMul, finSum]
        simp only [Nat.sub_self, hf0, hm1, fpsOne, Nat.add_one_ne_zero, if_false]
        conv_lhs => rw [fpsInvUnit]
        exact hneg _
    · funext n
      simp only [trunc]
      split_ifs with h
      · rw [pow_T RA hR, if_neg (by omega)]
      · rfl
  · refine ⟨?_, ?_⟩
    · funext n
      rcases n with _ | n
      · rw [int_mul_oneMinusT_zero]; rfl
      · rw [int_mul_oneMinusT]; simp [geomSeries, fpsOne, intRing]
    · rintro p ⟨d, hd⟩ h
      have h0 : p 0 = 1 := by
        have := congrFun h 0
        rw [int_mul_oneMinusT_zero] at this
        simpa [fpsOne, intRing] using this
      have hall : ∀ n, p n = 1 := by
        intro n
        induction n with
        | zero => exact h0
        | succ n ih =>
          have := congrFun h (n + 1)
          rw [int_mul_oneMinusT] at this
          simp [fpsOne, intRing] at this
          omega
      have := hd d le_rfl
      rw [hall d] at this
      exact one_ne_zero this
