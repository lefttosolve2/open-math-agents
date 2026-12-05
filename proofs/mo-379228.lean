import OMAStatements.S_mo_379228
import Mathlib

/-!
(A) The shift e' of the indicator e of the even integers satisfies e + e' = 1 and L e' = L e,
so L e = 1/2. (B) All Dirac functions have the same value c >= 0 by invariance; the indicator of
[0, n) is a sum of n of them, has value n c, and lies below 1, so n c <= 1 for all n, hence c = 0.
A finite indicator is then a finite sum of Dirac functions (induction on the set).
-/

theorem OMA.solution : type_of% @OMA.S_mo_379228.main := by
  intro L hpos hinv h1
  have hb : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then (1:ℝ) else 0) := by
    intro P _
    split_ifs <;> norm_num
  have hb' : ∀ (P : Prop) [Decidable P], (if P then (1:ℝ) else 0) ≤ 1 := by
    intro P _
    split_ifs <;> norm_num
  have mk : ∀ f : ℤ → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      ∃ g : BoundedContinuousFunction ℤ ℝ, ∀ x, g x = f x := by
    intro f h0 h1'
    refine ⟨BoundedContinuousFunction.mkOfDiscrete f 1 (fun x y => ?_), fun x => rfl⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h0 x, h0 y, h1' x, h1' y]
  constructor
  · intro e he
    obtain ⟨e', he'⟩ := mk (fun x => if Even (x + 1) then 1 else 0) (fun x => hb _)
      (fun x => hb' _)
    have h2 : L e' = L e := hinv e e' 1 (fun x => by rw [he', he])
    have h3 : e + e' = 1 := by
      refine BoundedContinuousFunction.ext fun x => ?_
      show e x + e' x = 1
      rw [he, he']
      by_cases hx : Even x
      · rw [if_pos hx, if_neg (show ¬ Even (x + 1) by rw [Int.even_add_one]; exact not_not.mpr hx)]
        norm_num
      · rw [if_neg hx, if_pos (Int.even_add_one.mpr hx)]
        norm_num
    have h4 := congrArg L h3
    rw [map_add, h1] at h4
    linarith
  · have hD : ∀ b : ℤ, ∃ g : BoundedContinuousFunction ℤ ℝ,
        ∀ x, g x = if x = b then 1 else 0 :=
      fun b => mk _ (fun x => hb _) (fun x => hb' _)
    obtain ⟨D0, hD0⟩ := hD 0
    have hshift : ∀ (b : ℤ) (g : BoundedContinuousFunction ℤ ℝ),
        (∀ x, g x = if x = b then 1 else 0) → L g = L D0 := by
      intro b g hg
      refine hinv D0 g (-b) (fun x => ?_)
      rw [hg, hD0]
      rcases eq_or_ne x b with h | h
      · rw [if_pos h, if_pos (show x + -b = 0 by omega)]
      · rw [if_neg h, if_neg (show ¬ (x + -b = 0) by omega)]
    have hpos0 : 0 ≤ L D0 := hpos D0 (fun x => by rw [hD0]; exact hb _)
    have hint : ∀ n : ℕ, ∃ g : BoundedContinuousFunction ℤ ℝ,
        (∀ x, g x = if 0 ≤ x ∧ x < (n:ℤ) then 1 else 0) ∧ L g = n * L D0 := by
      intro n
      induction n with
      | zero =>
        obtain ⟨g, hg⟩ := mk (fun x : ℤ => if 0 ≤ x ∧ x < ((0:ℕ):ℤ) then (1:ℝ) else 0)
          (fun x => hb _) (fun x => hb' _)
        refine ⟨g, hg, ?_⟩
        have hg0 : g = 0 := BoundedContinuousFunction.ext fun x =>
          (hg x).trans (if_neg (show ¬ (0 ≤ x ∧ x < ((0:ℕ):ℤ)) by omega))
        rw [hg0, map_zero]
        simp
      | succ n ih =>
        obtain ⟨g, hg, hLg⟩ := ih
        obtain ⟨d, hd⟩ := hD (n:ℤ)
        refine ⟨g + d, fun x => ?_, ?_⟩
        · show g x + d x = _
          rw [hg, hd, Nat.cast_succ]
          by_cases hA : 0 ≤ x ∧ x < (n:ℤ)
          · rw [if_pos hA, if_neg (show ¬ (x = (n:ℤ)) by omega),
              if_pos (show 0 ≤ x ∧ x < (n:ℤ) + 1 by omega)]
            norm_num
          · by_cases hB : x = (n:ℤ)
            · rw [if_neg hA, if_pos hB, if_pos (show 0 ≤ x ∧ x < (n:ℤ) + 1 by omega)]
              norm_num
            · rw [if_neg hA, if_neg hB, if_neg (show ¬ (0 ≤ x ∧ x < (n:ℤ) + 1) by omega)]
              norm_num
        · rw [map_add, hLg, hshift n d hd, Nat.cast_succ]
          ring
    have hle : ∀ n : ℕ, (n:ℝ) * L D0 ≤ 1 := by
      intro n
      obtain ⟨g, hg, hLg⟩ := hint n
      have h5 := hpos (1 - g) (fun x => by
        show 0 ≤ 1 - g x
        rw [hg]
        exact sub_nonneg.mpr (hb' _))
      rw [map_sub, h1, hLg] at h5
      linarith
    have h0 : L D0 = 0 := by
      by_contra hne
      have hp : 0 < L D0 := lt_of_le_of_ne hpos0 (Ne.symm hne)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / L D0)
      have h6 := hle n
      rw [div_lt_iff₀ hp] at hn
      linarith
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro e he
      have he0 : e = 0 := BoundedContinuousFunction.ext fun x =>
        (he x).trans (if_neg (Finset.notMem_empty x))
      rw [he0, map_zero]
    | insert a S haS ih =>
      intro e he
      obtain ⟨e', he'⟩ := mk (fun x => if x ∈ S then (1:ℝ) else 0) (fun x => hb _)
        (fun x => hb' _)
      obtain ⟨d, hd⟩ := hD a
      have hsum : e = d + e' := BoundedContinuousFunction.ext fun x => by
        show e x = d x + e' x
        rw [he, hd, he']
        by_cases hx : x = a
        · rw [if_pos (show x ∈ insert a S by rw [hx]; exact Finset.mem_insert_self a S), if_pos hx,
            if_neg (show x ∉ S by rw [hx]; exact haS)]
          norm_num
        · by_cases hS : x ∈ S
          · rw [if_pos (Finset.mem_insert_of_mem hS), if_neg hx, if_pos hS]
            norm_num
          · rw [if_neg (show x ∉ insert a S by
              rw [Finset.mem_insert]; exact not_or.mpr ⟨hx, hS⟩), if_neg hx, if_neg hS]
            norm_num
      rw [hsum, map_add, hshift a d hd, h0, ih e' he', add_zero]
