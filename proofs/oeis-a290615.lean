import OMAStatements.S_oeis_a290615
import Mathlib

/-!
# Proof of OEIS A290615

Proves both parts of Mikhail Kurkov's conjecture on `OMA.S_oeis_a290615.a` and the sequence `b`
defined by `b 0 = b 1 = 1`, `b (2n + 1) = b (n - 2 ^ v_2(n))`, and
`b (2n) = b n + b (2n - 2 ^ v_2(n))`:

1. For every `n > 0`, `a n = ∑ k ∈ Finset.range (2 ^ (n - 1)), b k`, where `a n` counts maximal
   non-attacking rook placements on the `n × n` right triangular board `{(i, j) | j ≤ i}`.
2. For every `n`, `b ((4 ^ n - 1) / 3) = (((n + 1) / 2)!) ^ 3`.

Proof outline:
- Encode each `k : ℕ` by `gapsRev k : List ℕ`, the list of zero-run lengths after each `1`-bit
  in binary (LSB first), and define an explicit closed-form evaluator `eval : List ℕ → ℕ`.
- Show `eval (gapsRev k)` satisfies the defining recurrences of `b`, hence `b k = eval (gapsRev k)`.
- Part 2 follows immediately since `gapsRev ((4 ^ n - 1) / 3) = 0 :: List.replicate (n - 1) 1`.
- For Part 1, partition maximal rook placements on `board n` by their union `U = R ∪ C` of empty
  rows `R` and empty columns `C`. Every such `U` has even cardinality, with `R` the lower half
  and `C` the upper half of `U`. Counting bijections `f : (univ \ R) ≃ (univ \ C)` with
  `f i ≤ i` gives an explicit product formula `countU U`.
- An explicit bijection between `k ∈ Finset.range (2 ^ (n - 1))` and even-cardinality subsets
  `U ⊆ Fin n` via their gap lists preserves values: `eval (gapsRev k) = countU U`.
-/

namespace OMA.P_oeis_a290615

open Finset OMA.S_oeis_a290615

/-! ### Section 1: Binary gap encoding and closed form for `b` -/

private def gapsRev : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    if (n + 1) % 2 = 1 then
      0 :: gapsRev ((n + 1) / 2)
    else
      match gapsRev ((n + 1) / 2) with
      | [] => []
      | g :: gs => (g + 1) :: gs

private lemma gapsRev_zero : gapsRev 0 = [] := by
  simp [gapsRev]

private lemma gapsRev_one : gapsRev 1 = [0] := by
  simp [gapsRev]

private lemma gapsRev_two_mul_add_one (n : ℕ) :
    gapsRev (2 * n + 1) = 0 :: gapsRev n := by
  conv_lhs => unfold gapsRev
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [h1, h2]

private lemma gapsRev_two_mul (n : ℕ) (hn : 0 < n) :
    gapsRev (2 * n) = match gapsRev n with
      | [] => []
      | g :: gs => (g + 1) :: gs := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 1 := ⟨2 * n - 1, by omega⟩
  rw [hk]
  conv_lhs => unfold gapsRev
  rw [← hk]
  have h1 : (2 * n) % 2 = 0 := by omega
  have h2 : (2 * n) / 2 = n := by omega
  simp [h1, h2]

private lemma gapsRev_ne_nil : ∀ n : ℕ, 0 < n → gapsRev n ≠ [] := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · have hEq : n = 2 * (n / 2) + 1 := by omega
      rw [hEq, gapsRev_two_mul_add_one]
      simp
    · have hEq : n = 2 * (n / 2) := by omega
      have hpos : 0 < n / 2 := by omega
      have hlt : n / 2 < n := by omega
      rw [hEq, gapsRev_two_mul (n / 2) hpos]
      cases h : gapsRev (n / 2) with
      | nil => exact absurd h (ih (n / 2) hlt hpos)
      | cons g gs => simp

private lemma gapsRev_mul_two_pow (n k : ℕ) (hn : 0 < n) :
    gapsRev (n * 2 ^ k) = match gapsRev n with
      | [] => []
      | g :: gs => (g + k) :: gs := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_one]
    cases h : gapsRev n with
    | nil => exact absurd h (gapsRev_ne_nil n hn)
    | cons g gs => simp
  | succ k ih =>
    have hmul : n * 2 ^ (k + 1) = 2 * (n * 2 ^ k) := by ring
    have hpos : 0 < n * 2 ^ k := Nat.mul_pos hn (by positivity)
    rw [hmul, gapsRev_two_mul _ hpos, ih]
    cases h : gapsRev n with
    | nil => exact absurd h (gapsRev_ne_nil n hn)
    | cons g gs => simp [Nat.add_assoc]

private lemma gapsRev_odd_mul_two_pow (m r : ℕ) :
    gapsRev ((2 * m + 1) * 2 ^ r) = r :: gapsRev m := by
  rw [gapsRev_mul_two_pow (2 * m + 1) r (by omega), gapsRev_two_mul_add_one]
  simp

private lemma eq_odd_mul_two_pow : ∀ n : ℕ, 0 < n → ∃ m r, n = (2 * m + 1) * 2 ^ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · exact ⟨n / 2, 0, by simp; omega⟩
    · have hpos : 0 < n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨m, r, hmr⟩ := ih (n / 2) hlt hpos
      refine ⟨m, r + 1, ?_⟩
      calc n = 2 * (n / 2) := by omega
        _ = 2 * ((2 * m + 1) * 2 ^ r) := by rw [hmr]
        _ = (2 * m + 1) * 2 ^ (r + 1) := by ring

private lemma padicValNat_odd_mul_two_pow (m r : ℕ) :
    padicValNat 2 ((2 * m + 1) * 2 ^ r) = r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by omega) (by positivity)]
  have h1 : padicValNat 2 (2 * m + 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by omega)
  rw [h1, zero_add, padicValNat.prime_pow]

private def eval : List ℕ → ℕ
  | [] => 1
  | [g] => 2 ^ g
  | [g, _] => 2 ^ g
  | g :: h₁ :: h₂ :: rest => ((rest.length + 6) / 2) ^ g * eval ((h₁ + h₂ + 1) :: rest)

private lemma eval_cons_succ (g : ℕ) (L : List ℕ) :
    eval ((g + 1) :: L) = ((L.length + 4) / 2) * eval (g :: L) := by
  cases L with
  | nil => simp [eval, pow_succ']
  | cons h₁ rest =>
    cases rest with
    | nil => simp [eval, pow_succ']
    | cons h₂ rest' =>
      simp only [eval, List.length_cons]
      have hlen : (rest'.length + 1 + 1 + 4) / 2 = (rest'.length + 6) / 2 := by omega
      rw [hlen, pow_succ', mul_assoc]

private lemma eval_cons_add (g k : ℕ) (L : List ℕ) :
    eval ((g + k) :: L) = ((L.length + 4) / 2) ^ k * eval (g :: L) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, eval_cons_succ, ih, pow_succ', mul_assoc]

private lemma eval_step_odd (n : ℕ) (hn : 0 < n) :
    eval (gapsRev (2 * n + 1)) = eval (gapsRev (n - 2 ^ padicValNat 2 n)) := by
  obtain ⟨m, r, rfl⟩ := eq_odd_mul_two_pow n hn
  rw [padicValNat_odd_mul_two_pow, gapsRev_two_mul_add_one, gapsRev_odd_mul_two_pow]
  have hsub : (2 * m + 1) * 2 ^ r - 2 ^ r = m * 2 ^ (r + 1) := by
    have : (2 * m + 1) * 2 ^ r = m * 2 ^ (r + 1) + 2 ^ r := by ring
    omega
  rw [hsub]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [gapsRev_zero, eval]
  · rw [gapsRev_mul_two_pow m (r + 1) hm]
    cases hgm : gapsRev m with
    | nil => exact absurd hgm (gapsRev_ne_nil m hm)
    | cons h₂ rest =>
      simp only [eval, pow_zero, one_mul]
      have : r + h₂ + 1 = h₂ + (r + 1) := by omega
      rw [this]

private lemma eval_step_even (n : ℕ) (hn : 0 < n) :
    eval (gapsRev (2 * n)) =
      eval (gapsRev n) + eval (gapsRev (2 * n - 2 ^ padicValNat 2 n)) := by
  obtain ⟨m, r, rfl⟩ := eq_odd_mul_two_pow n hn
  rw [padicValNat_odd_mul_two_pow]
  have h2n : 2 * ((2 * m + 1) * 2 ^ r) = (2 * m + 1) * 2 ^ (r + 1) := by ring
  have hsub : 2 * ((2 * m + 1) * 2 ^ r) - 2 ^ r = (2 * (2 * m) + 1) * 2 ^ r := by
    have : 2 * ((2 * m + 1) * 2 ^ r) = (2 * (2 * m) + 1) * 2 ^ r + 2 ^ r := by ring
    omega
  rw [hsub, h2n, gapsRev_odd_mul_two_pow, gapsRev_odd_mul_two_pow, gapsRev_odd_mul_two_pow]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [gapsRev_zero, eval, pow_succ']
    omega
  · rw [gapsRev_two_mul m hm]
    cases hgm : gapsRev m with
    | nil => exact absurd hgm (gapsRev_ne_nil m hm)
    | cons h₂ rest =>
      cases rest with
      | nil =>
        simp only [eval, pow_succ']
        omega
      | cons h₃ rest' =>
        simp only [eval]
        have hadd' : h₂ + 1 + h₃ + 1 = (h₂ + h₃ + 1) + 1 := by omega
        have hsucc : eval ((h₂ + 1 + h₃ + 1) :: rest') =
            ((rest'.length + 4) / 2) * eval ((h₂ + h₃ + 1) :: rest') := by
          rw [hadd', eval_cons_succ]
        rw [hsucc]
        set B := (rest'.length + 6) / 2
        have hB : B = 1 + (rest'.length + 4) / 2 := by omega
        rw [pow_succ', hB]
        ring

private lemma b_eq_eval_gapsRev (b : ℕ → ℕ)
    (hb0 : b 0 = 1) (hb1 : b 1 = 1)
    (hb_odd : ∀ n : ℕ, 0 < n → b (2 * n + 1) = b (n - 2 ^ padicValNat 2 n))
    (hb_even : ∀ n : ℕ, 0 < n → b (2 * n) = b n + b (2 * n - 2 ^ padicValNat 2 n)) :
    ∀ n : ℕ, b n = eval (gapsRev n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [hb0, gapsRev_zero, eval]
    | 1 => simp [hb1, gapsRev_one, eval]
    | m + 2 =>
      by_cases hodd : (m + 2) % 2 = 1
      · set k := (m + 2) / 2
        have hkpos : 0 < k := by omega
        have heq : m + 2 = 2 * k + 1 := by omega
        rw [heq, hb_odd k hkpos, eval_step_odd k hkpos]
        have hle : k - 2 ^ padicValNat 2 k ≤ k := Nat.sub_le _ _
        exact ih _ (by omega)
      · set k := (m + 2) / 2
        have hkpos : 0 < k := by omega
        have heq : m + 2 = 2 * k := by omega
        rw [heq, hb_even k hkpos, eval_step_even k hkpos]
        have h1 : k < 2 * k := by omega
        have h2 : 2 * k - 2 ^ padicValNat 2 k < 2 * k := by
          have : 0 < 2 ^ padicValNat 2 k := by positivity
          omega
        rw [ih k (by omega), ih _ (by omega)]

/-! ### Section 2: Proof of the second claim `b ((4^n - 1) / 3) = (((n + 1) / 2)!)^3` -/

private lemma three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨4 * q + 1, ?_⟩
    have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
    omega

private lemma alt_succ (n : ℕ) :
    (4 ^ (n + 1) - 1) / 3 = 4 * ((4 ^ n - 1) / 3) + 1 := by
  obtain ⟨q, hq⟩ := three_dvd_four_pow_sub_one n
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
  have h1 : (4 ^ n - 1) / 3 = q := by omega
  have h2 : 4 ^ (n + 1) - 1 = 3 * (4 * q + 1) := by
    have : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    omega
  omega

private lemma gapsRev_alt : ∀ n : ℕ, 0 < n →
    gapsRev ((4 ^ n - 1) / 3) = 0 :: List.replicate (n - 1) 1 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    rcases n with _ | n
    · simp [gapsRev_one]
    · rw [alt_succ (n + 1)]
      have hpos : 0 < (4 ^ (n + 1) - 1) / 3 := by
        have : 4 ≤ 4 ^ (n + 1) := by
          calc 4 = 4 ^ 1 := by simp
            _ ≤ 4 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h4 : 4 * ((4 ^ (n + 1) - 1) / 3) + 1 =
          2 * (2 * ((4 ^ (n + 1) - 1) / 3)) + 1 := by ring
      rw [h4, gapsRev_two_mul_add_one, gapsRev_two_mul _ hpos, ih (by omega)]
      simp [List.replicate_succ]

private lemma eval_zero_replicate_one : ∀ m : ℕ,
    eval (0 :: List.replicate m 1) = (Nat.factorial (m / 2 + 1)) ^ 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [eval]
    | 1 => simp [eval]
    | k + 2 =>
      rw [List.replicate_succ, List.replicate_succ]
      simp only [eval, pow_zero, one_mul]
      have h3 : (1 + 1 + 1 : ℕ) = 0 + 3 := rfl
      rw [h3, eval_cons_add]
      simp only [List.length_replicate]
      rw [ih k (by omega)]
      have hbase : (k + 4) / 2 = k / 2 + 2 := by omega
      have hidx : (k + 2) / 2 + 1 = (k / 2 + 1) + 1 := by omega
      rw [hbase, hidx, ← mul_pow, ← Nat.factorial_succ]

private lemma claim_two (b : ℕ → ℕ)
    (hb0 : b 0 = 1) (hb1 : b 1 = 1)
    (hb_odd : ∀ n : ℕ, 0 < n → b (2 * n + 1) = b (n - 2 ^ padicValNat 2 n))
    (hb_even : ∀ n : ℕ, 0 < n → b (2 * n) = b n + b (2 * n - 2 ^ padicValNat 2 n))
    (n : ℕ) :
    b ((4 ^ n - 1) / 3) = (Nat.factorial ((n + 1) / 2)) ^ 3 := by
  rw [b_eq_eval_gapsRev b hb0 hb1 hb_odd hb_even]
  rcases n with _ | n
  · simp [gapsRev_zero, eval]
  · rw [gapsRev_alt (n + 1) (by omega), eval_zero_replicate_one]
    have : (n + 1 - 1) / 2 + 1 = (n + 1 + 1) / 2 := by omega
    rw [this]

/-! ### Section 3: Counting maximal rook placements via empty-row/column profiles -/

private lemma card_le_bijections {α : Type*} [LinearOrder α] [DecidableEq α] :
    ∀ (k : ℕ) (A B : Finset α), A.card = k → B.card = k →
      Fintype.card {f : A ≃ B // ∀ x : A, (f x : α) ≤ x} =
        ∏ a ∈ A, ((B.filter (· ≤ a)).card - (A.filter (· < a)).card) := by
  intro k
  induction k with
  | zero =>
    intro A B hA hB
    have hAe : A = ∅ := Finset.card_eq_zero.mp hA
    have hBe : B = ∅ := Finset.card_eq_zero.mp hB
    subst hAe; subst hBe
    simp only [Finset.prod_empty]
    have : Unique {f : (∅ : Finset α) ≃ (∅ : Finset α) // ∀ x, (f x : α) ≤ x} :=
      { default := ⟨Equiv.refl _, fun x => nomatch x.2⟩
        uniq := fun ⟨f, _⟩ => by
          ext x; exact nomatch x.2 }
    exact Fintype.card_unique
  | succ k ih =>
    intro A B hA hB
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let a₀ : α := A.min' hAne
    have ha₀A : a₀ ∈ A := Finset.min'_mem A hAne
    have hmin : ∀ a ∈ A, a₀ ≤ a := fun a ha => Finset.min'_le A a ha
    have hlt0 : (A.filter (· < a₀)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha
      exact not_lt.mpr (hmin a ha)
    let B₀ : Finset α := B.filter (· ≤ a₀)
    -- Partition {f : A ≃ B // ∀ x, f x ≤ x} by b = f ⟨a₀, ha₀A⟩ ∈ B₀
    let e : {f : A ≃ B // ∀ x : A, (f x : α) ≤ x} ≃
        Σ b : B₀, {g : (A.erase a₀) ≃ (B.erase b.1) // ∀ x : A.erase a₀, (g x : α) ≤ x} :=
      { toFun := fun ⟨f, hf⟩ =>
          let bval : α := (f ⟨a₀, ha₀A⟩).1
          have hbB : bval ∈ B := (f ⟨a₀, ha₀A⟩).2
          have hble : bval ≤ a₀ := hf ⟨a₀, ha₀A⟩
          have hbB₀ : bval ∈ B₀ := Finset.mem_filter.mpr ⟨hbB, hble⟩
          let gFun : A.erase a₀ → B.erase bval := fun x =>
            ⟨(f ⟨x.1, Finset.mem_of_mem_erase x.2⟩).1,
              Finset.mem_erase.mpr ⟨fun h => by
                have hinj := f.injective (Subtype.ext h)
                exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val hinj),
                (f ⟨x.1, Finset.mem_of_mem_erase x.2⟩).2⟩⟩
          let gInv : B.erase bval → A.erase a₀ := fun y =>
            ⟨(f.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).1,
              Finset.mem_erase.mpr ⟨fun h => by
                have := congrArg f (Subtype.ext h : f.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩ = ⟨a₀, ha₀A⟩)
                simp at this
                exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val this),
                (f.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).2⟩⟩
          ⟨⟨bval, hbB₀⟩, ⟨⟨gFun, gInv,
            fun x => by ext; simp [gFun, gInv],
            fun y => by ext; simp [gFun, gInv]⟩,
            fun x => hf ⟨x.1, Finset.mem_of_mem_erase x.2⟩⟩⟩
        invFun := fun ⟨⟨bval, hbB₀⟩, ⟨g, hg⟩⟩ =>
          have hbB : bval ∈ B := (Finset.mem_filter.mp hbB₀).1
          have hble : bval ≤ a₀ := (Finset.mem_filter.mp hbB₀).2
          let fFun : A → B := fun x =>
            if hx : x.1 = a₀ then ⟨bval, hbB⟩
            else ⟨(g ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1,
              Finset.mem_of_mem_erase (g ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2⟩
          let fInv : B → A := fun y =>
            if hy : y.1 = bval then ⟨a₀, ha₀A⟩
            else ⟨(g.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1,
              Finset.mem_of_mem_erase (g.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2⟩
          ⟨⟨fFun, fInv,
            fun x => by
              ext
              by_cases hx : x.1 = a₀
              · simp [fFun, fInv, hx]
              · have hne : (g ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1 ≠ bval :=
                  (Finset.mem_erase.mp (g ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2).1
                simp [fFun, fInv, hx, hne],
            fun y => by
              ext
              by_cases hy : y.1 = bval
              · simp [fFun, fInv, hy]
              · have hne : (g.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1 ≠ a₀ :=
                  (Finset.mem_erase.mp (g.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2).1
                simp [fFun, fInv, hy, hne]⟩,
            fun x => by
              change (fFun x).1 ≤ x.1
              by_cases hx : x.1 = a₀
              · simp [fFun, hx, hble]
              · simp only [fFun, dif_neg hx]
                exact hg ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩⟩
        left_inv := fun ⟨f, hf⟩ => by
          ext x
          by_cases hx : x.1 = a₀
          · have : x = ⟨a₀, ha₀A⟩ := Subtype.ext hx
            subst this; simp
          · simp [hx]
        right_inv := fun ⟨⟨bval, hbB₀⟩, ⟨g, hg⟩⟩ => by
          have hheq : ∀ (b₁ b₂ : B₀) (hb : b₁ = b₂)
              (g₁ : {g : A.erase a₀ ≃ B.erase b₁.1 // ∀ x : A.erase a₀, (g x : α) ≤ x})
              (g₂ : {g : A.erase a₀ ≃ B.erase b₂.1 // ∀ x : A.erase a₀, (g x : α) ≤ x}),
              (∀ x, (g₁.1 x).1 = (g₂.1 x).1) → HEq g₁ g₂ := by
            rintro b₁ _ rfl g₁ g₂ h
            exact heq_of_eq (Subtype.ext (Equiv.ext fun x => Subtype.ext (h x)))
          refine Sigma.ext (Subtype.ext (by simp)) (hheq _ _ (Subtype.ext (by simp)) _ _ fun x => ?_)
          have hx : x.1 ≠ a₀ := (Finset.mem_erase.mp x.2).1
          simp [hx] }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hfiber : ∀ b : B₀,
        Fintype.card {g : (A.erase a₀) ≃ (B.erase b.1) // ∀ x : A.erase a₀, (g x : α) ≤ x} =
          ∏ a ∈ A.erase a₀, ((B.filter (· ≤ a)).card - (A.filter (· < a)).card) := by
      intro ⟨bval, hbB₀⟩
      have hbB : bval ∈ B := (Finset.mem_filter.mp hbB₀).1
      have hble : bval ≤ a₀ := (Finset.mem_filter.mp hbB₀).2
      rw [ih (A.erase a₀) (B.erase bval) (by rw [Finset.card_erase_of_mem ha₀A]; omega)
        (by rw [Finset.card_erase_of_mem hbB]; omega)]
      refine Finset.prod_congr rfl fun a ha => ?_
      have haA : a ∈ A := Finset.mem_of_mem_erase ha
      have ha_ne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
      have ha₀_lt : a₀ < a := lt_of_le_of_ne (hmin a haA) (Ne.symm ha_ne)
      have hb_le_a : bval ≤ a := le_trans hble (le_of_lt ha₀_lt)
      have hBfilt : (B.erase bval).filter (· ≤ a) = (B.filter (· ≤ a)).erase bval := by
        ext x; simp [and_left_comm, and_comm]
      have hAfilt : (A.erase a₀).filter (· < a) = (A.filter (· < a)).erase a₀ := by
        ext x; simp [and_left_comm, and_comm]
      have hb_in : bval ∈ B.filter (· ≤ a) := Finset.mem_filter.mpr ⟨hbB, hb_le_a⟩
      have ha₀_in : a₀ ∈ A.filter (· < a) := Finset.mem_filter.mpr ⟨ha₀A, ha₀_lt⟩
      rw [hBfilt, hAfilt, Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha₀_in]
      have hBpos : 1 ≤ (B.filter (· ≤ a)).card := Finset.card_pos.mpr ⟨bval, hb_in⟩
      have hApos : 1 ≤ (A.filter (· < a)).card := Finset.card_pos.mpr ⟨a₀, ha₀_in⟩
      omega
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    rw [← Finset.mul_prod_erase A _ ha₀A, hlt0, Nat.sub_zero]

private def lowerHalf {n : ℕ} (U : Finset (Fin n)) : Finset (Fin n) :=
  U.filter fun x => (U.filter (· < x)).card < U.card / 2

private def upperHalf {n : ℕ} (U : Finset (Fin n)) : Finset (Fin n) :=
  U \ lowerHalf U

private lemma lowerHalf_lt_upperHalf {n : ℕ} (U : Finset (Fin n)) :
    ∀ r ∈ lowerHalf U, ∀ c ∈ upperHalf U, r < c := by
  intro r hr c hc
  rw [lowerHalf, Finset.mem_filter] at hr
  rw [upperHalf, Finset.mem_sdiff, lowerHalf, Finset.mem_filter] at hc
  have hcnot : ¬ (U.filter (· < c)).card < U.card / 2 := fun h => hc.2 ⟨hc.1, h⟩
  by_contra hle
  push Not at hle
  have hsub : U.filter (· < c) ⊆ U.filter (· < r) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
  have hcard := Finset.card_le_card hsub
  omega

private lemma card_filter_lt_bij {n : ℕ} (U : Finset (Fin n)) :
    (U.image fun x => (U.filter (· < x)).card) = Finset.range U.card := by
  have hinj : Set.InjOn (fun x => (U.filter (· < x)).card) U := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · have hss : U.filter (· < x) ⊂ U.filter (· < y) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 hlt⟩
        · intro heq
          have : x ∈ U.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hlt⟩
          rw [← heq, Finset.mem_filter] at this
          exact lt_irrefl x this.2
      exact absurd hxy (ne_of_lt (Finset.card_lt_card hss))
    · exact heq
    · have hss : U.filter (· < y) ⊂ U.filter (· < x) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 hgt⟩
        · intro heq
          have : y ∈ U.filter (· < x) := Finset.mem_filter.mpr ⟨hy, hgt⟩
          rw [← heq, Finset.mem_filter] at this
          exact lt_irrefl y this.2
      exact absurd hxy (ne_of_gt (Finset.card_lt_card hss))
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    rw [Finset.mem_range]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have : x ∈ U.filter (· < x) := by rw [heq]; exact hx
    exact lt_irrefl x (Finset.mem_filter.mp this).2
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]

private lemma card_lowerHalf {n : ℕ} (U : Finset (Fin n)) :
    (lowerHalf U).card = U.card / 2 := by
  have hinj : Set.InjOn (fun x => (U.filter (· < x)).card) (lowerHalf U) := by
    intro x hx y hy hxy
    have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
    have hyU : y ∈ U := (Finset.mem_filter.mp hy).1
    rcases lt_trichotomy x y with hlt | heq | hgt
    · have hss : U.filter (· < x) ⊂ U.filter (· < y) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => by
          rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩, fun heq => by
          have : x ∈ U.filter (· < y) := Finset.mem_filter.mpr ⟨hxU, hlt⟩
          rw [← heq, Finset.mem_filter] at this; exact lt_irrefl x this.2⟩
      exact absurd hxy (ne_of_lt (Finset.card_lt_card hss))
    · exact heq
    · have hss : U.filter (· < y) ⊂ U.filter (· < x) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => by
          rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hgt⟩, fun heq => by
          have : y ∈ U.filter (· < x) := Finset.mem_filter.mpr ⟨hyU, hgt⟩
          rw [← heq, Finset.mem_filter] at this; exact lt_irrefl y this.2⟩
      exact absurd hxy (ne_of_gt (Finset.card_lt_card hss))
  have himg : ((lowerHalf U).image fun x => (U.filter (· < x)).card) =
      Finset.range (U.card / 2) := by
    ext k
    simp only [Finset.mem_image, lowerHalf, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨x, ⟨_, hlt⟩, rfl⟩; exact hlt
    · intro hk
      have hk' : k ∈ Finset.range U.card := Finset.mem_range.mpr (by omega)
      rw [← card_filter_lt_bij U, Finset.mem_image] at hk'
      obtain ⟨x, hxU, hxk⟩ := hk'
      exact ⟨x, ⟨hxU, hxk ▸ hk⟩, hxk⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

private lemma card_upperHalf {n : ℕ} (U : Finset (Fin n)) (hU : Even U.card) :
    (upperHalf U).card = U.card / 2 := by
  have hsub : lowerHalf U ⊆ U := Finset.filter_subset _ _
  rw [upperHalf, Finset.card_sdiff_of_subset hsub, card_lowerHalf]
  obtain ⟨m, hm⟩ := hU
  omega

private lemma eq_lowerHalf_of_split {n : ℕ} (R C : Finset (Fin n))
    (hcard : R.card = C.card) (hlt : ∀ r ∈ R, ∀ c ∈ C, r < c) :
    R = lowerHalf (R ∪ C) ∧ C = upperHalf (R ∪ C) := by
  have hdisj : Disjoint R C := Finset.disjoint_left.mpr fun x hxR hxC =>
    lt_irrefl x (hlt x hxR x hxC)
  have hUcard : (R ∪ C).card = 2 * R.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard]; omega
  have hR : R = lowerHalf (R ∪ C) := by
    ext x
    simp only [lowerHalf, Finset.mem_filter, Finset.mem_union, hUcard]
    constructor
    · intro hxR
      refine ⟨Or.inl hxR, ?_⟩
      have hsub : (R ∪ C).filter (· < x) ⊂ R := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro y hy
          rw [Finset.mem_filter, Finset.mem_union] at hy
          rcases hy.1 with hyR | hyC
          · exact hyR
          · exact absurd (lt_trans (hlt x hxR y hyC) hy.2) (lt_irrefl x)
        · intro heq
          have : x ∈ (R ∪ C).filter (· < x) := by rw [heq]; exact hxR
          exact lt_irrefl x (Finset.mem_filter.mp this).2
      have := Finset.card_lt_card hsub
      omega
    · rintro ⟨hxR | hxC, hltc⟩
      · exact hxR
      · have hsub : R ⊆ (R ∪ C).filter (· < x) := by
          intro r hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left C hr, hlt r hr x hxC⟩
        have := Finset.card_le_card hsub
        omega
  refine ⟨hR, ?_⟩
  rw [upperHalf, ← hR, Finset.union_sdiff_cancel_left hdisj]

private def countU {n : ℕ} (U : Finset (Fin n)) : ℕ :=
  ∏ a ∈ Finset.univ \ lowerHalf U,
    (1 + ((lowerHalf U).filter (· ≤ a)).card - ((upperHalf U).filter (· ≤ a)).card)

private lemma a_eq_sum_countU (n : ℕ) :
    a n = ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => Even U.card),
      countU U := by
  classical
  rw [a, show {S : Finset (Fin n × Fin n) | IsMaxRooks n S} =
      ↑(Finset.univ.filter (IsMaxRooks n)) by ext S; simp]
  rw [Set.ncard_coe_finset]
  let prof : Finset (Fin n × Fin n) → Finset (Fin n) := fun S =>
    (Finset.univ \ S.image Prod.fst) ∪ (Finset.univ \ S.image Prod.snd)
  have hmaps : ∀ S ∈ Finset.univ.filter (IsMaxRooks n),
      prof S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => Even U.card) := by
    intro S hS
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨hsub, hnonatk, hctrl⟩ := hS.2
    have hfst : (S.image Prod.fst).card = S.card :=
      Finset.card_image_of_injOn fun p hp q hq hpq => by
        by_contra hne
        exact (hnonatk p hp q hq hne).1 hpq
    have hsnd : (S.image Prod.snd).card = S.card :=
      Finset.card_image_of_injOn fun p hp q hq hpq => by
        by_contra hne
        exact (hnonatk p hp q hq hne).2 hpq
    have hRcard : (Finset.univ \ S.image Prod.fst).card =
        (Finset.univ \ S.image Prod.snd).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), hfst, hsnd]
    have hdisj : Disjoint (Finset.univ \ S.image Prod.fst) (Finset.univ \ S.image Prod.snd) := by
      refine Finset.disjoint_left.mpr fun x hxR hxC => ?_
      have hxboard : (x, x) ∈ board n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      obtain ⟨q, hqS, hq⟩ := hctrl (x, x) hxboard
      rcases hq with hq1 | hq2
      · exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_image.mpr ⟨q, hqS, hq1⟩)
      · exact (Finset.mem_sdiff.mp hxC).2 (Finset.mem_image.mpr ⟨q, hqS, hq2⟩)
    rw [Finset.card_union_of_disjoint hdisj, hRcard]
    exact ⟨_, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hUeven : Even U.card := (Finset.mem_filter.mp hU).2
  set R := lowerHalf U
  set C := upperHalf U
  set A := Finset.univ \ R
  set B := Finset.univ \ C
  have hRC_card : R.card = C.card := by
    rw [card_lowerHalf, card_upperHalf U hUeven]
  have hAB_card : A.card = B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hRC_card]
  have hRC_lt : ∀ r ∈ R, ∀ c ∈ C, r < c := lowerHalf_lt_upperHalf U
  -- Bijection between {f : A ≃ B // ∀ x : A, (f x : Fin n) ≤ x} and fiber over U
  let fiber := (Finset.univ.filter (IsMaxRooks n)).filter (fun S => prof S = U)
  have hcard_fiber : fiber.card = Fintype.card {f : A ≃ B // ∀ x : A, (f x : Fin n) ≤ x} := by
    rw [← Fintype.card_coe]
    let mkS : {f : A ≃ B // ∀ x : A, (f x : Fin n) ≤ x} → fiber := fun ⟨f, hf⟩ =>
      let S : Finset (Fin n × Fin n) := A.attach.image fun x => (x.1, (f x).1)
      have hfstS : S.image Prod.fst = A := by ext i; simp [S]
      have hsndS : S.image Prod.snd = B := by
        ext j
        simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact (f ⟨a, ha⟩).2
        · intro hj
          exact ⟨((f.symm ⟨j, hj⟩).1, j),
            ⟨(f.symm ⟨j, hj⟩).1, (f.symm ⟨j, hj⟩).2, by simp⟩, rfl⟩
      have hmax : IsMaxRooks n S := by
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf x⟩
        · intro p hp q hq hpq
          rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
          rcases Finset.mem_image.mp hq with ⟨y, _, rfl⟩
          refine ⟨fun h1 => hpq (by
            have : x = y := Subtype.ext h1; subst this; rfl),
            fun h2 => hpq (by
            have : f x = f y := Subtype.ext h2
            have : x = y := f.injective this
            subst this; rfl)⟩
        · intro p hp
          have hple : p.2 ≤ p.1 := (Finset.mem_filter.mp hp).2
          by_cases h1 : p.1 ∈ A
          · exact ⟨(p.1, (f ⟨p.1, h1⟩).1),
              Finset.mem_image.mpr ⟨⟨p.1, h1⟩, Finset.mem_attach _ _, rfl⟩, Or.inl rfl⟩
          · have hp1R : p.1 ∈ R := by
              simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at h1
              exact h1
            have hp2B : p.2 ∈ B := by
              simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and]
              intro hp2C
              exact not_lt.mpr hple (hRC_lt p.1 hp1R p.2 hp2C)
            let x := f.symm ⟨p.2, hp2B⟩
            refine ⟨(x.1, (f x).1), Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩,
              Or.inr ?_⟩
            simp [x]
      have hprofS : prof S = U := by
        simp only [prof, hfstS, hsndS, A, B]
        have h1 : Finset.univ \ (Finset.univ \ R) = R := by ext x; simp
        have h2 : Finset.univ \ (Finset.univ \ C) = C := by ext x; simp
        rw [h1, h2]
        exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax⟩, hprofS⟩⟩
    symm
    refine Fintype.card_of_bijective (f := mkS) ⟨?_, ?_⟩
    · -- Injectivity of mkS
      rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq
      have hSet : (A.attach.image fun x => (x.1, (f₁ x).1)) =
          (A.attach.image fun x => (x.1, (f₂ x).1)) := congrArg Subtype.val hEq
      apply Subtype.ext
      ext x
      have hmem : (x.1, (f₁ x).1) ∈ (A.attach.image fun y => (y.1, (f₂ y).1)) := by
        rw [← hSet]
        exact Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
      have hxy : y = x := Subtype.ext (congrArg Prod.fst hy)
      have h2 : (f₂ y).1 = (f₁ x).1 := congrArg Prod.snd hy
      rw [hxy] at h2
      exact congrArg Fin.val h2.symm
    · -- Surjectivity of mkS
      rintro ⟨S, hS⟩
      have hS' := Finset.mem_filter.mp hS
      have hmax : IsMaxRooks n S := (Finset.mem_filter.mp hS'.1).2
      have hprof : prof S = U := hS'.2
      obtain ⟨hsub, hnonatk, hctrl⟩ := hmax
      have hfst_inj : Set.InjOn Prod.fst (S : Set (Fin n × Fin n)) := fun p hp q hq hpq => by
        by_contra hne; exact (hnonatk p hp q hq hne).1 hpq
      have hsnd_inj : Set.InjOn Prod.snd (S : Set (Fin n × Fin n)) := fun p hp q hq hpq => by
        by_contra hne; exact (hnonatk p hp q hq hne).2 hpq
      have hRcard : (Finset.univ \ S.image Prod.fst).card =
          (Finset.univ \ S.image Prod.snd).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_image_of_injOn hfst_inj, Finset.card_image_of_injOn hsnd_inj]
      have hlt' : ∀ r ∈ Finset.univ \ S.image Prod.fst,
          ∀ c ∈ Finset.univ \ S.image Prod.snd, r < c := by
        intro r hr c hc
        by_contra hle; push Not at hle
        obtain ⟨q, hqS, hq1 | hq2⟩ := hctrl (r, c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        · exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_image.mpr ⟨q, hqS, hq1⟩)
        · exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_image.mpr ⟨q, hqS, hq2⟩)
      have hsplit := eq_lowerHalf_of_split _ _ hRcard hlt'
      change (Finset.univ \ S.image Prod.fst) ∪ (Finset.univ \ S.image Prod.snd) = U at hprof
      rw [hprof] at hsplit
      have hAeq : S.image Prod.fst = A := by
        ext x
        have : x ∈ Finset.univ \ S.image Prod.fst ↔ x ∈ R := by rw [hsplit.1]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
        simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      have hBeq : S.image Prod.snd = B := by
        ext y
        have : y ∈ Finset.univ \ S.image Prod.snd ↔ y ∈ C := by rw [hsplit.2]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
        simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      let toB : A → B := fun x =>
        have hx : x.1 ∈ S.image Prod.fst := hAeq.symm ▸ x.2
        let p := Classical.choose (Finset.mem_image.mp hx)
        have hp := Classical.choose_spec (Finset.mem_image.mp hx)
        ⟨p.2, hBeq ▸ Finset.mem_image.mpr ⟨p, hp.1, rfl⟩⟩
      let toA : B → A := fun y =>
        have hy : y.1 ∈ S.image Prod.snd := hBeq.symm ▸ y.2
        let q := Classical.choose (Finset.mem_image.mp hy)
        have hq := Classical.choose_spec (Finset.mem_image.mp hy)
        ⟨q.1, hAeq ▸ Finset.mem_image.mpr ⟨q, hq.1, rfl⟩⟩
      let fEquiv : A ≃ B :=
        { toFun := toB
          invFun := toA
          left_inv := fun x => by
            apply Subtype.ext
            have hx : x.1 ∈ S.image Prod.fst := hAeq.symm ▸ x.2
            set p := Classical.choose (Finset.mem_image.mp hx)
            have hp := Classical.choose_spec (Finset.mem_image.mp hx)
            have hy : p.2 ∈ S.image Prod.snd := Finset.mem_image.mpr ⟨p, hp.1, rfl⟩
            set q := Classical.choose (Finset.mem_image.mp hy)
            have hq := Classical.choose_spec (Finset.mem_image.mp hy)
            have hpq : q = p := hsnd_inj hq.1 hp.1 hq.2
            change q.1 = x.1
            rw [hpq, hp.2]
          right_inv := fun y => by
            apply Subtype.ext
            have hy : y.1 ∈ S.image Prod.snd := hBeq.symm ▸ y.2
            set q := Classical.choose (Finset.mem_image.mp hy)
            have hq := Classical.choose_spec (Finset.mem_image.mp hy)
            have hx : q.1 ∈ S.image Prod.fst := Finset.mem_image.mpr ⟨q, hq.1, rfl⟩
            set p := Classical.choose (Finset.mem_image.mp hx)
            have hp := Classical.choose_spec (Finset.mem_image.mp hx)
            have hpq : p = q := hfst_inj hp.1 hq.1 hp.2
            change p.2 = y.1
            rw [hpq, hq.2] }
      have hfLe : ∀ x : A, (fEquiv x : Fin n) ≤ x := fun x => by
        have hx : x.1 ∈ S.image Prod.fst := hAeq.symm ▸ x.2
        set p := Classical.choose (Finset.mem_image.mp hx)
        have hp := Classical.choose_spec (Finset.mem_image.mp hx)
        have hple : p.2 ≤ p.1 := (Finset.mem_filter.mp (hsub hp.1)).2
        change p.2 ≤ x.1
        rw [← hp.2]
        exact hple
      refine ⟨⟨fEquiv, hfLe⟩, Subtype.ext ?_⟩
      ext ⟨i, j⟩
      simp only [mkS, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨a, ha, rfl, rfl⟩
        have ha' : a ∈ S.image Prod.fst := hAeq.symm ▸ ha
        have hp := Classical.choose_spec (Finset.mem_image.mp ha')
        change (a, (Classical.choose (Finset.mem_image.mp ha')).2) ∈ S
        have hpair : (a, (Classical.choose (Finset.mem_image.mp ha')).2) =
            Classical.choose (Finset.mem_image.mp ha') := by
          ext <;> simp [hp.2]
        rw [hpair]; exact hp.1
      · intro hij
        have hi : i ∈ A := hAeq ▸ Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
        refine ⟨i, hi, rfl, ?_⟩
        have hi' : i ∈ S.image Prod.fst := hAeq.symm ▸ hi
        have hp := Classical.choose_spec (Finset.mem_image.mp hi')
        have heq := hfst_inj hp.1 hij hp.2
        exact congrArg Prod.snd heq
  rw [hcard_fiber, card_le_bijections A.card A B rfl hAB_card.symm]
  refine Finset.prod_congr rfl fun a ha => ?_
  have haR : a ∉ R := (Finset.mem_sdiff.mp ha).2
  have hBfilt : (B.filter (· ≤ a)).card = (a.1 + 1) - (C.filter (· ≤ a)).card := by
    have hdisj : Disjoint (B.filter (· ≤ a)) (C.filter (· ≤ a)) := by
      refine Finset.disjoint_left.mpr fun x hxB hxC => ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxB).1).2 (Finset.mem_filter.mp hxC).1
    have hunion : B.filter (· ≤ a) ∪ C.filter (· ≤ a) = Finset.univ.filter (· ≤ a) := by
      ext x; simp [B]; tauto
    have huniv : (Finset.univ.filter (· ≤ a)).card = a.1 + 1 := by
      have himg : ((Finset.univ.filter (· ≤ a)).image Fin.val) = Finset.range (a.1 + 1) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact Nat.lt_succ_of_le hx
        · intro hk; exact ⟨⟨k, by omega⟩, Nat.lt_succ_iff.mp hk, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, huniv] at hsum
    omega
  have hAfilt : (A.filter (· < a)).card = a.1 - (R.filter (· ≤ a)).card := by
    have hRlt : R.filter (· < a) = R.filter (· ≤ a) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · exact fun ⟨hx, hlt⟩ => ⟨hx, le_of_lt hlt⟩
      · exact fun ⟨hx, hle⟩ => ⟨hx, lt_of_le_of_ne hle fun h => haR (h ▸ hx)⟩
    have hdisj : Disjoint (A.filter (· < a)) (R.filter (· < a)) := by
      refine Finset.disjoint_left.mpr fun x hxA hxR => ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA).1).2 (Finset.mem_filter.mp hxR).1
    have hunion : A.filter (· < a) ∪ R.filter (· < a) = Finset.univ.filter (· < a) := by
      ext x; simp [A]; tauto
    have huniv : (Finset.univ.filter (· < a)).card = a.1 := by
      have himg : ((Finset.univ.filter (· < a)).image Fin.val) = Finset.range a.1 := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, huniv, hRlt] at hsum
    omega
  have hCR : (C.filter (· ≤ a)).card ≤ (R.filter (· ≤ a)).card := by
    by_cases hCne : (C.filter (· ≤ a)).Nonempty
    · obtain ⟨c, hc⟩ := hCne
      have hcC : c ∈ C := (Finset.mem_filter.mp hc).1
      have hca : c ≤ a := (Finset.mem_filter.mp hc).2
      have hRall : R.filter (· ≤ a) = R := by
        ext r
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hr
        exact le_trans (le_of_lt (hRC_lt r hr c hcC)) hca
      rw [hRall, hRC_card]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hCne, Finset.card_empty]
      exact Nat.zero_le _
  have hCle : (C.filter (· ≤ a)).card ≤ a.1 + 1 := by
    have : (C.filter (· ≤ a)).card ≤ (Finset.univ.filter (· ≤ a)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have huniv : (Finset.univ.filter (· ≤ a)).card = a.1 + 1 := by
      have himg : ((Finset.univ.filter (· ≤ a)).image Fin.val) = Finset.range (a.1 + 1) := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact Nat.lt_succ_of_le hx
        · intro hk; exact ⟨⟨k, by omega⟩, Nat.lt_succ_iff.mp hk, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    omega
  have hRle : (R.filter (· ≤ a)).card ≤ a.1 := by
    have hRlt : R.filter (· ≤ a) ⊆ Finset.univ.filter (· < a) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, lt_of_le_of_ne hx.2 fun h => haR (h ▸ hx.1)⟩
    have := Finset.card_le_card hRlt
    have huniv : (Finset.univ.filter (· < a)).card = a.1 := by
      have himg : ((Finset.univ.filter (· < a)).image Fin.val) = Finset.range a.1 := by
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    omega
  change (B.filter (· ≤ a)).card - (A.filter (· < a)).card =
    1 + (R.filter (· ≤ a)).card - (C.filter (· ≤ a)).card
  rw [hBfilt, hAfilt]
  omega

/-! ### Section 4: Bijection between `Finset.range (2 ^ (n - 1))` and even-cardinality subsets -/

private def ofGapsRev : List ℕ → ℕ
  | [] => 0
  | g :: gs => (2 * ofGapsRev gs + 1) * 2 ^ g

private lemma gapsRev_ofGapsRev (L : List ℕ) : gapsRev (ofGapsRev L) = L := by
  induction L with
  | nil => simp [ofGapsRev, gapsRev_zero]
  | cons g gs ih =>
    simp only [ofGapsRev, gapsRev_odd_mul_two_pow, ih]

private lemma ofGapsRev_gapsRev : ∀ n : ℕ, ofGapsRev (gapsRev n) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [gapsRev_zero, ofGapsRev]
    · obtain ⟨m, r, rfl⟩ := eq_odd_mul_two_pow n hn
      rw [gapsRev_odd_mul_two_pow, ofGapsRev]
      have hm : m < (2 * m + 1) * 2 ^ r := by
        have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
        nlinarith
      rw [ih m hm]

private lemma ofGapsRev_lt_two_pow (L : List ℕ) (M : ℕ) :
    ofGapsRev L < 2 ^ M ↔ L.sum + L.length ≤ M := by
  induction L generalizing M with
  | nil => simp [ofGapsRev]
  | cons g gs ih =>
    simp only [ofGapsRev, List.sum_cons, List.length_cons]
    constructor
    · intro h
      have hge : g + 1 ≤ M := by
        by_contra hlt; push Not at hlt
        have : 2 ^ M ≤ (2 * ofGapsRev gs + 1) * 2 ^ g := by
          calc 2 ^ M ≤ 2 ^ g := Nat.pow_le_pow_right (by omega) (by omega)
            _ = 1 * 2 ^ g := (one_mul _).symm
            _ ≤ (2 * ofGapsRev gs + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
        omega
      have hsub : ofGapsRev gs < 2 ^ (M - g - 1) := by
        by_contra hge2; push Not at hge2
        have h1 : 2 ^ M = 2 * 2 ^ (M - g - 1) * 2 ^ g := by
          rw [← pow_succ', ← pow_add]
          congr 1; omega
        have h2 : 2 * 2 ^ (M - g - 1) ≤ 2 * ofGapsRev gs + 1 := by omega
        have h3 : 2 ^ M ≤ (2 * ofGapsRev gs + 1) * 2 ^ g := by
          rw [h1]; exact Nat.mul_le_mul_right _ h2
        omega
      have := (ih (M - g - 1)).mp hsub
      omega
    · intro h
      have hsub : ofGapsRev gs < 2 ^ (M - g - 1) := (ih (M - g - 1)).mpr (by omega)
      have h1 : 2 * ofGapsRev gs + 1 < 2 * 2 ^ (M - g - 1) := by omega
      have h2 : (2 * ofGapsRev gs + 1) * 2 ^ g < 2 * 2 ^ (M - g - 1) * 2 ^ g :=
        Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      have h3 : 2 * 2 ^ (M - g - 1) * 2 ^ g = 2 ^ M := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      omega

/-- Split the tail of a nonempty `gapsRev` list into `(left, right, last)` with
`left.length = right.length`. -/
private def splitTail : List ℕ → List ℕ × List ℕ × ℕ
  | [] => ([], [], 0)
  | [x] => ([], [], x + 1)
  | a :: b :: rest =>
    ((splitTail rest).1 ++ [b], a :: (splitTail rest).2.1, (splitTail rest).2.2)

private def joinTail : List ℕ → List ℕ → ℕ → List ℕ
  | l, r, last =>
    let pairs := (l.reverse.zip r).flatMap fun p => [p.2, p.1]
    if last = 0 then pairs else pairs ++ [last - 1]

private lemma splitTail_length (t : List ℕ) :
    (splitTail t).1.length = (splitTail t).2.1.length ∧
      2 * (splitTail t).1.length + (if (splitTail t).2.2 = 0 then 0 else 1) = t.length := by
  induction t using List.twoStepInduction with
  | nil => simp [splitTail]
  | singleton x => simp [splitTail]
  | cons_cons a b rest ih =>
    simp only [splitTail]
    obtain ⟨h1, h2⟩ := ih
    simp only [List.length_append, List.length_cons, List.length_nil]
    by_cases h : (splitTail rest).2.2 = 0 <;>
      simp only [h, ite_true, ite_false] at h2 ⊢ <;> omega

private lemma splitTail_sum (t : List ℕ) :
    (splitTail t).1.sum + (splitTail t).2.1.sum + (splitTail t).2.2 +
      2 * (splitTail t).1.length = t.sum + t.length := by
  induction t using List.twoStepInduction with
  | nil => simp [splitTail]
  | singleton x => simp [splitTail]
  | cons_cons a b rest ih =>
    simp only [splitTail, List.sum_append, List.sum_cons, List.sum_nil,
      List.length_append, List.length_cons, List.length_nil]
    omega

private lemma joinTail_splitTail (t : List ℕ) :
    joinTail (splitTail t).1 (splitTail t).2.1 (splitTail t).2.2 = t := by
  induction t using List.twoStepInduction with
  | nil => simp [splitTail, joinTail]
  | singleton x => simp [splitTail, joinTail]
  | cons_cons a b rest ih =>
    simp only [splitTail]
    by_cases h : (splitTail rest).2.2 = 0
    · simp only [joinTail, h, ite_true] at ih ⊢
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.zip_cons_cons, List.flatMap_cons]
      simp [ih]
    · simp only [joinTail, h, ite_false] at ih ⊢
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.zip_cons_cons, List.flatMap_cons]
      simp [ih]

private lemma splitTail_joinTail (l r : List ℕ) (last : ℕ) (hlen : l.length = r.length) :
    splitTail (joinTail l r last) = (l, r, last) := by
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    have hr : r = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hr
    rcases last with _ | last
    · simp [joinTail, splitTail]
    · simp [joinTail, splitTail]
  | append_singleton l b ih =>
    cases r with
    | nil => simp at hlen
    | cons a r' =>
      have hlen' : l.length = r'.length := by simp at hlen; omega
      have hstep : joinTail (l ++ [b]) (a :: r') last = a :: b :: joinTail l r' last := by
        by_cases h : last = 0 <;>
          simp [joinTail, h, List.reverse_append, List.zip_cons_cons, List.flatMap_cons]
      rw [hstep, splitTail, ih r' hlen']

/-- Build the even-cardinality subset of `Fin n` from its gap triple `(l, mid, r, last)`. -/
private def buildPos (start : ℕ) : List ℕ → List ℕ
  | [] => [start]
  | d :: ds => start :: buildPos (start + d + 1) ds

private lemma buildPos_length (start : ℕ) (ds : List ℕ) :
    (buildPos start ds).length = ds.length + 1 := by
  induction ds generalizing start with
  | nil => simp [buildPos]
  | cons d ds ih => simp [buildPos, ih]

private lemma buildPos_pairwise_lt (start : ℕ) (ds : List ℕ) :
    (buildPos start ds).Pairwise (· < ·) := by
  induction ds generalizing start with
  | nil => simp [buildPos]
  | cons d ds ih =>
    simp only [buildPos, List.pairwise_cons]
    refine ⟨?_, ih (start + d + 1)⟩
    intro x hx
    have hle : ∀ s (L : List ℕ) y, y ∈ buildPos s L → s ≤ y := by
      intro s L
      induction L generalizing s with
      | nil => intro y hy; simp [buildPos] at hy; omega
      | cons e es ihe =>
        intro y hy
        simp [buildPos] at hy
        rcases hy with rfl | hy
        · exact le_rfl
        · exact le_trans (by omega) (ihe _ _ hy)
    have := hle (start + d + 1) ds x hx
    omega

private lemma buildPos_mem_le (start : ℕ) (ds : List ℕ) (x : ℕ) (hx : x ∈ buildPos start ds) :
    start ≤ x ∧ x ≤ start + ds.sum + ds.length := by
  induction ds generalizing start with
  | nil => simp [buildPos] at hx; omega
  | cons d ds ih =>
    simp only [buildPos, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · obtain ⟨h1, h2⟩ := ih (start + d + 1) hx
      simp only [List.sum_cons, List.length_cons]
      omega

private lemma buildPos_getElem_add (start : ℕ) (ds : List ℕ) (i : ℕ)
    (hi : i < (buildPos start ds).length) :
    (buildPos start ds)[i] = start + (ds.take i).sum + i := by
  induction ds generalizing start i with
  | nil =>
    simp [buildPos] at hi ⊢
    omega
  | cons d ds ih =>
    cases i with
    | zero => simp [buildPos]
    | succ i =>
      simp only [buildPos, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih (start + d + 1) i (by simpa [buildPos] using hi)]
      omega

private lemma buildPos_last (start : ℕ) (ds : List ℕ) :
    (buildPos start ds)[ds.length]'(by rw [buildPos_length]; omega) =
      start + ds.sum + ds.length := by
  rw [buildPos_getElem_add]
  simp

private def diffsOfList : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | x :: y :: rest => (y - x - 1) :: diffsOfList (y :: rest)

private lemma diffsOfList_buildPos (start : ℕ) (ds : List ℕ) :
    diffsOfList (buildPos start ds) = ds := by
  induction ds generalizing start with
  | nil => rfl
  | cons d ds ih =>
    cases ds with
    | nil => simp [buildPos, diffsOfList]; omega
    | cons d' ds' =>
      simp only [buildPos, diffsOfList] at ih ⊢
      rw [show start + d + 1 - start - 1 = d by omega, ih]

private lemma buildPos_diffsOfList : ∀ (L : List ℕ), L.Pairwise (· < ·) →
    ∀ hne : L ≠ [], buildPos (L.head hne) (diffsOfList L) = L := by
  intro L
  induction L with
  | nil => intro _ hne; exact absurd rfl hne
  | cons x rest ih =>
    intro hp _
    cases rest with
    | nil => simp [diffsOfList, buildPos]
    | cons y rest' =>
      simp only [List.head_cons, diffsOfList, buildPos]
      have hxy : x < y := (List.pairwise_cons.mp hp).1 y List.mem_cons_self
      have hrest : (y :: rest').Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
      have hadd : x + (y - x - 1) + 1 = y := by omega
      rw [hadd]
      congr 1
      exact ih hrest (List.cons_ne_nil _ _)

/-- Evaluate `countU` directly from `(l, mid, r)` where `l.length = r.length`. -/
private def evalTriple (l : List ℕ) (mid : ℕ) (r : List ℕ) : ℕ :=
  (l.length + 2) ^ mid *
    ∏ j ∈ Finset.range l.length,
      (j + 2) ^ (l[j]?.getD 0 + r[l.length - 1 - j]?.getD 0 + 1)

private lemma eval_eq_evalTriple (g : ℕ) (t : List ℕ) :
    eval (g :: t) = evalTriple (splitTail t).1 g (splitTail t).2.1 := by
  induction t using List.twoStepInduction generalizing g with
  | nil => simp [eval, splitTail, evalTriple]
  | singleton x => simp [eval, splitTail, evalTriple]
  | cons_cons a b rest ih =>
    simp only [eval, splitTail, evalTriple] at ih ⊢
    obtain ⟨hlen, h2len⟩ := splitTail_length rest
    set l := (splitTail rest).1
    set r := (splitTail rest).2.1
    have hrest_base : (rest.length + 6) / 2 = l.length + 3 := by
      split_ifs at h2len <;> omega
    have hbase : l.length + 1 + 2 = l.length + 3 := by omega
    rw [hrest_base, ih (a + b + 1)]
    simp only [List.length_append, List.length_singleton, hbase]
    rw [Finset.prod_range_succ]
    have hlast_idx : l.length + 1 - 1 - l.length = 0 := by omega
    have hl_last : (l ++ [b])[l.length]? = some b := by
      rw [List.getElem?_append_right le_rfl]; simp
    have hr_zero : (a :: r)[0]? = some a := rfl
    rw [hlast_idx, hl_last, hr_zero]
    simp only [Option.getD_some]
    have hprod_eq :
        ∏ j ∈ Finset.range l.length,
            (j + 2) ^ ((l ++ [b])[j]?.getD 0 + (a :: r)[l.length + 1 - 1 - j]?.getD 0 + 1) =
          ∏ j ∈ Finset.range l.length,
            (j + 2) ^ (l[j]?.getD 0 + r[l.length - 1 - j]?.getD 0 + 1) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjlt : j < l.length := Finset.mem_range.mp hj
      have hl_j : (l ++ [b])[j]? = l[j]? := List.getElem?_append_left hjlt
      have hr_j : (a :: r)[l.length + 1 - 1 - j]? = r[l.length - 1 - j]? := by
        have : l.length + 1 - 1 - j = (l.length - 1 - j) + 1 := by omega
        rw [this]; rfl
      rw [hl_j, hr_j]
    rw [hprod_eq]
    have hcomm : b + a + 1 = a + b + 1 := by omega
    rw [hcomm]
    ring

/-- Given `n` and `l, mid, r, last` with `l.length = r.length` and
`l.sum + mid + r.sum + last + 2 * (l.length + 1) ≤ n`, construct the even-sized `U ⊆ Fin n`. -/
private def setOfTriple (n : ℕ) (l : List ℕ) (mid : ℕ) (r : List ℕ) (last : ℕ)
    (hle : l.sum + mid + r.sum + last + 2 * (l.length + 1) ≤ n)
    (hlen : l.length = r.length) : Finset (Fin n) :=
  let ds := l ++ [mid] ++ r
  let start := n - (ds.sum + ds.length + 1 + last)
  (buildPos start ds).pmap (fun x hx => ⟨x, hx⟩) (fun x hx => by
    have hmem := (buildPos_mem_le start ds x hx).2
    have hds_sum : ds.sum = l.sum + mid + r.sum := by simp [ds]; omega
    have hds_len : ds.length = 2 * l.length + 1 := by simp [ds, hlen]; omega
    omega) |>.toFinset

private lemma countU_setOfTriple (n : ℕ) (l : List ℕ) (mid : ℕ) (r : List ℕ) (last : ℕ)
    (hle : l.sum + mid + r.sum + last + 2 * (l.length + 1) ≤ n)
    (hlen : l.length = r.length) :
    countU (setOfTriple n l mid r last hle hlen) = evalTriple l mid r := by
  set ds := l ++ [mid] ++ r
  set m := l.length + 1
  have hds_sum : ds.sum = l.sum + mid + r.sum := by simp [ds]; omega
  have hds_len : ds.length = 2 * m - 1 := by simp [ds, hlen, m]; omega
  set start := n - (ds.sum + ds.length + 1 + last)
  set pos := buildPos start ds
  have hpos_len : pos.length = 2 * m := by
    rw [buildPos_length, hds_len]; omega
  have hpos_pw : pos.Pairwise (· < ·) := buildPos_pairwise_lt start ds
  have hpos_lt : ∀ x ∈ pos, x < n := fun x hx => by
    have := (buildPos_mem_le start ds x hx).2
    omega
  set U := setOfTriple n l mid r last hle hlen
  have hmemU : ∀ x : Fin n, x ∈ U ↔ x.1 ∈ pos := by
    intro x
    simp only [U, setOfTriple, List.mem_toFinset, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : x.1 = a := by rw [← hax]
      rw [this]; exact ha
    · intro hx
      exact ⟨x.1, hx, rfl⟩
  have hpos_nodup : pos.Nodup := hpos_pw.imp ne_of_lt
  have hU_card : U.card = 2 * m := by
    have hbij : U.image Fin.val = pos.toFinset := by
      ext a
      simp only [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hmemU x).mp hx
      · intro ha; exact ⟨⟨a, hpos_lt a ha⟩, (hmemU _).mpr ha, rfl⟩
    rw [← Finset.card_image_of_injective U Fin.val_injective, hbij,
      List.toFinset_card_of_nodup hpos_nodup, hpos_len]
  -- Helper: count of elements in pos that are < a or ≤ a
  have hpos_mono : ∀ i j (hi : i < pos.length) (hj : j < pos.length),
      i < j → pos[i] < pos[j] :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hpos_pw i j hi hj hij
  have hpos_le_iff : ∀ i j (hi : i < pos.length) (hj : j < pos.length),
      pos[i] ≤ pos[j] ↔ i ≤ j := by
    intro i j hi hj
    constructor
    · intro hle'
      by_contra hgt; push Not at hgt
      exact not_lt.mpr hle' (hpos_mono j i hj hi hgt)
    · intro hle'
      rcases eq_or_lt_of_le hle' with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hpos_mono i j hi hj hlt)
  -- Characterize lowerHalf U and upperHalf U in terms of pos[i]
  have hfilt_lt_pos : ∀ i (hi : i < pos.length),
      (U.filter (· < ⟨pos[i], hpos_lt _ (List.getElem_mem hi)⟩)).card = i := by
    intro i hi
    have himg : ((U.filter (· < ⟨pos[i], hpos_lt _ (List.getElem_mem hi)⟩)).image Fin.val) =
        (pos.take i).toFinset := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨x, ⟨hxU, hxlt⟩, rfl⟩
        obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp ((hmemU x).mp hxU)
        have hji : j < i := by
          by_contra hge; push Not at hge
          have hle' := (hpos_le_iff i j hi hj).mpr hge
          change x.1 < pos[i] at hxlt
          omega
        exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp [hjx]⟩
      · intro ha
        obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp ha
        have hjlt : j < i := by simp at hj; omega
        have hjpos : j < pos.length := by omega
        have hval : pos[j] = a := by simpa [List.getElem_take] using hja
        refine ⟨⟨a, hpos_lt a (hval ▸ List.getElem_mem hjpos)⟩,
          ⟨(hmemU _).mpr (hval ▸ List.getElem_mem hjpos), ?_⟩, rfl⟩
        change a < pos[i]
        rw [← hval]
        exact hpos_mono j i hjpos hi hjlt
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg,
      List.toFinset_card_of_nodup (hpos_nodup.sublist (List.take_sublist i pos)),
      List.length_take_of_le (le_of_lt hi)]
  have hmem_R : ∀ x : Fin n, x ∈ lowerHalf U ↔
      ∃ (i : ℕ) (hi : i < m), x.1 = pos[i]'(by omega) := by
    intro x
    simp only [lowerHalf, Finset.mem_filter, hU_card]
    constructor
    · rintro ⟨hxU, hcard⟩
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp ((hmemU x).mp hxU)
      have hx_eq : x = ⟨pos[i], hpos_lt _ (List.getElem_mem hi)⟩ := Fin.ext hix.symm
      rw [hx_eq, hfilt_lt_pos i hi] at hcard
      exact ⟨i, by omega, hix.symm⟩
    · rintro ⟨i, him, hix⟩
      have hi : i < pos.length := by omega
      have hx_eq : x = ⟨pos[i], hpos_lt _ (List.getElem_mem hi)⟩ := Fin.ext hix
      refine ⟨(hmemU x).mpr (hix ▸ List.getElem_mem hi), ?_⟩
      rw [hx_eq, hfilt_lt_pos i hi]
      omega
  have hmem_C : ∀ x : Fin n, x ∈ upperHalf U ↔
      ∃ (i : ℕ) (hi : m ≤ i ∧ i < 2 * m), x.1 = pos[i]'(by omega) := by
    intro x
    rw [upperHalf, Finset.mem_sdiff, hmemU, hmem_R]
    constructor
    · rintro ⟨hxpos, hnotR⟩
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxpos
      refine ⟨i, ⟨?_, by omega⟩, hix.symm⟩
      by_contra hlt; push Not at hlt
      exact hnotR ⟨i, hlt, hix.symm⟩
    · rintro ⟨i, ⟨him, hi2m⟩, hix⟩
      have hi : i < pos.length := by omega
      refine ⟨hix ▸ List.getElem_mem hi, ?_⟩
      rintro ⟨j, hjm, hjx⟩
      have hpos_eq : pos[i] = pos[j]'(by omega) := by rw [← hix, ← hjx]
      have hij : i = j := by
        have := (hpos_le_iff i j hi (by omega)).mp (le_of_eq hpos_eq)
        have := (hpos_le_iff j i (by omega) hi).mp (le_of_eq hpos_eq.symm)
        omega
      omega
  -- Rewrite countU as a product over Finset.range n
  let factor : ℕ → ℕ := fun a =>
    if ha : a < n then
      if (⟨a, ha⟩ : Fin n) ∈ lowerHalf U then 1
      else 1 + ((lowerHalf U).filter (· ≤ ⟨a, ha⟩)).card -
        ((upperHalf U).filter (· ≤ ⟨a, ha⟩)).card
    else 1
  have hcount_eq : countU U = ∏ a ∈ Finset.range n, factor a := by
    rw [countU]
    have h1 : (∏ x ∈ Finset.univ \ lowerHalf U,
        (1 + ((lowerHalf U).filter (· ≤ x)).card - ((upperHalf U).filter (· ≤ x)).card)) =
        ∏ x : Fin n, if x ∈ lowerHalf U then 1 else
          (1 + ((lowerHalf U).filter (· ≤ x)).card - ((upperHalf U).filter (· ≤ x)).card) := by
      rw [← Finset.prod_filter_not_mul_prod_filter Finset.univ (· ∈ lowerHalf U)]
      have h2 : (∏ x ∈ Finset.univ.filter (· ∈ lowerHalf U),
          if x ∈ lowerHalf U then 1 else
            (1 + ((lowerHalf U).filter (· ≤ x)).card - ((upperHalf U).filter (· ≤ x)).card)) = 1 :=
        Finset.prod_eq_one fun x hx => if_pos (Finset.mem_filter.mp hx).2
      rw [h2, mul_one]
      have h3 : Finset.univ.filter (fun x => ¬ x ∈ lowerHalf U) = Finset.univ \ lowerHalf U := by
        ext x; simp
      rw [h3]
      refine Finset.prod_congr rfl fun x hx => (if_neg (Finset.mem_sdiff.mp hx).2).symm
    rw [h1, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [factor, x.2]
  rw [hcount_eq]
  -- Evaluate factor on each interval of [0, n)
  have hfactor_before : ∀ a < pos[0]'(by omega), factor a = 1 := by
    intro a ha
    have han : a < n := lt_trans ha (hpos_lt _ (List.getElem_mem (by omega)))
    simp only [factor, dif_pos han]
    have hR0 : (lowerHalf U).filter (· ≤ ⟨a, han⟩) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx; rw [hmem_R] at hx; obtain ⟨i, him, hix⟩ := hx
      have h0i : pos[0]'(by omega) ≤ pos[i]'(by omega) :=
        (hpos_le_iff 0 i (by omega) (by omega)).mpr (Nat.zero_le i)
      change ¬ x.1 ≤ a; omega
    have hC0 : (upperHalf U).filter (· ≤ ⟨a, han⟩) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx; rw [hmem_C] at hx; obtain ⟨i, ⟨_, hi2m⟩, hix⟩ := hx
      have h0i : pos[0]'(by omega) ≤ pos[i]'(by omega) :=
        (hpos_le_iff 0 i (by omega) (by omega)).mpr (Nat.zero_le i)
      change ¬ x.1 ≤ a; omega
    split_ifs
    · rfl
    · rw [hR0, hC0]; simp
  have hfactor_after : ∀ a, pos[2 * m - 1]'(by omega) ≤ a → a < n → factor a = 1 := by
    intro a ha han
    simp only [factor, dif_pos han]
    have hnotR : (⟨a, han⟩ : Fin n) ∉ lowerHalf U := by
      rw [hmem_R]; rintro ⟨i, him, hix⟩
      dsimp only at hix
      have hlt' : pos[i]'(by omega) < pos[2 * m - 1]'(by omega) :=
        hpos_mono i (2 * m - 1) (by omega) (by omega) (by omega)
      omega
    rw [if_neg hnotR]
    have hRall : (lowerHalf U).filter (· ≤ ⟨a, han⟩) = lowerHalf U := by
      rw [Finset.filter_eq_self]
      intro x hx; rw [hmem_R] at hx; obtain ⟨i, him, hix⟩ := hx
      have hle' : pos[i]'(by omega) ≤ pos[2 * m - 1]'(by omega) :=
        (hpos_le_iff i (2 * m - 1) (by omega) (by omega)).mpr (by omega)
      change x.1 ≤ a; omega
    have hCall : (upperHalf U).filter (· ≤ ⟨a, han⟩) = upperHalf U := by
      rw [Finset.filter_eq_self]
      intro x hx; rw [hmem_C] at hx; obtain ⟨i, ⟨_, hi2m⟩, hix⟩ := hx
      have hle' : pos[i]'(by omega) ≤ pos[2 * m - 1]'(by omega) :=
        (hpos_le_iff i (2 * m - 1) (by omega) (by omega)).mpr (by omega)
      change x.1 ≤ a; omega
    rw [hRall, hCall, card_lowerHalf, card_upperHalf U ⟨m, by omega⟩]
    omega
  have hfactor_mid_lo : ∀ j (hj : j < m) a,
      pos[j]'(by omega) < a → a < pos[j + 1]'(by omega) → factor a = j + 2 := by
    intro j hj a ha1 ha2
    have han : a < n := lt_trans ha2 (hpos_lt _ (List.getElem_mem (by omega)))
    simp only [factor, dif_pos han]
    have hnotR : (⟨a, han⟩ : Fin n) ∉ lowerHalf U := by
      rw [hmem_R]; rintro ⟨i, him, hix⟩
      dsimp only at hix
      rcases le_or_gt i j with hij | hij
      · have := (hpos_le_iff i j (by omega) (by omega)).mpr hij; omega
      · have := (hpos_le_iff (j + 1) i (by omega) (by omega)).mpr (by omega); omega
    rw [if_neg hnotR]
    have hRcard : ((lowerHalf U).filter (· ≤ ⟨a, han⟩)).card = j + 1 := by
      have himg : (((lowerHalf U).filter (· ≤ ⟨a, han⟩)).image Fin.val) =
          (pos.take (j + 1)).toFinset := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨x, ⟨hxR, hxle⟩, rfl⟩
          rw [hmem_R] at hxR; obtain ⟨i, him, hix⟩ := hxR
          have hij : i ≤ j := by
            by_contra hgt; push Not at hgt
            have := (hpos_le_iff (j + 1) i (by omega) (by omega)).mpr (by omega)
            change x.1 ≤ a at hxle; omega
          exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp [hix]⟩
        · intro hv
          obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hv
          have hij : i ≤ j := by simp at hi; omega
          have hval : pos[i]'(by omega) = v := by simpa [List.getElem_take] using hiv
          refine ⟨⟨v, hpos_lt v (hval ▸ List.getElem_mem (by omega))⟩,
            ⟨(hmem_R _).mpr ⟨i, by omega, hval.symm⟩, ?_⟩, rfl⟩
          change v ≤ a
          have := (hpos_le_iff i j (by omega) (by omega)).mpr hij
          omega
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg,
        List.toFinset_card_of_nodup (hpos_nodup.sublist (List.take_sublist _ pos)),
        List.length_take_of_le (by omega)]
    have hC0 : (upperHalf U).filter (· ≤ ⟨a, han⟩) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx; rw [hmem_C] at hx; obtain ⟨i, ⟨him, hi2m⟩, hix⟩ := hx
      have := (hpos_le_iff (j + 1) i (by omega) (by omega)).mpr (by omega)
      change ¬ x.1 ≤ a; omega
    rw [hRcard, hC0, Finset.card_empty]
    omega
  have hfactor_at_R : ∀ j (hj : j < m), factor (pos[j]'(by omega)) = 1 := by
    intro j hj
    have han : pos[j]'(by omega) < n := hpos_lt _ (List.getElem_mem (by omega))
    simp only [factor, dif_pos han]
    rw [if_pos ((hmem_R _).mpr ⟨j, hj, rfl⟩)]
  have hfactor_mid_hi : ∀ j (hj1 : m ≤ j) (hj2 : j < 2 * m - 1) a,
      pos[j]'(by omega) ≤ a → a < pos[j + 1]'(by omega) → factor a = 2 * m - j := by
    intro j hj1 hj2 a ha1 ha2
    have han : a < n := lt_trans ha2 (hpos_lt _ (List.getElem_mem (by omega)))
    simp only [factor, dif_pos han]
    have hnotR : (⟨a, han⟩ : Fin n) ∉ lowerHalf U := by
      rw [hmem_R]; rintro ⟨i, him, hix⟩
      dsimp only at hix
      have := hpos_mono i j (by omega) (by omega) (by omega)
      omega
    rw [if_neg hnotR]
    have hRall : (lowerHalf U).filter (· ≤ ⟨a, han⟩) = lowerHalf U := by
      rw [Finset.filter_eq_self]
      intro x hx; rw [hmem_R] at hx; obtain ⟨i, him, hix⟩ := hx
      have := hpos_mono i j (by omega) (by omega) (by omega)
      change x.1 ≤ a; omega
    have hCcard : ((upperHalf U).filter (· ≤ ⟨a, han⟩)).card = j + 1 - m := by
      have himg : (((upperHalf U).filter (· ≤ ⟨a, han⟩)).image Fin.val) =
          ((pos.drop m).take (j + 1 - m)).toFinset := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨x, ⟨hxC, hxle⟩, rfl⟩
          rw [hmem_C] at hxC; obtain ⟨i, ⟨him, hi2m⟩, hix⟩ := hxC
          have hij : i ≤ j := by
            by_contra hgt; push Not at hgt
            have := (hpos_le_iff (j + 1) i (by omega) (by omega)).mpr (by omega)
            change x.1 ≤ a at hxle; omega
          refine List.mem_iff_getElem.mpr ⟨i - m, by simp; omega, ?_⟩
          simp [List.getElem_take, List.getElem_drop]
          have : m + (i - m) = i := by omega
          simp [this, hix]
        · intro hv
          obtain ⟨t, ht, htv⟩ := List.mem_iff_getElem.mp hv
          have htlt : t < j + 1 - m := by simp at ht; omega
          have hval : pos[m + t]'(by omega) = v := by
            simpa [List.getElem_take, List.getElem_drop] using htv
          refine ⟨⟨v, hpos_lt v (hval ▸ List.getElem_mem (by omega))⟩,
            ⟨(hmem_C _).mpr ⟨m + t, ⟨by omega, by omega⟩, hval.symm⟩, ?_⟩, rfl⟩
          change v ≤ a
          have := (hpos_le_iff (m + t) j (by omega) (by omega)).mpr (by omega)
          omega
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg,
        List.toFinset_card_of_nodup
          ((hpos_nodup.sublist (List.drop_sublist m pos)).sublist (List.take_sublist _ _)),
        List.length_take_of_le (by simp; omega)]
    rw [hRall, card_lowerHalf, hU_card, hCcard]
    omega
  -- Split ∏ a ∈ range n, factor a into [0, pos[0]), [pos[j], pos[j+1]), [pos[2m-1], n)
  have hsplit_end : ∏ a ∈ Finset.range n, factor a =
      ∏ a ∈ Finset.Ico (pos[0]'(by omega)) (pos[2 * m - 1]'(by omega)), factor a := by
    have h0 : pos[0]'(by omega) ≤ pos[2 * m - 1]'(by omega) :=
      (hpos_le_iff 0 (2 * m - 1) (by omega) (by omega)).mpr (Nat.zero_le _)
    have h1 : pos[2 * m - 1]'(by omega) ≤ n := le_of_lt (hpos_lt _ (List.getElem_mem (by omega)))
    rw [← Nat.Ico_zero_eq_range, ← Finset.prod_Ico_consecutive factor (Nat.zero_le _) h1,
      ← Finset.prod_Ico_consecutive factor (Nat.zero_le _) h0]
    have hp1 : ∏ a ∈ Finset.Ico 0 (pos[0]'(by omega)), factor a = 1 :=
      Finset.prod_eq_one fun a ha => hfactor_before a (Finset.mem_Ico.mp ha).2
    have hp2 : ∏ a ∈ Finset.Ico (pos[2 * m - 1]'(by omega)) n, factor a = 1 :=
      Finset.prod_eq_one fun a ha =>
        hfactor_after a (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp ha).2
    rw [hp1, hp2, one_mul, mul_one]
  rw [hsplit_end]
  -- Telescope ∏ Ico pos[0] pos[k] = ∏ j ∈ range k, ∏ Ico pos[j] pos[j+1]
  have htelescope : ∀ k (hk : k < pos.length),
      ∏ a ∈ Finset.Ico (pos[0]'(by omega)) (pos[k]'hk), factor a =
        ∏ j ∈ Finset.range k,
          if h : j + 1 < pos.length then
            ∏ a ∈ Finset.Ico (pos[j]'(by omega)) (pos[j + 1]'h), factor a
          else 1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ, dif_pos hk, ← ih (by omega)]
      exact (Finset.prod_Ico_consecutive factor
        ((hpos_le_iff 0 k (by omega) (by omega)).mpr (Nat.zero_le k))
        (le_of_lt (hpos_mono k (k + 1) (by omega) hk (by omega)))).symm
  rw [htelescope (2 * m - 1) (by omega)]
  -- Each interval [pos[j], pos[j+1]) has length ds[j] + 1
  have hdiff : ∀ j (hj : j < 2 * m - 1),
      pos[j + 1]'(by omega) - pos[j]'(by omega) = ds[j]'(by omega) + 1 := by
    intro j hj
    have hj1 : j + 1 < (buildPos start ds).length := by change j + 1 < pos.length; omega
    have hj0 : j < (buildPos start ds).length := by change j < pos.length; omega
    rw [buildPos_getElem_add start ds (j + 1) hj1,
      buildPos_getElem_add start ds j hj0]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some, List.sum_append, List.sum_singleton]
    omega
  -- Split range (2*m - 1) into range (m - 1), {m - 1}, and m .. 2*m - 2
  have h2m_split : 2 * m - 1 = (m - 1) + 1 + (m - 1) := by omega
  -- Evaluate for j < m
  have hprod_lo : ∀ j (hj : j < m),
      ∏ a ∈ Finset.Ico (pos[j]'(by omega)) (pos[j + 1]'(by omega)), factor a =
        (j + 2) ^ (ds[j]'(by omega)) := by
    intro j hj
    have hltj : pos[j]'(by omega) < pos[j + 1]'(by omega) :=
      hpos_mono j (j + 1) (by omega) (by omega) (by omega)
    rw [← Finset.mul_prod_erase _ factor (Finset.left_mem_Ico.mpr hltj),
      hfactor_at_R j hj, one_mul]
    have hsdiff : (Finset.Ico (pos[j]'(by omega)) (pos[j + 1]'(by omega))).erase
        (pos[j]'(by omega)) =
        Finset.Ico (pos[j]'(by omega) + 1) (pos[j + 1]'(by omega)) := by
      ext a; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
    rw [hsdiff]
    have heq : ∀ a ∈ Finset.Ico (pos[j]'(by omega) + 1) (pos[j + 1]'(by omega)),
        factor a = j + 2 := fun a ha =>
      hfactor_mid_lo j hj a (by have := (Finset.mem_Ico.mp ha).1; omega) (Finset.mem_Ico.mp ha).2
    rw [Finset.prod_congr rfl heq, Finset.prod_const, Nat.card_Ico]
    have hd := hdiff j (by omega)
    congr 1; omega
  have hprod_hi : ∀ j (hj1 : m ≤ j) (hj2 : j < 2 * m - 1),
      ∏ a ∈ Finset.Ico (pos[j]'(by omega)) (pos[j + 1]'(by omega)), factor a =
        (2 * m - j) ^ (ds[j]'(by omega) + 1) := by
    intro j hj1 hj2
    have heq : ∀ a ∈ Finset.Ico (pos[j]'(by omega)) (pos[j + 1]'(by omega)),
        factor a = 2 * m - j := fun a ha =>
      hfactor_mid_hi j hj1 hj2 a (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp ha).2
    rw [Finset.prod_congr rfl heq, Finset.prod_const, Nat.card_Ico, hdiff j hj2]
  -- Split the outer product over range (2 * m - 1)
  have houter :
      ∏ j ∈ Finset.range (2 * m - 1),
          (if h : j + 1 < pos.length then
            ∏ a ∈ Finset.Ico (pos[j]'(by omega)) (pos[j + 1]'h), factor a
          else 1) =
        evalTriple l mid r := by
    rw [show 2 * m - 1 = m + (m - 1) by omega, Finset.prod_range_add]
    have hfirst : ∏ j ∈ Finset.range m,
        (if h : j + 1 < pos.length then
          ∏ a ∈ Finset.Ico (pos[j]'(by omega)) (pos[j + 1]'h), factor a
        else 1) =
        (l.length + 2) ^ mid * ∏ j ∈ Finset.range l.length, (j + 2) ^ (l[j]?.getD 0) := by
      have hm_eq : m = l.length + 1 := rfl
      rw [hm_eq, Finset.prod_range_succ, mul_comm]
      congr 1
      · rw [dif_pos (by omega), hprod_lo l.length (by omega)]
        have hds_mid : ds[l.length]'(by omega) = mid := by
          simp [ds]
        rw [hds_mid]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hjlt : j < l.length := Finset.mem_range.mp hj
        rw [dif_pos (by omega), hprod_lo j (by omega)]
        have hds_j : ds[j]'(by omega) = l[j]?.getD 0 := by
          have : ds[j]? = some (ds[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
          have h1 : ds[j]? = l[j]? := by
            simp only [ds, List.append_assoc]
            exact List.getElem?_append_left hjlt
          rw [← h1, this]; rfl
        rw [hds_j]
    have hsecond : ∏ t ∈ Finset.range (m - 1),
        (if h : m + t + 1 < pos.length then
          ∏ a ∈ Finset.Ico (pos[m + t]'(by omega)) (pos[m + t + 1]'h), factor a
        else 1) =
        ∏ j ∈ Finset.range l.length, (j + 2) ^ (r[l.length - 1 - j]?.getD 0 + 1) := by
      have hm1 : m - 1 = l.length := by omega
      rw [hm1]
      rw [← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjlt : j < l.length := Finset.mem_range.mp hj
      rw [dif_pos (by omega), hprod_hi (m + (l.length - 1 - j)) (by omega) (by omega)]
      have hbase : 2 * m - (m + (l.length - 1 - j)) = j + 2 := by omega
      have hds_r : ds[m + (l.length - 1 - j)]'(by omega) = r[l.length - 1 - j]?.getD 0 := by
        have h1 : ds[m + (l.length - 1 - j)]? = some (ds[m + (l.length - 1 - j)]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        have h2 : ds[m + (l.length - 1 - j)]? = r[l.length - 1 - j]? := by
          simp only [ds]
          rw [List.getElem?_append_right (by simp; omega)]
          simp [m]
        rw [← h2, h1]; rfl
      rw [hbase, hds_r]
    rw [hfirst, hsecond, evalTriple, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, add_assoc]
  exact houter

private lemma sum_countU_eq_sum_eval (n : ℕ) (hn : 0 < n) :
    (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => Even U.card), countU U) =
      ∑ k ∈ Finset.range (2 ^ (n - 1)), eval (gapsRev k) := by
  classical
  -- Map k ∈ range (2 ^ (n - 1)) to U ∈ evenSubsets n
  let toU : ∀ k ∈ Finset.range (2 ^ (n - 1)), Finset (Fin n) := fun k hk =>
    match h : gapsRev k with
    | [] => ∅
    | g :: t =>
      have hklt : k < 2 ^ (n - 1) := Finset.mem_range.mp hk
      have hsum : (g :: t).sum + (g :: t).length ≤ n - 1 := by
        rw [← ofGapsRev_lt_two_pow, ← h, ofGapsRev_gapsRev]; exact hklt
      have hst_sum := splitTail_sum t
      have hst_len := (splitTail_length t).1
      setOfTriple n (splitTail t).1 g (splitTail t).2.1 (splitTail t).2.2
        (by simp at hsum; omega) hst_len
  -- Inverse map: U (even cardinality) ↦ k ∈ range (2 ^ (n - 1))
  let ofU : Finset (Fin n) → ℕ := fun U =>
    if hU : U = ∅ then 0
    else
      let pos := (U.image Fin.val).sort (· ≤ ·)
      let m := pos.length / 2
      let ds := diffsOfList pos
      let l := ds.take (m - 1)
      let mid := ds[m - 1]?.getD 0
      let r := ds.drop m
      let last := n - 1 - pos[pos.length - 1]?.getD 0
      ofGapsRev (mid :: joinTail l r last)
  symm
  refine Finset.sum_bij toU ?_ ?_ ?_ ?_
  · -- Maps into even-cardinality subsets
    intro k hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [toU]
    split
    · exact ⟨0, by simp⟩
    · next g t h =>
      have hlen := (splitTail_length t).1
      have hle : (splitTail t).1.sum + g + (splitTail t).2.1.sum + (splitTail t).2.2 +
          2 * ((splitTail t).1.length + 1) ≤ n := by
        have hsum : (g :: t).sum + (g :: t).length ≤ n - 1 := by
          rw [← ofGapsRev_lt_two_pow, ← h, ofGapsRev_gapsRev]
          exact Finset.mem_range.mp hk
        have hst_sum := splitTail_sum t
        simp at hsum; omega
      have hU_card : (setOfTriple n (splitTail t).1 g (splitTail t).2.1 (splitTail t).2.2 hle hlen).card =
          2 * ((splitTail t).1.length + 1) := by
        set ds := (splitTail t).1 ++ [g] ++ (splitTail t).2.1
        set start := n - (ds.sum + ds.length + 1 + (splitTail t).2.2)
        have hpw := buildPos_pairwise_lt start ds
        have hnd : (buildPos start ds).Nodup := hpw.imp ne_of_lt
        have himg : (setOfTriple n (splitTail t).1 g (splitTail t).2.1 (splitTail t).2.2 hle hlen).image Fin.val =
            (buildPos start ds).toFinset := by
          ext a
          simp only [setOfTriple, Finset.mem_image, List.mem_toFinset, List.mem_pmap]
          constructor
          · rintro ⟨x, ⟨b, hb, hbx⟩, rfl⟩
            have : x.1 = b := by rw [← hbx]
            rw [this]; exact hb
          · intro ha
            have han : a < n := by
              have hmem := (buildPos_mem_le start ds a ha).2
              have hds_sum : ds.sum = (splitTail t).1.sum + g + (splitTail t).2.1.sum := by
                simp [ds]; omega
              have hds_len : ds.length = 2 * (splitTail t).1.length + 1 := by
                simp [ds]; omega
              omega
            exact ⟨⟨a, han⟩, ⟨a, ha, rfl⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg,
          List.toFinset_card_of_nodup hnd, buildPos_length]
        simp [ds]; omega
      rw [hU_card]
      exact ⟨(splitTail t).1.length + 1, by omega⟩
  · -- Injectivity: recover k via ofU (toU k hk) = k
    intro k₁ hk₁ k₂ hk₂ hEq
    have hleft : ∀ k (hk : k ∈ Finset.range (2 ^ (n - 1))), ofU (toU k hk) = k := by
      intro k hk
      simp only [toU]
      split
      · next h =>
        simp only [ofU, dif_pos rfl]
        have := ofGapsRev_gapsRev k
        rw [h, ofGapsRev] at this; exact this
      · next g t h =>
        have hlen := (splitTail_length t).1
        set ds := (splitTail t).1 ++ [g] ++ (splitTail t).2.1
        set start := n - (ds.sum + ds.length + 1 + (splitTail t).2.2)
        set U := setOfTriple n (splitTail t).1 g (splitTail t).2.1 (splitTail t).2.2 _ hlen
        have hpw := buildPos_pairwise_lt start ds
        have hnd : (buildPos start ds).Nodup := hpw.imp ne_of_lt
        have hpos_eq : (U.image Fin.val).sort (· ≤ ·) = buildPos start ds := by
          have himg : U.image Fin.val = (buildPos start ds).toFinset := by
            ext a
            simp only [U, setOfTriple, Finset.mem_image, List.mem_toFinset, List.mem_pmap]
            constructor
            · rintro ⟨x, ⟨b, hb, hbx⟩, rfl⟩
              have : x.1 = b := by rw [← hbx]
              rw [this]; exact hb
            · intro ha
              have han : a < n := by
                have hmem := (buildPos_mem_le start ds a ha).2
                have hds_sum : ds.sum = (splitTail t).1.sum + g + (splitTail t).2.1.sum := by
                  simp [ds]; omega
                have hds_len : ds.length = 2 * (splitTail t).1.length + 1 := by
                  simp [ds]; omega
                have hsum : (g :: t).sum + (g :: t).length ≤ n - 1 := by
                  rw [← ofGapsRev_lt_two_pow, ← h, ofGapsRev_gapsRev]
                  exact Finset.mem_range.mp hk
                have hst_sum := splitTail_sum t
                simp at hsum; omega
              exact ⟨⟨a, han⟩, ⟨a, ha, rfl⟩, rfl⟩
          have hperm : ((U.image Fin.val).sort (· ≤ ·)).Perm (buildPos start ds) := by
            rw [himg]
            exact (Finset.sort_perm_toList _ _).trans (List.toFinset_toList hnd)
          exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
            (Finset.pairwise_sort _ _) (hpw.imp le_of_lt)
        have hUne : U ≠ ∅ := by
          intro hU0
          have : (U.image Fin.val).sort (· ≤ ·) = [] := by simp [hU0]
          rw [hpos_eq] at this
          have := congrArg List.length this
          rw [buildPos_length] at this; simp at this
        simp only [ofU, dif_neg hUne, hpos_eq, diffsOfList_buildPos]
        have hds_len : ds.length = 2 * (splitTail t).1.length + 1 := by simp [ds]; omega
        have hm_eq : (buildPos start ds).length / 2 = (splitTail t).1.length + 1 := by
          rw [buildPos_length, hds_len]; omega
        have hl_eq : ds.take ((buildPos start ds).length / 2 - 1) = (splitTail t).1 := by
          rw [hm_eq]; simp [ds]
        have hmid_eq : ds[(buildPos start ds).length / 2 - 1]?.getD 0 = g := by
          rw [hm_eq]; simp [ds]
        have hr_eq : ds.drop ((buildPos start ds).length / 2) = (splitTail t).2.1 := by
          rw [hm_eq]; simp [ds]
        have hlast_eq : n - 1 - (buildPos start ds)[(buildPos start ds).length - 1]?.getD 0 =
            (splitTail t).2.2 := by
          have hidx : (buildPos start ds).length - 1 = ds.length := by
            rw [buildPos_length]; omega
          rw [hidx, List.getElem?_eq_getElem (by rw [buildPos_length]; omega), Option.getD_some,
            buildPos_last]
          have hds_sum : ds.sum = (splitTail t).1.sum + g + (splitTail t).2.1.sum := by
            simp [ds]; omega
          have hsum : (g :: t).sum + (g :: t).length ≤ n - 1 := by
            rw [← ofGapsRev_lt_two_pow, ← h, ofGapsRev_gapsRev]
            exact Finset.mem_range.mp hk
          have hst_sum := splitTail_sum t
          simp at hsum; omega
        rw [hl_eq, hmid_eq, hr_eq, hlast_eq, joinTail_splitTail, ← h, ofGapsRev_gapsRev]
    rw [← hleft k₁ hk₁, ← hleft k₂ hk₂, hEq]
  · -- Surjectivity: every even-cardinality U is toU (ofU U)
    intro U hU
    have hUeven : Even U.card := (Finset.mem_filter.mp hU).2
    by_cases hU0 : U = ∅
    · refine ⟨0, Finset.mem_range.mpr (by positivity), ?_⟩
      simp only [toU]
      split
      · exact hU0.symm
      · next h => rw [gapsRev_zero] at h; simp at h
    · set pos := (U.image Fin.val).sort (· ≤ ·)
      have hpos_len : pos.length = U.card := by
        rw [Finset.length_sort, Finset.card_image_of_injective U Fin.val_injective]
      obtain ⟨m, hm⟩ := hUeven
      have hm_pos : 0 < m := by
        have : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU0)
        omega
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hpos_len2 : pos.length = 2 * (m' + 1) := by omega
      have hpos_pw : pos.Pairwise (· < ·) :=
        ((Finset.pairwise_sort (U.image Fin.val) (· ≤ ·)).and
          (Finset.sort_nodup (U.image Fin.val) (· ≤ ·))).imp
          fun h => lt_of_le_of_ne h.1 h.2
      have hpos_ne : pos ≠ [] := by
        intro hnil; rw [hnil] at hpos_len2; simp at hpos_len2
      set ds := diffsOfList pos
      have hbuild : buildPos (pos.head hpos_ne) ds = pos := buildPos_diffsOfList pos hpos_pw hpos_ne
      have hds_len : ds.length = 2 * m' + 1 := by
        have := congrArg List.length hbuild
        rw [buildPos_length, hpos_len2] at this; omega
      set l := ds.take m'
      set mid := ds[m']'(by omega)
      set r := ds.drop (m' + 1)
      have hl_len : l.length = m' := by simp [l]; omega
      have hr_len : r.length = m' := by simp [r]; omega
      have hds_eq : l ++ [mid] ++ r = ds := by
        have h1 : ds.take m' ++ [ds[m']'(by omega)] = ds.take (m' + 1) := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          simp
        rw [h1, List.take_append_drop]
      have hlast_mem : pos[2 * m' + 1]'(by omega) ∈ pos := List.getElem_mem (by omega)
      have hlast_lt : pos[2 * m' + 1]'(by omega) < n := by
        rw [Finset.mem_sort] at hlast_mem
        rcases Finset.mem_image.mp hlast_mem with ⟨x, _, hx⟩
        rw [← hx]; exact x.2
      set last := n - 1 - pos[2 * m' + 1]'(by omega)
      have hlast_val : pos[2 * m' + 1]'(by omega) = pos.head hpos_ne + ds.sum + ds.length := by
        have := buildPos_last (pos.head hpos_ne) ds
        simp only [hbuild] at this
        simpa [hds_len] using this
      have hds_sum : ds.sum = l.sum + mid + r.sum := by
        rw [← hds_eq]; simp; omega
      have hle_n : l.sum + mid + r.sum + last + 2 * (l.length + 1) ≤ n := by
        omega
      set t := joinTail l r last
      set k := ofGapsRev (mid :: t)
      have hst : splitTail t = (l, r, last) := splitTail_joinTail l r last (by omega)
      have hk_in : k ∈ Finset.range (2 ^ (n - 1)) := by
        rw [Finset.mem_range, ofGapsRev_lt_two_pow]
        have hst_sum := splitTail_sum t
        rw [hst] at hst_sum
        dsimp only at hst_sum
        simp only [List.sum_cons, List.length_cons]
        omega
      refine ⟨k, hk_in, ?_⟩
      have hgk : gapsRev k = mid :: t := gapsRev_ofGapsRev _
      simp only [toU]
      split
      · next h => rw [hgk] at h; simp at h
      · next g' t' h =>
        rw [hgk] at h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        -- Show setOfTriple equals U
        have hstart : n - ((l ++ [mid] ++ r).sum + (l ++ [mid] ++ r).length + 1 + last) =
            pos.head hpos_ne := by
          rw [hds_eq]; omega
        have hset_eq : setOfTriple n (splitTail t).1 mid (splitTail t).2.1 (splitTail t).2.2
            (by rw [hst]; exact hle_n) (splitTail_length t).1 =
            setOfTriple n l mid r last hle_n (by omega) := by
          have h1 : (splitTail t).1 = l := by rw [hst]
          have h2 : (splitTail t).2.1 = r := by rw [hst]
          have h3 : (splitTail t).2.2 = last := by rw [hst]
          ext x
          simp only [setOfTriple, h1, h2, h3]
        rw [hset_eq]
        ext x
        simp only [setOfTriple, List.mem_toFinset, List.mem_pmap]
        have hpos_sub : buildPos (n - ((l ++ [mid] ++ r).sum + (l ++ [mid] ++ r).length + 1 + last))
            (l ++ [mid] ++ r) = pos := by
          rw [hstart, hds_eq, hbuild]
        constructor
        · rintro ⟨a, ha, hax⟩
          rw [hpos_sub, Finset.mem_sort] at ha
          rcases Finset.mem_image.mp ha with ⟨y, hyU, hya⟩
          have hxy : y = x := Fin.ext (by rw [hya, ← hax])
          exact hxy ▸ hyU
        · intro hxU
          refine ⟨x.1, ?_, rfl⟩
          rw [hpos_sub, Finset.mem_sort]
          exact Finset.mem_image.mpr ⟨x, hxU, rfl⟩
  · -- Value preservation: eval (gapsRev k) = countU (toU k hk)
    intro k hk
    simp only [toU]
    split
    · next h =>
      conv_lhs => rw [h]
      rw [eval, countU]
      simp [lowerHalf, upperHalf]
    · next g t h =>
      conv_lhs => rw [h]
      rw [eval_eq_evalTriple, countU_setOfTriple]

end OMA.P_oeis_a290615

theorem OMA.solution : type_of% @OMA.S_oeis_a290615.main := by
  intro b hb0 hb1 hb_odd hb_even
  refine ⟨fun n hn => ?_, OMA.P_oeis_a290615.claim_two b hb0 hb1 hb_odd hb_even⟩
  rw [OMA.P_oeis_a290615.a_eq_sum_countU n, OMA.P_oeis_a290615.sum_countU_eq_sum_eval n hn]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (OMA.P_oeis_a290615.b_eq_eval_gapsRev b hb0 hb1 hb_odd hb_even k).symm
