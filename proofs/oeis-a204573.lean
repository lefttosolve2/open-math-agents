import OMAStatements.S_oeis_a204573
import Mathlib

-- Problem: Barker's base-six square-truncation conjecture (OEIS A204573)
-- Upstream: formal-conjectures statements/oeis-a204573.lean:0 (declaration OMA.S_oeis_a204573.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the site lists this as an open OEIS conjecture (Colin Barker, 2014:
-- generating function and linear recurrence of A204573). The argument below is elementary
-- Pell-equation theory; this file is a Lean formalization and is not claimed as a first proof.
--
-- Proof idea. x^2 / 6 = y^2 (floor division) means 6 y^2 <= x^2 <= 6 y^2 + 5. The map
-- (x, y) -> (5x + 12y, 2x + 5y) preserves x^2 - 6 y^2, and by descent with its inverse
-- (x, y) -> (5x - 12y, 5y - 2x) every solution with y >= 5 comes from a smaller one. Hence the
-- solutions, in increasing order of x, are G 0 = (0,0), G 1 = (1,0), G 2 = (2,0), G 3 = (3,1) and
-- G (m + 3) = T (G m) for m >= 1; so Nat.nth of the predicate is the first coordinate of G and
-- a (n + 1) = y_n ^ 2. Since T^2 = 10 T - 1, the roots satisfy y_(m+6) + y_m = 10 y_(m+3), which
-- gives y_(m+9)^2 = 99 y_(m+6)^2 - 99 y_(m+3)^2 + y_m^2. The generating function identity is the
-- same recurrence together with the first eleven values.

namespace A204573

/-- The numbers `x` with `x ^ 2 / 6` a square, in increasing order, each with the root `y`
of `x ^ 2 / 6 = y ^ 2`. -/
def G : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (2, 0)
  | 3 => (3, 1)
  | (m + 4) => (5 * (G (m + 1)).1 + 12 * (G (m + 1)).2, 2 * (G (m + 1)).1 + 5 * (G (m + 1)).2)

lemma G_step (m : ℕ) (hm : 1 ≤ m) :
    G (m + 3) = (5 * (G m).1 + 12 * (G m).2, 2 * (G m).1 + 5 * (G m).2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show k + 1 + 3 = k + 4 from rfl, G]

lemma G_inv (m : ℕ) : 6 * (G m).2 ^ 2 ≤ (G m).1 ^ 2 ∧ (G m).1 ^ 2 ≤ 6 * (G m).2 ^ 2 + 5 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m ≤ 3
    · interval_cases m <;> simp [G]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 3 := ⟨m - 4, by omega⟩
      have h := ih (k + 1) (by omega)
      rw [G_step (k + 1) (by omega)]
      obtain ⟨x, y, hxy⟩ : ∃ x y, G (k + 1) = (x, y) := ⟨_, _, rfl⟩
      rw [hxy] at h ⊢
      simp only at h ⊢
      have e : (5 * x + 12 * y) ^ 2 + 6 * y ^ 2 = 6 * (2 * x + 5 * y) ^ 2 + x ^ 2 := by ring
      constructor <;> omega

lemma G_mono (m : ℕ) : (G m).1 < (G (m + 1)).1 ∧ (G m).2 ≤ (G (m + 1)).2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m ≤ 3
    · interval_cases m <;> simp [G]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 3 := ⟨m - 4, by omega⟩
      have h := ih (k + 1) (by omega)
      have e2 : G (k + 1 + 3 + 1) = (5 * (G (k + 2)).1 + 12 * (G (k + 2)).2,
          2 * (G (k + 2)).1 + 5 * (G (k + 2)).2) := G_step (k + 2) (by omega)
      rw [e2, G_step (k + 1) (by omega)]
      have h' : (G (k + 1)).1 < (G (k + 2)).1 ∧ (G (k + 1)).2 ≤ (G (k + 2)).2 := h
      simp only
      constructor <;> omega

lemma complete : ∀ (y x : ℕ), 6 * y ^ 2 ≤ x ^ 2 → x ^ 2 ≤ 6 * y ^ 2 + 5 → ∃ m, G m = (x, y) := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x h1 h2
    by_cases hy : y ≤ 4
    · have hx : x ≤ 10 := by nlinarith
      interval_cases y <;> interval_cases x <;>
        first
          | omega
          | exact ⟨0, rfl⟩
          | exact ⟨1, rfl⟩
          | exact ⟨2, rfl⟩
          | exact ⟨3, rfl⟩
          | exact ⟨4, rfl⟩
          | exact ⟨5, rfl⟩
    · have hy5 : 5 ≤ y := by omega
      have hyy : 25 ≤ y * y := Nat.mul_le_mul hy5 hy5
      have hxy : 2 * y < x := by
        by_contra hc
        have hc' : x ≤ 2 * y := by omega
        have := Nat.mul_le_mul hc' hc'
        nlinarith
      have h5 : 12 * y ≤ 5 * x := by
        by_contra hc
        have hc' : 5 * x ≤ 12 * y := by omega
        have := Nat.mul_le_mul hc' hc'
        nlinarith
      have h6 : 2 * x ≤ 5 * y := by
        by_contra hc
        have hc' : 5 * y + 1 ≤ 2 * x := by omega
        have := Nat.mul_le_mul hc' hc'
        nlinarith
      obtain ⟨x', hx'⟩ : ∃ x', x' + 12 * y = 5 * x := ⟨5 * x - 12 * y, by omega⟩
      obtain ⟨y', hy'⟩ : ∃ y', y' + 2 * x = 5 * y := ⟨5 * y - 2 * x, by omega⟩
      have hlt : y' < y := by omega
      have ex : (x' : ℤ) = 5 * x - 12 * y := by
        have : (x' : ℤ) + 12 * y = 5 * x := by exact_mod_cast hx'
        linarith
      have ey : (y' : ℤ) = 5 * y - 2 * x := by
        have : (y' : ℤ) + 2 * x = 5 * y := by exact_mod_cast hy'
        linarith
      have key : (x' : ℤ) ^ 2 + 6 * (y : ℤ) ^ 2 = 6 * (y' : ℤ) ^ 2 + (x : ℤ) ^ 2 := by
        rw [ex, ey]
        ring
      have h1z : 6 * (y : ℤ) ^ 2 ≤ (x : ℤ) ^ 2 := by exact_mod_cast h1
      have h2z : (x : ℤ) ^ 2 ≤ 6 * (y : ℤ) ^ 2 + 5 := by exact_mod_cast h2
      have i1 : 6 * y' ^ 2 ≤ x' ^ 2 := by
        have : 6 * (y' : ℤ) ^ 2 ≤ (x' : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      have i2 : x' ^ 2 ≤ 6 * y' ^ 2 + 5 := by
        have : (x' : ℤ) ^ 2 ≤ 6 * (y' : ℤ) ^ 2 + 5 := by linarith
        exact_mod_cast this
      obtain ⟨m, hm⟩ := ih y' hlt x' i1 i2
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        have h3 : ((0 : ℕ), (0 : ℕ)) = (x', y') := hm
        have h4 : x' = 0 := (congrArg Prod.fst h3).symm
        have h5' : y' = 0 := (congrArg Prod.snd h3).symm
        omega
      refine ⟨m + 3, ?_⟩
      rw [G_step m hm1, hm]
      simp only
      refine Prod.ext ?_ ?_
      · simp only
        omega
      · simp only
        omega

lemma P_iff (x : ℕ) : IsSquare (x ^ 2 / 6) ↔ ∃ m, (G m).1 = x := by
  constructor
  · rintro ⟨y, hy⟩
    have h1 : 6 * y ^ 2 ≤ x ^ 2 := by
      rw [sq y]
      omega
    have h2 : x ^ 2 ≤ 6 * y ^ 2 + 5 := by
      rw [sq y]
      omega
    obtain ⟨m, hm⟩ := complete y x h1 h2
    exact ⟨m, by rw [hm]⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨h1, h2⟩ := G_inv m
    refine ⟨(G m).2, ?_⟩
    rw [← sq]
    omega

lemma g_strictMono : StrictMono (fun m => (G m).1) :=
  strictMono_nat_of_lt_succ (fun m => (G_mono m).1)

lemma nth_eq : Nat.nth (fun x => IsSquare (x ^ 2 / 6)) = fun m => (G m).1 := by
  have hrange : Set.range (fun m => (G m).1) = {x | IsSquare (x ^ 2 / 6)} := by
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      exact (P_iff _).mpr ⟨m, rfl⟩
    · intro hx
      obtain ⟨m, hm⟩ := (P_iff x).mp hx
      exact ⟨m, hm⟩
  have hinf : {x | IsSquare (x ^ 2 / 6)}.Infinite := by
    rw [← hrange]
    exact Set.infinite_range_of_injective g_strictMono.injective
  exact ((Nat.nth_strictMono hinf).range_inj g_strictMono).mp
    (by rw [Nat.range_nth_of_infinite hinf, hrange])

lemma a_succ (n : ℕ) : OMA.S_oeis_a204573.a (n + 1) = (G n).2 ^ 2 := by
  unfold OMA.S_oeis_a204573.a
  rw [if_neg (by omega), nth_eq]
  simp only [Nat.add_sub_cancel]
  obtain ⟨h1, h2⟩ := G_inv n
  omega

lemma a_zero : OMA.S_oeis_a204573.a 0 = 0 := by
  simp [OMA.S_oeis_a204573.a]

lemma G_step2 (m : ℕ) (hm : 1 ≤ m) : (G (m + 6)).2 + (G m).2 = 10 * (G (m + 3)).2 := by
  have e2 : G (m + 6) = (5 * (G (m + 3)).1 + 12 * (G (m + 3)).2,
      2 * (G (m + 3)).1 + 5 * (G (m + 3)).2) := G_step (m + 3) (by omega)
  rw [e2, G_step m hm]
  simp only
  omega

lemma s_rec (m : ℕ) (hm : 1 ≤ m) :
    ((G (m + 9)).2 : ℤ) ^ 2 = 99 * ((G (m + 6)).2 : ℤ) ^ 2 - 99 * ((G (m + 3)).2 : ℤ) ^ 2
      + ((G m).2 : ℤ) ^ 2 := by
  have h1 := G_step2 m hm
  have h2 : (G (m + 9)).2 + (G (m + 3)).2 = 10 * (G (m + 6)).2 := G_step2 (m + 3) (by omega)
  have h1' : ((G (m + 6)).2 : ℤ) + (G m).2 = 10 * (G (m + 3)).2 := by exact_mod_cast h1
  have h2' : ((G (m + 9)).2 : ℤ) + (G (m + 3)).2 = 10 * (G (m + 6)).2 := by exact_mod_cast h2
  linear_combination (((G (m + 9)).2 : ℤ) + 10 * (G (m + 6)).2 - (G (m + 3)).2) * h2'
    + (((G (m + 6)).2 : ℤ) - 10 * (G (m + 3)).2 - (G m).2) * h1'

lemma a_rec (k : ℕ) : (OMA.S_oeis_a204573.a (k + 11) : ℤ) = 99 * OMA.S_oeis_a204573.a (k + 8)
    - 99 * OMA.S_oeis_a204573.a (k + 5) + OMA.S_oeis_a204573.a (k + 2) := by
  rw [show k + 11 = k + 10 + 1 from rfl, show k + 8 = k + 7 + 1 from rfl,
    show k + 5 = k + 4 + 1 from rfl, show k + 2 = k + 1 + 1 from rfl,
    a_succ, a_succ, a_succ, a_succ]
  have h : ((G (k + 10)).2 : ℤ) ^ 2 = 99 * ((G (k + 7)).2 : ℤ) ^ 2
      - 99 * ((G (k + 4)).2 : ℤ) ^ 2 + ((G (k + 1)).2 : ℤ) ^ 2 := s_rec (k + 1) (by omega)
  push_cast
  exact h

lemma vals : OMA.S_oeis_a204573.a 1 = 0 ∧ OMA.S_oeis_a204573.a 2 = 0 ∧
    OMA.S_oeis_a204573.a 3 = 0 ∧ OMA.S_oeis_a204573.a 4 = 1 ∧ OMA.S_oeis_a204573.a 5 = 4 ∧
    OMA.S_oeis_a204573.a 6 = 16 ∧ OMA.S_oeis_a204573.a 7 = 121 ∧ OMA.S_oeis_a204573.a 8 = 400 ∧
    OMA.S_oeis_a204573.a 9 = 1600 ∧ OMA.S_oeis_a204573.a 10 = 11881 := by
  refine ⟨a_succ 0, a_succ 1, a_succ 2, a_succ 3, a_succ 4, a_succ 5, a_succ 6, a_succ 7,
    a_succ 8, a_succ 9⟩

end A204573

theorem OMA.solution : type_of% @OMA.S_oeis_a204573.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have e1 : k + 11 - 3 = k + 8 := by omega
    have e2 : k + 11 - 6 = k + 5 := by omega
    have e3 : k + 11 - 9 = k + 2 := by omega
    rw [e1, e2, e3]
    exact A204573.a_rec k
  · have hL : ((1 - 99 * PowerSeries.X ^ 3 + 99 * PowerSeries.X ^ 6 - PowerSeries.X ^ 9)
        * PowerSeries.mk (fun n => (OMA.S_oeis_a204573.a n : ℤ)) : PowerSeries ℤ)
        = PowerSeries.mk (fun n => (OMA.S_oeis_a204573.a n : ℤ))
          - PowerSeries.C 99 * (PowerSeries.X ^ 3 * PowerSeries.mk (fun n => (OMA.S_oeis_a204573.a n : ℤ)))
          + PowerSeries.C 99 * (PowerSeries.X ^ 6 * PowerSeries.mk (fun n => (OMA.S_oeis_a204573.a n : ℤ)))
          - PowerSeries.X ^ 9 * PowerSeries.mk (fun n => (OMA.S_oeis_a204573.a n : ℤ)) := by
      simp only [map_ofNat]
      ring
    have hR : (PowerSeries.X ^ 4 * (PowerSeries.X ^ 6 + 16 * PowerSeries.X ^ 5 + 4 * PowerSeries.X ^ 4
        + 22 * PowerSeries.X ^ 3 + 16 * PowerSeries.X ^ 2 + 4 * PowerSeries.X + 1) : PowerSeries ℤ)
        = PowerSeries.X ^ 10 + PowerSeries.C 16 * PowerSeries.X ^ 9 + PowerSeries.C 4 * PowerSeries.X ^ 8
          + PowerSeries.C 22 * PowerSeries.X ^ 7 + PowerSeries.C 16 * PowerSeries.X ^ 6
          + PowerSeries.C 4 * PowerSeries.X ^ 5 + PowerSeries.X ^ 4 := by
      simp only [map_ofNat]
      ring
    rw [hL, hR]
    obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := A204573.vals
    have v0 := A204573.a_zero
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    by_cases hn : n < 11
    · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
      have h := A204573.a_rec k
      have e1 : k + 11 - 3 = k + 8 := by omega
      have e2 : k + 11 - 6 = k + 5 := by omega
      have e3 : k + 11 - 9 = k + 2 := by omega
      simp only [e1, e2, e3]
      simp
      linarith
