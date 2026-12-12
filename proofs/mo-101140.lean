-- Shorter encoding proof, retaining the counting construction and analytic argument of @MMexicann (PR #41799).
import OMAStatements.S_mo_101140
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Floor.Semiring

open Finset Filter OMA.S_mo_101140
open scoped BigOperators

private def rowSet {n : ℕ} (row : Fin n → Bool) : Finset (Fin (n + 2)) :=
  univ.filter fun j => Fin.addCases row (fun a : Fin 2 => a == 0) j = true

private def family {n : ℕ} (bits : Fin (n + 2) → Fin n → Bool) :
    Fin ((n + 2) + (n + 2)) → Finset (Fin (n + 2)) :=
  Fin.addCases (fun i => rowSet (bits i)) (fun i => (rowSet (bits i))ᶜ)

private theorem family_regular {n : ℕ} (bits : Fin (n + 2) → Fin n → Bool) :
    IsRegular (family bits) := by
  classical
  refine ⟨fun i => Fin.addCases (m := n + 2) (n := n + 2)
    (fun u => ⟨Fin.natAdd n 0, by simp [family, rowSet]⟩)
    (fun u => ⟨Fin.natAdd n (1 : Fin 2), by simp only [family, Fin.addCases_right, mem_compl, rowSet, mem_filter, mem_univ, true_and]; decide⟩) i, fun x => ?_⟩
  rw [card_filter, Fin.sum_univ_add]
  simp only [family, Fin.addCases_left, Fin.addCases_right, mem_compl, ← sum_add_distrib]
  trans ∑ _ : Fin (n + 2), (1 : ℕ)
  · refine sum_congr rfl fun i _ => ?_
    by_cases h : x ∈ rowSet (bits i) <;> simp [h]
  · simp

private abbrev Code (n L B : ℕ) :=
  (Fin L → Fin (n + 2)) × (Fin (n + 2) → Fin B → Fin (L + 1) × Fin (L + 1))

private def CodeMem {n L B : ℕ} (c : Code n L B) (i x : Fin (n + 2)) : Prop :=
  ∃ u : Fin B, ∃ j : Fin L, (c.2 i u).1.1 ≤ j.1 ∧ j.1 < (c.2 i u).2.1 ∧ c.1 j = x

private theorem encoding_bound {n L B : ℕ}
    (h : ∀ bits : Fin (n + 2) → Fin n → Bool,
      ∃ (l b : ℕ) (word : Fin l → Fin (n + 2)), l ≤ L ∧ b ≤ B ∧
        ∀ i, UsesBlocks word (family bits i) b) :
    2 ^ (n * (n + 2)) ≤ (n + 2) ^ L * (L + 1) ^ (2 * B * (n + 2)) := by
  classical
  have hcode : ∀ bits : Fin (n + 2) → Fin n → Bool, ∃ c : Code n L B,
      ∀ i (j : Fin n), CodeMem c i (Fin.castAdd 2 j) ↔ bits i j = true := by
    intro bits
    obtain ⟨l, b, word, hl, hb, hrep⟩ := h bits
    choose ends hends using fun i : Fin (n + 2) => hrep (Fin.castAdd (n + 2) i)
    refine ⟨(fun k => if hk : k.1 < l then word ⟨k.1, hk⟩ else 0,
      fun i u => if hu : u.1 < b then
        (Fin.castLE (by omega) (ends i ⟨u.1, hu⟩).1, Fin.castLE (by omega) (ends i ⟨u.1, hu⟩).2)
        else (0, 0)), fun i j => ?_⟩
    rw [← show Fin.castAdd 2 j ∈ family bits (Fin.castAdd (n + 2) i) ↔ bits i j = true by
      simp [family, rowSet]]
    rw [hends i (Fin.castAdd 2 j)]
    constructor
    · rintro ⟨u, k, hk1, hk2, hwk⟩
      by_cases hu : u.1 < b
      · simp only [hu, ↓reduceDIte, Fin.val_castLE] at hk1 hk2
        have hkl : k.1 < l := by have := (ends i ⟨u.1, hu⟩).2.isLt; omega
        simp only [hkl, ↓reduceDIte] at hwk
        exact ⟨⟨u.1, hu⟩, ⟨k.1, hkl⟩, hk1, hk2, hwk⟩
      · simp [hu] at hk2
    · rintro ⟨u, k, hk1, hk2, hwk⟩
      refine ⟨⟨u.1, lt_of_lt_of_le u.2 hb⟩, ⟨k.1, lt_of_lt_of_le k.2 hl⟩, ?_⟩
      simp [u.2, k.2, hk1, hk2, hwk]
  choose enc henc using hcode
  have hinj : Function.Injective enc := by
    intro a b hab
    funext i j
    exact Bool.eq_iff_iff.2 ((henc a i j).symm.trans (hab ▸ henc b i j))
  simpa [Code, pow_mul, pow_two] using Fintype.card_le_of_injective enc hinj

private theorem small_floor_log {r d c : ℝ} (hr : r < d) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (⌊x ^ r⌋₊ : ℝ) * Real.log x ≤ c * x ^ d := by
  filter_upwards [(isLittleO_log_rpow_atTop (sub_pos.mpr hr)).def hc,
    eventually_ge_atTop (1 : ℝ)] with x h hx
  have hp : 0 < x := by linarith
  calc _ ≤ x ^ r * Real.log x := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Real.log_nonneg hx)
    _ ≤ x ^ r * (c * x ^ (d - r)) := mul_le_mul_of_nonneg_left (by
      simpa only [Real.norm_of_nonneg (Real.log_nonneg hx),
        Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] using h) (by positivity)
    _ = c * x ^ d := by rw [mul_left_comm, ← Real.rpow_add hp, add_sub_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_101140.main := by
  rintro ⟨α, β, ha, hb, h⟩
  let c := Real.log 2 / 32
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by positivity
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((small_floor_log ha hc).and (small_floor_log hb hc))
  obtain ⟨n, hn⟩ := exists_nat_gt (max 4 A)
  rw [max_lt_iff] at hn
  let x := ((n + 2 : ℕ) : ℝ)
  let L := ⌊x ^ α⌋₊
  let B := ⌊x ^ β⌋₊
  have hx : x = (n : ℝ) + 2 := by simp [x]
  have hx1 : 1 ≤ x := by linarith [hn.1]
  have hxp : 0 < x := by linarith
  have hge : 2 ^ (n * (n + 2)) ≤ (n + 2) ^ L * (L + 1) ^ (2 * B * (n + 2)) := by
    refine encoding_bound fun bits => ?_
    obtain ⟨l, b, word, hl, hb', hrep⟩ := h (n + 2) ((n + 2) + (n + 2)) (by omega) (family bits) (family_regular bits)
    exact ⟨l, b, word, (Nat.le_floor_iff (by positivity)).2 hl, (Nat.le_floor_iff (by positivity)).2 hb', hrep⟩
  have hh : (2 : ℝ) ^ (n * (n + 2)) ≤ x ^ L * ((L : ℝ) + 1) ^ (2 * B * (n + 2)) := by
    rw [hx]; exact_mod_cast hge
  have hsum := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hsum
  push_cast at hsum
  simp only [← hx] at hsum
  obtain ⟨hpart₁, hpart₂⟩ := hA x (by linarith [hn.2])
  rw [Real.rpow_two] at hpart₁
  rw [Real.rpow_one] at hpart₂
  have hL2 : (L : ℝ) ≤ x ^ 2 := (Nat.floor_le (by positivity)).trans <| by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by simpa using ha.le)
  have hlogL : Real.log ((L : ℝ) + 1) ≤ 3 * Real.log x := by
    rw [← show Real.log (x ^ (3 : ℕ)) = 3 * Real.log x by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    have h₁ : 1 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    have h₂ : 1 ≤ x - 1 := by linarith [hn.1]
    nlinarith [mul_le_mul h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ x ^ 2)]
  have hm : x / 2 ≤ (n : ℝ) := by linarith [hn.1]
  have low := mul_le_mul_of_nonneg_right hm (show 0 ≤ x * Real.log 2 by positivity)
  have size := mul_le_mul_of_nonneg_left hlogL (show 0 ≤ 2 * (B : ℝ) * x by positivity)
  have scaled := mul_le_mul_of_nonneg_left hpart₂ (show 0 ≤ 6 * x by positivity)
  have pos : 0 < Real.log 2 * x ^ 2 := by positivity
  dsimp [c] at hpart₁ scaled
  nlinarith only [hsum, low, size, scaled, hpart₁, pos]
