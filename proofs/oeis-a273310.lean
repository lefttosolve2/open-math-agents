import OMAStatements.S_oeis_a273310
import Mathlib

namespace CAOEISA273310Aux

open OMA.S_oeis_a273310

def pat (b : Bool) (L : List (ℤ × ℤ)) : ℤ → ℤ → Bool :=
  fun i j => if (i, j) ∈ L then !b else b

abbrev inBox (L : List (ℤ × ℤ)) : Prop :=
  ∀ p ∈ L, -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2

lemma pat_far (b : Bool) (L : List (ℤ × ℤ)) (hL : inBox L) (u v : ℤ)
    (h : ¬(-2 ≤ u ∧ u ≤ 2 ∧ -2 ≤ v ∧ v ≤ 2)) : pat b L u v = b := by
  have hm : (u, v) ∉ L := fun hm => h (hL _ hm)
  simp [pat, hm]

def seven : List ℤ := [-3, -2, -1, 0, 1, 2, 3]

def nxt (code : ℕ) (g : ℤ → ℤ → Bool) : ℤ → ℤ → Bool := fun i j =>
  code.testBit ((g i j).toNat + 2 * ((g (i + 1) j).toNat + (g (i - 1) j).toNat +
    (g i (j + 1)).toNat + (g i (j - 1)).toNat))

lemma cell_succ (code t : ℕ) : cell code (t + 1) = nxt code (cell code t) := rfl

lemma cell_zero (code : ℕ) : cell code 0 = pat false [(0, 0)] := by
  funext i j; simp [cell, pat]

lemma step_pat (code : ℕ) (b b' : Bool) (L L' : List (ℤ × ℤ)) (hL : inBox L) (hL' : inBox L')
    (hr : code.testBit (b.toNat + 2 * (b.toNat + b.toNat + b.toNat + b.toNat)) = b')
    (hbox : ∀ x ∈ seven, ∀ y ∈ seven, nxt code (pat b L) x y = pat b' L' x y) :
    nxt code (pat b L) = pat b' L' := by
  funext x y
  by_cases h : (-3 ≤ x ∧ x ≤ 3) ∧ (-3 ≤ y ∧ y ≤ 3)
  · exact hbox x (by simp [seven]; omega) y (by simp [seven]; omega)
  · rw [pat_far b' L' hL' x y (by omega)]
    unfold nxt
    rw [pat_far b L hL x y (by omega), pat_far b L hL (x + 1) y (by omega),
      pat_far b L hL (x - 1) y (by omega), pat_far b L hL x (y + 1) (by omega),
      pat_far b L hL x (y - 1) (by omega)]
    exact hr

lemma count_mem (t : ℕ) (L : List (ℤ × ℤ)) (hn : L.Nodup)
    (hb : ∀ p ∈ L, -(t : ℤ) ≤ p.1 ∧ p.1 ≤ t ∧ -(t : ℤ) ≤ p.2 ∧ p.2 ≤ t) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      (if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0) = L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp, hn'⟩ := List.nodup_cons.mp hn
    have h1 : ∀ i j : ℕ, (if (((i : ℤ) - t, (j : ℤ) - t) ∈ p :: L) then 1 else 0) =
        (if (((i : ℤ) - t, (j : ℤ) - t) = p) then 1 else 0) +
        (if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0) := fun i j => by
      by_cases h : ((i : ℤ) - t, (j : ℤ) - t) = p
      · simp [h, hp]
      · by_cases h' : ((i : ℤ) - t, (j : ℤ) - t) ∈ L <;> simp [h, h']
    simp only [h1, Finset.sum_add_distrib]
    have hp' := hb p List.mem_cons_self
    have hs : ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
        (if (((i : ℤ) - t, (j : ℤ) - t) = p) then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (p.1 + t).toNat]
      · rw [Finset.sum_eq_single (p.2 + t).toNat]
        · rw [if_pos]; ext <;> dsimp <;> omega
        · intro j _ hj; rw [if_neg]; intro he; apply hj; have := (Prod.mk.inj he).2; omega
        · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => if_neg fun he => hi ?_
        have := (Prod.mk.inj he).1; omega
      · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
    rw [hs, ih hn' fun q hq => hb q (List.mem_cons_of_mem _ hq)]; simp [add_comm]

lemma onCount_pat (code t : ℕ) (b : Bool) (L : List (ℤ × ℤ)) (hn : L.Nodup)
    (hb : ∀ p ∈ L, -(t : ℤ) ≤ p.1 ∧ p.1 ≤ t ∧ -(t : ℤ) ≤ p.2 ∧ p.2 ≤ t)
    (h : cell code t = pat b L) :
    if b then onCount code t + L.length = (2 * t + 1) ^ 2 else onCount code t = L.length := by
  have hc := count_mem t L hn hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, onCount, h, ← hc]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hm : ((i : ℤ) - t, (j : ℤ) - t) ∈ L <;> simp [pat, hm]
  · simp only [↓reduceIte, onCount, h, ← hc, ← Finset.sum_add_distrib]
    have e : ∀ i ∈ Finset.range (2 * t + 1),
        ∑ j ∈ Finset.range (2 * t + 1),
          ((if pat true L ((i : ℤ) - t) ((j : ℤ) - t) = true then 1 else 0) +
           (if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0)) = 2 * t + 1 := fun i _ => by
      have : ∀ j ∈ Finset.range (2 * t + 1),
          (if pat true L ((i : ℤ) - t) ((j : ℤ) - t) = true then 1 else 0) +
          (if (((i : ℤ) - t, (j : ℤ) - t) ∈ L) then 1 else 0) = 1 := fun j _ => by
        by_cases hm : ((i : ℤ) - t, (j : ℤ) - t) ∈ L <;> simp [pat, hm]
      rw [Finset.sum_congr rfl this]; simp
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

abbrev L1 : List (ℤ × ℤ) := [(0, 0)]
abbrev L4 : List (ℤ × ℤ) := [(-1, 0), (0, -1), (0, 1), (1, 0)]
abbrev L5 : List (ℤ × ℤ) := [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)]
abbrev L8 : List (ℤ × ℤ) := [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]
abbrev L9 : List (ℤ × ℤ) := [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)]
abbrev L9c : List (ℤ × ℤ) := [(-2, 0), (-1, 0), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]

lemma per2 {c : ℕ} {b1 b2 b3 : Bool} {A B C : List (ℤ × ℤ)}
    (h1 : nxt c (pat false L1) = pat b1 A) (h2 : nxt c (pat b1 A) = pat b2 B)
    (h3 : nxt c (pat b2 B) = pat b3 C) (h4 : nxt c (pat b3 C) = pat b2 B) :
    cell c 1 = pat b1 A ∧ ∀ m, cell c (2 + 2 * m) = pat b2 B ∧ cell c (2 + 2 * m + 1) = pat b3 C := by
  have hc1 : cell c 1 = pat b1 A := by rw [show 1 = 0 + 1 from rfl, cell_succ, cell_zero]; exact h1
  have hc2 : cell c 2 = pat b2 B := by rw [show 2 = 1 + 1 from rfl, cell_succ, hc1]; exact h2
  refine ⟨hc1, fun m => ?_⟩
  induction m with
  | zero => exact ⟨hc2, by rw [show 2 + 2 * 0 + 1 = 2 + 1 from rfl, cell_succ, hc2]; exact h3⟩
  | succ k ih =>
    have e1 : cell c (2 + 2 * (k + 1)) = pat b2 B := by
      rw [show 2 + 2 * (k + 1) = (2 + 2 * k + 1) + 1 by ring, cell_succ, ih.2]; exact h4
    exact ⟨e1, by rw [cell_succ, e1]; exact h3⟩

lemma fam_evol (code : ℕ) (hc : code = 641 ∨ code = 649 ∨ code = 897 ∨ code = 905) :
    cell code 1 = pat true L5 ∧ ∀ m, cell code (2 + 2 * m) = pat true L8 ∧ cell code (2 + 2 * m + 1) = pat true L9 := by
  rcases hc with rfl | rfl | rfl | rfl <;>
    exact per2
      (step_pat _ false true L1 L5 (by decide) (by decide) (by decide) (by decide))
      (step_pat _ true true L5 L8 (by decide) (by decide) (by decide) (by decide))
      (step_pat _ true true L8 L9 (by decide) (by decide) (by decide) (by decide))
      (step_pat _ true true L9 L8 (by decide) (by decide) (by decide) (by decide))

lemma r275_evol :
    cell 275 1 = pat true L4 ∧ ∀ m, cell 275 (2 + 2 * m) = pat false L5 ∧ cell 275 (2 + 2 * m + 1) = pat true L9c :=
  per2
    (step_pat 275 false true L1 L4 (by decide) (by decide) (by decide) (by decide))
    (step_pat 275 true false L4 L5 (by decide) (by decide) (by decide) (by decide))
    (step_pat 275 false true L5 L9c (by decide) (by decide) (by decide) (by decide))
    (step_pat 275 true false L9c L5 (by decide) (by decide) (by decide) (by decide))

lemma aOf_eq (code : ℕ) (hc : code = 641 ∨ code = 649 ∨ code = 897 ∨ code = 905) (n : ℕ) :
    aOf code n = a n := by
  unfold a aOf onCount; congr 1; funext i; congr 1; funext j; congr 1
  have h1 := fam_evol code hc; have h2 := fam_evol 641 (Or.inl rfl)
  generalize 2 ^ n - 1 = t
  rcases t with _ | _ | t'
  · rw [cell_zero, cell_zero]
  · rw [h1.1, h2.1]
  · rcases Nat.even_or_odd t' with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show t' + 2 = 2 + 2 * m by omega, (h1.2 m).1, (h2.2 m).1]
    · rw [show t' + 2 = 2 + 2 * m + 1 by omega, (h1.2 m).2, (h2.2 m).2]

lemma aOf_closed {c : ℕ} {L : List (ℤ × ℤ)} (hlen : L.length = 9) (hn : L.Nodup) (hb : inBox L)
    (hper : ∀ m, cell c (2 + 2 * m + 1) = pat true L) (n : ℕ) (h1 : 1 < n) :
    (aOf c n : ℤ) = 4 * 4 ^ n - 4 * 2 ^ n - 8 := by
  have h4le : 4 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) h1
  have hev : 2 ^ n % 2 = 0 := by rw [show n = n - 1 + 1 by omega, pow_succ]; omega
  have hcell : cell c (2 ^ n - 1) = pat true L := by
    rw [show 2 ^ n - 1 = 2 + 2 * ((2 ^ n - 4) / 2) + 1 by omega]; exact hper _
  have hcnt := onCount_pat c (2 ^ n - 1) true L hn (fun p hp => by have := hb p hp; omega) hcell
  simp only [↓reduceIte, hlen] at hcnt
  have hcast : (aOf c n : ℤ) + 9 = (2 * ((2 ^ n - 1 : ℕ) : ℤ) + 1) ^ 2 := by exact_mod_cast hcnt
  rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ n)] at hcast; push_cast at hcast
  have h4 : (4 : ℤ) ^ n = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]; linarith

lemma a_closed (n : ℕ) (hn : 1 < n) : (a n : ℤ) = 4 * 4 ^ n - 4 * 2 ^ n - 8 :=
  aOf_closed rfl (by decide) (by decide) (fun m => ((fam_evol 641 (Or.inl rfl)).2 m).2) n hn

lemma a0_val : a 0 = 1 :=
  onCount_pat 641 0 false L1 (by decide) (by decide) (cell_zero 641)

lemma a1_val : a 1 = 4 := by
  have h := onCount_pat 641 1 true L5 (by decide) (by decide) (fam_evol 641 (Or.inl rfl)).1
  simp only [↓reduceIte, List.length_cons, List.length_nil] at h
  simpa [a, aOf] using (by omega : onCount 641 1 = 4)

lemma a_diff_275 (n : ℕ) : a n ≠ aOf 275 n ↔ n = 1 := by
  rcases n with _ | _ | k
  · have : aOf 275 0 = 1 := onCount_pat 275 0 false L1 (by decide) (by decide) (cell_zero 275)
    simp [a0_val, this]
  · have h := onCount_pat 275 1 true L4 (by decide) (by decide) r275_evol.1
    simp only [↓reduceIte, List.length_cons, List.length_nil] at h
    have h275 : aOf 275 1 = 5 := by simpa [aOf] using (by omega : onCount 275 1 = 5)
    simp [a1_val, h275]
  · have h1 := a_closed (k + 2) (by omega)
    have h2 := aOf_closed rfl (by decide) (by decide) (fun m => (r275_evol.2 m).2) (k + 2) (by omega)
    have : a (k + 2) = aOf 275 (k + 2) := by exact_mod_cast h1.trans h2.symm
    simp [this]

lemma a_rec (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 14 * (a (n - 2) : ℤ) + 8 * (a (n - 3) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
    a_closed (m + 5) (by omega), a_closed (m + 4) (by omega), a_closed (m + 3) (by omega), a_closed (m + 2) (by omega)]
  simp only [pow_add]; ring

open PowerSeries in
lemma a_gf :
    A = (1 - 3 * X + 26 * X ^ 2 - 16 * X ^ 3 - 32 * X ^ 4) * ((1 - X) * (1 - 2 * X) * (1 - 4 * X))⁻¹ := by
  have hden : constantCoeff (((1 - X) * (1 - 2 * X) * (1 - 4 * X)) : ℚ⟦X⟧) ≠ 0 := by simp
  have key : A * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) = 1 - 3 * X + 26 * X ^ 2 - 16 * X ^ 3 - 32 * X ^ 4 := by
    rw [show A * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) =
          C (1 : ℚ) * A + C (-7 : ℚ) * (A * X ^ 1) + C (14 : ℚ) * (A * X ^ 2) + C (-8 : ℚ) * (A * X ^ 3) by
          simp only [map_neg, map_ofNat, map_one]; ring,
        show (1 - 3 * X + 26 * X ^ 2 - 16 * X ^ 3 - 32 * X ^ 4 : ℚ⟦X⟧) =
          C 1 + C (-3) * X ^ 1 + C 26 * X ^ 2 + C (-16) * X ^ 3 + C (-32) * X ^ 4 by
          simp only [map_neg, map_ofNat, map_one]; ring]
    ext n
    simp only [map_add, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk, coeff_C]
    rcases Nat.lt_or_ge n 5 with hn | hn
    · have h2 : a 2 = 40 := by have := a_closed 2 (by omega); omega
      have h3 : a 3 = 216 := by have := a_closed 3 (by omega); omega
      have h4 : a 4 = 952 := by have := a_closed 4 (by omega); omega
      interval_cases n <;> norm_num [a0_val, a1_val, h2, h3, h4]
    · simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
        show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega,
        show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega, ↓reduceIte]
      have hr : (a n : ℚ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3) := by exact_mod_cast a_rec n hn
      linarith
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ hden, mul_one]

end CAOEISA273310Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a273310.main :=
  ⟨CAOEISA273310Aux.aOf_eq 649 (Or.inr (Or.inl rfl)),
   CAOEISA273310Aux.aOf_eq 897 (Or.inr (Or.inr (Or.inl rfl))),
   CAOEISA273310Aux.aOf_eq 905 (Or.inr (Or.inr (Or.inr rfl))),
   CAOEISA273310Aux.a_diff_275, CAOEISA273310Aux.a_closed, CAOEISA273310Aux.a_rec,
   CAOEISA273310Aux.a_gf⟩
