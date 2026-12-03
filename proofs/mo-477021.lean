import OMAStatements.S_mo_477021
import Mathlib

open OMA.S_mo_477021

lemma pig477 (n N K : ℕ) (hN : 0 < N) (hK : 0 < K) (y : Fin n → ℝ) :
    ∃ m : ℕ, K ≤ m ∧ ∃ r : Fin n → ℤ, ∀ k, |(m:ℝ) * y k - r k| < 1 / N := by
  classical
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  let f : ℕ → Fin n → ℕ := fun j k => ⌊(N:ℝ) * Int.fract ((j:ℝ) * K * y k)⌋₊
  have hmaps : ∀ j ∈ Finset.range (N^n+1),
      f j ∈ Fintype.piFinset (fun _ : Fin n => Finset.range N) := by
    intro j _
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    intro k
    apply (Nat.floor_lt' (by omega)).mpr
    have := Int.fract_lt_one ((j:ℝ) * K * y k)
    nlinarith
  have hcard : (Fintype.piFinset (fun _ : Fin n => Finset.range N)).card
      < (Finset.range (N^n+1)).card := by
    simp
  obtain ⟨a, _, b, _, hab, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have key : ∀ a b : ℕ, a < b → f a = f b →
      ∃ m : ℕ, K ≤ m ∧ ∃ r : Fin n → ℤ, ∀ k, |(m:ℝ) * y k - r k| < 1 / N := by
    intro a b hlt hfe
    refine ⟨(b - a) * K, ?_, fun k => ⌊(b:ℝ) * K * y k⌋ - ⌊(a:ℝ) * K * y k⌋, fun k => ?_⟩
    · have : 1 ≤ b - a := by omega
      nlinarith
    · have h1 := congrFun hfe k
      simp only [f] at h1
      have hu0 : 0 ≤ (N:ℝ) * Int.fract ((a:ℝ) * K * y k) :=
        mul_nonneg hN'.le (Int.fract_nonneg _)
      have hv0 : 0 ≤ (N:ℝ) * Int.fract ((b:ℝ) * K * y k) :=
        mul_nonneg hN'.le (Int.fract_nonneg _)
      have e1 := Nat.floor_le hu0
      have e2 := Nat.lt_floor_add_one ((N:ℝ) * Int.fract ((a:ℝ) * K * y k))
      have e3 := Nat.floor_le hv0
      have e4 := Nat.lt_floor_add_one ((N:ℝ) * Int.fract ((b:ℝ) * K * y k))
      rw [h1] at e1 e2
      have hdiff : (((b - a) * K : ℕ) : ℝ) * y k
          - ((⌊(b:ℝ) * K * y k⌋ - ⌊(a:ℝ) * K * y k⌋ : ℤ) : ℝ)
          = Int.fract ((b:ℝ) * K * y k) - Int.fract ((a:ℝ) * K * y k) := by
        rw [Int.fract, Int.fract]
        push_cast [Nat.cast_sub hlt.le]
        ring
      rw [hdiff, abs_sub_lt_iff]
      constructor <;> rw [lt_div_iff₀ hN'] <;> nlinarith
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h hf
  · exact key b a h hf.symm

theorem OMA.solution : type_of% @OMA.S_mo_477021.main := by
  classical
  intro n x hx
  let φ : Fin n → ℝ := fun k => if x k = 0 ∨ x k = 1 then 1 else min (x k) (1 - x k)
  let T : Finset ℝ := insert 1 (Finset.univ.image φ)
  have hT : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set δ := T.min' hT with hδ
  have hφpos : ∀ k, 0 < φ k := by
    intro k
    simp only [φ]
    split_ifs with h
    · exact one_pos
    · push_neg at h
      have := hx k
      simp only [Set.mem_Icc] at this
      apply lt_min
      · exact lt_of_le_of_ne this.1 (Ne.symm h.1)
      · have := lt_of_le_of_ne this.2 h.2; linarith
  have hδpos : 0 < δ := by
    have hm := Finset.min'_mem T hT
    rw [← hδ] at hm
    simp only [T, Finset.mem_insert, Finset.mem_image] at hm
    rcases hm with h | ⟨k, _, hk⟩
    · rw [h]; exact one_pos
    · rw [← hk]; exact hφpos k
  have hδ1 : δ ≤ 1 := Finset.min'_le T 1 (Finset.mem_insert_self _ _)
  have hδφ : ∀ k, δ ≤ φ k := fun k =>
    Finset.min'_le T _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  refine ⟨δ / 2, by linarith, ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hNR : (0:ℝ) < N := lt_trans (by positivity) hN
  have hNpos : 0 < N := by exact_mod_cast hNR
  obtain ⟨m, hm, r, hr⟩ := pig477 n N (B+1) hNpos (Nat.succ_pos _) x
  have hNr : 1 / (N:ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hNR]
    rw [div_lt_iff₀ hδpos] at hN
    linarith
  refine ⟨m + 1, ⟨Nat.succ_pos _, ?_⟩, by omega⟩
  intro k l hl
  rw [Finset.mem_Icc] at hl
  have hL : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have hrk := hr k
  have eq1 : x k - (l:ℝ) / ((m+1:ℕ):ℝ) = (((m+1:ℕ):ℝ) * x k - l) / ((m+1:ℕ):ℝ) := by
    field_simp
  rw [eq1, abs_div, abs_of_pos hL, div_le_div_iff_of_pos_right hL]
  have hmain : δ ≤ |x k - (((l:ℤ) - r k : ℤ) : ℝ)| := by
    have hxk := hx k
    simp only [Set.mem_Icc] at hxk
    have hφk := hδφ k
    by_cases h0 : x k = 0
    · have : r k = 0 := by
        rw [h0, mul_zero, zero_sub, abs_neg] at hrk
        have h2 : |(r k : ℝ)| < 1 := by linarith
        rw [abs_lt] at h2
        have h3 : (-1:ℤ) < r k := by exact_mod_cast h2.1
        have h4 : r k < 1 := by exact_mod_cast h2.2
        omega
      rw [this, h0]
      have : (1:ℝ) ≤ (l:ℝ) := by exact_mod_cast hl.1
      push_cast
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    by_cases h1 : x k = 1
    · have : r k = m := by
        rw [h1, mul_one] at hrk
        have h2 : |(m:ℝ) - r k| < 1 := by linarith
        rw [abs_lt] at h2
        have h3 : (r k : ℝ) < m + 1 := by linarith
        have h4 : (m:ℝ) - 1 < r k := by linarith
        have h3' : r k < (m:ℤ) + 1 := by exact_mod_cast h3
        have h4' : (m:ℤ) - 1 < r k := by exact_mod_cast h4
        omega
      rw [this, h1]
      have : (l:ℝ) ≤ m := by
        have : l ≤ m := by omega
        exact_mod_cast this
      push_cast
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hφe : φ k = min (x k) (1 - x k) := by
        simp only [φ]; rw [if_neg (by tauto)]
      rw [hφe] at hφk
      have ha := min_le_left (x k) (1 - x k)
      have hb := min_le_right (x k) (1 - x k)
      rcases le_or_gt ((l:ℤ) - r k) 0 with hz | hz
      · have : ((((l:ℤ) - r k : ℤ)) : ℝ) ≤ 0 := by exact_mod_cast hz
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have : (1:ℝ) ≤ ((((l:ℤ) - r k : ℤ)) : ℝ) := by exact_mod_cast hz
        rw [abs_of_nonpos (by linarith)]
        linarith
  have hsplit : ((m+1:ℕ):ℝ) * x k - l
      = (x k - (((l:ℤ) - r k : ℤ) : ℝ)) + ((m:ℝ) * x k - r k) := by
    push_cast; ring
  rw [hsplit]
  have htri := abs_add_le (x k - (((l:ℤ) - r k : ℤ) : ℝ) + ((m:ℝ) * x k - r k)) (-((m:ℝ) * x k - r k))
  rw [abs_neg, add_neg_cancel_right] at htri
  linarith
