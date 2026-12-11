import OMAStatements.S_mo_264553
import Mathlib

open OMA.S_mo_264553

namespace OMA.P_mo_264553

lemma sum_sub {r : Nat} (f g : Fin r → Int) :
    finSumInt (fun i => f i - g i) = finSumInt f - finSumInt g := by
  induction r with
  | zero => simp [finSumInt]
  | succ r ih =>
    simp only [finSumInt]
    rw [ih]
    ring

lemma sum_mul_left {r : Nat} (a : Int) (f : Fin r → Int) :
    finSumInt (fun i => a * f i) = a * finSumInt f := by
  induction r with
  | zero => simp [finSumInt]
  | succ r ih =>
    simp only [finSumInt]
    rw [ih]
    ring

lemma scale_left {r : Nat} (a : Int) (D E : Pic r) :
    inter r (picScale a D) E = a * inter r D E := by
  simp only [inter, picScale, Prod.fst, Prod.snd, mul_assoc, sum_mul_left, mul_sub]

lemma scale_right {r : Nat} (a : Int) (D E : Pic r) :
    inter r D (picScale a E) = a * inter r D E := by
  simp only [inter, picScale, Prod.fst, Prod.snd]
  simp_rw [mul_left_comm _ a _, sum_mul_left, mul_sub]

lemma sub_left {r : Nat} (D E F : Pic r) :
    inter r (picSub D E) F = inter r D F - inter r E F := by
  simp only [inter, picSub, Prod.fst, Prod.snd, sub_mul, sum_sub]
  ring

lemma sub_right {r : Nat} (D E F : Pic r) :
    inter r D (picSub E F) = inter r D E - inter r D F := by
  simp only [inter, picSub, Prod.fst, Prod.snd, mul_sub, sum_sub]
  ring

lemma sum_parity {r : Nat} (f : Fin r → Int) :
    ∃ t : Int, finSumInt (fun i => f i * f i) - finSumInt f = 2 * t := by
  induction r with
  | zero => exact ⟨0, by rfl⟩
  | succ r ih =>
    obtain ⟨t, ht⟩ := ih (fun i => f i.succ)
    obtain ⟨v, hv⟩ := Int.even_mul_succ_self (f 0 - 1)
    refine ⟨t + v, ?_⟩
    simp only [finSumInt]
    nlinarith

lemma parity {r : Nat} (D : Pic r) :
    ∃ t : Int, inter r D D + inter r (antiK r) D = 2 * t := by
  obtain ⟨t, ht⟩ := sum_parity D.2
  obtain ⟨v, hv⟩ := Int.even_mul_succ_self D.1
  refine ⟨v + D.1 - t, ?_⟩
  simp only [inter, antiK, Prod.fst, Prod.snd, sum_mul_left]
  nlinarith

lemma hodge (C : Pic 5) (hK : inter 5 (antiK 5) C = 0) (hC : C ≠ picZero 5) :
    inter 5 C C ≤ -2 ∧ ∃ t : Int, inter 5 C C = 2 * t := by
  obtain ⟨t, ht⟩ := parity C
  rw [hK, add_zero] at ht
  refine ⟨?_, t, ht⟩
  by_contra hn
  have hN : 0 ≤ inter 5 C C := by omega
  change 3 * C.1 - (-1 * C.2 0 + (-1 * C.2 1 + (-1 * C.2 2 +
    (-1 * C.2 3 + (-1 * C.2 4 + 0))))) = 0 at hK
  change 0 ≤ C.1 * C.1 - (C.2 0 * C.2 0 + (C.2 1 * C.2 1 +
    (C.2 2 * C.2 2 + (C.2 3 * C.2 3 + (C.2 4 * C.2 4 + 0))))) at hN
  have hs : (C.2 0 + C.2 1 + C.2 2 + C.2 3 + C.2 4) ^ 2 = (3 * C.1) ^ 2 := by
    rw [show C.2 0 + C.2 1 + C.2 2 + C.2 3 + C.2 4 = -(3 * C.1) by linarith]
    ring
  have hb : (C.2 0 + C.2 1 + C.2 2 + C.2 3 + C.2 4) ^ 2 ≤
      5 * (C.2 0 ^ 2 + C.2 1 ^ 2 + C.2 2 ^ 2 + C.2 3 ^ 2 + C.2 4 ^ 2) := by
    nlinarith [sq_nonneg (C.2 0 - C.2 1), sq_nonneg (C.2 0 - C.2 2),
      sq_nonneg (C.2 0 - C.2 3), sq_nonneg (C.2 0 - C.2 4),
      sq_nonneg (C.2 1 - C.2 2), sq_nonneg (C.2 1 - C.2 3),
      sq_nonneg (C.2 1 - C.2 4), sq_nonneg (C.2 2 - C.2 3),
      sq_nonneg (C.2 2 - C.2 4), sq_nonneg (C.2 3 - C.2 4)]
  have hd : C.1 = 0 := by
    by_contra h
    nlinarith [sq_pos_of_ne_zero h]
  apply hC
  apply Prod.ext hd
  funext i
  have h0 := sq_nonneg (C.2 0)
  have h1 := sq_nonneg (C.2 1)
  have h2 := sq_nonneg (C.2 2)
  have h3 := sq_nonneg (C.2 3)
  have h4 := sq_nonneg (C.2 4)
  rw [hd] at hN
  fin_cases i <;>
    first
    | change C.2 0 = 0
    | change C.2 1 = 0
    | change C.2 2 = 0
    | change C.2 3 = 0
    | change C.2 4 = 0
  all_goals by_contra h; nlinarith [sq_pos_of_ne_zero h]

lemma peeling (r : Nat) (IsEff : Pic r → Prop) (minusOnes : List (Pic r))
    (ha : ∀ D1 D2, IsEff D1 → IsEff D2 → IsEff (picAdd D1 D2))
    (hk : ∀ D, IsEff D → 0 ≤ inter r (antiK r) D)
    (he : ∀ E ∈ minusOnes, IsEff E ∧ inter r E E = -1 ∧ inter r (antiK r) E = 1)
    (hp : ∀ D E, IsEff D → E ∈ minusOnes → inter r D E < 0 → IsEff (picSub D E))
    (hf : ∀ D, (∀ E ∈ minusOnes, 0 ≤ inter r D E) →
      (∃ n : Nat, 0 < n ∧ IsEff (picScale (n : Int) D)) → IsEff D)
    (D : Pic r) (n : Nat) (hn : 0 < n) (h : IsEff (picScale (n : Int) D)) : IsEff D := by
  have hn' : (0 : Int) < n := by exact_mod_cast hn
  have aux : ∀ (m : Nat) (D : Pic r), (inter r (antiK r) D).toNat = m →
      IsEff (picScale (n : Int) D) → IsEff D := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro D hm hD
      by_cases hpos : ∀ E ∈ minusOnes, 0 ≤ inter r D E
      · exact hf D hpos ⟨n, hn, hD⟩
      push_neg at hpos
      obtain ⟨E, hmem, hneg⟩ := hpos
      obtain ⟨hE, hEE, hKE⟩ := he E hmem
      have hstep : ∀ k : Nat, k ≤ n →
          IsEff (picSub (picScale (n : Int) D) (picScale (k : Int) E)) := by
        intro k
        induction k with
        | zero =>
          intro _
          convert hD using 1 <;> ext <;> simp [picSub, picScale]
        | succ k ik =>
          intro hk'
          have hh := ik (by omega)
          have hh' : inter r (picSub (picScale (n : Int) D) (picScale (k : Int) E)) E < 0 := by
            rw [sub_left, scale_left, scale_left, hEE]
            have : (k : Int) < n := by exact_mod_cast (show k < n by omega)
            nlinarith
          have hz := hp _ E hh hmem hh'
          convert hz using 1 <;> ext <;> simp [picSub, picScale, Nat.cast_succ] <;> ring
      have hnext : IsEff (picScale (n : Int) (picSub D E)) := by
        convert hstep n le_rfl using 1 <;> ext <;> simp [picSub, picScale] <;> ring
      have hnon : 0 ≤ inter r (antiK r) (picSub D E) := by
        apply nonneg_of_mul_nonneg_right _ hn'
        simpa [scale_right] using hk _ hnext
      rw [sub_right, hKE] at hnon
      have hm' : (inter r (antiK r) (picSub D E)).toNat < m := by
        rw [← hm, sub_right, hKE]
        omega
      have hh := ih _ hm' _ rfl hnext
      convert ha _ E hh hE using 1 <;> ext <;> simp [picAdd, picSub]
  exact aux _ D rfl h

end OMA.P_mo_264553

open OMA.P_mo_264553

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_264553.main := by
  refine ⟨⟨by decide, ?_, ?_, by decide, ?_, ?_, hodge⟩, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  · intro k
    refine ⟨k, k, k, k, ?_⟩
    apply Prod.ext
    · simp [picAdd, picScale, counterDiv, root4A1]
      ring
    · funext i
      fin_cases i <;> simp [picAdd, picScale, counterDiv, root4A1, vec5] <;> ring
  · intro k h
    obtain ⟨a, b, c, d, h⟩ := h
    have h0 := congrArg (fun C : Pic 5 => C.2 0) h
    have h1 := congrArg (fun C : Pic 5 => C.2 1) h
    norm_num [picAdd, picScale, root4A1, counterDiv, vec5] at h0 h1
    omega
  · constructor
    · exact ⟨1, 1, by decide, by decide⟩
    · rintro ⟨a, b, h1, h2⟩
      norm_num at h2
      omega
  · intro r D
    exact ⟨parity D, by omega⟩
  · refine ⟨?_, ?_, ?_, peeling⟩
    · intro d n hn h
      exact nonneg_of_mul_nonneg_right h (by exact_mod_cast hn)
    · intro D n hn h
      exact ⟨nonneg_of_mul_nonneg_right h.1 (by exact_mod_cast hn),
        nonneg_of_mul_nonneg_right h.2 (by exact_mod_cast hn)⟩
    · intro D n hn h
      obtain ⟨a, b, h⟩ := h
      have h0 := congrArg Prod.fst h
      have h1 := congrArg (fun C : Pic 1 => C.2 0) h
      simp [picAdd, picScale] at h0 h1
      have hn' : (0 : Int) < n := by exact_mod_cast hn
      have hd : 0 ≤ D.1 := by nlinarith
      have hc : 0 ≤ D.1 + D.2 0 := by
        apply nonneg_of_mul_nonneg_right _ hn'
        nlinarith
      refine ⟨(D.1 + D.2 0).toNat, D.1.toNat, ?_⟩
      apply Prod.ext
      · simp [picAdd, picScale, Int.toNat_of_nonneg hd]
      · funext i
        fin_cases i
        simp [picAdd, picScale, Int.toNat_of_nonneg hd, Int.toNat_of_nonneg hc]
