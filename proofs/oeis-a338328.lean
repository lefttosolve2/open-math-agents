import OMAStatements.S_oeis_a338328
import Mathlib

open PowerSeries
open scoped Classical

namespace OMA.OeisA338328

private abbrev PS := PowerSeries (ZMod 4)

private lemma four0 : (4 : PS) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 4)) (by decide : (4 : ZMod 4) = 0)

private lemma pSort {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l) (he : 2 ^ i + 2 ^ j = 2 ^ k + 2 ^ l) : i = k ∧ j = l := by
  have sep {a b c d : ℕ} (hab : a ≤ b) (hbd : b < d) : 2 ^ a + 2 ^ b < 2 ^ c + 2 ^ d := by
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hab
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show b + 1 ≤ d by omega)
    rw [pow_succ] at h₂
    have : 0 < 2 ^ c := by positivity
    omega
  have h : j = l := by
    rcases lt_trichotomy j l with hj | hj | hj
    · have := sep (c := k) hij hj; omega
    · exact hj
    · have := sep (c := i) hkl hj; omega
  subst l; exact ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.add_right_cancel he), rfl⟩

private lemma pNe {i j k : ℕ} (hij : i < j) : 2 ^ k ≠ 2 ^ i + 2 ^ j := by
  intro h; cases k with
  | zero =>
    have := Nat.pow_pos (a := 2) (n := i) (by decide)
    have := Nat.pow_pos (a := 2) (n := j) (by decide)
    simp at h; omega
  | succ k => have ⟨h₁, h₂⟩ := pSort (i := k) (j := k) le_rfl hij.le (by simpa only [pow_succ, Nat.mul_two] using h); omega

private lemma catalan : ∃ F : PS, F = X + F ^ 2 ∧
    ∀ n : ℕ, coeff n F = if (∃ k : ℕ, n = 2 ^ k) then 1 else if (∃ i j : ℕ, i < j ∧ n = 2 ^ i + 2 ^ j) then 2 else 0 := by
  let P (n : ℕ) := ∃ k : ℕ, n = 2 ^ k
  let Q (n : ℕ) := ∃ i j : ℕ, i < j ∧ n = 2 ^ i + 2 ^ j
  let D : PS := mk fun n => if P n then 1 else 0
  let E : PS := mk fun n => if Q n then 1 else 0
  let F := D + E + E
  have hc (n : ℕ) : coeff n F = if P n then 1 else if Q n then 2 else 0 := by
    simp only [F, D, E, map_add, coeff_mk]
    by_cases hP : P n
    · have hQ : ¬Q n := fun ⟨i, j, hij, h⟩ => let ⟨k, hk⟩ := hP; pNe hij (hk.symm.trans h)
      simp [hP, hQ]
    · by_cases hQ : Q n <;> simp [hP, hQ]
      decide
  have hsq : F ^ 2 = D ^ 2 := by
    calc F ^ 2 = D ^ 2 + 4 * (D * E + E ^ 2) := by dsimp [F]; ring
      _ = D ^ 2 := by rw [four0, zero_mul, add_zero]
  refine ⟨F, ?_, hc⟩
  ext n; rw [hc, hsq, map_add, coeff_X, pow_two, coeff_mul]
  let S := (Finset.HasAntidiagonal.antidiagonal n).filter fun z : ℕ × ℕ => P z.1 ∧ P z.2
  have hmem (u v : ℕ) : (u, v) ∈ S ↔ u + v = n ∧ P u ∧ P v := by simp [S, Finset.HasAntidiagonal.mem_antidiagonal]
  have hpair {i j : ℕ} (hij : i ≤ j) (h : n = 2 ^ i + 2 ^ j) : S = {(2 ^ i, 2 ^ j), (2 ^ j, 2 ^ i)} := by
    ext ⟨u, v⟩; rw [hmem, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨huv, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
      rcases le_total a b with hab | hab
      · obtain ⟨rfl, rfl⟩ := pSort hab hij (huv.trans h); simp
      · obtain ⟨rfl, rfl⟩ := pSort hab hij (by rw [add_comm]; exact huv.trans h); simp
    · rintro (he | he) <;> rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      · exact ⟨h.symm, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
      · exact ⟨by rw [add_comm, h], ⟨j, rfl⟩, ⟨i, rfl⟩⟩
  have hcnt : ∑ z ∈ Finset.HasAntidiagonal.antidiagonal n, coeff z.1 D * coeff z.2 D = (S.card : ZMod 4) := by
    have : ∀ z ∈ Finset.HasAntidiagonal.antidiagonal n, coeff z.1 D * coeff z.2 D = if P z.1 ∧ P z.2 then (1 : ZMod 4) else 0 :=
      fun z _ => by by_cases h₁ : P z.1 <;> by_cases h₂ : P z.2 <;> simp [D, h₁, h₂]
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter]; simp [S]
  have hcard : S.card + (if n = 1 then 1 else 0) = if P n then 1 else if Q n then 2 else 0 := by
    by_cases hp : P n
    · rw [if_pos hp]; obtain ⟨k, hk⟩ := hp; cases k with
      | zero =>
        have hn : n = 1 := by simpa using hk
        have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨_, _⟩ hs => by
          obtain ⟨h, ⟨i, rfl⟩, ⟨j, rfl⟩⟩ := (hmem _ _).mp hs
          have := Nat.pow_pos (a := 2) (n := i) (by decide)
          have := Nat.pow_pos (a := 2) (n := j) (by decide)
          omega
        simp [he, hn]
      | succ k =>
        have h : n = 2 ^ k + 2 ^ k := by simpa only [pow_succ, Nat.mul_two] using hk
        have : n ≠ 1 := by
          have := Nat.pow_pos (a := 2) (n := k) (by decide)
          omega
        simp [hpair le_rfl h, this]
    · have hn : n ≠ 1 := fun h => hp ⟨0, by simpa using h⟩
      rw [if_neg hp, if_neg hn, add_zero]
      by_cases hq : Q n
      · rw [if_pos hq]; obtain ⟨i, j, hij, h⟩ := hq
        have hne : ((2 : ℕ) ^ i, (2 : ℕ) ^ j) ≠ (2 ^ j, 2 ^ i) := fun he =>
          hij.ne (Nat.pow_right_injective (by decide : 2 ≤ 2) (Prod.mk.inj he).1)
        simp [hpair hij.le h, hne]
      · rw [if_neg hq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        rintro ⟨_, _⟩ hs; obtain ⟨h, ⟨i, rfl⟩, ⟨j, rfl⟩⟩ := (hmem _ _).mp hs
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hq ⟨i, j, hij, h.symm⟩
        · exact hp ⟨i + 1, by simpa only [pow_succ, Nat.mul_two] using h.symm⟩
        · exact hq ⟨j, i, hji, by rw [← h, add_comm]⟩
  rw [hcnt]; have hh := congrArg (fun v : ℕ => (v : ZMod 4)) hcard.symm
  by_cases hp : P n <;> by_cases hq : Q n <;>
    (simp only [hp, hq, if_true, if_false] at hh ⊢; by_cases hn : n = 1 <;>
      simpa only [hn, if_true, if_false, Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, add_comm] using hh)

private lemma odd_pow {P : PS} (hP : ∀ d, d % 2 = 1 → coeff d P = 0) (k : ℕ) : ∀ d, d % 2 = 1 → coeff d (P ^ k) = 0 := by
  induction k with
  | zero => intro d hd; rw [pow_zero, coeff_one, if_neg (by omega)]
  | succ k ih =>
    intro d hd; rw [pow_succ, coeff_mul]; apply Finset.sum_eq_zero; intro ij hij
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rcases (show ij.1 % 2 = 1 ∨ ij.2 % 2 = 1 by omega) with h | h <;> simp [ih _ h, hP _ h]

private lemma div_diff (B H : PS) (s : B + H = 1) (p : B * H = X ^ 2) (n : ℕ) :
    ∃ F : PS, (B - H) * F = B ^ n - H ^ n ∧ ∀ d ≥ n, coeff d F = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp, by simp⟩
  | one => exact ⟨1, by simp, fun d hd => by rw [coeff_one, if_neg (by omega)]⟩
  | more n h₀ h₁ =>
    obtain ⟨U, hU, cU⟩ := h₀; obtain ⟨V, hV, cV⟩ := h₁
    refine ⟨V - X ^ 2 * U, ?_, fun d hd => by
      rw [map_sub, coeff_X_pow_mul', if_pos (by omega), cV d (by omega), cU _ (by omega), sub_zero]⟩
    calc (B - H) * (V - X ^ 2 * U) = (B + H) * ((B - H) * V) - (B * H) * ((B - H) * U) := by rw [s, p]; ring
      _ = B ^ (n + 2) - H ^ (n + 2) := by rw [hV, hU]; ring

private lemma diag_eq (H : PS) (hH : H = X ^ 2 + H ^ 2) (h0 : coeff 0 H = 0)
    (hE : ∀ d, d % 2 = 1 → coeff d H = 0) (n : ℕ) (hn : 0 < n) :
    coeff n ((1 + (n : PS) * X - (X + H)) ^ (2 * n - 1)) = 0 := by
  let B : PS := 1 - H
  have hB : ∀ d, d % 2 = 1 → coeff d B = 0 := fun d hd => by simp [B, coeff_one, show d ≠ 0 by omega, hE d hd]
  have hBp e := odd_pow hB e
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have s : B + H = 1 := by dsimp [B]; ring
    have p : B * H = X ^ 2 := by dsimp [B]; linear_combination hH
    have p' : B ^ 2 + X ^ 2 = B := by linear_combination B * s + p.symm
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 2 := ⟨n / 2 - 1, by omega⟩
    let u : ZMod 4 := 2 * k + 1; let U : PS := C u; let V := 1 + 2 * (U * X)
    have hu : U ^ 2 = 1 := by
      change (C u) ^ 2 = 1; rw [← map_pow, (by decide : ∀ i : ZMod 4, (2 * i + 1) ^ 2 = 1) k, map_one]
    have hcast : 1 + (n : PS) * X - (X + H) = B + U * X := by
      rw [hk]; simp only [B, U, u, map_add, map_mul, map_natCast, map_one, map_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
    have vsq : V ^ 2 = 1 := by dsimp [V]; linear_combination (U * X + (U * X) ^ 2) * four0
    have sq : (B + U * X) ^ 2 = B * V := by dsimp [V]; linear_combination p' + X ^ 2 * hu
    have ve : V ^ (n - 1) = V := by rw [show n - 1 = 2 * k + 1 by omega, pow_succ, pow_mul, vsq, one_pow, one_mul]
    have bpow : B ^ (n - 1) * B = B ^ n := by rw [← pow_succ, show n - 1 + 1 = n by omega]
    have expr : (B + U * X) ^ (2 * n - 1) = B ^ n * (1 + 2 * H) + (B ^ (n - 1) * C u + B ^ n * C (2 * u)) * X := by
      rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul, sq, mul_pow, ve]
      simp only [map_mul, map_ofNat]; dsimp only [V]
      change B ^ (n - 1) * (1 + 2 * (U * X)) * (B + U * X) = B ^ n * (1 + 2 * H) + (B ^ (n - 1) * U + B ^ n * (2 * U)) * X
      rw [← bpow]; linear_combination 2 * B ^ (n - 1) * X ^ 2 * hu - 2 * B ^ (n - 1) * p
    obtain ⟨F, hF, cut⟩ := div_diff B H s p n
    have inv : (B - H) * (1 + 2 * H) = 1 := by dsimp [B]; linear_combination -H ^ 2 * four0
    have decomp : B ^ n * (1 + 2 * H) = F + H ^ n * (1 + 2 * H) := by linear_combination (1 + 2 * H) * hF.symm + F * inv
    obtain ⟨J, hJ⟩ := (X_pow_dvd_iff (φ := H) (n := 2)).mpr fun d hd => by interval_cases d; exact h0; exact hE 1 rfl
    have tail : coeff n (H ^ n * (1 + 2 * H)) = 0 := by
      have hw : H ^ n = X ^ (2 * n) * J ^ n := by conv_lhs => rw [hJ, mul_pow, ← pow_mul]
      rw [hw, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
    rw [hcast, expr, map_add, decomp, map_add, cut n le_rfl, tail, zero_add, zero_add]
    obtain ⟨d, hd⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    rw [hd, coeff_succ_mul_X, map_add, coeff_mul_C, coeff_mul_C,
      hBp _ _ (by omega : d % 2 = 1), hBp _ _ (by omega : d % 2 = 1), zero_mul, zero_mul, add_zero]
  · by_cases hm : n % 4 = 1
    · have hc : (n : PS) = 1 := by
        calc (n : PS) = ((4 * (n / 4) + 1 : ℕ) : PS) := by congr 1; omega
          _ = 1 := by push_cast; rw [four0]; ring
      rw [show 1 + (n : PS) * X - (X + H) = B by rw [hc]; dsimp [B]; ring]
      exact hBp _ n ho
    · have hc : (n : PS) = 3 := by
        calc (n : PS) = ((4 * (n / 4) + 3 : ℕ) : PS) := by congr 1; omega
          _ = 3 := by push_cast; rw [four0]; ring
      have he : 1 + (n : PS) * X - (X + H) = B + 2 * X := by rw [hc]; dsimp [B]; ring
      have sq2 : (B + 2 * X) ^ 2 = B ^ 2 := by
        calc _ = B ^ 2 + 4 * (B * X + X ^ 2) := by ring
          _ = B ^ 2 := by rw [four0]; ring
      have expand : (B + 2 * X) ^ (2 * n - 1) = B ^ (2 * n - 1) + X * (B ^ (n - 1)) ^ 2 + X * (B ^ (n - 1)) ^ 2 := by
        rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_succ _ (2 * (n - 1)), pow_succ B (2 * (n - 1)),
          pow_mul, sq2, pow_mul B, ← pow_mul, Nat.mul_comm 2 (n - 1), pow_mul]; ring
      rw [he, expand, map_add, map_add, hBp _ n ho, zero_add]
      have sh : coeff n (X * (B ^ (n - 1)) ^ 2) = coeff (n - 1) ((B ^ (n - 1)) ^ 2) := by
        conv_lhs => rw [show n = n - 1 + 1 by omega]
        exact coeff_succ_X_mul _ _
      rw [sh, ← two_mul]
      let P := B ^ (n - 1); let f (ij : ℕ × ℕ) : ZMod 4 := if ij.1 < ij.2 then coeff ij.1 P * coeff ij.2 P else 0
      have sp : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal (n - 1), coeff ij.1 P * coeff ij.2 P = f ij + f ij.swap := by
        rintro ⟨i, j⟩ hij; have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rcases lt_trichotomy i j with h | rfl | h
        · simp [f, h, h.asymm]
        · simp [f, P, hBp (n - 1) i (by omega)]
        · simp [f, h, h.asymm, mul_comm]
      rw [pow_two, coeff_mul, Finset.sum_congr rfl sp, Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_swap (f := f)]
      generalize ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n - 1), f ij = z
      fin_cases z <;> decide

private lemma unique4 {P Q : PS} (hP0 : coeff 0 P = 0) (hQ0 : coeff 0 Q = 0)
    (hP : ∀ n, 0 < n → coeff n ((1 + (n : PS) * X - P) ^ (2 * n - 1)) = 0)
    (hQ : ∀ n, 0 < n → coeff n ((1 + (n : PS) * X - Q) ^ (2 * n - 1)) = 0) : P = Q := by
  rw [coeff_zero_eq_constantCoeff_apply] at hP0 hQ0
  ext n; induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [coeff_zero_eq_constantCoeff_apply] using hP0.trans hQ0.symm
    · let U := 1 + (n : PS) * X - P; let V := 1 + (n : PS) * X - Q; let k := 2 * n - 1
      obtain ⟨F, hF⟩ := (X_pow_dvd_iff (φ := U - V) (n := n)).mpr fun j hj => by simp [U, V, ih j hj]
      let G := ∑ i ∈ Finset.range k, U ^ i * V ^ (k - 1 - i)
      have hG : constantCoeff G = (k : ZMod 4) := by simp [G, U, V, hP0, hQ0]
      have sh (T : PS) : coeff n (X ^ n * T) = constantCoeff T := by
        simpa only [zero_add, coeff_zero_eq_constantCoeff_apply] using coeff_X_pow_mul T n 0
      have diff : coeff n (U ^ k) - coeff n (V ^ k) = (k : ZMod 4) * (coeff n U - coeff n V) := by
        rw [← map_sub, ← map_sub, ← geom_sum₂_mul]; change coeff n (G * (U - V)) = _
        rw [hF, show G * (X ^ n * F) = X ^ n * (G * F) by ring, sh, sh, map_mul, hG]
      rw [hP n hn, hQ n hn, sub_self] at diff
      have hu : IsUnit (k : ZMod 4) := by
        rw [ZMod.isUnit_iff_coprime]; change Nat.Coprime k (2 ^ 2)
        rw [Nat.coprime_pow_right_iff (by decide : 0 < 2), Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      have z : coeff n U - coeff n V = 0 := hu.mul_left_cancel (by simpa using diff.symm)
      simp only [U, V, map_sub] at z; linear_combination -z

end OMA.OeisA338328

open OMA.OeisA338328 PowerSeries
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_oeis_a338328.main := by
  intro A hA0 hA n _
  obtain ⟨F, hF, hc⟩ := OeisA338328.catalan
  let H := expand 2 (by decide) F
  have hH : H = X ^ 2 + H ^ 2 := by
    have hx : expand 2 (by decide) (X : PowerSeries (ZMod 4)) = X ^ 2 := expand_X 2 (by decide)
    simpa only [map_add, map_pow, hx, H] using congrArg (expand 2 (by decide)) hF
  have h0F : coeff 0 F = 0 := by
    rw [hc]
    have h1 : ¬∃ k : ℕ, 0 = 2 ^ k := fun ⟨k, h⟩ => (Nat.pow_pos (by decide : 0 < 2)).ne h
    have h2 : ¬∃ i j : ℕ, i < j ∧ 0 = 2 ^ i + 2 ^ j := fun ⟨i, j, _, h⟩ => (show 0 < (2 ^ i + 2 ^ j : ℕ) by positivity).ne h
    simp [h1, h2]
  have h0 : coeff 0 H = 0 := by simpa [H, coeff_zero_eq_constantCoeff_apply] using h0F
  have he (d : ℕ) (hd : d % 2 = 1) : coeff d H = 0 := coeff_expand_of_not_dvd 2 (by decide) F (by omega)
  have hM : A.map (Int.castRingHom (ZMod 4)) = X + H := unique4 (by simp [coeff_map, hA0])
    (by rw [map_add, coeff_X, h0]; decide)
    (fun m hm => by have h := congrArg (Int.castRingHom (ZMod 4)) (hA m hm); rw [← coeff_map] at h; simpa using h)
    (fun m hm => diag_eq H hH h0 he m hm)
  have atn := congrArg (coeff n) hM
  simp only [coeff_map, map_add, coeff_X] at atn
  change ((coeff n A : ℤ) : ZMod 4) = _ at atn
  have dp (m : ℕ) : (∃ k : ℕ, 2 * m = 2 ^ k) ↔ ∃ k : ℕ, m = 2 ^ k :=
    ⟨fun ⟨k, h⟩ => by cases k with | zero => simp at h | succ k => exact ⟨k, by rw [pow_succ] at h; omega⟩,
     fun ⟨k, h⟩ => ⟨k + 1, by rw [pow_succ, Nat.mul_comm, h]⟩⟩
  have hdisj : (∃ k : ℕ, n = 2 ^ k) → ¬∃ i j : ℕ, i < j ∧ n = 2 * (2 ^ i + 2 ^ j) := fun ⟨k, hk⟩ ⟨i, j, hij, hn⟩ =>
    let ⟨l, hl⟩ := (dp (2 ^ i + 2 ^ j)).mp ⟨k, hn.symm.trans hk⟩; pNe hij hl.symm
  have hres : ((coeff n A : ℤ) : ZMod 4) = if (∃ k : ℕ, n = 2 ^ k) then 1 else if (∃ i j : ℕ, i < j ∧ n = 2 * (2 ^ i + 2 ^ j)) then 2 else 0 := by
    by_cases h2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2; rw [coeff_expand_mul, hc] at atn
      have hq : (∃ i j : ℕ, i < j ∧ 2 * m = 2 * (2 ^ i + 2 ^ j)) ↔ ∃ i j : ℕ, i < j ∧ m = 2 ^ i + 2 ^ j := by simp
      simp only [if_neg (by omega : 2 * m ≠ 1), zero_add] at atn; simp only [dp, hq]
      split_ifs at * <;> assumption
    · have ho : (∃ k : ℕ, n = 2 ^ k) ↔ n = 1 :=
        ⟨fun ⟨k, hk⟩ => by cases k with | zero => simpa using hk | succ k => rw [pow_succ] at hk; omega, fun h => ⟨0, h⟩⟩
      have hq : ¬∃ i j : ℕ, i < j ∧ n = 2 * (2 ^ i + 2 ^ j) := fun ⟨i, j, _, h⟩ => h2 ⟨_, h⟩
      rw [coeff_expand_of_not_dvd _ _ _ h2, add_zero] at atn; simpa [ho, hq] using atn
  rw [Int.odd_iff, Int.ModEq]
  have mc (j : ℤ) (e : ((coeff n A : ℤ) : ZMod 4) = (j : ZMod 4)) : coeff n A % 4 = j % 4 := (ZMod.intCast_eq_intCast_iff' _ j 4).mp e
  by_cases hp : ∃ k : ℕ, n = 2 ^ k
  · have hq := hdisj hp; simp [hp, hq] at hres ⊢; have := mc 1 (by simpa using hres); omega
  · by_cases hq : ∃ i j : ℕ, i < j ∧ n = 2 * (2 ^ i + 2 ^ j)
    · simp [hp, hq] at hres ⊢; have := mc 2 (by simpa using hres); omega
    · simp [hp, hq] at hres ⊢; have := mc 0 (by simpa using hres); omega
