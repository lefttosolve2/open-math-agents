import OMAReductions.R_oeis_a230040_R1

namespace OMA.P_oeis_a230040_R1_H1

open OMA.S_oeis_a230040 OMA.R_oeis_a230040_R1

/-- Trial division by odd divisors starting at `d` for `fuel` steps. -/
private def noOddDiv (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > p then true
    else if p % d == 0 then false
    else noOddDiv p (d + 2) fuel

private lemma noOddDiv_sound (p d fuel : ℕ) (h : noOddDiv p d fuel = true)
    (hodd : d % 2 = 1) :
    ∀ m : ℕ, d ≤ m → m < d + 2 * fuel → m % 2 = 1 → m * m ≤ p → ¬ m ∣ p := by
  induction fuel generalizing d with
  | zero =>
    intro m h1 h2 _ _
    omega
  | succ fuel ih =>
    simp only [noOddDiv] at h
    split at h
    · intro m h1 _ _ hsq
      have : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      omega
    · split at h
      · cases h
      · rename_i hle hne
        intro m h1 h2 hm_odd hsq hdvd
        by_cases hmd : m = d
        · subst hmd
          have h0 : p % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact hne (by simp [h0])
        · have hge : d + 2 ≤ m := by omega
          exact ih (d + 2) h (by omega) m hge (by omega) hm_odd hsq hdvd

private def isPrimeFast (p : ℕ) : Bool :=
  if p < 2 then false
  else if p == 2 then true
  else if p % 2 == 0 then false
  else noOddDiv p 3 (p / 2 + 1)

private lemma isPrimeFast_sound (p : ℕ) (h : isPrimeFast p = true) : Nat.Prime p := by
  unfold isPrimeFast at h
  split at h
  · cases h
  · rename_i hge2
    split at h
    · rename_i hp2
      have : p = 2 := by simpa using hp2
      subst this
      exact Nat.prime_two
    · rename_i hne2
      split at h
      · cases h
      · rename_i hpodd
        rw [Nat.prime_def_lt']
        refine ⟨by omega, fun m hm2 hmlt hdvd => ?_⟩
        by_cases hmsq : m * m ≤ p
        · by_cases hm2d : m % 2 = 0
          · have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm2d
            have h2p : 2 ∣ p := dvd_trans h2m hdvd
            have h0 : p % 2 = 0 := Nat.mod_eq_zero_of_dvd h2p
            exact hpodd (by simp [h0])
          · have hm_ge3 : 3 ≤ m := by omega
            have hlt_bound : m < 3 + 2 * (p / 2 + 1) := by omega
            exact noOddDiv_sound p 3 (p / 2 + 1) h (by decide) m hm_ge3 hlt_bound (by omega) hmsq hdvd
        · obtain ⟨q, hq⟩ := hdvd
          have hq_ge2 : 2 ≤ q := by
            by_contra hlt
            have : q = 0 ∨ q = 1 := by omega
            rcases this with rfl | rfl <;> omega
          have hq_sq : q * q ≤ p := by
            have : q < m := by nlinarith
            nlinarith
          have hqdvd : q ∣ p := ⟨m, by linarith⟩
          by_cases hq2d : q % 2 = 0
          · have h2p : 2 ∣ p := dvd_trans (Nat.dvd_of_mod_eq_zero hq2d) hqdvd
            have h0 : p % 2 = 0 := Nat.mod_eq_zero_of_dvd h2p
            exact hpodd (by simp [h0])
          · have hq_ge3 : 3 ≤ q := by omega
            have hq_le : q ≤ p := by nlinarith
            have hlt_bound : q < 3 + 2 * (p / 2 + 1) := by omega
            exact noOddDiv_sound p 3 (p / 2 + 1) h (by decide) q hq_ge3 hlt_bound (by omega) hq_sq hqdvd

private def isSGFast (u : ℕ) : Bool :=
  isPrimeFast (6 * u - 1) && isPrimeFast (2 * (6 * u - 1) + 1)

private lemma isSGFast_sound (u : ℕ) (h : isSGFast u = true) :
    IsSophieGermain (6 * u - 1) := by
  unfold isSGFast at h
  simp only [Bool.and_eq_true] at h
  exact ⟨isPrimeFast_sound _ h.1, isPrimeFast_sound _ h.2⟩

private def goodVals : List ℕ :=
  [1, 2, 4, 5, 7, 9, 14, 15, 19, 22, 29, 30, 32, 39, 40, 42, 47, 49, 60, 70, 72, 74,
   82, 85, 99, 107, 114, 120, 135, 240, 630, 735, 1920]

private lemma goodVals_all_sg : goodVals.all isSGFast = true := by
  decide

private lemma isSG_of_mem_goodVals {u : ℕ} (hu : u ∈ goodVals) :
    IsSophieGermain (6 * u - 1) := by
  have h := List.all_eq_true.mp goodVals_all_sg u hu
  exact isSGFast_sound u h

private def witnessTable : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 1), (1, 1, 2), (1, 2, 2), (1, 1, 4), (1, 2, 4), (1, 2, 5), (1, 4, 4), (1, 4, 5),
   (1, 5, 5), (1, 4, 7), (1, 5, 7), (1, 4, 9), (1, 7, 7), (1, 1, 14), (1, 7, 9), (1, 2, 15),
   (1, 9, 9), (1, 5, 14), (1, 5, 15), (1, 7, 14), (1, 7, 15), (1, 9, 14), (1, 9, 15), (15, 2, 9),
   (1, 7, 19), (1, 5, 22), (1, 14, 14), (1, 14, 15), (1, 15, 15), (1, 9, 22), (1, 2, 30), (1, 14, 19),
   (1, 15, 19), (1, 5, 30), (1, 14, 22), (1, 15, 22), (1, 19, 19), (1, 9, 30), (1, 1, 39), (1, 19, 22),
   (1, 2, 40), (1, 14, 29), (1, 22, 22), (1, 15, 30), (1, 14, 32), (1, 15, 32), (1, 19, 29), (1, 19, 30),
   (1, 1, 49), (1, 22, 29), (1, 22, 30), (1, 14, 39), (1, 22, 32), (1, 15, 40), (1, 14, 42), (1, 15, 42),
   (1, 29, 29), (1, 29, 30), (1, 30, 30), (1, 29, 32), (1, 30, 32), (1, 14, 49), (1, 32, 32), (1, 5, 60),
   (1, 19, 47), (1, 7, 60), (1, 29, 39), (1, 30, 39), (1, 30, 40), (1, 32, 39), (1, 32, 40), (1, 1, 72),
   (1, 32, 42), (1, 15, 60), (1, 29, 47), (1, 30, 47), (1, 39, 39), (1, 39, 40), (1, 40, 40), (1, 39, 42),
   (1, 40, 42), (1, 9, 74), (1, 42, 42), (1, 15, 70), (1, 39, 47), (1, 40, 47), (1, 39, 49), (1, 42, 47),
   (1, 30, 60), (1, 42, 49), (1, 32, 60), (1, 19, 74), (1, 47, 47), (60, 4, 32), (1, 47, 49), (1, 15, 82),
   (1, 49, 49), (1, 39, 60), (1, 40, 60), (1, 29, 72), (1, 42, 60), (1, 29, 74), (1, 32, 72), (15, 42, 49),
   (1, 32, 74), (1, 47, 60), (1, 9, 99), (1, 49, 60), (1, 40, 70), (1, 39, 72), (1, 42, 70), (1, 39, 74),
   (1, 42, 72), (1, 30, 85), (1, 42, 74), (1, 47, 70), (1, 19, 99), (1, 49, 70), (1, 60, 60), (1, 49, 72),
   (1, 40, 82), (1, 49, 74), (1, 42, 82), (1, 40, 85), (1, 19, 107), (1, 42, 85), (1, 29, 99), (1, 47, 82),
   (1, 60, 70), (1, 49, 82), (1, 60, 72), (1, 19, 114), (1, 60, 74), (1, 15, 120), (1, 29, 107), (1, 30, 107),
   (1, 39, 99), (1, 40, 99), (1, 70, 70), (1, 42, 99), (1, 70, 72), (1, 29, 114), (1, 72, 72), (1, 60, 85),
   (1, 72, 74), (1, 40, 107), (1, 74, 74), (1, 42, 107)]

private def memBool (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => (x == y) || memBool x ys

private lemma memBool_sound {x : ℕ} {L : List ℕ} (h : memBool x L = true) : x ∈ L := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    simp only [memBool, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (ih h')

private def checkEntry (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let (x, y, z) := t
  (x + y + z == n) && Nat.ble y z &&
    memBool x goodVals && memBool y goodVals && memBool z goodVals &&
    memBool (x * y) goodVals && memBool (x * z) goodVals

private def checkTable (start : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | t :: ts => checkEntry start t && checkTable (start + 1) ts

set_option maxRecDepth 8192 in
private lemma checkTable_ok : checkTable 3 witnessTable = true := rfl

set_option maxRecDepth 8192 in
private lemma witnessTable_len : witnessTable.length = 148 := rfl

private lemma checkTable_sound (start : ℕ) (L : List (ℕ × ℕ × ℕ))
    (h : checkTable start L = true) (i : ℕ) (hi : i < L.length) :
    checkEntry (start + i) L[i] = true := by
  induction L generalizing start i with
  | nil => simp at hi
  | cons t ts ih =>
    simp only [checkTable, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have hj : j < ts.length := by simpa using hi
      have hrec := ih (start + 1) h.2 j hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private lemma prove_H1 : H1 := by
  intro n hle hgt
  have hi : n - 3 < witnessTable.length := by
    rw [witnessTable_len]
    omega
  have hok := checkTable_sound 3 witnessTable checkTable_ok (n - 3) hi
  rw [show 3 + (n - 3) = n by omega] at hok
  rcases hpair : witnessTable[n - 3] with ⟨x, y, z⟩
  rw [hpair] at hok
  unfold checkEntry at hok
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hsum, hyz⟩, hx⟩, hy⟩, hz⟩, hxy⟩, hxz⟩ := hok
  refine ⟨x, y, z, hsum, hyz,
    isSG_of_mem_goodVals (memBool_sound hx), isSG_of_mem_goodVals (memBool_sound hy),
    isSG_of_mem_goodVals (memBool_sound hz), ?_, ?_⟩
  · simpa [Nat.mul_assoc] using isSG_of_mem_goodVals (memBool_sound hxy)
  · simpa [Nat.mul_assoc] using isSG_of_mem_goodVals (memBool_sound hxz)

end OMA.P_oeis_a230040_R1_H1

theorem OMA.solution : OMA.R_oeis_a230040_R1.H1 :=
  OMA.P_oeis_a230040_R1_H1.prove_H1
