import OMAReductions.R_oeis_a089654_R1_H2_R2

namespace OMA.A089654Bounded

open OMA.S_oeis_a089654 (RowAllPrime)
open OMA.R_oeis_a089654_R1_H2_R2 (mask_sound)

-- Bit r of the mask for p certifies that some 2^k, 1 ≤ k ≤ 27,
-- is congruent to r modulo p. The kernel checks every marked residue.
private def sieveMasks : List (ℕ × ℕ) :=
  [(17, 107286), (23, 340830),
    (31, 65814), (37, 137148999548),
    (41, 1870503675702), (43, 7185620863254),
    (47, 4626135339998), (53, 7063328551860700),
    (59, 82427135761927604), (61, 18455693671341948),
    (67, 20865222639253022644), (71, 20052040264763150684),
    (73, 18482773012462502166), (79, 89932528012394633169684),
    (83, 19020107106085551327668), (101, 357455375256859274074796412340),
    (103, 1428588325802609113769949610900), (107, 22857663385207535797202336196884),
    (113, 8560286097791108868854990271267220)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem sieve_valid :
    ∀ t ∈ sieveMasks, 1 < t.1 ∧ 2 ^ 27 + t.1 ≤ 2 ^ 28 + 29 ∧
      ((List.range t.1).all fun r =>
        if (t.2 / 2 ^ r) % 2 == 1 then
          (List.range 27).any fun j => decide (2 ^ (j + 1) % t.1 = r)
        else true) = true := by
  decide +kernel

private def hasDivisor (m : ℕ) : Bool :=
  sieveMasks.any fun t => (t.2 / 2 ^ ((1181895 * m) % t.1)) % 2 == 1

-- The odd multiplier is in one of the three allowed residue classes mod 14.
private def checkClasses (q : ℕ) : Bool :=
  ([3, 5, 13] : List ℕ).all fun r =>
    let m := 14 * q + r
    if 228 ≤ m ∧ m ≤ 58143 then hasDivisor m else true

private def checkBlock (b : ℕ) : Prop :=
  ∀ j : Fin 512, checkClasses (512 * b + j.val) = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem blocks (b : Fin 9) : checkBlock b.val := by
  unfold checkBlock
  fin_cases b <;> decide +kernel

private theorem allClasses (q : ℕ) (hq : q < 4154) : checkClasses q = true := by
  have h := blocks ⟨q / 512, by omega⟩ ⟨q % 512, by omega⟩
  simpa only [Nat.div_add_mod] using h

private theorem scaled_mod {d : ℕ} (m : ℕ) (hd : 1181895 % d = 1) :
    (1181895 * m) % d = m % d := by
  rw [Nat.mul_mod, hd, one_mul, Nat.mod_mod]

private theorem checkedMultiplier (m : ℕ) (hlo : 228 ≤ m) (hhi : m ≤ 58143)
    (hodd : m % 2 = 1) (h7 : m % 7 = 3 ∨ m % 7 = 5 ∨ m % 7 = 6) :
    hasDivisor m = true := by
  have hrOdd : (m % 14) % 2 = 1 := by
    rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 14)]
  have hr7 : (m % 14) % 7 = 3 ∨ (m % 14) % 7 = 5 ∨ (m % 14) % 7 = 6 := by
    rwa [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 14)]
  have hrlt : m % 14 < 14 := Nat.mod_lt _ (by decide)
  have hr : m % 14 ∈ ([3, 5, 13] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have h := List.all_eq_true.mp (allClasses (m / 14) (by omega)) (m % 14) hr
  dsimp only at h
  rwa [Nat.div_add_mod, if_pos ⟨hlo, hhi⟩] at h

private theorem obstruction {n m : ℕ} (hrow : RowAllPrime n) (hN : 2 * n + 1 = 1181895 * m)
    (hlo : 2 ^ 28 + 29 < 2 * n + 1) (hfound : hasDivisor m = true) : False := by
  obtain ⟨⟨p, mask⟩, ht, hbit⟩ := List.any_eq_true.mp hfound
  obtain ⟨hp, hbound, hmask⟩ := sieve_valid (p, mask) ht
  exact mask_sound p 27 mask hp hmask n hrow (lt_of_le_of_lt hbound hlo) (by
    simpa only [hN, beq_iff_eq] using hbit)

end OMA.A089654Bounded

open OMA.A089654Bounded (scaled_mod checkedMultiplier obstruction)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a089654_R1_H2_R2.H1 := by
  intro n _ hrow hd hres hlo hhi
  obtain ⟨m, hN⟩ := Nat.dvd_of_mod_eq_zero hd
  have hmlo : 228 ≤ m := by
    by_contra! hm
    have hmul : 1181895 * m ≤ 1181895 * 227 :=
      Nat.mul_le_mul_left 1181895 (Nat.le_of_lt_succ hm)
    have hlow : 2 ^ 28 + 29 < 1181895 * m := hN ▸ hlo
    exact (not_le_of_gt hlow) (hmul.trans (by decide))
  have hmhi : m ≤ 58143 := by
    by_contra! hm
    have hmul : 1181895 * 58144 ≤ 1181895 * m :=
      Nat.mul_le_mul_left 1181895 (Nat.succ_le_of_lt hm)
    have hhigh : 1181895 * m ≤ 2 ^ 36 + 37 := hN ▸ hhi
    exact (not_lt_of_ge hhigh) ((by decide : 2 ^ 36 + 37 < 1181895 * 58144).trans_le hmul)
  have hodd : (2 * n + 1) % 2 = 1 := by simp
  rw [hN, scaled_mod m (by decide : 1181895 % 2 = 1)] at hodd
  rw [hN, scaled_mod m (by decide : 1181895 % 7 = 1)] at hres
  exact obstruction hrow hN hlo (checkedMultiplier m hmlo hmhi hodd hres)
