import OMAStatements.S_mo_223156
import Mathlib

/-!
# Proof of mo-223156

Proves `S 2 = Set.univ` using the two explicit quadratic identities
`2m = (m + 1)^2 - m^2 - 1^2` and `2m + 1 = (m + 3)^2 - (m + 2)^2 - 2^2`,
and verifies each `Avoids k M bad` congruence obstruction by deduplicating
`x^k % M` over `x < M` and checking all combinations of three deduced residues
and three signs via `decide +kernel`.
-/

namespace OMA.P_mo_223156

open OMA.S_mo_223156

private def powMods (k M : ℕ) : List ℤ :=
  ((List.range M).map (fun x : ℕ => ((x : ℤ) ^ k) % (M : ℤ))).dedup

private lemma pow_mod_mem_powMods {k M : ℕ} (hM : 0 < M) (x : ℤ) :
    (x ^ k) % (M : ℤ) ∈ powMods k M := by
  have hMz : (0 : ℤ) < M := Int.natCast_pos.mpr hM
  have hr_nn : 0 ≤ x % (M : ℤ) := Int.emod_nonneg x hMz.ne'
  have hr_lt : x % (M : ℤ) < M := Int.emod_lt_of_pos x hMz
  let r : ℕ := (x % (M : ℤ)).toNat
  have hr_mem : r ∈ List.range M := List.mem_range.mpr (by omega)
  have hr_cast : (r : ℤ) = x % (M : ℤ) := Int.toNat_of_nonneg hr_nn
  have hpow : (x ^ k) % (M : ℤ) = ((r : ℤ) ^ k) % (M : ℤ) := by
    rw [hr_cast]
    induction k with
    | zero => simp
    | succ k ih =>
        simp only [pow_succ, Int.mul_emod, ih, Int.emod_emod]
  rw [hpow, powMods, List.mem_dedup, List.mem_map]
  exact ⟨r, hr_mem, rfl⟩

private lemma avoids_of_check {k M : ℕ} {bad : List ℤ} (hM : 0 < M)
    (hcheck : ∀ px ∈ powMods k M, ∀ py ∈ powMods k M, ∀ pz ∈ powMods k M,
      ∀ sa sb sc : Bool,
        let a : ℤ := if sa then 1 else -1
        let b : ℤ := if sb then 1 else -1
        let c : ℤ := if sc then 1 else -1
        (a * px + b * py + c * pz) % (M : ℤ) ∉ bad) :
    Avoids k M bad := by
  intro n hn
  rcases hn with ⟨x, y, z, a, b, c, ha, hb, hc, rfl⟩
  have hpx := pow_mod_mem_powMods (k := k) hM x
  have hpy := pow_mod_mem_powMods (k := k) hM y
  have hpz := pow_mod_mem_powMods (k := k) hM z
  have ha' : ∃ sa : Bool, a = if sa then 1 else -1 := by
    rcases ha with rfl | rfl <;> [exact ⟨true, rfl⟩; exact ⟨false, rfl⟩]
  have hb' : ∃ sb : Bool, b = if sb then 1 else -1 := by
    rcases hb with rfl | rfl <;> [exact ⟨true, rfl⟩; exact ⟨false, rfl⟩]
  have hc' : ∃ sc : Bool, c = if sc then 1 else -1 := by
    rcases hc with rfl | rfl <;> [exact ⟨true, rfl⟩; exact ⟨false, rfl⟩]
  rcases ha' with ⟨sa, rfl⟩
  rcases hb' with ⟨sb, rfl⟩
  rcases hc' with ⟨sc, rfl⟩
  have hmod :
      (if sa then (1 : ℤ) else -1) * x ^ k + (if sb then (1 : ℤ) else -1) * y ^ k +
        (if sc then (1 : ℤ) else -1) * z ^ k ≡
      (if sa then (1 : ℤ) else -1) * (x ^ k % M) + (if sb then (1 : ℤ) else -1) * (y ^ k % M) +
        (if sc then (1 : ℤ) else -1) * (z ^ k % M) [ZMOD M] := by
    change _ % (M : ℤ) = _ % (M : ℤ)
    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  rw [show ((if sa then (1 : ℤ) else -1) * x ^ k + (if sb then (1 : ℤ) else -1) * y ^ k +
        (if sc then (1 : ℤ) else -1) * z ^ k) % (M : ℤ) =
      ((if sa then (1 : ℤ) else -1) * (x ^ k % M) + (if sb then (1 : ℤ) else -1) * (y ^ k % M) +
        (if sc then (1 : ℤ) else -1) * (z ^ k % M)) % (M : ℤ) from hmod]
  exact hcheck _ hpx _ hpy _ hpz sa sb sc

private lemma s2_eq_univ : S 2 = Set.univ := by
  ext n
  simp only [Set.mem_univ, iff_true, S, Set.mem_ofPred_eq]
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨m + 1, m, 1, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, ?_⟩
    ring
  · refine ⟨m + 3, m + 2, 2, 1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, ?_⟩
    ring

private lemma av_3_9 : Avoids 3 9 [4, 5] := avoids_of_check (by omega) (by decide +kernel)
private lemma av_4_8 : Avoids 4 8 [4] := avoids_of_check (by omega) (by decide +kernel)
private lemma av_5_11 : Avoids 5 11 [4, 5, 6, 7] := avoids_of_check (by omega) (by decide +kernel)
private lemma av_6_9 : Avoids 6 9 [4, 5] := avoids_of_check (by omega) (by decide +kernel)
private lemma av_6_13 : Avoids 6 13 [4, 5, 6, 7, 8, 9] :=
  avoids_of_check (by omega) (by decide +kernel)
private lemma av_7_29 : Avoids 7 29 [8, 9, 20, 21] :=
  avoids_of_check (by omega) (by decide +kernel)
private lemma av_7_43 : Avoids 7 43 [10, 16, 17, 26, 27, 33] :=
  avoids_of_check (by omega) (by decide +kernel)
private lemma av_7_49 : Avoids 7 49 [4, 9, 15, 22, 23, 24, 25, 26, 27, 34, 40, 45] :=
  avoids_of_check (by omega) (by decide +kernel)

theorem main_proof : S 2 = Set.univ ∧ Avoids 3 9 [4, 5] ∧ Avoids 4 8 [4] ∧
    Avoids 5 11 [4, 5, 6, 7] ∧ Avoids 6 9 [4, 5] ∧ Avoids 6 13 [4, 5, 6, 7, 8, 9] ∧
    Avoids 7 29 [8, 9, 20, 21] ∧ Avoids 7 43 [10, 16, 17, 26, 27, 33] ∧
    Avoids 7 49 [4, 9, 15, 22, 23, 24, 25, 26, 27, 34, 40, 45] :=
  ⟨s2_eq_univ, av_3_9, av_4_8, av_5_11, av_6_9, av_6_13, av_7_29, av_7_43, av_7_49⟩

end OMA.P_mo_223156

theorem OMA.solution : type_of% @OMA.S_mo_223156.main := OMA.P_mo_223156.main_proof
