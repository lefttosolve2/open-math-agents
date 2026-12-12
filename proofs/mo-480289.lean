import OMAStatements.S_mo_480289

/-!
A weighted obstruction for the Hamming center problem.
The underlying 14 words are Hafidh Soekma Ardiansyah's design, with coordinates
permuted and selected columns complemented. The integer weights are new.
Source: https://github.com/lefttosolve2/open-math-agents/blob/4327adce8247469d72a69902b8ac7c6140069bc5/proofs/mo-480289.lean

Every distance must be exactly 13 by the unweighted average. A zero-sum
combination of the fourteen distances would then vanish. But its column
contributions would have to split the nineteen nonzero magnitudes equally.
-/

namespace HammingWitness
open OMA.S_mo_480289

private def row : Fin 14 → ℕ := ![67012351, 47473712, 2782315, 10160356, 32422400, 3182424, 51243225, 30670167, 20801414, 40309202, 8666047, 56103181, 39963175, 58972072]
private def wt : Fin 14 → ℤ := ![-38188853412, 27695045739, -12589855659, 9716564463, 38299901574, 17879877432, -1443438258, -21308315514, 2651194872, 5635515519, -34649367168, 1554486420, -13687780326, 18435024318]
private def mag : Fin 28 → ℕ := ![120313123917, 112137461688, 93912070665, 49002126327, 44379535662, 43269222045, 40298505429, 37843359666, 9801584121, 9260002710, 5425882224, 5192557797, 4622610510, 1344834414, 248124828, 13584186, 1234926, 18711, 1134, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def v (i : Fin 14) (j : Fin 28) : Bool := (row i).testBit j.val
private def signed (m : ℕ) (b : Bool) : ℤ := if b then m else -(m : ℤ)

/-- A target outside the remaining mass can be discarded immediately. -/
private def search : List ℕ → ℤ → Bool
  | [], z => z == 0
  | m :: ms, z =>
    if z.natAbs > m + ms.sum then false
    else search ms (z - m) || search ms (z + m)

private lemma sound {n : ℕ} (a : Fin n → ℕ) (s : Fin n → Bool) :
    let z := ∑ j, signed (a j) (s j)
    z.natAbs ≤ (List.ofFn a).sum ∧ search (List.ofFn a) z = true := by
  induction n with
  | zero => simp [search]
  | succ n ih =>
    have ⟨hb, ht⟩ := ih (fun j => a j.succ) (fun j => s j.succ)
    dsimp only
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.sum_cons]
    have hm : (signed (a 0) (s 0)).natAbs = a 0 := by
      cases h : s 0 <;> simp [signed]
    have h := (Int.natAbs_add_le (signed (a 0) (s 0))
      (∑ j : Fin n, signed (a j.succ) (s j.succ))).trans
        (Nat.add_le_add (le_of_eq hm) hb)
    refine ⟨h, ?_⟩
    rw [search, if_neg (not_lt.mpr h), Bool.or_eq_true]
    cases e : s 0 with
    | true =>
      left
      rw [show signed (a 0) true = (a 0 : ℤ) from rfl, add_comm, add_sub_cancel_right]
      exact ht
    | false =>
      right
      rw [show signed (a 0) false = -(a 0 : ℤ) from rfl, add_comm, ← add_assoc, add_neg_cancel, zero_add]
      exact ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma noSplit : search (List.ofFn mag) 0 = false := by decide +kernel

private lemma dist (s : Fin 28 → Bool) (i : Fin 14) :
    hammingDist s (v i) = ∑ j, if s j ≠ v i j then (1 : ℕ) else 0 := by
  rw [hammingDist, Finset.card_filter]

set_option maxHeartbeats 3000000 in
private lemma diameter : ∀ i k, hammingDist (v i) (v k) ≤ 14 := by decide

private def lower (j : Fin 28) : ℕ := if j.val < 26 then 7 else 0

private lemma col : ∀ (j : Fin 28) (b : Bool),
    lower j ≤ ∑ i, if b ≠ v i j then (1 : ℕ) else 0 := by decide

private lemma weighted : ∀ (j : Fin 28) (b : Bool),
    (∑ i, if b ≠ v i j then wt i else 0) = signed (mag j) b := by decide

private lemma impossible (s : Fin 28 → Bool) (hs : ∀ i, hammingDist s (v i) ≤ 13) : False := by
  have h : (∑ i, hammingDist s (v i)) = ∑ _i : Fin 14, 13 := by
    apply le_antisymm (Finset.sum_le_sum fun i _ => hs i)
    simp_rw [dist]
    rw [Finset.sum_comm (f := fun i j => if s j ≠ v i j then (1 : ℕ) else 0)]
    exact (show (∑ _i : Fin 14, (13 : ℕ)) ≤ ∑ j, lower j by decide).trans
      (Finset.sum_le_sum fun j _ => col j (s j))
  have he : ∀ i, hammingDist s (v i) = 13 :=
    fun i => (Finset.sum_eq_sum_iff_of_le (fun i _ => hs i)).mp h i (Finset.mem_univ _)
  have hz : (∑ j, signed (mag j) (s j)) = 0 := by
    simp_rw [← weighted]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i, (hammingDist s (v i) : ℤ) * wt i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dist, Nat.cast_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by by_cases e : s j ≠ v i j <;> simp [e]
      _ = 0 := by simp_rw [he]; decide
  have hr := (sound mag s).2
  rw [hz, noSplit] at hr
  contradiction

end HammingWitness

open HammingWitness in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480289.main) := by
  intro h
  let A := Finset.univ.image v
  have hc : A.card ≤ 2 * 7 + 1 := Finset.card_image_le.trans (by decide)
  have hd : ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ 2 * 7 := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact diameter i j
  obtain ⟨s, hs⟩ := h 7 (by decide) A hc hd
  exact impossible s fun i => hs _ (Finset.mem_image_of_mem v (Finset.mem_univ i))
