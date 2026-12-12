import OMAReductions.R_mo_379789_R1

-- Reduction mo-379789.R1.H1.R2 of step mo-379789.R1.H1
-- Credit: @dywsy21

/-!
The same exponents on eight primes suffice for every length from 15 to 22
if the product has even valuations outside 2, 3, 5, 7, 11, 13, 29.
At length 23 the base 83 contributes a new factor 41. For lengths 23 to 32
we use a second product on fourteen primes, with a factor 41 to compensate.

The remaining bases start with exponent one. Raising a selected exponent
to two or four multiplies the product by a prescribed integer. The short
lists in small_basis and large_basis realize each required prime modulo
squares. Taking symmetric differences of lists adds their parities, so each
base only needs to be changed once.
-/

namespace OMA.R_mo_379789_R1_H1_R2

/-- One equation for the first block. The multiplier can be any divisor of
2 * 3 * 5 * 7 * 11 * 13 * 29. -/
def H1 : Prop :=
  let C : Finset ℕ := {2, 3, 23, 29, 31, 37, 41, 47}
  ∃ (x : ℕ → ℕ) (d : ℕ), (∀ p ∈ C, 0 < x p) ∧ d ∣ 870870 ∧
    IsSquare ((∏ p ∈ C, (p ^ x p - 1)) * d)

/-- One equation for the second block. The multiplier can now also use
17 and 53. The fixed factor 41 accounts for the base 83. -/
def H2 : Prop :=
  let C : Finset ℕ := {2, 3, 23, 29, 31, 37, 41, 47, 53, 59, 61, 71, 73, 79}
  ∃ (x : ℕ → ℕ) (d : ℕ), (∀ p ∈ C, 0 < x p) ∧ d ∣ 784653870 ∧
    IsSquare ((∏ p ∈ C, (p ^ x p - 1)) * 41 * d)

lemma cancel_square {a z : ℕ} (hz : 0 < z) (hs : IsSquare (a * z ^ 2)) :
    IsSquare a := by
  obtain ⟨w, hw⟩ := hs.exists_sq
  have hd : z ∣ w := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (hw ▸ dvd_mul_left (z ^ 2) a)
  obtain ⟨u, rfl⟩ := hd
  apply (isSquare_iff_exists_sq a).mpr
  refine ⟨u, Nat.mul_right_cancel (pow_pos hz 2) ?_⟩
  rw [hw, mul_pow, mul_comm]

/-- Combine one correction for each prime factor of d. A ratio used in
both corrections appears squared and is removed from the new subset. -/
lemma correct_product (T : Finset ℕ) (r : ℕ → ℕ) (hr : ∀ j ∈ T, 0 < r j)
    (M : ℕ) (hM : M ≠ 0)
    (basis : ∀ q : ℕ, q.Prime → q ∣ M → ∃ s ⊆ T, IsSquare (q * ∏ j ∈ s, r j))
    (d a : ℕ) (hd : d ∣ M ^ 35) (ha : IsSquare (a * d)) :
    ∃ s ⊆ T, IsSquare (a * ∏ j ∈ s, r j) := by
  induction d using induction_on_primes generalizing a with
  | zero =>
    exact False.elim (pow_ne_zero 35 hM (by simpa using hd))
  | one =>
    exact ⟨∅, Finset.empty_subset _, by simpa using ha⟩
  | prime_mul q d hq ih =>
    obtain ⟨s, hs, hsq⟩ := ih (a * q) ((dvd_mul_left d q).trans hd)
      (by simpa only [mul_assoc] using ha)
    obtain ⟨t, ht, htq⟩ := basis q hq (hq.dvd_of_dvd_pow ((dvd_mul_right q d).trans hd))
    refine ⟨(s \ t) ∪ (t \ s), Finset.union_subset
      (Finset.sdiff_subset.trans hs) (Finset.sdiff_subset.trans ht), ?_⟩
    have dis : Disjoint (s \ t) (t \ s) := by
      rw [Finset.disjoint_left]
      exact fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
    have pos : 0 < ∏ j ∈ s ∩ t, r j :=
      Finset.prod_pos fun j hj => hr j (hs (Finset.mem_inter.mp hj).1)
    apply cancel_square (Nat.mul_pos hq.pos pos)
    rw [Finset.prod_union dis]
    have both := hsq.mul htq
    rw [← Finset.prod_inter_mul_prod_sdiff s t r,
        ← Finset.prod_inter_mul_prod_sdiff t s r, Finset.inter_comm t s] at both
    convert both using 1 <;> first | rfl | ring

/-- Install the selected exponents, leaving all other non-core bases at one. -/
lemma assemble (n : ℕ) (C s : Finset ℕ) (x v r : ℕ → ℕ)
    (hc : C ⊆ (Finset.range n).image (Nat.nth Nat.Prime))
    (hs : s ⊆ (Finset.range n).image (Nat.nth Nat.Prime) \ C)
    (hx : ∀ p ∈ C, 0 < x p)
    (hv : ∀ p ∈ s, 0 < v p ∧ p ^ v p - 1 = (p - 1) * r p)
    (h : IsSquare (((∏ p ∈ C, (p ^ x p - 1)) *
      ∏ p ∈ (Finset.range n).image (Nat.nth Nat.Prime) \ C, (p - 1)) *
      ∏ p ∈ s, r p)) :
    ∃ (w : Fin n → ℕ) (y : ℕ), (∀ k, 0 < w k) ∧
      (∏ k : Fin n, (Nat.nth Nat.Prime k ^ w k - 1)) = y ^ 2 := by
  let U := (Finset.range n).image (Nat.nth Nat.Prime)
  let B := U \ C
  let f (p : ℕ) := if p ∈ C then x p else if p ∈ s then v p else 1
  have hf (p : ℕ) : 0 < f p := by
    unfold f
    split
    · exact hx p ‹_›
    split
    · exact (hv p ‹_›).1
    · exact Nat.zero_lt_one
  have hcore : (∏ p ∈ C, (p ^ f p - 1)) = ∏ p ∈ C, (p ^ x p - 1) := by
    exact Finset.prod_congr rfl fun p hp => by simp only [f, if_pos hp]
  have hrest : (∏ p ∈ B, (p ^ f p - 1)) =
      (∏ p ∈ B, (p - 1)) * ∏ p ∈ s, r p := by
    calc
      _ = ∏ p ∈ B, (p - 1) * (if p ∈ s then r p else 1) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hn := (Finset.mem_sdiff.mp hp).2
        by_cases hi : p ∈ s
        · simpa only [f, if_neg hn, if_pos hi] using (hv p hi).2
        · simp [f, hn, hi]
      _ = _ := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hs]
  obtain ⟨y, hy⟩ := h.exists_sq
  refine ⟨fun k => f (Nat.nth Nat.Prime k), y, fun _ => hf _, ?_⟩
  calc
    _ = ∏ p ∈ U, (p ^ f p - 1) := by
      unfold U
      rw [Finset.prod_image (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn,
          Finset.prod_range]
    _ = (∏ p ∈ C, (p ^ f p - 1)) * ∏ p ∈ B, (p ^ f p - 1) := by
      exact (Finset.prod_union Finset.disjoint_sdiff).symm.trans
        (congrArg (fun W : Finset ℕ => ∏ p ∈ W, (p ^ f p - 1))
          (Finset.union_sdiff_of_subset hc)) |>.symm
    _ = y ^ 2 := by rw [hcore, hrest, ← mul_assoc]; exact hy

/-- It is enough to check the bases present at the first length and the
prime support of the complementary product at the last length. -/
lemma block (lo hi n : ℕ) (hl : lo ≤ n) (hu : n ≤ hi)
    (C T : Finset ℕ) (v r : ℕ → ℕ) (M b : ℕ) (hM : M ≠ 0) (hb : 0 < b)
    (start : C ⊆ (Finset.range lo).image (Nat.nth Nat.Prime) ∧
      T ⊆ (Finset.range lo).image (Nat.nth Nat.Prime) \ C)
    (factor : b ∣ ∏ p ∈ T, (p - 1))
    (stop : (∏ p ∈ (Finset.range hi).image (Nat.nth Nat.Prime) \ C, (p - 1)) ∣ b * M ^ 34)
    (hv : ∀ p ∈ T, 0 < r p ∧ 0 < v p ∧ p ^ v p - 1 = (p - 1) * r p)
    (basis : ∀ q : ℕ, q.Prime → q ∣ M → ∃ s ⊆ T, IsSquare (q * ∏ j ∈ s, r j))
    (x : ℕ → ℕ) (d : ℕ) (hx : ∀ p ∈ C, 0 < x p) (hd : d ∣ M)
    (hsq : IsSquare ((∏ p ∈ C, (p ^ x p - 1)) * b * d)) :
    ∃ (w : Fin n → ℕ) (y : ℕ), (∀ k, 0 < w k) ∧
      (∏ k : Fin n, (Nat.nth Nat.Prime k ^ w k - 1)) = y ^ 2 := by
  let B := (Finset.range n).image (Nat.nth Nat.Prime) \ C
  have inc {u w : ℕ} (le : u ≤ w) :
      (Finset.range u).image (Nat.nth Nat.Prime) ⊆ (Finset.range w).image (Nat.nth Nat.Prime) :=
    Finset.image_mono (Nat.nth Nat.Prime) (Finset.range_mono le)
  have hT : T ⊆ B := start.2.trans (Finset.sdiff_subset_sdiff_left C (inc hl))
  have hB : B ⊆ (Finset.range hi).image (Nat.nth Nat.Prime) \ C :=
    Finset.sdiff_subset_sdiff_left C (inc hu)
  obtain ⟨u, hu'⟩ := factor.trans (Finset.prod_dvd_prod_of_subset T B (fun p => p - 1) hT)
  have hd' : d * u ∣ M ^ 35 := by
    have div := (Finset.prod_dvd_prod_of_subset B _ (fun p => p - 1) hB).trans stop
    rw [hu'] at div
    rw [pow_succ']
    exact Nat.mul_dvd_mul hd (Nat.dvd_of_mul_dvd_mul_left hb div)
  have hsq' : IsSquare (((∏ p ∈ C, (p ^ x p - 1)) * ∏ p ∈ B, (p - 1)) * (d * u)) := by
    rw [hu']
    convert hsq.mul (IsSquare.mul_self u) using 1 <;> first | rfl | ring
  obtain ⟨s, hs, h⟩ := correct_product T r (fun p hp => (hv p hp).1) M hM basis _ _ hd' hsq'
  exact assemble n C s x v r (start.1.trans (inc hl)) (hs.trans hT) hx
    (fun p hp => (hv p (hs hp)).2) h

lemma primes_upto (n : ℕ) (hn : n ≤ 32) :
    (Finset.range n).image (Nat.nth Nat.Prime) =
    (Finset.range n).image (fun i => ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
      31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103,
      107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163] : List ℕ)[i]!) := by
  refine Finset.image_congr fun i hi => OMA.R_mo_379789_R1.prime_at i ?_
  have := Finset.mem_range.mp hi
  omega

lemma small_basis (q : ℕ) (hq : q.Prime) (hd : q ∣ 870870) :
    ∃ s ⊆ ({5, 7, 11, 13, 17, 19, 43} : Finset ℕ),
      IsSquare (q * ∏ p ∈ s, (p + 1) * (if p = 5 ∨ p = 17 ∨ p = 83 then p^2 + 1 else 1)) := by
  have eq (p : ℕ) (h : q ∣ p) (hp : p.Prime) : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
  change q ∣ 2 * (3 * (5 * (7 * (11 * (13 * 29))))) at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h | h | h <;> obtain rfl := eq _ h (by decide)
  · exact ⟨{7}, by decide, 4, by decide⟩
  · exact ⟨{11}, by decide, 6, by decide⟩
  · exact ⟨{19}, by decide, 10, by decide⟩
  · exact ⟨{7, 13}, by decide, 28, by decide⟩
  · exact ⟨{43}, by decide, 22, by decide⟩
  · exact ⟨{5, 11}, by decide, 156, by decide⟩
  · exact ⟨{17, 19}, by decide, 1740, by decide⟩

lemma large_basis (q : ℕ) (hq : q.Prime) (hd : q ∣ 784653870) :
    ∃ s ⊆ ({5, 7, 11, 13, 17, 19, 43, 67, 83} : Finset ℕ),
      IsSquare (q * ∏ p ∈ s, (p + 1) * (if p = 5 ∨ p = 17 ∨ p = 83 then p^2 + 1 else 1)) := by
  change q ∣ 870870 * (17 * 53) at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h | h
  · obtain ⟨s, hs, hsq⟩ := small_basis q hq h
    exact ⟨s, hs.trans (by decide), hsq⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 17)).mp h
    exact ⟨{67}, by decide, 34, by decide⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 53)).mp h
    exact ⟨{5, 13, 19, 83}, by decide, 1157520, by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_mo_379789_R1.H1 := by
  intro h1 h2 n hl hu
  let v (p : ℕ) := if p = 5 ∨ p = 17 ∨ p = 83 then 4 else 2
  let r (p : ℕ) := (p + 1) * (if p = 5 ∨ p = 17 ∨ p = 83 then p^2 + 1 else 1)
  have good : ∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      (∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1)) = y ^ 2 := by
    by_cases early : n ≤ 22
    · obtain ⟨x, d, hx, hd, he⟩ := h1
      refine block 15 22 n hl early {2, 3, 23, 29, 31, 37, 41, 47}
        {5, 7, 11, 13, 17, 19, 43} v r 870870 1 (by decide) (by decide)
        ?_ (by decide) ?_ ?_ small_basis x d hx hd ?_
      · rw [primes_upto 15 (by decide)]
        decide
      · rw [primes_upto 22 (by decide)]
        decide
      · unfold v r
        decide
      · simpa only [mul_one] using he
    · obtain ⟨x, d, hx, hd, he⟩ := h2
      refine block 23 32 n (by omega) hu {2, 3, 23, 29, 31, 37, 41, 47, 53, 59, 61, 71, 73, 79}
        {5, 7, 11, 13, 17, 19, 43, 67, 83} v r 784653870 41 (by decide) (by decide)
        ?_ (by decide) ?_ ?_ large_basis x d hx hd he
      · rw [primes_upto 23 (by decide)]
        decide
      · rw [primes_upto 32 (by decide)]
        decide
      · unfold v r
        decide
  obtain ⟨x, y, hx, hy⟩ := good
  exact ⟨x, y, hx, OMA.R_mo_379789_R1.forced_exponent hl hu x y hx hy, hy⟩

end OMA.R_mo_379789_R1_H1_R2
