import OMAReductions.R_oeis_a349837_R1

/-!
# The two exceptional powers

Credit: @rongou

At mean 76 every exponent is at most 602, and at mean 81 every exponent
is at most 652. The Lucas–Lehmer test eliminates all but 14 candidate
exponents. The final subset search includes both choices at each entry
and remembers whether any entry has been taken.
-/

namespace OMA.SigmaTauExceptions
open OMA.R_oeis_a349837_R1
open Finset LucasLehmer

private def exponents : Finset ℕ := {2,3,5,7,13,17,19,31,61,89,107,127,521,607}

/-- Lucas–Lehmer eliminates every other prime exponent in the required range. -/
private theorem bounded_exponents {e : ℕ} (he : e ≤ 652) (hp : (mersenne e).Prime) : e ∈ exponents := by
  let pass (i : ℕ) := decide (i ∈ exponents) || !decide i.Prime ||
      decide (1 ≤ norm_num_ext.sModNat (2^i-1) (i-2))
  have table : (List.range 653).all pass = true := by decide +kernel
  have h := List.all_eq_true.mp table e (List.mem_range.mpr (by omega))
  by_contra hn
  have he3 : 3 ≤ e := by
    have := hp.of_mersenne.two_le
    by_contra! h
    have : e = 2 := by omega
    subst e
    exact hn (by decide)
  simp [pass, hn, hp.of_mersenne] at h
  have ht := lucas_lehmer_necessity e he3 hp
  have hnz := norm_num_ext.testFalseHelper e (Nat.blt_eq.mpr (by omega))
    (Nat.ble_eq.mpr (by rwa [norm_num_ext.sModNatTR_eq_sModNat]))
  exact hnz ht

private def candidates : List ℕ := [2,3,5,7,13,17,19,31,61,89,107,127,521,607]

/-- Search subset sums of the signed deviations, remembering whether an entry was taken. -/
private def meanSearch (n : ℕ) : List ℕ → ℤ → Bool → Bool
  | [], d, used => used && decide (d = 0)
  | e::es, d, used => meanSearch n es d used || meanSearch n es (d + e - n) true

private theorem meanSearch_complete (n : ℕ) (xs : List ℕ) (s : Finset ℕ) (d : ℤ) (used : Bool)
    (hs : ∀ i ∈ s, i ∈ xs) (hne : used = true ∨ s.Nonempty)
    (hm : d + ∑ i ∈ s, ((i:ℤ)-n) = 0) : meanSearch n xs d used = true := by
  induction xs generalizing s d used with
  | nil =>
    have h : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by simpa using hs i hi)
    subst s
    simpa [meanSearch] using And.intro (by simpa using hne : used = true) (by simpa using hm : d = 0)
  | cons e es ih =>
    simp only [meanSearch, Bool.or_eq_true]
    by_cases he : e ∈ s
    · right
      refine ih (s.erase e) _ true ?_ (Or.inl rfl) ?_
      · intro i hi
        exact (List.mem_cons.mp (hs i (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)
      · rw [← add_sum_erase s _ he] at hm
        linarith
    · left
      refine ih s _ _ ?_ hne hm
      intro i hi
      exact (List.mem_cons.mp (hs i hi)).resolve_left (fun h => he (h ▸ hi))

theorem exclude_means {n : ℕ} (hn : n = 76 ∨ n = 81) {s : Finset ℕ} (hs : s.Nonempty)
    (hp : ∀ e ∈ s, (mersenne e).Prime) : ∑ e ∈ s, e ≠ s.card * n := by
  intro hm
  have hle : n ≤ 81 := by rcases hn with h|h <;> omega
  have bound : n + ∑ i ∈ exponents, (n-i) ≤ 652 := by rcases hn with rfl|rfl <;> decide +kernel
  have mem : ∀ e ∈ s, e ∈ candidates := by
    intro e he
    have h := member_le_mean_add_deficits he hm (fun i hi hl => bounded_exponents (by omega) (hp i hi))
    have : e ∈ exponents := bounded_exponents (h.trans bound) (hp e he)
    simpa [candidates, exponents] using this
  have hz : (0:ℤ) + ∑ i ∈ s, ((i:ℤ)-n) = 0 := by
    rw [zero_add, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum]
    apply sub_eq_zero.mpr
    exact_mod_cast hm
  have yes := meanSearch_complete n candidates s 0 false mem (Or.inr hs) hz
  have no : meanSearch n candidates 0 false = false := by rcases hn with rfl|rfl <;> decide +kernel
  simp_all

end OMA.SigmaTauExceptions

open OMA.R_oeis_a349837_R1 in
theorem OMA.solution : OMA.R_oeis_a349837_R1.H1 := by
  rintro n hn ⟨m,hm,he⟩
  obtain ⟨s,hs,hp,hmean⟩ := necessary hm he
  exact OMA.SigmaTauExceptions.exclude_means hn hs hp hmean
