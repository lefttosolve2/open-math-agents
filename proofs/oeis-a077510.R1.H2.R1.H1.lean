import OMAReductions.R_oeis_a077510_R1_H2_R1

-- Step oeis-a077510.R1.H2.R1.H1
-- Credit: @shingokmg
-- Method: π(k) ≥ π(73) ≥ 20 for k > 300 (twenty explicit primes), and a kernel table (trial division
-- with a verified table of the primes below 250) finds a prime in (k, k + 20] for 300 < k ≤ 450.

namespace OMA.P_oeis_a077510_R1_H2_R1_H1

def pB (k : ℕ) : Bool :=
  decide (2 ≤ k) &&
    (List.range 16).all (fun d => decide (d < 2) || decide (k < d * d) || decide (k % d ≠ 0))

lemma pB_complete (k : ℕ) (hk : k.Prime) : pB k = true := by
  simp only [pB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  refine ⟨hk.two_le, fun d _ => ?_⟩
  by_cases h1 : d < 2
  · simp [h1]
  by_cases h2 : k < d * d
  · simp [h2]
  have h3 : k % d ≠ 0 := by
    intro h3
    rcases hk.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h3) with h | h
    · omega
    · subst h; nlinarith [hk.two_le]
  simp [h3]

def T : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]

lemma T_eq : (List.range 250).filter pB = T := by decide +kernel

lemma T_sorted : T.Pairwise (· < ·) := by decide +kernel

lemma T_two : ∀ p ∈ T, 2 ≤ p := by decide +kernel

lemma T_complete (p : ℕ) (hp : p.Prime) (h : p < 250) : p ∈ T := by
  rw [← T_eq, List.mem_filter, List.mem_range]
  exact ⟨h, pB_complete p hp⟩

def chk (m : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if m < p * p then true else (m % p != 0 && chk m ps)

lemma chk_sound (m : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) → chk m L = true →
    ∀ p ∈ L, p * p ≤ m → m % p ≠ 0 := by
  intro L
  induction L with
  | nil => intro _ _ p hp; simp at hp
  | cons a as ih =>
    intro hc hk p hp hpm
    have hpw := List.pairwise_cons.mp hc
    unfold chk at hk
    split_ifs at hk with h1
    · rcases List.mem_cons.mp hp with rfl | hq
      · omega
      · have := hpw.1 p hq
        have : a * a ≤ p * p := Nat.mul_le_mul this.le this.le
        omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
      rcases List.mem_cons.mp hp with rfl | hq
      · exact hk.1
      · exact ih hpw.2 hk.2 p hq hpm

lemma chk_complete (m : ℕ) (hm : m.Prime) : ∀ L : List ℕ, (∀ p ∈ L, 2 ≤ p) → chk m L = true := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons a as ih =>
    intro h2
    unfold chk
    split_ifs with h1
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨fun hmod => ?_, ih (fun p hp => h2 p (List.mem_cons_of_mem _ hp))⟩
      have ha := h2 a (List.mem_cons_self ..)
      rcases hm.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero hmod) with h | h
      · omega
      · subst h; nlinarith

def isP (m : ℕ) : Bool := decide (2 ≤ m) && decide (m < 62500) && chk m T

lemma isP_iff (m : ℕ) (hb : m < 62500) : isP m = true ↔ m.Prime := by
  constructor
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h2, _⟩, hc⟩ := h
    by_contra hnp
    have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hlt : m.minFac < 250 := by nlinarith
    have := chk_sound m T T_sorted hc _ (T_complete _ hmf hlt) (by nlinarith)
    exact this (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp.two_le, hb⟩, chk_complete m hp T T_two⟩

lemma isP_sound (m : ℕ) (h : isP m = true) : m.Prime := by
  have hb : m < 62500 := by
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  exact (isP_iff m hb).mp h



def ok (k : ℕ) : Bool := (List.range 21).any fun d => decide (1 ≤ d) && isP (k + d)

lemma table : (List.range 150).all (fun i => ok (i + 301)) = true := by decide +kernel

lemma pi_ge (k : ℕ) (hk : 73 ≤ k) : 20 ≤ Nat.primeCounting k := by
  have hmono : Nat.primeCounting 73 ≤ Nat.primeCounting k := Nat.monotone_primeCounting hk
  have h73 : 20 ≤ Nat.primeCounting 73 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hsub : ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71} : Finset ℕ) ⊆
        (Finset.range (73 + 1)).filter Nat.Prime := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact le_trans (by decide) (Finset.card_le_card hsub)
  omega

end OMA.P_oeis_a077510_R1_H2_R1_H1

open OMA.P_oeis_a077510_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a077510_R1_H2_R1.H1 := by
  intro k h1 h2 _
  have h := List.all_eq_true.mp table (k - 301) (List.mem_range.mpr (by omega))
  rw [show k - 301 + 301 = k by omega] at h
  obtain ⟨d, hd, hd'⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
  have hd20 := List.mem_range.mp hd
  have hpi := pi_ge k (by omega)
  exact ⟨k + d, isP_sound _ hd'.2, by omega, by omega⟩
