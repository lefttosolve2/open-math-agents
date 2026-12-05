import OMAStatements.S_oeis_a172120
import Mathlib

/-!
For an admissible summand x of k we have k at least 3 and the kernel of x (k - x) k at least 2,
so both logarithms are positive and the quality of x is at most that of a exactly when the
kernel of a is at most the kernel of x. The candidates of the scan are exactly the admissible
summands, and a candidate attains the minimum of the kernel image exactly when its kernel is
at most every other kernel. Hence the scan keeps k exactly when two distinct admissible
summands maximise the quality.
-/

open OMA.S_oeis_a172120 in
theorem OMA.solution : type_of% @OMA.S_oeis_a172120.main := by
  intro B k
  set C := (Finset.Icc 1 ((k - 1) / 2)).filter
      (fun a => Nat.gcd (Nat.gcd a (k - a)) k = 1) with hCdef
  have F1 : ∀ a, a ∈ C ↔ Admissible k a := by
    intro a
    rw [hCdef, Finset.mem_filter, Finset.mem_Icc]
    unfold Admissible
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by omega, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by omega, by omega⟩, h3⟩
  have F2 : ∀ x, Admissible k x → 0 < Real.log (k : ℝ) ∧ (1 : ℝ) < (kernel k x : ℝ) := by
    rintro x ⟨h1, h2, -⟩
    refine ⟨Real.log_pos (by exact_mod_cast (by omega : 1 < k)), ?_⟩
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hne : x * (k - x) * k ≠ 0 := by
      have : 0 < x * (k - x) * k := Nat.mul_pos (Nat.mul_pos h1 (by omega)) (by omega)
      omega
    have hmem : p ∈ (x * (k - x) * k).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Dvd.dvd.mul_left hpk _, hne⟩
    have hpos : 0 < kernel k x := by
      show 0 < ∏ q ∈ (x * (k - x) * k).primeFactors, q
      exact Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
    have hdvd : p ∣ kernel k x := Finset.dvd_prod_of_mem _ hmem
    have h3 := Nat.le_of_dvd hpos hdvd
    have h4 := hp.two_le
    exact_mod_cast (by omega : 1 < kernel k x)
  have F3 : ∀ x a, Admissible k x → Admissible k a →
      (quality k x ≤ quality k a ↔ kernel k a ≤ kernel k x) := by
    intro x a hx ha
    obtain ⟨hk, hKx⟩ := F2 x hx
    obtain ⟨-, hKa⟩ := F2 a ha
    unfold quality
    rw [div_le_div_iff_of_pos_left hk (Real.log_pos hKx) (Real.log_pos hKa),
      Real.log_le_log_iff (by linarith) (by linarith), Nat.cast_le]
  have F4 : ∀ a ∈ C, ((kernel k a : WithTop ℕ) = (C.image (kernel k)).min ↔
      ∀ x ∈ C, kernel k a ≤ kernel k x) := by
    intro a ha
    constructor
    · intro h x hx
      have := Finset.min_le (Finset.mem_image_of_mem (kernel k) hx)
      rw [← h] at this
      exact WithTop.coe_le_coe.mp this
    · intro h
      apply le_antisymm
      · exact Finset.le_min (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact WithTop.coe_le_coe.mpr (h x hx))
      · exact Finset.min_le (Finset.mem_image_of_mem (kernel k) ha)
  have hL : k ∈ termsThrough B ↔ k < B + 1 ∧
      2 ≤ (C.filter (fun a => (kernel k a : WithTop ℕ) = (C.image (kernel k)).min)).card := by
    unfold termsThrough
    rw [List.mem_filter, List.mem_range]
    exact and_congr_right fun _ => decide_eq_true_iff
  have hcard : ∀ s : Finset ℕ, 2 ≤ s.card ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b :=
    fun _ => Finset.one_lt_card
  rw [hL, hcard]
  constructor
  · rintro ⟨hB, a, ha, b, hb, hab⟩
    rw [Finset.mem_filter] at ha hb
    have haA := (F1 a).mp ha.1
    have hbA := (F1 b).mp hb.1
    have ha' := (F4 a ha.1).mp ha.2
    have hb' := (F4 b hb.1).mp hb.2
    exact ⟨by omega, a, b, hab, haA, hbA, fun x hx =>
      ⟨(F3 x a hx haA).mpr (ha' x ((F1 x).mpr hx)),
        (F3 x b hx hbA).mpr (hb' x ((F1 x).mpr hx))⟩⟩
  · rintro ⟨hB, a, b, hab, haA, hbA, hmax⟩
    have hmem : ∀ c, Admissible k c → (∀ x, Admissible k x → quality k x ≤ quality k c) →
        c ∈ C.filter (fun a => (kernel k a : WithTop ℕ) = (C.image (kernel k)).min) := by
      intro c hc hcmax
      rw [Finset.mem_filter]
      exact ⟨(F1 c).mpr hc, (F4 c ((F1 c).mpr hc)).mpr fun x hx =>
        (F3 x c ((F1 x).mp hx) hc).mp (hcmax x ((F1 x).mp hx))⟩
    exact ⟨by omega, a, hmem a haA (fun x hx => (hmax x hx).1), b,
      hmem b hbA (fun x hx => (hmax x hx).2), hab⟩
