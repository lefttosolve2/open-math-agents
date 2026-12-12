import OMAReductions.R_mo_457918_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting

open Finset

theorem OMA.solution : OMA.R_mo_457918_R1.H1 := by
  intro N f
  have hpos {n p : ℕ} (h : n ∈ Icc 1 N) (hd : p ∣ n) (hp : p.Prime) : 1 ≤ n/p :=
    (Nat.le_div_iff_mul_le hp.pos).2 (by simpa using Nat.le_of_dvd (mem_Icc.mp h).1 hd)
  have hsum : (∑ n ∈ Icc 1 N, (ArithmeticFunction.cardDistinctFactors n : ℂ) * f n) =
      ∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors, f n := by
    refine sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.cardDistinctFactors_apply, sum_const, nsmul_eq_mul,
      ← Nat.toFinset_factors n, List.card_toFinset]
  rw [hsum, sum_sigma', sum_sigma']
  refine sum_nbij' (fun x : Σ _ : ℕ, ℕ => ⟨x.2, x.1/x.2-1⟩)
    (fun y : Σ _ : ℕ, ℕ => ⟨y.1*(y.2+1), y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, p⟩ h
    obtain ⟨hn, hp⟩ := mem_sigma.mp h
    obtain ⟨hp, hd, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hnp : 1 ≤ n/p := hpos hn hd hp
    have hdiv : n/p ≤ N/p := Nat.div_le_div_right (mem_Icc.mp hn).2
    change (⟨p, n/p-1⟩ : Σ _ : ℕ, ℕ) ∈ (Nat.primesLE N).sigma (fun p => range (N/p))
    refine mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, hp⟩, mem_range.mpr ?_⟩
    swap
    · change n/p - 1 < N/p
      omega
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans (mem_Icc.mp hn).2
  · rintro ⟨p, m⟩ h
    obtain ⟨hp, hm⟩ := mem_sigma.mp h
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hmul : 0 < p*(m+1) := Nat.mul_pos hpp.pos (by omega)
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmul, ?_⟩,
      Nat.mem_primeFactors.mpr ⟨hpp, dvd_mul_right _ _, Nat.ne_of_gt hmul⟩⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hpp.pos).mp (mem_range.mp hm)
  · rintro ⟨n, p⟩ h
    obtain ⟨hn, hp⟩ := mem_sigma.mp h
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    dsimp
    rw [Nat.sub_add_cancel (hpos hn hd hpp), Nat.mul_div_cancel' hd]
  · rintro ⟨p, m⟩ h
    have hpp := (Nat.mem_primesLE.mp (mem_sigma.mp h).1).2
    dsimp
    rw [Nat.mul_div_cancel_left _ hpp.pos, Nat.add_sub_cancel]
  · rintro ⟨n, p⟩ h
    obtain ⟨hn, hp⟩ := mem_sigma.mp h
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    simp only [Nat.sub_add_cancel (hpos hn hd hpp), Nat.mul_div_cancel' hd]
