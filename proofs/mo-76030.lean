import OMAStatements.S_mo_76030
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_76030.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  set g : ℕ → ℚ := fun k => ((p : ℚ) - 1) / (k : ℚ) with hg
  let i : ℕ → (ZMod p)ˣ := fun a =>
    if h : ((a : ℕ) : ZMod p) ≠ 0 then Units.mk0 _ h else 1
  have hne : ∀ a ∈ Finset.Icc 1 (p - 1), ((a : ℕ) : ZMod p) ≠ 0 := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have step1 : ∑ a ∈ Finset.Icc 1 (p - 1), g (orderOf ((a : ℕ) : ZMod p)) =
      ∑ u : (ZMod p)ˣ, g (orderOf u) := by
    refine Finset.sum_nbij' i (fun u => (u : ZMod p).val) ?_ ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro u _
      rw [Finset.mem_Icc]
      have h1 : (u : ZMod p).val ≠ 0 := by
        rw [Ne, ZMod.val_eq_zero]; exact u.ne_zero
      have h2 : (u : ZMod p).val < p := ZMod.val_lt _
      omega
    · intro a ha
      have h0 := hne a ha
      simp only [i, dif_pos h0, Units.val_mk0]
      rw [ZMod.val_natCast]
      rw [Finset.mem_Icc] at ha
      exact Nat.mod_eq_of_lt (by omega)
    · intro u _
      have h0 : (((u : ZMod p).val : ℕ) : ZMod p) ≠ 0 := by
        rw [ZMod.natCast_zmod_val]; exact u.ne_zero
      simp only [i, dif_pos h0]
      ext
      simp
    · intro a ha
      have h0 := hne a ha
      simp only [i, dif_pos h0]
      rw [← orderOf_units, Units.val_mk0]
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have step2 : ∑ u : (ZMod p)ˣ, g (orderOf u) =
      ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) * g d := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (p - 1).divisors)
      (g := fun u : (ZMod p)ˣ => orderOf u)]
    · refine Finset.sum_congr rfl ?_
      intro d hd
      rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]),
        Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Nat.mem_divisors] at hd
      have := IsCyclic.card_orderOf_eq_totient (α := (ZMod p)ˣ) (d := d) (by rw [hcard]; exact hd.1)
      exact_mod_cast this
    · intro u _
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rw [← hcard]
      exact orderOf_dvd_card
  rw [show (∑ a ∈ Finset.Icc 1 (p - 1), ((p : ℚ) - 1) / (orderOf ((a : ℕ) : ZMod p) : ℚ)) =
      ∑ a ∈ Finset.Icc 1 (p - 1), g (orderOf ((a : ℕ) : ZMod p)) from rfl, step1, step2]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d _
  simp only [hg]
  ring
