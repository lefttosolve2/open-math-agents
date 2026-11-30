import OMAStatements.S_mo_76030
import Mathlib

open OMA.S_mo_76030

namespace OMA.P76030

variable (p : ℕ) [hp : Fact p.Prime]

lemma ne_zero_of_mem {a : ℕ} (ha : a ∈ Finset.Icc 1 (p - 1)) : (a : ZMod p) ≠ 0 := by
  rw [Finset.mem_Icc] at ha
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd (by omega) h
  have := hp.out.two_le
  omega

lemma card_fiber (d : ℕ) (hd : d ∣ p - 1) :
    ((Finset.Icc 1 (p - 1)).filter (fun a : ℕ => orderOf (a : ZMod p) = d)).card = Nat.totient d := by
  classical
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have h1 := IsCyclic.card_orderOf_eq_totient (α := (ZMod p)ˣ) (d := d) (by rw [hcard]; exact hd)
  rw [← h1]
  have himg : (Finset.Icc 1 (p - 1)).filter (fun a : ℕ => orderOf (a : ZMod p) = d) =
      (Finset.univ.filter (fun u : (ZMod p)ˣ => orderOf u = d)).image (fun u : (ZMod p)ˣ => ((u : ZMod p)).val) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hord⟩
      have hne := ne_zero_of_mem p ha
      refine ⟨Units.mk0 (a : ZMod p) hne, ?_, ?_⟩
      · rw [← orderOf_units]; simpa using hord
      · rw [Finset.mem_Icc] at ha
        simp only [Units.val_mk0]
        exact ZMod.val_natCast_of_lt (by have := hp.out.two_le; omega)
    · rintro ⟨u, hu, rfl⟩
      have hne : (u : ZMod p) ≠ 0 := u.ne_zero
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · exact Nat.one_le_iff_ne_zero.mpr (fun h => hne ((ZMod.val_eq_zero _).mp h))
        · have := ZMod.val_lt (u : ZMod p)
          omega
      · rw [ZMod.natCast_zmod_val, orderOf_units]; exact hu
  rw [himg, Finset.card_image_of_injective]
  intro u v h
  exact Units.ext (ZMod.val_injective p h)

lemma key (hpp : p.Prime) : ∑ a ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (orderOf ((a : ℕ) : ZMod p) : ℚ)
    = ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) / (d : ℚ) := by
  classical
  have hmaps : ∀ a ∈ Finset.Icc 1 (p - 1), orderOf ((a : ℕ) : ZMod p) ∈ (p - 1).divisors := by
    intro a ha
    have hne := ne_zero_of_mem p ha
    have : orderOf ((a : ℕ) : ZMod p) = orderOf (Units.mk0 (a : ZMod p) hne) := by
      rw [← orderOf_units]; rfl
    rw [Nat.mem_divisors, this]
    refine ⟨?_, by have := hpp.two_le; omega⟩
    rw [← ZMod.card_units p]
    exact orderOf_dvd_card
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d ∣ p - 1 := (Nat.mem_divisors.mp hd).1
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℚ) / (d : ℚ))]
  · rw [Finset.sum_const, card_fiber p d hd']
    simp [div_eq_mul_inv]
  · intro a ha
    rw [(Finset.mem_filter.mp ha).2]

end OMA.P76030

theorem OMA.solution : type_of% @OMA.S_mo_76030.main := by
  intro p hpp
  haveI : Fact p.Prime := ⟨hpp⟩
  have := OMA.P76030.key p hpp
  have e : ∀ a ∈ Finset.Icc 1 (p - 1), ((p : ℚ) - 1) / (orderOf ((a : ℕ) : ZMod p) : ℚ) =
      ((p : ℚ) - 1) * ((1 : ℚ) / (orderOf ((a : ℕ) : ZMod p) : ℚ)) := fun a _ => by ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, this]
  ring
