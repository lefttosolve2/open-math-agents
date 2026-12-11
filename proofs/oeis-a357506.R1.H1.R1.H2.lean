import OMAReductions.R_oeis_a357506_R1_H1_R1

/-!
The central binomial estimate for the first Apéry congruence, by @manolosake.
Pair the two products from @adammcarter's reduction at k = p - 1. The second
elementary symmetric function of the inverse squares vanishes modulo p
by Newton's identity and the power sums of orders two and four.
-/

open Finset OMA.R_oeis_a357506_R1_H1_R1

namespace PrimeCentral

private lemma expansion {R : Type} [CommRing R] (x : R) (hx : x ^ 3 = 0)
    (s : Finset ℕ) (f : ℕ → R) :
    2 * ∏ i ∈ s, (1 - x * f i) =
      2 - 2 * x * (∑ i ∈ s, f i) + x ^ 2 * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    linear_combination (1 - x * f a) * ih -
      f a * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) * hx

private lemma fourth {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    ∑ i ∈ Ico 1 p, ((i : ZMod p)⁻¹) ^ 4 = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have nz (i : ℕ) (hi : i ∈ Ico 1 p) : (i : ZMod p) ≠ 0 := by
    obtain ⟨a, b⟩ := mem_Ico.mp hi
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt a b)
  calc
    _ = ∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹) ^ 4 := by
      refine sum_bij' (fun i hi => Units.mk0 (i : ZMod p) (nz i hi))
        (fun u _ => (u : ZMod p).val) (fun _ _ => mem_univ _) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun u _ => mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr
          ((ZMod.val_ne_zero _).mpr u.ne_zero), ZMod.val_lt _⟩
      · exact fun i hi => ZMod.val_cast_of_lt (mem_Ico.mp hi).2
      · exact fun u _ => Units.ext (ZMod.natCast_zmod_val _)
    _ = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ 4 :=
      Fintype.sum_equiv (Equiv.inv (ZMod p)ˣ) (fun u => ((u : ZMod p)⁻¹) ^ 4)
        (fun u => (u : ZMod p) ^ 4) (fun u => congrArg (fun a : ZMod p => a ^ 4)
          (Units.val_inv_eq_inv_val u).symm)
    _ = 0 := by
      rw [FiniteField.sum_pow_units, ZMod.card, if_neg]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

private lemma twice {p : ℕ} (h : 0 < p) :
    (2 * p).choose p = 2 * (p + (p - 1)).choose (p - 1) := by
  obtain _ | n := p
  · omega
  rw [two_mul, ← add_assoc, Nat.choose_succ_succ' (n + 1 + n) n, Nat.choose_symm_add, ← two_mul]
  rfl

private lemma paired {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    (((2 * p).choose p : ℕ) : ZMod (p ^ 5)) = 2 *
      ∏ i ∈ Ico 1 p, (1 - (p : ZMod (p ^ 5)) ^ 2 * ((i : ZMod (p ^ 5))⁻¹) ^ 2) := by
  have lt : p - 1 < p := by omega
  have ev : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k, by omega⟩
  have h := choose_sub hp (p - 1) lt
  rw [Nat.choose_self, Nat.cast_one, ev.neg_one_pow, one_mul, Nat.sub_add_cancel hp.pos] at h
  rw [twice hp.pos, Nat.cast_mul, Nat.cast_ofNat, choose_add hp _ lt, Nat.sub_add_cancel hp.pos]
  congr 1
  conv_lhs => rw [← mul_one (∏ j ∈ Ico 1 p, (1 + (j : ZMod (p ^ 5))⁻¹ * p))]; rhs; rw [h]
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by ring

end PrimeCentral

theorem OMA.solution : OMA.R_oeis_a357506_R1_H1_R1.H2 := by
  intro p hp h7
  let φ := ZMod.castHom (dvd_pow_self p (by decide : (5 : ℕ) ≠ 0)) (ZMod p)
  let f := fun i : ℕ => ((i : ZMod (p ^ 5))⁻¹) ^ 2
  have map (i : ℕ) (hi : i ∈ Ico 1 p) : φ (f i) = ((i : ZMod p)⁻¹) ^ 2 := by
    dsimp only [f, φ]
    rw [map_pow, phi_inv hp i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]
  have a : φ (∑ i ∈ Ico 1 p, f i) = 0 := by
    rw [map_sum, sum_congr rfl map, sum_inv_sq hp (by omega)]
  have b : φ (∑ i ∈ Ico 1 p, f i ^ 2) = 0 := by
    rw [map_sum, ← PrimeCentral.fourth hp h7]
    refine sum_congr rfl fun i hi => ?_
    rw [map_pow, map i hi, ← pow_mul]
  obtain ⟨z, hz⟩ := kernel_p hp ((∑ i ∈ Ico 1 p, f i) ^ 2 - ∑ i ∈ Ico 1 p, f i ^ 2)
    (by change φ _ = 0; rw [map_sub, map_pow, a, b]; ring)
  have nil : (p : ZMod (p ^ 5)) ^ 5 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hx : ((p : ZMod (p ^ 5)) ^ 2) ^ 3 = 0 := by
    calc
      _ = (p : ZMod (p ^ 5)) ^ 5 * p := by ring
      _ = 0 := by rw [nil, zero_mul]
  rw [PrimeCentral.paired hp h7, PrimeCentral.expansion _ hx _ f, hz]
  change 2 - 2 * (p : ZMod (p ^ 5)) ^ 2 * (∑ i ∈ Ico 1 p, f i) +
    ((p : ZMod (p ^ 5)) ^ 2) ^ 2 * (p * z) =
      2 - 2 * (p : ZMod (p ^ 5)) ^ 2 * (∑ i ∈ Ico 1 p, f i)
  linear_combination z * nil
