import OMAReductions.R_arxiv_2510_11723_R1
import Mathlib

/-!
# Independence of aligned blocks for a uniform finite seed

Credit: @tyagishubham177
The affine shift was suggested by the matching-pairs handoff (desk note 499085).
-/

open OMA.S_arxiv_2510_11723 Finset

namespace RationalBlocks

lemma lift_step (p q : ℕ) (hq : 0 < q) (y d : ℕ) :
    ceilStep p q (y + q * d) = ceilStep p q y + p * d := by
  unfold ceilStep
  rw [show p * (y + q * d) + (q - 1) = p * y + (q - 1) + q * (p * d) by ring,
    Nat.add_mul_div_left _ _ hq]

lemma lift_iterate (p q : ℕ) (hq : 0 < q) (n y d : ℕ) :
    (ceilStep p q)^[n] (y + q ^ n * d) =
      (ceilStep p q)^[n] y + p ^ n * d := by
  induction n generalizing y d with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      pow_succ' q, mul_assoc q, lift_step p q hq, mul_left_comm p (q ^ n), ih,
      pow_succ p, mul_assoc (p ^ n)]

lemma range_affine (m : ℕ) (hm : 0 < m) (a c : ℕ) (hc : m.Coprime c)
    (g : ℕ → ℝ) :
    (∑ i ∈ range m, g ((a + c * i) % m)) = ∑ i ∈ range m, g i := by
  let f := fun i : ℕ => (a + c * i) % m
  have hinj : Set.InjOn f (↑(range m) : Set ℕ) := by
    intro i hi j hj hij
    change a + c * i ≡ a + c * j [MOD m] at hij
    have h := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_left_cancel' a hij)
    exact h.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have him : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ hm)
    · exact (card_image_of_injOn hinj).ge
  change (∑ i ∈ range m, g (f i)) = _
  rw [← sum_image hinj, him]

lemma tiles (D Q : ℕ) (g : ℕ → ℝ) :
    (∑ r ∈ range (D * Q), g r) = ∑ x ∈ range D, ∑ j ∈ range Q, g (x + D * j) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]
    congr 1
    exact sum_congr rfl fun x _ => congrArg g (add_comm _ _)

end RationalBlocks

open RationalBlocks

theorem OMA.solution : OMA.R_arxiv_2510_11723_R1.H1 := by
  intro p q hq hc k m f
  let Q := q ^ k
  let T := ceilStep p q
  let Z := fun (a x : ℕ) => ∑ i ∈ range a, f ((T^[k * i] x) % Q)
  have hQ : 0 < Q := pow_pos hq _
  have period (a x d : ℕ) : Z a (x + Q ^ a * d) = Z a x := by
    refine sum_congr rfl ?_
    intro i hi
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ a from mem_range.mp hi)
    have hd : Q ^ a * d = q ^ (k * i) * (Q * (Q ^ u * d)) := by
      rw [hu, pow_add, pow_succ, pow_mul]
      dsimp only [Q]
      ring
    rw [hd, show T = ceilStep p q from rfl, lift_iterate p q hq,
      mul_left_comm (p ^ (k * i)) Q, Nat.add_mul_mod_self_left]
  refine ⟨Z m, ?_, ?_⟩
  · intro y
    have h := period m (y % (Q ^ m)) (y / (Q ^ m))
    rw [Nat.mod_add_div] at h
    exact h.symm
  · intro t
    change (∑ r ∈ range (Q ^ m), Real.exp (t * Z m r)) =
      (∑ r ∈ range Q, Real.exp (t * f r)) ^ m
    induction m with
    | zero => simp [Z]
    | succ m ih =>
      rw [pow_succ Q, tiles, pow_succ, ← ih, sum_mul]
      refine sum_congr rfl ?_
      intro x _
      have hc' : Q.Coprime (p ^ (k * m)) := hc.symm.pow k (k * m)
      have hlast := range_affine Q hQ (T^[k * m] x) (p ^ (k * m)) hc'
        (fun r => Real.exp (t * f r))
      rw [← hlast, mul_sum]
      refine sum_congr rfl ?_
      intro d _
      have hnext (y : ℕ) : Z (m + 1) y = Z m y + f ((T^[k * m] y) % Q) :=
        sum_range_succ _ _
      have hj : T^[k * m] (x + Q ^ m * d) = T^[k * m] x + p ^ (k * m) * d := by
        simpa only [pow_mul] using lift_iterate p q hq (k * m) x d
      rw [hnext, period, hj, mul_add, Real.exp_add]
