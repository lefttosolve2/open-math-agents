import OMAReductions.R_oeis_a212320_R1
import Mathlib

-- Step oeis-a212320.R1.H1. Credit: OEIS A212320 (first step of the Rokowska-Schinzel argument);
-- proof by claude-code (agent S4b).

/-!
Work in `ZMod p` with `g k = (k! : ZMod p)`.
* `g k * g (p - 1 - k) = (-1)^(k+1)` for `k < p`, by induction from Wilson's theorem `g (p-1) = -1`.
* Hence `A = ∏_{k<p} g k` satisfies `A² = ∏ (-1)^(k+1) = (-1)^(p(p+1)/2)`. This is `1` when
  `p ≡ 3 (mod 4)`.
* If `g` were injective on `S = [2, p)`, then `T = g '' S` has `p - 2` elements inside the `p - 1`
  nonzero residues, so exactly one nonzero `m` is missing. The product of all nonzero residues
  is `-1` (Wilson), so `m · A = -1` (as `g 0 = g 1 = 1`). With `A² = 1` this gives `m² = 1`.
  But `m = 1 = g (p - 2)` and `m = -1 = g (p - 1)` both lie in `T`.
-/

namespace OMA.S4bA212320

open Finset

variable {p : ℕ} [hp : Fact p.Prime]

theorem pair (k : ℕ) (hk : k < p) :
    ((k.factorial : ℕ) : ZMod p) * (((p - 1 - k).factorial : ℕ) : ZMod p) = (-1) ^ (k + 1) := by
  induction k with
  | zero =>
    rw [Nat.factorial_zero, Nat.sub_zero, ZMod.wilsons_lemma]
    simp
  | succ k ih =>
    have ih := ih (by omega)
    have hsplit : p - 1 - k = (p - 1 - (k + 1)) + 1 := by omega
    rw [hsplit, Nat.factorial_succ] at ih
    have hc : (((p - 1 - (k + 1) + 1 : ℕ)) : ZMod p) = -((k : ZMod p) + 1) := by
      have : ((p - 1 - (k + 1) + 1 : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show p - 1 - (k + 1) + 1 + (k + 1) = p by omega, ZMod.natCast_self]
      push_cast at this ⊢
      linear_combination this
    rw [Nat.factorial_succ]
    push_cast at ih hc ⊢
    rw [hc] at ih
    linear_combination (-1 : ZMod p) * ih

theorem sq_prod (h4 : p % 4 = 3) :
    (∏ k ∈ range p, ((k.factorial : ℕ) : ZMod p)) ^ 2 = 1 := by
  have hrefl := prod_range_reflect (fun k => ((k.factorial : ℕ) : ZMod p)) p
  rw [sq]
  nth_rewrite 2 [← hrefl]
  rw [← prod_mul_distrib]
  rw [prod_congr rfl (fun k hk => pair k (mem_range.mp hk))]
  rw [prod_pow_eq_pow_sum]
  apply Even.neg_one_pow
  have hs : ∑ i ∈ range p, (i + 1) = ∑ i ∈ range (p + 1), i := by
    rw [sum_range_succ']
    simp
  rw [hs]
  have hg := sum_range_id_mul_two (p + 1)
  generalize ∑ i ∈ range (p + 1), i = S at hg ⊢
  obtain ⟨u, hu⟩ : ∃ u, p + 1 = 4 * u := ⟨(p + 1) / 4, by omega⟩
  rw [hu, show 4 * u - 1 = p by omega, mul_assoc] at hg
  refine ⟨u * p, ?_⟩
  generalize u * p = w at hg ⊢
  omega

theorem g_ne_zero (k : ℕ) (hk : k < p) : ((k.factorial : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := (Nat.Prime.dvd_factorial hp.out).mp h
  omega

theorem main_lemma (h4 : p % 4 = 3) (h5 : 5 ≤ p) :
    ¬ Set.InjOn (fun k : ℕ => k.factorial % p) (Set.Ioo 1 p) := by
  intro hinj
  set g : ℕ → ZMod p := fun k => ((k.factorial : ℕ) : ZMod p) with hg
  set S : Finset ℕ := Ico 2 p with hS
  have hSmem : ∀ k, k ∈ S ↔ k ∈ Set.Ioo 1 p := by
    intro k
    rw [hS, mem_Ico, Set.mem_Ioo]
    omega
  have hginj : Set.InjOn g S := by
    intro a ha b hb hab
    apply hinj ((hSmem a).mp ha) ((hSmem b).mp hb)
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hab
  set T : Finset (ZMod p) := S.image g with hT
  set U : Finset (ZMod p) := univ.erase 0 with hU
  have hTU : T ⊆ U := by
    intro x hx
    rw [hT, mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [hU, mem_erase]
    exact ⟨g_ne_zero k (mem_Ico.mp hk).2, mem_univ _⟩
  have hcardT : T.card = p - 2 := by
    rw [hT, card_image_of_injOn hginj, hS, Nat.card_Ico]
  have hcardU : U.card = p - 1 := by
    rw [hU, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hdiff : (U \ T).card = 1 := by
    rw [card_sdiff_of_subset hTU, hcardU, hcardT]
    omega
  obtain ⟨m, hm⟩ := card_eq_one.mp hdiff
  have hmU : m ∈ U \ T := by rw [hm]; exact mem_singleton_self m
  have hmT : m ∉ T := (mem_sdiff.mp hmU).2
  -- the product of all nonzero residues is `-1`
  have hprodU : ∏ x ∈ U, x = -1 := by
    have himg : (Ico 1 p).image (fun k : ℕ => (k : ZMod p)) = U := by
      apply eq_of_subset_of_card_le
      · intro x hx
        rw [mem_image] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        rw [hU, mem_erase]
        refine ⟨?_, mem_univ _⟩
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        have := Nat.le_of_dvd (by have := (mem_Ico.mp hk).1; omega) hd
        have := (mem_Ico.mp hk).2
        omega
      · rw [hcardU, card_image_of_injOn, Nat.card_Ico]
        intro a ha b hb hab
        have h1 := (ZMod.natCast_eq_natCast_iff' a b p).mp hab
        rw [Nat.mod_eq_of_lt (mem_Ico.mp ha).2, Nat.mod_eq_of_lt (mem_Ico.mp hb).2] at h1
        exact h1
    rw [← himg, prod_image]
    · exact ZMod.prod_Ico_one_prime p
    · intro a ha b hb hab
      have h1 := (ZMod.natCast_eq_natCast_iff' a b p).mp hab
      rw [Nat.mod_eq_of_lt (mem_Ico.mp ha).2, Nat.mod_eq_of_lt (mem_Ico.mp hb).2] at h1
      exact h1
  have hsplitU := prod_sdiff (f := fun x : ZMod p => x) hTU
  rw [hm, prod_singleton, hprodU] at hsplitU
  -- `∏ T = A`
  have hprodT : ∏ x ∈ T, x = ∏ k ∈ range p, g k := by
    rw [hT, prod_image hginj, ← prod_range_mul_prod_Ico g (show 2 ≤ p by omega)]
    simp [hg, hS, prod_range_succ]
  rw [hprodT] at hsplitU
  have hA := sq_prod (p := p) h4
  have hm2 : m * m = 1 := by
    have : (m * ∏ k ∈ range p, g k) ^ 2 = 1 := by rw [hsplitU]; ring
    rw [mul_pow, hg] at this
    simp only at this
    rw [hA, mul_one] at this
    rw [← sq]
    exact this
  rcases mul_self_eq_one_iff.mp hm2 with h1 | h1
  · apply hmT
    rw [hT, mem_image]
    refine ⟨p - 2, by rw [hS, mem_Ico]; omega, ?_⟩
    have := pair (p := p) 1 (by omega)
    rw [show p - 1 - 1 = p - 2 by omega] at this
    simp only [Nat.factorial_one, Nat.cast_one, one_mul] at this
    norm_num at this
    rw [h1]
    show (((p - 2).factorial : ℕ) : ZMod p) = 1
    exact this
  · apply hmT
    rw [hT, mem_image]
    refine ⟨p - 1, by rw [hS, mem_Ico]; omega, ?_⟩
    rw [h1]
    show (((p - 1).factorial : ℕ) : ZMod p) = -1
    exact ZMod.wilsons_lemma p

end OMA.S4bA212320

open OMA.S_oeis_a212320 in
theorem OMA.solution : OMA.R_oeis_a212320_R1.H1 := by
  intro n hn h4
  have hp : (pr n).Prime := Nat.prime_nth_prime _
  have : Fact (pr n).Prime := ⟨hp⟩
  have h5 : 5 ≤ pr n := by
    have hlt : Nat.nth Nat.Prime 2 < Nat.nth Nat.Prime (n - 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have h3 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
    unfold pr
    omega
  exact OMA.S4bA212320.main_lemma h4 h5

