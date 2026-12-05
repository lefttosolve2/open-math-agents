import OMAStatements.S_arxiv_2209_04597
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2209.04597`: Vanishing sum over residues for pairwise coprime moduli

Rewrite each factor `if c ∣ j then (c : ℤ) - 1 else -1` as `(if c ∣ j then (c : ℤ) else 0) + (-1)`
and expand the product over `C` via `Finset.prod_add` into a sum over subsets `S ⊆ C`.

1. Swapping the sums over `j ∈ Finset.range d` and `S ∈ C.powerset`, pairwise coprimality
   implies that `∏ c ∈ S, (if c ∣ j then (c : ℤ) else 0)` equals `∏ c ∈ S, c` exactly when
   `∏ c ∈ S, c ∣ j`, and `0` otherwise.
2. Since each `c ∈ S` divides `d` and `S` is pairwise coprime, `m := ∏ c ∈ S, c` is positive
   and divides `d`, so there are exactly `d / m` multiples of `m` in `Finset.range d`,
   making the inner sum over `j` equal to `(d : ℤ)` independently of `S`.
3. Factoring out `(d : ℤ)` and recombining the alternating sum over `S ∈ C.powerset` yields
   `(d : ℤ) * ∏ c ∈ C, (1 + (-1)) = 0` because `C` is nonempty.
-/

namespace OMA.S_arxiv_2209_04597.ProofAux

private lemma prod_dvd_of_pairwise_coprime {S : Finset ℕ} {n : ℕ}
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) (hdvd : ∀ c ∈ S, c ∣ n) :
    (∏ c ∈ S, c) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime a (∏ c ∈ s, c) :=
      Nat.Coprime.prod_right fun c hc =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hc) (fun h => ha (h ▸ hc))
    have hcop_s : (s : Set ℕ).Pairwise Nat.Coprime :=
      hcop.mono (Finset.coe_subset.2 (Finset.subset_insert a s))
    exact hcop_a.mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s))
      (ih hcop_s fun c hc => hdvd c (Finset.mem_insert_of_mem hc))

private lemma prod_ite_dvd_eq {S : Finset ℕ} (hcop : (S : Set ℕ).Pairwise Nat.Coprime) (j : ℕ) :
    ∏ c ∈ S, (if c ∣ j then (c : ℤ) else 0) =
      if (∏ c ∈ S, c) ∣ j then ((∏ c ∈ S, c : ℕ) : ℤ) else 0 := by
  by_cases h : ∀ c ∈ S, c ∣ j
  · have hdvd : (∏ c ∈ S, c) ∣ j := prod_dvd_of_pairwise_coprime hcop h
    rw [if_pos hdvd, Finset.prod_natCast]
    exact Finset.prod_congr rfl fun c hc => if_pos (h c hc)
  · have hndvd : ¬ (∏ c ∈ S, c) ∣ j := fun hdvd =>
      h fun c hc => (Finset.dvd_prod_of_mem (fun x => x) hc).trans hdvd
    rw [if_neg hndvd]
    push Not at h
    rcases h with ⟨c, hc, hnc⟩
    exact Finset.prod_eq_zero hc (if_neg hnc)

private lemma sum_ite_dvd_range {m d : ℕ} (hm : 0 < m) (hmd : m ∣ d) :
    ∑ j ∈ Finset.range d, (if m ∣ j then (m : ℤ) else 0) = (d : ℤ) := by
  rcases hmd with ⟨q, rfl⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.range (m * q)).filter (m ∣ ·) = (Finset.range q).image (m * ·) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, k, rfl⟩
      exact ⟨k, lt_of_mul_lt_mul_left hj (Nat.zero_le m), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨mul_lt_mul_of_pos_left hk hm, k, rfl⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ hab => mul_left_cancel₀ hm.ne' hab),
    Finset.card_range, Nat.cast_mul, mul_comm]

private lemma main_proof : ∀ (C : Finset ℕ) (d : ℕ), C.Nonempty → (∀ c ∈ C, 0 < c) →
    (C : Set ℕ).Pairwise Nat.Coprime → 0 < d → (∀ c ∈ C, c ∣ d) →
    ∑ j ∈ Finset.range d, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) = 0 := by
  intro C d hC hpos hcop _ hdvd
  have hrewrite : ∀ j : ℕ,
      ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) =
        ∑ S ∈ C.powerset, (∏ c ∈ S, (if c ∣ j then (c : ℤ) else 0)) *
          ∏ _c ∈ C \ S, (-1 : ℤ) := by
    intro j
    have hsplit : ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) =
        ∏ c ∈ C, ((if c ∣ j then (c : ℤ) else 0) + (-1 : ℤ)) := by
      refine Finset.prod_congr rfl fun c _ => ?_
      split_ifs <;> ring
    rw [hsplit, Finset.prod_add]
  simp_rw [hrewrite]
  rw [Finset.sum_comm]
  have hterm : ∀ S ∈ C.powerset,
      ∑ j ∈ Finset.range d,
        (∏ c ∈ S, (if c ∣ j then (c : ℤ) else 0)) * (∏ _c ∈ C \ S, (-1 : ℤ)) =
      (d : ℤ) * ((∏ _c ∈ S, (1 : ℤ)) * ∏ _c ∈ C \ S, (-1 : ℤ)) := by
    intro S hS
    have hSC : S ⊆ C := Finset.mem_powerset.1 hS
    have hcopS : (S : Set ℕ).Pairwise Nat.Coprime := hcop.mono (Finset.coe_subset.2 hSC)
    have hposS : 0 < ∏ c ∈ S, c := Finset.prod_pos fun c hc => hpos c (hSC hc)
    have hdvdS : (∏ c ∈ S, c) ∣ d :=
      prod_dvd_of_pairwise_coprime hcopS fun c hc => hdvd c (hSC hc)
    rw [← Finset.sum_mul]
    simp_rw [prod_ite_dvd_eq hcopS]
    rw [sum_ite_dvd_range hposS hdvdS, Finset.prod_const_one, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Finset.prod_add (fun _ => (1 : ℤ)) (fun _ => (-1 : ℤ)) C]
  rcases hC with ⟨c₀, hc₀⟩
  rw [Finset.prod_eq_zero hc₀ (by norm_num : (1 : ℤ) + (-1 : ℤ) = 0), mul_zero]

end OMA.S_arxiv_2209_04597.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597.main :=
  OMA.S_arxiv_2209_04597.ProofAux.main_proof
