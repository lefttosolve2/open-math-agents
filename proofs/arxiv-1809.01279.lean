import OMAStatements.S_arxiv_1809_01279
import Mathlib

/-!
Everything is a comparison of exponents factor by factor. When `s i = s j` the reflected weights
are the original ones. Otherwise the weights at `i` become `w j k + shift`, those at `j` become
`w i k - shift`, and the others do not change; multiplying by the polynomial with exponents
`shift` adds `shift` back, which is harmless because `shift (w i k) (w j k) ≤ w i k` (if
`w i k = 0` then `w j k = 0` by hypothesis and the shift is zero).
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01279.main := by
  intro n d z _ s i j hij w hw T T' π
  have hji : j ≠ i := by
    intro h
    rw [h] at hij
    omega
  refine ⟨fun hs => ?_, fun hs => ⟨?_, ?_, fun a ha1 ha2 => ?_⟩⟩
  · funext a
    show OMA.S_arxiv_1809_01279.weightPolynomial z
        (OMA.S_arxiv_1809_01279.reflectedWeights s i j w a)
      = OMA.S_arxiv_1809_01279.weightPolynomial z (w a)
    congr 1
    funext k
    unfold OMA.S_arxiv_1809_01279.reflectedWeights
    rw [if_pos hs]
  · show OMA.S_arxiv_1809_01279.weightPolynomial z
        (OMA.S_arxiv_1809_01279.reflectedWeights s i j w i)
      = OMA.S_arxiv_1809_01279.weightPolynomial z (w j)
        * OMA.S_arxiv_1809_01279.weightPolynomial z
          (fun k => OMA.S_arxiv_1809_01279.shift (w i k) (w j k))
    unfold OMA.S_arxiv_1809_01279.weightPolynomial
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_add]
    congr 1
    unfold OMA.S_arxiv_1809_01279.reflectedWeights
    rw [if_neg hs, if_pos rfl]
  · show OMA.S_arxiv_1809_01279.weightPolynomial z
        (OMA.S_arxiv_1809_01279.reflectedWeights s i j w j)
        * OMA.S_arxiv_1809_01279.weightPolynomial z
          (fun k => OMA.S_arxiv_1809_01279.shift (w i k) (w j k))
      = OMA.S_arxiv_1809_01279.weightPolynomial z (w i)
    unfold OMA.S_arxiv_1809_01279.weightPolynomial
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_add]
    congr 1
    have hle : OMA.S_arxiv_1809_01279.shift (w i k) (w j k) ≤ w i k := by
      unfold OMA.S_arxiv_1809_01279.shift
      split_ifs with h0
      · exact Nat.zero_le _
      · by_contra hlt
        have h1 : w i k = 0 := by omega
        have h2 := hw hs k h1
        omega
    unfold OMA.S_arxiv_1809_01279.reflectedWeights
    rw [if_neg hs, if_neg hji, if_pos rfl]
    show w i k - OMA.S_arxiv_1809_01279.shift (w i k) (w j k)
        + OMA.S_arxiv_1809_01279.shift (w i k) (w j k) = w i k
    omega
  · show OMA.S_arxiv_1809_01279.weightPolynomial z
        (OMA.S_arxiv_1809_01279.reflectedWeights s i j w a)
      = OMA.S_arxiv_1809_01279.weightPolynomial z (w a)
    congr 1
    funext k
    unfold OMA.S_arxiv_1809_01279.reflectedWeights
    rw [if_neg hs, if_neg ha1, if_neg ha2]
