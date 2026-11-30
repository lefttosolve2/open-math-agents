import OMAStatements.S_arxiv_2309_09918
import Mathlib

-- Problem: arXiv 2309.09918, Claim Clm1 (simple continued fractions of [2w, v, 2u])
-- Credit: @yhay81
-- Proof: closed forms numerator/denominator for continued fractions of length 2 to 5
-- (cf (a :: l) = (a N + D) / N when cf l = N / D); in each case every denominator has a fixed
-- sign under the case hypotheses (nlinarith), and the two fractions agree by cross-multiplying.

namespace OMA.PArxiv2309_09918

open OMA.S_arxiv_2309_09918

theorem cf_cons (a b : ℤ) (l : List ℤ) (N D : ℚ) (h : cf (b :: l) = N / D) (hN : N ≠ 0)
    (hD : D ≠ 0) : cf (a :: b :: l) = (a * N + D) / N := by
  rw [cf, h, one_div_div]; field_simp

theorem cf1 (a : ℤ) : cf [a] = (a : ℚ) / 1 := by simp [cf]

theorem cf2 (a b : ℤ) (hb : (b : ℚ) ≠ 0) : cf [a, b] = ((a : ℚ) * b + 1) / b := by
  rw [cf_cons a b [] (b : ℚ) 1 (cf1 b) hb one_ne_zero]

theorem cf3 (a b c : ℤ) (hc : (c : ℚ) ≠ 0) (h2 : (b : ℚ) * c + 1 ≠ 0) :
    cf [a, b, c] = ((a : ℚ) * (b * c + 1) + c) / (b * c + 1) :=
  cf_cons a b [c] _ _ (cf2 b c hc) h2 hc

theorem cf4 (a b c d : ℤ) (hd : (d : ℚ) ≠ 0) (h2 : (c : ℚ) * d + 1 ≠ 0)
    (h3 : (b : ℚ) * (c * d + 1) + d ≠ 0) :
    cf [a, b, c, d] = ((a : ℚ) * (b * (c * d + 1) + d) + (c * d + 1)) / (b * (c * d + 1) + d) :=
  cf_cons a b [c, d] _ _ (cf3 b c d hd h2) h3 h2

theorem cf5 (a b c d e : ℤ) (he : (e : ℚ) ≠ 0) (h2 : (d : ℚ) * e + 1 ≠ 0)
    (h3 : (c : ℚ) * (d * e + 1) + e ≠ 0)
    (h4 : (b : ℚ) * (c * (d * e + 1) + e) + (d * e + 1) ≠ 0) :
    cf [a, b, c, d, e] = ((a : ℚ) * (b * (c * (d * e + 1) + e) + (d * e + 1)) +
      (c * (d * e + 1) + e)) / (b * (c * (d * e + 1) + e) + (d * e + 1)) :=
  cf_cons a b [c, d, e] _ _ (cf4 b c d e he h2 h3) h4 h3

end OMA.PArxiv2309_09918

open OMA.S_arxiv_2309_09918 OMA.PArxiv2309_09918 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09918.main := by
  intro w v u hyp
  have hw1 : 1 ≤ w := by rcases hyp with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
  have hcase : (w = 1 ∧ u = -1) ∨ (2 ≤ w ∧ (u ≤ -2 ∨ 2 ≤ u)) := by
    rcases hyp with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · right; refine ⟨h1, ?_⟩; rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hwq : (1 : ℚ) ≤ w := by exact_mod_cast hw1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv hu
    exact ⟨rfl, fun x hx => by simp at hx; omega⟩
  · intro hv hu
    subst hv
    have hu2 : (u : ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, fun x hx => by simp at hx; omega⟩
    rw [cf3 _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)), cf2 _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    rw [div_eq_div_iff (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    push_cast
    ring
  · intro hv hu
    have hw' : w = 1 := by omega
    subst hu hw'
    have hvq : (v : ℚ) = v := rfl
    have hv2 : (2 : ℚ) ≤ v := by exact_mod_cast hv
    refine ⟨?_, fun x hx => by simp at hx; omega⟩
    rw [cf3 _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)), cf3 _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    rw [div_eq_div_iff (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    push_cast
    ring
  · intro hv hu
    have hv2 : (2 : ℚ) ≤ v := by exact_mod_cast hv
    have hu2 : (u : ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, fun x hx => by simp at hx; omega⟩
    rw [cf3 _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)), cf4 _ _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    rw [div_eq_div_iff (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    push_cast
    ring
  · intro hv hu
    subst hv
    have hu2 : (2 : ℚ) ≤ u := by exact_mod_cast hu
    have hw2 : 2 ≤ w := by rcases hcase with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have hw2q : (2 : ℚ) ≤ w := by exact_mod_cast hw2
    refine ⟨?_, fun x hx => by simp at hx; omega⟩
    rw [cf3 _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)), cf3 _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    rw [div_eq_div_iff (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    push_cast
    ring
  · intro hv hu
    subst hv
    have hu2 : (2 : ℚ) ≤ u := by exact_mod_cast hu
    have hw2 : 2 ≤ w := by rcases hcase with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have hw2q : (2 : ℚ) ≤ w := by exact_mod_cast hw2
    refine ⟨?_, fun x hx => by simp at hx; omega⟩
    rw [cf3 _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)), cf3 _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    rw [div_eq_div_iff (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    push_cast
    ring
  · intro hv hu
    have hv2 : (v : ℚ) ≤ -3 := by exact_mod_cast hv
    have hu2 : (2 : ℚ) ≤ u := by exact_mod_cast hu
    have hw2 : 2 ≤ w := by rcases hcase with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have hw2q : (2 : ℚ) ≤ w := by exact_mod_cast hw2
    refine ⟨?_, fun x hx => by simp at hx; omega⟩
    rw [cf3 _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)), cf5 _ _ _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    rw [div_eq_div_iff (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    push_cast
    ring
  · intro hv hu
    subst hv
    have hu2 : (u : ℚ) ≤ -2 := by exact_mod_cast hu
    have hw2 : 2 ≤ w := by rcases hcase with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have hw2q : (2 : ℚ) ≤ w := by exact_mod_cast hw2
    refine ⟨?_, fun x hx => by simp at hx; omega⟩
    rw [cf3 _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)), cf2 _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    rw [div_eq_div_iff (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    push_cast
    ring
  · intro hv hu
    have hw' : w = 1 := by omega
    subst hu hw'
    have hvq : (v : ℚ) = v := rfl
    have hv2 : (v : ℚ) ≤ -2 := by exact_mod_cast hv
    refine ⟨?_, fun x hx => by simp at hx; omega⟩
    rw [cf3 _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)), cf4 _ _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    rw [div_eq_div_iff (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    push_cast
    ring
  · intro hv hu
    have hv2 : (v : ℚ) ≤ -2 := by exact_mod_cast hv
    have hu2 : (u : ℚ) ≤ -2 := by exact_mod_cast hu
    have hw2 : 2 ≤ w := by rcases hcase with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have hw2q : (2 : ℚ) ≤ w := by exact_mod_cast hw2
    refine ⟨?_, fun x hx => by simp at hx; omega⟩
    rw [cf3 _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)), cf4 _ _ _ _ (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    rw [div_eq_div_iff (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith)) (by push_cast; first | exact ne_of_gt (by nlinarith) | exact ne_of_lt (by nlinarith))]
    push_cast
    ring

