import OMAStatements.S_mo_287690

namespace OMA.Helper287690
open OMA.S_mo_287690

theorem det {step : List (ℝ × ℝ) → (ℝ × ℝ) ⊕ ℝ} {g : ℝ → ℝ} {h : List (ℝ × ℝ)} {p p' : ℝ × ℝ}
    (h1 : Returns step g h p) (h2 : Returns step g h p') : p = p' := by
  induction h1 generalizing p' with
  | done hs =>
    cases h2 with
    | done hs' => rw [hs] at hs'; exact Sum.inl_injective hs'
    | query hs' _ => rw [hs] at hs'; cases hs'
  | query hs _ ih =>
    cases h2 with
    | done hs' => rw [hs] at hs'; cases hs'
    | query hs' hr =>
      rw [hs] at hs'
      cases hs'
      exact ih hr

theorem fin {step : List (ℝ × ℝ) → (ℝ × ℝ) ⊕ ℝ} {g : ℝ → ℝ} {h : List (ℝ × ℝ)} {p : ℝ × ℝ}
    (h1 : Returns step g h p) : ∃ S : Finset ℝ, ∀ g' : ℝ → ℝ, (∀ q ∈ S, g' q = g q) →
      Returns step g' h p := by
  induction h1 with
  | done hs => exact ⟨∅, fun g' _ => Returns.done hs⟩
  | @query h p q hs _ ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨insert q S, fun g' hg => ?_⟩
    have hq : g' q = g q := hg q (Finset.mem_insert_self _ _)
    refine Returns.query hs ?_
    rw [hq]
    exact hS g' (fun r hr => hg r (Finset.mem_insert_of_mem hr))

end OMA.Helper287690

open OMA.S_mo_287690 OMA.Helper287690 in
theorem OMA.solution : type_of% @OMA.S_mo_287690.main := by
  intro ε hε ⟨step, hstep⟩
  obtain ⟨p, hR, _⟩ := hstep (fun _ => 0)
  obtain ⟨S, hS⟩ := fin hR
  set a := p.1
  set b := p.2
  set k : ℝ := if 0 ≤ a then -1 else 1 with hkdef
  have hk2 : k * k = 1 := by rw [hkdef]; split_ifs <;> norm_num
  have habsk : |k| = 1 := by rw [hkdef]; split_ifs <;> norm_num
  have hka : k * a ≤ 0 := by rw [hkdef]; split_ifs with h <;> linarith
  have hkb : k * b ≤ |b| := by
    have : |k * b| = |b| := by rw [abs_mul, habsk, one_mul]
    rw [← this]; exact le_abs_self _
  let g' : ℝ → ℝ := fun y => if y ∈ S then 0 else k * y
  obtain ⟨p', hR', hbound⟩ := hstep g'
  have hR2 : Returns step g' [] p := hS g' (fun q hq => by simp [g', hq])
  have hpp : p' = p := det hR' hR2
  subst hpp
  set C : ℝ := ∑ q ∈ S, |q| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have heb : ErrorBound g' k 0 C := by
    intro x hx
    by_cases h : k * x + 0 ∈ S
    · have : g' (k * x + 0) = 0 := by simp only [g', h, if_true]
      rw [this, sub_zero]
      have h1 : |x| = |k * x + 0| := by rw [add_zero, abs_mul, habsk, one_mul]
      rw [h1]
      exact Finset.single_le_sum (f := fun q => |q|) (fun _ _ => abs_nonneg _) h
    · have : g' (k * x + 0) = x := by
        simp only [g', h, if_false]
        rw [add_zero, ← mul_assoc, hk2, one_mul]
      rw [this, sub_self, abs_zero]; exact hC0
  have hb2 := hbound k 0 C heb
  set x0 : ℝ := C + ε + |b| + 1 with hx0
  have hx0pos : 0 < x0 := by have := abs_nonneg b; linarith
  have key := hb2 x0 hx0pos
  by_cases h : a * x0 + b ∈ S
  · have : g' (a * x0 + b) = 0 := by simp only [g', h, if_true]
    rw [this, sub_zero, abs_of_pos hx0pos] at key
    have := abs_nonneg b
    linarith
  · have : g' (a * x0 + b) = k * (a * x0 + b) := by simp only [g', h, if_false]
    rw [this] at key
    have h3 := le_abs_self (x0 - k * (a * x0 + b))
    have h4 := mul_nonneg (neg_nonneg.mpr hka) hx0pos.le
    nlinarith
