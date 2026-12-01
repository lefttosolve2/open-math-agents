import OMAStatements.S_mo_98240
import Mathlib

open OMA.S_mo_98240

theorem Z_main (p : List ℝ) (hp : ∀ w ∈ p, 0 ≤ w) : ∀ m : ℕ,
    ∃ sampler : Sampler p.length, ∀ x : List ℕ, x.length = p.length →
      mass sampler x * p.sum ^ m = histogramMass m (p.zip x) := by
  induction p with
  | nil =>
    intro m
    refine ⟨.stop, fun x hx => ?_⟩
    rw [List.length_nil, List.length_eq_zero_iff] at hx
    subst hx
    cases m <;> simp [mass, histogramMass]
  | cons a rest ih =>
    intro m
    have ha : 0 ≤ a := hp a (by simp)
    have hrest : ∀ w ∈ rest, 0 ≤ w := fun w hw => hp w (by simp [hw])
    choose f hf using ih hrest
    have ht : 0 ≤ rest.sum := List.sum_nonneg hrest
    set t := rest.sum with ht_def
    set s := a + t with hs_def
    have hq : a / s ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg ha (by positivity)
      · exact div_le_one_of_le₀ (by linarith) (by positivity)
    have haq : a = a / s * s := by
      rcases eq_or_lt_of_le (show 0 ≤ s by positivity) with h | h
      · rw [← h]; simp; linarith
      · field_simp
    have htq : t = (1 - a / s) * s := by
      rw [sub_mul, ← haq]; ring
    refine ⟨.draw m ⟨a / s, hq⟩ (fun x0 => f (m - x0)), fun x hx => ?_⟩
    rcases x with _ | ⟨x0, xs⟩
    · simp at hx
    simp only [List.length_cons, add_left_inj] at hx
    have IH := hf (m - x0) xs hx
    simp only [mass, List.sum_cons, List.zip_cons_cons, histogramMass, List.map_cons,
      List.prod_cons] at IH ⊢
    rw [← ht_def, ← hs_def]
    generalize (List.map Prod.snd (rest.zip xs)).sum = S at IH ⊢
    generalize (List.map (fun b => b.1 ^ b.2 / (b.2.factorial : ℝ)) (rest.zip xs)).prod = P at IH ⊢
    generalize mass (f (m - x0)) xs = M at IH ⊢
    generalize a / s = q at haq htq ⊢
    rcases le_or_gt x0 m with h | h
    · rw [show s ^ m = s ^ x0 * s ^ (m - x0) by rw [← pow_add, Nat.add_sub_cancel' h]]
      have e : (m.choose x0 : ℝ) * q ^ x0 * (1 - q) ^ (m - x0) * M * (s ^ x0 * s ^ (m - x0)) =
          (m.choose x0 : ℝ) * (q * s) ^ x0 * (M * ((1 - q) * s) ^ (m - x0)) := by
        rw [mul_pow, mul_pow]; ring
      rw [e, ← haq, ← htq, IH]
      by_cases hS : S = m - x0
      · rw [if_pos hS, if_pos (by omega)]
        have hc := Nat.choose_mul_factorial_mul_factorial h
        rw [← hc]
        push_cast
        have h1 : (x0.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      · rw [if_neg hS, if_neg (by omega)]
        ring
    · rw [Nat.choose_eq_zero_of_lt h, if_neg (by omega)]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_98240.main := by
  intro n p hp hsum
  obtain ⟨sampler, hs⟩ := Z_main p hp n
  exact ⟨sampler, fun x hx => by rw [← hs x hx, hsum, one_pow, mul_one]⟩
