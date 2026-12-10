import OMAStatements.S_oeis_a198717

-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)

open OMA.S_oeis_a198717 Finset

def gg (L : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n+1, t => ((t:ℤ)*t+t+1) * gg L n t + (if t+2 < L then 2*((t:ℤ)+1) * gg L n (t+1) else 0) +
      (if t+3 < L then gg L n (t+2) else 0)

theorem ext_eq (L : ℕ) : ∀ n t a b, a < t+2 → b < t+2 → a ≠ b → extensions L n t a b = gg L n t := by
  intro n
  induction n with
  | zero => intro t a b _ _ _; simp [extensions, gg]
  | succ n ih =>
    intro t a b ha hb hab
    have hbo : b ∈ range (t+2) := mem_range.2 hb
    have hao : a ∈ range (t+2) := mem_range.2 ha
    simp only [extensions, gg]
    have s1 : ∑ y ∈ (range (t+2)).erase b, extensions L n t b y = ((t:ℤ)+1) * gg L n t := by
      rw [Finset.sum_congr rfl (g := fun _ => gg L n t)]
      · simp_all
      · grind
    have s2 : ∑ x ∈ ((range (t+2)).erase a).erase b, ∑ y ∈ ((range (t+2)).erase b).erase x, extensions L n t x y
        = (t:ℤ) * t * gg L n t := by
      rw [Finset.sum_congr rfl (g := fun _ => (t:ℤ) * gg L n t)]
      · rw [Finset.sum_const, Finset.card_erase_of_mem, Finset.card_erase_of_mem hao]
        · simp; ring
        · grind
      · intro x hx
        simp only [mem_erase, mem_range] at hx
        rw [Finset.sum_congr rfl (g := fun _ => gg L n t)]
        · simp_all
        · grind
    have s3 : ∑ y ∈ (range (t+2)).erase b, extensions L n (t+1) (t+2) y = ((t:ℤ)+1) * gg L n (t+1) := by
      rw [Finset.sum_congr rfl (g := fun _ => gg L n (t+1))]
      · simp_all
      · grind
    have s4 : ∑ x ∈ (range (t+2)).erase a, extensions L n (t+1) x (t+2) = ((t:ℤ)+1) * gg L n (t+1) := by
      rw [Finset.sum_congr rfl (g := fun _ => gg L n (t+1))]
      · simp_all
      · grind
    have s5 : ∀ c : ℤ, True := fun _ => trivial
    rw [s1, s2]
    by_cases h1 : t+2 < L
    · grind
    · grind

theorem gg_closed : ∀ n : ℕ,
120 * gg 7 n 0 = 44 * 1^n + 45 * 3^n + 20 * 7^n + 10 * 13^n + 1 * 31^n ∧
    24 * gg 7 n 1 = 9 * 3^n + 8 * 7^n + 6 * 13^n + 1 * 31^n ∧
    6 * gg 7 n 2 = 2 * 7^n + 3 * 13^n + 1 * 31^n ∧
    2 * gg 7 n 3 = 1 * 13^n + 1 * 31^n ∧
    1 * gg 7 n 4 = 1 * 31^n ∧
    1 * gg 7 n 5 = 1 * 31^n := by
  intro n
  induction n with
  | zero => simp [gg]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    simp only [one_pow] at h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [gg, pow_succ] <;> linarith


theorem seq_eq (m : ℕ) : 120 * OMA.S_oeis_a198717.sequence (m+1) = 44 + 45 * 3^m + 20 * 7^m + 10 * 13^m + 31^m := by
  have : OMA.S_oeis_a198717.sequence (m+1) = gg 7 m 0 := by
    show extensions 7 m 0 0 1 = _
    exact ext_eq 7 m 0 0 1 (by omega) (by omega) (by omega)
  rw [this]
  have := (gg_closed m).1
  simpa using this

theorem OMA.solution : type_of% @OMA.S_oeis_a198717.main := by
  have hs : ∀ m : ℕ, 120 * OMA.S_oeis_a198717.sequence (m+1) = 44 + 15*3^(m+1) + 20*7^m + 10*13^m + 31^m := by
    intro m
    have := seq_eq m
    rw [pow_succ]
    linarith
  refine ⟨hs, ?_⟩
  have s0 : OMA.S_oeis_a198717.sequence 0 = 0 := rfl
  have s1 : OMA.S_oeis_a198717.sequence 1 = 1 := by rfl
  have s2 : OMA.S_oeis_a198717.sequence 2 = 4 := by rfl
  have s3 : OMA.S_oeis_a198717.sequence 3 = 34 := by rfl
  have s4 : OMA.S_oeis_a198717.sequence 4 = 499 := by rfl
  have s5 : OMA.S_oeis_a198717.sequence 5 = 10507 := by rfl
  intro n
  rcases n with _ | _ | _ | _ | _ | _ | n
  · simp [delayed, numerator, s0]
  · simp [delayed, numerator, s0, s1]
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [delayed, numerator]
    have e : ∀ d, d ≤ 5 → d ≤ n + 6 := by intro d h; omega
    simp only [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), if_true]
    have h5 := hs (n+5)
    have h4 := hs (n+4)
    have h3 := hs (n+3)
    have h2 := hs (n+2)
    have h1 := hs (n+1)
    have h0 := hs n
    have e0 : n + 6 - 0 = (n+5)+1 := by omega
    have e1 : n + 6 - 1 = (n+4)+1 := by omega
    have e2 : n + 6 - 2 = (n+3)+1 := by omega
    have e3 : n + 6 - 3 = (n+2)+1 := by omega
    have e4 : n + 6 - 4 = (n+1)+1 := by omega
    have e5 : n + 6 - 5 = n+1 := by omega
    rw [e0, e1, e2, e3, e4, e5]
    have hz : (if n + 6 = 1 then (1:ℤ) else if n + 6 = 2 then -51 else if n + 6 = 3 then 732 else if n + 6 = 4 then -3517 else if n + 6 = 5 then 4419 else 0) = 0 := by rfl
    rw [hz]
    have : 120 * (OMA.S_oeis_a198717.sequence (n+5+1) - 55 * OMA.S_oeis_a198717.sequence (n+4+1) + 918 * OMA.S_oeis_a198717.sequence (n+3+1) - 5818 * OMA.S_oeis_a198717.sequence (n+2+1) + 13417 * OMA.S_oeis_a198717.sequence (n+1+1) - 8463 * OMA.S_oeis_a198717.sequence (n+1)) = 120 * 0 := by grind
    omega
