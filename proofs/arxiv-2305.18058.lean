import OMAStatements.S_arxiv_2305_18058
open Finset

theorem OMA.mom_2305 (n : ℕ) :
    (∑ t ∈ range (n+1), (n.choose t : ℤ)) = 2^n ∧
    2 * (∑ t ∈ range (n+1), (n.choose t : ℤ) * t) = n * 2^n ∧
    4 * (∑ t ∈ range (n+1), (n.choose t : ℤ) * t^2) = n * (n+1) * 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e : ∀ f : ℕ → ℤ, (∑ t ∈ range (n+2), ((n+1).choose t : ℤ) * f t) =
        (∑ t ∈ range (n+1), (n.choose t : ℤ) * f t) + ∑ t ∈ range (n+1), (n.choose t : ℤ) * f (t+1) := by
      intro f
      simpa using Finset.sum_choose_succ_mul (fun i _ => f i) n
    have a0 := e (fun _ => 1)
    have a1 := e (fun t => (t:ℤ))
    have a2 := e (fun t => (t:ℤ)^2)
    simp only [mul_one] at a0
    have s1 : (∑ t ∈ range (n+1), (n.choose t : ℤ) * ((t+1 : ℕ):ℤ)) = (∑ t ∈ range (n+1), (n.choose t : ℤ) * t) + ∑ t ∈ range (n+1), (n.choose t : ℤ) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun t _ => ?_; push_cast; ring
    have s2 : (∑ t ∈ range (n+1), (n.choose t : ℤ) * ((t+1 : ℕ):ℤ)^2) = (∑ t ∈ range (n+1), (n.choose t : ℤ) * t^2) + 2*(∑ t ∈ range (n+1), (n.choose t : ℤ) * t) + ∑ t ∈ range (n+1), (n.choose t : ℤ) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; refine sum_congr rfl fun t _ => ?_; push_cast; ring
    rw [s1] at a1
    rw [s2] at a2
    refine ⟨?_, ?_, ?_⟩
    · rw [a0, h0]; ring
    · rw [a1, h0]; push_cast; rw [pow_succ]; nlinarith [h1]
    · rw [a2, h0]; push_cast; rw [pow_succ]; nlinarith [h1, h2]

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_18058.main := by
  intro g hg
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set n := 2 * (m+1) + 1 with hn
  obtain ⟨h0, h1, h2⟩ := OMA.mom_2305 n
  let h : ℕ → ℤ := fun t => ((m+1+1 : ℤ) - t) * ((m+1 : ℤ) - t) * (n.choose t : ℤ)
  have F : ∑ t ∈ range (n+1), h t = (m+1) * 4^(m+1) := by
    have : ∑ t ∈ range (n+1), h t = ((m+1+1)*(m+1) : ℤ) * (∑ t ∈ range (n+1), (n.choose t : ℤ))
        - (2*(m+1)+1) * (∑ t ∈ range (n+1), (n.choose t : ℤ) * t) + ∑ t ∈ range (n+1), (n.choose t : ℤ) * t^2 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_; simp only [h]; ring
    rw [this]
    have e4 : (2:ℤ)^n = 8 * 4^m := by
      rw [hn, show 2*(m+1)+1 = 2*m+3 by ring, pow_add, pow_mul]; norm_num; ring
    have hc : (n:ℤ) = 2*(m+1)+1 := by rw [hn]; push_cast; ring
    rw [hc, e4] at h1 h2
    rw [e4] at h0
    set P : ℤ := 4^m
    have s1 : (∑ t ∈ range (n+1), (n.choose t : ℤ) * t) = (2*(m+1)+1) * (4*P) := by linarith
    have s2 : (∑ t ∈ range (n+1), (n.choose t : ℤ) * t^2) = (2*(m+1)+1) * (2*(m+1)+1+1) * (2*P) := by linarith
    rw [h0, s1, s2, pow_succ]; ring
  have hsym : ∀ x, x ≤ n → h (n - x) = h x := by
    intro x hx
    simp only [h]
    rw [Nat.choose_symm hx]
    have : ((n - x : ℕ) : ℤ) = n - x := by push_cast [hx]; ring
    rw [this, hn]; push_cast; ring
  have hsplit : ∑ t ∈ range (n+1), h t = 2 * ∑ t ∈ range (m+1), h t := by
    have hn' : n + 1 = (m+2) + (m+2) := by omega
    rw [hn', sum_range_add]
    have up : ∑ x ∈ range (m+2), h (m+2+x) = ∑ x ∈ range (m+2), h x := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun x hx => ?_
      have := mem_range.1 hx
      have e : m + 2 + (m + 2 - 1 - x) = n - x := by omega
      rw [e]; exact hsym x (by omega)
    rw [up, sum_range_succ]
    have : h (m+1) = 0 := by simp [h]
    rw [this]; ring
  have key : ∀ t ∈ range (m+1), h t = 2 * (((m+1+1-t).choose 2 * n.choose t : ℕ) : ℤ) := by
    intro t ht
    have := mem_range.1 ht
    obtain ⟨k, hk⟩ : ∃ k, m = t + k := ⟨m - t, by omega⟩
    subst hk
    have e : t + k + 1 + 1 - t = k + 2 := by omega
    rw [e, Nat.choose_two_right]
    have h3 : (((k+2)*(k+2-1)/2 : ℕ) : ℤ) * 2 = (k+2)*(k+1) := by
      have h2 : (k+2)*(k+1) = 2 * ((k+2)*(k+1)/2) := by
        rw [Nat.mul_div_cancel']; rw [mul_comm]; exact (Nat.even_mul_succ_self (k+1)).two_dvd
      have : (k+2-1) = k+1 := rfl
      rw [this]; exact_mod_cast (by omega : (k+2)*(k+1)/2*2 = (k+2)*(k+1))
    generalize (k+2)*(k+2-1)/2 = c at h3 ⊢
    simp only [h]
    push_cast at h3 ⊢
    nlinarith [h3]
  rw [sum_congr rfl key, ← mul_sum] at hsplit
  have : (∑ t ∈ range (m+1), (((m+1+1-t).choose 2 * n.choose t : ℕ) : ℤ)) = ((m+1) * 4^m : ℕ) := by
    have : (4:ℤ)^(m+1) = 4 * 4^m := by ring
    rw [F, this] at hsplit
    push_cast at hsplit ⊢
    linarith
  exact_mod_cast this
