import OMAStatements.S_mo_346395
import Mathlib

/-!
Every homogeneous element `a` of positive degree is nilpotent, so `p * a = c • p` forces `c = 0`, and
`B p a = B (p * a) 1 = 0`. A nonzero `y` of top degree `m` also satisfies `B y a = B (y * a) 1 = 0`.
Since every element is a multiple of `1` plus homogeneous pieces of positive degree, `B p` and `B y` are
proportional; nondegeneracy then gives `p = λ • y ∈ 𝒜 m`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_346395.main := by
  intro k A _ _ _ _ 𝒜 _ B m p h0 hm htop hassoc hnd hp _ hr
  have hB1 : ∀ x a : A, B x a = B (x * a) 1 := by
    intro x a
    rw [hassoc, mul_one]
  have hbot : ∀ n : ℕ, m < n → ∀ z ∈ 𝒜 n, z = 0 := by
    intro n hn z hz
    rw [htop n hn] at hz
    exact (Submodule.mem_bot _).1 hz
  have hpa : ∀ n : ℕ, 0 < n → ∀ a ∈ 𝒜 n, B p a = 0 := by
    intro n hn a ha
    obtain ⟨c, hc⟩ := hr a
    have hpow : ∀ j : ℕ, p * a ^ j = c ^ j • p := by
      intro j
      induction j with
      | zero => rw [pow_zero, pow_zero, mul_one, one_smul]
      | succ j ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, hc, smul_smul, pow_succ]
    have hz : a ^ (m + 1) = 0 :=
      hbot ((m + 1) • n) (by rw [smul_eq_mul]; nlinarith) _ (SetLike.pow_mem_graded (m + 1) ha)
    have h1 : c ^ (m + 1) • p = 0 := by rw [← hpow, hz, mul_zero]
    have hc0 : c = 0 := by
      rcases smul_eq_zero.1 h1 with h | h
      · exact (pow_eq_zero_iff (Nat.succ_ne_zero m)).1 h
      · exact absurd h hp
    rw [hB1, hc, hc0, zero_smul]
    simp
  have hdec : ∀ b : A, ∃ c : k, ∀ x : A, (∀ n : ℕ, 0 < n → ∀ a ∈ 𝒜 n, B x a = 0) →
      B x b = c * B x 1 := by
    intro b
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => exact ⟨0, fun x _ => by simp⟩
    | @homogeneous i z =>
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi
        have hz : (z : A) ∈ Submodule.span k {(1 : A)} := by
          rw [← h0]
          exact z.2
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hz
        exact ⟨c, fun x _ => by rw [← hc, map_smul, smul_eq_mul]⟩
      · exact ⟨0, fun x hx => by rw [hx i hi _ z.2, zero_mul]⟩
    | add b b' hb hb' =>
      obtain ⟨c, hc⟩ := hb
      obtain ⟨c', hc'⟩ := hb'
      exact ⟨c + c', fun x hx => by rw [map_add, hc x hx, hc' x hx, add_mul]⟩
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hm
  have hyP : ∀ n : ℕ, 0 < n → ∀ a ∈ 𝒜 n, B y a = 0 := by
    intro n hn a ha
    rw [hB1, hbot (m + n) (by omega) _ (SetLike.mul_mem_graded hy ha)]
    simp
  have hy1 : B y 1 ≠ 0 := by
    intro h
    apply hy0
    apply hnd
    intro b
    obtain ⟨c, hc⟩ := hdec b
    rw [hc y hyP, h, mul_zero]
  have hdiff : p - (B p 1 / B y 1) • y = 0 := by
    apply hnd
    intro b
    obtain ⟨c, hc⟩ := hdec b
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hc p hpa, hc y hyP,
      smul_eq_mul]
    linear_combination -(c * B p 1) * mul_inv_cancel₀ hy1
  have hpe : p = (B p 1 / B y 1) • y := sub_eq_zero.1 hdiff
  rw [hpe]
  exact Submodule.smul_mem _ _ hy
