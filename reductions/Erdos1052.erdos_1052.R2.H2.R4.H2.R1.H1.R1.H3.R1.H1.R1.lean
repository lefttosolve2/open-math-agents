import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H3_R1

/-! Extracting a squarefree expansion using ordinary and marked multiplicative tests. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H3_R1_H1_R1

-- Expand positive odd-prime surpluses in descending order. The residual
-- denominator has no prime factor among the expanded primes.
def H1 : Prop :=
  ∀ c x : ℕ, 0 < c → 0 < x →
    ∃ (s : Finset ℕ) (e : ℕ → ℕ) (a d : ℕ), 0 < d ∧
      (∀ q ∈ s, Nat.Prime q ∧ 3 ≤ q ∧ 0 < e q ∧ ¬ q ∣ d) ∧
      x * d * (∏ q ∈ s, (1+q)^(e q)) = c * 2^a * ∏ q ∈ s, q^(e q)

-- Saturate the successor bound on a prescribed finite prime set.
def H2 : Prop :=
  ∀ (s : Finset ℕ) (d : ℕ), 0 < d →
    (∀ q ∈ s, Nat.Prime q ∧ 3 ≤ q ∧ ¬ q ∣ d) →
    ∃ f : ℕ →* ℕ, f 2 = 2 ∧ (∀ n, n ≤ f n) ∧
      (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1+q)) ∧
      f d = d ∧ ∀ q ∈ s, f q = f (1+q)

-- The marked analogue counts expansions at one chosen prime.
def H3 : Prop :=
  ∀ (s : Finset ℕ) (d r : ℕ), 0 < d →
    (∀ q ∈ s, Nat.Prime q ∧ 3 ≤ q ∧ ¬ q ∣ d) →
    ∃ g : ℕ →* ℕ, g 2 = 1 ∧ (∀ n, 0 < n → 0 < g n) ∧
      (∀ q, Nat.Prime q → 3 ≤ q → g q ≤ (if q = r then 2 else 1) * g (1+q)) ∧
      g d = 1 ∧ ∀ q ∈ s, g q = (if q = r then 2 else 1) * g (1+q)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H3_R1.H1 := by
  intro expand ordinary marked c x hc hx hf hg
  obtain ⟨s,e,a,d,hd,hs,he⟩ := expand c x hc hx
  have hset := fun q (hq : q ∈ s) =>
    And.intro (hs q hq).1 (And.intro (hs q hq).2.1 (hs q hq).2.2.2)
  have eval (f : ℕ →* ℕ) (w : ℕ → ℕ) (pos : ∀ n, 0 < n → 0 < f n)
      (sat : ∀ q ∈ s, f q = w q * f (1+q)) :
      f x * f d = f c * f 2 ^ a * ∏ q ∈ s, w q ^ e q := by
    have h := congrArg f he
    simp only [map_mul, map_prod, map_pow] at h
    have hr : (∏ q ∈ s, f q ^ e q) =
        (∏ q ∈ s, w q ^ e q) * ∏ q ∈ s, f (1+q) ^ e q := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun q hq => by rw [sat q hq, mul_pow]
    rw [hr, ← mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun q _ =>
      pow_pos (pos _ (by omega)) _) h
  obtain ⟨f,f2,flow,ftest,fd,fs⟩ := ordinary s d hd hset
  have h := eval f (fun _ => 1) (fun n hn => hn.trans_le (flow n))
    (fun q hq => by simpa using fs q hq)
  simp [fd,f2] at h
  have bound := hf f f2 flow ftest
  have hsize : 2^a ≤ 2*d*x := by
    apply Nat.le_of_mul_le_mul_left _ (hc.trans_le (flow c))
    calc
      f c * 2^a = f x * d := h.symm
      _ ≤ (2 * f c * x) * d := Nat.mul_le_mul_right _ bound
      _ = _ := by ring
  have once (r : ℕ) (hr : r ∈ s) : e r = 1 := by
    obtain ⟨g,g2,gpos,gtest,gd,gs⟩ := marked s d r hd hset
    have h := eval g (fun q => if q = r then 2 else 1) gpos gs
    have prod : (∏ q ∈ s, (if q = r then 2 else 1 : ℕ) ^ e q) = 2 ^ e r := by
      rw [Finset.prod_eq_single r]
      · simp
      · intro b _ hb
        simp [hb]
      · simp [hr]
    rw [prod,gd,g2] at h
    simp only [mul_one,one_pow] at h
    have hb := hg r g g2 gpos gtest
    have hp : 2 ^ e r ≤ 2 := by
      apply Nat.le_of_mul_le_mul_left _ (gpos c hc)
      rw [← h, Nat.mul_comm]
      exact hb
    have hl := (hs r hr).2.2.1
    by_contra hn
    have hh := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ e r by omega)
    omega
  refine ⟨s,a,d,hd,fun q hq => ⟨(hs q hq).1,(hs q hq).2.1⟩,?_,hsize⟩
  simpa [Finset.prod_congr rfl (fun q hq => congrArg (fun n => (1+q)^n) (once q hq)),
    Finset.prod_congr rfl (fun q hq => congrArg (fun n => q^n) (once q hq)), id_def] using he

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H3_R1_H1_R1
