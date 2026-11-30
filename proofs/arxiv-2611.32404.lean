import OMAStatements.S_arxiv_2611_32404
import Mathlib

/-!
arxiv-2611.32404: the deformed ((p,q)-) Gauss binomial formula, item (iii) of the lemma on deformed
powers in arXiv 2611.32404 (Lankpetre, Aremua, Bukweli Kyemba).

Proof. Write `p = φ₁`, `q = φ₂`. Define `G n k` by the (p,q)-Pascal recursion
`G (n+1) (k+1) = p^(k+1) G n (k+1) + q^(n-k) G n k`, `G n 0 = 1`, `G 0 (k+1) = 0`.
Then `G n k = 0` for `k > n`, and `G (k+m) k * ([k]! [m]!) = [k+m]!` by induction, using
`[k+m+2] = p^(k+1) [m+1] + q^(m+1) [k+1]`; hence `G n k` is the deformed binomial for `k ≤ n`.
The coefficients `d n k = (-1)^k G n k p^C(n-k,2) q^C(k,2)` satisfy
`d (n+1) (k+1) = p^n d n (k+1) - q^n d n k`, and
`(1 ⊖ b)^(n+1) = (1 ⊖ b)^n (p^n - q^n b)`, so the formula follows by induction on `n`.

AI-assisted (Claude). Credit: @timlantin.
-/

namespace OMA.P32404

open Finset OMA.S_arxiv_2611_32404

noncomputable def G (p q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => p ^ (k + 1) * G p q n (k + 1) + q ^ (n - k) * G p q n k

lemma G_succ (p q : ℝ) (n k : ℕ) :
    G p q (n + 1) (k + 1) = p ^ (k + 1) * G p q n (k + 1) + q ^ (n - k) * G p q n k := by
  rw [G]

lemma G_lt (p q : ℝ) : ∀ n k, n < k → G p q n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k h
    cases k with
    | zero => omega
    | succ k => simp [G]
  | succ n ih =>
    intro k h
    cases k with
    | zero => omega
    | succ k => simp [G, ih (k + 1) (by omega), ih k (by omega)]

lemma G_self (p q : ℝ) : ∀ n, G p q n n = 1 := by
  intro n
  induction n with
  | zero => simp [G]
  | succ n ih => simp [G, G_lt p q n (n + 1) (by omega), ih]

lemma G_zero (p q : ℝ) (n : ℕ) : G p q n 0 = 1 := by
  cases n <;> simp [G]

lemma choose2 (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  show (n + 1).choose (1 + 1) = _
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
  ring

/-- the coefficient of `b^k`. -/
noncomputable def d (p q : ℝ) (n k : ℕ) : ℝ :=
  (-1) ^ k * G p q n k * p ^ ((n - k).choose 2) * q ^ (k.choose 2)

lemma d_rec (p q : ℝ) (n k : ℕ) :
    d p q (n + 1) (k + 1) = p ^ n * d p q n (k + 1) - q ^ n * d p q n k := by
  unfold d
  rcases lt_trichotomy k n with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
    have e1 : k + 1 + m + 1 - (k + 1) = m + 1 := by omega
    have e2 : k + 1 + m - (k + 1) = m := by omega
    have e3 : k + 1 + m - k = m + 1 := by omega
    rw [e1, e2, e3, choose2 m, choose2 k]
    simp only [G]
    rw [e3]
    ring
  · subst h
    have e1 : k + 1 - (k + 1) = 0 := by omega
    have e2 : k - (k + 1) = 0 := by omega
    rw [e1, e2, Nat.sub_self, choose2 k]
    simp only [G]
    rw [Nat.sub_self, G_lt p q k (k + 1) (by omega)]
    ring
  · simp only [G]
    rw [G_lt p q n (k + 1) (by omega), G_lt p q n k h]
    ring

lemma d_zero (p q : ℝ) (n : ℕ) : d p q (n + 1) 0 = p ^ n * d p q n 0 := by
  unfold d
  simp only [G_zero, Nat.sub_zero, choose2 n]
  ring

lemma sum_step (p q b : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 2), d p q (n + 1) k * b ^ k =
      (p ^ n - q ^ n * b) * ∑ k ∈ range (n + 1), d p q n k * b ^ k := by
  have hz : d p q n (n + 1) = 0 := by
    unfold d
    rw [G_lt p q n (n + 1) (by omega)]
    ring
  rw [Finset.sum_range_succ' _ (n + 1)]
  have h1 : ∑ k ∈ range (n + 1), d p q (n + 1) (k + 1) * b ^ (k + 1) =
      p ^ n * ∑ k ∈ range (n + 1), d p q n (k + 1) * b ^ (k + 1) -
        q ^ n * b * ∑ k ∈ range (n + 1), d p q n k * b ^ k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [d_rec]
    ring
  have h2 : ∑ k ∈ range (n + 1), d p q n k * b ^ k =
      ∑ k ∈ range n, d p q n (k + 1) * b ^ (k + 1) + d p q n 0 * b ^ 0 :=
    Finset.sum_range_succ' _ n
  have h3 : ∑ k ∈ range (n + 1), d p q n (k + 1) * b ^ (k + 1) =
      ∑ k ∈ range n, d p q n (k + 1) * b ^ (k + 1) := by
    rw [Finset.sum_range_succ, hz]
    ring
  rw [h1, h3, d_zero]
  rw [h2]
  ring

lemma pow_step (p q b : ℝ) (hp : p ≠ 0) (n : ℕ) :
    powMinus p q (n + 1) b = (p ^ n - q ^ n * b) * powMinus p q n b := by
  unfold powMinus
  rw [Finset.prod_range_succ, choose2 n, pow_add, div_pow]
  have : p ^ n ≠ 0 := pow_ne_zero n hp
  field_simp
  ring

lemma pow_eq (p q b : ℝ) (hp : p ≠ 0) (n : ℕ) :
    powMinus p q n b = ∑ k ∈ range (n + 1), d p q n k * b ^ k := by
  induction n with
  | zero => simp [powMinus, d, G]
  | succ n ih => rw [pow_step p q b hp, sum_step, ih]

lemma G_fact (p q : ℝ) (r : ℕ → ℝ)
    (hr : ∀ k m : ℕ, r (k + m + 2) = p ^ (k + 1) * r (m + 1) + q ^ (m + 1) * r (k + 1)) :
    ∀ n k m, k + m = n → G p q n k * (rFact r k * rFact r m) = rFact r n := by
  intro n
  induction n with
  | zero =>
    intro k m h
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := by omega
    simp [G, rFact]
  | succ n ih =>
    intro k m h
    cases k with
    | zero =>
      obtain rfl : m = n + 1 := by omega
      simp [G, rFact]
    | succ k =>
      cases m with
      | zero =>
        obtain rfl : k = n := by omega
        rw [G_self]
        simp [rFact]
      | succ m =>
        obtain rfl : n = k + m + 1 := by omega
        have i1 := ih (k + 1) m (by omega)
        have i2 := ih k (m + 1) (by omega)
        have e : k + m + 1 - k = m + 1 := by omega
        have f1 : rFact r (k + 1) = rFact r k * r (k + 1) := Finset.prod_range_succ _ _
        have f2 : rFact r (m + 1) = rFact r m * r (m + 1) := Finset.prod_range_succ _ _
        have f3 : rFact r (k + m + 1 + 1) = rFact r (k + m + 1) * r (k + m + 2) :=
          Finset.prod_range_succ _ _
        rw [G_succ, e, f3, hr k m]
        rw [f1] at i1 ⊢
        rw [f2] at i2 ⊢
        linear_combination p ^ (k + 1) * r (m + 1) * i1 + q ^ (m + 1) * r (k + 1) * i2

end OMA.P32404

open Finset OMA.S_arxiv_2611_32404 OMA.P32404 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32404.main := by
  intro p q r hq hpq hr n b
  have hp : p ≠ 0 := (hq.trans hpq).ne'
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hpq.ne'
  have hrne : ∀ j, r (j + 1) ≠ 0 := by
    intro j
    rw [hr]
    have : q ^ (j + 1) < p ^ (j + 1) := pow_lt_pow_left₀ hpq hq.le (by omega)
    exact div_ne_zero (sub_ne_zero.mpr this.ne') hd
  have hF : ∀ m, rFact r m ≠ 0 := fun m => Finset.prod_ne_zero_iff.mpr fun j _ => hrne j
  have hrec : ∀ k m : ℕ, r (k + m + 2) = p ^ (k + 1) * r (m + 1) + q ^ (m + 1) * r (k + 1) := by
    intro k m
    rw [hr, hr, hr]
    field_simp
    ring
  rw [pow_eq p q b hp]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  have hG : G p q n k = rBinom r n k := by
    unfold rBinom
    rw [eq_div_iff (mul_ne_zero (hF k) (hF (n - k)))]
    exact G_fact p q r hrec n k (n - k) (by omega)
  unfold d
  rw [hG]
