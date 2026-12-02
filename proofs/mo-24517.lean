import OMAStatements.S_mo_24517
import Mathlib

namespace OMA.W259

open Finset

noncomputable def L (h : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n + 1), ((2 * (j : ℝ)) - n) * h j

lemma L_succ (h : ℕ → ℝ) (n : ℕ) :
    L h (n + 1) = L h n - ∑ j ∈ range (n + 1), h j + (n + 1) * h (n + 1) := by
  unfold L
  rw [sum_range_succ _ (n + 1)]
  have : ∑ j ∈ range (n + 1), ((2 * (j : ℝ)) - ((n + 1 : ℕ) : ℝ)) * h j =
      ∑ j ∈ range (n + 1), ((2 * (j : ℝ)) - n) * h j - ∑ j ∈ range (n + 1), h j := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    push_cast; ring
  rw [this]
  push_cast; ring

lemma sum_lin (a b : ℝ) (m : ℕ) :
    ∑ j ∈ range m, (a * (j : ℝ) + b) = a * m * (m - 1) / 2 + b * m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma L_lin (a b : ℝ) (n : ℕ) :
    L (fun j => a * (j : ℝ) + b) n = a * n * (n + 1) * (n + 2) / 6 := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    rw [L_succ, ih, sum_lin]
    push_cast; ring

noncomputable def G (g : ℕ → ℝ) (m : ℕ) : ℝ := ∑ j ∈ range m, g j

lemma L_abel (g : ℕ → ℝ) (n : ℕ) :
    L g n = n * G g (n + 1) - 2 * ∑ j ∈ range n, G g (j + 1) := by
  induction n with
  | zero => simp [L, G]
  | succ n ih =>
    have : G g (n + 1 + 1) = G g (n + 1) + g (n + 1) := by
      unfold G; rw [sum_range_succ]
    have h2 : ∑ j ∈ range (n + 1), g j = G g (n + 1) := rfl
    rw [L_succ, ih, h2, sum_range_succ (fun j => G g (j + 1)) n, this]
    push_cast; ring

lemma L_add (h1 h2 : ℕ → ℝ) (n : ℕ) : L (fun j => h1 j + h2 j) n = L h1 n + L h2 n := by
  unfold L; rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; ring

lemma window (e : ℕ → ℝ) (q : ℕ) (he : ∀ j, e (j + q) = e j) (m : ℕ) :
    ∑ j ∈ range q, e (m + j) = ∑ j ∈ range q, e j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := sum_range_succ (fun j => e (m + j)) q
    have h2 := sum_range_succ' (fun j => e (m + j)) q
    have h3 : ∀ j, e (m + (j + 1)) = e (m + 1 + j) := fun j => by congr 1; ring
    simp only [h3, add_zero] at h2
    rw [← ih]
    have : e (m + q) = e m := he m
    linarith

lemma G_period (g : ℕ → ℝ) (q : ℕ) (hg : ∀ j, g (j + q) = g j)
    (h0 : ∑ j ∈ range q, g j = 0) (m : ℕ) : G g (m + q) = G g m := by
  unfold G
  rw [sum_range_add, window g q hg m, h0, add_zero]

lemma G_bound (g : ℕ → ℝ) (q : ℕ) (hg : ∀ j, g (j + q) = g j)
    (h0 : ∑ j ∈ range q, g j = 0) (hb : ∀ j, |g j| ≤ 1) (hq : 0 < q) (m : ℕ) : |G g m| ≤ q := by
  have key : ∀ t r, G g (r + q * t) = G g r := by
    intro t r
    induction t with
    | zero => simp
    | succ t ih => rw [mul_add, mul_one, ← add_assoc, G_period g q hg h0, ih]
  rw [← Nat.mod_add_div m q, key]
  have hr : m % q < q := Nat.mod_lt _ hq
  unfold G
  calc |∑ j ∈ range (m % q), g j| ≤ ∑ j ∈ range (m % q), |g j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (m % q), (1:ℝ) := sum_le_sum (fun j _ => hb j)
    _ = (m % q : ℕ) := by simp
    _ ≤ q := by exact_mod_cast hr.le

end OMA.W259

open Finset OMA.W259 in
theorem OMA.solution : type_of% @OMA.S_mo_24517.main := by
  intro a b
  set q := a.den with hq
  have hqpos : (0:ℝ) < q := by exact_mod_cast a.den_pos
  let e : ℕ → ℝ := fun j => (OMA.S_mo_24517.f a b j : ℝ) - ((a:ℝ) * j + b)
  have he : ∀ j, e (j + q) = e j := by
    intro j
    simp only [e, OMA.S_mo_24517.f]
    have : (a:ℝ) * ((j + q : ℕ) : ℝ) + b = ((a:ℝ) * j + b) + (a.num : ℤ) := by
      have h := Rat.mul_den_eq_num a
      have h' : (a:ℝ) * (a.den : ℝ) = (a.num : ℝ) := by exact_mod_cast h
      push_cast; rw [← h']; ring
    rw [this, round_add_intCast]
    push_cast; ring
  have heb : ∀ j, |e j| ≤ 1 / 2 := by
    intro j
    simp only [e, OMA.S_mo_24517.f]
    rw [abs_sub_comm]
    exact abs_sub_round _
  set μ : ℝ := (∑ j ∈ range q, e j) / q with hμ
  have hμb : |μ| ≤ 1 / 2 := by
    rw [hμ, abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
    calc |∑ j ∈ range q, e j| ≤ ∑ j ∈ range q, |e j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range q, (1/2:ℝ) := sum_le_sum (fun j _ => heb j)
      _ = 1 / 2 * q := by simp; ring
  let g : ℕ → ℝ := fun j => e j - μ
  have hg : ∀ j, g (j + q) = g j := fun j => by simp only [g, he]
  have h0 : ∑ j ∈ range q, g j = 0 := by
    simp only [g]
    rw [sum_sub_distrib, hμ]
    simp
    field_simp
    ring
  have hgb : ∀ j, |g j| ≤ 1 := by
    intro j
    calc |g j| ≤ |e j| + |μ| := abs_sub _ _
      _ ≤ 1 := by linarith [heb j]
  refine ⟨3 * q, fun n => ?_⟩
  have hS : OMA.S_mo_24517.S a b n = L (fun j => (OMA.S_mo_24517.f a b j : ℝ)) n := by
    unfold OMA.S_mo_24517.S L
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    have hk' : k ≤ n := by omega
    have : n + 1 - 1 - k = n - k := by omega
    rw [this, Nat.sub_sub_self hk']
    push_cast [Nat.cast_sub hk']
    ring
  have hdec : (fun j => (OMA.S_mo_24517.f a b j : ℝ)) =
      fun j => ((a:ℝ) * j + (b + μ)) + g j := by
    funext j; simp only [g, e]; ring
  rw [hS, hdec, L_add, L_lin, L_abel]
  have hG : ∀ m, |G g m| ≤ q := G_bound g q hg h0 hgb a.den_pos
  have hsum : |∑ j ∈ range n, G g (j + 1)| ≤ n * q := by
    calc |∑ j ∈ range n, G g (j + 1)| ≤ ∑ j ∈ range n, |G g (j + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range n, (q:ℝ) := sum_le_sum (fun j _ => hG _)
      _ = n * q := by simp
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : |(n:ℝ) * G g (n + 1)| ≤ n * q := by
    rw [abs_mul, abs_of_nonneg hn]; exact mul_le_mul_of_nonneg_left (hG _) hn
  have : (a:ℝ) * n * (n + 1) * (n + 2) / 6 + (n * G g (n + 1) - 2 * ∑ j ∈ range n, G g (j + 1))
      - (a:ℝ) * n * (n + 1) * (n + 2) / 6
      = n * G g (n + 1) - 2 * ∑ j ∈ range n, G g (j + 1) := by ring
  rw [this]
  calc |(n:ℝ) * G g (n + 1) - 2 * ∑ j ∈ range n, G g (j + 1)|
      ≤ |(n:ℝ) * G g (n + 1)| + |2 * ∑ j ∈ range n, G g (j + 1)| := abs_sub _ _
    _ ≤ n * q + 2 * (n * q) := by
        have h3 := abs_mul 2 (∑ j ∈ range n, G g (j + 1))
        rw [abs_two] at h3
        linarith
    _ = 3 * q * n := by ring
