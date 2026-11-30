import OMAStatements.S_mo_108875
import Mathlib

namespace OMA.M108875

open OMA.S_mo_108875

theorem fairAvg_succ (j : ℕ) (f : ℕ → ℚ) :
    fairAvg (j + 1) f = fairAvg j (fun s => (f s + f (s + 1)) / 2) := rfl

theorem fairCDF_succ (k m s : ℕ) :
    fairCDF k (m + 1) s = (fairCDF k m s + fairCDF k m (s + 1)) / 2 := rfl

theorem fairCDF_zero (k s : ℕ) :
    fairCDF k 0 s = if s ≤ k then 1 else 0 := rfl

theorem fairAvg_add (j : ℕ) (f g : ℕ → ℚ) :
    fairAvg j (fun s => f s + g s) = fairAvg j f + fairAvg j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    rw [fairAvg_succ, fairAvg_succ, fairAvg_succ, ← ih]
    congr 1
    funext s
    ring

theorem fairAvg_sub (j : ℕ) (f g : ℕ → ℚ) :
    fairAvg j (fun s => f s - g s) = fairAvg j f - fairAvg j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    rw [fairAvg_succ, fairAvg_succ, fairAvg_succ, ← ih]
    congr 1
    funext s
    ring

theorem fairAvg_mono (j : ℕ) (f g : ℕ → ℚ) (h : ∀ s, f s ≤ g s) :
    fairAvg j f ≤ fairAvg j g := by
  induction j generalizing f g with
  | zero => exact h 0
  | succ j ih =>
    rw [fairAvg_succ, fairAvg_succ]
    apply ih
    intro s
    have h1 := h s
    have h2 := h (s + 1)
    linarith

theorem fairAvg_congr (j : ℕ) (f g : ℕ → ℚ) (h : ∀ s, s ≤ j → f s = g s) :
    fairAvg j f = fairAvg j g := by
  induction j generalizing f g with
  | zero => exact h 0 le_rfl
  | succ j ih =>
    rw [fairAvg_succ, fairAvg_succ]
    apply ih
    intro s hs
    rw [h s (by omega), h (s + 1) (by omega)]

theorem fairAvg_const (j : ℕ) (c : ℚ) : fairAvg j (fun _ => c) = c := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [fairAvg_succ]
    have : (fun _ : ℕ => (c + c) / 2) = (fun _ : ℕ => c) := by
      funext s
      ring
    rw [this, ih]

theorem fairAvg_peel (j : ℕ) (f : ℕ → ℚ) :
    fairAvg (j + 1) f = (fairAvg j f + fairAvg j (fun s => f (s + 1))) / 2 := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [fairAvg_succ, ih, fairAvg_succ, fairAvg_succ]

theorem fairAvg_reflect (j : ℕ) (g : ℕ → ℚ) :
    fairAvg j (fun s => g (j - s)) = fairAvg j g := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [fairAvg_succ, fairAvg_succ]
    have hh := ih (fun u => (g u + g (u + 1)) / 2)
    rw [← hh]
    apply fairAvg_congr
    intro s hs
    have e1 : j + 1 - s = j - s + 1 := by omega
    have e2 : j + 1 - (s + 1) = j - s := by omega
    show (g (j + 1 - s) + g (j + 1 - (s + 1))) / 2 = (g (j - s) + g (j - s + 1)) / 2
    rw [e1, e2]
    ring

theorem fairCDF_eq (k m s : ℕ) :
    fairCDF k m s = fairAvg m (fun t => if s + t ≤ k then (1 : ℚ) else 0) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [fairCDF_succ, fairAvg_peel, ih, ih]
    have : (fun t => if s + 1 + t ≤ k then (1 : ℚ) else 0)
        = (fun t => if s + (t + 1) ≤ k then (1 : ℚ) else 0) := by
      funext t
      have : s + 1 + t = s + (t + 1) := by ring
      rw [this]
    rw [this]

theorem half (k : ℕ) :
    fairAvg (2 * k + 1) (fun t => if t ≤ k then (1 : ℚ) else 0) = 1 / 2 := by
  have h1 := fairAvg_reflect (2 * k + 1) (fun t => if t ≤ k then (1 : ℚ) else 0)
  have h2 := fairAvg_add (2 * k + 1) (fun t => if t ≤ k then (1 : ℚ) else 0)
    (fun t => if 2 * k + 1 - t ≤ k then (1 : ℚ) else 0)
  have h3 : fairAvg (2 * k + 1) (fun t => (if t ≤ k then (1 : ℚ) else 0)
      + (if 2 * k + 1 - t ≤ k then (1 : ℚ) else 0)) = 1 := by
    refine (fairAvg_congr _ _ (fun _ => 1) ?_).trans (fairAvg_const _ 1)
    intro s hs
    by_cases h : s ≤ k
    · have h' : ¬ (2 * k + 1 - s ≤ k) := by omega
      simp [h, h']
    · have h' : 2 * k + 1 - s ≤ k := by omega
      simp [h, h']
  linarith

def D (k m x : ℕ) : ℚ :=
  fairAvg x (fun s => ((fairCDF k m s - fairCDF k m (s + 1)) / 2) ^ 2)

theorem incr (k m x : ℕ) :
    quadMean k m (x + 1) - quadMean k (m + 1) x = D k m x := by
  unfold quadMean D
  rw [fairAvg_succ, ← fairAvg_sub]
  congr 1
  funext s
  rw [fairCDF_succ]
  ring

theorem D_le (k m x : ℕ) : D k (m + 1) x ≤ D k m (x + 1) := by
  unfold D
  rw [fairAvg_succ]
  apply fairAvg_mono
  intro s
  rw [fairCDF_succ, fairCDF_succ]
  nlinarith [sq_nonneg (fairCDF k m s - fairCDF k m (s + 1)
    - (fairCDF k m (s + 1) - fairCDF k m (s + 1 + 1)))]

theorem chord (h : ℕ → ℚ) (N : ℕ)
    (hc : ∀ x, x + 2 ≤ N → h (x + 1) - h x ≤ h (x + 2) - h (x + 1)) :
    ∀ x, x ≤ N → (N : ℚ) * (h x - h 0) ≤ (x : ℚ) * (h N - h 0) := by
  have A : ∀ x, x + 1 ≤ N → h x - h 0 ≤ (x : ℚ) * (h (x + 1) - h x) := by
    intro x
    induction x with
    | zero => intro _; simp
    | succ x ih =>
      intro hx
      have h1 := ih (by omega)
      have h2 := hc x (by omega)
      have h3 : (0 : ℚ) ≤ (x : ℚ) + 1 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      push_cast
      nlinarith
  intro x hx
  induction N, hx using Nat.le_induction with
  | base => exact le_rfl
  | succ n hxn ih =>
    have A' : ∀ y, y + 1 ≤ n → h y - h 0 ≤ (y : ℚ) * (h (y + 1) - h y) :=
      fun y hy => A y (by omega)
    have ih' := ih (fun y hy => hc y (by omega)) A'
    have h1 := A n le_rfl
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have : x = 0 := by omega
      subst this
      simp
    · have hn : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hpos
      have hx0 : (0 : ℚ) ≤ (x : ℚ) := by positivity
      -- (n+1)(h n - h0) ≤ n (h(n+1) - h0)
      have h2 : ((n : ℚ) + 1) * (h n - h 0) ≤ (n : ℚ) * (h (n + 1) - h 0) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hx0
      have h4 : (n : ℚ) * (((n : ℚ) + 1) * (h x - h 0))
          ≤ (n : ℚ) * ((x : ℚ) * (h (n + 1) - h 0)) := by
        have h5 := mul_le_mul_of_nonneg_left ih' (by positivity : (0 : ℚ) ≤ (n : ℚ) + 1)
        nlinarith
      have h6 := le_of_mul_le_mul_left h4 hn
      push_cast
      exact h6

end OMA.M108875

theorem OMA.solution : type_of% @OMA.S_mo_108875.main := by
  intro k x hx
  open OMA.S_mo_108875 OMA.M108875 in
  have key := chord (fun y => quadMean k (2 * k + 1 - y) y) (2 * k + 1) (by
    intro y hy
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hy
    have e1 : 2 * k + 1 - y = m + 1 + 1 := by omega
    have e2 : 2 * k + 1 - (y + 1) = m + 1 := by omega
    have e3 : 2 * k + 1 - (y + 2) = m := by omega
    simp only [e1, e2, e3]
    have i1 := incr k (m + 1) y
    have i2 := incr k m (y + 1)
    have i3 := D_le k m y
    linarith) x (by omega)
  open OMA.S_mo_108875 OMA.M108875 in
  have h0 : quadMean k (2 * k + 1 - 0) 0 = 1 / 4 := by
    have : fairCDF k (2 * k + 1) 0 = 1 / 2 := by
      rw [fairCDF_eq]
      simp only [zero_add]
      exact half k
    simp only [quadMean, fairAvg, Nat.sub_zero, this]
    norm_num
  open OMA.S_mo_108875 OMA.M108875 in
  have hN : quadMean k (2 * k + 1 - (2 * k + 1)) (2 * k + 1) = 1 / 2 := by
    rw [← half k]
    simp only [quadMean, Nat.sub_self]
    congr 1
    funext s
    rw [fairCDF_zero]
    split_ifs <;> norm_num
  beta_reduce at key
  rw [h0, hN] at key
  push_cast at key
  have hpos : (0 : ℚ) < 2 * (k : ℚ) + 1 := by positivity
  rw [mul_add, mul_one, ← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ hpos]
  linarith
