import OMAStatements.S_oeis_a297833

-- Problem: A297833: Solution of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + 2*n - 3
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a297833.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A297833

private theorem between {a : ℕ → ℕ} (ha : StrictMono a) {i z : ℕ}
    (hl : a i < z) (hr : z < a (i+1)) : z ∉ Set.range a := by
  rintro ⟨j, rfl⟩
  by_cases h : j ≤ i
  · exact (not_lt_of_ge (ha.monotone h)) hl
  · exact (not_lt_of_ge (ha.monotone (show i+1 ≤ j by omega))) hr

private theorem next_le {b : ℕ → ℕ} (hb : StrictMono b) {m z : ℕ}
    (h : b m < z) (hz : z ∈ Set.range b) : b (m+1) ≤ z := by
  obtain ⟨j,rfl⟩ := hz
  exact hb.monotone (show m+1 ≤ j from hb.lt_iff_lt.mp h)

private def Rec (a b : ℕ → ℕ) : Prop :=
  ∀ t, a (t+2) + b t + 3 = 2*b (t+1) + 2*(t+2)

private def Cut (a b : ℕ → ℕ) (m : ℕ) : Prop :=
  (∀ t, t < m → b (t+1) ≤ b t + 2) ∧
    ∃ i, 1 ≤ i ∧ i+1 ≤ m ∧ b m = m+i+2 ∧ a i < b m ∧ b m < a (i+1)

private theorem spacing {a b : ℕ → ℕ} (hb : StrictMono b) (hstep : Rec a b)
    {m i : ℕ} (hi : 1 ≤ i) (him : i+1 ≤ m)
    (g : ∀ t, t < m → b (t+1) ≤ b t + 2) : a (i+1)+2 ≤ a (i+1+1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have h₁ := hstep t
  have h₂ := hstep (t+1)
  have h₃ := hb (Nat.lt_succ_self (t+1))
  have h₄ := g t (by omega)
  simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₃ h₄ ⊢
  omega

private theorem cuts {a b : ℕ → ℕ} (ha : StrictMono a) (hb : StrictMono b)
    (hc : ∀ z : ℕ, 0 < z → (z ∈ Set.range a ↔ z ∉ Set.range b))
    (ha1 : a 1 = 2) (ha2 : a 2 = 6) (hb0 : b 0 = 3) (hb1 : b 1 = 4)
    (hstep : Rec a b) : ∀ m, 2 ≤ m → Cut a b m := by
  classical
  have covered (z : ℕ) (hz : 0 < z) (hn : z ∉ Set.range a) : z ∈ Set.range b := by
    by_contra h
    exact hn ((hc z hz).mpr h)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have h5 := covered 5 (by decide) (between (i := 1) ha (by omega) (by change 5 < a 2; omega))
    have hle := next_le (m := 1) hb (by omega : b 1 < 5) h5
    change b 2 ≤ 5 at hle
    have hgt := hb (show 1 < 2 by decide)
    have h2 : b 2 = 5 := by omega
    refine ⟨?_, 1, by decide, by decide, by omega, by omega, by change b 2 < a 2; omega⟩
    intro t ht
    interval_cases t <;> norm_num [hb0,hb1,h2]
  | succ m hm ih =>
    obtain ⟨g,i,hi,him,hx,hl,hr⟩ := ih
    have step : b m < b (m+1) := hb (Nat.lt_succ_self m)
    by_cases he : a (i+1) = b m + 1
    · have hs := spacing hb hstep hi him g
      have hn := between (i := i+1) (z := b m+2) ha (by omega) (by omega)
      have hu := next_le (m := m) hb (show b m < b m+2 by omega)
        (covered _ (by omega) hn)
      have hd := (hc (a (i+1)) (by omega)).mp ⟨i+1,rfl⟩
      have hne : a (i+1) ≠ b (m+1) := fun h => hd ⟨m+1,h.symm⟩
      have hnxt : b (m+1) = b m+2 := by omega
      refine ⟨?_, i+1, by omega, by omega, by omega, by omega, by omega⟩
      intro t ht
      by_cases h : t < m
      · exact g t h
      · obtain rfl : t = m := by omega
        omega
    · have hn := between (i := i) (z := b m+1) ha (by omega) (by omega)
      have hu := next_le (m := m) hb (show b m < b m+1 by omega)
        (covered _ (by omega) hn)
      have hnxt : b (m+1) = b m+1 := by omega
      refine ⟨?_, i, hi, by omega, by omega, by omega, by omega⟩
      intro t ht
      by_cases h : t < m
      · exact g t h
      · obtain rfl : t = m := by omega
        omega

private theorem slope_bounds {s : ℝ} (hs : s^2 = 2)
    (hpos : 0 ≤ s) : 1 < s ∧ s < 3/2 := by
  constructor
  · by_contra! h
    nlinarith [mul_nonneg hpos (sub_nonneg.mpr h)]
  · nlinarith [sq_nonneg (s-1)]

private theorem invert_cut {s x m i : ℝ} (hs : s^2 = 2) (hp : 0 ≤ s)
    (hx : x = m+i+2) (hl : (2+s)*i-1 < x) (hr : x < (2+s)*(i+1)) :
    s*(m+1) < x ∧ x < s*m+3*s-1 := by
  subst x
  have hpos : 0 ≤ 1+s := by linarith
  have idn (t : ℝ) : (1+s)*(s*t) = (2+s)*t := by linear_combination t * hs
  constructor
  · by_contra! h
    have h' := mul_le_mul_of_nonneg_left h hpos
    rw [idn] at h'
    linarith only [hr, h']
  · by_contra! h
    have h' := mul_le_mul_of_nonneg_left h hpos
    have hid : (1+s)*(s*m+3*s-1) = (2+s)*m+5+2*s := by
      linear_combination (m+3) * hs
    rw [hid] at h'
    linarith only [hl, h']

private theorem error_bounds {a b : ℕ → ℕ} (hb : StrictMono b)
    (hstep : Rec a b) (hcut : ∀ m, 2 ≤ m → Cut a b m)
    (ha1 : a 1 = 2) (ha2 : a 2 = 6) {s : ℝ} (hs : s^2 = 2) (hp : 0 ≤ s) :
    ∀ n, 1 ≤ n → -2 < (a n : ℝ)-(2+s)*n ∧ (a n : ℝ)-(2+s)*n < 1 := by
  have ⟨hs1, hs2⟩ := slope_bounds hs hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      rw [ha1]
      push_cast
      constructor <;> linarith
    by_cases h2 : n = 2
    · subst n
      rw [ha2]
      push_cast
      constructor <;> linarith
    obtain ⟨t,rfl⟩ : ∃ t, n = t+2 := ⟨n-2, by omega⟩
    obtain ⟨g,i,hi,him,hx,hl,hr⟩ := hcut (t+1) (by omega)
    have hL := (ih i (by omega) hi).1
    have hR := (ih (i+1) (by omega) (by omega)).2
    have hx' : (b (t+1) : ℝ) = ((t+1 : ℕ) : ℝ) + i + 2 := by exact_mod_cast hx
    have hl' : (a i : ℝ)+1 ≤ b (t+1) := by exact_mod_cast hl
    have hr' : (b (t+1) : ℝ)+1 ≤ a (i+1) := by exact_mod_cast hr
    push_cast at hR hx'
    have ⟨bl,bu⟩ := invert_cut hs hp hx' (by linarith) (by linarith)
    have hnat := hstep t
    have heq : (a (t+2) : ℝ) + b t + 3 = 2*b (t+1) + 2*((t : ℝ)+2) := by
      exact_mod_cast hnat
    have dl : (b t : ℝ)+1 ≤ b (t+1) := by exact_mod_cast hb (Nat.lt_succ_self t)
    have du : (b (t+1) : ℝ) ≤ b t + 2 := by exact_mod_cast g t (by omega)
    push_cast
    constructor <;> linarith

end A297833

theorem OMA.solution : type_of% @OMA.S_oeis_a297833.main := by
  intro a b ha hb hc ha0 ha1 hb0 hb1 hrec
  have hstep : A297833.Rec a b := by
    intro t
    have h := hrec (t+2) (by omega)
    simp [ha0, ha1] at h
    omega
  have h := hstep 0
  norm_num [hb0,hb1] at h
  have ha2 : a 2 = 6 := by omega
  have hc' := A297833.cuts ha hb hc ha1 ha2 hb0 hb1 hstep
  intro n hn
  have e := A297833.error_bounds hb hstep hc' ha1 ha2
    (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)) (Real.sqrt_nonneg 2) n hn
  exact ⟨e.1, e.2.le⟩
