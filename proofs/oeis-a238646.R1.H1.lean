import OMAReductions.R_oeis_a238646_R1

-- Step oeis-a238646.R1.H1: hypothesis H1 of reduction oeis-a238646.R1
-- Credit: @benfavre
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 100 →     (3 < n → 0 < a n) ∧ (a n = 1 ↔ n ∈ ([4, 10, 12, 14, 16, 24, 36] : List ℕ))

namespace OMA.A238646Aux
open OMA.S_oeis_a238646

def sq' (k : ℕ) : Bool := (List.range (k+1)).all fun x => decide (x < 2) || decide (k % (x*x) ≠ 0)

theorem sf_iff (k : ℕ) (hk : k ≠ 0) : Squarefree k ↔ sq' k = true := by
  unfold sq'
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h x hx
    by_cases h2 : x < 2
    · exact Or.inl h2
    · right
      intro hmod
      have hd : x * x ∣ k := Nat.dvd_of_mod_eq_zero hmod
      have := Nat.isUnit_iff.mp (h x hd)
      omega
  · intro h x hd
    rw [Nat.isUnit_iff]
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hd
      exact hk hd
    by_contra hx1
    have hx2 : 2 ≤ x := by omega
    have hle : x * x ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd
    have hxk : x < k + 1 := by nlinarith
    rcases h x hxk with h' | h'
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd hd)

def sfc' (m : ℕ) : ℕ := ((Finset.Icc 1 m).filter fun k => sq' k = true).card

theorem sfc_eq (m : ℕ) : squarefreeCount m = sfc' m := by
  unfold squarefreeCount sfc'
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact sf_iff k (by omega)

def T : List ℕ := [0, 1, 2, 3, 3, 4, 5, 6, 6, 6, 7, 8, 8, 9, 10, 11, 11, 12, 12, 13, 13, 14, 15, 16, 16, 16, 17, 17, 17, 18, 19, 20, 20, 21, 22, 23, 23, 24, 25, 26, 26, 27, 28, 29, 29, 29, 30, 31, 31, 31, 31, 32, 32, 33, 33, 34, 34, 35, 36, 37, 37, 38, 39, 39, 39, 40, 41, 42, 42, 43, 44, 45, 45, 46, 47, 47, 47, 48, 49, 50, 50, 50, 51, 52, 52, 53, 54, 55, 55, 56, 56, 57, 57, 58, 59, 60, 60, 61, 61, 61, 61]

set_option maxRecDepth 100000 in
theorem tab : ∀ m < 101, sfc' m = T.getD m 0 := by decide

def a' (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun p => p.Prime ∧ (T.getD (n - p) 0).Prime).card

theorem a_eq (n : ℕ) (hn : n ≤ 100) : a n = a' n := by
  unfold a a'
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [Finset.mem_range] at hp
  rw [sfc_eq, tab (n - p) (by omega)]

set_option maxRecDepth 100000 in
theorem fin : ∀ n < 101, 1 ≤ n →
    (3 < n → 0 < a' n) ∧ (a' n = 1 ↔ n ∈ ([4, 10, 12, 14, 16, 24, 36] : List ℕ)) := by
  decide

end OMA.A238646Aux

theorem OMA.solution : OMA.R_oeis_a238646_R1.H1 := by
  unfold OMA.R_oeis_a238646_R1.H1
  intro n h1 h100
  rw [OMA.A238646Aux.a_eq n h100]
  exact OMA.A238646Aux.fin n (by omega) h1
