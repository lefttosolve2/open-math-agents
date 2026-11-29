import OMAReductions.R_mo_17058_R1

-- Credit: @dogaozden

namespace OMA.Mo17058Aux

/-- The factorials `0!, …, 38!`. -/
def facts : List ℕ := (List.range 39).map Nat.factorial

/-- `C(n, k)` through factorials (kernel-friendly). -/
def cB (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n - k).factorial)

def inS (n k : ℕ) : Bool :=
  (n == 4 && k == 2) || (n == 10 && k == 3) || (n == 10 && k == 7) ||
    (n == 16 && k == 2) || (n == 16 && k == 14)

def chk (n k : ℕ) : Bool :=
  inS n k || (decide (cB n k < Nat.factorial 39) && facts.all (fun f => f != cB n k))

set_option maxRecDepth 100000 in
theorem key : ∀ n < 101, ∀ k < n - 1, 2 ≤ k → chk n k = true := by decide +kernel

end OMA.Mo17058Aux

open OMA.Mo17058Aux in
theorem OMA.solution : OMA.R_mo_17058_R1.H1 := by
  intro n k m hk hkn hN hc
  have h := key n (by omega) k (by omega) hk
  rw [Nat.choose_eq_factorial_div_factorial (by omega)] at hc
  change cB n k = m.factorial at hc
  simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  rcases h with h | ⟨hlt, hall⟩
  · simp only [inS, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  · exfalso
    by_cases hm : m < 39
    · exact hall _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩) hc.symm
    · have := Nat.factorial_le (show 39 ≤ m by omega)
      omega
