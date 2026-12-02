import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3
import Mathlib

namespace FZ

def pt (q : ℕ) : Bool :=
  2 ≤ q && q < 5476 && (List.range' 2 72).all (fun d => q < d * d || q % d != 0)

theorem pt_prime {q : ℕ} (h : pt q = true) : q.Prime := by
  simp only [pt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range',
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, h5⟩, hall⟩ := h
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hm := Nat.minFac_sq_le_self (by omega : 0 < q) hnp
  have hmp := Nat.minFac_prime hq1
  have hm2 := hmp.two_le
  have hmd := Nat.minFac_dvd q
  have hm73 : q.minFac < 74 := by
    by_contra hc
    replace hc := not_lt.mp hc
    have : 74 * 74 ≤ q.minFac ^ 2 := by nlinarith
    omega
  obtain ⟨i, hi, hieq⟩ : ∃ i, i < 72 ∧ q.minFac = 2 + i := ⟨q.minFac - 2, by omega, by omega⟩
  rcases hall (q.minFac) ⟨i, hi, by omega⟩ with h | h
  · nlinarith
  · exact h (Nat.mod_eq_zero_of_dvd hmd)

def bs : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, lo, _, _ => lo
  | f+1, lo, hi, N => if 2 ^ ((lo + hi) / 2) ≤ N then bs f ((lo + hi) / 2) hi N else bs f lo ((lo + hi) / 2) N

def ineqb (p q : ℕ) : Bool :=
  let L := bs 13 0 4096 (p ^ 256)
  let u := 6931 * L
  decide (2 ^ L ≤ p ^ 256) && decide (2560000 ≤ u) && decide (2560000^2*(q-p) + 2560000*u < u^2)

def chk (p : ℕ) : Bool :=
  p < 11 || (List.range' (p+1) 40).any (fun q => pt q && ineqb p q)

set_option maxRecDepth 100000 in
theorem all_chk : ∀ p < 5393, chk p = true := by
  decide +kernel

theorem sol : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3.H2 := by
  intro p h11 h5 _
  have hc := all_chk p h5
  simp only [chk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range',
    Bool.and_eq_true] at hc
  rcases hc with hc | ⟨q, ⟨i, hi, rfl⟩, hpt, hin⟩
  · omega
  simp only [ineqb, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨⟨hL, hu0⟩, hineq⟩ := hin
  simp only [one_mul] at hpt hineq
  refine ⟨p + 1 + i, by omega, pt_prime hpt, ?_⟩
  have hle : bs 13 0 4096 (p ^ 256) ≤ (p ^ 256).log2 :=
    (Nat.le_log2 (by positivity)).mpr hL
  have hu : 6931 * bs 13 0 4096 (p ^ 256) ≤ 6931 * (p^256).log2 := by omega
  generalize 6931 * (p^256).log2 = u at hu ⊢
  generalize 6931 * bs 13 0 4096 (p ^ 256) = u0 at hu hu0 hineq
  generalize 2560000 ^ 2 * (p + 1 + i - p) = A at hineq ⊢
  nlinarith

end FZ

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3.H2 := FZ.sol
