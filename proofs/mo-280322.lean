import OMAStatements.S_mo_280322
import Mathlib.Data.List.Count
import Mathlib.Data.Bool.Count
import Mathlib.Tactic
open List
namespace Urn280322

def d (b : Bool) : ℤ := if b then 1 else -1
def frac (N c : ℤ) : ℚ := (c : ℚ) / (N : ℚ)
def avg (f : ℚ → ℚ) (N c : ℤ) : List Bool → ℚ
  | [] => f (frac N c)
  | b :: L =>
    let p := frac N c
    let change := d b
    p * avg f (N + change) (c + change) L +
      (1-p) * avg f (N + change) c L
def fac (N : ℤ) : ℚ := 1 - 1 / (N : ℚ)^2
def P (N : ℤ) : List Bool → ℚ
  | [] => 1
  | b :: L => fac (N+d b) * P (N+d b) L
def sorted (m a : ℕ) : List Bool := List.replicate m false ++ List.replicate a true
lemma counts (L : List Bool) : L.count false + L.count true = L.length :=
  List.count_false_add_count_true L
lemma length_sorted (m a : ℕ) : (sorted m a).length = m+a := by simp [sorted]
lemma tail_bound {N : ℤ} {b : Bool} {L : List Bool}
    (h : ((b::L).length : ℤ) < N) : (L.length : ℤ) < N+d b := by
  cases b <;> simp only [d, Bool.false_eq_true, if_false, if_true, List.length_cons, Nat.cast_add, Nat.cast_one] at * <;> omega
lemma fac_nonneg {N : ℤ} (h : 1 ≤ N) : 0 ≤ fac N := by
  have hq : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast h
  have hs : (1 : ℚ) ≤ (N : ℚ)^2 := by nlinarith
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℚ)<1) hs
  dsimp [fac]
  norm_num only [one_div_one] at hi
  linarith
lemma fac_mono {N M : ℤ} (hN : 1 ≤ N) (hNM : N ≤ M) : fac N ≤ fac M := by
  have hn : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  have hm : (N : ℚ) ≤ (M : ℚ) := by exact_mod_cast hNM
  have hs : (N : ℚ)^2 ≤ (M : ℚ)^2 := by nlinarith
  have hn0 : (0 : ℚ) < (N : ℚ) := by linarith
  have hp : (0 : ℚ) < (N : ℚ)^2 := by positivity
  exact sub_le_sub_left (one_div_le_one_div_of_le hp hs) 1
lemma P_nonneg (L : List Bool) (N : ℤ) (h : (L.length : ℤ) < N) : 0 ≤ P N L := by
  induction L generalizing N with
  | nil => norm_num [P]
  | cons b L ih =>
    have ht := tail_bound h
    rw [P]
    have hh : (0 : ℤ) ≤ L.length := by positivity
    exact mul_nonneg (fac_nonneg (by omega)) (ih _ ht)
lemma moment (L : List Bool) (N c : ℤ) (z : ℚ) (h : (L.length : ℤ) < N) :
    avg (fun r => (r-z)^2) N c L =
      frac N c - 2*z*frac N c + z^2 - frac N c*(1-frac N c)*P N L := by
  induction L generalizing N c with
  | nil => simp only [avg,P]; ring
  | cons b L ih =>
    have ht := tail_bound h
    have hh0 : (0 : ℤ) ≤ (b::L).length := by positivity
    have hN0 : N ≠ 0 := by omega
    have hh1 : (0 : ℤ) ≤ L.length := by positivity
    have hT0 : N+d b ≠ 0 := by omega
    have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN0
    have hTq : ((N+d b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hT0
    simp only [avg]
    rw [ih _ _ ht, ih _ _ ht, P]
    cases b <;> norm_num [d,frac,fac] at * <;> field_simp [hNq,hTq] <;> ring
lemma variance (L : List Bool) (N c : ℤ) (h : (L.length : ℤ) < N) :
    avg (fun r => (r-frac N c)^2) N c L = frac N c*(1-frac N c)*(1-P N L) := by
  rw [moment L N c (frac N c) h]
  ring

lemma move_plus (m a : ℕ) (N : ℤ) (h : ((m+a+1 : ℕ) : ℤ) < N) :
    P N (sorted m (a+1)) ≤ P N (true :: sorted m a) := by
  induction m generalizing N with
  | zero => simp [sorted,List.replicate_succ,P,d]
  | succ m ih =>
    have hh : ((m+a+1 : ℕ) : ℤ) < N-1 := by push_cast at *; omega
    have hi := ih (N-1) hh
    have his : P (N-1) (sorted m (a+1)) ≤ fac N * P N (sorted m a) := by
      simpa [P,d] using hi
    have hn : 1 ≤ N-1 := by push_cast at h; omega
    have hprod : 0 ≤ P N (sorted m a) := P_nonneg _ _ (by rw [length_sorted]; push_cast at *; omega)
    have hfac : 0 ≤ fac N := fac_nonneg (by omega)
    calc
      P N (sorted (m+1) (a+1)) = fac (N-1) * P (N-1) (sorted m (a+1)) := by
        simp [sorted,List.replicate_succ,P,d,sub_eq_add_neg]
      _ ≤ fac (N-1) * (fac N * P N (sorted m a)) := mul_le_mul_of_nonneg_left his (fac_nonneg hn)
      _ ≤ fac (N+1) * (fac N * P N (sorted m a)) :=
        mul_le_mul_of_nonneg_right (fac_mono hn (by omega)) (mul_nonneg hfac hprod)
      _ = P N (true :: sorted (m+1) a) := by simp [sorted,List.replicate_succ,P,d]
lemma P_sorted_le (L : List Bool) (N : ℤ) (h : (L.length : ℤ) < N) :
    P N (sorted (L.count false) (L.count true)) ≤ P N L := by
  induction L generalizing N with
  | nil => simp [sorted,P]
  | cons b L ih =>
    have ht := tail_bound h
    cases b with
    | false =>
      have hz : (0 : ℤ) ≤ L.length := by positivity
      have htt : (L.length : ℤ) < N-1 := by
        simp only [d, Bool.false_eq_true, if_false] at ht
        omega
      have hi := mul_le_mul_of_nonneg_left (ih (N-1) htt) (fac_nonneg (N := N-1) (by omega))
      convert! hi using 1 <;> simp [sorted,List.replicate_succ,P,d,sub_eq_add_neg]
    | true =>
      have hc := counts L
      have hm : ((L.count false + L.count true + 1 : ℕ) : ℤ) < N := by
        simpa [hc] using h
      have hs := move_plus (L.count false) (L.count true) N hm
      have hz : (0 : ℤ) ≤ L.length := by positivity
      have htt : (L.length : ℤ) < N+1 := by simpa [d] using ht
      have hi := mul_le_mul_of_nonneg_left (ih (N+1) htt) (fac_nonneg (N := N+1) (by omega))
      have hh : P N (sorted (L.count false) (L.count true+1)) ≤ P N (true::L) :=
        hs.trans (by simpa [P,d] using hi)
      simpa [sorted] using hh
lemma whole : ∀ (n c : ℕ) (L : List Bool), c ≤ n → L.length < n →
    avg (fun r => (r-frac n c)^2) n c L ≤
      avg (fun r => (r-frac n c)^2) n c (sorted (L.count false) (L.count true)) := by
  intro n c L hc hn
  have hN : (L.length : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hsN : ((sorted (L.count false) (L.count true)).length : ℤ) < (n : ℤ) := by
    rw [length_sorted,counts]
    exact hN
  have hn0 : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 ≤ frac n c := by dsimp [frac]; positivity
  have hp1 : frac n c ≤ 1 := by
    dsimp [frac]
    apply (div_le_one hn0).mpr
    exact_mod_cast hc
  rw [variance L n c hN, variance _ n c hsN]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (P_sorted_le L n hN) 1)
    (mul_nonneg hp0 (sub_nonneg.mpr hp1))
end Urn280322

theorem OMA.solution : type_of% @OMA.S_mo_280322.main := by
  have havg (f : ℚ → ℚ) (L : List Bool) (N c : ℤ) :
      Urn280322.avg f N c L = OMA.S_mo_280322.average f N c L := by
    induction L generalizing N c with
    | nil => rfl
    | cons b L ih =>
      simp only [Urn280322.avg, OMA.S_mo_280322.average, ih]
      <;> rfl
  simpa only [havg, Urn280322.frac, OMA.S_mo_280322.fraction,
    Urn280322.sorted, OMA.S_mo_280322.removalsFirst] using Urn280322.whole
