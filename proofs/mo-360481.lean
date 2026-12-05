import OMAStatements.S_mo_360481
import Mathlib
open OMA.S_mo_360481
private theorem step {l u : ℝ} (hl : 0 ≤ l) (h : l ≤ u) : l ≤ Real.sqrt (l*u) ∧ Real.sqrt (l*u) ≤ (l+u)/2 ∧ (l+u)/2 ≤ u := by
 have hs := Real.sq_sqrt (mul_nonneg hl (hl.trans h))
 have ht := Real.sqrt_nonneg (l*u)
 refine ⟨?_, ?_, by linarith⟩
 · nlinarith [mul_nonneg hl (sub_nonneg.mpr h), sq_nonneg (l-Real.sqrt (l*u))]
 · by_contra hn
   have hh : (l+u)/2 < Real.sqrt (l*u) := lt_of_not_ge hn
   have hm := mul_self_lt_mul_self (by linarith : 0 ≤ (l+u)/2) hh
   nlinarith [sq_nonneg (u-l)]
private theorem cert (x y t E : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : |t-agm x y| < E ↔ ∃ n, t-E < (bracket x y n).1 ∧ (bracket x y n).2 < t+E := by
 let L := fun n => (bracket x y n).1
 let U := fun n => (bracket x y n).2
 have inv : ∀ n, 0 ≤ L n ∧ L n ≤ U n := by
  intro n; induction n with
  | zero => exact ⟨le_min hx hy, min_le_max⟩
  | succ n ih => exact ⟨Real.sqrt_nonneg _, (step ih.1 ih.2).2.1⟩
 have inc : Monotone L := monotone_nat_of_le_succ fun n => (step (inv n).1 (inv n).2).1
 have dec : Antitone U := antitone_nat_of_succ_le fun n => (step (inv n).1 (inv n).2).2.2
 have cross (i j : ℕ) : L i ≤ U j := (inc (le_max_left i j)).trans ((inv _).2.trans (dec (le_max_right i j)))
 have lo (n) : L n ≤ agm x y := le_csSup ⟨U 0, by rintro _ ⟨i,rfl⟩; exact cross i 0⟩ (Set.mem_range_self n)
 have hi (n) : agm x y ≤ U n := csSup_le (Set.range_nonempty L) (by rintro _ ⟨i,rfl⟩; exact cross i n)
 have gap (n) : U n-L n ≤ (1/2:ℝ)^n * (U 0-L 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
   have hu : U (n+1) = (L n+U n)/2 := rfl
   rw [hu,pow_succ]; nlinarith [inc (Nat.le_succ n)]
 constructor
 · intro h
   have lim : Filter.Tendsto (fun n : ℕ => (1/2:ℝ)^n * (U 0-L 0)) Filter.atTop (nhds 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).mul_const (U 0-L 0)
   obtain ⟨n,hn⟩ := (lim.eventually_lt_const (by linarith : 0 < E-|t-agm x y|)).exists
   refine ⟨n, ?_, ?_⟩
   · change t-E < L n
     linarith [gap n, lo n, hi n, le_abs_self (t-agm x y), neg_le_abs (t-agm x y)]
   · change U n < t+E
     linarith [gap n, lo n, hi n, le_abs_self (t-agm x y), neg_le_abs (t-agm x y)]
 · rintro ⟨n,hl,hu⟩; exact abs_lt.mpr ⟨by linarith [hi n], by linarith [lo n]⟩
theorem OMA.solution : type_of% @OMA.S_mo_360481.main := by
 intro b E f p q hE hp hq _ _
 constructor
 · constructor
   · rintro ⟨a,d,c,e,h,hh⟩; obtain ⟨n,hn⟩ := (cert _ _ _ _ (by positivity) (by positivity)).mp hh; exact ⟨n,a,d,c,e,h,hn⟩
   · rintro ⟨n,a,d,c,e,h,hn⟩; exact ⟨a,d,c,e,h,(cert _ _ _ _ (by positivity) (by positivity)).mpr ⟨n,hn⟩⟩
 · intro _ _; apply (cert _ _ _ _ (by positivity) (by positivity)).mpr; refine ⟨0,?_⟩; simp [bracket,hE]
