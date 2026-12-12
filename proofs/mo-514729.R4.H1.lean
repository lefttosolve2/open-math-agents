import OMAReductions.R_mo_514729_R4
import Mathlib

-- Credit: @sunidhiashtekar; mass normalization adapted from @manolosake.
open OMA.S_mo_514729 OMA.R_mo_514729_R4
namespace EntropyGridEncoding
private def count (a : ℕ → ℕ) (D t : ℕ) : ℕ → ℕ → ℕ := Nat.rec
    (fun i => if i = 0 then t else if i = 1 then D-t else 0)
    (fun n prev i =>
      t * (if i < a n then prev i else 0) +
      (D-t) * (if a (n+1)-a n ≤ i ∧ i < a (n+1) then prev (i-(a (n+1)-a n)) else 0))

private def cost (a : ℕ → ℕ) (n D t : ℕ) :=
  ∏ i ∈ Finset.range (a n), (count a D t n i)^(count a D t n i)

-- The mass normalization proof below is from @manolosake's merged reduction R1.
private lemma pad_sum (a d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (a+d), (if i < a then f i else 0) = ∑ i ∈ Finset.range a, f i := by
  rw [Finset.sum_range_add]
  have front : (∑ i ∈ Finset.range a, if i < a then f i else 0) = ∑ i ∈ Finset.range a,f i :=
    Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
  simp [front]

private lemma slide_sum (a d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (d+a), (if d ≤ i ∧ i < d + a then f (i-d) else 0) = ∑ i ∈ Finset.range a,f i := by
  rw [Finset.sum_range_add]
  have front : (∑ i ∈ Finset.range d, if d ≤ i ∧ i < d + a then f (i-d) else 0)=0 :=
    Finset.sum_eq_zero fun i hi => if_neg fun h => (Nat.not_le_of_gt (Finset.mem_range.mp hi)) h.1
  rw [front,zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp [h]

private lemma mass_total (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.range (a n), mass a p n i = 1 := by
  induction n with
  | zero => simp [start,Finset.sum_range_succ,mass]
  | succ n ih =>
    let d := a (n+1)-a n
    have len : a n+d=a (n+1) := Nat.add_sub_of_le (inc.monotone (Nat.le_succ n))
    have L := pad_sum (a n) d (mass a p n)
    have R := slide_sum (a n) d (mass a p n)
    rw [len] at L
    rw [Nat.add_comm d (a n),len] at R
    simp only [mass,Finset.sum_add_distrib,← Finset.mul_sum]
    change p*(∑ i ∈ Finset.range (a (n+1)), if i < a n then mass a p n i else 0) +
      (1-p)*(∑ i ∈ Finset.range (a (n+1)), if d ≤ i ∧ i < a (n+1) then mass a p n (i-d) else 0)=1
    rw [L,R,ih]
    ring


private lemma count_scaled (a : ℕ → ℕ) (D t : ℕ) (hd : 0 < D) (ht : t ≤ D) (n i : ℕ) :
    (count a D t n i : ℝ) = (D:ℝ)^(n+1) * mass a ((t:ℝ)/D) n i := by
  have hD : (D:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  induction n generalizing i with
  | zero =>
    change ((if i=0 then t else if i=1 then D-t else 0 : ℕ) : ℝ) = _
    simp only [mass, Nat.cast_ite, Nat.cast_sub ht, Nat.cast_zero, zero_add, pow_one]
    split <;> first | (split <;> field_simp <;> ring) | field_simp
  | succ n ih =>
    simp only [count] at ih
    simp only [count, mass, Nat.cast_add, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero,
      Nat.cast_sub ht]
    split <;> split <;> simp only [ih, pow_succ _ (n+1)] <;> field_simp <;> ring

theorem encoding : H1 := by
  intro a ha start
  dsimp only
  intro n D t hd ht
  let T : ℝ := (D:ℝ)^(n+1)
  let p : ℝ := (t:ℝ)/D
  have hT : T ≠ 0 := by dsimp [T]; positivity
  have atom (i : ℕ) : (count a D t n i : ℝ) * Real.log (count a D t n i : ℝ) =
      T * (mass a p n i * Real.log T + mass a p n i * Real.log (mass a p n i)) := by
    rw [count_scaled a D t hd ht n i]
    change (T * mass a p n i) * Real.log (T * mass a p n i) = _
    by_cases h : mass a p n i = 0
    · simp [h]
    · rw [Real.log_mul hT h]
      ring
  have nz (i : ℕ) : ((count a D t n i : ℝ) ^ count a D t n i) ≠ 0 := by
    by_cases h : count a D t n i = 0
    · simp [h]
    · exact pow_ne_zero _ (by exact_mod_cast h)
  change Real.log (cost a n D t : ℝ) = T * (Real.log T - entropy a n p)
  simp only [cost, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun i _ => nz i)]
  simp only [Real.log_pow, atom, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, mass_total a ha start n p, one_mul]
  simp [entropy]

end EntropyGridEncoding

theorem OMA.solution : OMA.R_mo_514729_R4.H1 := EntropyGridEncoding.encoding
