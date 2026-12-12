import FormalConjectures.OEIS.«92243»

/-!
A signed triangular statistic of *individual gap comparisons* and
an unsigned energy estimate. The latter is insensitive to reversing
all the signs. The hypotheses need no information about when long
decreasing runs occur. The deterministic bridge is an interpolation
bound for walks starting at zero with steps of size at most one.
-/
namespace OMA.R_OeisA92243_conjecture5_R2
open Finset OeisA92243

def H1 : Prop :=
  ∀ T : ℕ, ∃ t N : ℕ, T ≤ t ∧ t^12 ≤ N+1 ∧
    (∑ i ∈ range N, ((N : ℤ) - i) *
      (if i = 0 then (0 : ℤ) else
        ((OeisA92243.primeGap (i+1) : ℤ) - OeisA92243.primeGap i).sign)) ≤
      ((N : ℤ)+1) * t

def H2 : Prop :=
  ∃ T : ℕ, ∀ t n : ℕ, T ≤ t → t^12 ≤ n →
    54 * ((n : ℤ) * t)^3 < (∑ i ∈ range n, (a i)^2)^2

lemma step (i : ℕ) : a (i+1) = a i +
    (if i = 0 then (0 : ℤ) else ((OeisA92243.primeGap (i+1) : ℤ) - OeisA92243.primeGap i).sign) := by
  rcases i with _ | i
  · simp [a]
  rcases i with _ | i
  · have h : a 2 = ((OeisA92243.primeGap 2 : ℤ) - OeisA92243.primeGap 1).sign := by simp [a]
    rw [h]
    simp [a]
  simp only [a, if_neg (show ¬ i+1+1+1 ≤ 1 by omega),
    if_neg (show ¬ i+1+1 ≤ 1 by omega), if_neg (show ¬ i+1+1 = 0 by omega)]
  rw [sum_Icc_succ_top (by omega : 2 ≤ i+1+1+1)]
  simp

lemma area (f d : ℕ → ℤ) (h0 : f 0 = 0) (hd : ∀ i, f (i+1) = f i + d i)
    (N : ℕ) :
    ∑ i ∈ range (N+1), f i = ∑ i ∈ range N, ((N : ℤ) - i) * d i := by
  have pref (n : ℕ) : ∑ i ∈ range n, d i = f n := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [sum_range_succ, ih, hd]
  induction N with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => ((↑(n+1 : ℕ) : ℤ) - i) * d i),
      hd n, ← pref n, ← add_assoc, ← sum_add_distrib]
    push_cast
    congr 1
    · apply sum_congr rfl
      intro i _
      ring
    · ring

lemma peak (f : ℕ → ℤ) (h0 : f 0 = 0)
    (h : ∀ i, |f (i+1)| ≤ |f i| + 1) (i : ℕ) :
    |f i|^2 ≤ 2 * ∑ j ∈ range (i+1), |f j| := by
  induction i with
  | zero => simp [h0]
  | succ i ih =>
    rw [sum_range_succ]
    have le := h i
    have hsq : |f (i+1)|^2 ≤ |f i|^2 + 2 * |f (i+1)| := by
      rcases le_total |f (i+1)| |f i| with hle |hle
      · have := pow_le_pow_left₀ (abs_nonneg _) hle 2
        linarith [abs_nonneg (f (i+1))]
      · nlinarith [mul_nonneg (sub_nonneg.mpr le)
          (add_nonneg (abs_nonneg (f i)) (abs_nonneg (f (i+1))))]
    linarith

lemma interpolation (f : ℕ → ℤ) (h0 : f 0 = 0)
    (h : ∀ i, |f (i+1)| ≤ |f i| + 1) (n : ℕ) :
    (∑ i ∈ range n, (f i)^2)^2 ≤ 2 * (∑ i ∈ range n, |f i|)^3 := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨m, hm, hmax⟩ := exists_max_image (range n) (fun i => |f i|)
    (nonempty_range_iff.mpr hn)
  have hp : |f m|^2 ≤ 2 * ∑ i ∈ range n, |f i| := by
    refine (peak f h0 h m).trans (mul_le_mul_of_nonneg_left ?_ (by decide))
    apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt (mem_range.mp hm)))
    intro i _ _
    exact abs_nonneg _
  have hs : (∑ i ∈ range n, (f i)^2) ≤ |f m| * ∑ i ∈ range n, |f i| := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hmax i hi) (abs_nonneg _)
  refine (pow_le_pow_left₀ (sum_nonneg (fun i _ => sq_nonneg (f i))) hs 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans (by ring_nf; exact le_rfl)

lemma score_step (i : ℕ) : |a (i+1)| ≤ |a i| + 1 := by
  rw [step]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  split
  · norm_num
  · generalize (OeisA92243.primeGap (i+1) : ℤ) - OeisA92243.primeGap i = z
    rcases lt_trichotomy z 0 with hz | hz | hz
    · rw [Int.sign_eq_neg_one_of_neg hz]
      norm_num
    · simp [hz]
    · rw [Int.sign_eq_one_of_pos hz]
      norm_num

lemma excursion (n t : ℕ)
    (hs : (∑ i ∈ range n, a i) ≤ (n : ℤ) * t)
    (he : 54 * ((n : ℤ) * t)^3 < (∑ i ∈ range n, (a i)^2)^2) :
    ∃ i < n, a i < -(t : ℤ) := by
  by_contra! h
  have hab : (∑ i ∈ range n, |a i|) ≤ 3 * ((n : ℤ) * t) := by
    calc
      _ ≤ ∑ i ∈ range n, (a i + 2 * (t : ℤ)) := by
        apply sum_le_sum
        intro i hi
        have := h i (mem_range.mp hi)
        rw [abs_le]
        constructor <;> omega
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        linarith
  have hv := pow_le_pow_left₀ (sum_nonneg (fun i _ => abs_nonneg (a i))) hab 3
  have hi := interpolation a (by rfl) score_step n
  linarith

theorem deep (h1 : H1) (h2 : H2) (B : ℕ) : ∃ i, a i < -(B : ℤ) := by
  obtain ⟨T,hT⟩ := h2
  obtain ⟨t,N,ht,hn,ha⟩ := h1 (T+B)
  have hs : (∑ i ∈ range (N+1), a i) ≤ (↑(N+1 : ℕ) : ℤ) * t := by
    rw [area a _ (by rfl) step N, Nat.cast_add, Nat.cast_one]
    exact ha
  obtain ⟨i,_,hi⟩ := excursion (N+1) t hs (hT t (N+1) (by omega) hn)
  exact ⟨i, by omega⟩

theorem main : H1 → H2 → type_of% @OeisA92243.conjecture5 := by
  intro h1 h2 hfin
  obtain ⟨b,hb⟩ := (hfin.image a).bddBelow
  obtain ⟨i,hi⟩ := deep h1 h2 b.natAbs
  have hn : a i < 0 := by omega
  have : b ≤ a i := hb ⟨i, hn, rfl⟩
  omega

end OMA.R_OeisA92243_conjecture5_R2
