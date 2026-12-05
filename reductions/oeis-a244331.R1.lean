import OMAStatements.S_oeis_a244331
import Mathlib

-- Credit: @tch1001
namespace OMA.R_oeis_a244331_R1
open OMA.S_oeis_a244331

private theorem lengths (k : ℕ) : L (k+1) = L k + (Nat.digits 2 (k+1)).length := by
  unfold L
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k+1)]

private theorem length_growth (a k : ℕ) : L a + k ≤ L (k+a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+a = (k+a)+1 by omega, lengths]
    have h := (Nat.lt_digits_length_iff (b := 2) (k := 0) (by decide) (k+a+1)).2 (by simp)
    omega

private theorem constant_bounds : 6 / 7 < C ∧ C < 7 / 8 := by
  let f (k : ℕ) : ℝ := ((k+1 : ℕ) : ℝ) / 2 ^ L (k+1)
  have pos (k) : 0 ≤ f k := by dsimp [f]; positivity
  have cut : L 4 = 8 := by decide
  have bound (k : ℕ) : f (k+4) ≤ (1 / 128 : ℝ) / 2 / 2^k := by
    have hd := Nat.lt_base_pow_length_digits (b := 2) (m := k+4+1) (by decide)
    have hr : ((k+4+1 : ℕ) : ℝ) ≤ (2 : ℝ)^(Nat.digits 2 (k+4+1)).length := by exact_mod_cast hd.le
    have hl := length_growth 4 k
    rw [cut] at hl
    have hp : (2:ℝ)^(8+k) ≤ 2^L (k+4) := pow_le_pow_right₀ (by norm_num) hl
    dsimp [f]
    rw [lengths, pow_add]
    calc
      _ ≤ 1 / (2 : ℝ)^L (k+4) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ 2^L (k+4) by positivity)]
      _ ≤ 1 / (2:ℝ)^(8+k) := one_div_le_one_div_of_le (by positivity) hp
      _ = _ := by rw [pow_add]; ring
  have hs : Summable (fun k => f (k+4)) :=
    Summable.of_nonneg_of_le (fun k => pos _) bound (summable_geometric_two' _)
  have total := ((summable_nat_add_iff 4).1 hs).sum_add_tsum_nat_add 4
  have he : C = (∑ k ∈ Finset.range 4, f k) + ∑' k, f (k+4) := total.symm
  have hsum : (∑ k ∈ Finset.range 4, f k) = 55 / 64 := by
    norm_num [Finset.sum_range_succ, f, show L 1 = 1 by decide,
      show L 2 = 3 by decide, show L 3 = 5 by decide, cut]
  have lower : 0 ≤ ∑' k, f (k+4) := tsum_nonneg (fun k => pos (k+4))
  have upper := hs.tsum_le_tsum bound (summable_geometric_two' _)
  rw [tsum_geometric_two'] at upper
  rw [he, hsum]
  constructor <;> linarith


private theorem initial_quotients : t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 6 := by
  obtain ⟨lo, hi⟩ := constant_bounds
  have hp : 0 < C := by linarith
  have h₀ : ⌊C⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hf : Int.fract C = C := by simp [Int.fract,h₀]
  have invlo : 8 / 7 < C⁻¹ := by rw [← one_div, lt_div_iff₀ hp]; linarith
  have invhi : C⁻¹ < 7 / 6 := by rw [← one_div, div_lt_iff₀ hp]; linarith
  have h₁ : ⌊C⁻¹⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hf₁ : Int.fract C⁻¹ = C⁻¹-1 := by simp [Int.fract,h₁]
  have hpos : 0 < C⁻¹-1 := by linarith
  have h₂ : ⌊(C⁻¹-1)⁻¹⌋ = 6 := by
    apply Int.floor_eq_iff.mpr
    rw [← one_div]
    constructor
    · apply (le_div_iff₀ hpos).2; norm_num; linarith
    · apply (div_lt_iff₀ hpos).2; norm_num; linarith
  have s₀ := GenContFract.of_s_head (v := C) (by rw [hf]; exact hp.ne')
  have s₁ := GenContFract.of_s_head (v := C⁻¹) (by rw [hf₁]; exact hpos.ne')
  change (GenContFract.of C).s.get? 0 = _ at s₀
  change (GenContFract.of C⁻¹).s.get? 0 = _ at s₁
  have ss := GenContFract.of_s_succ C 0
  rw [hf, s₁, hf₁, h₂] at ss
  rw [hf,h₁] at s₀
  have at_index (n : ℕ) (z : ℤ) (hz : (GenContFract.of C).s.get? n = some ⟨1,(z : ℝ)⟩) :
      t (n+1) = ⌊(z : ℝ)⌋₊ := by
    unfold t GenContFract.partDens
    change (match Option.map GenContFract.Pair.b ((GenContFract.of C).s.get? n) with
      | some b => ⌊b⌋₊ | none => 0) = _
    rw [hz]
    rfl
  exact ⟨by simp [t,h₀], by simpa using at_index 0 1 s₀, by simpa using at_index 1 6 ss⟩




private theorem weighted_sum (n : ℕ) : NCD (n+1) = (n : ℤ)*2^(n+1)-n := by
  induction n with
  | zero => norm_num [NCD]
  | succ n ih =>
    unfold NCD at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1+1)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [pow_succ 2 (n+1)]
    linarith only [ih]

private theorem weights (n : ℕ) :
    ((∑ k ∈ Finset.range (n+2), b k : ℕ) : ℤ) = 2^(n+2) - 2 * (n+2 : ℕ) + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+2 = (n+2)+1 by omega, Finset.sum_range_succ, Nat.cast_add, ih]
    have hp : 2 ≤ 2^(n+2) := Nat.le_trans (by decide : 2 ≤ 2^1)
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [show b (n+2) = 2^(n+2)-2 by simp [b], Nat.cast_sub hp]
    simp [pow_succ]
    ring

private theorem bracket {r : ℕ → ℕ} (hr : StrictMono r) (h0 : r 0 = 0) (j : ℕ) :
    ∃ k, r k ≤ j ∧ j < r (k+1) := by
  have he : ∃ k, j < r k := ⟨j+1, (Nat.lt_succ_self j).trans_le (hr.id_le (j+1))⟩
  classical
  cases h : Nat.find he with
  | zero => have hh := Nat.find_spec he; rw [h,h0] at hh; omega
  | succ k =>
    refine ⟨k, ?_, by simpa [h] using Nat.find_spec he⟩
    exact le_of_not_gt (Nat.find_min he (by omega))

private theorem enumerate {r : ℕ → ℕ} (hr : StrictMono r) (h0 : r 0 = 0)
    (grow : StrictMono (fun n => t (r n)))
    (gap : ∀ n j, r n < j → j < r (n+1) → t j ≤ t (r n)) :
    ∀ n, Nat.nth IsRecord n = r n := by
  have occurs (n : ℕ) : IsRecord (r n) := by
    intro j hj
    obtain ⟨k, hk, hk'⟩ := bracket hr h0 j
    have hkn : k < n := hr.lt_iff_lt.mp (hk.trans_lt hj)
    apply lt_of_le_of_lt _ (grow hkn)
    by_cases he : r k = j
    · simp [he]
    · exact gap k j (by omega) hk'
  have includes (j : ℕ) (hj : IsRecord j) : j ∈ Set.range r := by
    obtain ⟨k, hk, hk'⟩ := bracket hr h0 j
    refine ⟨k, ?_⟩
    by_contra hn
    have hkj : r k < j := by omega
    exact (not_lt_of_ge (gap k j hkj hk')) (hj _ hkj)
  have inf : (Set.ofPred IsRecord).Infinite :=
    (Set.infinite_range_of_injective hr.injective).mono (by rintro _ ⟨k,rfl⟩; exact occurs k)
  intro n
  have hi := Nat.nth_comp_of_strictMono (n := n) hr includes (by intro hf; exact (inf hf).elim)
  simpa [show (fun j => IsRecord (r j)) = (fun _ => True) by funext j; exact propext ⟨fun _ => trivial, fun _ => occurs j⟩] using hi.symm

/-
At the start of a binary block write m = 2^s. Continue encoding m, m+1, ...
with a fixed width of s+1 bits, allowing carries beyond that width.
The resulting infinite arithmetic-geometric series gives a rational number.
Use its even-length continued fraction expansion: a rational with canonical
expansion of odd length can split its last term into the preceding integer
and a final one. The index following that expansion is a candidate record.

The candidate positions follow the block-boundary pattern in J. K. Sikora,
Analysis of the High Water Mark Convergents of Champernowne's Constant in
Various Bases, arXiv:1408.0261, Conjecture 5 and Exception 5.1.

The first hypothesis concerns the size of those particular partial quotients.
The second asks how large the other partial quotients can get between them.
The three initial strict records are verified from the defining series above.
-/
def H1 : Prop :=
  let r := fun s : ℕ =>
    if s < 3 then s else
      let m : ℕ := 2^s
      let scale : ℚ := 2^(s+1)
      let start := ∑ k ∈ Finset.Icc 1 (m-1), (k : ℚ) / 2^L k
      let approx := start + ((m : ℚ)/(scale-1) + 1/(scale-1)^2) / 2^L (m-1)
      let depth := sInf {i : ℕ | (GenContFract.of approx).TerminatedAt i}
      2 * ((depth+2)/2)
  ∀ n : ℕ, 3 ≤ n →
    let d := 2^(n+1) - 2*(n+1) + 1
    2^(d-1) ≤ t (r n) ∧ t (r n) < 2^d

def H2 : Prop :=
  let r := fun s : ℕ =>
    if s < 3 then s else
      let m : ℕ := 2^s
      let scale : ℚ := 2^(s+1)
      let start := ∑ k ∈ Finset.Icc 1 (m-1), (k : ℚ) / 2^L k
      let approx := start + ((m : ℚ)/(scale-1) + 1/(scale-1)^2) / 2^L (m-1)
      let depth := sInf {i : ℕ | (GenContFract.of approx).TerminatedAt i}
      2 * ((depth+2)/2)
  StrictMono r ∧ ∀ n j : ℕ, r n < j → j < r (n+1) → t j ≤ t (r n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a244331.main := by
  let r := fun s : ℕ =>
    if s < 3 then s else
      let m : ℕ := 2^s
      let scale : ℚ := 2^(s+1)
      let start := ∑ k ∈ Finset.Icc 1 (m-1), (k : ℚ) / 2^L k
      let approx := start + ((m : ℚ)/(scale-1) + 1/(scale-1)^2) / 2^L (m-1)
      let depth := sInf {i : ℕ | (GenContFract.of approx).TerminatedAt i}
      2 * ((depth+2)/2)
  intro h1 h2
  change ∀ n : ℕ, 3 ≤ n → _ at h1
  obtain ⟨hr, gap⟩ : StrictMono r ∧ ∀ n j : ℕ, r n < j → j < r (n+1) → t j ≤ t (r n) := h2
  obtain ⟨p0,p1,p2⟩ := initial_quotients
  have bits (n : ℕ) : (Nat.digits 2 (t (r n))).length = ∑ k ∈ Finset.range (n+1), b k := by
    by_cases hsmall : n < 3
    · interval_cases n
      · change (Nat.digits 2 (t 0)).length = _; rw [p0]; decide
      · change (Nat.digits 2 (t 1)).length = _; rw [p1]; decide
      · change (Nat.digits 2 (t 2)).length = _; rw [p2]; decide
    · let d := 2^(n+1) - 2*(n+1) + 1
      obtain ⟨lo,hi⟩ : 2^(d-1) ≤ t (r n) ∧ t (r n) < 2^d := h1 n (by omega)
      have hlen := (Nat.lt_digits_length_iff (b := 2) (by decide) _).2 lo
      have hlen' := (Nat.digits_length_le_iff (b := 2) (by decide) _).2 hi
      have el : (Nat.digits 2 (t (r n))).length = d := by dsimp [d] at *; omega
      rw [el]
      have hpow : 2*(n+1) ≤ 2^(n+1) := by
        rw [pow_succ]
        have := Nat.lt_two_pow_self (n := n)
        omega
      have ha := weights (n-1)
      rw [show n-1+2 = n+1 by omega] at ha
      have de : (d : ℤ) = 2^(n+1) - 2 * ((n+1 : ℕ) : ℤ) + 1 := by
        simp [d, Nat.cast_sub hpow]
      exact_mod_cast de.trans ha.symm
  have grow : StrictMono (fun n => t (r n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_contra! hg
    have hl := Nat.le_length_digits_le 2 _ _ hg
    rw [bits (n+1), bits n, Finset.sum_range_succ _ (n+1)] at hl
    have hb : 0 < b (n+1) := by
      cases n with
      | zero => decide
      | succ n =>
        have hh : 2^2 ≤ (2:ℕ)^(n+1+1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        simp [b]; omega
    omega
  have locations := enumerate hr (by rfl : r 0 = 0) grow gap
  have f (n : ℕ) (hn : 1 ≤ n) : a n = ∑ k ∈ Finset.range n, b k := by
    obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
    simpa [a, locations] using bits j
  have g (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = 2^n-2*n+1 := by
    rw [f n (by omega)]
    have h := weights (n-2)
    simpa [show n-2+2 = n by omega] using h
  refine ⟨f,g,?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  rw [g _ hn, show k+2-1=k+1 by omega, weighted_sum (k+1), weighted_sum k]
  push_cast
  rw [show k+2=k+1+1 by omega, pow_succ 2 (k+1)]
  ring


end OMA.R_oeis_a244331_R1
