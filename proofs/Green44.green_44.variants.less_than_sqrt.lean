import FormalConjectures.GreensOpenProblems.«44»

/-! Second-moment sieve using iterated interval averages with `range` mass transfer. -/

noncomputable section
open Finset

namespace OMA.G44

def avg (H : ℕ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  (∑ t ∈ range H, f (x - t)) / H

def smooth (H : ℕ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f => f
  | k + 1, f => avg H (smooth H k f)

def ZeroBlock (q : ℕ) (f : ℤ → ℝ) : Prop :=
  ∀ x, ∑ t ∈ range q, f (x - t) = 0

lemma zeroBlock_smooth {q H : ℕ} {f : ℤ → ℝ} (h : ZeroBlock q f) (k : ℕ) :
    ZeroBlock q (smooth H k f) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro x
    simp only [smooth, avg, ← sum_div, sum_comm (s := range q) (t := range H)]
    refine div_eq_zero_iff.mpr (Or.inl (sum_eq_zero fun t _ => ?_))
    simpa only [sub_right_comm] using ih (x - t)

lemma smooth_small {q H : ℕ} {f : ℤ → ℝ} {B : ℝ} (h : ZeroBlock q f)
    (hf : ∀ x, |f x| ≤ B) (hq : 0 < q) (hH : 3 * q ≤ H) (k : ℕ) (x : ℤ) :
    |smooth H k f x| ≤ B / 3 ^ k := by
  induction k generalizing x with
  | zero => simpa [smooth] using hf x
  | succ k ih =>
    have hHp : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    have hB : 0 ≤ B := (abs_nonneg _).trans (hf 0)
    have hbk (l : ℕ) (y : ℤ) : ∑ t ∈ range (l * q), smooth H k f (y - t) = 0 := by
      induction l with
      | zero => simp
      | succ l ihl =>
        rw [Nat.succ_mul, sum_range_add, ihl, zero_add]
        simpa only [Nat.cast_add, sub_add_eq_sub_sub] using zeroBlock_smooth h k (y - ↑(l * q))
    have hsplit : ∑ t ∈ range H, smooth H k f (x - t) =
        ∑ t ∈ range (H % q), smooth H k f (x - ↑(H / q * q + t)) := by
      have hdiv : H / q * q + H % q = H := by rw [Nat.mul_comm]; exact Nat.div_add_mod H q
      conv_lhs => arg 1; rw [← hdiv]
      rw [sum_range_add, hbk, zero_add]
    have hmod : (3 : ℝ) * (H % q : ℕ) ≤ H := by
      exact_mod_cast (show 3 * (H % q) ≤ H by have := Nat.mod_lt H hq; omega)
    rw [smooth, avg, abs_div, abs_of_pos hHp, pow_succ, ← div_div, div_le_iff₀ hHp, hsplit]
    calc |∑ t ∈ range (H % q), smooth H k f (x - ↑(H / q * q + t))|
        ≤ ∑ t ∈ range (H % q), |smooth H k f (x - ↑(H / q * q + t))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ range (H % q), (B / 3 ^ k) := sum_le_sum fun _ _ => ih _
      _ = (H % q : ℕ) * (B / 3 ^ k) := by simp
      _ ≤ B / 3 ^ k / 3 * H := by nlinarith [div_nonneg hB (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k)]

lemma smooth_le {H : ℕ} (hH : 0 < H) {f : ℤ → ℝ} {B : ℝ}
    (hf : ∀ x, f x ≤ B) (k : ℕ) (x : ℤ) : smooth H k f x ≤ B := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih =>
    rw [smooth, avg, div_le_iff₀ (by exact_mod_cast hH : (0 : ℝ) < H)]
    simpa [mul_comm] using sum_le_sum (s := range H) fun t _ => ih (x - t)

lemma smooth_sum {ι : Type*} (s : Finset ι) (g : ι → ℤ → ℝ) (H k : ℕ) (x : ℤ) :
    smooth H k (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, smooth H k (g i) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [smooth, avg, ih, ← sum_div, sum_comm (s := range H) (t := s)]

lemma smooth_nonneg (H k : ℕ) {f : ℤ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℤ) :
    0 ≤ smooth H k f x := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih => exact div_nonneg (sum_nonneg fun _ _ => ih _) (Nat.cast_nonneg _)

lemma mass_le {H : ℕ} (hH : 0 < H) {f : ℤ → ℝ} (hf : ∀ x, 0 ≤ f x) (M k : ℕ) :
    ∑ x ∈ range M, f (x : ℤ) ≤ ∑ x ∈ range (M + k * H), smooth H k f (x : ℤ) := by
  induction k with
  | zero => simp [smooth]
  | succ k ih =>
    refine ih.trans ?_
    simp only [smooth, avg, Nat.succ_mul, ← Nat.add_assoc, ← sum_div, sum_comm (t := range H)]
    rw [le_div_iff₀ (by exact_mod_cast hH : (0 : ℝ) < H)]
    calc (∑ x ∈ range (M + k * H), smooth H k f (x : ℤ)) * H
        = ∑ _ ∈ range H, ∑ x ∈ range (M + k * H), smooth H k f (x : ℤ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun t ht => by
          have htH : t < H := mem_range.mp ht
          have hnn := smooth_nonneg H k hf
          calc ∑ x ∈ range (M + k * H), smooth H k f (x : ℤ)
              = ∑ x ∈ range (M + k * H), smooth H k f (((t + x : ℕ) : ℤ) - t) := by
                  refine sum_congr rfl fun x _ => ?_; push_cast; simp
            _ ≤ ∑ x ∈ range (t + (M + k * H)), smooth H k f ((x : ℤ) - t) := by
                  conv_rhs => rw [sum_range_add]
                  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => hnn _)
            _ ≤ ∑ x ∈ range (M + k * H + H), smooth H k f ((x : ℤ) - t) :=
                  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => hnn _

def score {p : ℕ} (A : Finset (ZMod p)) (z : ZMod p) : ℝ :=
  1 - if z ∈ A then (p : ℝ) / A.card else 0

lemma pair_zero {p q : ℕ} [NeZero p] [NeZero q] (hpq : p.Coprime q)
    (A : Finset (ZMod p)) (B : Finset (ZMod q)) (hb : B.card ≠ 0) :
    ZeroBlock (p * q) (fun x => score A (x : ZMod p) * score B (x : ZMod q)) := by
  intro x
  classical
  let e := (ZMod.finEquiv (p * q)).toEquiv.trans
    ((Equiv.subLeft (x : ZMod (p * q))).trans (ZMod.chineseRemainder hpq).toEquiv)
  rw [← Fin.sum_univ_eq_sum_range]
  calc ∑ i : Fin (p * q), score A (((x - i.val : ℤ) : ZMod p)) * score B (((x - i.val : ℤ) : ZMod q))
      = ∑ i : Fin (p * q), score A (e i).1 * score B (e i).2 := by
          have hi : ∀ {m : ℕ} [NeZero m] (j : Fin m), ZMod.finEquiv m j = (j.val : ZMod m)
            | 0, _, j => Fin.elim0 j
            | m + 1, _, j => (ZMod.natCast_zmod_val (n := m + 1) j).symm
          refine sum_congr rfl fun i _ => ?_
          simp [e, Equiv.subLeft, hi, map_sub, map_natCast, map_intCast]
    _ = ∑ z : ZMod p × ZMod q, score A z.1 * score B z.2 :=
          e.sum_comp (fun z : ZMod p × ZMod q => score A z.1 * score B z.2)
    _ = 0 := by
          rw [Fintype.sum_prod_type]
          have hB : ∑ b : ZMod q, score B b = 0 := by
            simp [score, sum_sub_distrib, sum_ite_mem, ZMod.card, hb, mul_div_cancel₀]
          simp [← mul_sum, hB]

end OMA.G44

open OMA.G44 in
theorem OMA.solution : type_of% @Green44.green_44.variants.less_than_sqrt := by
  classical
  intro N p A
  dsimp only
  intro hp hm hN hA
  let pick (i : Fin 997) : Fin 1000 := ⟨i.val + 3, by omega⟩
  have hlarge (i : Fin 997) : 5 ≤ p (pick i) := by
    have := (hp 0).two_le
    have := hm (show (0 : Fin 1000) < 1 by decide)
    have := hm (show (1 : Fin 1000) < 2 by decide)
    have := hm (show (2 : Fin 1000) < pick i from by change 2 < i.val + 3; omega)
    omega
  let g (i : Fin 997) (y : ℤ) : ℝ := score (A (pick i)) (y : ZMod (p (pick i)))
  have hg (i : Fin 997) (y : ℤ) : |g i y| ≤ 3 / 2 := by
    simp only [g, score]; split_ifs
    · have h1 := hA (pick i); have h2 := hlarge i
      have hc : (0 : ℝ) < (A (pick i)).card := by exact_mod_cast (by omega : 0 < (A (pick i)).card)
      have hu : (2 : ℝ) * p (pick i) ≤ 5 * (A (pick i)).card := by exact_mod_cast (by omega : 2 * p (pick i) ≤ 5 * (A (pick i)).card)
      rw [abs_le]; constructor
      · linarith [(div_le_iff₀ hc).mpr (by linarith : (p (pick i) : ℝ) ≤ 5 / 2 * (A (pick i)).card)]
      · linarith [div_nonneg (Nat.cast_nonneg (p (pick i)) : (0 : ℝ) ≤ p (pick i)) hc.le]
    · norm_num
  have hprod (i j : Fin 997) (y : ℤ) : |g i y * g j y| ≤ 9 / 4 := by
    rw [abs_mul]; nlinarith [hg i y, hg j y, abs_nonneg (g i y), abs_nonneg (g j y)]
  have hN0 : 0 < N := by omega
  have hmom (x : ℤ) : smooth (3 * N) 7 (fun y => (∑ i : Fin 997, g i y) ^ 2) x ≤
      997 * (9 / 4 + 997 * (9 / 4 / 2187)) := by
    have hid : (fun y => (∑ i : Fin 997, g i y) ^ 2) = fun y => ∑ i, ∑ j, g i y * g j y := by
      funext y; simp [sq, sum_mul, mul_sum]; exact sum_comm
    rw [hid, smooth_sum]; simp only [smooth_sum]
    calc ∑ i : Fin 997, ∑ j : Fin 997, smooth (3 * N) 7 (fun y => g i y * g j y) x
        ≤ ∑ i : Fin 997, ∑ j : Fin 997, ((if j = i then (9 : ℝ) / 4 else 0) + 9 / 4 / 2187) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          split_ifs with hij
          · exact (smooth_le (by omega) (fun y => (le_abs_self _).trans (hprod i j y)) 7 x).trans (by norm_num)
          · have ha := hp (pick i); have hb := hp (pick j)
            have : NeZero (p (pick i)) := ⟨ha.ne_zero⟩
            have : NeZero (p (pick j)) := ⟨hb.ne_zero⟩
            have hab : p (pick i) ≠ p (pick j) := fun h => hij (Fin.ext (by
              have := congrArg Fin.val (hm.injective h); dsimp [pick] at this; omega)).symm
            have hqN : p (pick i) * p (pick j) ≤ N :=
              (Nat.mul_le_mul (hm.monotone (Fin.le_last _)) (hm.monotone (Fin.le_last _))).trans
                (by simpa [sq] using hN.le)
            have hz := pair_zero ((Nat.coprime_primes ha hb).mpr hab) (A (pick i)) (A (pick j))
              (by have := hA (pick j); have := hlarge j; omega)
            have hsm := smooth_small hz (hprod i j) (Nat.mul_pos ha.pos hb.pos) (by omega : 3 * (p (pick i) * p (pick j)) ≤ 3 * N) 7 x
            exact (le_abs_self _).trans (by norm_num at hsm ⊢; exact hsm)
      _ = _ := by simp [sum_add_distrib]; ring
  let R := (Icc 1 N).filter (fun x : ℕ => ∀ i, (x : ZMod (p i)) ∉ A i)
  have hsub : R ⊆ range (N + 1) := fun x hx => mem_range.mpr (by have := (mem_Icc.mp (mem_filter.mp hx).1).2; omega)
  let W (y : ℤ) : ℝ := (∑ i : Fin 997, g i y) ^ 2
  have hmass : (R.card : ℝ) * 997 ^ 2 ≤ ∑ x ∈ range (N + 1), W (x : ℤ) := by
    calc (R.card : ℝ) * 997 ^ 2
        = ∑ x ∈ R, W (x : ℤ) := by
            rw [← nsmul_eq_mul, ← sum_const]
            refine sum_congr rfl fun u hu => ?_
            simp [W, g, score, (mem_filter.mp hu).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hbound : (R.card : ℝ) * 997 ^ 2 ≤
      ((N + 1 + 7 * (3 * N) : ℕ) : ℝ) * (997 * (9 / 4 + 997 * (9 / 4 / 2187))) := by
    refine (hmass.trans (mass_le (f := W) (by omega : 0 < 3 * N) (fun _ => sq_nonneg _) (N + 1) 7)).trans ?_
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      sum_le_sum (s := range (N + 1 + 7 * (3 * N))) fun x _ => hmom x
  have hcast : ((N + 1 + 7 * (3 * N) : ℕ) : ℝ) = 22 * (N : ℝ) + 1 := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  change 10 * R.card ≤ N
  exact_mod_cast (show 10 * (R.card : ℝ) ≤ N by rw [hcast] at hbound; nlinarith)

end
