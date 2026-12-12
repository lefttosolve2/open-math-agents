import OMAStatements.S_mo_501971
import Mathlib

-- Problem: mo-501971
-- Upstream: https://mathoverflow.net/questions/501971
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_501971
open OMA.S_mo_501971
variable {N : ℕ}

lemma foldSum (f : Fin N → ℤ) :
    (List.finRange N).foldl (fun z i => z + f i) 0 = ∑ i, f i := by
  have aux (l : List (Fin N)) (z : ℤ) :
      l.foldl (fun t i => t + f i) z = z + (l.map f).sum := by
    induction l generalizing z with
    | nil => simp
    | cons i l ih => simp [ih, add_assoc]
  rw [aux, zero_add, ← List.sum_toFinset f (List.nodup_finRange N), List.toFinset_finRange]

def pair (x w v : Fin N → ℤ) (i j : Fin N) :=
  (x i - x j) * (v i * w j - w i * v j)

lemma identity (x w v : Fin N → ℤ) :
    ∑ i, ∑ j, pair x w v i j =
      2 * ((∑ i, x i * v i) * (∑ j, w j) - (∑ i, x i * w i) * (∑ j, v j)) := by
  have h (i j : Fin N) : pair x w v i j =
      x i * v i * w j - x i * w i * v j - v i * (x j * w j) + w i * (x j * v j) := by
    unfold pair
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

lemma nn (r a : Fin N → ℕ) (R p q : ℕ) (i : Fin N) :
    0 ≤ wTerm r a R p q i := by unfold wTerm; positivity

lemma pos {r a : Fin N → ℕ} {R p q : ℕ} {i : Fin N}
    (hp : 0 < p) (hq : 0 < q) (hi : 0 < a i) :
    0 < wTerm r a R p q i := by unfold wTerm; positivity

lemma cross {r a : Fin N → ℕ} {R p q u v : ℕ} {i j : Fin N}
    (hr : r i ≤ R) (h : r j ≤ r i) (hs : p * v ≤ u * q) :
    wTerm r a R p q i * wTerm r a R u v j ≤
    wTerm r a R u v i * wTerm r a R p q j := by
  let d := 2 * (r i - r j)
  have he : 2 * r i = 2 * r j + d := by unfold d; omega
  have hf : 2 * (R - r j) = 2 * (R - r i) + d := by unfold d; omega
  have ht : (p : ℤ) * v ≤ (u : ℤ) * q := by exact_mod_cast hs
  have hb := pow_le_pow_left₀ (by positivity) ht d
  rw [mul_pow, mul_pow] at hb
  unfold wTerm
  rw [he, hf]
  simp only [pow_add]
  let c := (a i : ℤ) * a j * (p : ℤ) ^ (2*r j) * (u : ℤ) ^ (2*r j) *
    (q : ℤ) ^ (2*(R-r i)) * (v : ℤ) ^ (2*(R-r i))
  convert! mul_le_mul_of_nonneg_left hb (show 0 ≤ c by unfold c; positivity) using 1 <;>
    unfold c <;> ring

lemma small {r a : Fin N → ℕ} {R p q D : ℕ} {i j : Fin N}
    (hr : r i ≤ R) (h : r j < r i) (hj : 0 < a j) (hs : p * D < q) :
    (D : ℤ) * wTerm r a R p q i ≤ (a i : ℤ) * wTerm r a R p q j := by
  let d := 2 * (r i - r j)
  have he : 2 * r i = 2 * r j + d := by unfold d; omega
  have hf : 2 * (R - r j) = 2 * (R - r i) + d := by unfold d; omega
  have hd : D * p ^ d ≤ a j * q ^ d := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by unfold d; omega)
    rw [hk, pow_succ, pow_succ]
    by_cases hz : D = 0
    · simp [hz]
    have hp : p ≤ q := le_trans (Nat.le_mul_of_pos_right p (by omega)) hs.le
    calc
      _ = p ^ k * (p * D) := by ring
      _ ≤ q ^ k * q := Nat.mul_le_mul (Nat.pow_le_pow_left hp k) hs.le
      _ ≤ _ := Nat.le_mul_of_pos_left _ hj
  have hb : (D : ℤ) * (p : ℤ) ^ d ≤ (a j : ℤ) * (q : ℤ) ^ d := by exact_mod_cast hd
  unfold wTerm
  rw [he, hf]
  simp only [pow_add]
  let c := (a i : ℤ) * (p : ℤ) ^ (2*r j) * (q : ℤ) ^ (2*(R-r i))
  convert! mul_le_mul_of_nonneg_left hb (show 0 ≤ c by unfold c; positivity) using 1 <;>
    unfold c <;> ring

end OMA.Aux_mo_501971

open OMA.S_mo_501971 OMA.Aux_mo_501971

theorem OMA.solution : type_of% @OMA.S_mo_501971.main := by
  constructor
  · intro N R r a hr ha
    simp only [knNormSq, knMomentNum, knSecondNum, foldSum]
    let x := fun i => (r i : ℤ)
    have total (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
        0 < ∑ i, wTerm r a R p q i := by
      obtain ⟨i, hi⟩ := ha
      exact lt_of_lt_of_le (pos hp hq hi)
        (Finset.single_le_sum (fun j _ => nn r a R p q j) (Finset.mem_univ i))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q hp hq
      let w := wTerm r a R p q
      let v := fun i => x i * w i
      have form (i j) : pair x w v i j = (x i - x j)^2 * w i * w j := by
        unfold pair v
        ring
      have hn (i j) : 0 ≤ pair x w v i j := by
        rw [form]
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (nn _ _ _ _ _ _)) (nn _ _ _ _ _ _)
      have hi := identity x w v
      simp only [v, ← mul_assoc] at hi
      have ht : 0 ≤ ∑ i, ∑ j, pair x w v i j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j
      refine ⟨total p q hp hq, ?_, ?_⟩
      · unfold v at ht
        unfold x w at hi ht
        linarith only [hi, ht]
      have hz : (∑ i, ∑ j, pair x w v i j) = 0 ↔ ∀ i j, pair x w v i j = 0 := by
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hn i j)]
        simp only [Finset.mem_univ, forall_const,
          Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn _ j)]
      constructor
      · intro he i j ai aj
        have hzero : (∑ i, ∑ j, pair x w v i j) = 0 := by
          unfold v x w
          unfold x w at hi
          linarith only [hi, he]
        have h := hz.mp hzero i j
        rw [form] at h
        have wi : 0 < w i := pos hp hq ai
        have wj : 0 < w j := pos hp hq aj
        by_contra ne
        have nx : x i ≠ x j := by unfold x; exact_mod_cast ne
        exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr nx)) wi.ne') wj.ne') h
      · intro he
        have hzero := hz.mpr (by
          intro i j
          rw [form]
          by_cases ai : 0 < a i
          · by_cases aj : 0 < a j
            · simp [x, he i j ai aj]
            · simp [w, wTerm, Nat.eq_zero_of_not_pos aj]
          · simp [w, wTerm, Nat.eq_zero_of_not_pos ai])
        unfold v x w at hzero
        unfold x w at hi
        linarith only [hi, hzero]
    · intro p q u v _ _ _ _ hs
      let w := wTerm r a R p q
      let z := wTerm r a R u v
      have aux (i j) (h : r j ≤ r i) : 0 ≤ pair x w z i j := by
        apply mul_nonneg (sub_nonneg.mpr (show x j ≤ x i by unfold x; exact_mod_cast h))
        exact sub_nonneg.mpr (cross (hr i) h hs)
      have ht : 0 ≤ ∑ i, ∑ j, pair x w z i j := by
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        rcases le_total (r j) (r i) with h | h
        · exact aux i j h
        · rw [show pair x w z i j = pair x w z j i by unfold pair; ring]
          exact aux j i h
      rw [identity] at ht
      unfold x w z at ht
      linarith only [ht]
    · intro b hb p q _ _
      have he : (∑ i, x i * wTerm r a R p q i) = (b : ℤ) * ∑ i, wTerm r a R p q i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : 0 < a i
        · rw [show x i = b by unfold x; rw [hb i hi]]
        · simp [wTerm, Nat.eq_zero_of_not_pos hi]
      exact ⟨he, by rw [neg_mul]; exact congrArg Neg.neg he⟩
    · rintro b hb ⟨j, hj, hjb⟩
      constructor
      · intro p q _ _
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : 0 < a i
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb i hi) (nn _ _ _ _ _ _)
        · simp [wTerm, Nat.eq_zero_of_not_pos hi]
      intro e f he _
      let C := ∑ i, f * r i * a i
      let D := C + 1
      have hd : 0 < D := Nat.succ_pos _
      refine ⟨D, hd, ?_⟩
      intro p q hp hq hs
      let w := wTerm r a R p q
      let T := ∑ i, w i
      have ht : 0 < T := total p q hp hq
      have hjt : w j ≤ T :=
        Finset.single_le_sum (fun i _ => nn r a R p q i) (Finset.mem_univ j)
      have bound (i) : (D : ℤ) * (f * (x i * w i - b * w i)) ≤
          (f : ℤ) * r i * a i * T := by
        by_cases hi : 0 < a i
        · rcases (hb i hi).eq_or_lt with h | h
          · unfold x
            rw [h, sub_self, mul_zero, mul_zero]
            positivity
          have hw : (D : ℤ) * w i ≤ (a i : ℤ) * T :=
            (small (hr i) (hjb.trans_lt h) hj hs).trans
              (mul_le_mul_of_nonneg_left hjt (by positivity))
          have wi : 0 ≤ w i := nn _ _ _ _ _ _
          unfold x
          nlinarith only [mul_le_mul_of_nonneg_left hw
            (show 0 ≤ (f : ℤ) * r i by positivity),
            show 0 ≤ (D : ℤ) * f * b * w i by positivity]
        · simp [w, wTerm, Nat.eq_zero_of_not_pos hi]
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
      have hc : (C : ℤ) = ∑ i, (f : ℤ) * r i * a i := by unfold C; push_cast; rfl
      rw [← hc] at hsum
      have hlt : (C : ℤ) * T < (D : ℤ) * (e * T) := by
        rw [← mul_assoc]
        apply mul_lt_mul_of_pos_right _ ht
        exact_mod_cast (show C < D * e from lt_of_lt_of_le (Nat.lt_succ_self C)
          (Nat.le_mul_of_pos_right D he))
      exact lt_of_mul_lt_mul_left (hsum.trans_lt hlt) (by positivity : (0 : ℤ) ≤ D)
  · intro M n I vol S H addI mulI oneI
    have constI (c : ℤ) : I (fun _ => c) = c * vol := by
      simpa only [mul_one, oneI] using mulI c (fun _ => 1)
    let g := fun x => vol * S x - I S
    have zero : I g = 0 := by
      have h := addI g (fun _ => I S)
      simp only [g, sub_add_cancel, mulI, constI] at h
      linarith
    have shift (c : ℤ) : futakiNum I vol S (fun x => H x + c) = futakiNum I vol S H := by
      change I (fun x => (H x + c) * g x) = I (fun x => H x * g x)
      simp only [add_mul, addI, mulI c, zero, mul_zero, add_zero]
    refine ⟨?_, zero, shift, ?_, ?_⟩
    · induction n with
      | zero => simp [factNat]
      | succ n ih => rw [factNat]; positivity
    · intro c d F hf
      rw [shift, hf]
      exact Prod.ext ((mulI c g).trans (by rw [zero, mul_zero])) rfl
    · intro s hs
      rw [show S = fun _ => s from funext hs]
      simp [futakiNum, constI, mul_comm vol s]
