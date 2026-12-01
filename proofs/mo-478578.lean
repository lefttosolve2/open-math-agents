import OMAStatements.S_mo_478578
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open Finset OMA.S_mo_478578

private theorem sum_pairs {R : Type*} [AddCommMonoid R] (g : ℕ → R) (m : ℕ) :
    (∑ k ∈ Ico 1 (2 * m + 1), g k) =
      ∑ i ∈ range m, (g (2 * i + 1) + g (2 * i + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
      sum_Ico_succ_top (by omega : 1 ≤ 2 * m + 2),
      show 2 * m + 2 = (2 * m + 1) + 1 by omega,
      sum_Ico_succ_top (by omega : 1 ≤ 2 * m + 1), ih, sum_range_succ]
    exact add_assoc _ _ _

private theorem square_mod_two (x : ZMod 2) : x ^ 2 = x := by
  fin_cases x <;> rfl

private theorem form_cast (n : ℕ) (a b c x y : ℤ) :
    (form a b c x y : ZMod n) =
      (a : ZMod n) * (x : ZMod n) ^ 2 + (b : ZMod n) * (x : ZMod n) * (y : ZMod n) +
        (c : ZMod n) * (y : ZMod n) ^ 2 := by
  push_cast [form]
  rfl

private theorem linear_row (a b c : ℤ) (j k : ℕ) :
    (form a b c j k : ZMod 2) =
      ((a : ZMod 2) + (b : ZMod 2) * k) * j + (c : ZMod 2) * k := by
  rw [form_cast]
  push_cast
  rw [square_mod_two, square_mod_two]
  ring

private theorem nat_mod_two_cast (k : ℕ) :
    (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) :=
  (ZMod.natCast_mod k 2).symm

private theorem odd_prefix (k : ℕ) :
    (∑ j ∈ Ico 1 k, (j : ZMod 2)) = ((k / 2 : ℕ) : ZMod 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [sum_Ico_succ_top (by omega : 1 ≤ k + 1), ih, nat_mod_two_cast (k + 1), ← Nat.cast_add]
      congr 1
      omega

private theorem unrestricted_row (a b c : ℤ) (k : ℕ) :
    (∑ j ∈ Ico 1 k, (form a b c j k : ZMod 2)) =
      ((a : ZMod 2) + (b : ZMod 2) * k) * ((k / 2 : ℕ) : ZMod 2) := by
  simp_rw [linear_row, sum_add_distrib, ← mul_sum, odd_prefix, sum_const, Nat.card_Ico,
    nsmul_eq_mul]
  have hzero : (c : ZMod 2) * (((k - 1 : ℕ) : ZMod 2) * k) = 0 := by
    rw [nat_mod_two_cast k, nat_mod_two_cast (k - 1)]
    by_cases hk : k % 2 = 0
    · simp [hk]
    · have h : (k - 1) % 2 = 0 := by omega
      simp [h]
  rw [hzero, add_zero]

private theorem unrestricted_sum (p : ℕ) (a b c : ℤ) (hp : p % 2 = 1) :
    (∑ k ∈ Ico 1 p, ∑ j ∈ Ico 1 k, (form a b c j k : ZMod 2)) =
      (↑(a * (p / 2 : ℕ) ^ 2 + b * ((p / 2).choose 2 : ℤ)) : ZMod 2) := by
  let m := p / 2
  change _ = (↑(a * (m : ℤ) ^ 2 + b * (m.choose 2 : ℤ)) : ZMod 2)
  have hpm : p = 2 * m + 1 := by dsimp [m]; omega
  simp_rw [unrestricted_row]
  conv_lhs => rw [hpm, sum_pairs]
  have hpair (i : ℕ) :
      ((a : ZMod 2) + (b : ZMod 2) * (2 * i + 1 : ℕ)) *
          (((2 * i + 1) / 2 : ℕ) : ZMod 2) +
        ((a : ZMod 2) + (b : ZMod 2) * (2 * i + 2 : ℕ)) *
          (((2 * i + 2) / 2 : ℕ) : ZMod 2) =
        (a : ZMod 2) * (2 * i + 1 : ℕ) + (b : ZMod 2) * i := by
    have heven : ((2 * i + 2 : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 2).mpr (by omega)
    have hodd : ((2 * i + 1 : ℕ) : ZMod 2) = 1 :=
      ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
    rw [show (2 * i + 1) / 2 = i by omega, show (2 * i + 2) / 2 = i + 1 by omega,
      heven, hodd, Nat.cast_add, Nat.cast_one]
    simp only [mul_zero, mul_one, add_zero]
    calc
      _ = (a : ZMod 2) + (b : ZMod 2) * i + (1 + 1) * ((a : ZMod 2) * i) := by ring
      _ = _ := by rw [show (1 + 1 : ZMod 2) = 0 by rfl, zero_mul, add_zero]
  have hsquares : ∑ i ∈ range m, (2 * i + 1) = m ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  have hchoose : ∑ i ∈ range m, i = m.choose 2 := by
    rw [sum_range_id, Nat.choose_two_right]
  simp_rw [hpair, sum_add_distrib, ← mul_sum]
  rw [← Nat.cast_sum, ← Nat.cast_sum, hsquares, hchoose]
  push_cast
  rfl

private theorem root_row (p k : ℕ) [Fact p.Prime] (a b c : ℤ)
    (hk : 0 < k) (hkp : k < p) :
    (∑ j ∈ (Ico 1 k).filter (fun j : ℕ => (p : ℤ) ∣ form a b c j k),
        (form a b c j k : ZMod 2)) =
      ∑ r ∈ slopes p a b c,
        if 0 < (r * k) % p ∧ (r * k) % p < k then
          (form a b c (((r * k) % p : ℕ) : ℤ) k : ZMod 2) else 0 := by
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro he
    exact (not_lt_of_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp he))) hkp
  have hroot (r : ℕ) :
      (p : ℤ) ∣ form a b c (((r * k) % p : ℕ) : ℤ) k ↔ (p : ℤ) ∣ form a b c r 1 := by
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hform :
        (form a b c (((r * k) % p : ℕ) : ℤ) k : ZMod p) =
          (form a b c r 1 : ZMod p) * (k : ZMod p) ^ 2 := by
      simp only [form_cast, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_mul, Int.cast_one]
      ring
    rw [hform, mul_eq_zero]
    simp [hk0]
  rw [← sum_filter]
  symm
  refine sum_bij (fun r _ => (r * k) % p) ?_ ?_ ?_ ?_
  · intro r hr
    have h := mem_filter.mp hr
    exact mem_filter.mpr
      ⟨mem_Ico.mpr ⟨h.2.1, h.2.2⟩, (hroot r).mpr (mem_filter.mp h.1).2⟩
  · intro r hr s hs hrs
    have hrp := mem_range.mp (mem_filter.mp (mem_filter.mp hr).1).1
    have hsp := mem_range.mp (mem_filter.mp (mem_filter.mp hs).1).1
    have he := (ZMod.natCast_eq_natCast_iff' (r * k) (s * k) p).mpr hrs
    push_cast at he
    have hrs' := mul_right_cancel₀ hk0 he
    have hv := congrArg ZMod.val hrs'
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hrp, Nat.mod_eq_of_lt hsp] using hv
  · intro j hj
    have h := mem_filter.mp hj
    have hjp : j < p := (mem_Ico.mp h.1).2.trans hkp
    let x : ZMod p := (j : ZMod p) / (k : ZMod p)
    have hcast : (x.val : ZMod p) * (k : ZMod p) = j := by
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hk0]
    have hval : x.val * k % p = j := by
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hjp] using
        congrArg ZMod.val ((Nat.cast_mul (α := ZMod p) x.val k).trans hcast)
    refine ⟨x.val, mem_filter.mpr ⟨?_, ?_⟩, hval⟩
    · refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x), (hroot x.val).mp ?_⟩
      rw [hval]
      exact h.2
    · rw [hval]
      exact mem_Ico.mp h.1
  · intros
    rfl

private def floorIndicator (p : ℕ) (r e f k : ℤ) : ℤ :=
  let n := r * k + (p : ℤ) * (e - r * f)
  (n - 1) / (2 * (p : ℤ)) - (n - k) / (2 * (p : ℤ))

private theorem floor_interval (n d k : ℤ) (hd : 0 < d) (hk : 0 < k) (hkd : k < d) :
    (n - 1) / d - (n - k) / d =
      if 0 < n % d ∧ n % d < k then 1 else 0 := by
  let q := n / d
  let r := n % d
  have hr : 0 ≤ r := Int.emod_nonneg _ hd.ne'
  have hrd : r < d := Int.emod_lt_of_pos _ hd
  have hn : r + d * q = n := Int.emod_add_mul_ediv _ _
  have hshift (s : ℤ) : (n - s) / d = (r - s) / d + q := by
    have h : n - s = r - s + d * q := by omega
    rw [h, Int.add_mul_ediv_left _ _ hd.ne']
  have hdiv (s : ℤ) (hs : 0 < s) (hsd : s < d) :
      (r - s) / d = if r < s then -1 else 0 := by
    split
    · exact Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [hshift, hshift, hdiv 1 (by omega) (by omega), hdiv k hk hkd]
  change (if r < 1 then -1 else 0) + q - ((if r < k then -1 else 0) + q) =
    if 0 < r ∧ r < k then 1 else 0
  split <;> split <;> split <;> omega

private theorem floorIndicator_eq (p r k : ℕ) (e f : ℤ)
    (hp : p % 2 = 1) (hk : 0 < k) (hkp : k < p) (he : 0 ≤ e ∧ e ≤ 1)
    (hkf : (k : ℤ) % 2 = f) :
    floorIndicator p r e f k =
      if 0 < (r * k) % p ∧ (r * k) % p < k ∧ ((r * k % p : ℕ) : ℤ) % 2 = e
      then 1 else 0 := by
  have hp0 : 0 < (p : ℤ) := by omega
  have hp2 : (p : ℤ) % 2 = 1 := by exact_mod_cast hp
  have hf : 0 ≤ f ∧ f ≤ 1 := by omega
  let n := (r : ℤ) * k + (p : ℤ) * (e - (r : ℤ) * f)
  let R := n % (2 * (p : ℤ))
  let z : ℤ := ((r * k % p : ℕ) : ℤ)
  have hR0 : 0 ≤ R := Int.emod_nonneg _ (by omega)
  have hRlt : R < 2 * (p : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hRp : R % (p : ℤ) = z := by
    dsimp [R, n, z]
    rw [Int.emod_emod_of_dvd _ (dvd_mul_left _ _), Int.add_mul_emod_self_left]
  have hR2 : R % 2 = e := by
    dsimp [R]
    rw [Int.emod_emod_of_dvd _ (dvd_mul_right _ _)]
    have hn2 : n % 2 = e % 2 := by
      have hpcast : ((p : ℤ) : ZMod 2) = 1 :=
        (ZMod.intCast_eq_intCast_iff' (p : ℤ) 1 2).mpr (by simpa using hp2)
      have hkcast : ((k : ℤ) : ZMod 2) = (f : ZMod 2) :=
        (ZMod.intCast_eq_intCast_iff' (k : ℤ) f 2).mpr (by omega)
      apply (ZMod.intCast_eq_intCast_iff' n e 2).mp
      dsimp [n]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, hpcast, hkcast, one_mul]
      ring
    rw [hn2]
    omega
  have hzcase : R = z ∨ R = z + (p : ℤ) := by
    by_cases h : R < (p : ℤ)
    · left
      rwa [Int.emod_eq_of_lt hR0 h] at hRp
    · right
      have hh : R - (p : ℤ) + p = R := by ring
      have hm : (R - (p : ℤ)) % p = R % p := by
        calc
          _ = (R - (p : ℤ) + p) % p := by simp
          _ = _ := by rw [hh]
      rw [Int.emod_eq_of_lt (by omega) (by omega), hRp] at hm
      omega
  have hequiv :
      (0 < R ∧ R < (k : ℤ)) ↔
        (0 < (r * k) % p ∧ (r * k) % p < k ∧ z % 2 = e) := by
    have hz0 : 0 ≤ z := Int.natCast_nonneg _
    have hzpos : 0 < z ↔ 0 < (r * k) % p := Int.ofNat_lt
    have hzlt : z < (k : ℤ) ↔ (r * k) % p < k := Int.ofNat_lt
    rw [← hzpos, ← hzlt]
    rcases hzcase with h | h
    · rw [← h, hR2]
      simp
    · constructor
      · intro hh
        omega
      · intro hh
        omega
  change (n - 1) / (2 * (p : ℤ)) - (n - k) / (2 * (p : ℤ)) = _
  rw [floor_interval n _ _ (by omega) (by omega) (by omega)]
  change (if 0 < R ∧ R < (k : ℤ) then 1 else 0) = _
  simp only [hequiv, z]

private def rootContribution (p r k : ℕ) (a b c : ℤ) : ZMod 2 :=
  let j := (r * k) % p
  if 0 < j ∧ j < k then (form a b c j k : ZMod 2) else 0

private theorem rootContribution_eq (p r k : ℕ) (a b c : ℤ)
    (hp : p % 2 = 1) (hk : 0 < k) (hkp : k < p) :
    rootContribution p r k a b c =
      if k % 2 = 0 then (a : ZMod 2) * (floorIndicator p r 1 0 k : ZMod 2)
      else (c : ZMod 2) * (floorIndicator p r 0 1 k : ZMod 2) +
        (a + b + c : ℤ) * (floorIndicator p r 1 1 k : ZMod 2) := by
  let j := (r * k) % p
  unfold rootContribution
  change (if 0 < j ∧ j < k then (form a b c j k : ZMod 2) else 0) = _
  have hfloor (e f : ℤ) (he : 0 ≤ e ∧ e ≤ 1) (hf : (k : ℤ) % 2 = f) :
      (floorIndicator p r e f k : ZMod 2) =
        if 0 < j ∧ j < k ∧ (j : ℤ) % 2 = e then 1 else 0 := by
    rw [floorIndicator_eq p r k e f hp hk hkp he hf]
    split <;> simp
  have hcast (n : ℕ) (e : ℤ) (he : 0 ≤ e ∧ e ≤ 1) (h : (n : ℤ) % 2 = e) :
      (n : ZMod 2) = (e : ZMod 2) := by
    rw [← Int.cast_natCast]
    exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (by omega)
  have hj : (j : ℤ) % 2 = 0 ∨ (j : ℤ) % 2 = 1 := by omega
  by_cases hk0 : k % 2 = 0
  · have hk' : (k : ℤ) % 2 = 0 := by exact_mod_cast hk0
    have hkcast : (k : ZMod 2) = 0 := by simpa using hcast k 0 (by omega) hk'
    rw [if_pos hk0, hfloor 1 0 (by omega) hk']
    by_cases h : 0 < j ∧ j < k
    · rcases hj with hj | hj
      · have hjcast : (j : ZMod 2) = 0 := by simpa using hcast j 0 (by omega) hj
        simp [h, hj, linear_row, hjcast, hkcast]
      · have hjcast : (j : ZMod 2) = 1 := by simpa using hcast j 1 (by omega) hj
        simp [h, hj, linear_row, hjcast, hkcast]
    · have hn : ¬ (0 < j ∧ j < k ∧ (j : ℤ) % 2 = 1) :=
        fun hj => h ⟨hj.1, hj.2.1⟩
      simp [h, hn]
  · have hk1 : k % 2 = 1 := by omega
    have hk' : (k : ℤ) % 2 = 1 := by exact_mod_cast hk1
    have hkcast : (k : ZMod 2) = 1 := by simpa using hcast k 1 (by omega) hk'
    rw [if_neg hk0, hfloor 0 1 (by omega) hk', hfloor 1 1 (by omega) hk']
    by_cases h : 0 < j ∧ j < k
    · rcases hj with hj | hj
      · have hjcast : (j : ZMod 2) = 0 := by simpa using hcast j 0 (by omega) hj
        simp [h, hj, linear_row, hjcast, hkcast]
      · have hjcast : (j : ZMod 2) = 1 := by simpa using hcast j 1 (by omega) hj
        simp [h, hj, linear_row, hjcast, hkcast, Int.cast_add]
    · have hn (e : ℤ) : ¬ (0 < j ∧ j < k ∧ (j : ℤ) % 2 = e) :=
        fun hj => h ⟨hj.1, hj.2.1⟩
      simp [h, hn]

private theorem parityCount_sum (p : ℕ) (r e f : ℤ) :
    parityCount p r e f =
      ∑ i ∈ range (p / 2), floorIndicator p r e f (2 * (i : ℤ) + 2 - f) := by
  unfold parityCount floorSum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold floorIndicator
  congr 2 <;> ring

private theorem correction_sum (p r : ℕ) (a b c : ℤ) (hp : p % 2 = 1) :
    (∑ k ∈ Ico 1 p, rootContribution p r k a b c) =
      (↑(a * parityCount p r 1 0 + c * parityCount p r 0 1 +
        (a + b + c) * parityCount p r 1 1) : ZMod 2) := by
  let m := p / 2
  have hpm : p = 2 * m + 1 := by dsimp [m]; omega
  have hpairs := sum_pairs (fun k => rootContribution p r k a b c) m
  rw [← hpm] at hpairs
  rw [hpairs]
  have hpair (i : ℕ) (hi : i ∈ range m) :
      rootContribution p r (2 * i + 1) a b c + rootContribution p r (2 * i + 2) a b c =
        (a : ZMod 2) * (floorIndicator p r 1 0 (2 * (i : ℤ) + 2 - 0) : ZMod 2) +
        (c : ZMod 2) * (floorIndicator p r 0 1 (2 * (i : ℤ) + 2 - 1) : ZMod 2) +
        ((a : ZMod 2) + (b : ZMod 2) + (c : ZMod 2)) *
          (floorIndicator p r 1 1 (2 * (i : ℤ) + 2 - 1) : ZMod 2) := by
    have hi' := mem_range.mp hi
    rw [rootContribution_eq p r (2 * i + 1) a b c hp (by omega) (by omega),
      rootContribution_eq p r (2 * i + 2) a b c hp (by omega) (by omega)]
    rw [if_neg (by omega : (2 * i + 1) % 2 ≠ 0), if_pos (by omega : (2 * i + 2) % 2 = 0)]
    have hodd : ((2 * i + 1 : ℕ) : ℤ) = 2 * (i : ℤ) + 2 - 1 := by omega
    have heven : ((2 * i + 2 : ℕ) : ℤ) = 2 * (i : ℤ) + 2 - 0 := by omega
    rw [hodd, heven]
    simp only [Int.cast_add]
    ring
  rw [sum_congr rfl hpair]
  simp only [Int.cast_add, Int.cast_mul, parityCount_sum, Int.cast_sum, sum_add_distrib, mul_sum]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_478578.main := by
  intro p a b c hprime hodd
  let : Fact p.Prime := ⟨hprime⟩
  have hp := Nat.odd_iff.mp hodd
  apply (ZMod.intCast_eq_intCast_iff' (restrictedSum p a b c) (parityFormula p a b c) 2).mp
  by_cases h : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c
  · have hall (j k : ℕ) : (p : ℤ) ∣ form a b c j k := by
      unfold form
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left h.2.1 _) _)) (dvd_mul_of_dvd_left h.2.2 _)
    simp [parityFormula, h, restrictedSum, hall]
  · have hsplit (k : ℕ) :
        (∑ j ∈ (Ico 1 k).filter (fun j : ℕ => ¬ (p : ℤ) ∣ form a b c j k),
            (form a b c j k : ZMod 2)) =
          (∑ j ∈ Ico 1 k, (form a b c j k : ZMod 2)) -
            (∑ j ∈ (Ico 1 k).filter (fun j : ℕ => (p : ℤ) ∣ form a b c j k),
              (form a b c j k : ZMod 2)) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact sum_filter_add_sum_filter_not _ _ _
    have hroots :
        (∑ k ∈ Ico 1 p, ∑ j ∈ (Ico 1 k).filter (fun j : ℕ => (p : ℤ) ∣ form a b c j k),
            (form a b c j k : ZMod 2)) =
          ∑ r ∈ slopes p a b c, ∑ k ∈ Ico 1 p, rootContribution p r k a b c := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      exact root_row p k a b c (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
    simp only [restrictedSum, Int.cast_sum, hsplit, sum_sub_distrib, hroots,
      unrestricted_sum p a b c hp, correction_sum p _ a b c hp]
    simp only [parityFormula, if_neg h, Int.cast_sub, Int.cast_sum]
