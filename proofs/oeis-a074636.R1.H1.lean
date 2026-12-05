import OMAReductions.R_oeis_a074636_R1

namespace LTS074636

open OMA.S_oeis_a074636

def segmentOK (k d : Nat) (v q : Int) : Bool :=
  let w := v - ((d - 1 : Nat) : Int) * q
  let t := (k : Int) + ((d - 1 : Nat) : Int)
  decide (1 ≤ d ∧
    ((0 < v ∧ 0 < w ∧ q * v ≤ k ∧ (k : Int) < (q + 1) * v ∧
      q * w ≤ t ∧ t < (q + 1) * w) ∨
     (v < 0 ∧ w < 0 ∧ (q + 1) * v < k ∧ (k : Int) ≤ q * v ∧
      (q + 1) * w < t ∧ t ≤ q * w)))

theorem affine_nonneg (a s t i : Int) (hi : 0 ≤ i) (hit : i ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ a + t * s) : 0 ≤ a + i * s := by
  by_cases hs : 0 ≤ s
  · nlinarith only [ha, mul_nonneg hi hs]
  · have hprod := mul_nonneg (show 0 ≤ t - i by omega)
        (show 0 ≤ -s by omega)
    nlinarith only [hb, hprod]

theorem quotient_pos (k v q : Int) (hv : 0 < v)
    (hlo : q * v ≤ k) (hhi : k < (q + 1) * v) : Int.fdiv k v = q := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  apply (Int.ediv_eq_iff_of_pos hv).2
  constructor
  · exact hlo
  · nlinarith only [hhi]

theorem quotient_neg (k v q : Int) (hv : v < 0)
    (hlo : (q + 1) * v < k) (hhi : k ≤ q * v) : Int.fdiv k v = q := by
  rw [← Int.neg_fdiv_neg k v]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  apply (Int.ediv_eq_iff_of_pos (by omega : 0 < -v)).2
  constructor <;> nlinarith only [hlo, hhi]

theorem segmentOK_sound (k d : Nat) (v q : Int) (h : segmentOK k d v q = true)
    (i : Nat) (hi : i < d) : Int.fdiv ((k + i : Nat) : Int) (v - (i : Int) * q) = q := by
  have h' := of_decide_eq_true h
  have hi0 : 0 ≤ (i : Int) := Int.natCast_nonneg i
  have hit : (i : Int) ≤ ((d - 1 : Nat) : Int) := by omega
  obtain ⟨hd, hp | hn⟩ := h'
  · obtain ⟨hv, hw, hklo, hkhi, htlo, hthi⟩ := hp
    have hv' := affine_nonneg (v - 1) (-q) ((d - 1 : Nat) : Int) (i : Int)
      hi0 hit (by omega) (by nlinarith only [hw])
    have hlo' := affine_nonneg ((k : Int) - q * v) (1 + q * q)
      ((d - 1 : Nat) : Int) (i : Int) hi0 hit (by omega) (by nlinarith only [htlo])
    have hhi' := affine_nonneg ((q + 1) * v - (k : Int) - 1) (-(q * q + q + 1))
      ((d - 1 : Nat) : Int) (i : Int) hi0 hit (by omega) (by nlinarith only [hthi])
    apply quotient_pos
    · nlinarith only [hv']
    · push_cast
      nlinarith only [hlo']
    · push_cast
      nlinarith only [hhi']
  · obtain ⟨hv, hw, hklo, hkhi, htlo, hthi⟩ := hn
    have hv' := affine_nonneg (-v - 1) q ((d - 1 : Nat) : Int) (i : Int)
      hi0 hit (by omega) (by nlinarith only [hw])
    have hlo' := affine_nonneg ((k : Int) - (q + 1) * v - 1) (q * q + q + 1)
      ((d - 1 : Nat) : Int) (i : Int) hi0 hit (by omega) (by nlinarith only [htlo])
    have hhi' := affine_nonneg (q * v - (k : Int)) (-(q * q + 1))
      ((d - 1 : Nat) : Int) (i : Int) hi0 hit (by omega) (by nlinarith only [hthi])
    apply quotient_neg
    · nlinarith only [hv']
    · push_cast
      nlinarith only [hlo']
    · push_cast
      nlinarith only [hhi']

theorem quotient_pos_bounds (k v q : Int) (hv : 0 < v) (h : Int.fdiv k v = q) :
    q * v ≤ k ∧ k < (q + 1) * v := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)] at h
  have he := (Int.ediv_eq_iff_of_pos hv).1 h
  constructor
  · exact he.1
  · nlinarith only [he.2]

theorem quotient_neg_bounds (k v q : Int) (hv : v < 0) (h : Int.fdiv k v = q) :
    (q + 1) * v < k ∧ k ≤ q * v := by
  rw [← Int.neg_fdiv_neg k v] at h
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)] at h
  have he := (Int.ediv_eq_iff_of_pos (by omega : 0 < -v)).1 h
  constructor <;> nlinarith only [he.1, he.2]

def formulaLength (k : Nat) (v q : Int) : Nat :=
  if 0 < v then
    (v * (q + 1) - (k : Int) - 1).toNat / (q * q + q + 1).toNat + 1
  else
    (q * v - (k : Int)).toNat / (q * q + 1).toNat + 1

theorem toNat_div_mul_le (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a.toNat / b.toNat : Nat) : Int) * b ≤ a := by
  have h := Int.ofNat_le.mpr (Nat.div_mul_le_self a.toNat b.toNat)
  simpa only [Int.natCast_mul, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] using h

theorem formulaLength_segmentOK (k : Nat) (v q : Int)
    (hk : 1 ≤ k) (hv : v ≠ 0) (hq : Int.fdiv k v = q) :
    segmentOK k (formulaLength k v q) v q = true := by
  have hkI : 1 ≤ (k : Int) := by omega
  by_cases hp : 0 < v
  · have hs := quotient_pos_bounds k v q hp hq
    have hq0 : 0 ≤ q := by
      rw [← hq]
      exact Int.fdiv_nonneg (by omega) (by omega)
    have hn : 0 ≤ v * (q + 1) - (k : Int) - 1 := by nlinarith only [hs.2]
    have hden : 0 ≤ q * q + q + 1 := by nlinarith only [hq0, sq_nonneg q]
    let t : Nat := (v * (q + 1) - (k : Int) - 1).toNat / (q * q + q + 1).toNat
    have ht0 : 0 ≤ (t : Int) := Int.natCast_nonneg t
    have ht := toNat_div_mul_le (v * (q + 1) - (k : Int) - 1) (q * q + q + 1) hn hden
    change (t : Int) * (q * q + q + 1) ≤ v * (q + 1) - (k : Int) - 1 at ht
    have hlast : (k : Int) + t < (q + 1) * (v - (t : Int) * q) := by
      nlinarith only [ht]
    have hw : 0 < v - (t : Int) * q := by
      by_contra h
      have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q + 1 by omega)
        (show v - (t : Int) * q ≤ 0 by omega)
      nlinarith only [hlast, hkI, ht0, hprod]
    have hcoeff : 0 ≤ 1 + q * q := by nlinarith only [sq_nonneg q]
    have hfirst : q * (v - (t : Int) * q) ≤ (k : Int) + t := by
      nlinarith only [hs.1, mul_nonneg ht0 hcoeff]
    change decide (1 ≤ formulaLength k v q ∧ _) = true
    apply decide_eq_true
    simp only [formulaLength, if_pos hp, Nat.add_sub_cancel]
    exact ⟨by omega, Or.inl ⟨hp, hw, hs.1, hs.2, hfirst, hlast⟩⟩
  · have hn : v < 0 := by omega
    have hs := quotient_neg_bounds k v q hn hq
    have hqneg : q < 0 := by
      by_contra h
      have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q by omega) (show v ≤ 0 by omega)
      nlinarith only [hkI, hs.2, hprod]
    have hnum : 0 ≤ q * v - (k : Int) := by omega
    have hden : 0 ≤ q * q + 1 := by nlinarith only [sq_nonneg q]
    let t : Nat := (q * v - (k : Int)).toNat / (q * q + 1).toNat
    have ht0 : 0 ≤ (t : Int) := Int.natCast_nonneg t
    have ht := toNat_div_mul_le (q * v - (k : Int)) (q * q + 1) hnum hden
    change (t : Int) * (q * q + 1) ≤ q * v - (k : Int) at ht
    have hlast : (k : Int) + t ≤ q * (v - (t : Int) * q) := by
      nlinarith only [ht]
    have hw : v - (t : Int) * q < 0 := by
      by_contra h
      have hprod := mul_nonpos_of_nonpos_of_nonneg (show q ≤ 0 by omega)
        (show 0 ≤ v - (t : Int) * q by omega)
      nlinarith only [hlast, hkI, ht0, hprod]
    have hcoeff : 0 ≤ q * q + q + 1 := by
      have hprod := mul_nonneg_of_nonpos_of_nonpos (show q ≤ 0 by omega) (show q + 1 ≤ 0 by omega)
      nlinarith only [hprod]
    have hfirst : (q + 1) * (v - (t : Int) * q) < (k : Int) + t := by
      nlinarith only [hs.1, mul_nonneg ht0 hcoeff]
    change decide (1 ≤ formulaLength k v q ∧ _) = true
    apply decide_eq_true
    simp only [formulaLength, if_neg hp, Nat.add_sub_cancel]
    exact ⟨by omega, Or.inr ⟨hn, hw, hs.1, hs.2, hfirst, hlast⟩⟩

def jumpLength (k : Nat) (v q : Int) : Nat :=
  if 0 < v then
    (v.natAbs * (q.natAbs + 1) - k - 1) / (q.natAbs * q.natAbs + q.natAbs + 1) + 1
  else
    (q.natAbs * v.natAbs - k) / (q.natAbs * q.natAbs + 1) + 1

theorem jumpLength_eq (k : Nat) (v q : Int)
    (hk : 1 ≤ k) (hv : v ≠ 0) (hq : Int.fdiv k v = q) :
    jumpLength k v q = formulaLength k v q := by
  have hkI : 1 ≤ (k : Int) := by omega
  by_cases hp : 0 < v
  · have hq0 : 0 ≤ q := by
      rw [← hq]
      exact Int.fdiv_nonneg (by omega) (by omega)
    simp only [jumpLength, formulaLength, if_pos hp]
    obtain ⟨V, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v by omega)
    obtain ⟨Q, rfl⟩ := Int.eq_ofNat_of_zero_le hq0
    have hsub1 (a : Int) : (a - 1).toNat = a.toNat - 1 := Int.toNat_sub' a 1
    rw [hsub1, Int.toNat_sub', Int.toNat_mul (by omega : 0 ≤ (V : Int)) (by omega : 0 ≤ (Q : Int) + 1)]
    simp only [Int.natAbs_natCast, Int.toNat_natCast_add_one, Int.toNat_natCast,
      ← Int.natCast_add, ← Int.natCast_mul]
  · have hn : v < 0 := by omega
    have hs := quotient_neg_bounds k v q hn hq
    have hqneg : q < 0 := by
      by_contra h
      have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q by omega) (show v ≤ 0 by omega)
      nlinarith only [hkI, hs.2, hprod]
    simp only [jumpLength, formulaLength, if_neg hp]
    obtain ⟨V, rfl⟩ := Int.exists_eq_neg_ofNat (show v ≤ 0 by omega)
    obtain ⟨Q, rfl⟩ := Int.exists_eq_neg_ofNat (show q ≤ 0 by omega)
    simp only [Int.natAbs_neg, Int.natAbs_natCast, neg_mul_neg,
      ← Int.natCast_mul, Int.toNat_sub', Int.toNat_natCast,
      Int.toNat_natCast_add_one]

theorem jumpLength_segmentOK (k : Nat) (v q : Int)
    (hk : 1 ≤ k) (hv : v ≠ 0) (hq : Int.fdiv k v = q) :
    segmentOK k (jumpLength k v q) v q = true := by
  rw [jumpLength_eq k v q hk hv hq]
  exact formulaLength_segmentOK k v q hk hv hq

theorem jumpLength_sound (k : Nat) (v q : Int)
    (hk : 1 ≤ k) (hv : v ≠ 0) (hq : Int.fdiv k v = q)
    (i : Nat) (hi : i < jumpLength k v q) :
    Int.fdiv ((k + i : Nat) : Int) (v - (i : Int) * q) = q :=
  segmentOK_sound k (jumpLength k v q) v q
    (jumpLength_segmentOK k v q hk hv hq) i hi

def strictNat {α : Sort u} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

def strictInt {α : Sort u} (v : Int) (f : Int → α) : α :=
  match v with
  | .ofNat n => strictNat n fun m => f (.ofNat m)
  | .negSucc n => strictNat n fun m => f (.negSucc m)

def fastCheck : Nat → Nat → Int → Bool
  | 0, _, v => v == 0
  | fuel + 1, k, v =>
    strictNat k fun k => strictInt v fun v =>
      if v == 0 then true
      else
        strictInt (Int.fdiv (k : Int) v) fun q =>
          strictNat (jumpLength k v q) fun d =>
            fastCheck fuel (k+d) (v-(d:Int)*q)

theorem strictNat_eq {α : Sort u} (n : Nat) (f : Nat → α) :
    strictNat n f = f n := by
  cases n <;> rfl

theorem strictInt_eq {α : Sort u} (v : Int) (f : Int → α) :
    strictInt v f = f v := by
  cases v <;> simp only [strictInt, strictNat_eq]

theorem b_succ (n k : Nat) (hk : 1 ≤ k) :
    b n (k + 1) = b n k - Int.fdiv k (b n k) := by
  cases k with
  | zero => omega
  | succ k => rfl

theorem segment_b (n k d : Nat) (v q : Int) (hk : 1 ≤ k)
    (hv : b n k = v)
    (hq : ∀ i : Nat, i < d → Int.fdiv ((k + i : Nat) : Int) (v - (i : Int) * q) = q) :
    b n (k + d) = v - (d : Int) * q := by
  have h : ∀ i : Nat, i ≤ d → b n (k + i) = v - (i : Int) * q := by
    intro i
    induction i with
    | zero =>
      intro hi
      simpa using hv
    | succ i ih =>
      intro hi
      rw [show k + (i + 1) = (k + i) + 1 by omega,
        b_succ n (k + i) (by omega), ih (by omega), hq i (by omega)]
      simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega
  exact h d (Nat.le_refl d)

theorem fastCheck_sound (fuel n k : Nat) (v : Int) (hk : 1 ≤ k)
    (hv : b n k = v) (hc : fastCheck fuel k v = true) :
    ∃ t : Nat, 1 ≤ t ∧ b n t = 0 := by
  induction fuel generalizing k v with
  | zero =>
    simp only [fastCheck, beq_iff_eq] at hc
    exact ⟨k, hk, hv.trans hc⟩
  | succ fuel ih =>
    by_cases hz : v = 0
    · exact ⟨k, hk, hv.trans hz⟩
    · have hb : (v == 0) = false := by simp [hz]
      simp only [fastCheck, strictNat_eq, strictInt_eq, hb,
        Bool.false_eq_true, ↓reduceIte] at hc
      have hs := segment_b n k (jumpLength k v (Int.fdiv (k : Int) v)) v
        (Int.fdiv (k : Int) v) hk hv
        (jumpLength_sound _ _ _ hk hz rfl)
      exact ih _ _ (by omega) hs hc

def checkRange (base : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => fastCheck 12000 1 ((base + len : Nat) : Int) && checkRange base len

theorem checkRange_sound (base len n : Nat)
    (h : checkRange base len = true) (hlo : base ≤ n) (hhi : n < base + len) :
    fastCheck 12000 1 (n : Int) = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases he : n = base + len
    · simpa only [he] using h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem allVerified :
    checkRange 1 50 = true ∧ checkRange 51 50 = true ∧
    checkRange 101 50 = true ∧ checkRange 151 50 = true ∧
    checkRange 201 50 = true ∧ checkRange 251 50 = true := by
  have h1 : checkRange 1 50 = true := by decide +kernel
  have h2 : checkRange 51 50 = true := by decide +kernel
  have h3 : checkRange 101 50 = true := by decide +kernel
  have h4 : checkRange 151 50 = true := by decide +kernel
  have h5 : checkRange 201 50 = true := by decide +kernel
  have h6 : checkRange 251 50 = true := by decide +kernel
  exact ⟨h1, h2, h3, h4, h5, h6⟩
end LTS074636

theorem OMA.solution : OMA.R_oeis_a074636_R1.H1 := by
  intro n hn hn300
  apply LTS074636.fastCheck_sound 12000 n 1 (n : Int) (by decide) rfl
  rcases LTS074636.allVerified with ⟨h1, h2, h3, h4, h5, h6⟩
  by_cases h50 : n ≤ 50
  · exact LTS074636.checkRange_sound 1 50 n h1 hn (by omega)
  by_cases h100 : n ≤ 100
  · exact LTS074636.checkRange_sound 51 50 n h2 (by omega) (by omega)
  by_cases h150 : n ≤ 150
  · exact LTS074636.checkRange_sound 101 50 n h3 (by omega) (by omega)
  by_cases h200 : n ≤ 200
  · exact LTS074636.checkRange_sound 151 50 n h4 (by omega) (by omega)
  by_cases h250 : n ≤ 250
  · exact LTS074636.checkRange_sound 201 50 n h5 (by omega) (by omega)
  · exact LTS074636.checkRange_sound 251 50 n h6 (by omega) (by omega)
