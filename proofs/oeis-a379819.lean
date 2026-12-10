import OMAStatements.S_oeis_a379819
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

namespace OMA.A379819Proof

open OMA.S_oeis_a379819

abbrev Row := ℕ → ℚ

def q0 (k : ℕ) : Row →ₗ[ℚ] ℚ := LinearMap.proj k

def gap (k : ℕ) : ℚ := ((k : ℚ) + 1) * ((k : ℚ) + 2) + 1

def q1 (i : ℕ) : Row := fun k => if k = i then 1 else 0

def up : Row →ₗ[ℚ] Row where
  toFun x k := ((k : ℚ) + 1) * x k + if k = 0 then 0 else x (k - 1)
  map_add' x y := by
    funext k
    by_cases h : k = 0
    · simp [h]
    · simp [h, Pi.add_apply]
      ring
  map_smul' r x := by
    funext k
    by_cases h : k = 0
    · simp [h]
    · simp [h, Pi.smul_apply]
      ring

def down : Row →ₗ[ℚ] Row where
  toFun x k := ((k : ℚ) + 1) * x k + gap k * x (k + 1)
  map_add' x y := by
    funext k
    simp [Pi.add_apply]
    ring
  map_smul' r x := by
    funext k
    simp [Pi.smul_apply]
    ring

lemma q2 (x : Row) : up x 0 = x 0 := by simp [up]

lemma q3 (x : Row) (k : ℕ) : up x (k + 1) = ((k : ℚ) + 2) * x (k + 1) + x k := by
  change (((k + 1 : ℕ) : ℚ) + 1) * x (k + 1) + (if k + 1 = 0 then 0 else x (k + 1 - 1)) = _
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

lemma q4 (x : Row) (k : ℕ) : down x k = ((k : ℚ) + 1) * x k + gap k * x (k + 1) := rfl

lemma q5 : down (q1 0) = q1 0 := by
  funext k
  cases k <;> simp [q4, q1]

lemma q6 (x : Row) :
    down (up x) = up (down x) + up x + down x + x 0 • q1 0 := by
  funext k
  cases k with
  | zero => simp [q2, q3, q4, gap, q1]; ring
  | succ k =>
    simp [q3, q4, gap, q1, Nat.cast_succ]
    ring

def row (n : ℕ) : Row :=
  if n = 0 then q1 0
  else if n % 2 = 1 then up (row (n / 2)) else down (row (n / 2))
termination_by n
decreasing_by all_goals omega

lemma q7 : row 0 = q1 0 := by rw [row]; simp

lemma q8 (n : ℕ) : row (2 * n + 1) = up (row n) := by
  rw [row]
  have h₂ : (2 * n + 1) % 2 = 1 := by omega
  have h₃ : (2 * n + 1) / 2 = n := by omega
  simp [h₂, h₃]

lemma q9 (n : ℕ) : row (2 * n) = down (row n) := by
  by_cases hn : n = 0
  · simp [hn, q7, q5]
  · rw [row]
    have h₁ : 2 * n ≠ 0 := by omega
    have h₃ : (2 * n) / 2 = n := by omega
    simp [h₁, h₃]

lemma qa : weight 0 = 0 := by rw [weight]; simp

lemma qb (n : ℕ) : weight (2 * n + 1) = weight n + 1 := by
  rw [weight]
  have h₂ : (2 * n + 1) % 2 = 1 := by omega
  have h₃ : (2 * n + 1) / 2 = n := by omega
  simp [h₂, h₃]

lemma qc (n : ℕ) : weight (2 * n) = weight n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [weight]
    have h₁ : 2 * n ≠ 0 := by omega
    have h₂ : (2 * n) % 2 = 0 := by omega
    have h₃ : (2 * n) / 2 = n := by omega
    simp [h₁, h₂, h₃]

lemma qd (n k : ℕ) (h : weight n < k) : row n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simpa [q7, q1, qa] using (show k ≠ 0 by omega)
    have hdiv : n / 2 < n := by omega
    by_cases ho : n % 2 = 1
    · have hn' : n = 2 * (n / 2) + 1 := by omega
      conv at h => lhs; rw [hn', qb]
      conv => lhs; rw [hn', q8]
      cases k with
      | zero => omega
      | succ k => rw [q3, ih _ hdiv _ (by omega), ih _ hdiv _ (by omega)]; ring
    · have hn' : n = 2 * (n / 2) := by omega
      conv at h => lhs; rw [hn', qc]
      conv => lhs; rw [hn', q9]
      rw [q4, ih _ hdiv _ h, ih _ hdiv _ (by omega)]
      ring

lemma qe (n : ℕ) : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
  have hp := Nat.two_pow_pos n
  rw [pow_succ]
  omega

lemma qf (n k : ℕ) : row (2 ^ n - 1) k = Nat.stirlingSecond (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [q7, q1, Nat.stirlingSecond_self]
    | succ k =>
      have h := Nat.stirlingSecond_eq_zero_of_lt (n := 1) (k := k + 1 + 1) (by omega)
      simp [q7, q1, h]
  | succ n ih =>
    rw [qe, q8]
    cases k with
    | zero => simp [q2, ih, Nat.stirlingSecond_one_right]
    | succ k =>
      rw [q3, ih, ih, Nat.stirlingSecond_succ_succ (n + 1) (k + 1)]
      push_cast
      ring

def qg : ℕ → Row →ₗ[ℚ] Row
  | 0 => LinearMap.id
  | j + 1 => (qg j).comp down

lemma qh (j : ℕ) (x : Row) : qg (j + 1) x = qg j (down x) := rfl

lemma qi (j : ℕ) (x : Row) : qg (j + 1) x = down (qg j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [qh (j + 1), ih, ← qh]

lemma qj (j : ℕ) : qg j (q1 0) = q1 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [qh, q5, ih]

lemma qk (j n : ℕ) : row (2 ^ j * n) = qg j (row n) := by
  induction j with
  | zero => simp [qg]
  | succ j ih =>
    rw [pow_succ', mul_assoc, q9, ih, qi]

lemma valuation (j m : ℕ) (hm : Odd m) : A007814 (2 ^ j * m) = j := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : ¬ 2 ∣ m := fun hd => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd)
  have hm0 : m ≠ 0 := fun hz => hn (hz ▸ dvd_zero 2)
  unfold A007814
  rw [padicValNat.mul (Nat.two_pow_pos j).ne' hm0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hn, add_zero]

lemma ql (j q : ℕ) : A025480 (2 ^ j * (2 * q + 1) - 1) = q := by
  have hp := Nat.two_pow_pos j
  have hn : 2 ^ j * (2 * q + 1) ≠ 0 := by positivity
  have ho : Odd (2 * q + 1) := ⟨q, by omega⟩
  unfold A025480
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ j * (2 * q + 1)), valuation j _ ho]
  have h : 2 ^ j * (2 * q + 1) - 1 = (2 ^ j - 1) + 2 ^ (j + 1) * q := by
    rw [pow_succ, mul_add, mul_one, ← mul_assoc]
    omega
  rw [h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt, zero_add]
  rw [pow_succ]
  omega

lemma qm (n : ℕ) : b n = row n 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      have ha : a 0 = 1 := by rw [a]; simp
      simp [ha, q7, q1]
    have hdiv : n / 2 < n := by omega
    by_cases ho : n % 2 = 1
    · have hn : n = 2 * (n / 2) + 1 := by omega
      have ha : a n = a (n / 2) := by rw [a]; simp [hz, ho]
      change (a n : ℚ) = _
      rw [ha]
      change b (n / 2) = _
      rw [ih _ hdiv]
      conv_rhs => rw [hn, q8, q2]
    · let h := n / 2
      have hh : h ≠ 0 := by dsimp [h]; omega
      have hn : n = 2 * h := by dsimp [h]; omega
      obtain ⟨t, m, hm, ht⟩ := Nat.exists_eq_two_pow_mul_odd hh
      obtain ⟨q, hq⟩ := hm
      have hform : h = 2 ^ t * (2 * q + 1) := by rw [ht, hq]
      have hval : A007814 h = t := by rw [ht, valuation _ _ ⟨q, hq⟩]
      have htr : A025480 (h - 1) = q := by rw [hform, ql]
      have hp := Nat.two_pow_pos t
      have hsub₁ : h - 2 ^ t = 2 ^ (t + 1) * q := by
        rw [hform, mul_add, mul_one, Nat.add_sub_cancel, pow_succ, mul_assoc]
      have hsub₂ : n - 2 ^ t = 2 ^ t * (2 * (2 * q) + 1) := by
        have he : n = 2 ^ t * (2 * (2 * q) + 1) + 2 ^ t := by rw [hn, hform]; ring
        omega
      have hnform : n = 2 ^ (t + 1) * (2 * q + 1) := by rw [hn, hform, pow_succ']; ring
      have htrlt : A025480 (h - 1) < n :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by dsimp [h]; omega)
      have ha : a n = a h + a (h - 2 ^ t) + a (n - 2 ^ t) + a (A025480 (h - 1)) := by
        rw [a]
        simp [hz, ho, h, show A007814 (n / 2) = t from hval]
      have hb : b n = b h + b (h - 2 ^ t) + b (n - 2 ^ t) + b (A025480 (h - 1)) := by
        change (a n : ℚ) = _
        rw [ha]
        push_cast
        rfl
      rw [hb, ih h hdiv, ih _ (by dsimp [h]; omega), ih _ (by omega), ih _ htrlt]
      rw [hsub₁, hsub₂, htr, hform, hnform]
      simp only [qk, q8, q9]
      rw [qh t (up (row q)), qh t (row q), q6,
        map_add, map_add, map_add, map_smul, qj]
      simp [Pi.add_apply, Pi.smul_apply, q1]
      ring

def qn (j : ℕ) : Row →ₗ[ℚ] ℚ := (q0 0).comp ((qg j).comp up)

lemma qo (j : ℕ) (x : Row) : qn j x = qg j (up x) 0 := rfl

lemma qp (j k : ℕ) (x : Row) (hz : ∀ i, k ≤ i → i < k + j → x i = 0) :
    qg j x k = (∏ i ∈ Finset.range j, gap (k + i)) * x (k + j) := by
  induction j generalizing k with
  | zero => simp [qg]
  | succ j ih =>
    rw [qi, q4,
      ih k (fun i h₁ h₂ => hz i h₁ (by omega)),
      ih (k + 1) (fun i h₁ h₂ => hz i (by omega) (by omega)),
      hz (k + j) (by omega) (by omega), Finset.prod_range_succ']
    simp only [mul_zero, zero_add, Nat.add_zero]
    have hs (i : ℕ) : k + 1 + i = k + (i + 1) := by omega
    simp_rw [hs]
    ring

def qq (j : ℕ) : ℚ := ((j : ℚ) + 1) * scale j

lemma qr (j : ℕ) : 0 < qq j := by
  unfold qq scale
  push_cast
  positivity

lemma qs (j : ℕ) (x : Row) (hz : ∀ i < j, x i = 0) :
    qn j x = qq j * x j := by
  rw [qo, qp]
  · have htop : up x j = ((j : ℚ) + 1) * x j := by
      cases j with
      | zero => simp [q2]
      | succ j => rw [q3, hz j (by omega)]; push_cast; ring
    simp only [zero_add]
    rw [htop]
    unfold qq scale gap
    push_cast
    ring_nf
  · intro i _ hi
    cases i with
    | zero => rw [q2, hz _ (by omega)]
    | succ i => rw [q3, hz _ (by omega), hz _ (by omega)]; ring

lemma qt (j : ℕ) (x : Row) (hz : ∀ i ≤ j, x i = 0) : qn j x = 0 := by
  rw [qs j x (fun i hi => hz i hi.le), hz j le_rfl, mul_zero]

lemma qu (j n : ℕ) : qn j (row n) = b (2 ^ j * (2 * n + 1)) := by
  rw [qm, qk, q8, qo]

lemma qv (j : ℕ) : row (2 ^ j - 1) j = 1 := by
  simp [qf, Nat.stirlingSecond_self]

lemma qw (j i : ℕ) (h : j < i) : row (2 ^ j - 1) i = 0 := by
  simp [qf, Nat.stirlingSecond_eq_zero_of_lt (by omega : j + 1 < i + 1)]

lemma qx (j : ℕ) (f : Row →ₗ[ℚ] ℚ)
    (hf : ∀ i < j, f (row (2 ^ i - 1)) = 0) (x : Row)
    (hx : ∀ i, j ≤ i → x i = 0) : f x = 0 := by
  induction j generalizing x with
  | zero =>
    have h : x = 0 := by funext i; exact hx i (Nat.zero_le i)
    rw [h, map_zero]
  | succ j ih =>
    have h := ih (fun i hi => hf i (by omega)) (x - x j • row (2 ^ j - 1)) (by
      intro i hi
      by_cases hij : i = j
      · subst i
        simp [Pi.sub_apply, Pi.smul_apply, qv]
      · simp [Pi.sub_apply, Pi.smul_apply, hx i (by omega), qw _ _ (by omega : j < i)])
    simpa [map_sub, hf j (by omega)] using h

lemma qy (j : ℕ) (f : Row →ₗ[ℚ] ℚ)
    (hd : ∀ x, (∀ i < j, x i = 0) → f x = 0)
    (hf : ∀ i < j, f (row (2 ^ i - 1)) = 0) : f = 0 := by
  ext x
  let y : Row := fun i => if i < j then x i else 0
  have h₁ : f y = 0 := qx j f hf y (by intro i hi; simp [y, Nat.not_lt.mpr hi])
  have h₂ : f (x - y) = 0 := hd _ (by intro i hi; simp [Pi.sub_apply, y, hi])
  simpa [map_sub, h₁] using h₂

def qz (j : ℕ) (r : Fin j → ℚ) : Row →ₗ[ℚ] ℚ := ∑ i : Fin j, r i • qn i.val

lemma qA (j : ℕ) (r : Fin j → ℚ) (x : Row) :
    qz j r x = ∑ i : Fin j, r i * qn i.val x := by
  simp [qz, LinearMap.sum_apply]

lemma qB (j : ℕ) (r : Fin j → ℚ) (x : Row) (hx : ∀ i < j, x i = 0) :
    qz j r x = 0 := by
  rw [qA]
  exact Finset.sum_eq_zero (fun i _ => by rw [qt _ _ (fun k hk => hx k (by omega : k < j)), mul_zero])

lemma qC (j : ℕ) (r : Fin (j + 1) → ℚ) :
    qz (j + 1) r = qz j (fun i => r i.castSucc) + r (Fin.last j) • qn j := by
  simp only [qz, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

lemma qD (j : ℕ) : Function.Injective (qz j) := by
  induction j with
  | zero => intro r s _; funext i; exact i.elim0
  | succ j ih =>
    intro r s h
    rw [qC, qC] at h
    have he : qn j (q1 j) = qq j := by
      rw [qs _ _ (by intro i hi; simp [q1, ne_of_lt hi])]
      simp [q1]
    have hlast : r (Fin.last j) = s (Fin.last j) := by
      have h' := LinearMap.congr_fun h (q1 j)
      have hz : ∀ i < j, q1 j i = 0 := by intro i hi; simp [q1, ne_of_lt hi]
      simp only [LinearMap.add_apply, qB _ _ _ hz, zero_add,
        LinearMap.smul_apply, smul_eq_mul, he] at h'
      exact mul_right_cancel₀ (qr j).ne' h'
    rw [hlast] at h
    have hrest := ih (add_right_cancel h)
    funext i
    refine Fin.lastCases hlast (fun i => congrFun hrest i) i

lemma qE (j : ℕ) (f : Row →ₗ[ℚ] ℚ)
    (hdep : ∀ x, (∀ i < j, x i = 0) → f x = 0) : ∃ r, f = qz j r := by
  induction j generalizing f with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    ext x
    simpa [qz] using hdep x (by omega)
  | succ j ih =>
    let s := f (q1 j) / qq j
    let g := f - s • qn j
    have hg : ∀ x, (∀ i < j, x i = 0) → g x = 0 := by
      intro x hx
      have h := hdep (x - x j • q1 j) (by
        intro i hi
        by_cases he : i = j
        · subst i
          simp [Pi.sub_apply, Pi.smul_apply, q1]
        · simp [Pi.sub_apply, Pi.smul_apply, q1, he, hx i (by omega)])
      simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
      change f x - s * qn j x = 0
      rw [h, qs _ _ hx, mul_comm (x j), ← mul_assoc]
      have hs : s * qq j = f (q1 j) := div_mul_cancel₀ _ (qr j).ne'
      rw [hs, sub_self]
    obtain ⟨r, hr⟩ := ih g hg
    refine ⟨Fin.snoc r s, ?_⟩
    rw [qC]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [← hr]
    exact (sub_add_cancel f (s • qn j)).symm

lemma qF (j : ℕ) : ∃ r, qn j - qz j r = qq j • q0 j := by
  obtain ⟨r, hr⟩ := qE j (qn j - qq j • q0 j) (by
    intro x hx
    change qn j x - qq j * x j = 0
    rw [qs _ _ hx, sub_self])
  refine ⟨r, ?_⟩
  rw [← hr, sub_sub_cancel]

lemma qG (j : ℕ) (r : Fin j → ℚ) : Fits j r ↔
    ∀ i < j, (qn j - qz j r) (row (2 ^ i - 1)) = 0 := by
  constructor
  · intro h i hi
    simp only [LinearMap.sub_apply, qA, qu, ← qe, sub_eq_zero]
    exact h ⟨i, hi⟩
  · intro h i
    have he := h i.val i.isLt
    simp only [LinearMap.sub_apply, qA, qu, ← qe, sub_eq_zero] at he
    exact he

lemma qH (j : ℕ) (r : Fin j → ℚ) : Fits j r ↔
    qn j - qz j r = qq j • q0 j := by
  rw [qG]
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply qy j
    · intro x hx
      change qn j x - qz j r x - qq j * x j = 0
      rw [qs _ _ hx, qB _ _ _ hx, sub_zero, sub_self]
    · intro i hi
      change (qn j - qz j r) (row (2 ^ i - 1)) - qq j * row (2 ^ i - 1) j = 0
      rw [h i hi, qw i j hi, mul_zero, sub_zero]
  · intro h i hi
    rw [h]
    change qq j * row (2 ^ i - 1) j = 0
    rw [qw i j hi, mul_zero]

lemma qI (j : ℕ) (r : Fin j → ℚ) (h : Fits j r) (n : ℕ) :
    residual j r n = qq j * row n j := by
  have hh := LinearMap.congr_fun ((qH j r).mp h) (row n)
  change (qn j - qz j r) (row n) = qq j * row n j at hh
  simpa only [LinearMap.sub_apply, qA, qu, S_oeis_a379819.residual] using hh

lemma qJ (j : ℕ) (r : Fin j → ℚ) (h : Fits j r) (n : ℕ) :
    residual j r n / residual j r (2 ^ j - 1) = row n j := by
  rw [qI j r h, qI j r h, qv, mul_one, mul_comm, mul_div_cancel_right₀ _ (qr j).ne']

lemma qK (n : ℕ) : edge (2 * n + 1) = edge n := by
  rw [edge]
  simp [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

lemma qL (n : ℕ) (hn : n ≠ 0) : edge (2 * n) = (weight n + 1) * edge n := by
  rw [edge]
  simp [hn, show 2 * n / 2 = n by omega]

lemma qM (n : ℕ) : (edge n : ℚ) = row n (weight n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      have he : edge 0 = 1 := by rw [edge]; simp
      simp [he, qa, q7, q1]
    have hn : n / 2 < n := by omega
    have he := ih (n / 2) hn
    by_cases ho : n % 2 = 1
    · have h : n = 2 * (n / 2) + 1 := by omega
      conv => lhs; rw [h, qK]
      conv => rhs; rw [h, qb, q8]
      rw [q3, qd _ _ (by omega)]
      simpa using he
    · have h : n = 2 * (n / 2) := by omega
      conv => lhs; rw [h, qL _ (by omega)]
      conv => rhs; rw [h, qc, q9]
      rw [q4, qd (n / 2) (weight (n / 2) + 1) (by omega), ← he]
      push_cast
      ring

lemma qN (n : ℕ) : c n 0 = edge n := by
  by_cases hz : n = 0
  · subst n
    rw [c, edge]
    simp
  · rw [c]
    simp [hz]

lemma c_odd (n j : ℕ) (hj : j ≠ 0) :
    c (2 * n + 1) j = c n j + ((weight n : ℚ) - j + 2) * c n (j - 1) := by
  rw [c]
  simp [hj, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

lemma c_even (n j : ℕ) (hn : n ≠ 0) (hj : j ≠ 0) :
    c (2 * n) j = ((weight n : ℚ) - j + 1) * c (2 * n + 1) j +
      if j ≤ weight n then c n (j - 1) else 0 := by
  rw [c_odd n j hj, c]
  simp [hn, hj, show 2 * n / 2 = n by omega]

lemma qO (n : ℕ)
    (ih : ∀ j, c n j = if j ≤ weight n then row n (weight n - j) else 0) (j : ℕ) :
    c (2 * n + 1) j = if j ≤ weight (2 * n + 1) then row (2 * n + 1) (weight (2 * n + 1) - j) else 0 := by
  by_cases hj : j = 0
  · subst j
    simp [qN, qM]
  rw [c_odd n j hj, qb, q8, ih j, ih (j - 1)]
  by_cases h : j ≤ weight n
  · have h₁ : j - 1 ≤ weight n := by omega
    have h₂ : j ≤ weight n + 1 := by omega
    have h₃ : weight n + 1 - j = weight n - j + 1 := by omega
    have h₄ : weight n - (j - 1) = weight n - j + 1 := by omega
    simp only [h, h₁, h₂, if_true, h₃, h₄, q3, Nat.cast_sub h]
    ring
  · by_cases h' : j ≤ weight n + 1
    · have h₁ : j = weight n + 1 := by omega
      rw [h₁]
      simp [q2, Nat.cast_add]
      ring
    · have h₁ : ¬ j - 1 ≤ weight n := by omega
      simp [h, h', h₁]

lemma qP (n j : ℕ) : c n j = if j ≤ weight n then row n (weight n - j) else 0 := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      rw [c]
      by_cases hj : j = 0 <;> simp [hj, qa, q7, q1]
    have hdiv : n / 2 < n := by omega
    have hh := ih (n / 2) hdiv
    have hodd := qO (n / 2) hh
    by_cases ho : n % 2 = 1
    · have he : n = 2 * (n / 2) + 1 := by omega
      conv => lhs; rw [he]
      conv_rhs => rw [he]
      exact hodd j
    · let m := n / 2
      have he : n = 2 * m := by dsimp [m]; omega
      have hm : m ≠ 0 := by omega
      have hh' : ∀ j, c m j = if j ≤ weight m then row m (weight m - j) else 0 := hh
      have hodd' := qO m hh'
      conv => lhs; rw [he]
      conv_rhs => rw [he]
      by_cases hj : j = 0
      · subst j
        simp [qN, qM]
      rw [c_even m j hm hj, qc, q9, hodd' j, qb, q8, hh']
      by_cases h : j ≤ weight m
      · have h₁ : j - 1 ≤ weight m := by omega
        have h₂ : j ≤ weight m + 1 := by omega
        have h₃ : weight m + 1 - j = weight m - j + 1 := by omega
        have h₄ : weight m - (j - 1) = weight m - j + 1 := by omega
        simp only [h, h₁, h₂, if_true, h₃, h₄, q3, q4, gap, Nat.cast_sub h]
        ring
      · by_cases h' : j ≤ weight m + 1
        · have h₁ : j = weight m + 1 := by omega
          rw [h₁]
          simp [Nat.cast_add]
        · simp [h, h']

lemma qQ (n k : ℕ) (h : k ≤ weight n) : row n k = c n (weight n - k) := by
  rw [qP, if_pos (by omega), show weight n - (weight n - k) = k by omega]

end OMA.A379819Proof

open OMA.S_oeis_a379819 OMA.A379819Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a379819.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨r, hr⟩ := qF k
    refine ⟨r, (qH k r).mpr hr, ?_⟩
    intro s hs
    apply qD k
    have h := ((qH k s).mp hs).trans hr.symm
    exact sub_right_inj.mp h
  · intro k r h
    rw [qI k r h, qv, mul_one, qq]
  · intro n k r _ h
    rw [qJ k r h, qf]
  · intro n k r hn h
    rw [qJ k r h, qQ n k hn]
