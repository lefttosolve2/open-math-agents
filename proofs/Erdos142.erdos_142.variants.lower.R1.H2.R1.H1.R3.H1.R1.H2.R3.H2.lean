import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H2_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.H2.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.H2.R3
-- Credit: @Morseo
-- H2 := ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t

/-!
Construction (Erdős 142 lower-bound step). Color `n` by packing the ψ-colors of the
lowest `k` base-12 digits of `n` into a base-3 number, where ψ : Fin 12 → Fin 3 is a
3-coloring of ℤ/12ℤ with no nontrivial monochromatic ring-AP (color classes
{0,1,3,4}, {2,5,6,9}, {7,8,10,11}, checked by `decide`).

Given `c a = c (a+t) = c (a+2t)` and `¬ 12^k ∣ t`, let `v < k` be the least position at
which a base-12 digit of `t` is nonzero. All digits of `t` below `v` vanish, so division
by `12^v` is carry-free: `x := mk12 (a / 12^v)` and `d := mk12 (t / 12^v)` satisfy
`mk12 ((a+t)/12^v) = x + d` and `mk12 ((a+2t)/12^v) = x + 2*d` with `d ≠ 0`.
Reading base-3 digit `v` off the packed color equalities then makes `x, x+d, x+2d` a
monochromatic ring-AP in ℤ/12ℤ — contradiction.
-/

namespace E142

def ψ : Fin 12 → Fin 3 := fun i =>
  if i = 0 then 0 else
  if i = 1 then 0 else
  if i = 2 then 1 else
  if i = 3 then 0 else
  if i = 4 then 0 else
  if i = 5 then 1 else
  if i = 6 then 1 else
  if i = 7 then 2 else
  if i = 8 then 2 else
  if i = 9 then 1 else
  if i = 10 then 2 else
  2

lemma psi_ap : ∀ x d : Fin 12, ψ x = ψ (x + d) → ψ (x + d) = ψ (x + 2 * d) → d = 0 := by
  decide

def mk12 (n : ℕ) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by norm_num)⟩

/-- Color of the lowest base-12 digit of `n`. -/
def dcol (n : ℕ) : Fin 3 := ψ (mk12 n)

lemma val12 (n : ℕ) : (mk12 n).val = n % 12 := rfl

lemma mk12_add (m n : ℕ) : mk12 (m + n) = mk12 m + mk12 n := by
  apply Fin.val_injective
  rw [Fin.val_add, val12, val12, val12]
  omega

lemma mk12_two (n : ℕ) : 2 * mk12 n = mk12 (2 * n) := by
  apply Fin.val_injective
  rw [Fin.val_mul, Fin.val_two, val12, val12]
  omega

/-- Base-3 packing of the first `k` digit-colors (position `k-1-i` holds `f i`… see `div_pack`). -/
def pack (k : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.recOn k 0 fun k ih => f k + 3 * ih

lemma pack_succ (k : ℕ) (f : ℕ → ℕ) : pack (k + 1) f = f k + 3 * pack k f := rfl

lemma pack_lt (k : ℕ) {f : ℕ → ℕ} (hf : ∀ i, f i < 3) : pack k f < 3 ^ k := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack_succ, pow_succ]
    have hfk := hf k
    omega

/-- Read back: base-3 digit at position `i` of `pack k f` is `f (k - 1 - i)`. -/
lemma div_pack {f : ℕ → ℕ} (hf : ∀ i, f i < 3) :
    ∀ k i, i < k → (pack k f) / 3 ^ i % 3 = f (k - 1 - i) := by
  intro k
  induction k with
  | zero => intro i hi; exact absurd hi (by omega)
  | succ k ih =>
    intro i hi
    rw [pack_succ]
    obtain rfl | h0 := Nat.eq_zero_or_pos i
    · rw [pow_zero, Nat.div_one]
      have h2 : (f k + 3 * pack k f) % 3 = f k % 3 := by omega
      rw [h2, Nat.mod_eq_of_lt (hf k)]
      refine congrArg f ?_
      omega
    · have pw : 3 ^ i = 3 * 3 ^ (i - 1) := calc
        3 ^ i = 3 ^ ((i - 1) + 1) := by congr 1; omega
        _ = 3 ^ (i - 1) * 3 := pow_succ _ _
        _ = 3 * 3 ^ (i - 1) := Nat.mul_comm _ _
      rw [pw, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (by norm_num : (0 : ℕ) < 3)]
      rw [Nat.div_eq_of_lt (hf k), Nat.zero_add]
      have hj := ih (i - 1) (by omega)
      rw [hj]
      refine congrArg f ?_
      omega

/-- The coloring: pack the ψ-colors of the lowest `k` base-12 digits of `n`. -/
def ck (k : ℕ) : ℕ → Fin (3 ^ k) := fun n =>
  ⟨pack k (fun j => (dcol (n / 12 ^ (k - 1 - j))).val), pack_lt _ (fun _ => (dcol _).isLt)⟩

lemma ck_val (k n : ℕ) : (ck k n).val = pack k (fun j => (dcol (n / 12 ^ (k - 1 - j))).val) := rfl

/-- Reading position `i < k` of the packed colors of `n` recovers digit-color `i`. -/
lemma ck_read (k n i : ℕ) (hi : i < k) :
    (ck k n).val / 3 ^ i % 3 = (dcol (n / 12 ^ i)).val := by
  rw [ck_val]
  have h := div_pack (f := fun j => (dcol (n / 12 ^ (k - 1 - j))).val)
    (fun _ => (dcol _).isLt) k i hi
  have he : k - 1 - (k - 1 - i) = i := by omega
  rw [he] at h
  exact h

/-- If all base-12 digits of `t` below position `v` vanish, then `12^v ∣ t`. -/
lemma digit_zero_mod : ∀ v : ℕ, ∀ t : ℕ, (∀ j < v, (t / 12 ^ j) % 12 = 0) → t % 12 ^ v = 0 := by
  intro v
  induction v with
  | zero => intro t _; exact Nat.mod_one t
  | succ v ih =>
    intro t h
    have h' := ih t (fun j hj => h j (by omega))
    have hd : 12 ^ v ∣ t := Nat.dvd_of_mod_eq_zero h'
    rw [pow_succ]
    have eqt : 12 ^ v * (t / 12 ^ v) = t := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hd
    conv_lhs => rw [← eqt]
    rw [Nat.mul_mod_mul_left, h v (by omega)]
    simp

/-- Carry-free division: when lower digits of `t` vanish, division by `12^v` is additive. -/
lemma carryfree (v : ℕ) {t : ℕ} (hlow : ∀ j < v, (t / 12 ^ j) % 12 = 0) (a : ℕ) :
    (a + t) / 12 ^ v = a / 12 ^ v + t / 12 ^ v ∧
    (a + 2 * t) / 12 ^ v = a / 12 ^ v + 2 * (t / 12 ^ v) := by
  have hd : 12 ^ v ∣ t := Nat.dvd_of_mod_eq_zero (digit_zero_mod v t hlow)
  have et : 12 ^ v * (t / 12 ^ v) = t := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel hd
  have hpos : 0 < 12 ^ v := by positivity
  constructor
  · conv_lhs => rw [← et]
    rw [Nat.add_mul_div_left _ _ hpos]
  · have h2e : 2 * t = 12 ^ v * (2 * (t / 12 ^ v)) := by
      conv_lhs => rw [← et]
      ring
    conv_lhs => rw [h2e]
    rw [Nat.add_mul_div_left _ _ hpos]

theorem main : ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k),
    ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t := by
  intro k
  refine ⟨ck k, fun a t h1 h2 => ?_⟩
  by_contra hnd
  have hex : ∃ v, v < k ∧ (t / 12 ^ v) % 12 ≠ 0 := by
    by_contra h
    push Not at h
    have : t % 12 ^ k = 0 := digit_zero_mod k t h
    exact hnd (Nat.dvd_of_mod_eq_zero this)
  set v := Nat.find hex with hvdef
  have hvk : v < k := by rw [hvdef]; exact (Nat.find_spec hex).1
  have hnz : (t / 12 ^ v) % 12 ≠ 0 := by rw [hvdef]; exact (Nat.find_spec hex).2
  have hmin : ∀ j < v, (t / 12 ^ j) % 12 = 0 := by
    rw [hvdef]
    intro j hj
    by_contra he
    have notp := Nat.find_min hex hj
    exact notp ⟨hj.trans hvk, he⟩
  obtain ⟨cf1, cf2⟩ := carryfree v hmin a
  -- color equalities at position v
  have pg1 : (ck k a).val = (ck k (a + t)).val := by rw [h1]
  have pg2 : (ck k (a + t)).val = (ck k (a + 2 * t)).val := by rw [h2]
  have e1 : (dcol (a / 12 ^ v)).val = (dcol ((a + t) / 12 ^ v)).val := by
    rw [← ck_read k a v hvk, ← ck_read k (a + t) v hvk, pg1]
  have e2 : (dcol ((a + t) / 12 ^ v)).val = (dcol ((a + 2 * t) / 12 ^ v)).val := by
    rw [← ck_read k (a + t) v hvk, ← ck_read k (a + 2 * t) v hvk, pg2]
  -- Fin 12 players
  set x := mk12 (a / 12 ^ v) with hxdef
  set d := mk12 (t / 12 ^ v) with hddef
  have hd0 : d ≠ 0 := by
    intro hz
    exact hnz (congrArg Fin.val hz)
  have exd : x + d = mk12 ((a + t) / 12 ^ v) := by
    rw [cf1, ← mk12_add]
  have exd2 : x + 2 * d = mk12 ((a + 2 * t) / 12 ^ v) := by
    rw [cf2, mk12_two, ← mk12_add]
  have p1 : ψ x = ψ (x + d) := by
    dsimp [dcol] at e1
    rw [← hxdef, ← exd] at e1
    exact Fin.eq_of_val_eq e1
  have p2 : ψ (x + d) = ψ (x + 2 * d) := by
    dsimp [dcol] at e2
    rw [← exd, ← exd2] at e2
    exact Fin.eq_of_val_eq e2
  exact hd0 (psi_ap x d p1 p2)

end E142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H2_R3.H2 :=
  E142.main
