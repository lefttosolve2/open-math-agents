import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Seven lonely runners: the prime sieve for p in {13, 31, 59, 89, 101}

Step H3 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H2.R1: for each prime `p` of the group and every `x : Fin 6 → ℕ` with no
`x i` divisible by `p` and one or two `x i` divisible by 7, some `s` has `s * x i % (7 * p)` in
`[p, 6p]` for all `i`, so `s / (7p)` is a lonely time.

Proof. Scaling by a unit mod `7p`, folding signs and sorting reduce `x` to residues
`(1, a1, ..., a5)` mod `p` with `1 ≤ a1 ≤ ... ≤ a5 ≤ p / 2` (`solve_of_sorted`). For each such tuple
the kernel (`mainCheck`, by `decide +kernel`) either finds `s ≤ p / 2` putting all six residues in
`[p/7, 6p/7]` mod `p`, so that `7s` works mod `7p` (bitmask rows, vectorized over `a5` with guard
bits), or checks a certificate covering every lift: with `s = 7α + pβ`, a runner `x ≡ t (mod p)`,
`x ≡ c (mod 7)` is lonely when `(⌊7 (α t mod p) / p⌋ + β c) mod 7 ∈ [1, 5]` (`key_mod`), and the
certificate lists pairs `(α, β)` whose boxes cover all residue vectors `c` mod 7 (`coverOK`, with
`c = 1` on the first slot not divisible by 7 after scaling).
The sieve is that of Rosenfeld (arXiv:2509.14111) with the setup of Trakulthongchai
(arXiv:2511.22427); the seven-runner case itself is a theorem of Barajas and Serra (2008).
-/
namespace LR7

/-! ## Kernel helpers -/

/-- `force x f = f x`, but the kernel evaluates `x` once before continuing. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (m + 1)) x

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

/-- Run `f lo`, `f (lo + 1)`, ..., `f (lo + n - 1)` on a state, stopping at the first `none`. -/
def forUp {σ : Type} (f : ℕ → σ → Option σ) : ℕ → ℕ → σ → Option σ :=
  Nat.rec (motive := fun _ => ℕ → σ → Option σ) (fun _ s => some s)
    (fun _ ih lo s => match f lo s with
      | none => none
      | some s' => ih (lo + 1) s')

theorem forUp_sound {σ : Type} {f : ℕ → σ → Option σ} {P : ℕ → Prop}
    (hf : ∀ a s s', f a s = some s' → P a) :
    ∀ n lo s s', forUp f n lo s = some s' → ∀ a, lo ≤ a → a < lo + n → P a := by
  intro n
  induction n with
  | zero => intro lo s s' _ a h1 h2; omega
  | succ n ih =>
    intro lo s s' h a h1 h2
    have e : forUp f (n + 1) lo s = (match f lo s with
      | none => none
      | some s'' => forUp f n (lo + 1) s'') := rfl
    rw [e] at h
    rcases hfl : f lo s with _ | s1
    · rw [hfl] at h; exact absurd h (by simp)
    · rw [hfl] at h
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · subst h3; exact hf _ _ _ hfl
      · exact ih (lo + 1) s1 s' h a h3 (by omega)

/-! ## Slot sums -/

/-- `slots B f n = ∑_{a < n} f a * 2^(B * a)`: the values `f a` side by side in slots of `B` bits. -/
def slots (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => slots B f n + f n * 2 ^ (B * n)

theorem slots_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) :
    slots B f n < 2 ^ (B * n) := by
  induction n with
  | zero => simp [slots]
  | succ n ih =>
    have h1 := ih (fun a ha => hf a (by omega))
    have h2 : f n + 1 ≤ 2 ^ B := hf n (by omega)
    have h3 : 2 ^ (B * (n + 1)) = 2 ^ B * 2 ^ (B * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slots, h3]
    calc slots B f n + f n * 2 ^ (B * n) < 2 ^ (B * n) + f n * 2 ^ (B * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (B * n) := by ring
      _ ≤ 2 ^ B * 2 ^ (B * n) := Nat.mul_le_mul_right _ h2

theorem testBit_slots {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {a r : ℕ}
    (ha : a < n) (hr : r < B) : (slots B f n).testBit (B * a + r) = (f a).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := slots_lt (fun a' (ha' : a' < n) => hf a' (by omega))
    rw [slots, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge a n with h | h
    · have h4 : B * (a + 1) ≤ B * n := Nat.mul_le_mul_left B h
      have : B * a + r < B * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a' ha' => hf a' (by omega)) h]
    · have hn : a = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem testBit_slots_of_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : i < B * n) : (slots B f n).testBit i = (f (i / B)).testBit (i % B) := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hi
    · exact h
  have := testBit_slots hf (a := i / B) (r := i % B)
    ((Nat.div_lt_iff_lt_mul hB).mpr (by rwa [Nat.mul_comm])) (Nat.mod_lt _ hB)
  rwa [Nat.div_add_mod] at this

theorem testBit_slots_ge {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : B * n ≤ i) : (slots B f n).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (slots_lt hf) (Nat.pow_le_pow_right (by norm_num) hi))

theorem slots_mul (m B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    m * slots B f n = slots B (fun a => m * f a) n := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots, slots, Nat.mul_add, ih, Nat.mul_assoc]

theorem slots_add (B : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    slots B f n + slots B g n = slots B (fun a => f a + g a) n := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots, slots, slots, ← ih]; ring

/-! ## Rows: the level `p` test -/

/-- `s * a mod p` lies in `[p/7, 6p/7]`. -/
def good (p a s : ℕ) : Bool := Nat.ble p (7 * (s * a % p)) && Nat.ble (7 * (s * a % p)) (6 * p)

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 7 * (s * a % p) ∧ 7 * (s * a % p) ≤ 6 * p := by
  simp [good, Nat.ble_eq]

/-- Bit `s < W` is set iff `good p a s`. -/
def row (p W a : ℕ) : ℕ := slots 1 (fun s => bif good p a s then 1 else 0) W

theorem row_lt (p W a : ℕ) : row p W a < 2 ^ W := by
  have := slots_lt (B := 1) (f := fun s => bif good p a s then 1 else 0) (n := W)
    (fun s _ => by cases good p a s <;> simp)
  rw [Nat.one_mul] at this
  exact this

theorem testBit_row {p W a s : ℕ} (hs : s < W) : (row p W a).testBit s = good p a s := by
  have := testBit_slots (B := 1) (f := fun s => bif good p a s then 1 else 0) (n := W)
    (fun s _ => by cases good p a s <;> simp) hs Nat.zero_lt_one
  simp only [Nat.one_mul, Nat.add_zero] at this
  rw [row, this]
  cases good p a s <;> simp

/-- The rows `0..h` of `p` (with `h = p / 2`, row width `W = h + 1`) in slots of `W + 1` bits. -/
def TB (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (row p (p / 2 + 1)) (p / 2 + 1)
def RR (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 1) (p / 2 + 1)
def OO (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1) - 1) (p / 2 + 1)
def GG (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1)) (p / 2 + 1)

theorem pow_lt_pow_succ' (W : ℕ) : 2 ^ W < 2 ^ (W + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem slotAt_eq (W n : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W) (a : ℕ) (ha : a < n) :
    (slots (W + 1) rows n >>> ((W + 1) * a)) &&& (2 ^ W - 1) = rows a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hb : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => lt_trans (hrow a') (pow_lt_pow_succ' _)
  rcases Nat.lt_or_ge i W with hi | hi
  · rw [testBit_slots hb ha (by omega)]
    simp [hi]
  · simp only [show ¬ (i < W) from by omega, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrow a)
      (Nat.pow_le_pow_right (by norm_num) hi))).symm

theorem rowAt_eq (p a : ℕ) (ha : a ≤ p / 2) :
    (TB p >>> ((p / 2 + 1 + 1) * a)) &&& (2 ^ (p / 2 + 1) - 1) = row p (p / 2 + 1) a :=
  slotAt_eq _ _ _ (fun a => row_lt _ _ _) a (by omega)

/-- Guard bit `W` of slot `a` is set iff the slot `m &&& row a` is zero. -/
def zeroBits (T R O G m : ℕ) : ℕ := ((((m * R) &&& T) + O) &&& G) ^^^ G

theorem guard_bit (v W : ℕ) (hv : v < 2 ^ W) : (v + (2 ^ W - 1)).testBit W = decide (v ≠ 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
  rcases Nat.eq_zero_or_pos v with h | h
  · subst h
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    simp
  · have : (v + (2 ^ W - 1)) / 2 ^ W = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    rw [this]
    simp [Nat.pos_iff_ne_zero.mp h]

theorem testBit_zeroBits_gen (W n m : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W)
    (hm : m < 2 ^ W) (a : ℕ) (ha : a < n) :
    (zeroBits (slots (W + 1) rows n) (slots (W + 1) (fun _ => 1) n)
      (slots (W + 1) (fun _ => 2 ^ W - 1) n) (slots (W + 1) (fun _ => 2 ^ W) n) m).testBit
        ((W + 1) * a + W) = decide (m &&& rows a = 0) := by
  have h2 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ, Nat.mul_comm]
  have hand : ∀ a', m &&& rows a' < 2 ^ W := fun a' => Nat.and_lt_two_pow _ (hrow a')
  have b1 : ∀ a' < n, m < 2 ^ (W + 1) := fun _ _ => by omega
  have b2 : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => by have := hrow a'; omega
  have b3 : ∀ a' < n, (m &&& rows a') < 2 ^ (W + 1) := fun a' _ => by have := hand a'; omega
  have hU : (m * slots (W + 1) (fun _ => 1) n) &&& slots (W + 1) rows n =
      slots (W + 1) (fun a' => m &&& rows a') n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, slots_mul]
    simp only [Nat.mul_one]
    rcases Nat.lt_or_ge i ((W + 1) * n) with hi | hi
    · rw [testBit_slots_of_lt b1 hi, testBit_slots_of_lt b2 hi, testBit_slots_of_lt b3 hi,
        Nat.testBit_and]
    · rw [testBit_slots_ge b1 hi, testBit_slots_ge b2 hi, testBit_slots_ge b3 hi]
      rfl
  have hY : ((m * slots (W + 1) (fun _ => 1) n) &&& slots (W + 1) rows n) +
      slots (W + 1) (fun _ => 2 ^ W - 1) n =
      slots (W + 1) (fun a' => (m &&& rows a') + (2 ^ W - 1)) n := by
    rw [hU, slots_add]
  have hb : ∀ a' < n, (m &&& rows a') + (2 ^ W - 1) < 2 ^ (W + 1) := by
    intro a' _
    have := hand a'
    omega
  have hg : ∀ a' < n, 2 ^ W < 2 ^ (W + 1) := fun _ _ => pow_lt_pow_succ' _
  rw [zeroBits, Nat.testBit_xor, Nat.testBit_and, hY,
    testBit_slots hb ha (by omega), testBit_slots hg ha (by omega),
    guard_bit _ _ (hand a), Nat.testBit_two_pow_self]
  by_cases h0 : (m &&& rows a) = 0 <;> simp [h0]

theorem testBit_zeroBits (p m a : ℕ) (hm : m < 2 ^ (p / 2 + 1)) (ha : a ≤ p / 2) :
    (zeroBits (TB p) (RR p) (OO p) (GG p) m).testBit ((p / 2 + 1 + 1) * a + (p / 2 + 1)) =
      decide (m &&& row p (p / 2 + 1) a = 0) :=
  testBit_zeroBits_gen _ _ _ _ (fun a => row_lt _ _ _) hm a (by omega)

/-! ## The target property of a normalized tuple -/

/-- Every lift `y` of the residues `t` (mod `p`) with one or two entries divisible by 7 has a lonely
time `s / (7p)`. -/
def Q (p : ℕ) (t : List ℕ) : Prop :=
  ∀ y : Fin 6 → ℕ, (∀ i : Fin 6, y i % p = t.getD i 0) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ y i)).card →
    (Finset.univ.filter (fun i => 7 ∣ y i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (7 * p) ∧ s * y i % (7 * p) ≤ 6 * p

theorem Q_of_good {p : ℕ} {t : List ℕ} (s : ℕ) (hs : ∀ i < 6, good p (t.getD i 0) s = true) :
    Q p t := by
  intro y hy _ _
  refine ⟨7 * s, fun i => ?_⟩
  have h1 : 7 * s * y i % (7 * p) = 7 * (s * y i % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have h2 : s * y i % p = s * t.getD i 0 % p := by
    rw [← hy i, Nat.mul_mod_mod]
  obtain ⟨g1, g2⟩ := good_iff.mp (hs i i.isLt)
  rw [h1, h2]
  exact ⟨g1, g2⟩

/-! ## Lifts to level `7p` -/

/-- `1 ≤ v ≤ 5`. -/
def okv (v : ℕ) : Bool := Nat.ble 1 v && Nat.ble v 5

theorem okv_iff {v : ℕ} : okv v = true ↔ 1 ≤ v ∧ v ≤ 5 := by simp [okv, Nat.ble_eq]

/-- The time `(7α + pβ) / (7p)` is lonely for a runner `y` with `y ≡ t (mod p)` and `y ≡ c (mod 7)`
when `(⌊7 (α t mod p) / p⌋ + β c) mod 7 ∈ [1, 5]`. -/
theorem key_mod (p α β y t c : ℕ) (hp : 0 < p) (hyt : y % p = t % p) (hyc : y % 7 = c % 7)
    (h : okv ((7 * (α * t % p) / p + β * c) % 7) = true) :
    p ≤ (7 * α + p * β) * y % (7 * p) ∧ (7 * α + p * β) * y % (7 * p) ≤ 6 * p := by
  obtain ⟨h1, h2⟩ := okv_iff.mp h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = α * t % p := ⟨_, rfl⟩
  have hρ : α * y % p = ρ := by rw [hρdef, Nat.mul_mod, hyt, ← Nat.mul_mod]
  obtain ⟨j, hj⟩ : ∃ j, j = 7 * ρ / p := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = 7 * ρ % p := ⟨_, rfl⟩
  have h7ρ : 7 * ρ = p * j + f := by rw [hj, hf]; exact (Nat.div_add_mod _ _).symm
  have hfp : f < p := by rw [hf]; exact Nat.mod_lt _ hp
  obtain ⟨m, hm⟩ : ∃ m, m = β * c % 7 := ⟨_, rfl⟩
  have hβ : β * y % 7 = m := by rw [hm, Nat.mul_mod, hyc, ← Nat.mul_mod]
  have hjm : (j + β * c) % 7 = (j + m) % 7 := by
    rw [hm]; generalize β * c = X; omega
  rw [← hρdef, ← hj, hjm] at h1 h2
  obtain ⟨r, hr⟩ : ∃ r, r = (j + m) % 7 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (j + m) / 7 := ⟨_, rfl⟩
  have hjmq : j + m = 7 * q + r := by rw [hq, hr]; exact (Nat.div_add_mod _ _).symm
  rw [← hr] at h1 h2
  have hA : α * y = p * (α * y / p) + ρ := by rw [← hρ]; exact (Nat.div_add_mod _ _).symm
  have hB : β * y = 7 * (β * y / 7) + m := by rw [← hβ]; exact (Nat.div_add_mod _ _).symm
  have E : (7 * α + p * β) * y = 7 * p * (α * y / p + β * y / 7 + q) + (p * r + f) := by
    calc (7 * α + p * β) * y = 7 * (α * y) + p * (β * y) := by ring
      _ = 7 * (p * (α * y / p) + ρ) + p * (7 * (β * y / 7) + m) := by rw [← hA, ← hB]
      _ = 7 * p * (α * y / p) + 7 * ρ + 7 * p * (β * y / 7) + p * m := by ring
      _ = 7 * p * (α * y / p) + (p * j + f) + 7 * p * (β * y / 7) + p * m := by rw [h7ρ]
      _ = 7 * p * (α * y / p) + 7 * p * (β * y / 7) + p * (j + m) + f := by ring
      _ = 7 * p * (α * y / p) + 7 * p * (β * y / 7) + p * (7 * q + r) + f := by rw [hjmq]
      _ = 7 * p * (α * y / p + β * y / 7 + q) + (p * r + f) := by ring
  have hr5 : p * r ≤ p * 5 := Nat.mul_le_mul_left p h2
  have hr1 : p * 1 ≤ p * r := Nat.mul_le_mul_left p h1
  have hlt : p * r + f < 7 * p := by omega
  rw [E, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  omega

/-- Masks `zm < 64` with one or two bits set. -/
def VMV : ℕ := 282673290876798

def zeroSlots (zm : ℕ) : List ℕ := [0, 1, 2, 3, 4, 5].filter (fun i => zm.testBit i)
def freeSlots (zm : ℕ) : List ℕ := [0, 1, 2, 3, 4, 5].filter (fun i => !zm.testBit i)

theorem mem_zeroSlots {zm i : ℕ} : i ∈ zeroSlots zm ↔ i < 6 ∧ zm.testBit i = true := by
  simp only [zeroSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  exact and_congr_left (fun _ => by constructor <;> intro h <;> omega)

theorem mem_freeSlots {zm i : ℕ} : i ∈ freeSlots zm ↔ i < 6 ∧ zm.testBit i = false := by
  simp only [freeSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    Bool.not_eq_true']
  exact and_congr_left (fun _ => by constructor <;> intro h <;> omega)

theorem valid_of_card : ∀ zm < 64,
    1 ≤ (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card →
    (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card ≤ 2 → VMV.testBit zm = true := by
  decide +kernel

theorem free_len : ∀ zm < 64, VMV.testBit zm = true →
    1 ≤ (freeSlots zm).length ∧ (freeSlots zm).length ≤ 5 := by
  decide +kernel

/-- `⌊7 (α t_i mod p) / p⌋`, the seventh of the circle where runner `i` sits at time `α / p`. -/
def jv (p : ℕ) (t : List ℕ) (α i : ℕ) : ℕ := 7 * (α * t.getD i 0 % p) / p

theorem jv_lt {p : ℕ} (hp : 0 < p) (t : List ℕ) (α i : ℕ) : jv p t α i < 7 := by
  rw [jv, Nat.div_lt_iff_lt_mul hp]
  have := Nat.mod_lt (α * t.getD i 0) hp
  omega

/-- Bit `c` (`c < 6`) is set iff `okv ((j + β (c + 1)) mod 7)`. -/
def amk (j β : ℕ) : ℕ := slots 1 (fun c => bif okv ((j + β * (c + 1)) % 7) then 1 else 0) 6
def AT : ℕ := slots 6 (fun k => amk (k / 7) (k % 7)) 49
def amask (j β : ℕ) : ℕ := (AT >>> (6 * (7 * j + β))) &&& 63

theorem amask_spec : ∀ j < 7, ∀ β < 7, ∀ c < 6,
    (amask j β).testBit c = okv ((j + β * (c + 1)) % 7) := by
  decide +kernel

theorem amask_lt : ∀ j < 7, ∀ β < 7, amask j β < 64 := by
  decide +kernel

/-- The six bits of `A` spread to positions `0, B, ..., 5B`. -/
def spread (A B : ℕ) : ℕ := slots B (fun a => bif A.testBit a then 1 else 0) 6

/-- `spread A st` for `st ∈ {1, 7, 49, 343}`, by one multiplication. -/
def spr (A st : ℕ) : ℕ :=
  bif Nat.beq st 1 then A else (A * slots (st - 1) (fun _ => 1) 6) &&& slots st (fun _ => 1) 6

theorem spr_eq : ∀ A < 64, ∀ k < 4, spr A (7 ^ k) = spread A (7 ^ k) := by
  decide +kernel

def goSp : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | A :: As, st, acc => force (7 * st) fun st' => force A fun A' => goSp As st' (acc * spr A' st)

/-- The box `∏ₖ A_k` of the grid `[0, 6)^n` (base 7 digits), as a bitmask. -/
def prodSp (l : List ℕ) : ℕ := goSp l 1 1

def idx : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 7 * idx ds

def allb : List ℕ → List ℕ → Bool
  | A :: As, d :: ds => A.testBit d && allb As ds
  | _, _ => true

theorem goSp_spec : ∀ (l ds : List ℕ) (k st acc r : ℕ), l.length = ds.length →
    (∀ d ∈ ds, d < 6) → (∀ A ∈ l, A < 64) → st = 7 ^ k → k + l.length ≤ 4 → acc < 2 ^ st →
    r < st → (goSp l st acc).testBit (r + st * idx ds) = (acc.testBit r && allb l ds) := by
  intro l
  induction l with
  | nil =>
    intro ds k st acc r hl _ _ _ _ _ _
    cases ds with
    | nil => simp [goSp, idx, allb]
    | cons d ds => simp at hl
  | cons A As ih =>
    intro ds k st acc r hl hds hA hst hk hacc hr
    cases ds with
    | nil => simp at hl
    | cons d ds =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.length_cons] at hk
      have hd : d < 6 := hds d (by simp)
      have hA0 : A < 64 := hA A (by simp)
      have hsp : spr A st = spread A st := by rw [hst]; exact spr_eq A hA0 k (by omega)
      have hb : ∀ a < 6, acc * (bif A.testBit a then 1 else 0) < 2 ^ st := by
        intro a _
        cases A.testBit a <;> simp [hacc]
      have hacc' : acc * spr A st < 2 ^ (7 * st) := by
        rw [hsp, spread, slots_mul]
        exact lt_of_lt_of_le (slots_lt hb) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hidx : r + st * idx (d :: ds) = (r + st * d) + 7 * st * idx ds := by
        simp only [idx]; ring
      have hr' : r + st * d < 7 * st := by
        have : st * d ≤ st * 5 := Nat.mul_le_mul_left st (by omega)
        omega
      rw [goSp, force_eq, force_eq, hidx,
        ih ds (k + 1) (7 * st) (acc * spr A st) (r + st * d) hl
          (fun d' hd' => hds d' (by simp [hd'])) (fun A' hA' => hA A' (by simp [hA']))
          (by rw [hst, Nat.pow_succ, Nat.mul_comm]) (by omega) hacc' hr']
      rw [hsp, spread, slots_mul, Nat.add_comm r, testBit_slots hb hd hr]
      simp only [allb]
      cases A.testBit d <;> simp

theorem allb_63 : ∀ (ds : List ℕ) (l : List ℕ), l.length = ds.length → (∀ A ∈ l, A = 63) →
    (∀ d ∈ ds, d < 6) → allb l ds = true := by
  intro ds
  induction ds with
  | nil => intro l _ _ _; cases l <;> simp [allb]
  | cons d ds ih =>
    intro l hl hA hd
    cases l with
    | nil => simp at hl
    | cons A As =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have h63 : A = 63 := hA A (by simp)
      have hd0 : d < 6 := hd d (by simp)
      simp only [allb, h63, ih As hl (fun A' h => hA A' (by simp [h])) (fun d' h => hd d' (by simp [h])),
        Bool.and_true]
      interval_cases d <;> decide

theorem allb_map (fl : List ℕ) (g h : ℕ → ℕ) (hab : allb (fl.map g) (fl.map h) = true) :
    ∀ i ∈ fl, (g i).testBit (h i) = true := by
  induction fl with
  | nil => simp
  | cons a fl ih =>
    simp only [List.map_cons, allb, Bool.and_eq_true] at hab
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hab.1
    · exact ih hab.2 i hi

/-- The box of `(α, β)`: zero slots and the first free slot (`c = 1`) are conditions, the other free
slots are the coordinates. -/
def boxV (p : ℕ) (t zl : List ℕ) (i0 : ℕ) (fl : List ℕ) (α β : ℕ) : ℕ :=
  bif zl.all (fun i => okv (jv p t α i)) && okv ((jv p t α i0 + β) % 7) then
    prodSp (fl.map (fun i => force (jv p t α i) fun j => amask j β)) else 0

/-- The boxes `(α, β)` for the `β < 7` marked in `mask`. -/
def orBeta (p : ℕ) (t zl : List ℕ) (i0 : ℕ) (fl : List ℕ) (α mask : ℕ) : ℕ :=
  [0, 1, 2, 3, 4, 5, 6].foldl
    (fun acc β => acc ||| (bif mask.testBit β then boxV p t zl i0 fl α β else 0)) 0

/-- Each entry `d` of `as` stands for the value `α = d % 64` with the `β` marked in `d / 64`. -/
def orAll (p : ℕ) (t zl : List ℕ) (i0 : ℕ) (fl : List ℕ) (as : List ℕ) : ℕ :=
  as.foldl (fun acc d => acc ||| orBeta p t zl i0 fl (d % 64) (d / 64)) 0

/-- The boxes listed in `as` cover the normalized grid of the zero mask `zm`. -/
def coverOK (p : ℕ) (t : List ℕ) (zm : ℕ) (as : List ℕ) : Bool :=
  match freeSlots zm with
  | [] => false
  | i0 :: fl => Nat.beq (orAll p t (zeroSlots zm) i0 fl as) (prodSp (fl.map (fun _ => 63)))

theorem testBit_foldl_or {β : Type} (l : List β) (f : β → ℕ) (init i : ℕ)
    (h : (l.foldl (fun acc x => acc ||| f x) init).testBit i = true) :
    init.testBit i = true ∨ ∃ x ∈ l, (f x).testBit i = true := by
  induction l generalizing init with
  | nil => left; simpa using h
  | cons a l ih =>
    rcases ih (init ||| f a) h with h1 | ⟨x, hx, h2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · left; exact h1
      · right; exact ⟨a, by simp, h1⟩
    · right; exact ⟨x, by simp [hx], h2⟩

theorem coverOK_sound {p : ℕ} (hp : 0 < p) {t : List ℕ} {zm : ℕ} {as : List ℕ} {i0 : ℕ}
    {fl : List ℕ} (hfs : freeSlots zm = i0 :: fl) (hlen : fl.length ≤ 4)
    (hc : coverOK p t zm as = true) (c : ℕ → ℕ)
    (hcz : ∀ i < 6, zm.testBit i = true → c i = 0)
    (hcf : ∀ i < 6, zm.testBit i = false → 1 ≤ c i ∧ c i ≤ 6) (hc0 : c i0 = 1) :
    ∃ α β, β < 7 ∧ ∀ i < 6, okv ((jv p t α i + β * c i) % 7) = true := by
  rw [coverOK, hfs] at hc
  have heq := Nat.eq_of_beq_eq_true hc
  have hfl : ∀ i ∈ fl, i < 6 ∧ zm.testBit i = false := fun i hi =>
    mem_freeSlots.mp (by rw [hfs]; exact List.mem_cons_of_mem _ hi)
  have hds : ∀ d ∈ fl.map (fun i => c i - 1), d < 6 := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    have := hcf i (hfl i hi).1 (hfl i hi).2
    omega
  have hfull : (prodSp (fl.map (fun _ => 63))).testBit (idx (fl.map (fun i => c i - 1))) = true := by
    have := goSp_spec (fl.map (fun _ => 63)) (fl.map (fun i => c i - 1)) 0 1 1 0 (by simp) hds
      (fun A hA => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hA; norm_num) (by norm_num)
      (by simp; omega) (by norm_num) (by norm_num)
    rw [Nat.zero_add, Nat.one_mul] at this
    rw [prodSp, this, allb_63 _ _ (by simp) (fun A hA => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hA; rfl)
      hds]
    rfl
  rw [← heq] at hfull
  rcases testBit_foldl_or _ _ _ _ hfull with h0 | ⟨d, -, hαb⟩
  · simp at h0
  rcases testBit_foldl_or _ _ _ _ hαb with h0 | ⟨β, hβ, hbox'⟩
  · simp at h0
  have hβ7 : β < 7 := by simp at hβ; omega
  set α := d % 64
  have hbox : (boxV p t (zeroSlots zm) i0 fl α β).testBit (idx (fl.map (fun i => c i - 1))) = true := by
    cases hm : (d / 64).testBit β
    · rw [hm, cond_false] at hbox'; simp at hbox'
    · rw [hm, cond_true] at hbox'; exact hbox'
  refine ⟨α, β, hβ7, ?_⟩
  unfold boxV at hbox
  cases hcond : ((zeroSlots zm).all (fun i => okv (jv p t α i)) && okv ((jv p t α i0 + β) % 7))
  · rw [hcond] at hbox; simp at hbox
  rw [hcond, cond_true] at hbox
  simp only [force_eq] at hbox
  rw [Bool.and_eq_true, List.all_eq_true] at hcond
  have hspec := goSp_spec (fl.map (fun i => amask (jv p t α i) β)) (fl.map (fun i => c i - 1))
    0 1 1 0 (by simp) hds
    (fun A hA => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
      exact amask_lt _ (jv_lt hp t α i) _ hβ7)
    (by norm_num) (by simp; omega) (by norm_num) (by norm_num)
  rw [Nat.zero_add, Nat.one_mul] at hspec
  rw [prodSp, hspec] at hbox
  simp only [Nat.testBit_one_zero, Bool.true_and] at hbox
  have hall := allb_map fl _ _ hbox
  intro i hi
  cases hz : zm.testBit i
  · have hmem : i ∈ freeSlots zm := mem_freeSlots.mpr ⟨hi, hz⟩
    rw [hfs] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [hc0, Nat.mul_one]; exact hcond.2
    · have h1 := hall i hmem
      have hci := hcf i hi hz
      rw [amask_spec _ (jv_lt hp t α i) _ hβ7 _ (by omega)] at h1
      rwa [show c i - 1 + 1 = c i by omega] at h1
  · rw [hcz i hi hz, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (jv_lt hp t α i)]
    exact hcond.1 i (mem_zeroSlots.mpr ⟨hi, hz⟩)

/-- Read 13-bit digits until a zero digit. -/
def readA : ℕ → ℕ → List ℕ × ℕ
  | 0, n => ([], n)
  | k + 1, n => bif Nat.beq (n % 8192) 0 then ([], n / 8192) else
      (n % 8192 :: (readA k (n / 8192)).1, (readA k (n / 8192)).2)

def zmStep (p : ℕ) (t : List ℕ) (zm n : ℕ) : Option ℕ :=
  bif VMV.testBit zm then
    (bif coverOK p t zm (readA 10 n).1 then some (readA 10 n).2 else none)
  else some n

/-- Every zero mask with one or two bits has a cover, read from the certificate `c`. -/
def liftOK (p : ℕ) (t : List ℕ) (c : ℕ) : Bool := (forUp (zmStep p t) 64 0 c).isSome

theorem liftOK_sound {p : ℕ} {t : List ℕ} {c : ℕ} (h : liftOK p t c = true) :
    ∀ zm < 64, VMV.testBit zm = true → ∃ as, coverOK p t zm as = true := by
  rw [liftOK, Option.isSome_iff_exists] at h
  obtain ⟨c', hc'⟩ := h
  intro zm hzm hv
  refine forUp_sound (P := fun zm => VMV.testBit zm = true → ∃ as, coverOK p t zm as = true)
    ?_ 64 0 c c' hc' zm (Nat.zero_le _) (by omega) hv
  intro a s s' hs ha
  rw [zmStep, ha, cond_true] at hs
  cases hcov : coverOK p t a (readA 10 s).1
  · rw [hcov] at hs; simp at hs
  · exact ⟨_, hcov⟩

def inv7 (c : ℕ) : ℕ := c ^ 5 % 7

theorem inv7_spec : ∀ c < 7, 1 ≤ c → inv7 c * c % 7 = 1 := by decide +kernel
theorem mul7_ne : ∀ a < 7, ∀ b < 7, 1 ≤ a → 1 ≤ b → 1 ≤ a * b % 7 := by decide +kernel

theorem Q_of_lift {p : ℕ} (hp : 0 < p) {t : List ℕ} {c : ℕ} (hl : liftOK p t c = true) : Q p t := by
  intro y hy hlo hhi
  -- the mask of the slots divisible by 7
  let zf : ℕ → ℕ := fun i => if h : i < 6 then (if 7 ∣ y ⟨i, h⟩ then 1 else 0) else 0
  have hzf : ∀ a < 6, zf a < 2 ^ 1 := by
    intro a ha; simp only [zf, ha, dite_true]; split <;> norm_num
  obtain ⟨zm, hzm⟩ : ∃ zm, zm = slots 1 zf 6 := ⟨_, rfl⟩
  have hzm64 : zm < 64 := by rw [hzm]; simpa using slots_lt hzf
  have hbit : ∀ i : Fin 6, zm.testBit i = decide (7 ∣ y i) := by
    intro i
    have := testBit_slots hzf (a := i) (r := 0) i.isLt Nat.zero_lt_one
    rw [Nat.one_mul, Nat.add_zero] at this
    rw [hzm, this]
    simp only [zf, i.isLt, dite_true, Fin.eta]
    split <;> simp [*]
  have hcard : (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card =
      (Finset.univ.filter (fun i => 7 ∣ y i)).card := by
    congr 1; ext i; simp [hbit i]
  have hv : VMV.testBit zm = true := valid_of_card zm hzm64 (by omega) (by omega)
  obtain ⟨as, has⟩ := liftOK_sound hl zm hzm64 hv
  obtain ⟨hf1, hf5⟩ := free_len zm hzm64 hv
  obtain ⟨i0, fl, hfs⟩ : ∃ i0 fl, freeSlots zm = i0 :: fl := by
    cases h : freeSlots zm with
    | nil => rw [h] at hf1; simp at hf1
    | cons i0 fl => exact ⟨i0, fl, rfl⟩
  have hlen : fl.length ≤ 4 := by rw [hfs] at hf5; simp at hf5; omega
  obtain ⟨hi06, hi0z⟩ := mem_freeSlots.mp (by rw [hfs]; exact List.mem_cons_self)
  -- residues mod 7
  let cr : ℕ → ℕ := fun i => if h : i < 6 then y ⟨i, h⟩ % 7 else 0
  have hcr0 : ∀ i < 6, zm.testBit i = true → cr i = 0 := by
    intro i hi hz
    have h1 := hbit ⟨i, hi⟩
    rw [Fin.val_mk, hz] at h1
    have h7 : 7 ∣ y ⟨i, hi⟩ := of_decide_eq_true h1.symm
    simp only [cr, hi, dite_true]
    exact Nat.mod_eq_zero_of_dvd h7
  have hcr1 : ∀ i < 6, zm.testBit i = false → 1 ≤ cr i ∧ cr i ≤ 6 := by
    intro i hi hz
    have h1 := hbit ⟨i, hi⟩
    rw [Fin.val_mk, hz] at h1
    have h7 : ¬ 7 ∣ y ⟨i, hi⟩ := of_decide_eq_false h1.symm
    simp only [cr, hi, dite_true]
    have h2 := Nat.mod_lt (y ⟨i, hi⟩) (show 0 < 7 by norm_num)
    have h3 : y ⟨i, hi⟩ % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨hc01, hc06⟩ := hcr1 i0 hi06 hi0z
  obtain ⟨d, hd⟩ : ∃ d, d = inv7 (cr i0) := ⟨_, rfl⟩
  have hd7 : d < 7 := by rw [hd]; exact Nat.mod_lt _ (by norm_num)
  have hdc : d * cr i0 % 7 = 1 := by rw [hd]; exact inv7_spec _ (by omega) hc01
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, Nat.zero_mul] at hdc; simp at hdc
    · exact h
  let c' : ℕ → ℕ := fun i => d * cr i % 7
  have hc'z : ∀ i < 6, zm.testBit i = true → c' i = 0 := by
    intro i hi hz; simp only [c', hcr0 i hi hz, Nat.mul_zero, Nat.zero_mod]
  have hc'f : ∀ i < 6, zm.testBit i = false → 1 ≤ c' i ∧ c' i ≤ 6 := by
    intro i hi hz
    obtain ⟨h1, h2⟩ := hcr1 i hi hz
    have h3 := Nat.mod_lt (d * cr i) (show 0 < 7 by norm_num)
    exact ⟨mul7_ne d hd7 (cr i) (by omega) hd1 h1, by show d * cr i % 7 ≤ 6; omega⟩
  have hc'0 : c' i0 = 1 := hdc
  obtain ⟨α, β, hβ7, hall⟩ := coverOK_sound hp hfs hlen has c' hc'z hc'f hc'0
  refine ⟨7 * α + p * (β * d % 7), fun i => ?_⟩
  have hi := hall i i.isLt
  have hcong : (jv p t α i + (β * d % 7) * cr i) % 7 = (jv p t α i + β * c' i) % 7 := by
    have e1 : (β * d % 7) * cr i ≡ β * d * cr i [MOD 7] := Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)
    have e2 : β * (d * cr i % 7) ≡ β * (d * cr i) [MOD 7] := Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
    have e3 : (β * d % 7) * cr i ≡ β * (d * cr i % 7) [MOD 7] := by
      refine e1.trans ?_
      rw [Nat.mul_assoc]
      exact e2.symm
    exact Nat.ModEq.add_left _ e3
  rw [← hcong] at hi
  have hcri : cr i = y i % 7 := by simp [cr, i.isLt]
  apply key_mod p α (β * d % 7) (y i) (t.getD i 0) (cr i) hp
  · rw [← hy i, Nat.mod_mod]
  · rw [hcri, Nat.mod_mod]
  · exact hi

/-! ## The level `p` loop over sorted tuples -/

def liftStep (p : ℕ) (t : List ℕ) (s : List ℕ) : Option (List ℕ) :=
  match s with
  | [] => none
  | c :: cs => bif liftOK p t c then some cs else none

/-- Sorted tuples `(1, a1, ..., a5)`, `lo ≤ a1 < lo + n`, `a5 ≤ h = p / 2`: either the vectorized
level `p` test finds a lonely time `s / p`, or the next certificate proves the lifts. -/
def mainCheck (p lo n : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  force (p / 2) fun h =>
  force (TB p) fun T => force (RR p) fun R => force (OO p) fun O => force (GG p) fun G =>
  force (2 ^ (h + 1) - 1) fun M =>
  force ((T >>> ((h + 1 + 1) * 1)) &&& M) fun m0 =>
  forUp (fun a1 s =>
    force (m0 &&& ((T >>> ((h + 1 + 1) * a1)) &&& M)) fun m1 =>
    forUp (fun a2 s =>
      force (m1 &&& ((T >>> ((h + 1 + 1) * a2)) &&& M)) fun m2 =>
      forUp (fun a3 s =>
        force (m2 &&& ((T >>> ((h + 1 + 1) * a3)) &&& M)) fun m3 =>
        forUp (fun a4 s =>
          force (m3 &&& ((T >>> ((h + 1 + 1) * a4)) &&& M)) fun m4 =>
          force (zeroBits T R O G m4 >>> ((h + 1 + 1) * a4)) fun K =>
          bif Nat.beq K 0 then some s else
          forUp (fun a5 s =>
            bif K.testBit ((h + 1 + 1) * (a5 - a4) + (h + 1)) then
              liftStep p [1, a1, a2, a3, a4, a5] s
            else some s) (h + 1 - a4) a4 s)
        (h + 1 - a3) a3 s)
      (h + 1 - a2) a2 s)
    (h + 1 - a1) a1 s)
  n lo cs

theorem Q_of_mask {p a1 a2 a3 a4 a5 : ℕ}
    (hne : row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) a1 &&& row p (p / 2 + 1) a2 &&&
      row p (p / 2 + 1) a3 &&& row p (p / 2 + 1) a4 &&& row p (p / 2 + 1) a5 ≠ 0) :
    Q p [1, a1, a2, a3, a4, a5] := by
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  have hsW : s < p / 2 + 1 := by
    by_contra h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt p (p / 2 + 1) a5)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [Nat.testBit_and, this] at hs
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_row hsW] at hs
  obtain ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ := hs
  refine Q_of_good s (fun i hi => ?_)
  interval_cases i <;> simpa

theorem mainCheck_sound {p lo n : ℕ} {cs cs' : List ℕ} (hp : 0 < p)
    (h : mainCheck p lo n cs = some cs') :
    ∀ a1 a2 a3 a4 a5, lo ≤ a1 → a1 < lo + n → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
      a5 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5] := by
  simp only [mainCheck, force_eq] at h
  have hra : ∀ a ≤ p / 2,
      (TB p >>> ((p / 2 + 1 + 1) * a)) &&& (2 ^ (p / 2 + 1) - 1) = row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a1 a2 a3 a4 a5 hlo hhi h1 h12 h23 h34 h45 h5
  refine forUp_sound (P := fun b1 => 1 ≤ b1 → ∀ b2 b3 b4 b5, b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
      b4 ≤ b5 → b5 ≤ p / 2 → Q p [1, b1, b2, b3, b4, b5]) ?_ n lo cs cs' h a1 hlo hhi h1
      a2 a3 a4 a5 h12 h23 h34 h45 h5
  intro b1 s1 s1' hs1 hb1 b2 b3 b4 b5 g12 g23 g34 g45 g5
  refine forUp_sound (P := fun c2 => ∀ c3 c4 c5, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 → c5 ≤ p / 2 →
      Q p [1, b1, c2, c3, c4, c5]) ?_ _ b1 s1 s1' hs1 b2 g12 (by omega) b3 b4 b5 g23 g34 g45 g5
  intro c2 s2 s2' hs2 c3 c4 c5 k23 k34 k45 k5
  refine forUp_sound (P := fun d3 => ∀ d4 d5, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ p / 2 →
      Q p [1, b1, c2, d3, d4, d5]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 k34 k45 k5
  intro d3 s3 s3' hs3 d4 d5 l34 l45 l5
  refine forUp_sound (P := fun e4 => ∀ e5, e4 ≤ e5 → e5 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, e5]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 l45 l5
  intro e4 s4 s4' hs4 e5 m45 m5
  have hb1h : b1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra b1 hb1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h] at hs4
  set m4 := row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) b1 &&& row p (p / 2 + 1) c2 &&&
    row p (p / 2 + 1) d3 &&& row p (p / 2 + 1) e4 with hm4
  have hm4lt : m4 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a5, e4 ≤ a5 → a5 ≤ p / 2 →
      (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (a5 - e4) + (p / 2 + 1)) = decide (m4 &&& row p (p / 2 + 1) a5 = 0) := by
    intro a5 ha5 ha5'
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m4 a5 hm4lt ha5']
    congr 1
    have : (p / 2 + 1 + 1) * a5 = (p / 2 + 1 + 1) * e4 + (p / 2 + 1 + 1) * (a5 - e4) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha5]
    omega
  have hgood : ∀ a5, e4 ≤ a5 → a5 ≤ p / 2 →
      (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (a5 - e4) + (p / 2 + 1)) = false → Q p [1, b1, c2, d3, e4, a5] := by
    intro a5 ha5 ha5' hf
    rw [hK a5 ha5 ha5'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)) 0
  · rw [hk0, cond_false] at hs4
    refine forUp_sound (P := fun f5 => e4 ≤ f5 → f5 ≤ p / 2 → Q p [1, b1, c2, d3, e4, f5]) ?_ _ e4
      s4 s4' hs4 e5 m45 (by omega) m45 m5
    intro f5 s5 s5' hs5 hf5 hf5'
    cases hbit : (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (f5 - e4) + (p / 2 + 1))
    · exact hgood f5 hf5 hf5' hbit
    · rw [hbit, cond_true] at hs5
      unfold liftStep at hs5
      split at hs5
      · simp at hs5
      · rename_i c cs
        cases hl : liftOK p [1, b1, c2, d3, e4, f5] c
        · rw [hl] at hs5; simp at hs5
        · exact Q_of_lift hp hl
  · have hk : zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4) = 0 :=
      Nat.eq_of_beq_eq_true hk0
    exact hgood e5 m45 m5 (by rw [hk]; simp)

/-! ## Normalization: scale by a unit, fold signs, sort -/

theorem neg_mod (N p w : ℕ) (hp : 0 < p) (hN : p ∣ N) (hN1 : 1 ≤ N) (hw : w % p ≠ 0) :
    (N - 1) * w % p = p - w % p := by
  have hsum : ((N - 1) * w + w) % p = 0 := by
    have : (N - 1) * w + w = N * w := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hN1]
    rw [this]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hN w)
  have h1 := Nat.mod_lt ((N - 1) * w) hp
  have h2 := Nat.mod_lt w hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.lt_or_ge k 1 with hk0 | hk0
      · have : k = 0 := by omega
        rw [this, Nat.mul_zero] at hk
        omega
      · omega
    · have : p * 2 ≤ p * k := Nat.mul_le_mul_left p hk2
      omega
  rw [hk1, Nat.mul_one] at hk
  omega

theorem solve_of_sorted (p : ℕ) (hP : p.Prime) (hp7 : 7 < p)
    (hQ : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 → a5 ≤ p / 2 →
      Q p [1, a1, a2, a3, a4, a5]) :
    ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) → 1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
      (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
      ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p := by
  intro x hx hlo hhi
  have hp0 : 0 < p := by omega
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hP).mpr (hx 0)).symm hP.one_lt
  have hco : Nat.Coprime p 7 := (Nat.coprime_primes hP (by norm_num)).mpr (by omega)
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hco v 1
  have hu1' : u % p = v % p := hu1
  have hu7 : u % 7 = 1 := hu2
  have hb0 : u * x 0 % p = 1 := by
    rw [Nat.mul_mod, hu1', ← Nat.mul_mod, Nat.mul_comm]; exact hv
  have hpu : ¬ p ∣ u := fun h => by
    have : u * x 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
    omega
  have hbne : ∀ i, u * x i % p ≠ 0 := fun i h =>
    (Nat.Prime.not_dvd_mul hP hpu (hx i)) (Nat.dvd_of_mod_eq_zero h)
  let f : Fin 6 → ℕ := fun i => if u * x i % p ≤ p / 2 then u * x i % p else p - u * x i % p
  have hf : ∀ i, 1 ≤ f i ∧ f i ≤ p / 2 := by
    intro i
    have h1 := hbne i
    have h2 := Nat.mod_lt (u * x i) hp0
    simp only [f]
    split <;> omega
  have hf0 : f 0 = 1 := by
    simp only [f, hb0]
    split <;> omega
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  have hm : ∀ i j : Fin 6, i ≤ j → f (Tuple.sort f i) ≤ f (Tuple.sort f j) := fun i j h => hmono h
  have hg0 : f (Tuple.sort f 0) = 1 := by
    have h1 := hm 0 ((Tuple.sort f).symm 0) (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, hf0] at h1
    have := (hf (Tuple.sort f 0)).1
    omega
  have hQt := hQ (f (Tuple.sort f 1)) (f (Tuple.sort f 2)) (f (Tuple.sort f 3))
    (f (Tuple.sort f 4)) (f (Tuple.sort f 5))
    (by have := hm 0 1 (by decide); omega) (hm 1 2 (by decide)) (hm 2 3 (by decide))
    (hm 3 4 (by decide)) (hm 4 5 (by decide)) (hf _).2
  have hget : ∀ i : Fin 6, [1, f (Tuple.sort f 1), f (Tuple.sort f 2), f (Tuple.sort f 3),
      f (Tuple.sort f 4), f (Tuple.sort f 5)].getD i 0 = f (Tuple.sort f i) := by
    intro i
    fin_cases i
    · simp [hg0]
    all_goals rfl
  let e : Fin 6 → ℕ := fun i => if u * x (Tuple.sort f i) % p ≤ p / 2 then 1 else 7 * p - 1
  let y : Fin 6 → ℕ := fun i => e i * (u * x (Tuple.sort f i)) % (7 * p)
  have hy : ∀ i : Fin 6, y i % p = [1, f (Tuple.sort f 1), f (Tuple.sort f 2),
      f (Tuple.sort f 3), f (Tuple.sort f 4), f (Tuple.sort f 5)].getD i 0 := by
    intro i
    rw [hget i]
    simp only [y, e, f]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 7 rfl)]
    by_cases hc : u * x (Tuple.sort f i) % p ≤ p / 2
    · rw [if_pos hc, if_pos hc, Nat.one_mul]
    · rw [if_neg hc, if_neg hc]
      exact neg_mod (7 * p) p _ hp0 (Dvd.intro_left 7 rfl) (by omega) (hbne _)
  have h7y : ∀ i : Fin 6, 7 ∣ y i ↔ 7 ∣ x (Tuple.sort f i) := by
    intro i
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    have he : e i % 7 = 1 ∨ e i % 7 = 6 := by
      simp only [e]
      split
      · left; rfl
      · right; omega
    simp only [y]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro p rfl), Nat.mul_mod, Nat.mul_mod u, hu7, Nat.one_mul,
      Nat.mod_mod]
    have hr := Nat.mod_lt (x (Tuple.sort f i)) (show 0 < 7 by norm_num)
    generalize x (Tuple.sort f i) % 7 = r at hr ⊢
    rcases he with he | he <;> rw [he] <;> interval_cases r <;> simp
  have hcard : (Finset.univ.filter (fun i => 7 ∣ y i)).card =
      (Finset.univ.filter (fun i => 7 ∣ x i)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Tuple.sort f) (fun i => h7y i))
  obtain ⟨s, hs⟩ := hQt y hy (by omega) (by omega)
  refine ⟨s * u, fun j => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, Tuple.sort f i = j := ⟨(Tuple.sort f).symm j, Equiv.apply_symm_apply _ _⟩
  have hsi := hs i
  simp only [y, e] at hsi
  have hmul : s * (u * x (Tuple.sort f i)) = s * u * x (Tuple.sort f i) := by ring
  by_cases hc : u * x (Tuple.sort f i) % p ≤ p / 2
  · rw [if_pos hc, Nat.one_mul, Nat.mul_mod_mod, hmul] at hsi
    exact hsi
  · rw [if_neg hc, Nat.mul_mod_mod] at hsi
    have hre : s * ((7 * p - 1) * (u * x (Tuple.sort f i))) =
        (7 * p - 1) * (s * u * x (Tuple.sort f i)) := by ring
    rw [hre] at hsi
    by_cases hz : s * u * x (Tuple.sort f i) % (7 * p) = 0
    · exfalso
      have : (7 * p - 1) * (s * u * x (Tuple.sort f i)) % (7 * p) = 0 := by
        rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
      omega
    · rw [neg_mod (7 * p) (7 * p) _ (by omega) (dvd_refl _) (by omega) hz] at hsi
      have := Nat.mod_lt (s * u * x (Tuple.sort f i)) (show 0 < 7 * p by omega)
      omega


theorem c13_0 : mainCheck 13 1 6
    [0x847009e0c0013857c08001703385000020db03384000181b306000c833e067087830000c10f040003813e040000822c1be040019839c10000f053843c1be040001063c13e040012057c080020094059c10000608782cc34e15f020009c2be04000205f83660c000582cc34e15f02000841e6080012853c1ce11f02000c81fc1bc0b382] = some [] := by
  decide +kernel

theorem sorted13 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 13 / 2 → Q 13 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 6 := by norm_num at h5; exact h5
  exact mainCheck_sound (by norm_num) c13_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol13 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 13 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 13 ≤ s * x i % (7 * 13) ∧ s * x i % (7 * 13) ≤ 6 * 13 :=
  solve_of_sorted 13 (by norm_num) (by norm_num) sorted13

theorem c31_0 : mainCheck 31 1 1
    [0xf020007c10001e08f830001618f0e0002c31e1c000f847c08001f040000c23e0c0003859c5000070b38a0002e09f020002423e0c0003059c6800060b38d000340df08f82000181a71a0003034e340006067c24e35f060001c2f22800088e3c34e2a71a0004471e1a71538d,
    0x7c08001f020002423e0c0005853c38000b0a7870002e10f10f810003e040002847c1800251998e0004a3331c000140e63df040005023e0c00120b3c400024167880001e05f040009c6800271a000601b610f0b38d00078340003059c54e3271a000182ce2a71938d,
    0x3c08000306f82000060df040009c6ce2400138d9c48001408d837c08000a04f830001409f060008c49e140011893c28001f06f81000060df04000142ce300002859c60000a0538a9c63e0c0007870001e1c0005849c61e1c001c870000e30f107870000e30f10787,
    0x7c08001f020007c200007107860000e20f0c0003413e11f020007c08000306f820000414f0e0000829e1c0007057c1be04000f840001820f0a0003041e140006837c23e0400138c0004e30000d839c63e1000078c0004e34f0f38c0004e34f0f38c,
    0xf810003e040007830004624f0c0008c49e18000f017c18001f020002c23e080004853c4000090a7880000a10f0af827c08000b08f820001c14f100003829e200007823c43e040004853c3000090a7860003e11f06000a42f818000205c071e20f0c000102e038f10786,
    0xc1be040003037c08000606f810001e140007850002c0df027850003e08000f820001e1b31e0003c3663c0007827c20001f040009061e2000120c3c40001802f837c10000f0e7860001e1cf0c0007c0be10001f050004e2cf0c7850004e2cf0c785,
    0xc13e040001827c08000f060009c4ce2c0013899c58002712f830001209f020002c0be0800138a0004e280006023c3be127140002c0be080005063c28000a0c7850001e15f02f840000e34f100001c69e200002873c0be0c001f0a0001e14f0f38a0001e14f0f38a,
    0x1f060002413e04000f830000c227140001844e280003017c13e0c0004827c08001f06000303ce300006079c60000602f827c18000302f840001e140007850002c05f047850000e1a7180001c34e30000b827c0be0c001f050000a227147850000a22714785,
    0xc0df02000241be04000b837c08000e0e7850001c1cf0a0000c4ca2cf0af810003e10000f840001218f0a0002431e140003037c0be100007820000a1a7160001434e2c000b847c100006187860000c30f0c000300be0df040001437c1400020c9c59e18f0a0001064e2cf0c785,
    0xf080002c13e040005827c08000b107850001620f0a000540ba09f080002c13e040005827c08000b0a7860001614f0c0007c13e100007830000e1731c0001c2e638000a027c0be0c000606cc70000c0d98e0003e09f060001829e3800038b9c6663f31c0001c5ce3331f98e] = some [] := by
  decide +kernel

theorem c31_1 : mainCheck 31 2 1
    [0x1e04000f820001c19f060003833e0c001206f870000104f847c08001f04000541ce28000a839c5000030bf0f0002e09f02000441ce340008839c6800240bf0e000201331ef820000a0e71a0001c2f2280001069c53e0e71a0001c2f2280001069c53e0e71a0000c36623c1bf0f,
    0x7c08001f020001433e100002867c2000240bf0e000101731cf810003e040007067c18000e0cf83000481be1c000cc7be080003033c400006067880004e17e1c0003c0be0800138d000783400138a7c1ce34001e0d0004e29f0738d000522be1fe0d,
    0x781000060df040000c1be080001039c4800200dc890004e25f02000781be08000f037c10002714000e450002314f81000060df04000141ce34001186f06800020798f9c6be080002839c6800230de0d000040f31f38d7c10003e140000418e3271738a000022dc1bc8a,
    0xf020000c1be080001837c100009107870000a1b30e0002c41e1df020000c1be0800198f000360e714000f87800131ef810001e11f040002c1ce2c001185e45800211338b9c6be080004853c38003e1e0000c2be11f0598f0006015f160001069e167167870004e1a70bf0f,
    0x3c08000306f82000060df040002441e1c000286cc38000b107877c08000906f82000120df04000242be10001285e448000f04f810000a0df04000081ce24000385e448000e0ce049c6be080002837c2000060d987000023010a7883c3be08000985f84800040a6033c3ce367120008434e17c1bc89,
    0x781000060df040000c1be080003893c3800050d9870004424f0ef810003c0df040003011e20000b033c4000030b9880000815f06f81000060df04000141ce34000385e4500010067869c6be080004843c3800070b9870004e31f047870004217c10000282ce34f107870007c3f30f988,
    0x3c08000306f82000060df040002c1ce24000186f87800070c7887c0800120598e0000c0b31c0008c49e14001185f87000331ef81000060df04000141ce30001205f870000306f829c66638000787000661c000e04cc79e1c001c870000e30f107870003c3b311987,
    0x1e040005047c10000308f820001215f080000c2fc3c0007827c08000306f82000060df040003433e0c001807f8780014047887c08000506f820004e24001c89000040cf0cf829c48000506f84000401fe1e000042e63df06f820007c240001071869a20f0b389000543be1fc89,
    0x1e040001837c10000306f82000120e71200088372240002029c4be040005857c10000c04788000161cf100000c2e6200009023c43e040001037c10000308f8300048179120005419e15f0538a0000e11f06000842e6200004057813e0cf10000843f8200002849c53e0e712000845c61b30f988,
    0x1f020007c08000c047860000a0cf0c000103661c0008029c63e04000f81000060df040001844e28000385e450001308f827c08000306f820000c227140001c2f2280009847c13e0400138d00078340008839c64e3400078d000220e71938d000622270de0d,
    0x3e04000f810001815f040002c1ce2c001185e45800271338b7c08001f02000181be08000c839c6000050de0c0003a09f08f81000663c0013897c20003e1e0005c24e2df020002433e10001f0f000463a71998f000101cf180002834e2e718f840003c3bc19f0f,
    0x3e04000f81000120b31e0002c1ce2c000286e45800271338b7c08001f020000c1be080002839c6800230de0d0002611f04f81000020df040009c500039140002014e29f02000142ce340011069c28001004785cc7ce34001f0a0000e2271b38a000322e70bc8a,
    0xf810003e04000683cc78000b0738b00046179160009c4ce2df020007c08001f040001419e180014099c300005127867c08001f040003c1be10001285e450001804f847c08000306f84000461670c000c87663df040004c2f2180002839051e19f080000434617915f0f,
    0x1f020007c08000506f82000040e7120001c2f22400030b3c2ce25f020007c08000606f82000320e7180004447c3c0004086814e31f020007c20001f08000142fc3c000e027c0be10000f840000e17c180007c14e31f080006037c2400120d6c1ce25f08000c03f22e70bc89,
    0x1f020007c08000506f82000040e71200080372240013897c23e04000f81000060df040002c34e28001086e45000321cf827c08000306f820000c0df080008044e140007057c23e0400138d00078340007867c14e3400078d0001e1df0738d0004c17915e0d,
    0x7c08001f02000441ce340001039c4800070bc89000100f31f3897c08001f020007c10000506786000522a70c0009451e19f020007c10001f08000182f2240002037c23e04000f840000817c1a0002443e11f040004437c240002057c1ce25f080000c3783670bc89,
    0x3e04000f810000c0df04000641ce3000070ef878001d04f847c08001f020000c1be080002839c6800070bc8a0006439f04f81000140df04000281be10000185cc40000a047887c08000a06f8400044173100003431e21f04000c42f8200004039854e36718000142f837c19988,
    0x1f020007c08000606f82000060df080004447c3c000e827c23e04000f81000060df040000c19e1c001205cc380027147877c08000a06f82000120df08000142fc3c0011893c2be0400138c0007830000702cc74e3000078c0004e34f0f38c0003c3fe1de0c,
    0x3e04000f810001c09f060002823e0c000306cc3800221cf827c08001f020002c23e080006069c6800230de0d0002611f04f81000040df040009c500039140007414e29f020001423e0c000385cc3800331ef823c38003e14000741ce36714000803322730fc8a,
    0x7c08001f020003813e0c0005047c1800200dc890002a08f0cf810003e040005847c1000070f38d0000e179140004c23e09f02000081be080001847c1800240bc89000020a7153897c08000508f83000061bc180001421e21f06f82000201be140006824e25f060000433833c1bc8a,
    0xf810003e04000a027c1800050cf83000061b9160009c4ce2df020007c08000b08f820000e1e71a0001c2f2280009847c13e040004037c10000908f830000e179140004021a22714f810002c11f06000102f8340004887c11e1b31c000c037c280001043434e35f060001c2f22e70df0e,
    0x7c08001f020000c1be080007067c1800050df0f0002611f04f810003e040001837c10000e0cf830000a1be1e0004c23e09f020001011e1400138a00072280002829c53e0400138d00078340006023c44e34001f0a000120c71538d0000a15c1bc8a,
    0xf810003e040001837c1000050738d000421b9140004c23e09f020007c08000306f82000060cf0e0001c3661c0004843c3be040005823c28000d10785000022270a0001019c15f04f81000220cf0e0008834e140001029c61e14f0e000643e6140000831c34e3271a0008033833915385,
    0xf810003e040002867c20000b0d38a0000e179140001424e31f06f810003e04000f82000140e712000803f2240002879c4be04000f820003c0e712000142f22400138a7c0800271a000f06800150938d7c10000f1a0002021e1a71338d0007833915e0d,
    0x1f020007c0800110738d0000a0e71a0001c2f228000109741ce35f020007c08001f040001419e180014099c300005127867c08001f04000302be10000185cc40000f0af827c08000c06f840000e173100002c33e11f04000842f8200000839c51e20f0c000142f22670d988,
    0xf810003e040000853c38000306787000481730e0009c51e1df020007c08001f040001419e180014099c300005127867c08001f04000741be10000185f870000f0af827c08001206786000401e70c0001c63e11f040004c2f2180004031c69e1cf0c000902ec3fc19386,
    0x3e04000f810000e0cf0a0002c39e140001079c28000c0f98e7c08001f020007c10001f0800080372240002037c23e04000f82000061df06000c83fc380001033833e09f020007c2000050d3850003810f0af82000121f30a0009c49e15f08000443f83270bc89,
    0x3e04000f810003e0c000f83000481be1c0000c33e09f060007c08000d0ef820004e28001c8a0003a0a714f810001611f040000824e24001205e4480008104023834e25f020007c1800060df0e0002010f10f827c18003e140000428e1e714f830004e17e1fc8a,
    0x1f020007c08000206f820000611f0600008372240000829c54e25f020007c08000206f820000611f060004c3f224000e829c4be040005823c2800010e785000022270a0001021c15f04f81000160cf0a000842f8300008837814e30f0a000443e614000204681ce24f0a000306e623915c89,
    0x1f020007c08000806f820001211f0600080472280008042c34e29f020007c0800331c0002423e0c001f0e0002605f0598e0001608f0a0000439e140000889c280004087057c13e04000b047c18003e1c0000811618f0b98e000221f30a000101ce3671738a000642270bf0e,
    0x1f020007c08000f06785000021cf0a0000454e1400130a3c2be04000f810003e080001867c200009159880001c21f04f810003e08000e837c2000320ff0e000040ce0cf827c08000d06f8400006173100003436639f04000c0466140000849c4ce28f0a000143783670b988,
    0x1f020007c0800090798e000260e712000182f22400028b9c53e04000f810000a0df08000741be10000185f87000010e7057c23e04000782000120df080008437224000f817c10001c06f840004617e1c0001843e0df04000442fc24000a839c49e15f080008037c3a70bc89,
    0x1f020007c08000b0cf820001e18f0e000f8780008046837c0e63c000f810000a0df04000141be10000306cc38001f067877c08000506f820001815f08000f878001908f81cc78000306f840000a1a70a0000414e2cf0b38d000281b90a000441ce2671af840004c17c1bf0f,
    0xf810003e040007847c1000090a7870007c3c00130d7c0e63c000f810001c09f060002433e0c0009079c30000d0cf827c08001204f830001a15f06000f878001a08f827c08001a08f830000a1670c0000414626718f830001217e0e0001021620f0cf830004e17c19f0f,
    0xf810003e040008043c2be0c0004853c38003e1e0002021a0df0398f0003e04000f82000160cf0e000843661c000b829c6be04000f820001a0e716000f87800010698f7c13e040002859c5800050bc8b0004a2e71af820001217e0e0001039e1a71b38b000422330ff0f,
    0x1f020007c0800050cf840001210f0e0001c2e61c0004863c43e04000f810003e080005833c3800210d987000463df04f810003e080003093c4000070b9880001c11f04f810004e34001e0d0002a1271af8200072340002037c21e2271a000082b02fc19e0d,
    0x1f020007c08001008f820001815f08000f878001908f81cc78001f020004813e0c0002867c18003e1e000303be09f02000141be080002837c2000220dc89000280df04f81000240df080000c2f2240000893c2be11f06000a83f214000405944be0df080000434617913f0f,
    0xf810003e040009027c1800050cf830007c3c000d047c13e04000f810001415f040002c39e14001f0f0000a08f0af81000040df040001c23e0c000386cc4000070e7887c08000608f8300042179140008449615f06f820003015f100000418e34f0a788000261f915f0f,
    0xf810003e040002847c18000d0af830007c3c000083342be11f020007c08001f040005c24e2c001f0f000101131ef827c08001f04000141ce24000286e448001008f827c080005073890000a1b912000081ce32716f820000a267160000c41e15f073890006623913f0f,
    0x3e04000f810003e0c000f83000441e70c0001833e05f060007c08000b08f820000a10f10000842e6200003873c43e040005847c10000e0a7880004c17310000141663df020007c1800030bf0e0003a11f04f830005217c0c0008c59e19f06000102f22fe1d988,
    0xf810003e040007847c18000708f8300042173100001c39e21f020007c08001f04000141ce24000286e448001008f827c08001f040000c51e20000385cc40000e08f827c08000c0af8300040179120000863e0df040004029e240002033c29e22712000842e41fe1fc89,
    0x202786000140df02000281be040002053c3000210b9870003e04f0c7870003e08000f820000a0cf0c000143661c0002018449e1df040007c10000712f830007227e1c000080ce2df08f820000e25f06000e44fc380001019c5be11f040003c6800051138d000222a50de0d,
    0x6013e040003017c10000602f820000a1671a0001434e14000a829c5be0671a000180be0800198f000181e718000f87800231d38ccc78001f080007c2000230de0c0003e0a718f840003e10001f0f0001a0df0998f000241bc0a0003c29e19f08000882ce1bc1bf0f,
    0x381cc78000602f820000c05f040000c1be10001206f878001406f819c5be080004827c08000904f810001c1a7140000c37c3c000201cc73e0b31e0005013e0400138d00078340007867c14e340007850004e140005819c51e14001e050002c0c70b38d000661f915385,
    0x381cc7800110738d0001604f0a000142ce340010899c2800020b38b7c0ce34000f820003e080005873c3000310f386000643b31ef820003e08000f84000481bc1a000180be11f040007c2000210bf0f0001a15f08f820000c1bc0a0002c39e19f080000434c17e1fe0d,
    0x3009f02000180be0800198f0001621f08000f878000f0598ecc78000304f810000609f02000182be0c0002859c30000b04f817c18000b04f810004e30001e0c000260df0938c0002411f06000f878000402982cc7663c001f0c0000621f0738c000601fe1fe0c,
    0xa037c08000902f84000663c0004867c20003e1e0008c74e3331e0007c10001f04000142ce2c000285e45800251738d7c10001f040001433e10001186f060000106b019c6be080005039c58003e1e000041aa0731ef820003015f1a0000c34e36716f84000722a70bf0f,
    0x381cc78000304f810000609f020006823e0c0008879c30000b04f817c18000904f810001209f02000142ce340009879c28000104e81cc7ce340005817c10000508f83000061bc18000101ae10f0cf810000c11f06000842f2280001827419e15f0200050378140001043c2ce35f06000c04261e70d385,
    0x70398f000140df02000281be040003057c1800070be0c0004e25f02f830003e08000f820000a15f08000982fc3c00190ecc7be08000f820001e180013860000a1df047860000611f060000c2fc3c0005837c0be08001f060001e21f08786000661fc19386,
    0xe0731e000281be040005037c08001706785000441a70a0009c51e1731e0007c10001f04000143ce2c000987e45800231398f7c10001f040009c68003c1a0005424e35f040002c1ce280011089c2800190338b7c10001f1a0000431e2271a000082e01f311e0d,
    0xe0731e000241be040004837c0800050b38b0000a17916000142ce2df0338d000020df02000041be040001837c2000230b3860001004f08786cc78000f04000641be10000306f06800040338d7c10002512f840004c17916000441e63df04000902fc18000f033c3be12716000102f22e70de0d,
    0x3017c10000304f810001609f020001423e0c001c8b9c30000204f013c33e0c0004827c08001404f810004e34001e0d0000e29f0538d0001605f040002833e0c001086f8700001107867c0e638000c047c180011113850000811502f837c10001f1a0000822a0cf0b38d000702a70be0d,
    0x500be100005037c08000a06f810000c0df080004c3ce140006057c1be05f080007c10001f04000641be10000987e44800110938b7c10001f040003833e0c000988cc38001f0338b7c1000050af84000442270a0001c0ce25f040003c6800271338d000401730fe0d,
    0x902f84000140df02000281be040005037c2000220b988000080df0338c7c20001f040007c1000050cf84000461bc180002008e2df08f820003e0800138d00078340008015c1ce35f04000501be10001105cc400007167887c10001f1a0008c64e2e71a000082e41fc19e0d,
    0x281be040004847c08000a0398e0000a11f060001c2e61c0002019c56638f0e0007c10001f040001833e0c000286cc38000f06f817c10001f040009c68003c1a0005424e35f040004423e0c000385e45000170398e7c10001f1a0008c61e1a71a000102dc3b30fe0d,
    0x1827c08000304f810003e0c000f830004e180005069c63e0c0004827c08000b02f820000c1671a000c03f8300008829c64e35f020002c0be08000b849c6800040be0d000040b31ef81cc70001f060000c2fc38000e847c13e0c001f060002e1271af83000622fe1d386,
    0x281be040004847c0800031cf810000a11f060000c378300002035c21e19f020007c10001f040003823e0c000086e448000f06f817c10001f040009c68003c1a0005424e35f04000302be0c001005e448001a02f837c10001f1a0001c4be0e71a0008037c3bc19e0d,
    0x140df020002423e04000481cc70001608f830000817e1c0002029e19f0398e0003e08000f820000a11f060000c3722c0003837c0be08000f820004e34001e0d0002a1271af820003011f06000844f22c0005017c1be08000f8d000463271738d000703fe1de0d,
    0xa06f81000140df020003009e140008033c4000200d385000200cd0cf813c40001f040007c10000e0cf83000183b30e000080ce2df08f820003e080007067c18000c1d9870000406716f847c10000406788000042270a0004c23e05f040003c6800071138d000201d311e0d,
    0x140df02000281be040005813c28001106787000441a70a0000819e15f027870003e08000f820004e34001e0d0002a1271af820003e080005843c380029139870004024f0ef820002c0cf0a000a04ce14000d847c0be08000f8d0004430f0d38d0004c3a70de0d,
    0xa06f81000120df020001823e040007067c1800260b9870002c0cf1138a7c08000906f810000c11f020003833e0c001305cc380016067889c53e04000782000080e71200004372240004019c4be080000839c4800200bc890001e11f040003c6800051138d000022b813e0d,
    0x140df02000241be0400018a7c0800271a000f068001506f819c68000106f810000c11f02000301be10000385cc400004149843c33e04000782000320df080004c3ce18000904cc7be080002837c2000070b9880001e11f040007c6800010a6837c24e34000807942f03f915e0d,
    0x70398f000140df02000281be040007850004e140001031c4be04f0a0007c10001f040007c20003013f0f0001421f08f820003e080001877c1800320ff0e000120f31ef820003e10001386f870000f06f817c10003e0a0002c41e15f080000436223e1f385,
    0x1827c08000304f810003e0c000f83000481be1c000c87663df060002413e040005817c10002714000e450000b027859c50000b02f820000c10f0a0004c44e140002821c41e15f020007c1800060df0e0002004f10f827c18003e140001039a10f0af830000e17e1fc8a,
    0xc13e040004827c08000b02f820000c11f0600044472280001067c1be09f020002413e040005817c10000608f83000601fc18000343663b31e000240e6380007850004e140002827c09e140004877c1800230de0c0000404f04f839c60003e0a0001444e28f0a000043d833e1d385,
    0xa06f81000120df02000303be04000f033c2800220f385000042631e7857c08000106f810002011f02000341be10001185f870001f06f847c08000f040003c33e10000c8ae4580005067867c10001c06f840001837e1c000300be0df040001437c140008039c61e15f08000404fc3f917385,
    0xf840001609f020002c13e04000f840004e17e1e0002c3e63df080002c13e040005827c08001f080008c2fc3c0000819c4be09f080007c18001f06000f870000f02f827c18001f06000f87000331f98e000221df0a0003c33e11f060001437037917f0e,
    0x1609f020005013e040005817c10001808f830000223c1a0001022a05f06f820002809f02000cc70001908f830007c38000e84cc7e6380002827c08000f0a0009c2800070ef823c28000a10f830007c38000581cc7e638000f850004a2a71a785000722be1d385,
    0x2312f8100066380005813c30000f06000f87000131cf830001605f040002c0be08000c849c5000250bc8a00004167147887c10000b02f820001612714000f870000b0398fcc70001208786000322e70c0001021e20f0cf820002617c0c0003024e29f06000102e62270df0e,
    0xf83000140731c0002c33e04000f830004a179140001c3ce29f060007c10001f040007c1800240df0e0002605f04f830003e080003849c5000070bc8a0002e0731cf820000412712000802f2240000848c5be05f04000802f2240004055c24e29f06000b07e61f913c8a,
    0xcc70000506f810000c15f02000302be0c001f0e0001e0f31f98e0000a0df020004023e04000a047c18003e1c000383be0731c0003c10000308f83000722f9140007c0be080001857c2000060be0d0000615d02f820004015f0e0002432e10f0ef83000661fe1ff0e,
    0x3e0c0005817c10000b02f820003e0c00088a9c30001d08f827c18000b02f820006638000f830007c3800138b7c13e0c0005813c2800050e7850004217c18000040bc0a7187850001a20f0a000f870002716785cc7000140dc85000041a718f83000722e70bf0e,
    0x1619f020004c0ce300005813c28000b067850004217c18000240aa0e7187850003e08000f820000619f060002457224000d017c1be08000f820002c11f06000cc3f2240008819c4be080002859c6800310f3850003611f02f82000601b90a0001c69e16712000803661e70bc89,
    0x141be0400198e0001604f0a0005823e0c001f0e000080ce02785cc70001f040007c10001808f83000441b916000280be0df040007c10001c08f830007c380005017c1be080002859c6800310f3850003611f02f820007017e16000283ce24f0b38b0004a1bc1bf0e,
    0x2c09e1400018a7c08000c0ef810000a1671a000c43ce1400100a440ce24f0b38d0000c11f020004023e040006837c2000030b988000020410f98fcc73e100007820000a0df08000a0566200007847c10001c06f84000483fe1c000300be0df040001437c14000a032c41e15f080000c3261e70be0d] = some [] := by
  decide +kernel

theorem c31_2 : mainCheck 31 3 1
    [0x3c080002053890001e1a71a0003c34e34001806f8480005087867c08000505389000463cf0a0008c79e14001985f850000f06f810002c0a7180005814e30001985f848001f0738a9c48000f0e000e4380007187883c3800390e0001c61e20f0e000842f21be13c87,
    0x1f020007c08001d04f840003a09f080006037c2400118a7c23e04000f81000060cf0e0000c19e1c001985f84800100538b7c08000906f84000120df08000cc2fc240008029c5be0400138c0001e3000138d3c3ce3000078c0004e34f0f38c0005019f1678c,
    0xf020005c14e24000b829c48001004788000401bc10000182663df020008c49e140011893c280004047880001027c100003c1be04000b029c60000a0938c0004014f180001c2b60df0938c00014127180008029e300003856c1be12718000783800101c7870004017c11c87,
    0x7c08001f020004411e180003023c30001411c860001810f0cf810003e040001897c18000d0af83000742730a0007421e15f020000c4be0c0006857c18003a139850003a10f0af810004e3000078c0000a0a71b38c0003c1c00018c3c3800390dc87,
    0x3e04000f81000121a716000241663c0018057c5800080930d9c5be04000f810003409f060003c3800390e0000411c20f0ef810004e28000602cc78003e140003c14e2df020001413e0c001f0a0000834108a827c1ce28001f070004e30f0a7870004617e15c87,
    0xf810003e04000a829c50000a04787000421731e0003c41e1df020007c08001a04f830003409f06000443f218000a043441e1df020009c58000c0598f0003e2c000b039c5be04000d047c18001f16000041161a71538b000201be0e0003429e21f06787000621b31ef8b,
    0xf810003e040005839c5800090598f0001219f16000041cc36716f810003e04000b029c60000f0e000e4380001044889c63e04000a833c28001104785000242730a0008479e15f020007811e14000c86cc2800100538d9c64e28001f070004630f0a7870004214f19c87,
    0x3e04000f81000160a7120001413e10000985f84800080538c9c4be04000f810003409f060003c3800390e0000411c20f0ef81000120df080001413e10001885f848000104e849c53e040002827c1800230bf09000020a314f837c20003e0e0008c79e20f0e0002034823e13c87,
    0x1f020007c08000b053890000a09f080004c2fc24000402383ce25f020007c08001a04f830003409f06000443f218000402c874e2df020001814e240002827c2000100af8b0004a2731cf810000a11f06000c037c24000a02186be0e712000883f8180004023c41e18f0e000482f218f1af8b,
    0xf810003e040005829c48000504f84000601be120000414c36712f810003e04000b029c60000f0e000e4380001044889c63e040005843c28000506f84000242730a0009c5ce29f020003414e3400060acc28000104f849c6ce24001f07000423271a7870004214f19c87,
    0x7c08001f020007413e100002827c20003815e080000e19f08f810003e040001897c18000f0e000e43800301c7877c08000906f840000a15f080008c2f8200004837c23e0400138c0001e300001829c59e16718000f838001f0938c000582331fc87,
    0x3e04000f810003409f060003c3800390e000044a608f0ef810003e040002829c680005087880004217c100001c34e35f020009c50000708f830007c280000833c29e21f020002813e0c001f0a0003a0e71b38a0007c1c0000845c11e20f0e000403643cf1bc87,
    0x3e04000f810003409f060006813e0c000c06f8500002108821c33e11f020007c0800160538c00014127180008029e300003059c63e040009047c18000c0af830006617e140004011e1731cf810001409f060004437c280003849c54e31f06000783800101c787000242790dc87,
    0x1f020007c08001a04f830003409f06000884f2180000823c41e19f020007c08001d0538d0001e1c001c870006038f0ef810000611f060002c23e0c001985f848000a10b847c1be0400138c0001e300005047c1ce30001f070001e1070f38c000582390dc87,
    0x1f020007c08001a04f830003409f06000443f2180004028c4ce2df020007c0800050538d0001208f0e000842f8200007879c6be040009027c18001204f830004417e140001010612714f810001209f06000c037c280002023434e35f06000883f8180001029469e1df06000082f82390fc86,
    0x7c08001f020006813e0c000d027c18002213c86000100a31338b7c08001f020005814e30000787000721c0003059c63e040009027c18001204f83000282271c0009c59e21f020002413e0c001085e43000010998e9c5be0c001f070001a19f06787000322f90dc87,
    0x7c08001f020001414e340002843c4000290de080000e1a71af810003e04000b029c60000f0e000e43800010c0899c63e040006023c28000908785000602330a0009c59e21f020001c14e34000909cc280001043869c64e34001f070001220f0a7870002214f19c87,
    0x7c08001f020000c4be0c0002887c1800061bc860001009d0938b7c08001f020000c4be0c0002887c1800061bc860001009d0938b7c080008047850000208f0a000304e6140002059c4be09f020009c60000f180002823a0e7180007838000318787000021790dc87,
    0x3e04000f810000a0e7180003c3800390e000182ce31f020007c08000308f820001611f040004037c2400128d9c53e040002829c4800090af820003823e120009c5ce29f02000281be08000886f84800100718b7c14e24001f07000623a718787000063fe13c87,
    0x3e04000f810000a0e7180003c3800390e000182ce31f020007c08000306f82000060df040007047218000802342360df020003c1be080003027c20000a13e080000611f06f81000060df040004c2f218000d847c11e18001f070001c14f10787000263f90dc87,
    0x7c08001f020007c20001f08000842fc240004857c0be10000f810000c0a7120000c2be0c0008057c5800251398e7c08000604f830000c09f060004433e2c000e027c1be04000f840006017e120001428a0a716f840003215f100009463e0df080004036617c10f8b,
    0x7c08001f02000142be100002827c2000330bf0a0000209d0938a7c08001f020009c48000504f840007c2400020c0429e0a712f810003e0c000f83000182390e0000844e2cf0ef810003e0c001f09000020a712f847c18000b11f070001610f0ef83000382390ff09,
    0x1f020007c080027120001413e10001f090001008e0f3897c08001f020004014e2c0002827c2000100af8b000623f31cf810003e0c000f83000221f90c0003833e0df020007c18003e120001869e1a712000883f8180005075413e11f06000082e21f90df09,
    0x1f020007c080027120001413e10001f09000100e5153897c08001f020002c21e140004857c2000110f9850004e2e714f810001619f060000c3be0c001406e4380004043879c63e040001827c18003e120002022e09f073890001217e0e0000411e15f08f83000721b90ff09,
    0x3e04000f810000c0a7120001413e100010867c580002067867c13e04000f810001610f0a000242be10000887cc280001045889c53e040009027c18001204f83000202b90e000201ae08f0ef810001409f06000304e6140008029863e0f31c000d03f2140008047c13e0cf0e000a041e31f17985,
    0xf810003e040003093c28000606785000221f30a0009c5ce29f020007c08001f080007c2000390df09000080d104f847c08000f06f82000120cf0e000843f820000f833c3be04000f840000c2730a0009c49e15f08000e42be200000833011e15f08000485e21fe13985,
    0x3e04000f810000c09f060001813e0c0008867c58001c04f837c08001f02000182be10000788000782000108c3c43e040009027c18001204f830004417e14000905961a714f810000a09f08000882fc280002091433e09f08f830003e200006023c33e0cf10000482d827e15e08,
    0x3e04000f810003e0c000f830002c2790e000042380e712f810003e0400138a0001614f0e000f8500010087853c43e040003829c480005087880001427c100009849e21f020007c18003e140000c29612714f830003217e0e0009469e21f06000082b01b90ff0a,
    0x3e04000f810003e0c000f83000221f90c0003833e0df020007c080007053890000a10f10000843f8200013093c43e040009029c500016047880004417e140001010612714f810003e0c000905f8480003167867c1800290be060004c30f0cf830000e3b90df0a,
    0x7c08001f020000c23e0c0003847c18000a13e080004c24f10f810003e040001847c18000b08f83000501b90e0003424e31f020003011e140004843c2800110f9850004e2cf10f81000160cf0a000484e614000282681ce24f0a000242fc1c0000836c11e20f0a0000433c2730a78c,
    0x7c08001f020000c23e0c0005847c1800280dc870001a12718f810003e04001389000140df04000f848000d073897c0800090af820001215f040008c2f21c0008021c59e1df02000081be08001f090001e0df0538900070173180009061e18f0ef830001435f17f09,
    0xf810003e040009027c18001204f83000601be140001010612714f810003e040009027c18001204f83000182f90e000201ae08f0ef810001808f0a0002421e14000887cc2800010e6053c43e04000383cc70001215985000020a71b38b9c5000140dc850006639f067870007429f17985,
    0x1f020007c08000908f830003211f06000802f21c0006853c3be04000f810004e2c0005837c10001f160008c5ce25f020001414e240004857c1000230bc8700008149087877c08000306f820003e2c0000835c2663a716000602fc1c0002029c63e0f31c000105321fe12f8b,
    0x7c08001f020000849e140005073c2800110f985000020e7167857c08001f020001813e1000078800078200007063c43e040007837c10000604f840000c2790e0007c19e1df020001813e10000b09cc28002612f837c11e14000f880000a10f0e7880006828f19e08,
    0x3e04000f81000260e7120006819e1c001185e438001e067877c08001f02000741be100007037c2000210fe080003e0cf0ef810003e08000f820001427c10000381ce25f040007c1000110bf09000160e712f820000217e0e0006421e21f040000c29c27c11c87,
    0x204f0c0003423e040006847c08000204786000082390c0002821e0df027860001209f020002413e04000787000721c0001813c31e1c0009047c08001d04f84000182b30a0002419e15f08f810003a09f0800030566140004833c2be11f020007c3800060f38c0002017e1478c,
    0x50338b0001606718000080be100007827c2000301078c0004026716f817c20000304f810004e280002827c18003e140004011a1df0738a0001609f020005813e0c001086e43800040cb819c63e0c0009847c18003e140003c2be0e714000302be1c0005021c29e1df060000429c31f17f0a,
    0xe25f020002c0ce300001017c20000f04f84000101cf180002814e31f02f840000609f020009c5800090cf830003e2c00038a7c0ce2c0005827c08000504f83000321f90c0003c34e31f060003023e0c000f8b0001805f0738b0000a1fe0c0001013a12718f830002c27e14f8b,
    0x140ce2c0006847c08000202f840001e09f08000d04663c0001039c5be05f080002413e040004827c08000306787000321b30a000040be0cf0a7870002411f020009c60000f180009c69e1e718000501be10000a08cc2800120598f3c28003e18000103be1331f38c0006017e1478c,
    0xa067160000c13e040001827c08000504f83000321b90e000904ae0e7167870001209f020002413e040005829c6800190d985000200a716f819c68000a02f830001409f06000603721c0001043c3be05f060000c13e0c000f0a0001005f0738a000141fc0a0002411e1cf0af83000101cf1bf0a,
    0x140ce2c000c037c08002714000142be0c001f0a000402cd0ef839c50000a04f810001409f020002c13e10000985e4300004026867c23e080008027c08000b04f84000601f90c0008c4be0df020001813e0c001f0a0003005f0538a0005817e0c0000812e10f0c7870006425f17f0a,
    0xa847c08000304f810004e2c000d047c18001f160003c23e067160002413e0400138a000160a71a000f85000071138d9c50000302f830001209f060002431e340001013434e35f060002413e0c001f0a000080a71738a0007017e0c0000c11a1cf0af830006219f17f0a,
    0x3897c08001806f810004e2c0002877c18001f160001c53e067160002813e040005027c08000b04f840001823e140001808e26714f820002009f020003c3000390c000781be04f0c0004013e0c000f8b0000c0671538b0007c180001028c7be10f0c000042c823e15c86,
    0x2819c58000904f810004e280005829c68003e140001c44e367140002413e040004827c080003067870003219f16000100ce2e7187870000c09f020004419e1c0018863c600001023869c64e3400078500066140005887c09e14001e050001a20f0e7850006821f17985,
    0x50338b0001a0df02000641be040001833c3800300f9850000205f067853c38000a04f810001409f020002c13e10001a08e430001402f839c53e080008027c08000306f82000021f90c000081bc08f0cf81000060df04000304e614000802781be11f0200018378140005067c1ce31f04000043dc2b90d985,
    0x10338900016067180007c20001f080006037c24000201c47ce25f080000c13e040005827c08000504f830004617e120001012c05f067870001609f020005813e0c001086e43800020338a9c63e0c000f840006617e14000741ce29f08000302be1c0000823c2ce35f08000803321fe1478c,
    0x10338900016067180007c20001f08000c03fc24000201c47ce25f080000c13e040005827c0800050cf83000601be12000042be05f073890001609f020001413e0c000c87e430000f0d38c7c18001f08000c02fc240002822c1be05f08000902fc180002023c43e0df08000082f218f1bf09,
    0x2067120003433e04000f840003e10000c06f84800040388f9c4be100004827c08001906f81000120cf0e000c03e6140001863c3ce2400130a7c080027180003c6000331c7879c60001f08000e0466140003857c0be10001f0c0000e1a718f840000a3790e78c,
    0x3433e040006867c08001f080007c2000280de080000819f02f840001209f02000142be040009823c3800110bc870001008f0c7877c0800050af810002608f0e000442f21c0004023c31e1df020007c2000110be080002439f02f840003c30000f849c6000331e78c,
    0x2c0ce300001827c08000b04f810002c09f06000843721c0002065c0ce31f060002413e040008847c08000504f840006217c100004013c0671b38c0004e280005027c18003e14000741ce367140001413e10001f0a0001c0df0938a0005815f0e0000c11e14f10f840004e38f1bf0a,
    0x6847c08000304f810001609f020005813e0c001a08f850001604f819c53e0c0004827c08001208f810004e3000078c0001009108f819c60000a02f830001e1c001c870001619f067870000e0df08000cc2fc280004837c23e04000f87000340870f38c000321a71dc87,
    0x6847c08000304f810001609f020005813e0c000608e430000f0d3897c18000904f810002411f020007413e10000885e43800010938a3c3be040005017c18000a04f83000401790c0009454e25f06000342be0c00188ff848000604f837c23e04000f0c0001809f0738c0001637e1278c,
    0x5819c60000304f810001609f020001413e0c000c87e430000f0d38c7c18000904f810002211f020001413e10001885f04000020330a9c6ce300001817c18000904f83000601be140000809a1a71af830000a09f08000882fc280004036c11e21f02000502fc180001027824e30f0c0006036615f1678d,
    0x1a11f020000c13e040005827c08000504f83000163790c0009049e19f02f830001209f020004823e0400138c0001e3000138d3c3ce300001817c18000904f83000421790c0009c51e1df0600024166380011857c580010047849c5be04001f0c000141df0738c000321e71c78c,
    0x6847c08000904f810002211f020001413e10001c06f040000a06f827c0ce340004827c08001208f810004e3000078c0006638f0f38c0001404f0a0004419e1c000c87cc280004023879c54e34000c837c200014119850000408b10f813c28003e180000442e0df0938c0000c37c1078c,
    0x3423e040004827c08001208f810003a09f08000c057c240001035c11e19f08f810001209f020004823e04000e827c20003015f09000040d7047867c23e040008013c28000f0e000e43800100398e3c38000204785000182330a000181380df027850003e1c0003079c6000071c78c,
    0x6847c08000d06f810002411f020009c60000f18000cc71e1e7180002813e040001827c08000c06f82000142be120001008e2df08f820002009f02000281be08000885e43800040718a9c5be040003037c1000110bf09000020de0938b7c08003e180004023608f0f38c000043be1278c,
    0x629f02000341be040002857c080027180003c6000271a7879c60000a04f810003e10000f84000082390c0007c0be09f080004013e040001837c1000130bc86000040de047867c08001f080008c2f820000e837c0be10001f0c000140df0938c0001a37c1078c,
    0xc06712000641be04000c837c08000f0a000cc2800010628bcc79e140005027c08001f080007c2000390df090003a06712f840002009f020000c1be08000c86f850001f0738a7c08001f080002c6fc2400138d7c0be10001f050001620f0af84000421f31f985,
    0x609f020000c13e04000f830003e0c000487f848000402f829c5be0c0004827c08000f04f810002a10f0a000785000140538d9c500002033890000c10f0a000443661400020c985be04f0a0007c1800210df090001010b0d38d9c63e0c000187f82800301e7857c18000f17f0a,
    0x304f810004e280005017c18000304f830007c280001889c4ce280004827c08000a02f830000609f06000c433e2c0005023c3ce25f020001813e0400078500066140005887c09e140002827c1800210df090002011f06f819c48003e0a0000414831f06785000321be15985,
    0x4e2c00138a0000605f060002413e0c001f0a000080a71738a0001209f020000c0be0c0004827c18001f16000040ba1331d38b0000c09f020003c2800330a0002c43e04f0a0001c1e6380018869c70000c0938c7c0be0c001f050004e35f067850000219f17985,
    0x138a000320df02000341be04000785000661400120c7c09e140005027c08001004f81000060df04000f85000170538b9c50001004f81000060df04000c43be2c000802781be11f020001813e10000486f04000060d38d7c13e04001f050004e31f08785000321be15985,
    0x320df020009c58001a06f810003c0cf0a0007c5800050338a9c58000306f81000140df02000341be10000487cc2800040af037c23e04000f820003e08000f8b0002212716f820003e08000c06f848000b073897c1000050df050003c0df08f82000643f30af8b,
    0x3e100005827c08000b04f810003e10001985f850000b0f38a7c200027120002c13e04000f840007c240004023c2be05f080007c18001f06000f848000402f029c53e0c000f83000601be140001010e1df02f8300004179180001811a15f08f830000e33e15f09,
    0x3e100005827c08000b04f810003e10001985f850000b0f38a7c20000b04f810001609f020007c2000300bf090004a35f02f840003e0c000f830002217e12000382e639f060007c1800180df0a000121df02f830000c14f1c0003c33e11f06000043621e71df0a,
    0x120c7c08000c06f81000100df02000302be0c001985f85000241738a7c0be0c0001827c08000304f810001e10001985f04000060af817c20001004f81000280df04000e437c240009027c1be040002837c1000180de080001a1df06f810002417c100001c2be0df08000803721fe15e08,
    0x3e100013890001609f020007c20003e12000401160df02f840000815f020000c3be04000f84000701f30a0001c2be05f08000280be0c0001827c18003e12000040ae09f073890004e3000078c0004e29f0338c00072300001022c31e15f08000407d01cf19f09,
    0x7c20000b04f810001609f020007c20003215f090004a35f02f840000815f020000c3be04000f84000701f30a0001c2be05f080000c0be0c0005027c1800110f9850002005f04f83cc7000060538c0000631f160000411a22716f810000619f0a000302e639f080003053219f17985,
    0x2a0df02000641be040001877c08001406785000701f30a0001866639f027850000609f020000c13e040007840003827c100003033e05f080004013e040005037c1000090f985000181de04f837c0800010cf82000121bc100004011e22718f810001617c100000411e15f080000c5e217c11f09,
    0x1609f020002c13e04000f830003e0c000c863c600004043877c0be0c0008847c080027140001413e10001f0a000020490ef849c500002033890000a09f0800024378200000869c64e25f020007c18003e140002008e1e714f830000a15f180001031e15f08f830004e3b90ff0a,
    0x2c13e040005827c08001f060007c1800190cf8b000121df02f830002211f020009c50000504f840007c280011897c24e280004819c58000504f840004827c100000c23608f10f810003e0c001f0a0003406714f830004815f100003436439f060000828e3bc11f0a,
    0x806f810001a15f020009c50002718f830007c28000087281be067140007c20001004f810003e10000e8be430000906f817c20001004f810003e10001e080004a24f10f84000120df04000f850000102c837c14e28000f880001e19f04f84000603fe15e08,
    0xb04f810002211f02000280be0c0002827c2000090de080000209f073897c08001208f810001405f060009c60000f180009c4be067180002809e140007057c2000110f9850000408b10f813c28000b06785000221f30a0000411e067127850003e300000828873e127180000829637c1078c,
    0x100df020004823e040005017c180027180003c60002714f819c60000304f810004e24000b837c10003e120006014e2e7120004013e040005047c1000120af8b0000215e0938b7c08000206f820007c240007837c14e24000f8c0001621f0738c0001634f19f09,
    0x5827c08001108f810000605f060001413e10001409f850000806d823c43e040009047c08000302f830000c0a718000984be2c0008023c24e2df020002809e140007057c2000110f9850000408b10f813c2800070798e000221f30a000101be0671738a000061a70a0000c13e11f0738c0007429f17985,
    0x4837c08001208f810000605f060002c1ce30000e083c60000a0ad837c23e040001827c08002716000301be08000f8b0001405f0738b0002009f020002823e08000885f84800030b3897c23e040001837c10001f160000408e1731d38b0006619f18000402340e718f820001637e12f8b,
    0x12897c0800030ef810001404f0a0001439e14000887cc2800020730a7c09e14000f840002009f020007c20003c100003819e21f080004013e04000f840003c2cf18000741be05f080004819e14000b09cc28002612f837c11e14000f880001208f10f840004e38f19e08,
    0x2857c08000a06f81000340df02000601ce30000885f84800020718a9c5be04000f84000140df020007c2000230be080003a0df02f840003e08000f82000221bc100005c19e21f040007c1000110bf09000160e712f820000c15f18000681ce31f04000802be2cf19e08] = some [] := by
  decide +kernel

theorem c31_3 : mainCheck 31 4 1
    [0x7c08001f020007c18001f060004037c1c0003067c1be04000f810003a0a7120007414e24000f880001215f027880003c0b31c0007816638000f880000a08f10f810003e0c001485f0300023167867c1800290be06000462cf0cf830007217e0ef88,
    0x1c0e63c0001817c20000602f840001e09f080005037214000306944e63df080003c38000304f810000a09f06000f83800201c1023c33e04f0e0002c13e040002827c18003e0e0000408c18f10787000140cf0a000084f2140001019c4ce28f0a00030378140002867c24e2a71a000402d03b91bf07,
    0x9813c38000302f840000c05f080003c13e10000a07e428000210301944e63df080000c13e040001827c0800090cf83000201be0e0008071804f10f833c38000b04f810000a11f06000883f8180004023c41e18f0e0003c13e10000888e4280005113897c0be10000809f830002012082cc74e367160002033e2390b38b,
    0x381cc78000302f840000c05f080003c13e10000108e46800060d289cc7be100007870001209f020001454e30001f07000020cf0318c3c38001906f810001a0a71a000f83800130338d3c38000f0a000e4280003047837c21e14001e050004c25f08785000781b60fc85,
    0x1c0e63c0007870000609f020003c14e28001f070001604f0a7870000609f020000c13e040005843c3000110b98c0000205f08786cc78001f060007c18003e0e0006c11e1df060007c1800290b38a0000c1130598f7c18002213c8a0004e26714f830001216715f07,
    0x70398f0001e1c0006037c0800050af830007c1c0005813c29e1c0005027c08000a04f81000160a716000442ce2c000804342be0b31e0004013e040002827c18003e0e000201a409f02787000180a714000642ce280001053c14e29f0200048372280006049c4be0a71a0000847017e1ff07,
    0x13027870000609f020000c13e04000d829c6000090bf070000815f08f81cc78000304f810000609f020006424e2c000608f838000a08788cc79e1c000f830003e0c001e060001c08f0cf830003e0c000c859c58001e0398f7c18003e0c0004020e28f0cf830003016717e06,
    0x381cc78000304f810000609f020001413e0c000788f878000102f843c3663c0007870001209f020007811e14001f070004e2cf0a7870001405f060009c60003e0e0006c08e1e7180000c13e0c001805f878000104f817c1e63c001f0c0004625f0738c000481b319f07,
    0x2604f0e000601be04000c837c08001a08f83000201be0e0003429e21f067870001409f020002813e040008029c6800090bf070002010d0af82cc78001004f810001409f06000883f8180001063c43e09f020009c58002716000400cc2731f38b000782c0010893421e1a7160001033217c1d38b,
    0x1c0e63c000787000320df020004c19e14001f070004630f0a7870001409f020002813e040005829c58000b1138b000020e712f82cc78001004f81000140df04000f83800311d38c3c38000906f82000422b90a000501663cf0af810000817c160004021a16716f820005017e1ff07,
    0x1817c20000f0e0002c13e040007827c20003e0e0008c79e20f0e0000c13e040005827c080009047860001227c0c000042aa09f08f810003e0c000f830007c1c0001025009e1df060007c18000e11e0e0001e05f08f830003017e0c000082aa09f08f830004e2b91bf07,
    0x1817c20000f0e000301be040001847c18003e0e0008c79e20f0e0002813e040001827c0800271a000e4680015033899c68001004f810000a09f06000f8380008069027c09e1c000b037c1000100a7890001010f06f827c08001f1a0008c4be0a71a0000846214f13f07,
    0x302f840000609f020002c13e040002847c1800220fe0600012065127863c38000904f810000611f020009c6800391a000984be0671a0000c0be0c0004827c1800220fe060000c0850c7877c18000a04f830000a2390a0002821e15f06f810003e340002025419e1671a000042d81be0fc8d,
    0x1e1c000c847c08000a02f830000a11f06000f838001002b033c41e1c0005027c08001004f810000a09f06000f8380008069027c09e1c0008027c0800271a000e468000108d027c0ce340001037c1000190b38a0001008f1138a7c18001f1a0008c61e1a71a000204701b91bf07,
    0xc037c08000f08f810001405f060001423e0c000f070002038f0e0002813e040008027c08000504f83000381b91a0001421619f04f810002009f020000c23e08001a06cc60000116f847c13e040001037c1000190be0e0003405e06f82cc7000280df0c000462731cf83000601b90bf07,
    0x1827c08000304f810003e0c000f8300078180007023c33e0c0004827c08000502788000180a71a000242fc1c0007873c43e040007827c0800130538d0002217e0e0004408e1271a7870003e0c0010057c400004041813c43e0c001f060002e1271af830004c2fe0fe06,
    0x601be04000c847c08000302f830002c11f06000883f81800020a3421e1df060002813e040008027c08000a04f83000441fc0c0002031e0df04f810002009f020009c6800391a000283be0671a0000c1be080004097c400002027059c5be0c000f8d000463271738d000501a717c8d,
    0x341be040007870001604f0a0001c19e14001f070001604f0a7870001409f020004013e0400138d000723400030a7c0ce340008027c08000a06f820007c1c00188e9c61e1c0008837c10000911c850000a15f02f823c40001f1a000401c431f0538d000122390bf07,
    0x6073c2800331e0007c20001f08000f878000210185cc7be100001827c08000b04f81000080a716000a0372140004829c59e15f020002c13e0400028a7c18003e1e000040960e71798f0003e100005077c40002518f837c2000060df050004e36712f840005216717f0f,
    0x180be100001827c08000b04f810000810f0a000103f214000107cc74e28f0a0000c13e040005827c08000f04f840006017e1e000304060731ef840003e0c000f83000042be0e0006c11e1df060007c18000b11f070003804f0ef83000181be0a0005821e15f06000802f01be1ff07,
    0x602f840000609f020002c13e040007827c2000300bf0f000182030398f7c20000304f810001609f020003c13e10000888e428000a107877c0be10000f830003e0c0006069c5800080530b3c33e0c000f83000441fc0c0000413605f08f83000181be0a0003c33e11f06000045b818f13c85,
    0x602f840000609f020002c13e040007827c20000313f0f0000405b0798f7c20000904f810000611f020003c2800390a0000809620f0e7850001405f060000c13e0c000606f838000104f817c1e63c0001827c1800140df070000808d0ef847c08003e0a0007c23e0cf0a0004034c2f319c85,
    0x180be100001827c08000b04f810001e09f080004c44e2c0002069c4be05f080002413e040001847c08000f0a000e4280002025883c39e140001817c18000904f83000501be0e0004c73e0cf0e0002813e0c001406f838001004f817c19e1c001f050000e35f067850007235f11c85,
    0x381cc78001906f81000320df020003c2800390a000080e438f0e7850001409f020007c20001f080005033e20000181cc7be100008027c08000306f820002819f100000833209f06f810003e100007077c40000b0ef817c20003e0a0002011e18f0af840006c1cf13c85,
    0x198f000320df02000241be040006047c18003e1e0000823e0df0398f0001409f020000c13e040008047c10003e1e0003423e0b31e0004013e0400138b0004e2c000d833c2ce2c0006037c10000c0cf880002010f0cf837c08001f160000410e19f0738b000541df1138b,
    0xc13e040001827c08001f060007c18000617f070003608f0ef830001209f020000c09e1c00138a0004e28000e043c2ce280002813c400006087850003015f100002031e04f0a7880003e0c000508f83800251a7887c18003e140000411a10f0af830001217e0f38a,
    0x60af810001211f020007c18001f060000857c1c0004047c09e1df060002813e040008027c08000c0538a0001217e0e0000411e1e714f810002009f020003014e240002899c580010087887c13e04000f830005818f120000814c31f02f830000a1bc120002028a1a714f830000e2cf1338a,
    0x1827c08000304f810003e0c000f83000181a7160002014c2cf0cf830001209f020001409e200003043c2800180af88000021cf027853c40000f04f810000216714000d03f214000802342be0731e0007c1800220fe060004c30f0cf83000141be0a0001464e29f06000403623790af88,
    0x908f810001211f020007c18001f06000642fc3c0008014879e19f060002813e040008027c08000c053890003014f120004021e21f04f810002009f020009c58002716000343e63e7160007c1800220fe060000208b0ef817c18001f160006c19e1a7160001035237e1f38b,
    0x1827c08000904f810001405f060000c13e0c0006067c4000100738a7c09e200004827c08000a02f830000609f060003037c1c0000827c0be0f31e0000c09e1c00078500072140003083c39e140002827c1800140df07000180df04f813c40003e0a0001c5ce28f0a0002038e27319c85,
    0xc06f810000611f02000280be0c0003047c1800090bf070000411f02f83cc78000a04f810002009f020003014e240002899c58000808f837c13e040008027c08000908f820002c1f90a000501663cf0af81000040df04000d036630000a827c09e1df060003437c140004059c63e0df040005034e28f13c85,
    0x1906f810000611f020000c0be0c000c847c1800140dc850002639f067870001409f020004013e0400138b0004e2c000801984e63e7160004013e040004847c1000160fc85000280b31e7857c08000306f82000181be0e0000823605f0798e0003e2c000082986e63a7160008053c1f90b38b,
    0x641be040001097c08001a06f810003c0cf0a000583f214000803cc79e15f020000c1be040005037c08000d06f840002215f100001023c0cf0af810003e08000f820002819f10000302663df040007c10000c0df070003210f10f820000a1be0a000781be11f040002030e2fe0fc85,
    0x3e100005827c08000b04f810003e10000608f8380002047059c63e100005827c08000b04f810003e10000c857c4000261338c7c20001f060007c1800240df070001608f0ef830003e0c000308f83800010ef817c1800060a78e0001e19f08f830004e29f11f07,
    0x3e100005827c08000b04f810003e10001a06f878002518f837c20000c0af810001e20000f840003e20000e813c29e200001817c18000a04f83000681f90a0001859e15f06f81000422df060007c4000311cf813c4000060cf850004a31f06f840004e2b90af88,
    0x1609f020002c13e040006887c08000f04f840001623e0e0001049e14f0ef840001609f020000409e1c0007827c20001211f07000141df0398e7c2000030cf810002408f0c0001c478180002827c21e19f020003c1800180df070000604b0ef83000261670c0004013e11f06000202f818f13f07,
    0x1811f020002423e04000f830003e0c000588f838001c027877c18000304f810002009f020004023e08000485f83800071738d7c08001004f810004e240007890001605f053890003e0c001206f83800020530c7c0be0c000f890000e2e712f83000701791a789,
    0x1609f020002c13e04000f830003e0c001c8d9c50000f02f847c18000308f810001e1c0003057c20003e0e0008861e14f0e0003c13e04000e827c20001511c850000c19f04f847c08001f06000f8380008027877c18000f1c000c473e11f060001035217c1df07,
    0x1609f020002c13e04000f830003e0c001107f030000104d817c23e0c0001847c080005027880000a09f08000842be2000138c7c24e240007827c08000504f84000681f90a0000421a14f10f810003e0c001107f0300023167867c1800020cf85000320a71af830001e25f11c85,
    0x1609f020000c23e040001817c18000a04f830000e29f100000c31e21f06f810000611f020000c0be0c0005027c1800280df070002009f02f833c380003027870001e14001c850000610f0e7850000e0f31c000a037c1c00198e7c19e1c000f850004a2a71a7850007035f11c85,
    0xb04f810001609f020007c18001f06000044f8180005819c63e0c0007880001e09f020001413e10000f880004a2a7127880001e09f020001413e10000f880006239f027880003e0c001485f0300023167867c180024139860001e12718f830007237c0cf88,
    0x241be040007880000605f060008463e10000f880006239f027880000609f020004013e040006037c1000340d38b0002010f0cf837c08001004f810000611f040007c40000f02f823c40000306f82000581a7160000410e36716f830000e17c160000c33611f06f820002633e1ef88,
    0x198f7c080001027870001611f020003c1800180df070000604b0ef830000604f0e0001409e20000c849c5000190bf070000608f0ef813c40000f04f81000200a714000a02fc1c00198e9c51e1c0009043c3000290be06000020661a7883c3000130be060001812714f830005236715f07,
    0x1f060000c09e1c0002813c40001f06000642fc1c00118a3c43e0c0008027c08001004f810003e0c0016063c4800020530c7c0be0c0008027c0800070af820001017e0e0000809e1e7147880001611f040004029e240001013411e22712000802f2240001057823e09f060004031e22714789,
    0x1f060003c38000c0338c0003e0c001f070000c14f0ef830002009f020004013e04000f830005818f120002031c09f02f830002009f020002423e08001f07000203de04f813c38000308f8200070173180002443e09f08f8100044179120006014e25f060000c46214f13f07,
    0x7c18000f0e0003423e04000f830007c1c0004013c3be0c0008027c08001004f810003e0c0012069c5800040518a7c0be0c0008027c08000908f820007c1c0000829463e04f0e0000c23e080008859c58000910f827c23e04000f8e000121731cf830001216717f07,
    0xf0e000141be0400030b7c08000c0af830007c1c0007817c19e1c0002837c08000508f810002811f06000f838001308f833c38001f040007c1000140cf880000e36714f820003e08001c857c400019087887c1000320af8e0000e2f31cf820003217c1df07,
    0xa033890001611f020002c23e0400078300078180005867c180005027880000a04f100000414e240008053c480001087823c44e240007827c0800271b38a0004015f10000905ce35f027880004e36714000802be2000120b9c6be04f10000f830002718f830002023319e06,
    0x1611f020002c23e04000181cc70000f06000f030000b0cf830000a04f100003c13e040005849c4800200af88000021e712f813c40000f04f810001612712000802be200000879c4be04f100004414e2c0008859c580010043813c46638001f06000100a716f830000623c1de06,
    0x1f060003c13e040007827c08001f06000883f81800118b3c33e0c0007827c08000f04f810003e0c001107f0300023167867c18000f100004011e14000f880000804f0a788000200a7140007c4000251af813c4000140dc850001418f0af83000441f90af88,
    0x3e0c0002813c40000f04f810003e0c000a08f0300023167867c18000c0338c0001604f0e0007c1800100fe060003810f0ef830001604f0a0001c49e14000485f8380008047813c41e1400038bcc7000220fc850000604d107853c3800140dc85000041a718f830007237e0fe06,
    0xf830000a04f10000243be04000f830005217c0c0009861e19f060004013e040008027c08001f06000883f8180000822c3be05f060004013e040005847c1000100a7890000404d047889c48000b08f820004c1df10000300e63cf1138b0002017e120006823e09f06000c03f01b91b38b,
    0x7c18000b0af81000121df020007c18000315f07000442c70b3897c18001004f810002009f020007c18003c0c0007c0be0c0007880001611f040007c40000b0ef813c40000b08f820003e200007057c09e20001f060001c11f04f830000631f11e06,
    0x5017c18000a02f830001604f0a0002c19e14000485f8380010067813c41e140008027c08001004f81000040df040008031e240001013411e227120004013e040001037c1000340d98c0002a09f027877c1800050b38d0001c1f90a000142be05f04788000601b90a0001c69e167120008033e2390bc8d,
    0x1817c18000302f830001604f0a0001c1e638000a06e42800331cf833c38001004f810002009f020000c1be080006067c4000010438d9c5be0c0008027c08000306f82000181be0e0000823605f0798e0000a1671a000383f2140002857c0be08f10000e02fc2c000c029c49e167160002033216717f07,
    0xb02785000340df02000681be040002859c68000e0fc85000463b31e7857c08000f10000281be040006837c20001f100001421e1cf100007c10001f040007c40000706f823c40001f040003037c1c0008847819e1df040001437c140010099c69e15f04000803721791af88] = some [] := by
  decide +kernel

theorem c31_4 : mainCheck 31 5 1
    [0x50b38d0001e0b31e0007c20001f080004837814000e823c33e100009017c18001202f83000140cf0a00030378140002813c34e2a71a000180be0c0004817c18000310f870001008f027877c18001f080005033e1c0000822c34e35f08000c047c140000813419e15f08000303122be19e05,
    0x142ce34000782cc78001f080007c20000a0fe05000042080e7813c2be100004867c1800050cf83000080a716000243fc18000681cc74e36716000600be0c0003887c1800050ff060000809f0338c7c18001f080009047c180000813c43e0df080000c47c140000827c0ce25f080001029e3be19f06,
    0x71338d0001e0b31e0007c20001f080003033e34000e823c33e100003813c380014027870001e14001e050002005f067873c28002718000240e63c001f0c0000c0cf1198f9c60001f08000f86000070d38c7c20003e0a0000409a0cf0af840001029f0fe05,
    0x1c0be100009017c18001202f830002a05f060002833e1c0004027c0be0cf0e0002c11e2000138d0001e14001e050002010e043859c68001302f830004e28001c8a0001e1df0738a0001605f060007c68001d04f849c68003e0a0009c53e0cf0a0001033237915e05,
    0x142ce340009017c18001202f83000140cf0a000403f8140009032c3ce2a71a0009063e08000f840003e10000306f028001c047867c20000b047870000605f06000b0372280005019c51e18f0e0007c2000140ff060002e0a71af84000042be0a0002843e09f080009043e37e0de05,
    0x702f840001219f060001423e0c0007827c2000090ff06000141f31cf839c5800150338a0004e3400078500078140008043810e1671a000300be0c0009017c1800090ff060001004f0e7867c18001202f830003e340006867c1ce34001f050003c05f08785000682fc0af8d,
    0x2859c6800050ef830004025f06000081ce2c000405f058000d0398e9c6ce2c0003877c10001f080007c20000611e05000042070af827c20000f0c000140be0c001f06000643a7167860003e10001f060001205f087860000423e0a0004c13e0df08000402cc23c17f06,
    0x702f840002a067140009c68001302f840003e34000082581ce2a71a0001c09e1c000a013c38001206f840003c19f0e0007013e0cf0ef840000c04f0e000640ce28000507e450000e10b839c51e1c0001817c20001f1a0006409e1a71a0007828000b107843c28000f1be05,
    0x1c4ce340003813c380014027870001e14001e050002005f067873c28001106f820003e10000f840002027e0c0007011e19f080000c1be080001837c1000030ff060000205f0738c7c10001f08000083fc180005867c13e10001f050001620f0af840003c37e0de05,
    0x4817c2000090a7870001205f08000240e63c0006057c38000c02f02cc7be100007013c300027180000c0be10001f0c0003a1331f38c0003e0c000f830001815f0e0009c4ce29f060007c18003e180000412406718f830005c17e140004413e05f06000403b41a71ff0c,
    0x4817c20001202f830000c05f06000240be0c0006057c3800030a7813c3be0c0008819c58001008f820002011f04000602be340002813c2be1331e000300be0c0001019c5000240af870000206712f829c68000502f82000501be180002032809f0338c7c1800280bf0a00008109027857c1663c000107702fc1b914f8d,
    0x1205f080009c54e2400138c0000605f08000f860001d0998f9c6000150338b0002805f080000c0be10000587f058001a04685cc7be10000f830003e0c001f060001009d027867c18001f06000f83000020338c7c1800280af8b0004a2a716f830001e1e71ff06,
    0x1205f08000480be0c0003017c18000902f830004423e0c0000421e1a712f830000e04f0e0003c0be100000817c2000190fe050001815e047877c20001302f830001605f0600018378140001013c39e15f060003c43e0c000f0c0001809f0738c0001817e1e0000c2ce2df0798f000201671ff0c,
    0x4817c2000090cf830003005f060003023e0c000287f830000508f819c63e0c0009819c68001008f820002011f04000602be340002813c2be1331e000180be0c00138b000782c0006867c0ce2c0002817c10000611f060001e1a718f830003e2c0000827c0be0e716000402cc23e0de0b,
    0x902f840000e04f0e0009c60000102f840007c300000817c2663e718000440ce2c0006037c10001806f820000c19f1a000500be0df0998f000140df04000241be080008057c3800040c6859c5be080002817c10003e18000080b608f0f38c0004623e0a000600be1331ef82000181bc17f0c,
    0x2810f0e0003809e18000f830003e0c0011067c380019033897c1800010338d0001a08f0e0009c500039140004c74e367140002409e180001813c2800140de050001e20f0d38d0003e0c000587f8300001027049c4be0c001f0a000603cf0af830004815f0fc8a,
    0x1214f0e000380ce30000f830003e0c0006057c3800271338a7c18000b04f840001a05f080002814e28000287e450000304e049c51e1c0007860001205f08000f830000f10f843c30001f06000f83000070ef843c30000a0bf0a0004e26714f830003815f0ff06,
    0x9017c180006027850002605f060009c500039140003c3be0e714000440ce2c0006017c1800050338b0004c19f0e000500be08f0ef830004e340001887c10001f1a0002c43e0a71a0003c0be08000f8d0004630f0d38d0007c280001011413e0e7140000838815f1bc8a,
    0x1202f830002206716000300be0c0001019c5000240af870001415f0338b9c6800050af840001a05f080000c0be0c001606e450001006b843c31e1c000f820003e08001205f83000040938b9c6be08000f82000381fe0c0003009e1df04000302fc28000101141be11f04000202f419f1bc8a,
    0x7019c6000150338b0003e0c000f830007c1800190f3c33e0c0000819c6800050338d0000604f0a000343f8140000811c44e2a71a000340ce340001019c5000200bc8a0000604f0a7879c50001f06000f830001b0338d7c18000111f050003c06714f830005817e19f06,
    0xe0338c0002a067160007c18001f06000b02f82c0004013c3ce31f060002c13e100005029c60000902f840001817e18000304663e718f840003a05f04000240be10000388f05800090338bcc7be10000f830003c180007833c3000300af8b0001609f02f83000301f313f06,
    0x2405f06000040ce340009817c18000b02f830000c23e0c0000409a1a71af830000e04f0e0009c60000b02f830007c300011897c1ce300003013c38000f0a000f028000d107873c28000a02f830007c30000e833c34e30001f050000a227147850004427e19e05,
    0x9017c180007027870004e300005817c18003e180008c4be0e7180002c13e100007860000605f06000f830000f10f843c30000308f820001211f04000143f8140001013c39e15f040003c0be08001f060004e24f0e7860006223e0a0000423c05f04f830000a23c0bf06,
    0x6823e0c0003013c28000c02f830002405f06000e02fc180004843439e15f060003c23e080003017c18002716000f058000d0cf819c5800271a0000c43e08000f8d0001621f0538d0001e05f040007c680001047817c1ce34000f8b0002c05f0538b000161fc16f8d,
    0x50ef83000260671a000180be0c00138b000782c00138a7c0ce2c0002857c20000f0c000140be0c001f06000020631ef843c30001f040007c1000180af8d000023cf0f38d7c10001f04000f830000418f843c30001f16000740ce2df040000439c3bc17f06,
    0x2a067140001c09e1c0003013c38000f0a000f028000d107873c2800110338b0004e340004837c10001f1a0002c43e0a71a000281be080004837c1000260cf870001804f0f38b7c10000602f820003e340005887c14e34001f050001e067167850004e21f0fe05,
    0x1c09e1c0008819c5800050f38d0002e04f0a000402be1c00008c3c39e167160000c1be100005813c30000302f840000c1bc0a000500c63cf0cf840003e08000f820000a23e0c000041ce2e71af820003e08000107f83000110338c7c10001217f050003c0df08f820004621f1bf06,
    0x1f080004811e1c0009019c60001f08000302be1c0000823c2ce35f080002409e180006813c30001f08000902fc1800128d7c0be10000f830003e0c000c05f83000020ae813c33e0c000f830000a1fe0c0007c0ce31f060001829e38000102282be11f06000403f815f1bf06,
    0xf840002405f06000180be0c000f840001815f0e0002029205f06f840004e340002867c10001f080007c6800031338d7c20000c02f830000a05f040007c68000f02f829c68000502f82000501be18000905be06718f830006821f120006c0be0df08000202f81b312f8d,
    0x1f080001433e0c000c017c18001f08000505fc1800130b7c1be1000138d0001208f100007c20001f1a0008469e15f08000300be0c0009017c18001f1a0001012a0cf0b38d0001221f060008447c18000101cc74e30f0c0001043e14000105c87be0df08000045682fe0cf8d,
    0xc05f06000140be100009817c18000902f840005815f0e000201be04f10f840002011f04000300be0c0002817c1000280df0c000482df0338c7c1800271a000140be08000f8d0000804f0af829c68000f02f820003e340001029859e1a71a0001c2f2280009017c19e21f040004031a3bc0af8d,
    0x602f830004e300007870000605f080007c380015063879c60001008f820001805f06000140be08000a067c68000514f817c13e0c0003857c10000502f820007c30000d847c14e300007817c10001f0e0007c1ce34f0e0001c2f238000801cc7be11f040001028625f0ff0c,
    0x9c60001402f840003e0c000f830007c180001019c63e0c0002817c2000050338d0000a09f08000f8600010033897c24e300006819c68000504f8400038167100004409e2331ef840003e0c001f06000360671af830004015f10000080e639f08f830004817e19f06,
    0xc017c18000502f840001805f060002443e10000a05f830000802f049c61e180008047c10000602f830000a05f040000c4fc180007869c63e0c00138d0000a05f040007c680004027857c14e340007817c10001f1a000140be0a71738d0000a15f100005c21e21f04000802b22be0cf8d,
    0x502f840004e300003013c38000502f840007c300000815c1be12718000301be0800138d0000a05f040007c68001306f829c68000a06f820000a05f04000f860000202d823c3ce300003017c10001f1a000100ca29f0538d000182270a000201be04f10f840001c31f0ef8d] = some [] := by
  decide +kernel

theorem c31_5 : mainCheck 31 6 1
    [0x50338a0002206714000341e638000683cc70001e0a000080bc0cf0a000440ce28000f840003e100002867c58001a06f827c20000306f82000060df040002c37c3c0000818c63e0b31e0007c200006187860000205f067887c200006187860000205f067887c20003e1ff05,
    0x140ce2c0008019c58001f060007c1800020cf8b0000205e047867c18000f0a0002c11e200005823c40003e0a0002014e367140002c0be100005817c20003e0a0000444e24f0a0007c1800240fe090000806718f827c1800240fe090000806718f827c18003c0bf0a,
    0x100338b0004e280005817c18000b02f830007c280004839c5ce28000481cc78000b02f830001605f060001833e2c0006013c23e0f31e0000c0be100001817c20001e0a0001c59e140005017c1800070d38c0000a21f0338c7c1800070d38c0000a21f0338c7c18003a15f05,
    0x3c280027160001c4be040003897c08003e0a0000c0ce2cf0a000440ce280001817c20000302f840007c14000204cc79e14000f820003e08000f8b0002a0e716f820003e080006093c30001e06f847c10000c127860003c0df08f820001e19f17f05,
    0x5033890001a0f31c000341e6380002819c48001e0a0000418e34f0a000301be080006037c10000f0800030378240007887c20000306f820000a05f040001861e180002013c3ce2df04000140be0800030c3c300004027879c5be080018077c480002033897c2000331bf05,
    0x3e100001073c2800090398f0003e10000107f82800020238a3c2be100004823c2800050398f0003e10000305f04800010ac819c4be10000f830003e0c000606f8280001046813c2be0c000f830000e1be140004413e05f060001c372300001026c0be11f060000435c3e719e09,
    0x7c2000020e785000120731e0007c2000020ff0500004047147857c2000040538b0002a067160007c2000060df050004e36712f840003e0c000f830000c1be0a0000c2e639f060007c18000a0df0a000263a714f830000418f1c0003c33e11f06000043783fe15f05,
    0x1e04f0a0002819e140004817c18000902f83000041fe0a000905be067147850001215f040001843e0800078400014173100003c43e100001817c18000502f820000c1fe0a0002814e2e7147850000a05f040000c3662000100e105ba04f10f830004c1bc100004c0be0df08000487c637e15988,
    0x7c200015033890001205f060007c2000090de09000080d9033897c20000f0a000240e63c000f840007c1400080e0411620f0af840001605f060002c0be0c001f050000e05f067850004e3000138c000223df0738c00072300000819c6be0df080004059e1bc13f05,
    0x1f080001014e2c0003887c18001f080001433e2c00138d9c4be10000785000120731e0007c20003e0a0000414224f0af840002405f06000480be0c001f050001c1df067850000a067180001433e2c0002039c6663e7160000c37230000102341e639f08000043a222719f05,
    0x120f31e0003c2800090398f0002a06718000f82800010728a1c0ce2cf0a000301be080002837c10000f080002c366200007887c20000306f820000a05f04000f82800090cf823c28000502f820000a1b3100001059c22718f820000e1bc100000c1be05f080000439e1b311f05,
    0x604f840001e09f080007c18001f06000903f824000082740ce25f060003c28002714000140be10001f050004c34f107850001608f10000280be10001f0500038067127850003e0c001f0a0004e2e714f830004219f120000409e1df04f830001c2fe15f05,
    0x839e140002093c28001f060007c1800020ff050004a30f0af830003e100005029c50001f08000183fc140005087c13e10000e817c10001f080003829e18000a023c33e10000f830000c1cf0c000100be0a714f83000482270c0003813e11f060001437c17e15e09,
    0x160338a0001e140005817c18000b02f830007c14000c839c61e14000f840000605f060007c2000090df0a0001421f04f840000c19f040007c20003e0a0002c41e15f080003c0be08000286e470002714f827c1800220dc87000463731cf840004e1e719f05,
    0x7827c20001302f840001605f060002c0be0c000586f048000f0538a7c2000311cf840001605f060002c0be0c000387f04800030d3899c63e0c000c819c50000302f840003c140005883c21e140005017c18000b0df0a0000c1df0338a7c1800210cf890004e35f09389000101bc13f05,
    0x2a067120003c28000b02f830001605f06000f828000702f833c28001f080000c0be0c000f840004620f0c0005011e19f080002443e08000f840007c140005883c2be100007817c1000020e7860000421e02f827c1800200f3860001619f04f840004e1fc13f05,
    0x1e09f080004c0be100009017c18001202f83000061be14000040a20a31338a7c20000512f840002405f06000480be0c0004867c580010027827c1e638000c819c50000302f840003c140005883c21e14000481cc7000030df0a0000c2cf0ef839c5000030df0d0003004f0cf83cc70003615f05,
    0x20738b0001e140009017c18001202f830007c140007077c19e14000f840000a05f060007c200003107860002609f06f840001221f040007c20003e0a0002c41e15f080003c0be080001073c30001b02f827c1800080f386000120df04f840004e1e719f05,
    0x580ce28000683cc7000190338a000160671a00078280013067073c28001f080000c1be08000f8400028273100006c14e35f080000c1be08000f840000c30f0c0007c14e25f080000c11e20000486cc400018027867c11e20000386f0400005113897c2000331bf05,
    0x1902f830003205f060003009e1c0008813c38001e0a000401bc04f0a0007c20000306f820003e1000088d3c30000102f833c43e100001837c10001f080004469e180000817c19e21f080002409e1c0001079c60000d0538ccc7000030dc8c000100d30398e7c20003c1ff05,
    0x3c28001103389000260e7160004c1ce24001f050002e067167850003e100005037c08001f08000f828000b107857c20001f040007c10000b0de090004e2df040007c1000030ef8b000080470e7867c1000060cf890000632712f82000183df17f05,
    0x3c2800211398f000140df02000281be04001f05000200e3165873c2800211398f000140df02000281be04001f05000200e3165873c28001f040007c100003107860001e09f080007c1000020e7860002c0731ef82000101e70c0000813e05f080000830e1fe15f05,
    0x481cc78000302f840003e0c000f83000401e7180004413e05f060000c0be1000138a0001205f08000f8500016087859c500003027850000a09f08000282e6200001019c61e21f080007c18003e140000809c1cf0af830002219f180002011a21f08f830006c17311f0a,
    0x240e63c0001817c20001f060007c18002e0bf0a000041070ef817c18001008f820000406714000140be08001405f85000050e7857c1663c0001819c48000502f82000061bc12000080ce31f0538b0003e0c000286f0480002022869c53e0c0008867c6000080c8022c0be11f060001039e1bc13f0a,
    0x481cc78000302f840003e0c000f830005017e140006c24e29f060004023e080001019c50000502f820005017e140001439e15f0598f0004e2c0002817c10001f160004012e0731f38b0003e0c000f8b0001609b0738b0000a2791c0000411e0731cf830006c17e1ef8b,
    0x902f830002206716000080ce280005017c1800280bf0a0000a30f0b38acc78001f080000c0be0c000f84000061b3100006c0be0df080007c10001f04000482e6200011897c23e08000f820001817e14000945ce29f040004c33e200004011c1be11f04000082e635f17f0a,
    0x1205f060000c0be100005817c18000504f84000141b3100008c6ce29f08000040be100005817c180027180009c60001308f839c60000f0a000140be10001f050000810f107850001405f06000f82800071738a3c28001f18000200c439f0938c0003c2a719f05,
    0x240be0c0000817c20000b02f830004e3000138c0002611f0738c0002011f040000c0ce240002817c1000030de09000040731ef829c5800030af820000a05f040008c47c14000c017c2663df040003c0be08000686f8280002027857c1be08000f8c0001621f0738c0004239f1738c,
    0xc08f830000205f08000480be0c0002819c6000060ff05000200530798f7c20001008f820004e2c0002817c10001f160000413e05f0738b0000615f04000140be08001188f82800040918ccc7be080007817c10001f160000414c3731d38b0006619f18000100b40e718f820005c3e718f8b,
    0x4813c2800110338b0002e04f0a000601ce3000190af8280010063859c6663c000f840000604f0a0007c2000120b9880001814f10f840003e08000f8200060273100008c4be11f040007c1000050df050000804f0c7857c1000330cf8c000340e718f82000483df17f05,
    0xa027870002a06716000540ce2c0007830000a1a70e0009c4be0c0005813c28000b027850001808f0e00078500010087879c500003027850001419f080000c47c140000817c14e30f0a0002833e10000188f828000102f829c61e14001a067c3800010f98e7c18000f17f0a,
    0x540ce2c000a819c58000a033890001e0c000086f048002712f830004e280001813c28000e10f840007c280007853c3ce280001813c28000e10f840007c280007853c3ce280004813c30000c0a7860002009f027859c4800100fe060000404f10f83000061fe0bf0a,
    0x340e63c0004819c5800100538b0001e0c0002867c5800331cf830004e280001813c28000e10f840007c280007853c3ce280004819c5800120598e0007c2800120b3c3ce280009043c30000a0df050002804e0c7859c58002411e060001620f04f83000341791df0a,
    0x7c18000d0398f0001605f080007c1800240fe09000643a716f830001a0731e0002c0be10000f83000481fc12000c874e2df060003c28000a027880007c1400138d9c500008047880007c140001813c41e140016069c40000e1138d7c18003c0bf0a,
    0x7c180027140002c0be10000f830007c2800138b9c53e0c0006813c38000f0338c0003e0c0003069c3800061338c7c18000f0a0000c09e1c001f050001604f0e7850001e06718000f82800030cf82cc79e140004897c38001d0538c7c18002719f05,
    0xf830004e280001813c28001f06000f85000301e7857c1800050338b00006067120007c1800050de090003c08f0ef830000621f040003c0be08001f0a0002011d0538b9c50000f02f820000623e0a0004408e2df05389000381b912000080bc11f04f830000e1fc13f0a,
    0x3e0c00138a0000604f0a0007c18003e14000c079e15f06000740be080004817c20001f060001839e180009027c0be0c000a047c10000f02f820007c2800018e7c24e280007817c10000c0a7860000404f0c7857c20002111e060000e21f02f83000362fe0bf0a,
    0x1f06000080ce280001819c48001f06000185782400098f9c53e0c0005849c50000902f840003e0c000f053c3000180338c9c53e0c000f820003e08000605f85000080330a7c23e08000f820005814f0c000042cc32716f820000623c0c0007013e11f060002037c17c12f8b,
    0x5817c1800020338a0002e04f0a0002c3be0c000107f8280004027079c5ce280001817c18000302f840000a05f060001437c14000104cc74e29f060007c10001f04000c04fc28000101141be11f040007c1000050df050001621f08f820001819f0e0002846639f040000433c2e70ff05,
    0x7c1800190338a00032067140007c180022107860002406712f830001a0731e000340e63c000f830004e300005019463e0c000785000320671a000f82800051138a3c2800190338d0007c140002889c51e14001f0c000120a718f830000222719f05,
    0x1f06000640ce280001019c50001f060004841e18000f019c53e0c0007819c60000a0398e0003e0c0001073c30001a0998f7c18000f0a0003c0ce30001f050000a22714785000120731c000f82800311d38b3c28003011f06000041a718f830001c19f17f05,
    0x1605f060002c0be0c00138a0001008f10000f85000040738d9c50000b02f830000605f08000280be0c0003869c6000090398f9c63e0c0001817c20000a02f830000e1a718000240e63e718f830001404f100007828000404f813c2800100c78d0002004712f839c68003a15f05,
    0x2c0be0c0005817c1800190338a0001405f060002c37c280004019c6ce29f060002c0be0c000c819c50000a02f83000161be14000200ce36714f830001804f0e0009c600027180008c5be0e7180004409e1c000f050006638f0a000f86000040ef839c60002319f05,
    0x1605f060002c0be0c0007850001405f06000f82800051138a3c280003033890000621f040003c0be08000086f048001b0338a9c48000908f820001e05f040001833e2c0002019c63e0df040002c44e34001f050001e06716785000481be120002031e0df053890000c2bc13f05,
    0x5817c18000b02f830001e140005017c18003e0a0001c5ce28f0a0000c0be0c000a047c10000f02f820004220f0c0002023c05f04f830001211f040003c0be080001073c30000108f017c13e0c0006017c20003e0a000085be10f0a000083fc180001017c14e30f0c0000839c1be15f05,
    0x5817c180003033890002e04f0a000084be0c000409f82800021338a3c2be0c0001817c18000302f840000a05f060002829e180008811c24e31f060007c10001f040008841e18000083c87ce2df040007c1000010ff050001621f08f82000041fe0c000181ce25f040008044e1fe0a786,
    0x2405f06000480be0c000785000120731c000f82800040f90e7c19e1400138b0000621f040003c0be08000f8b0002c05f0538b0001211f040003c0be08000f8b000101140798e9c58000b1138d0007c140004882c23e08f0a00008372340000816024e2671af820002423e0af8b,
    0x480be0c00138b0002e04f0a0000c0be0c000f8b000200e61b98e9c58000502f830000605f08000500be0c000206f82800010338c7c23e0c000f820003e08000f8b0003a06716f820003e08000087f828000b10f847c1000100ef860002a11f06f820000e1be0af8b,
    0xf0a000080ce280009839c5800071338d0007c140007819c59e140005017c20000302f840001805f08000f828002718f843c28001f040007c10000c0d9880000c28f10f820003e080001877c58001e06f847c1000050cf8d0004e34f10f820006238f0df05,
    0xf0a0004c1ce2c0009839c5800090398e0007c1400108c9c59e140001817c20000302f840001204f0e000f8280012027873c28001f040007c10002c12f8b0003c0df08f820003e080016097c58001e06f847c1000030df070002804f0ef82000021a70ff05,
    0x5c09e14000b813c280027160000c0ce24000f8b0002e04e0b38b0000605f080005c0be100002817c2000050df05000200cf027857c20001702f840000a05f080001437c140008033c09e15f080003c10001f160001c5be08001106f04800271af820002423e0af8b,
    0x17027850000604f0a000540ce2c0004070c4be0c000087f82800080f1897c0ce2cf0a0000c09e14000a819c5800080e1897c1800010ff05000101e312f819c59e14000f840003e100001053c300001027887c20000f040004041e18000b847c10000a0f9860001e21f040001066023e0a786] = some [] := by
  decide +kernel

theorem c31_6 : mainCheck 31 7 9
    [0x3c200014027850003e0a7140007c14e280008077c280005027877c200005033890000c30f0c0001861e180001867c28002718f840003e0c000f83000601df0a0000412a04f0af830003e0c0001063c7000331cf817c1800020c78e0006639f02f830007231f12f85,
    0x3c200006147850000c28f0a0004009e20000485f04000080f38a7c20000b0a7860001614f0c000140ce30000505e460002718f840003e0c000f830000c14f1c000cc73e05f060007c1800060a78e0006639f02f83000281df100000c0e439f06000082be24f1dc8c,
    0x7c20001f080003009e1c0002813c3800110bc870004a28f0ef840003e100007029c5800150338c0002821f0a0007411e19f080003814e2c000a819c60001410f850003a08f0cf840001e0c00078e0001e1df06000e470000f0cf83000221cf1478e,
    0x3e10000f84000060a7120002c44e30000105e4600001023881c3e63df080007c20000c0398e000240731c0001829e3800110bcc73e100006813c30000c02786000161670c000040ba08f0cf840001e0c0009859c300013047877c1800340f9860001e19f060001079e39f13386,
    0x1f080007c20001f060007c1800020bc8c0000221b02f847c18001f08000140be080002817c10000b0bf0d000040631538d7c20002712000140be08000f89000162271af840003e0c000f890000e2e712f830002219f18000c874e2df060003054e1b918f89,
    0x3e10000f840000628f0e000540ce300008877c2800080598f9c6be10000f840000628f0e000540ce300008877c2800080598f9c6be100005013c30001102786000041670c0002c33e09f080003c18000f1c0002009e1df06000e470000f0cf83000061b91878e,
    0x3e10000f840003e0c000f830000418f1c0003c33e11f060007c20000d047850000608f10000c03be1400030a9c4be100007813c280016027880000c19f0a0009c6ce25f080007c1800060cf850003008f0af830006619f100003436439f060000449e2bc10f85,
    0x1f080007c20001f060007c180015133860001e19f08f830003e10000a813c2800100338c000121df0a0001012e04f0ef840002c04f0a000140ce300001867c28000404a819c63e10000f830001e380001813c3be0c001c8e0000e19f0798e000321791878e,
    0x7c20001f080007c18001f060001829e380007867c23e0c000f840000a05f04000140be08000585f86800020318a9c6be100002817c10000502f820000615f120003014e2df080007c1800030af890004c2731cf83000601bc160008874e2df060001050e18f1cf89,
    0x1851e140006859c58001f060007c1800060a78e0006639f02f830001e100002817c10000502f820002417c100001c3be05f08000140be080002817c1000020b3860003e09f080007c180009133860001619f02f83000281f30c000185be09f06000243b820f1d386,
    0x902f830000e2e712000180ce340005017c18000b0bf0d000422e71538d7c18000f080000c0be0c0004817c1800120be080002605f06f840003e08000f820001a17c100007c13e10000f820001617e1a000283ce2df040004c33e20000a031c51e21f04000102f834f15e08,
    0x7c20001f08000480be0c0004887c1800240de08000080861af837c20001f08000480be0c0002819c6000030dc8c000463f31cf840001e140008823c40001f0a0009061e15f08000240e638000f850004a2a71a7850000619f100005411e1df0738c0006033c10f85,
    0x2c0be100005817c20000c027860001e0c001a07cc30000f0cf830001205f080001413e100002879c5000250bc8a0000c1ce0a7887c20000504f840000406714000902be2000100f480be08f10f840001214f0c0001c4661800010c7411e20f0c0004c2f8180003079c53e0c000408802f81f915986,
    0xf830001205f08000182be10000f830004a179140001031e15f08f830000a05f04000140be08000f830002219f180006c24e2df06000140be080007817c1000070bc8a000101cf0a7887c10000f02f8200002167120005c21e21f04000802f2240001011c5be09f060008034e15f11c8a,
    0x7c18000302f840004e30000f830003e300005887c1ce300002817c10000502f820003e0c0007889c48001b0938b7c18000502f820001e05f040008c2f81c0005883c29e1df040003c0be08000f8c0000204f0cf829c6000220bc89000300a712f830004e16712f8c,
    0x3e0c0004817c20000910f840003e0c0012057c40000d0d90e7c18000502f820000a05f040007c1800300de0b000443a716f830000a05f040003c0be08000385e45000080e7853c43e080007817c1000050af880002e10f10f82000181bc1a0001853e09f06000203b82e71af88,
    0xf830000605f08000140ce30000f830007238000d847c1e6380002817c10000502f820003e0c001806f05800071b38b7c18000502f820001e05f04000802be300005883c29e1df040003c0be08000886f058000802f049c63e08000f8e000240731cf830004615f19c8e,
    0x4c29f06000280be0c0006059c68000c0af830000e179140002019e0671538d0003e10000f840000a05f060007c40000f1138a7c20001f040007c1000381d9860001004706f847c10001f040007c4000020a7887c1000130bf0a0001805f06f820004a37914f88,
    0x8019c60000a02f830001a16718000302be0c0010057c60001a0398f3c3be0c000f840003e100002817c1800050be070000e1cf10f840003e08000f820002619f100009c53e11f040007c1000060af8c0004e2e718f820004015f0e0001c5e639f04000403461791cf8c,
    0x1f060001413e100002827c20001f060001c466180002023443e11f060009c60000a0398e0003e0c000f8c0000619f0738c0000a05f080000c09e14000f8c000101c510f849c6000090398e000681e70a000040bc0b31ef84000281b90a0000c39618f0af83000641a70af8c,
    0xc037c20002718000140be100001813c28001f18000200c439f0938c0000a05f04000140be080007817c10000c113890002e10f10f820000a05f040003c0be08000f8c0002404d04f839c6000050b38d000381e70a000202be04f10f84000601b90a0001c69e16712000102d01e712f8c,
    0x4887c2000050338c0000a05f08000240e6380001869c28000a0ef847c1ce300002817c10000502f820001e05f04000e05be20000b843c43e080002817c10000f02f82000221bc16000100b40e718f820000a1671a000703ce140004057c09e21f08000e02fc2c000c029c49e16716000042f239f18f88,
    0x1a04f0a0008c4ce34000c039c6000050b38d000381e70a0002c0ce2e7187850003e10000f840002404f0a0007c400014067887c20001f040007c10001f100000819e21f040007c1000330cf8c000340e718f820000a1be0a0007409e15f04000802e61a71af88] = some [] := by
  decide +kernel

theorem sorted31 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 31 / 2 → Q 31 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 15 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c31_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol31 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 31 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 31 ≤ s * x i % (7 * 31) ∧ s * x i % (7 * 31) ≤ 6 * 31 :=
  solve_of_sorted 31 (by norm_num) (by norm_num) sorted31

theorem c59_0 : mainCheck 59 1 1
    [] = some [] := by
  decide +kernel

theorem c59_1 : mainCheck 59 2 1
    [0x7820003a0df08000741be1000078f3c6800121f98d0001640f1af820000619f06000cce800130b3930007c7400099d7c10000b08f830002c14f16000184ce2c000803ccd4e54f160004829e34001f1d0000e18f1b99d0004227316000082ce60f1b3960004642717f1d,
    0x3c08001f060007c1800020b3920000e27924000401ce55f020003c10001f080002c2ce5800038af0b0001c04f810003e0c000f860004a279240005c23e08000f860004e300005043c63e0c001c8c0000c14f18f86000663bc3138c,
    0x1e040005877c18000b0af830004e58001e16000100cf16f810003e10000f840003415f0c0009c54e300004857c23e04000f84000121df0c0000c4fc68000f82000141df0c000804ce300001033c5be10000f960000e15f0d3960006036717e16,
    0x1f020007c08000b0af8400004167240001c4f248000887347ce49f020007c08000b0ef840004e50001c940002672728f810003e18000f860000c279220000463e05f0c0007c30000517f1a0003e0c000f940004e4e728f860000e2fe39c94,
    0x3e04000f81000160cf120002c2be1c00098d9c4800150b3967c08001f020007c2000180cf87000062b320000342be05f080007c20000b10f860000c2be34000948be05f08000702be18000189cc80000c0ef837c200011159890001c31f10f87000663fe35990,
    0xf810003e040005033c78000c0b391000422731e0003c7ce59f020007c0800100cf83000121df0c0000c4fc6800058cccd3e04000784000121df0c0008857244000f817c20000f0af880000a2731e0001873e1df080000c4f83c000c067c2ce4672c0000854e27e3598f,
    0x7c10001f040002c23e0c0009053c68003e3a00084ae675f040007c10000308f830000a15f100008466640000684c8e3e08000f037c2000160af880007c74000f04ccebe080001867c40000517389000281252af839cc8001417c890000640f1af880006236717f1d,
    0x3e08000f820001611f060004829e3400038acc68001f020007c10000908f830001415f0c000486ce300008849cc3e08000f047c1800030af860003c740008037c1667400078b0004e2c00068a7c19e2c001e0b0003c1e73078b0000426617f1d,
    0x3c08001f040002821e2c0007853c58001e3a0007c23e04000f820003e0c0001853c48003e380005c13e04000f830003e18001f1c0002418f18f830003e1800010a9c48000a08f867c18001015c890002e1cf18f860000827927f1d,
    0x3a09f060007413e0c0003027c20000b1278b0000a2e7120000414a55f073990003a09f06000cce800160c78b0007c740010967c3e674000f880003e2000090df0b00009053977c40001f10000f8e8001b0d99d7c40001813f0b0004648f16f88000462fc2df1d,
    0x1e040004847c10001408f820004e64001e19000020a732f810003e0c000f830002821f0e000804f244000a02741be04000f830004e60001e18000100a730f830000c19f0a000144ce280006867c13e0c000f9800022167333980000c2792be18,
    0x781000160df040000c1be080013990007864000f837c08000904f8700066680001867c38003e340002016469f020007c28001f0a0001454e300005823c63e14000f850007c68000a82ccd3e14000f990000c2a732f850000e33e35e19,
    0x1e040002839cb0000a04f830001425f10000804f2440003023c6be040004827c380033340000c33e1c001f1a000100b234f810003e14000f850004e300009023c63e14000f850007c68000304ccd3e14000f8c0000c1df0a78c0004a2a719f1a,
    0x3e04000f810003e0c00139800078600003839cc3e04000f810003e0800139900078640004029ccbe04000f820003e1c000189f0b8000506f827c08001f0e000144fc6c0005827c1be1c000f980000e15f0f399000442bc33e18,
    0x3e04000f810003e0c00078d0006634000a033c6be04000f810003e080006059cc8000413e190003e05f080007c10001d10f87000402fc32000141be09f020000443e14000389f8d0000f04f840003e3400030d9cb8000215e17,
    0x3e04000f810003e14000f850004e300005013c63e14000f810003e080003099cc8003e360005c1be09f020007c10001f0e000104f8640008027c3be04000f850007c6c0003067c2be08000f8c0002420f18f850003246719f1b,
    0x1f020007c08001f060007c3800211d9900000e11f02f830003e04000f820000c19f100008c54e24000c047c13e04000f820003a19f0a000145ce240007847c13e04000f87000062be380006423e0df040000c4fc40000f867c2be1c001f1a,
    0x666c000f830003e0c0007860007c6c000f837c30001f040007c1000030ef850007c6c000081ccdbe10000f82000141cf1e0000c6663c0004827c0be0c00139500072540004827c0be0c000795000081672af86000082fe37c95,
    0x3e1800199d0002205f060007c30003e3a0002c54e6333a0007c20001f080007c30003e36000481666df080007c200007193920007c74000782ccebe100007850007c6c00099b7c28001313c8a0000c25f0cf85000422bc31f1b,
    0x2205f060007c20001f080000c3be18000189f8e8000f06f827c20000904f810001209f020003c50002714000180be08f140007c2000060ef860003c6c0001037c1666c0001873c7800211398f0001808f1ef840007c28000f850004826615f1b,
    0x3e140003017c18000902f830003e14000f1b00066773360007c10001f040007c28002013e170002a05f0af820003e0800030b7c300022159900001040d18f837c10000613397000663be380007c20001113f100000e1e72ef85000022f923f1b,
    0x1e10000f830003e0c000f88000422731a000200e669f080005013e04000a027c0800120c789000082731a0000409e25f080007c18000f0a00078d8000136f850003e2000130ae488000902f887c18003213f0d000021e722f850000833923f1b,
    0x7c1800030cf810003e0c0007850003c6c00009b7c28001f040007c10000b0f39300044279260007c0be10000f820001218f1e0001c4e63c000f817c2000110c78f0000e2f31e0001c14e4df06000286f8440013927c28003c2df1b,
    0x7c20001f080002c09e280007870007c6800078e7c38001f08000cce0001c10f860007c700005027c33e100003067c08001810f860007c68000901ccd3e100007057c30003e380007c18001313c8a0001e39f0e000104ca33c2df1a,
    0x5817c20000b02f840001604f120003c2be1c00028a9c480011053937c266680005817c20003338000142be1c001f1c0001a1f33599c0001e15f02000142be1c00128ae4a000010278d9ca3e1c0007860007c7000099c7c30000413c8c0000a15f0ef86000524b929f1c,
    0x3e1400199b0003e1c000f850007c6c000f047c3be14000b837c080033340007c28003e34000400e669f0a0003c1000030c7890007c6c0001033c53e08000f870007c6800199a7c10000515c89000162df0ef850004a27c2df1a] = some [] := by
  decide +kernel

theorem c59_2 : mainCheck 59 3 1
    [0x1f040007c10000d0678b0001610f16000844e62c000f810003e08000d047c30000f1a000e46800303478d7c10002726000141be1c001f130001a12728f820000a0df0c000f89800090ea847c34e4c001f0d0002a1b33a78d000262be27c8d,
    0x1f040007c10000707391000240df10000c84f234000f810003e080013960001415f0c0007cb000140f3967c10000c06f850001e40001e10000080cd1c7907c10000506f860003e58000f033c5ce58000f900002e14f167900002628f33e10,
    0x7c10001f040001c1ce480009037c40003213c8d0003e04000f820004e580007833c68001f2c000201c661f053960004e440003037c40003e220000c1be0a7220003c23e20001f11000161272d391000482fc18000241be10f18f88000603391bf11,
    0x3c08001b0cf85000181df0a000282be1800080cf080000f06f810001e080004839cc0000f1a000e468001c04f81000280df0a0001423e18001189f080002726f820001e2c00198b0000a1e72c000f058000f127903c68000f30f96,
    0xf020007c1000140af840003615f08000885f2380007827c08001f040002c3be0c000c837c38002115e100002e09f020001023e0c0002047c18000c1fc8e0001019f06f820004e5c0007970004e51f073970003c340001973c68000529c8d,
    0x1e04000f820000a1df08000143be1000110be470000f04f810003e080005867c40001106f88000222df2c0005c13e04000f850003e14001f120000a0e724f820003e14001f12000121e72ef850003c34000d853c68003625c8d,
    0x3c08000b08f830003415f060003c6800391a0001041e35f020003c100012093920003a127320004c4fc48000e027c08001f0e0007c38003c200003c1be08000f870001e5c0003887c3ce5c001f0d000200cf20f87000622bc21c8d,
    0x7810000a0df0a000141be1400078d00072340002911c6be040007820000a127320002c23e1c001089f080001c04f810004e480001867c28003e240003c23e080013970007c480002059cbce48001f0d0000a3071b3970002027e25c8d,
    0x1e040002847c28001408f850000a0df0a0008457230000207782be040007820001a0cf160003c6800391a0007013e040006867c28000f1e000f07800020ef857c10000d0678b0001e580008049c8ce58001f0d0001814f1e78d0002024f32f96,
    0xf020007c10002722000301be20001f110000209f08f810003e080006037c28000f20000f080000804f857c08001f0c0007c3000111598b000080dd0a78b7c10001f0c000f88800022c3937c34e44000f900001415f0c7900002427e23e10,
    0x3c08001f040009c90000c06f880007c480000827c23e04000f82000160df0a000181be20000989f080001704f810003411f0c000281be1400118ae4600007073947c10000b06f850003c440013929c88000913e0c0000a15f06f867c40003e25f11,
    0x1f020007c08001408f830002811f060004c5f234000c889ca3e04000f810004e48000684cce8003e240003c33e08000f870003e1c001e100003a05f040007c38003e24000301ce5df0e0007c8000272ef870000624f2fe10,
    0x1f020007c08000e06f850000e11f0a000885f234000d067c2be04000f810001a0df0e0005c1be1c00080bf080000f0cf820001221f0e0002c3be14000189e468000f02f820004e5c000f120000c5e724000ccb8001810e859cb800072ff12,
    0x3e04000f810002411f0c0004823e18001109e46800081af079ca3e04000f81000181df0a0003c80003c200002c09e41f040009c98000608f860007c4c0005067c0be080007830007c4c000299949be0c000f900000810f20f830004627c21f13,
    0x3e04000f810003e0c000f830007c4c0004817c1be08000f810000c12724000cce00027380002c33e05f040007c28001f0a0008c572340001817c13e14000f830007c4c0006047c1be14001f1c000280f338f880000227e2739c,
    0x1f020007c08000a0af87000160df0a0004857840000e059c8be04000f810004e5800078f000783c0007043c7be040007037c38000c06f8700022373120007c10000b06f850003e5800038a7c2ce58000f8f000280df0e78f0004031f2de0f,
    0x1f020007c0800272c0003029e34000f960001824f18f810003e040013910001615f08000f888002728f810001e0df080003c1be10001189e468001f04000581be10001f11000080e72d3910001e3c00011d3c78000f2de0f,
    0x3e04000f810001c0df0e000301be1c00088dcc480024267897c08001f02000281be1c000790000784000078c7c09e40000e847c30001d08f86000262bc1e000105ce50f1af810001e0df0c000445662400070c7c43e1c000f900002810f1a790000383df2de10,
    0x7810000a0df0a0007c40001f100007cb0001e10f810003e08000f820003e1c000f960001010f0ef810003e080004847c28003e240003c4be0a7240007c38003e240001013e21f0e00078b8000406b879cb8002e24797,
    0x1f020007c08001f0a0007c28003e260004824e4df020007c08001f040009cc8000f32000244ce65f020007c10001f0e000c067c480009877c13e04000f850007c4c0009839c9be08000f99000142df0ef85000283fe26799,
    0x1f020007c08000f0af83000260df080007cb0001a093967c08001f020007c1000090af840007c4800048b9c93e04000f820000e15f060004849e5c0002837c13e040007870007c480003037813e1c000a09f8b8000f16f87000062cf31f12,
    0x7c08001f02000182be180002837c30000f28000200be1e7280007c08001f040003c1be18000f130000c567260007c10001f080007ca8001404f847c08001f080004464e6c0009037c23e08001a09f0d8000f0cf887c20003e23f13,
    0x3e04000f810003e1c000f870007c4c000a059ca3e04000f810001a19f0a0003823e14001f130002812728f810001e080007890006624000f817c10001f0e0006067c480001035c3be08001f090003618f12f870000229f2b989,
    0x7c08001f02000381be14000f88000662df2c0002c33e21f020007c08001f040007c38000313f11000320df0ef810003e08000f870006229f2c0003823e09f02000281be14000f12000020df053920001e5c000e859cb800062ff12,
    0x1f020007c08001f0c0007c30000215f130001c15f0cf810003e04000f820002415f0e0000c53e54000f877c2be04000f82000141df06000307e6240008047c13e04000f86000222b312000281be09f0c0001c51e24000b057c1be18000f96,
    0xf810003e040013940003e20000f940001411f10f810003e04000f820001e3c001e0f000065871ef810003e08000f880003e58000a849cb3e040013980003e500002839ca3e08000f8f0000615f113980004c4bc1ef94,
    0xf810003e040001827c30001f0e0007cb0000318f817c38001f020002c2be08000f870002229f28000140be1df100009c98001f10000f89800090af819cb0000f06000f898000408f827c18002316790000101130ef830004429f2df13,
    0x3e04000f810003e0c000f830007c4c0001877c0be0c000f810001611f040001c23e18000f96000161a72cf810003e14000f85000422be24000780be20000f830007c4c0006047c1be14000589f0e0001f0af88000062be24f96,
    0x4024e54001391000140df020003c30003e220002443615f0c0007c10001f040002423e14000f960000621f053960003e080002847c18003e22000500ce62722000082be0c000f960000a05f053960003c2c00068b7c30000c2398b,
    0x9c880027240007c38001f0e000f8880018033927c3800030af810000a0df020009cc0003e22000302ce627220003c10000508f860007c480000859c93e08000f87000222b3120007c0be08000f980000626730f870004624f31f11,
    0xb02f860000c05f04000180be080007837c3000331398a0000405f053949cb000272a0009c98000506f860007c4c0008019cace4c000a027c08001806f840003e54000e01ccdce540009037c20003e26000741be06726000285f238000f85000423a637f13,
    0x1f0a0009ca0000202f880003e14000f940004e51f0a000180be080013920003e14001f120000608f1ef850002605f0e0002c1be1c000f940001005910f829ca0000f08000f890000202f877c20000c12f8f000060df0af840005234f31f12,
    0x3e140013940003e10000f840003e500008819ca3e10000f820003e08000f85000242b3120000c0be15f040007c100027300007ca00006033947c10001f080000c5e62400078e3c6be10001f18000060df08f850004424f30f94,
    0x3017c10000904f810002809f02000301be10000c0d7ca0000b1ef837c10000904f810002809f020002833e1000198ae47000100899c3c73e080003819ca800090ef830003c4c0013949c98000b0cf83000303791c0003883e05f08000c04fc60000f850002424f2ff13,
    0x7c28000906f810003e1c000f850007c4c000a869c9be140004837c08000608f810003e14001f130003a1a726f850001e080008833c780003159890001405f0cf820003e1c00108bcc48000206b877c10002413f180000a21f0ef850003232735f13] = some [] := by
  decide +kernel

theorem c59_3 : mainCheck 59 4 1
    [0x48b7c10000304f880000c09f10000581be20000a0be448001f020003c68000306f820000a0df0c000f86800150d99d3c68000306f820000a0df0c000f8680011087903c68000f06f870001225f200004014e48f12f87000602fc120000424e5df0f3990001e43c17f0d,
    0x130478d0000609f100001813e20000b037c40002819c890003e040004847c10000306f820001e2c001e0b0000461c0878d3c58000f20000141be18000f900000e21f0a790000180df0a0007c800006147893c80003e160003c1ce58f160000451025f21e0b,
    0xb067c10000304f880000c09f10000581be2000008af058001f020003c68000906f82000340df0a000f868001404f853c68000906f82000340df08000f868000c107903c68000f12000e448000208a829c91e24001e090000e5f3367890003c3be1bc89,
    0x130478d0000808f1a0000c31e240005033c58001417c890003e040005037c10000a06f82000240e73000024572600002022c6be133380007c40001f100007c800014047907c40001f100007c80000b1399d7c40000e17e090002810f18f88000382fe3af90,
    0x130478d0000808f1a0000c31e240002899cc8002819c890003e040007837c10000504f830001e2c001e0b000043673078b0003e20000f880003e400002033c83e20000f880003e400003029c9be20001f0b000060cf16f880001225f21e0b,
    0x4c11e340001827c40000604f880002c0df10000505f224000f810001a08f1a0006823e140005047c28003417c8a000041733af829cb0000604f880001e11f10000486f8300007059cb3e200002837c28001113c8a0004c50f14790000582bc1200098b4e44f160002050e51f21e0b,
    0xa0878d000240df10000301be20000b037c40000115e0b0003e04000f820003e080000847c38000915f0d0003e15f0ef820003e080013990003e400003029cc9e40000789000722400050e3c81e24001e090000e14713399000122b933c89,
    0x1e0400078d000060df040004423e1c001f0d0002010b1af810000611f04000cce8000f16000f05800133af810003e18000f860007c34000d827c3be18000f860007c740008027c3e674001f0b0004e5cf16f860002027e3be0b,
    0xf02000281be0800199d0001e2c001e0b0001e09f020003411e340005067c28000c0cf8500022279140004031e15f020003c7800272c0007c78001d0438f9cb0000506f850003e3c0000876c29e3c001f0b0001a1e72c78b0001831f1fe0b,
    0x7810001e340003027c40000f08f880007c3400199d7c080005053960001008f1e0003419e2c001089f058000f1ef810003e14000f850007c340004027c29e34000f8500072280003023c53e14001e0a000060cf16f85000282fe1bc8a,
    0xf020003c68000306f82000380df0e000f86800100878d7c08000908f820001e400001837c40001f200002019e15f020007c30001f0c000f868000f0e78d7c30001f0c0007c8000140cf873c80002812f990000e15f10f86000443bc17f0d,
    0x1e0400078d0001611f040001423e18001f0d0002010f1af81000160df040000c1be080002857c18000c167910000420f20f810003e1c000f870007c340013967c38001f0e000f87000121199c7c38000c139910002e16730f87000502fe1df0d,
    0xf020002423e080007900000a0df0c0007c8000100678d7c08000b06f82000060df040009cc80039320002019e35f020007c28001f0a000b05f2280008033c16675f0a0007c28001f200003c83e14000f990002e10f14f850001e47c16f90,
    0xf020003411e340003027c40000f08f88000222be1a0003c7be040008027c38000204f87000280df0e000444fc380006023c6be04000f850003e14001e0c0002e10f18f850003e140004897c78000104f033c7be14000f8c000200df0a78c0007224f23e0c,
    0xf020003c19e340003037c4000120af88000482fc180004819e35f020007c10001f040009cc80039320004014e5df020007c10000a0878c0003e3c000e053c7be080013910003e3c0001837c14e44001991000100e7333910000229f1e791,
    0xf810003e040008047c10001b08f850003c3400081a3c68001f020007c38001f0e0006457c7000111c7c13e040002837c10001408f83000502732e00014bbe09f020007c38001e1c0003c39e38000609f8b8002626f847c38002c1df0d,
    0xf810003e040002837c10000506f860006027e1c0006c23e0df020007c08000306f820000c19f0a000a057c38000203642be09f020007c40001f10000844f2640009887c23e04000f880002227e1c0007026671f10000488be64000b847c33e20001f0d,
    0xf810003e04000f870003e1c001f0d0001608f1cf810003e04000f860003e18001f0d0003011f0cf810003e0c000f8300072600003827c1be04000f830007c380005873c73e0c000f98000062df0ef83000143b931f0d,
    0x1f020007c08000f1c0001423e0c001f0d000060cf1cf810003e04000f820003411f0c000f86800061678d7c08001f040005023e0c001409ccb8000506f827c08000f0e000f8700010067907c38000c13f17000020df0cf87000124bc19f0d,
    0x1f020007c08001f0c0007c30003e1a000481be19f020007c08000308f820002a1df0a000f868000f0a78d7c08000f1e0003c60003c180003c7be04000f860003e3c000a033c7be18000f8c000341e72878c0005227c18f8f,
    0xf810003e040006857c18000d0af830003c3400081a3c68001f020007c10001f08000a04fc380004057c23e04000f82000161df060005063e3c0002837c13e04000f840005027e1c0003843e11f0400078b800242cf849cb800202ff0d,
    0x7c08001f020000c1be080008839cb0003e1a0001c21e35f020007c08000f1c0001823e1c001f0d0000808f1af810001409f0e0003c60003c180004c11e31f020003c28003e1c0000411e39f0a0007c60003336f85000522be1de0c,
    0xf810003e04000f870003e1c001f0d0001e41f0ef810003e040008047c18001408f830007c34000f857c23e040007820004e64001c990003e05f040007c38001f20000081be1df0400078b8001f0f3970006025b21997,
    0x1f020007c08000f1e0004824e58000f8f0001e3df020007c08000806f820001c0e72a000444fc340000827823e19f020007c28001f0a0004457c340006877c13e04000f850003e3c0009027c29e3c00078c0000211f0a78c0005024f1fe0c,
    0xf810003e04000f850003e14001e0c0000c14f18f810003e04000f820001812732000244fc340000893c6be04000f820003e1c000c09f868001004f877c08001f0a000444fc380008067c13e14000f8c0002420f18f850001229f21e0c,
    0x618f12000cce8000604f870000615f0e000f8e8001f02000281be08000790000140df080007c80000c187893c80000a06f82000140df08000f8e80001085833c766740007880003e400013967c40000617f09000020e726f880002027e3af90,
    0x3c0800333a0000c1be080005837c40003e3a0004cebe040001837c10000f20000301be14000f900002008f20f810003e18000f86000782c00048e7c2e674000f860003e400001827c31e40000f8b0001411f0c78b0000655f21e0b,
    0x1e0400199d000060df040002c1be20001f1d0002675f020006823e140003027c40000506f8500022279140003c53e040001837c10000906f850007c740007027c2e6740013910001e440001837c14e44001e11000381df11391000582cf23f1d,
    0xf810003e040006027c38000b10f870007c740002817c3e674000f810001c09f060009c980027260004424e4df020003813e0c0005047c18003e3a0001816675f020003c30001019f0e0000671f0c000f898001f06f860002027e3b393,
    0x7c08001f02000501be1000078b000782c00060bcce8001f020007c10000206789000202b9120002c51e41f020007c10001f0e00040572240000827c3be04000f870001e480009047c3be08000f8b0000a1a724f870002024f25f1d,
    0xf810003e04000b837c3800030af870007c740003843c83e04000f810000a11f0c0003c58003c16000145ce61f020003c10000f12000e448001f02f820001e0df0c000186be3c0005037833e08001f090001a1cf16789000702bc17c89,
    0x7c08001f02000041be080001837c40003e3a000201e675f020007c08000f1e0009ca0001f1e0005411e3df020001813e200007837c40000913f1c0001a1df04f810001e14000f8f0000208f1af850001e2800030a7c28000629c8a,
    0x1f020007c08000a06f87000160df0e000f8e8000710f81cce8001f020007c10000d0739300042267260002814e51f020007c100013073930003e3c0008823c5be040007840003e3c000f827c20000612f94000040dd0ef84000665be3af8f,
    0x7c08001f020002c1be140004837c28003014f900003c17336f810003e0400078f0001c11f0a0007c7800140878f7c08000f040003c480039120007c0be080005837c28001f1e0003c7be08001f090001214f14789000222b32cf8f,
    0x1f020007c08000c04f870000e0df10000444fc3400191c7c43e04000f810000c09f0a000141be14000f90000141df027900000c09f0a000141be14000f900003e21f027900001e1800088af05800010878e7c30000f12f910001410f16f860005c3be1af90,
    0x3e04000f810003e18000f860003e400006867c09e40000f8100066740006849c88003e3a0004c44e49f020007c28001f0a0007c80000c06f857c08001f0a000f8e800040799d7c2800031278a000300df0cf85000482fe3af90,
    0x1f020007c08000306f820004e44000791000062e722f810003e040001837c10000506f860002225f200004c23e09f020007c28001f0a000244be3c0004827c2be04000f8500078300005873c63e1400138c0003618f18f850001224f23e0c,
    0x3e04000f81000140df0a0002c1be14000489f060001206f857c08001f020007c1000050cf840003224f240002873e11f020007c10000e06f840003e3c0013947c08000306f850003e3c0004853c7be080007910001210f193910001025f1e791,
    0x1f020007c08000b0cf850003e200007900001e20f200007c08001f040003c1be1800008a9ca8001d0cf827c08001f040007c200010127910001e09f08f810003e10001c0af8e0000714f847c10000312f91000061a72af840003024f22f90,
    0x7c08001f020007c28001f0a0007c80001206f817c40001f020007c10001f100007c80000f047907c08001f040009c88001f1e0009ca3e04000f850003e3c0008027c29e3c000f910001211f10f85000482cf22f8f,
    0x7c08001f020003029e340006037c40002813f0d0002814f12f810003e040005857c200027220003c88002728f810001e080002837c2000161bc890003e05f04000581be1000078f0001a3df040007c8800032d3999c8800363af8f,
    0x280be1c0009817c28001302f850001e1800088af058000f02f860001e3400199d000120df0e000f868000502f87cce8000602f820000a15f08000f868000a027903c6800050af840007c74000d057c16674001289e488002722f860005229f21f0d,
    0x280be1c0009817c28001302f850002c11f0e000445782c00018e3c83e1c0001827c08000304f810001a1e726000604fc380000823c63e0cf1c0000c13e040002837c28000915f0d0001004d053967c38000506f850002027c160006813e0672c000104f22c000f860001837e1de0b,
    0x130278e0002605f0a0004c0be14000786000222bc160003c0be18000f820003e08000f870006027e1c0001c0e675f0e0007c10001f0e0007c80000512f827c38001e08f850003e400006017c11e40000f9b0003012724f860000227c36f90,
    0x1f0c0003c6800333a0007c30003e1a000140be1f33a0002413e040004827c08001f0c0006063e3c00058e7c0be18000a027c08000906f870007c340001887c29e340013910001e44000502ccece44001c910001212722f860003027e3bf0d,
    0x70399d0003e1c0001827c08001f0e000f87000272278e7c38000304f810000609f020003c300028133930000809f02f860003e0c000f830007c3800058d3c73e0c000f830007c700007043c63e0c00080af060001f06f86000702fe39f0e,
    0x4c0be140005037c08000a06f810001e18000489f87000060ef017c30001f040007c1000050af84000443be1a00098bce4df040007c10000508f830003e3c000d017c11e3c0013950003e3c000d043c7be08000795000081272af86000222a72af8f,
    0xf860006674000f850003e14001f1d000080f33af850003e08000f820003e18001e0b000040df04f860003e080013980003e3c0002819cc1e3c000f850003e3c0003013c7be08001f0b0000618f16f850006063816f8f,
    0x2605f0a0000c13e040007900001411f0a0007c8000030478b3c80000304f810000609f020003c30001013e0b0001e05f0c0007c18001f06000444f830000884ccebe0c000f830003e400002871c83e0c000989e450001f06f86000622bc18f90,
    0x66740004827c08001404f810004e44000791000140b33b3910001209f020005013e040002837c30003e3a0004c1be0b33a0007c28001f0a000f060000b0e78c7c28001f0a000604fc340003847c43e14000f8c000060df0b3910005027c19f1d,
    0x7c30000904f810001605f040007c30003012f8f0000a08f1ef860001209f02000cce0001f0c000f8e000090599c7c30001f0a0007c28002114f8f0002409f02f850003e14001f1c0002604f1d99c0001e300007863c60003839e0c,
    0x140df02000281be04000f850003e14001e0c0000a38f18f850003e08000f820000a0df0c000444be3c000301ccdbe08000f820003e1c001809f870000d10f877c10001f0a000444fc380000877c13e14000f8c0000215f0e78c0001c37e1de0c,
    0x5037c08000906f810000a15f020000c1be1400080cf058002730f867c08000906f810002011f020009c88000f220003473e127220003c10000b06f840002227c160000c5be08000b037c20000f1e000347be08001f11000260e72d391000022bc18f8f,
    0xf200007c30001f060007c18001f200005809e41f060007c10001f040004423e14000f900000c05f047900003e08000f860003e3c0001897c13e18000f830003e3c000c817c13e0c001f150004e45f0cf830003029f20f8f,
    0x7c28000f1a0001833e04000f850007c340000897c09e34000f840000c19f020007c200009159970002421f0af840001e08000f840007c3400070d7c10000c073910001e3c00068f7c10001919f090001631f0af840002034f22f8f,
    0xa027c08000f1a0001413e040007880007c340001827c0be20000a027c0800050278f0001619f06000404be3c0007897c0be100005813c5000060ef840007c340009817c21e34000785000282f9140003c13e140001899c50001f10f850002643915f0d,
    0x7c40000306f810001e34000f880007c34000085cce3e20000f840000a15f020007c20003e38000242e671f080003c10001f080007c7800061ef82000040e72e000f86800040278d7c10002513e170004a45f0af840000c57e39f0d,
    0x206f810000615f02000140be180003037c30003112792000020df0af817c38001f040007c10001f080006449e480006037c23e08000f820003e1000040a3c880021233167c1000140af830005027c18000280be0df040008c49e30000b839cb3e10000f8f,
    0x140df020000c1be040002857c0800272c000ccb0000406781ccd4e58000f840000a15f020007c200008147910001a0e722f840001e08000f840000227e1a0001cc3e080006039c88000913f0d0001204f14f820007c5800048b9cb3e10000f8f,
    0x2817c30000506f810000a15f02000502be0c001489f060000b1c7897c30000506f810002011f020003023e0c000c8af0600004093999c8be180007820000c0df08000305f224000f817c1000120af84000602be1a0002409e29f040000c53e2400038b7c19e30000f8f,
    0x9017c40001802f880000604f1c0003c28000815e0c0000405f0cf850003e08000f82000666c000f900001205f047900003e08000f870003e400008817c13e1c000f870005227c18000180be09f0e0007cd8001336f85000682fc18f90,
    0x7c28000f1a0001833e04000f850007c340001060c0e668f1a0001823e040008047c08001f0a00090672280000871c63e05f0a0003c10000c06f840007c340007847c10001606f840001e3c00068f7c10003013f0a0003c1272cf850001033914f8f,
    0x1f0a0001823e04000f870003e14000a0ef060000c0cf877c28000f1e0001823e04000f850003e3c00020b7c29e3c0007820000618f120007c78000f1ef820003e1c00060be448000106f877c10000515c89000162df0ef850007227e38f8f,
    0x182be040002857c08000302f87000160df0a000244fc340001017829e34f200004023e040006017c38001606f840006029f200004c0ce5df0e0005c0be10000b037c20000f1e00008e9e3c0007837c38000e1bc890003e0800028ae44800272cf879c88003c1cf8f] = some [] := by
  decide +kernel

theorem c59_4 : mainCheck 59 5 1
    [0x7823c58000c0478b0000e09f0e0001c13e1c000c09f858001f020004c14e600006067c20000a06f840001c2fc120004014e48f133980001819f08000281be1000120af858001f073979cc0000f100001c64e40000f847c4000221ff09000060a726f880001c3df19f0b,
    0xf020002c33e0c0005867c18000904f870001c2fc12000401be21f020002823e140003827c40001904f85000242fc12000082ce59f02000181be1400078a000782800018f9ca9e2800139100066440006073c64e44000f8a0002a08f15391000142fc15991,
    0xf020003c580027320001813e0c001f0b0000819e06f810001411f0a0001c13e20000c827c28002c15e090001e29f02000281be140013940007c2c00048a7c29e2c00139100066440004829ccce44001e1100016167293910003237929f0b,
    0x3c08000c0478b0000e09f100003c11e2400160af048000f14f810001e08f160002413e1c0004827c38000c13c93000361df020007c28001f0a0007c6000020478b7c28001f0a0007c60001006f853c60000415f090002a22728f850003027322f8c,
    0x1f020007c0800272c000442be10000f0b0002009f0278b0003e040006057c18000f14000f050000e2078a7c08001f0e0007c3800341399d0003009f0ef810003e1c001f16000200dd04f857c38001f14000081046df0e78a0001027415f0b,
    0xf810003e040013960002215f08000f8b00002083097c0ce58000f810003e18000f860001827c140003444e51f020003813e1c0003027c18003012f990003011f06f810003e18001f160004e49f0c000184be28000e827c1be18001f0b,
    0x1f020007c08001f080007c20003e160006c23e04000f810004e600006827c18001f300006814e61f020007c38001f0e000f858001804f877c08001f080007cc0000c053987c2000201cf8a0000a0970ef840007827c2bf0b,
    0x1f020007c08001f080007c20001413f160003611f020007c08000d04f880004e50001c940002c19f06f810001809f0c0001813e0c000f0b0000a08f0278b0003e1000058cf8b00004047839cc3e10000f94000121df10f840002027929f0b,
    0x7c08001f020007c38001f0e000c04f828000c027c3be04000f810000415f08000182be10000f0b0000411f0278b0003e0c000f830003e600008857c0be0c000f830003e600002977c24e6000118f7c50001708f877c18001f31f0b,
    0x1f020007c08001306f840003215f06000f85800130678b7c08001f020002823e080005047c10003e160001411e2df02000101be080005037c10001415e090002616732f810001e1c00098ccc900008053977c38000515f090000209f06f870001e3733bf0b,
    0x1f020007c08000c04f860001c09f0e000c04be64000f067c23e04000f810000415f08000182be10001409e4980018113937c08001f060007c18001419c93000404c40af817c18001f06000606be6400009c1cc3e15f06000904be5000189a7c33e0c001f0b,
    0x3e04000f810000c0df0c0002423e0c000f0b000200cf0278b0003e04000f870003e1c001a0af048001c0f3927c080027320002c1be08000f990001e36732f810003e1c000f99000020de053987c38001615f09000261333af870002025f33f0b,
    0x3e04000f810003e1c000f870000633c14000701be1df020007c080027300001419e28001f0b0003e14f16f810003e08000f8200078240005013c5be08000f820003e600005057c3be08001f09000040df0ef820001637e17e09,
    0x3e04000f810004e640003037c38001f320009c94e65f020007c08001208f83000160df0c0007858000902f843c58001f040007c10003c120004841e25f040007c10001f32000101ce65f04000f848000c207897c10001f33f0b,
    0x3e04000f810003e14000f850001827e160000c09e2df0a0007c08001f100007c40003013f0b0001c11f10f810001e300008827c30001f1800018a1e2df020007c28001f18000201be21f0a0003c50000f0a78a000103cf19e0a,
    0x1f020007c08001f0a0007c28001f180001409e2df0a0007c080006053990001a08f1200050578240012163c53e04000f870003e1c000609f858000204f877c08001f0a0007c6000121078c7c2800011df090001c41f0ef850000647c12f8c,
    0x3e04000f810003e1c000f870001827e16000181be1df020007c0800040678c0004e4c001c930001c0cf16f810003e08000f820007c5c0008027c0ce64000f820007c5c00038e7c14e5c001f130002011f05395000604fc2bf17,
    0x3c08001204f860000c09f0c0007c40002416f8d0003e21f02000142be0c0002857c18001f10000304e644000f887c08000508f830003409f06000c04be340000827c34e45f060003c38000f1c0002c73e1c001c8e0000811f10f870000e3fe2c78e,
    0x1e040000829c8800272c0007c40003e2c0003c7be04000602ccd0001f0e0007c3800341278e0003e21f020007c28001f0a0007c60001006f853c60001f0a0007c60000b093967c38000913e0f0001209f0ef88000163be2cf8c,
    0x1f020007c08001904f850003809f0a0007cc8000508f819cc8001f020007c38001f0e000c04be340003097c3be040013980000a09f0a0007cc00015053997c08001f0e0007cc0000c173987c3800011278a0003a08f14f870007029f32f98,
    0x3e04000f810002609f0c0002c13e18000f990000a11f033990003e04000f870003e1c00079a000200b334f810003e14000f850003e640005047c2be04000f85000724c000b039c9be140007930002413334f850000831f33c93,
    0x3e04000f810001809f0c000ccd0000f340007813e073340007c08000c0af830003409f06000c04be340005833c73e040009837c20000d04f83000182be160007043e0df020003c38003415f0b0001e2df0e0007cd0001334f870006029f3079a,
    0xf810003e040001063c58002722000cc880021313917c08001f020002413e1c0002837c30000a17992000061f334f810003e14000f850004825f320002813e15f020007c28000f180001cb9e30000f910004c4a722f850000827222f8c,
    0xf810003e04000f850003e14000f99000062df0af810003e040009847c18001a04f830003027e16000641ce55f020009cc0000304f870003e60000a829ccbe04000f8500078280008869cc3e1400078a0001609f0cf850001829f32f98,
    0x7c08001f020007c28001f0a000904ce400005877c2be04000f810003e18000f860007c2c0005843c5be040006027c18001404f880001e640013919cc8001f0a000f858000406f867c28000d1278a0000c1df0cf85000102be16f99,
    0x1f020007c08000c04f860002409f0c0007cc80018053997c08001f020002411e2c0002837c30002412f8c0001623334f81000280cf180000c13e1c000f99000060e732f810001e1400140af858000606e867c280004147930001e41f0a000104d82e720f99,
    0x1f020007c08001f0a0007c28001f320007013e127320007c080027300000c13e1c000f980002a0a732f810002209f060001413e1000048cf048000d08f887c08001f0a0007cc00006073987c2800101cf890001c39f08f850001831f32f98,
    0x7c08001f02000381be100002827c20001f320007013e127320007c0800140678c0000609f0e0007cc80003073997c08000504f870000a0df080005049e38000c82ccd3e040007850002029f180009cc3e14000709e470000312f850001837324f99,
    0x7c08001f020000c2be10000f880003e640009857c43e04000f810002409f060001413e14000f990002a0a732f81000260df080007c40001412f8c000120df10f810002611f060003cc0000904f839cc000011278a000666a722f880001025732f98,
    0x1f020007c080027300007c40001f30000600be227300007c08001f0a0007c28001f320000c3be15f020003c60001f100007c60000b16f887c08001f0a0007c6000120478c7c28000713394000120df10f850005825f30f8c,
    0xf810003e040007847c38000304f870003e64000a829ccbe04000f810003e14000f850003e640001847c2be04000f830003e0c00028cf85800160ef887c18001f060003cc0001004b839cc0001213f100000c21f06f850001826720f98,
    0x3e04000f810004e600001827c38001f300005414e65f020007c08001f0a0007c28001f320007014e65f02000141be1c0013910006644000b887c0ce44000f850007828000c029cc3e1400078a0001c10f14f850000c41f33e0a,
    0xf810003e04001398000200df0a0007cc000110b3987c08001f020002423e08000c867c10000f320002012e067320007c38001f0e00048678240005097c3be04000f870003e600003839cc3e1c00010a7c48000912f857c38002720f99,
    0x3e04000f810004e60000f880003e600005837c43e04000f810001810f180000c13e1c000f990002212732f810001008f160007c40002812f8c000162df10f810001e14001c93000424df0a0003c98001e10f850007025f31c93,
    0x3e04000f81000240a72c000501be20000f99000380a732f810003e04000a829cc0000304f870003e640001839ccbe0400078c0000e09f100007c6000150ef813c60000f0a0007c6000100478c7c28000115e0f0000209f0cf85000602df32f8c,
    0x3e04000f810003e14000f850004829f180002823e15f020007c08000c06f82000180df040003cc8000804b819cc8001f0e0007c38000c133900002209f0ef810003e1400120a7c60001a04f877c2800301c7930000a0df0ef85000402df18f99,
    0x3e04000f810000c08f1a0007c400033220001034e45f020007c0800150478d0003e20000f990001225f10f810003e14000f850003e300001057c09e30000f850003e300005873c63e14000f910000411f10f850000827322f8c,
    0x1f020007c0800272c0004043e10001f160000a2272cf810003e04000f870003e1c00079a000220b334f810003e14000f850003e300001057c09e30000f850003e30000c839cb3e1c000f9a0001615f0f99a000163be2cf8c,
    0x7c08001f020001423e0c00078e0001e380005833c73e04000f810000611f040002c23e08001f170001437336f81000080df04000281be08001f17000200a72ef810000a09f06000c04ce6c000a06cce4e65f06000f870001f0e0004053824f1df17,
    0xf810003e04000f850003e14000f8c0000c0df0278c0003e040003029cc8000204f880007c580000969cbbe040009837c10000f0e000f8b8001004f817c38001f0a0007c6000051278c7c2800031ff0e0000209f0af870004827e2df17,
    0x1017c28000a06f810004e600006057c18001f300004c2be067300002813e040013990001409f0c0007cc8000c08f819cc8001004f810001e1c000609f8b800031af870001409f0a0007cc0001504f819cc800071d98a0000409f0af870002825f32f98,
    0x605f0c000281be040004037c08001308f83000682be160009cb1e2df0c0002813e040001827c08001008f820001827e160003464e5df040004013e040002827c18000c13f170001e39f06f810002e0df04000d04e6480003899c93e040001897cd8001f0e0002049e68f1df17,
    0x4e6000078c0003e14000f850003e300002013c63e140013970004e640001827c30003e2e0005c34e5e7320007c38001f0e0007c600004033977c38001f0a0007cc8001b02f877c280032127930000409f0af870001825f30f8c,
    0x140df02000281be04000f850003e1400078c0000405f0a78c0004e5c0008027c08000a06f820007c5c0006829cc4e5c000f870003e1c001f17000080672ef870003e140012097cc8000302b877c28001213f110002a19f0ef850001027e16f8c,
    0x80be100001827c08000b04f810001e09f0800078b00022373960000609f020002c13e040007827c20001e1600008d1e2c000f830003e0c000f990006671f0c0007c18001f320004413e067320002449e700013927c30000e2df0b,
    0x3e140013980001609f020007c28001f30000300ce61f0a0000c13e0400078d0003e14000f8d0002a05f08f850003e0c000f8300078280005873c53e0c000f830003e340001973c6be0c000f8a0000208f0af870003027c14f8d,
    0x9817c20001f0a000281be04000f850001435f180002c21e31f0a0002813e040001827c08001008f820001e640004827c0ce64000f870003e1400120a7c60001b02f877c28001f0e000d04be300007813c63e1c001209f898000306f877c2800302af99,
    0x80be10001398000100df020004c23e0c000f980003a0e72d3980004e640001827c08001008f820003e640003047c0ce640008027c08000a04f850003e60000a827c0ce6400078700068273240003c5be1c00050ae490000f14f870006027324f98,
    0x4e600008857c08001f060007c18003c140003459e29f060009cc8001004f810001409f0a0007cc0001504f819cc800272e0002813e14001f1700026067333970003e0c001f170000635f0e0007c50000706f87000302fe2fe0a,
    0x27300007c2800030399c0003e14001e0a0000e04f14f850004e64000f870003e1c000f980002a09f033990004e5c000f850007c5c0009819cbbe14000f870007c5c000c039cbbe1c000f8a000060df0ef85000123fe2fe0a,
    0x4e60000f850002604f180007c28001f30000200ce61f0a0009cc8001004f810001808f140007cc0001504f819cc8001004f810003e14000f990000c04f18f850001e1c0014097c60000606f817c38000812f8a0000409f0af870006025f32f98,
    0x140df020009cc8001f0e0007c38001f32000442be067320006023e040002837c08001806f850001e600004017c1ce60000f820003e08000f990001006732f820003e0800040bf048001110f877c10000c15e09000340df04f870002025b32f98,
    0x281be04000f850000604f160007c28000c15f0b0003804f18f850001409f020004013e040005027c30000f320005414e64000f870003e14000c097c60001b02f877c28001f0e000a04fc2c000606cce3e1c001809f8980007073947c38000f1cf99,
    0x5037c08000a06f810001e300007850003e300004013c63e140013990002009f02000241be08000f990003609f033990003e1c000f870003e640006829ccbe1c000f870003e300007013c63e1c00018f7c50000f1ef85000023fc14f8c,
    0x3e140004837c08001f0e0007c28001812f8c0003605f0ef85000120df020001823e04000f85000724c0005849c9be14000f820003e08001f170004e5e7320007c10003e2e000144be0a72e000f89800070b3937c10003826f99,
    0xa06f81000140df020007c28001f0a0007c60000a0278c7c280027320004013e040004837c10001f320001843e0a7320007c38001f0e0007cc80007113997c38001f0a0007c6000030278c7c28000314f890002e09f0af870003029f32f8c,
    0xf840004e60000f870003e10000f98000180a730f840001e300013960003e10000f8c0002615f0cf840003e0c000f830003e3000181c7c19e30000f830007c580008819cb3e1c000f9c0000619f06f84000782a738f8c,
    0x9cb0000a06f810003e14000f850003e30000a863c5be140001827c08001004f810000c0df04000f8b000072399b9cb0001004f810001e1c000609f85800040478b7c38001f0a0007c6000030278c7c28000212f9a000020df0af87000182fe2cf8c] = some [] := by
  decide +kernel

theorem c59_5 : mainCheck 59 6 1
    [0x3c080012067890003e1c000f87000062fe12000247bc1df02000281be100005037c20000f10000185fc240007827c080027280001413e10000f94000200cf16f849ca0001f0e0007ca00002309023c73e1c00090de470000f20f880007027e3af94,
    0x3c08000f120003413e140002837c38003e120003c13e040008823c80001104f870001e2000028be480000f04f810003e10000f840007c240013957c20001f080001854e38000a869cbbe1000090de470001f08f880003077c25f09,
    0xf020003c4800333a0000c1be1c001f090001e09f020004411e400008827c38000704f870000a2f9200003c13e04000f840003e10001f090004e55f080007c20003e3a0002c29e2df080001c67c40000f88000242be3bf09,
    0x3c0800050af840000a15f080003c40000617f090001e09f02000241e668000f870003e1c0012097c500010047897c080027280003c80003920000441ce50f200007c38001f28000281be11f0e000f880001e0ef880000a29f29c90,
    0x3c08000a06f84000140df080001c13e1c00030bf848000f04f810002209f0a0004413e140008039c90001415f090001e0df02000281be100001867c28000a15f09000162cf20f850000c19f0a000305be2800008290a3e1df0a0009063e48000f880007877c39f09,
    0x781000140df08000281be1000078800012339200005c43e040007890000e09f0e000281be08001f090002008e12f81000260df040004c1be08001f090002608f20789000260df040001453e2c0013969cc3e1000128cf880000f1ef88000282be3bf09,
    0x3e04000f810003e14000f85000162bc240008c93e11f0a0007c080027260009cc8003e260004814e65f020005c13e0c0002827c20001e120001411e04f120007c28003e2600094a4e4df0a000f8c8000806f849cc8003233f09,
    0x1f020007c08001704f850003e20001f090000205f107890003e040006027c28002724000f84800080ef813c48000b06f870003e2000068a7c58000d1678a7c08000f080003453e2c0005037c2be10000f92000040b334f84000222bc25f09,
    0x7c08001f020007c20001f08000f84800272af840003e04000f850003e14001f090003808f12f810004e50000f880003e500005039ca3e04000f840003e50000d867c23e1400079b0003809f0af840002c2b921f09,
    0x3e04000f810003e10000f84000262b9200009cabe10000f810000a0df04000141be08000f090002009f02789000260df040007c40000614f8b0002619f10f810003e1000030a7c580017053947c2000091d98d0003a0cf20f840000639f17f09,
    0x1f020007c08000906f840000a09f08000f848000f0e7897c08001f020007c28001f0a000f848001c047897c08000f140009c88001f140005c13e067220007c28001f140004c23e0cf140007c880005053917c28003c23f09,
    0x1f020007c08000308f850000a09f080000457c4c0007859ccbe04000f810000611f0a0009c90003c240005414e49f020007c18001f060002451e300013197c1be04000f83000062cf180001011a11f0af830003e480002177c1ce48001f09,
    0x3e04000f810002c0df0a000141be1000098af090000f0b3997c08001f020002823e080001847c1000071538d0003813334f81000140df04000281be08001c907c58000e213937c08001606f820000a31f160007833e11f040004476634000f869c93e08001f09,
    0x1f020007c08001f0a0007c28000f15e120001a11f0af810003e040002837c10000506f820003c240008027c09e240004827c38003334000e4d0000b113937c08001f0a0001c54e3400058e3c6be14000f9a0000615f0999a0000831f17f09,
    0x1f020007c08001f060007c18000e17f090000238c1af817c38001f020004024e540013910007844000b827c0ce440013940001811f0a0007ca00002085853c83e04000f830001e280004867419e28000f910002a1a722f83000042fe12f8a,
    0x7c08001f020004c23e0c000f88000342fe12000344be05f100007c08001208f830004e44001e110002e09f033910003e14000f850001433e1200018b1e25f0a0007c28000f140003c29e28000f910002c1df10f850001027c22f8a,
    0x3e04000f810003e1c000f87000122b9200000c23e1df020007c08000e08f850006668001c9a0001622726f810003e08000f820003c240007813c48001f040005853e2c0009837c13e1c000f9a0001e23334f820000c2a71df09,
    0x1f020007c08000506f850003e20001f1d000100f33af810003e040001847c10001f0e000f8e8001204f877c08000a04f850003e1c00018af848001f10f810004e48001e120002c11f0d3920006648000e859cb8000515397,
    0x3e04000f810001208f120003c40000b15f090000206728f880003e040001023c48001f0e00078e8000803392cce800180678b0003e1c000b0a7c58000506f817c38000f08000085fc240001053c5be10000c0c7c78001c10f84000222be13f1d,
    0x1f020007c08001f080007c20003e3a0001c3be05f080007c08000506f850001c19f0a000f8e800080799d7c08001306f850000c19f0a000305be28000402cce3e04000f84000182be1200018a1e25f08000e067834000f880005845f15f1d,
    0x1f020007c080027280001813e0c000f940002e0a728f810003e040003057c20000f10000684be28000e817c40001204f830002409f06000b04be280010917c33e0400199c0003e50000209cce4e50001e1c000040b338f88000223fc38f94,
    0x7c08001f020004c1be140007880003425f14000740be20000f810003e10000f84000242731e000201be11f020004413e140013970004e5c000882ccebe04000f840001425f140007819e29f080007cb8001f08f880005c27e27397,
    0x13940003e1c000381cce8001f0e0007ca00008033947c380027260000c13e040006037c10003e26000200ce527260000c13e04000f870007c4c0001817c3ce4c000784000242731e0003c0be10000a0c9c78001f04f84000282731ef94,
    0xc017c30000d06f810002411f020001c33e100007940003a227280007c38000304f810003e1c000709e4800005027907c38001004f810003e1c0005097c50000a147897c38000606f820001425f140003c21e29f020003cd8000a06f82ccd8002c36f94,
    0x300df020009ca0000f140001423e0c000f8a0001e0e72678a0001409f020004013e04000787000242671c000300be09f0e0004013e0400199b0003e50000b01ccdce500001037c10001f140004c09e24f140007cd800010999b7c3800272ef8a,
    0x180be14000c037c08001806f810001e1800030e7c50001f06f860001409f020002813e040009027c28000515f090001e24f14f850002009f020002813e0c00048cf8480008073187c13e040005027c18001815f090004a58f14f810000e33e220003c63e18000f8b,
    0x280be20000f860004e50000f860003e500005847c1be180005027c08000304f810004e600019980003a09f033980002009f020007c30000f160001c31e2c0006037c10001f280005c13e127280007cc00005053987c30001330f8b,
    0xc037c0800140cf810003e1c000f87000162bc220005026675f0e0003c58000506f810004e60000f8b00016067233980003e08000f820007c240006053c4be08000f820007c240001037c3be08000f98000140df0ef82000202b331f09,
    0x304f810003e18000f830003e0c000f8b0000c05f0cf830001209f020003c50000504f850003e280003079cb9e280001817c28001f0c0007c58000f16f860003e0c000f8a0000a06728000f8880007053917c18001d14f94,
    0x1f0c0006423e04000f830003e0c000e0af088000a0af867c18000a04f810002009f020007c30001615f090000a04f12f860002009f020009cc00033300003813e167300007c18000d15f090001641f02f830003e600001827c2be0c000f8b,
    0x1f0c000183be040002837c08001f0c0002c6784400068e9cbbe180005057c08000506f810003e1800078b0000e18f160007c10001f04000f848000c0a7897c10001f04000f848000c207897c10000519f11000240df04f860000433e12f8b,
    0x1a0df02000581be04000f870003e1c00130e3c600024233927c38000f16000681be040001837c28001f160001053e04f160007c10001f04000f84800180c7897c10001f04000f8480007027897c3800031af8c0001c31f0ef820003029f17f09,
    0x3c5000272a0001c3be040005027c28001f14000440ce54f140003c580027280001413e14000f8a000261cf1678a0001611f020003c30001f160003c4be180007830003e500002089ca3e0c00060cf880001c0cf83000382df28f8a,
    0x272a0003c58001f060007c18001f16000741be18000f850000605f100007c28001f140001811e29f0a0002c0ce50000f850003e2800028a3c5be14000f830000633e120001813e05f060002c61e700013927c30001f2af8a,
    0x320df020009ca0000d06f810001e14000f94000220cf16f850001409f020007c40001f10000c04fc74000b04ccebe200008027c08000306f820003e500000817c24e50000f880002424f180003c33e11f10000246e6300004037c23e14000f8a,
    0x3c48000a02f850003e20000f880007c240001017c41e240003017c2800333a000581be14001f090003005f0e7890000605f0e000241be1400068a7c580002025903c5be14000f880007c7400080114b3e2333a0004467c34000f840001c2fe3bf09,
    0x1405f0a000280be14000f880001e1000058c7ca0001710f840000609f020000c13e0400078d0003c2400078d3c48000304f81000060df0a0001853e2c00078b9cc3e14000f880001831f16000581ce55f10000f86800100678d7c2000211bf09,
    0xa02f850000c05f0a0000c0be1c0007840000a2be120003c0be100005827c080027280001c13e0c000f940002014506f819ca0000f160001c13e0c000f8b0000c08f1278b0000c0df0c0007c58001a0d3943c5800241af8e0000809f0ef840004a37e12f8b,
    0x5017c28000602f850000605f0e000241be1400028af8480014025883c5be140001827c08000304f81000060df0a0002c67c240013959c9be140001827c08000304f87000122fe120004010e55f0a78f0003019f0e0004c5663c0008017443e0b33a0006464e3c000f840001e5b31ff09,
    0x1f08000641be040013940003e10000f94000321a728f840001e240001827c08001f08000f848000b147897c20000f16000281be08001f090003404f1278b000180df040007c5800130478b9ca0001818f8e000380df10f840003229f17f09,
    0x1405f0a0003c48000a06f81000060df0a000f848000302f883c48000c0af81000140df020003c20000318f94000064df080007c10001f04000f848000b0c7897c10001f04000445663c0007019ca3e08000c8cf868001f04f84000382fc37f09,
    0x320df020003c48000f160000c1be14001f090003404f1278b0003e10000f860003e1000138e0003805f0c78e0003e08000f820007c240001043c4be08000f820003e2c0005863c5be08000f8e000220df08f820003629f17f09,
    0x272a0006023e04000f870003e1c000f950002a15f0f3950003011f02000681be04000e037c20001f2a0001c1be2272a0007c10001f040007848001008f823c48001f040005853e2c0009837c13e1c00060c7c6800110af877c10001d2bf09,
    0x7c20000b04f810003e1c000f840005025f140001412e1df080002c13e0400078b0003e10000f8b0000e20f16f840003e0c000f830001e500001017c1ce50000f830003e2c0002017c3be0c00128de4d000020cf837c20001f14f94,
    0xf840004e5000078b0003e10000f8b000160cf16f840003e200006857c08001f08000304be280008817c3be100001817c18001f100007ca0000c02f889ca0000304f850003e2c00028d7c29e2c000f9c0002217338f840000a39f28f8b,
    0x806f810002411f020007c38001f0e0008073e28000a847c1be1c0009047c08000506f810004e600019980003c0df093980003e08000f820007c240006813c4be08000f820007c240001037c3be08000f980000a13338f82000202b613998,
    0x5827c08001f100000c0be0c000f880007870000d827c466700009047c08000302f83000220f3360003ca00011043819ca0001f0a0007c28001f14000280be21f0a0007c28001f140000c51e2df0a0007ce0000708f88cce0001f14f94,
    0x4e50000f880000605f060007c40001f28000300be227280000c13e0400078b000180df040007c5800130478b9ca0001004f810003e2000030af84800110478a7c40000306f820003e2c000d857c19e2c000f9c000360b338f880000e2bc38f8b,
    0x4e500009047c08000506f810002615f060007ca000150d99b9ca0001208f810001e2c000a067c18001f160005019e2e7280007c10001f04000f848000d027897c10001f04000f848000d0278b7c10000518f980002c15f0ef820001829f29f09,
    0x3e0c0005019c880027280007c18000f14000142bc04f140004013e040008027c08001f060001c6fc240003837c38001004f810001211f04000084f844000b827c0ce440004847c10001f28000184ce5e72800080672400003837c38001728f8a,
    0x7c18001f0e0001823e04000f830001231f14000680be0df0e0001823e040003047c08001f06000445be280007857c0be0c000f820003e08000d8a7ca8000b10f877c10001f040007848000402f823c48003319f18000140df0ef82000042bc27f09,
    0xf830003e1c0003047c08001f060007ca8001102f839ca8000608f810000c11f020007c18001f2a0002c0ce567300007c10001f04000186be280005887c3be08000f820003c240008063c11e24001f180001809f06f870002029e2bf09,
    0x1405f06000280be0c000f850003e1400078a0001e14f140007c38001004f810003e1c00018df8480014053957c38001004f810003e1c000109f0880017067897c38001f0a000245fc240005023c4be1400018cf888001310f877c28003c24f8a,
    0xf140007c38000608f810003e1c000f8a0000610f14f870000a0df020001823e04000a047c18001f140003821e2cf140007c10001f04000f848000206f877c10001f04000f848000b0af823c48002119f11000040d70ef82000643df15f09,
    0x4e540002837c08000608f810001e1c000f95000080df02f870000a0df020001823e04000a047c18001f2a0003859e3a72a0007c10001f04000f848000d027897c10001f04000f848000e0a7897c10003118f8e000040df04f870002029f2bf09,
    0xf870000a0df020003c48001f0e000f848000e067897c38000f14000140be10000f870003e280003817c23e1c0002817c20000308f830003e280007849cc1e280007820007c24000f867c10000318f8e0000211b0ef820001c2df15f09,
    0x70ef810000a05f0e0007c30000f0600024abe2c000b867c18000f14000180be140005027c28001f140006409e24f140000c0be140002827c28001f14000140ce50000f86000162fe120008c91e25f0c000b06f2300007867c18000f14f94,
    0x3e0c0003047c08000608f810003e0c00199900036073393990000c11f020003c58001f060007c5800020278b7c30001f040007c10001e12000100be08f120007c10001f160003409e2df040007cc8000a06f827c30003233f09,
    0x3e0c0003047c08000608f810003e0c00090af0900002286907c0be0c0003047c08000f160007c18001f160002419e2df0c0007c10001f040007848000c207823c48001f040007c58000d0278b7c10000618f920001a35f06f860002029b17f09,
    0x7c1800030399c0003e20000f830003e2c0005013c5be0c00139400018067260007c18001f160006809e2df060003c50001204f860003e2800058d9c89e280007850003e28000e087c28000b19c9b0002009f06f850001025f16f8a,
    0x4e500002837c08000608f810003811f060007ca0000b033999ca0000f160001823e04000e047c18001f160007019e3cf160007c10001f04000f848000d0278b7c10001f04000f848000b0af823c48000918f910002211f06f820000651f17f09,
    0x605f06000141be04000f870003e1c000c8a9c70000e18f857c38000f160001823e04000e047c18001f160007c1be18f160007c10001f04000f848000d0278b7c10001f04000f8480007027897c38000919f0e000300df0ef82000604fe12f8b,
    0xa0df020003c58000f12000301be1c001f090002e04f167890003e180002817c20001f0c0001863e280009817c23e180002817c20001f0c0007c5800050678b7c30000f04000f8480010087897c1000301bf0e000180dd0cf820000629717f09,
    0x3e14000d037c08001f0e0007c28000d18f8a0000405f0ef85000340df02000681be04000f85000182df140005809e31f0a0007c10001f04000f848000e16f823c48001f04000f8480007027897c3800031bf0c000040df04f850001c31f2bf09,
    0x1f0e000681be040007890003e1c001f090000e04f12f870004e4c0002817c20001f0e000f8980005093939ca8000502f840002c0df08000f898000616f819c98000f04000f8480004027897c10000219e170000c0de0ef82000222fe12f95] = some [] := by
  decide +kernel

theorem c59_6 : mainCheck 59 7 2
    [0x1f020007c08001f0c0007c30000512f920003a11f02f860003e04000d027c18000f0e000e47000060af817c380027220006813e0c000f910000808b1f3917c08001f0c0007c88000b053917c30003e1c000081b619f0e0000448e51f25c8e,
    0x7c08001f020007c30001f0c0004c4be680010167c3be18000f810000a09f080007c3800121bc8e0002005b0ef880001e400002827c20003e20000700be20000f860007c400001023c83e18001c9b0000609f0ef860002626729f10,
    0xf810003e04000f830003e0c001f100002410f02f880003e0400199a0001e1c000f9a0002669f0e0007c28001f0a0000c5f238000f817c40001f06000f880000404f857c18001117c930000409306f870007239f12f9a,
    0x3e04000f810003e14000f850004231f22000280be1df100007c080013047890001e3c001e0f0000a2672cf810006668000f870003e68000507ccd3e04000f850003e680004026c2e668000f8f0001414b0e78f0000a2b12de0f,
    0x7c300033340009c90001f0c0007c9000190af869c90000304f810004e44000f860003e440009819c8be180005827c08000f0e0007cd0001334f870002c09f060007c880011073919c90002015c8b000080970cf870000c53c30f9a,
    0x1f0c0007c38000304f810003e18000489f0c0000406f877c30000904f810001209f020007c30000b1338c0003e07336f860001405f060007c3800101a78a0000e4df06f870001409f060003c880008033929c8800191798a0002211f0ef86000042a728f91,
    0x1f0c0007c380027220007c30001f22000101be1df0c000ccd0000a04f810003e18000f9a0002417334f860002009f020007c38001f340003c1be21f0e0009cc0001f22000280ce62722000e4c0002730f860000a33c30f91,
    0x3e180004827c080027220007c30001f220001c5ce45f0c0007c38000904f810003e18000f9a0001805f0ef860003e14000f850003e680008827c3be14000f850004e300007893c63e14001e0c000240df0cf85000402df2338c,
    0x7c38001f0c0002c13e04000f86000483df12000301be19f0e0007c40001f100007c38000f340003046668000f880003e1800030a7c4800070278d7c40000504f840001e480008017c24e4800018af868001104f867c38003c2ef92,
    0x9c90002722000641be040003027c30001f220003c34e4a7220002413e04000c837c08000604f860003e4800119d7c34e48000d817c40000f180009c600005053913c60000f0a0000c53e240001013c23e14000f8c0000408f18f850006635f1338c,
    0x3e200004827c08001f100001813e180007910002419f033910001209f020007c40000604f860004235f120006c1ce65f100007c28001f0a0009c60001b0c78c7c28001f0a0002053e240008017c43e14000f8c0000611f06f850000826718f91,
    0x1827c08002722000280be0c0005027c18001f220001c23e0e7220002413e04000f870003e1c000f9a0002408f2199a0003e14000f850004e30000d863c63e14000f850003e68000801ccd3e14000f8c0002c10f18f850001225f2338c,
    0xf880004e44000f880001229f0c0007c88001b033927c40000904f810003e200008077c30001f240004433e233340001813e0400078c0004e300002829c89e300007850003e680008017843e14000f8c000061cb18f850004431f24f91,
    0x2722000341be04000f850003e1400138c0003618f18f850001409f020004013e040005037c10001f220002833e0a722000ccd0000a06f820003e680006907c0e668000f850003e680008016c2e668000f8c000380cf18f850000e29f1338c,
    0xb02f860000604f12000040ce64000785000062df12000400be19f0a0007c40001f100005013e18001f100002604f20f880003e10000f840007c40000a813c83e10000f840004e31f120003413e21f080007cd8000f14f850000427e33f10,
    0xc817c40000602f840000c05f080003c28000715f100001e41f0a0007c300027320007c30003e32000140ce65f0c0003c48001f0c0007c48001006f863c48000f04f840003e240004037c24e6400060acc98003336f85000062be32f89,
    0x2c0be180003017c20000602f840000609f0c0000c5be24000081ccd9e29f100002413e040004827c08000c04f860000828f26000cce1e29f0c000641be04000c037c20002316f8900008062253957c20001206f840001c2791c0006c16669f08000285f238000f850003e49f13995,
    0xb02f860001e400001827c08000f140003c500027327903c50000904f810001209f020003c280002167930000a05f0cf850003e1c000f870007c400007023c83e1c000f870003e68000181ccd3e1c001f0a0001009f06f850000e30f14f9a,
    0x2c0be18000f880003e2000078a0001e280004014c11e29f100002413e040004827c08000c04f86000042cf260002814e64f20f860003e200004847c30001f34000340e669f100006023e1c000f9a0001205f1199a0007c28000f850000e24f14f9a,
    0x2c0df02000341be04000c837c08000f0a0002c4fc64000907780be14000f860001409f020007c30003e200002811e41f0c0003c40001f0c000f880000a02f877c40000306f820000c31f24000240c649f100007850000614f85000402f63278a,
    0x502f880000a05f100007c20001f080007c9000170d3997c20000904f81000320df020003c28000e13c8e0000625f0a0007c38001f0e0007cd000010399a7c38001f080007c900009073927c20001315e0e0000a0df0ef850000c25f24f9a,
    0x602f84000320df02000641be04000785000162b91c000081be21f0a0002813e040007890002011f040007c48000f2078d3c48003334000241be08000f9a0002e21f0399a000120df040007c48000a02789ccd0000b17c8d000081e526f850001229f12f9a,
    0x3e140013990003e1c000f850007c64000c817c3be140003067c080033340007c28001f34000682be073340007c10001f040007c48000d067897c10001f040007c48000f1199a7c10000315f18000140df0ef820002635f13f19,
    0xf840003e200005827c08001f08000f8800008027907c20001f10000282be04000f840002626718000140be21f08000280be0c0002827c28003e200003c69e41f100003c38000f3400004d3e1c00118a7c60000f1cf870002477e20f9a,
    0xf840001e200013920003e10000f920003e11f100001c33e04000f870003e100009899c60000f04f877c20001f0a0007c280027380004013c15f100007c28001f24000280b6173340007ce0001c0b99c7c20001f24f9a,
    0x2c13e04000f880003e0c000f830007c400002817c43e0c0006047c08000f04f810001e1c00079a0000269f0e0007c28001f0a0002474e2c000c017c2be20000f830007c400004017c2be0c001c8af858000326f87000105de20f9a,
    0xf870003e1c0001817c2800030478b00070373160009891e39f0e0007c38000304f810001626726000244f23000081a7c1be21f0e0009cb0000304f850007c580003833c73e1c0001827c28003e2c0005c0be1672c000104f22c000f86000662fe3bf16,
    0x1f0c0003c70001806f810003e18001f0e000020550af863c70000a04f810004e5c000f860003e5c0008857c13e180008027c08000504f830007c38000f870000a09f060007cb80019053929cb8002413c91000060a724f860001c25f2ff0e,
    0x1f0e0007c38000304f810000609f0a0002c4be3c000f853c7be1c000f870000609f020002421e2c001f0e0000a04f1cf870003e0c000f830007c38000e013c73e0c000f830000e273160001813e15f06000445722c000f860000c27c2bf0e,
    0x1e1c0001827c08000302f880000608f1a000244f8340005047c0be1c00078e0001205f100009ca0003e1c0001409e41f0e0002c0be200007860007c380004013c7be180007830000a25f1e000182be11f060007ca0001c0cf83000622fe1dc94,
    0x1f0e0007c38001f060007c18001117c940003a1672ef830003e1c000f880003a15f04000244f2300004017c43e1c000f88000140a7280007870000f0e78e0003e0c00060fe460001e02f830000627c180007c30003c39f0e,
    0xc0be14000f870003e1c0002827c28001f2e000240ce5df0e0000c13e040013960001e18001f16000040672cf860003e0c000f830003e5c001219ccebe0c000f830007c58000d027c3be0c000989e450001f06f860001c25f2ff16,
    0x601be040007847c08000a02f830000a11f060000c57c380007883c73e0c0005027c08001004f810000a09f060003cb80005153970002009f020000c23e08000389f870000d1cf867c08000206f820001627e1c0007c38000915c9000002117047907c18003c1af97,
    0x2c0be140005817c28000f100002414e50000489e4a0002722f880003e1c000f870002c0df0a0007c7800272d99d0003e1c0004837c28001f1e0007013e15f0e0003c20000913f160003821f08000604be5000078c7c20003e2df1d,
    0x3e10000c837c08000906f810003e100005893cc0000d02f837c2000140ef810002619f020007c20000313e0d0000639f02f840003e14000f850000a25f2e000380e675f0a0007c28000614f97000122df0ef850001225f1a0004813e11f0a0000c59e24f30f97,
    0xc837c08000308f810000605f060001423e0c0002897cb8001f100000c23e040001817c18000b0cf830001225f1e0003c23e1cf1e0002c09e280005097c20000913e0d000320a72d99d0001e1400018b9c50002724f850000626714000601ce65f0a000084e46bc1af8f,
    0x788000140df02000681be040002897c28000513e0d000060cf1af880003e100013970003e10000f970003e11f100007c10001f040007c7800020678f7c10001f040007c7800110278f9cb800221338d0002413338f820000625f1ef97,
    0x7c38001f0e0007c30001f0c0002c4f250000401386be19f0e0007c38001f100001423e140003093c80000102f877c40001f100002413e1400038acc5800160af887c38001f0c000304e62c000c017c33e200012099c58001f060000857231f2f98b,
    0x3e180002813c78000302f870001e0c000609cc58000f02f830001605f0e000140be1c000f860000627e1c0005c13e05f0c0007c28001f0a0002c4be3c000f857c40001f0a000e06e62c000f857c40001213e0b0000409f0af830003c3f32598b,
    0x3e14000d037c08000f0e0007c28002819f0e0000c11f0af870001e3c000d037c08001f0a0007c78001c071963c78001f040007c10001f1e000384be08f1e0007c10003017f0e000100df04f870000a2b912000081be09f0a0008051c27918f8f] = some [] := by
  decide +kernel

theorem c59_7 : mainCheck 59 9 1
    [0x7827c38000f04f870003e14000f85000222f31400094a1e3df0a0006c1be1c0005817c3800020678b00008279160007c30002726000480be0c001f130001e3333b3930003e14001f130003022726f850002627914000040a610f14f85000462672df13,
    0x90599b0003e1c000f870001e2c001c8b0003210f16f870000a067260000c13e140001827c28002113f130003e18000f870000c05f060001c4f830000704c8d3e1c0013960004e580001829cb3e1c001f0b0001c05f0878b000022672dc8b,
    0x1e09f0e000140ce4c0001827c28000304f85000402b9160003c74e4cf160004813e1c0001827c28000304f8500018379160009cbce6272a0007c18001f06000f060000f10f833c60001f06000804ce5800070f7c3be0c000f8c0001811f0678c000642a713e0c,
    0xf04f870000a067260002c0be1c0001033c58000413c8b0003e180007817c38001f0a0007c28001f360001853e173360004c0be0c00078c0007830000d819c89e30000f850004e58000181ccdbe14000f8c000020a72cf850006029f37396,
    0x1608f870000a06726000141be140002837c28002115f130003e18000901ccd0001204f850001e2c001c8b0001a14f1a78b0001805f06000300be0c00040c9c48001010e829cc1e240013960004e58000f027c1ce58001f0b0003815b0678b000022672dc8b,
    0x615f0e0006c1be1c0002837c28000506f8500008279160007c30001204f870001609f080002c13e10000e0de458001e093919ca8002726000300be0c001f130000a5df073930001805f06000f898000f06f879c98000313f0b0004e55f07391000462672df13,
    0xf04f870002409f0e0000c13e140001827c28002313e120004a5a7313950000a11f0e0003823e1c00078b000722c00038a7c39e2c000f830003e0c0003897c7000031d3917c18001f06000884be380003873c73e0c001f0b0001621f0678b0003031f29c8b,
    0xb047c38000306f87000180df0e000140ce4400110ae488001f0c000480e6680009027c28001204f850000627e1a0000811629f0b99a0000c05f06000180be0c000309f868000f07394ccd0000602f830000e2672c0004ce1e35f0e0007858000902f843c58002221c8b,
    0x3e18000f860003e10000f840000a27e1a000600be1df0c0007c30001104f870004e44001c910001206722f860004e5000078c00078300003817c3666c000f840003e500009047c44e50000f8c0001404f18f880002443c18f94,
    0x1f0c0007c30000602f830000c05f06000805722c0008887c23e18000f860002011f040009c90003c240002021405f0d3920001805f06000300be0c0003097c70001f073987c30000502f820000625f360007c38001f240009cace5e724000804fc35f37e12,
    0x3e18000f860002605f060009c880039220007009e29f0c0007c30000f0e000300be0c0003097c70000306f027c380033360000c23e08000f9b0000e4f336f860001e05f040007cd800010999b7c38003e2200084c3e0e722000044f833e35c91,
    0x1f0c0007c30000f0e000300be0c00108a7c70000506f067c38001f0c000300be0c00139800072600013987c30001f040007c100001173890000425f04f860003e080001097c70000402f827c38001f30000641ce45f040000454427e35c98,
    0x3e1c0002819c98001f0e0004c0ce5c00088a7ca0001d1191a7c380011033920003e1c0008019c90000315f0d0002a06724f870001a04f120003c60003c180007c30000f060004c54e240008017c3be0c000f8c0001404f18f830000227e35e0c,
    0x3e1c0007860003e0c000f83000442bc180007c1be18000a857c10001f0e0009cb800332e00098a4e5df0e0009c9800120278c0007c4c0001017c13e18000f830007c4c0009017c3be0c001f17000100a722f830006833923997,
    0x2819c98000916f870003e0c000f83000504a7120001cbce4df060003013e1c0004817c38001d02f820002229f1c000101666a72678e0000c09f0e000140ce4800098a7c7000010a78f7c43e1c000f830000425f1c0003073e1df060003c60000f0678c0002428f1de0c,
    0x1b06f870000a35f0e0009c98000c02f830007c4c0003967c1ce4c0005087c38000902f870001e30001e0c0003e18000f820003e0800088accb800091c78b9cbbe08000f820007c4c0005839c9be08000f8c0000861f0478c0001657e27e0c,
    0x3e18000f860003e14000f8500078300009037c33e14000f86000666c0005037c10001f360003c5666df0c0003c38000a06f820000625f1c0002819e41f0e0007c28001f36000ccdbe1c000f8c0001625f0a78c0000c25f37e0c,
    0x1c0be100007860000a11f060009ca8000f2a0007c1be18000f850003e20000f850007c340009013c6be200006017c18001f0a000e05e6280001027c2be18000f880007c340005873c6be20001f150000805f10f850002040f2bf0d,
    0x3e20000902cce8001902f860001e100003897cd8001710f840001e340013940003e20001f0d000180cf1af880001e1c0004817c18003e1a0002c6be1c0003813c80001f280003c73e1c000489f080000f10f840000227e35f0d,
    0x2837c30001f0e0007c38000f080000c4be500004893c3be1000078d0001405f0c0003c40003e1a0003c83e20000f870000a05f0a000f86800040278d7c38000502f850007c68000c827c3e6680002893c90001c10f84000222be35f0d,
    0x1f08000241be1c0005017c30001f080008853e6c0007847c4000050cf82000180df040007c200039173890000626728f8400066680002817c10001e1a00040d1e340002817c10003e340005c1ce53334000845be240013987c40003a35f0d,
    0x4827c18000f1a000300be0c0007880007c340007907c40000c04f86000666c0009017c18001f360005c1be1f336000280be180001817c20003e1a0000c26668f1a0003c28001f360003c53e140001899c50001f10f850002643315f0d,
    0x120df0e0003c1be1c00199a000240df0a000786800022878d0003e10000f860003e10000910cc50000f08f880003e08000f82000122e712000441be11f040007c10003e34000141e669f040000c53e24000f827c40003a35f0d,
    0xf840000c05f06000180be0c000f840004029f1c0002053c19f10f84000666c0002867c10001f080007cd8001c0a7907c20000c02f830000a05f040007cd8001d04f86ccd8000502f820004e25f1c0007c38002513c920001e40f18f840002e3b930f9b,
    0x1205f08000ccd0000c0278a0002408f14000f8d0001f0e0007c30001f0c0002c0be100011097c70001110f847c30001f0c0002c0be10001f1a0001807334f860001e0c000a0ccc5000272ef8300026279140004421e3df060001049a55f29f1a,
    0x902f840003e18000f830003e0c00098a7c70001d0999a7c18001008f820001607336000140be0800040b7cd8001f0e0007c30000502f82000122e7120003446669f0c0007c18000212f8e0000421f0cf83000222b3120003424e65f060008054e24f39f13,
    0x902f840003e18000f830003e0c00090d3ca800071678f7c18001008f820001607336000140be0800040b7cd8001f0e0007c30002724000f090000604f869c90001f060008454e240001017c33e0c001f120002c12724f830005c36713e12,
    0x180be0c0005047c28001302f830000605f08000645e628000e833c73e140008047c10000c02f830000a05f040009c4be38000f87000666c0002817c10001f360001434e4b3360003c0be08000f9b0001829f0d99b00040279220001009c30f14f820005247e34f9b,
    0x180be0c00199a0001e380001817c20001f1c000741e668f1c0004023e080006017c18000502f820000625f360005c3666df060001c2be080002817c10003e340003464e4b3340003c0be08000f8e0003c0672678e000302be24000300be1672af820004a77e34f8e,
    0x602f830000c06724000300be0c0005017c18000312f9b0003e1c000f840003e18000f840003e38000c887c33e10000f820003e08001089cc8000110af847c10001f040007c70000710f827c30002113c8a0001e21f08f82000702f314f8e,
    0x3c3800090478f0001204f1a0002c0be10001f1a0001e35f0e0004409e2c0013940001605f080007ca0000f1af870001e18000c043c78001819c8b0003609f0c0003c18001f280007033e0c001909f858000f12f830004e5b916f94] = some [] := by
  decide +kernel

theorem c59_8 : mainCheck 59 10 2
    [0x1f0c0007c30000702f840000205f08000c04fc2c000395ccdbe18000f86000120733a0003c500039140002c61e29f0c0009c90001302f840003e4800119b9c93e180009817c20001f24000303aa0733b3920007c28000f850000851f25c8a,
    0x7c30001f0c0001c0be100000817c20001313c8a0004677336f860003e180002817c38000703393000302f9140008ca4e55f0c000180be1c000c037c20003212f8c0004c55f08f86000240df08000884be300004037c0ce5df0e0008c6f238000f850001e4f914f8c,
    0x1f0c0007c3000333a000640be20001f1d0004e62722f860003e180002817c38000f0a000605f2280001027c33e140001827c3800272a000cca800160ef847c30001206f840007c740013199c9e674001f150002809f0ef850004239f31995,
    0x1f0a0007c30001202f830003e14001c8a0002611f0cf850003e18000a813c78001f0a000f858000b0278b7c28000c02f830001805f06000f858001a04f817c30000d02f870001e600005019c8ce60001f0a0002204f14f85000402732af98,
    0xf850001e18000d047c18001f0a0004c6722800078c7c300011033960004e60000f850003e600001963c53e140003017c18000602f830003c2c00068b7c3000050478f0003e60000e029ca4e6000028df85000060678a7c28003c2df0b,
    0x3e18000f860000a05f0e0003c28000519c8a000080df0cf850003e180013980002404f14000f858001511398000140df04000281be08001f0b0001a04f16f86000120df040007cc0000e02f829cc0002913f0a0002409f0ef850000e3331ff0b,
    0x3e18000f860004e44000c037c20003e22000200ce45f0c0007c30000304f870004e540019950002c1df08f860001e300007850003e30000f867c28001602f870003e30000f023c64e44001f150000211f06f85000462732af8c,
    0x611f0a000140ce44000f830003e0c00148af888001f0c0004813e14000b013c4800272c000f0b0000314f859cb00013033910001609f0a0007858000902f843c58001f06000146e6240008015c44e65f060007cb000180b3967c1800271df0b,
    0x3c30001f0a0007c18001f06000e057c44000f837c3000110339600026067220002414e5800038cf888000f18f860004e60000f850003e600002889cb3e14000f830003e600001010c73e09f06000c077c400009017c2be0c001f0b,
    0x7860003e140006017c18001f0a0006453e300001043c2be180008819cb0000602f830000c05f060007858000d16f860000611f040007c28003112f8c0000e29f04f850001e05f04000404be30000f883c73e0c000a0af8a8001402f837c28003c39f0b,
    0x3c3000120ef850000c05f06000180be0c000f0b0001a2df0c000142be100013910000c05f06000f888000802f847c30001f040007c1000211398f0000811f0f3987c10001f04000f8880010348819ccce44000489f07800070af837c10003c2df0b,
    0x240be100009017c18000602f830001205f060001067228000808740be1df060000c0be140008047c10001008f82000422731e0007c43e1333a000300be0c0002817c2800111598f0003e0cf1ef850000a05f04000e05fc440001013c61e2df060005c7be28000d83cce3e14000f98,
    0x1205f080007c28000f180007c28001f18000540be14f180005409e3c0006037c10001806f820001e60000e849cc0000a06f820003e1400018df858000d0cf827c28000502f820003e30000e067c11e30000a097c78001c0e78f7c28001f18f98,
    0x1433e1c000f850003e0c000f830000e4f9140004433e15f060005409e3c0005029c88000d02f87000222b31e0004034e59f0e78f0001e2c000f850007c2c0001813c5be14000f830007c2c0000813871e2df06000304be280007027c1be14000f98,
    0x9017c18001208f860003e1c000f870001229f24000701be15f0e0000c0be140006017c18000502f850001e60000e869cc0001f040007c100006179890000e25f0af820003e08001c0bcc48000c02f877c10000c15e09000340df04f870004227e22f98,
    0x6823e0c0004847c30000c02f830001e14000793000424df0a0005409e3c00078b000120df04000f8580005113980000611f040002423e08001c0acc78000608f82ccd1e3c0001817c18003e160002813e20f16000f898002126f850001234f26f98,
    0x1f0a0003c1be18000f870003e1400030e7c60001406f857c38002730000240be18000f850003e600009819cc3e14000f820003e08000f980001e12730f820003e0800060bcc48000712f877c10002412f99000140df0ef82000622b312f98,
    0x9cb8000102f850003605f0e0003c13e10001f170000e14f1b3970004e48000a017c38000f04f840003e480002819cbce480007860001e240019890001631f0c0003c18001f180007033e0c001f090002009f08f83000122be2f989,
    0x1817c28001f0c0007c18001f0600060566240008817c33e0c000f840002205f0e0007c20001e2e0009c94e5c000f860003e1000090bcc48000602f047c30001f060006057c440004029c8be0c001c09ccc8001002f837c20003013f17,
    0xa0df0c000141be1800078c0001e14000f8c000200cf18f850004e480005037c100033360007c90000b04789ccd8001f0e0007c38001f24000100ce5df0e0007c38001f18000380be1cf18000f8d8001336f850004025f19f17,
    0x1f080009c880005033980003e10001f110004e59f08f880000c09f0c000140ce60000f84000662732a000643be19f080007c28001f0a000f888001404f859c88001f0a0003c60000402f853c60000c13e140002a0df0af880000229e22f8c,
    0x2405f060009c88001302f830001605f06000f888000d14f849c88000604f860003e1c000f87000402cf1a000240be19f0e0007c28001f0a0007c60001404f859c88001f0a0007c6000030e78c7c2800111b38a0003005f0ef85000602be22f8c,
    0x1f100009c88000c02f830003e20001f11000220a722f880000c09f0c000300be0c000f880004624f260006409e2df100003c60001602f870003e30000f023c64e440007850003e300000813c63e14000489cc98001d10f850001837e22f8c,
    0x4e440002837c30001f0a0007c28001f180000c1be167220004023e080005037c10000502f820007c44000e863c4ce44000f870003e1c00108ecc480003113977c38001f0a0007c60000e02f873c60000314f890002e09f0af870004627e22f8c,
    0x4e440009837c38001f0a0007c28003e220000c1be167220007c20001f0c0007c20003e22000500be09f0c0007c30001f08000cc4e654000a017c13e18000f850001e300007863c60000a1338a0001005f10f850000227a22f8c,
    0x902f840003e18000f830003e0c000f8c0002605f0ef830002011f040002814e440002817c10000f300000442a0a7300007c30000502f820003e300001047c13e18000f83000222b3120006013e19f060007ce0000d1399c7c18003616f98,
    0x3017c1800140af860001805f06000280be0c0007980003a1a7300007c200027220007c20003e220001c0ce45f080007c10001f04000884be300008857c23e08000f820007c440000837c14e4400098af07800050999c7c10001f18f98,
    0x9cc00006033970002404f1e0002409e3c000f980001e14f173980003e18000f860003e20000f8c0000222730f860003e180007840003e30000b887c20000f04000044fc2c0002059c8be08000189f078001c08f820000625f30f8c,
    0x602f830001411f0a0004c0be0c00199a0004e68000d057c266680013920004e5c0002817c10001f24000500ce5e7240001c2be080002817c10001f240008cb3e1a7240003c0be08001f170000a1970b3970003e68000f87000402fe3af92,
    0x7c38001f0c0007c30000f06000484be600007077c18002722000280be14000f8700072280004829c89e28000f860000a05f0a0007c600003033917c30000502f850003e300003819cb3e18001f0a0001008f14f830000233e23c8a,
    0x3e180004817c28001f0c0003c18003e220004809e29f06000740be08000f860002c05f0e000f888000b04f869c88000b08f820001e05f040003cc00011083829cc0000f02f820003c2c0002056c11e2c0018897c70001102f857c18001f31f0b,
    0xf830001804f140007c30001f06000905f2280007869c8be0c000f870003e18000f830000427e2e0001833e1df060007c28001f0a000d05f22800058d7c3be14000f850001e300007863c60000c1399c0002005f0ef850000837914f8c,
    0x1302f830002605f060007c28001f0a0007c6000160878c7c2800272e0000c23e080007817c10003e2e0007c14e5272e0000c23e080007870007c5c0011977c38001f0a0007c60000b12f853c6000181af8a0000209f0af870004025f19f17,
    0x4c0be0c0013970000a05f0c0003c38003e2e0008cbbe1c0006017c18000302f85000666800139a0000c0df0d99a0003e08000f820007c5c000e839c94e5c000f82000182f3120002c5ce61f04000f8d0001334f870002226735f17,
    0xc21f0c0001443e1800078c0001e14000f8c0000838b18f850004e480005037c10001402f880003e480008013813e1a7240007c38001f0e0007c90001704f879cb8001f0e0007c60000e02f873c60003013f0a0002005b0ef850005229f25f17,
    0x3e140002817c30001f0e0007c28001f18000380be1cf18000240be180004817c30001f0a0007c60001c0678c7c28001f040007c100009159890001628f1ef820003e0800060bcc48000712f877c10000515c890001805f04f850001a37e16f8c,
    0x1827c30000304f860003e10000f84000502b9120001011c35f0cf840001809f0c0001813e180001837c38000a17c8e0003e140013950000e06726000f8a80016033999ca8001f08000f8a8001336f887c20002013c8d0001c3df10f84000622791df15,
    0x304f860001e280009017c18001502f830007c280007899cc1e280006027c3000060cf840000621f080004c5e64c000f850003e1c000f870007c28000e867c3ce54000f8700072380002823c73e1c001e0e000260cf1cf87000042fe2bc8e,
    0x817c20001f0c0007c30000f04f840003027e140003c1ce65f0c0001c0ce4c0005887c20000310f84000182b3260007c28001f0c000480be0c00090bf8500015073957c30000f1c000e470000b0678e7c30003c1c000781ce44f1c000204bc28f39c8e,
    0x1827c30001204f860002605f080004c0be10000c899c68001006f827c33e200006027c30003336000481be10000f9b0004675f0d99b0000a21f0c000480be20000f0a0001630f0c78a0000605f080007cd8000e10f84ccd8002c12f8f0000204f1878d7c20001f37f0a,
    0xc13e1800078a000666c0009037c20003e14000306e66cf140003013e18000c037c20001206f84000142f91c0007444e4df0c000180be1c0003017c38003e140000c34e58f14000300be1c000f9b0001619f0999b00070273180005009e30f1ef870000e2df37f0a,
    0xf06f860000a0df0c000141be180001837c38000a17c8e0003e140008837c10001f080007c20001c15e0f0001c19f04f840004e54001393000664c0002839cace4c000f840007c540009829cabe10001f13000123a726f84000302672f993,
    0x1827c30000f140007c40001f10000f850002730f880001809f0c0009ca8001206f840007c540008827c24e5400030c7c30000602f870007c28000f850003e20001f150001e31f08f88000023391a000583be11f10000044ac2fe2bf0a,
    0x140ce54000785000240cf1a0000c39e34001089e4c8000f1ef850003e18000f840003e10001089f8a8000b093957c30001f0c0000c1be08000f0a0000c29f0a0007c2000011bf150003e09f10000b04be64000f827c4000272ff0a,
    0xf06f860001e14001395000240df08000f8a8000808f867c28000304f860002011f040009cc800393200008126073373990003e1c000f870000633e140000813e19f0a0007c38003e2a0005013e1272a0007cc800130799d7c38003933f15,
    0xf850003e14000f870003e1c000f0a0001e14f140007c28001f0c0009cc0003e2a000988ce61f0a0007c3000091078f0000633c1e0003c83e11f0a0003c18003e2a0001011e1df06000f8c000070ef830000225e2bf0a,
    0x2819ca8001f0c0007c18001f06000644be58000d817c33e0c0007850003205f0e000640be1c000f0a0000c29f0a0007c30000d05399000502732600048d3e19f0a0007c18000f380006c0be19f06000e4e000010399c7c18003c29f0a,
    0x340be1c000f860003e0c000f830007c540003847c33e0c0007850003205f0e000640be1c000f0a0000c29f0a0007c30000b04f880002227c1e000204be19f0a0007c18003e2a000480ce55f06000f8c000010f3987c18003c1ff0a,
    0xf850003e140004813c80000c0e78f0007c2800040f3c53e14000f850003405f0e0009ca0003e14000040ce51f0a0003c3000030478f000162fc1e0003c63e180007830005039f160007033e0c000f940001222728f83000604fc29f0a,
    0xe06726000440ce50000f830003e0c001c990001e0df0c0003c28000602f880001609f10000f850000b14f850000a09f10000700be20001f0a0000e29f0a0007c18000f380009c93e18000f99000060b338f83000182cf39f0a,
    0x50339500022067280007c18001f060002c5f83c0007837c30000f0a000180be200005827c40003e140002c53e140002827c40001c02f880007c2800038a7c28001f060007083e2c0013927c30002318f8f0002620f1ef830001e47c1ff0a,
    0x1f0a0007c28001102f860000c05f0e0007cd800100d99b7c28001f0a000301be080008819cb8001f360005c0ce5df0a000301be080005017c38003012f8b0003e0df04f850000e21f0e0001853e580000817c39e41f0c000984ce3c000f840006829f16f9b,
    0x90278a0003e18000f830003e0c00100ae448000602f867c18001f0a0007c28001f0e000186fc280000943c6be14000f850001605f0800078a80010103849ca8001f06000385fc280003817c2be0c000689f060000c18f877c18003035f15,
    0x1823e140003047c28000f140003c38003e14000080be11f0e0007c30001f0c0002c0be10000f96000302272cf860003e180005817c20001f2c0004414e59f0c0003c18003e140003853e0c0018097cd000150ef83000182cf39f0a] = some [] := by
  decide +kernel

theorem c59_9 : mainCheck 59 12 18
    [0x1f0a0007c28001f100007c40001215e090000809606f857c40001f0a000cce8001902f870007c7400038e9c93e140009817c38000602f870000c29f1e0002c11e3df0a0007c40003e3a00098b6675f10000085fc24000f840003a29f1ff1d,
    0x1f0a0007c28001f100003c20002118f94000200df0af840003e140005077c10000f12000f04800032a7897c28002730000240e66c001f180001e0e730f850003e20001f18000080550478f7c40003e120001071625f080000850447e31e09,
    0x1f0a0007c28000b02f880001e100006097c78001210f857c20001f0a0009cc0000902f830007c60000489cce3e14000f870003e1c000c097c5000160cf877c28001f0e000f8c000062878a7c38001612f8e0000809f0ef840002653337f18,
    0x1f0a0007c28001302f870000c05f0e000504fc6000078b9ca3e14000f85000300df04000440ce5c00018c7ca0000d1b3977c28000f1e000280be1c000f8f0000409402f853c7800180cf870003e3c0010167c0be1cf1e000a04fc48000f840006233e3af8f,
    0x1f080007c28000902f830003e1000018c7c50000a0ef847c28001f0a0001843e08000f84000122fc120005c33e11f0a000340be1c0002817c10001415e090003a0df0ef850000a05f0400078c0000202f839cc0002e13f0d0001e1b336f840000825f1ff18,
    0x7c28001f0a0009cc0000302f880007c600007839cc3e14000f85000240df100003c20000318f940000205f0af840003e08000f820003e3c000d013c7be08000f820003e3c0002839ca3e08000c8cf848001f04f840000443e30f8f,
    0x3e14000f850003e1c000f87000323792400044e3e1df0a0007c2800170cf820001e1000048be4900008033947c20000f140003c70001f140002c41e38f140007c38001f140001809e29f0e0007c70001f0ef840001857c1cf8a,
    0x3e14000f850004e60000b817c38003e30000741be1df0a0007c20000f140007c20001f140001809e29f080007c10001f040000c5f8240007857c23e08000f820003e280002829cc1e28000f8e000180cf1cf82000062fe30f8a,
    0x4c0be100005067c20001202f83000666c00199b0000808f12f83ccd8000a0cf840004e4c0009017c18003e260007043e12726000180be1c0006017c3800381398c0002804f1878f7c38000306f870007c4c000e867c1ce4c001f1b0004c49f0f99b0007037337f13,
    0x7c20001f0a0007c28001f08000f8e800120799d7c20002732000601be08000f840003e640008087c24e64000f850000a05f040007cc80013033997c28000f0e0005057c4c00199a7c38002c18f890002009f08f870006233e3af99,
    0xf850004e64000f850003e1c000f99000060df0ef850000c04f1a0007c28001402f84000162f91a0005c09e35f0a0007c10001f04000f0480001073997c10001f040000c57c600005037c3be08000f890000805f0ef82000162be3af99,
    0x902f830003e14000f850003e20000f8a0000c0df0ef850002011f04000340be1c0002817c10001e300007424e60000f850003e2000068be468001504f887c28000f02f820003e280004023c53e14000f9c0001a11f0599c0000825e15f18,
    0x240be0c0002817c40001f0e0007c38002218f8a0001a0df0af870002811f0a000140be140005017c18001e300007424e60000f820003e0800040bf048000e1ef887c10001f040003057824000d037c13e1c001089f8d800050999c7c10003c13f18,
    0x7017c380027300009c98000f06000f8980001033937c18000f14000500be1800199c0003e28000f017c366700007850003e20000f8a0002410f10f850003e20001f130003e21f0a0007ce0001338f83000082be31f13,
    0x1f060007c380027320007c18001f320001483e0df0e0009cc0000d033960003e0c001f180003019f073980003e08000f820007c600005057c13e1c000f8200078240006821c4ce64001c89000301df067890000c43e31e09,
    0x3e0c000f870001605f0a0007c18000a15c920003e15f0ef830000a05f0a0003c78001f060007c78001f073980003e08000f820001429f32000282be09f0e0007c10003c120004c21e24f1e000e448000c04f837c3800071ff18,
    0x3e14000f870003e14000f870003e280004017c3be140013980003e14000a047c18001f140004009e29f0a0007c10001f04000f8c0001a06f827c38001f040007c7800040a78f7c10003013f11000040d70ef820001629f1ff18,
    0xf850002404f140007c28000f0e000c063e280004017c2be1c0013980003e14000a047c18003e300006019e39f0a0007c10001f04000f8c0000b133987c10001f04000904be640001937c2be0800030be44800272af870005025f33f18,
    0x3e1c0013980001205f0a0007c38003e30000085be15f0e0003c50000102f850003e1c000f8a000020cf14f870000a05f0a0000c23e0c000f8a000320e73078a0001e0800008bf04800140878f7c10003912f8e0000805b0ef820003235f15f18,
    0x1e09f0e000680be1c000f860001e0c001609f8c000170cf830003e14000f850001205f0e0007c5000080278a7c28001f0a0005013e1c000f8a0000a067280007c30001f1e000500be19f0a000b06f2300007867c18000f14f94,
    0x3e0c0005817c280027320007c18001f320002823e0df0c0003c78000902f850003e0c000f8f000180d70c78f0003e08000f8200078240009843c49e3c000f820003e640009017c14e64000f890000e08f12f860002024f33f18,
    0x1f0a0009cc8001f0a0007c38001f32000500ce51f0e0003019e3c000f850000605f060004461e2c0001863c5be14000f820003e08000f990002405f053990003e08001209f8c0000512f877c10000513f0b0001805f0ef82000784fc1cf99,
    0x1e140008843c50001f0e0007c38002018f8a000100570ef850001e3c000c819cc000110278c0003e3c0008013c63e14000f820003e08000f8f000080cf1ef820003e08001209f8c0000a06f877c10002217c890001638f1af820005825f14f8f,
    0xf850003e140004813c48001f0e000904fc60000c817c3be14000f850004e64000f870007c4c0008819c9be1400078f0000a05f080007c78000c073933c78000f040007c7800010678f7c10003813f150000805e0ef82000144df1ef99,
    0x7c20001f080007c18001f060006063e5c000214601be21f080007c20000502f820000a05f04000786800103478d0000a05f04000140be08000f090000618f087890003e0c00050af0b00010032939cbbe0c00120a3cb000232d3997c18003a1bf09,
    0x7c20001f080007c28001f0e000c463e38000c037c2be10000f840000a05f04000140be08001f090000405f0878d0003e140002817c10003e120003013e15f080007c38003c34000101e669f0a0003cd0000b06f827c38000e13f0d,
    0x7c20001f08000480be0c0007880007c34000f847c40001f08000ccd8001202f830007c6c0002020c0ce45f080001c11e280006813c50003e1a0001049e35f08000680be0c001f1b0003e14001a0c9c50000f20f880007424f15f0d,
    0x1f080007c200033360007c40003e360002831e35f080007c20001202f830003e2000050df848000302f887c20000c02f870002c05f0e0001057c2400038e9c8be100001837c38003e360007c28002615e0c000082cf18f880002847e1bf1b,
    0x1e10000b027c28001f0e0007c38000514f8e0000809f0ef840001605f0a0004011e240009017c30000317f090003005f0af840003e0c000f830001e7000060d7c33e0c000f830000a2be12000600be1df060007ce000333b99c0003427c2c79c,
    0x1443e140004817c18001f0e0007c38001612f8e0001c19f0af870003019f0a0005c09e3c0007817c4000261338f0003e100002817c10000502f820001c25f1c0003c73e0df0a0007c38002612f8e0003c08f1ef87000442bc1e00094c3e09f0e0001848e2fe24f8e,
    0x2887c28000902f830003e1c000f870000a2be1a0003833e15f0e0006033e14000b813c78000f02f880004c2671e0007c2000272e000140be08000f970000205b0678d9cb8001f0e0007cb8001e073977c38002215e0f0002e22728f870007868f14f97,
    0x602f870003e14000f850003e20001f12000020e724f850002207336000280be1c000c067c3800261338f0003e10000f850003e20000f97000040e72ef850000a05f04000f8900003053979c90001d19e0f000261b338f880001c29f2ff12,
    0x602f870003e14000f850001e0df0e000f8d800100d99b7c280011033970001405f0e0006033e1c001409f890001f080007c28000502f820007c6c0007039cbbe1400078f0004e3c0001827c29e3c001e0f0002e0672c78f0005033e3738f,
    0x120df0a0000c1be140005017c3800041ef870004c2671e0006c2e66df0e0007c40000306f850003e20001a09e460001a0af867c40001f040007c10000e12f8e0000e0df04f880003e080013097c70001f0e78f7c10000c1ef8c0004a65f04f880004a63320f8e,
    0xf840003e100007823c50000f0e0004869e280001016423e1c000f840000a05f0a000580be1800018bf848001a0af867c20000502f850002c05f0c000c467c24000281ccd3e10000783000062be120003c6be0c00190be45000150ef830001e5cf39f09,
    0x1f100007c40001f0e0007c38000213c980001e39f10f870003e20000a813c78000d0278f000162731e0007c20002722000140be08000f91000164272af880003e1c000f91000260a722f87000442bc1e000382be09f0e000209462b930f91,
    0xf080007c40000902f830000e04f20000405be340007887c20001f100001c13e140003827c28000f13e0c0002e21f080002c0be0c0002827c28001413e0c000040df0af880001e1c00079a0004e55f0e000e4d0000f1cf870004c57c1879a,
    0x3c20000f100005409e34000e819c90000a12f8d0003821f080003409e30000f870003e1c000789f060000102f877c20001f0a0007c280039380003c63e20000f850001e68000802ccd3e14001c9a000180b338f850000a4b93879a,
    0x3817c38000d0b3910002a04f1e0000c2be1c000589cc780004033927c3e6740007880000205f0e000340be18000909f08000130af837c40001f040007c10000d13e0c0003e09f100007c1000211598f0003c14f1ef820000639f180001cc3e1df04000805ce2be3398f,
    0x3e10000f840003e14000f850007270000e847c40001f080003c68000502f820003e340013987c40000502f820000a05f04000245be240005899cabe10000f850003e34000901ccd3e14001c9a000180b334f850000224f34f8d,
    0x3e10000f840003e0c000f830000225f1a0005013e21f060007c2000190478d0001e1c00079a0004e55f0e0007c28001f0a000444e64c0004057c43e10000f830000c29f1a0000c43e15f060007cd0000326f870001a5b91679a,
    0x7c18000502f840001e20000f8300002379380002419e35f100009c88000302f840003e0c000f91000041f336f830000605f080003c500027140004424e44f140003c28000f12f8d0003e21f0a000f850001e06f850000625f2338a,
    0x5817c18000d033970002805f080003c38002315f150000605e08f870001e34000a017c200033340007c68000328f853c68001f040007c10001f120005c41e25f040007c10001f120001829e25f04000f8d0001334f870000629f12f8d,
    0x7c18000a02f840001e20000f830003825f1a0004813e0df100009c88000302f840003e0c000f91000043d802f867c18000302f840002409f0c0007c88000f14f849c88000f0a0000c4ce28000f887c28000a1798a0001e29f0a000045fc76736f91,
    0x3c40001202f830000605f08000680be0c0001899c50000f20f880002405f060000c0be100001837c38000512f8d0003e11f10000580be1c0001837c38001017e0c0002005f08f839c9800030278c00006267140007c21e30f1a0003056630000f850004a2b939e0c,
    0x2405f06000480be0c0008873c68000f0a0003c4be34000c039ccbe14000f840003e10000a017c18000912f8d0003e20000f840002805f06000405f830000403740be19f080003c500027140004c11e29f08000f050001f02f850000e39f1b38a,
    0x7c40001f10000240ce440007850004c2bc180007443e14000f880000a05f04000ccd8002736000440e66df100007c38001f0e000245be240003897c23e20000f870000629f120002c4ce65f0e0007cd8001336f850002227e2b39b,
    0x3e14000a017c20001f0e0007c28000315e0c0000611f0af870002805f08000500be10000f85000422bc180004833e11f0a0007c10001f040007c48000e06f887c10001f040007c48000402f877c10000315f0c0001805f04f850000e28f34f89,
    0xf840003e100006027c40000f0e000e05e62800078e7c38001f08000cce0001602f860003e70000a887c33e100006017c30001602f860000c25f18000c0d3e21f080003c18001f380003c33e0c000989e45000150ef830006229f20f9c,
    0x1f080007c20001f060007c18002112f8c0000405f06f840003e10000f880003e1c00028dcc50000c04f877c20001f10000300ce4800030d7c6000110cf887c20001f060003ce0000402f85cce0002213c8a0004e59f0ef830000c26314f9c,
    0x3e1c0001857c400027300007c38001f3000078466727300003c20000a02f830003e1c00098a9c88000a0cf077c20001f040007c10003c1e0007c13e10000f820003e60000505cce3e08000f8f0000605f0ef820006059f31e0f,
    0x26067300000c2be1c000a819cc0000f1e000f078000f033963c78001f100007c40000f0af860000627c16000241ce59f100007c40000f0af860000639f180007c20000f040000c4be300001837c43e08000f8f0000815f0ef820002429f19e0f,
    0x1e1c0005817c20000b02f840002605f0c0004c4f22800078e7c38000902f840001205f08000280be2000140be45000272af870000a09f080007843e14000909f858002726f887c20000920f850000627e16000c4d4e4df08000a44f240000f830004e43915f0b,
    0x3c38000b02f840001605f080003c18003012f9a0002a1df060000c0be100001817c20000f14000e45000061a58a7c3800272c000140be14001f16000080672599c9cb0000502f850007c58000a81ccd4e58001f0a0001e19f06000805e026729c8a,
    0x2853c50000b02f840001605f080003c18003217c8a0002210f1ef830000a05f04000140be080009013c50001015f120003e1c0002817c10000b02f86000242f3120000413621f087890001605f0c000485e62400078d9ccce48000b0ae448001b02f830006256721989,
    0x3e0c0001817c200033340007c18001f34000386e669f06000140be080002817c10001f060004c4fc480006889c93e0c0002817c10000f02f820001a33e24000300be1672af820001e05f040007cd000262cf82ccd0002913f0a0001438f20f83000065f914f9a,
    0x1f0e0007c38001f0c0007c30001815f120001c35f0ef860003e1c0002827c20000c12f850004427e24000384e669f0e0003c58000502f850007c2c00048b7c23e1c000f860007c2c0004093c11e2df0c0001453e50000f830000635f35f0b,
    0x1f0c0001413e1000078b0001e0c001f0b0001004f16f830004e480002827c20001f0c000f89000040460fccd3e18000f850003e14001f12000201db053927c40001f0a000f858000b1478b7c28000c12f980000409f0af83000222be25f0b,
    0x3e140005817c20000f0e0007c2800301478c0000805f0af870001e3c00199a0003e14000f8f0000c0df0a78f0003e08000f820003e3c0001033c7be08000f820003e6800099a7c38000515c890001805f04f850000627e16f9a] = some [] := by
  decide +kernel

theorem sorted59 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 59 / 2 → Q 59 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 29 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_7 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_8 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c59_9 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol59 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 59 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 59 ≤ s * x i % (7 * 59) ∧ s * x i % (7 * 59) ≤ 6 * 59 :=
  solve_of_sorted 59 (by norm_num) (by norm_num) sorted59

theorem c89_0 : mainCheck 89 1 1
    [] = some [] := by
  decide +kernel

theorem c89_1 : mainCheck 89 2 1
    [0x1e0c000f840003a15f0c0001451e50000291cca0000b2e7947c18001f08000cd5800190f39c0007cac0009ab7c18000b0cf850002c1cf20000186ce4000078f9cfbe100009073ca0003e560000839c18f219ab0004237320000503965df107940000a36721f2b,
    0x3e04000f810001217350000303ce6c00030de4d800021b3a07c18001f020004053e140004897c5000031bf280000405f193a07c18000f0c0007c4000071de210003e05f0c0007c4000231bf280000c51f12f860002237e360002c4ce6df100008884c3a71bc9b,
    0x3c10001d06f840003a0df08000103ce940011909c68000a0b3a37c10001d06f8400066ac0002877c50003e560004d63e08000f8b0003e2c001191f1100007453a57c58001f16000f958001e10f8bcd5800181bf100000648f20f8b0007883e59f2b,
    0x3e100004827c08001f080007c4800221d38d0001a09f0cf840003e28000f840003e2400038eccb0001806f867c20000b039a70003e28001e250000209d119aa0001620f2c000148ce340006027c0be10001f25000142a74af890004235e4ff2a,
    0x7c380033520000c0be14000f870007ca40012a07c0be1c0005817c200033500007c38003e50000640be1f3500003c30001816f890007ca4000f817c30001d12f8c0007ca0000f817c3000081af9f0002e2a73ef870000436e57f29,
    0x1605f080002c0be10000f8c0003e3000028d9c78001d10f847c60000b02f8400066a00009879ce8003e500000c0e6a73500002c0be14000c889ce800251bc9d0001234b2a7967c20000f12000f940001350f8900016379240001443e1df12000106cc3be53f28] = some [] := by
  decide +kernel

theorem c89_2 : mainCheck 89 3 1
    [0xf020007c1800030cf84000361df0c0008877254000d827c08001f06000182be280009083cc8001321e190003609f02000282be100002063cc800221dc950002431f14f830004e880007a20001a11f0d3a20003c500011a23ca000113dc94,
    0x1e040007830001615f080003ca00039280005c1be040003057c580005093a30000a1df16000846f860000f820004e680005067c48003e340007c4be0c0013a50007c680004049d2ce68001f1400020a274a7940003047e35c94,
    0xf020007c18000b0af840002215f18000847724c0003191c9be04000f83000161274a0002c33e2c00098de4a0001f040009cd000050cf850007c68000c079ce3e0c0013a30007c680003049d1ce68001ca30000e1cf273a30002643927f1a,
    0x1e04000f830002819f0e0006833e2400108ecc8000100a7147c08001f060007c20000d0c79400044379220003019e51f020007c20001b0ef890003e80000a847c1ce800013a20003e80000b859d34e800019a20001e25f193a2000185b928fa0,
    0x1f020007c08000b0af8600066a80013aa000060f354f810003e04000f840001018f28000c87f250000b847c10001f080005043e1400018f7d00000f02f820001e3400198d0003016744f84000723400018d3ca8000655c95,
    0xf810003e04000f860003e1800110df8e8000204c869cebe04000f810000621f080003cb0003c2c0002c09e65f040009ce000130ef890007c70000d097c23e08000f860007c700003a67c34e70001f160000a14f2cf860002437e39e16,
    0xf810003e040002877c48000b0af87000124bc2c0003cc3e05f060007c08001f080006c3be24000fa00002011f033a00003e100006057c5800192998d0000e29f08f830001615f0e0007d0000070ef849d0000091bf150003a2cf32798000605fc30fa0,
    0x7c08001f020009d00001b0ef890003e8000040c7c0ce80000f810002e21f0c0003cb8003c2e0007031e5df060003c2000060af88000463792a0007c0be10000b057c30001f400003c43e10000f970002a29f127970002641f41e17,
    0x7c08001f02000382be2c0006057c5800112b98d0001e65f02f830003e040006057c40000f2c000f0b0000214f8b7c18000f080007433e2000010ee4a0001f02f840001e15f1000048766340005073c9be10001f160001a54f1a7960001c91f41e16,
    0xf810003e040000837c10001f100007cf000010539e7c08001f02000041be08000f870003e780000829cf3e040003027c20001f0e0004c6fc680003027c0be1c0007850001e880010a27c280039440003c3be14001f1d,
    0x1e10000f830003e0c000a067c38000f3e00080fbe10000f850002809f020007c2800131b98f0003e31f080007c18001f0a000cc6f2440006017c13e0c000f8a000063b31e0003833e29f060002c778440000877c53e14001f1b] = some [] := by
  decide +kernel

theorem c89_3 : mainCheck 89 4 1
    [0x1e080001837c58000606f8b0001211f16000a09723400030f9d2be080005857c1800030af830001e40001e100001e11f040003cc0001a08f870003e600005033c89e600002847c40001f3000084d9e34f30000f880001b08f8b3c80001f33e10,
    0xf810003e04000f830000615f0c0007cc0000a0cf837c08001f020007c18000c0af840007c540005047c1be040008847c58000f1a000e468001f040002c33e10001f150002211f067950007c3400078d3c7800391bc8f] = some [] := by
  decide +kernel

theorem c89_4 : mainCheck 89 5 1
    [0x7810000611f040000c23e08000f8b0000c43e22000645be040013a50004e88000f8b0007c88000c8b7c08001f0c0007c30001f240004011e49f0c0007c30001f240000411e49f0c000306f85c000f8c0006835f4bf22,
    0x2746000180be080001897c2800030cf850007c8c000c057c14e8c0003017c10000912f850000619f0a0003c900010027920003e1c000f87000503be22000080be09f0e0003c2000101cf930001e21f08000246f258000d867c20003622f92] = some [] := by
  decide +kernel

theorem c89_5 : mainCheck 89 6 1
    [0x7059ab0002608f1a0007c50001f140004c87c34000f810000611f040000c23e0800078c0005c37e1c0002011e5df180009ce8000506f860007c740006989cfce74000f8a0007c74000f877c13e28001013e4a8001f18f8b0005435f3df1d,
    0x3e1c0003017c30000602f860001e0c00030ff87000170ef830001605f040002c0be08000f870000c3fe1c0007843e1c0007900001a11f0a0007c80000b04f853c80000d08f850003c340001047809e34001311e4d000120939a7c18001f21f0d,
    0x100339e0001204f1c0007c48000f06000048fc38000d867c18000f1a0002c0be080002847c40003e1a0007409e48f1a0002c0be08000e047c28003e1a000440ce74000f890001247e1c0006023e15f12000309f248000d867c18003e1bf1d,
    0x1f0a0009ce000060cf810003e14001f1c0000e7a74af850002011f020004023e04000f850002438f220003021e51f140003c10001606f840003c3400068d7c10001606f840003c3b32c000041be19f0400014972440006847c2be28000f8f,
    0x3e2c0009037c48000f1a0007c58003e1a00030a9e3df160009ce8000502f860003e2c001f1d0000204f2cf8b0003e10000f840007c7400139f7c20001f08000f86800150e78f7c20001822f9b0004c89f08f8b000023fe1af9f] = some [] := by
  decide +kernel

theorem c89_6 : mainCheck 89 7 1
    [0xf810003e040007980000209f14000f8c00009287987c08001f02000401ce6c000797000785c0007153cbbe04000f840003e1000068d3c80000102f8b7c40001f08000f8c00004047989cdbe10000f970001208f20f88000166be31e17,
    0x1f080002c13e040007990003e10001f190000e05f10f840003e14000e077c08001f080001474e480002817c4be14000c017c30001f0a000247f858000f817c53e140001827c18003e3200080ebe2a74c0002083e48000d857c53e10000f8d] = some [] := by
  decide +kernel

theorem c89_7 : mainCheck 89 8 1
    [0x3e0c0003047c08000608f810003e0c00030ef900001802f897c18000608f810000c11f020007c1800091c798000467a746f830003e08000f820003c5800082c3cb0001f04000147ce6c0013a59d03e0800028ee4c0001b10f820000c36737f16] = some [] := by
  decide +kernel

theorem c89_8 : mainCheck 89 9 1
    [0x1f020007c08000604f850000c09f0a0007898000d26f8a0003e040003027c28000604f85000423df3e0007c48001f060007c1800061be120003230f24f810003e0c00030df8e8001b16f837c3000101af920004899f18f86000404331ff13,
    0x405f080007c48001f12000341be1400108e7ca8000c067947c48001606f81000140df020009ce0003c380000c09a5734e0007c10001f040003cb0001d1339f7c10001f04000906f8480007143c93e08001f160002616738f820000c37c25f27] = some [] := by
  decide +kernel

theorem c89_9 : mainCheck 89 10 1
    [0xf020007c48000904f860001e1c000a11e47000150ef810003e240003023c78000d04f8c000584391e0007c400027360001413e10000f9b0001c4cf20f890000a09f080007cd800071539b9d1800291be0e000080970cf870006235f27f23,
    0xa06734000641be04000c837c08000f0a000e478000306f0b7c28001f100007c40000c04f8b0001043e580003023e09f100007c40000306f820003e480006847c63e200007940003e480003037c63e20001f0f0000409f06f85000145391ef92] = some [] := by
  decide +kernel

theorem c89_10 : mainCheck 89 11 1
    [0x3e04000f810003e18000f86000503f91a000301be19f020007c08000504f840001e38001e0e0000e48f1cf810001e640002827c20001f320002c43e04f320007c30001f32000505be31f0c000f87000033c78e7c30001f33e0e,
    0xf810003e040004827c30000904f86000604391a0007c0be20000f8100066a40003027c30001f520007c38001f0a0007c2800393a0007c0be20000f850001e88000606cd4be14001f1d0000a0e73af850002035f53c9d,
    0x7c08001f020007c20001f08000c07783c0005997c0be30000f810000c19f0a0001833e1400140ee4e8000f0b39d7c08000604f89000040a73a000646f274000d839d13e04000f840003c400007843c80000c1af8f0003e2df08f8c000083b91bf10] = some [] := by
  decide +kernel

theorem c89_11 : mainCheck 89 12 1
    [0xc037c08000f08f810001405f060001423e0c00030ff0680033547947c18000f1c0003cb8000504f830007c380009013c71e5c0008027c08002744000f8700007033a23c70000206f820003e5c000e827c29e5c001f220000c327493a20000c3b352f97,
    0x341be040006837c08001f0a0007c2800141b993000300673af850001409f020004013e040013a200072880019abcd4ce880008027c08000a06f820003c380004013cb1e38000f850000e4332600038c1e5df0a000f910000c0cf859d10003253f0e,
    0xa05f0e000140be1c0001813cb8000f08000906be98000f880003e240005827c08001f120007cf000052539e7c48000f1e0007c48001f1e000301be19f120003c60001f1e0009d23e3000030df080001718f840003039f3cf8f,
    0x502f870000a05f0e0007c60000f080005873e78000f880004e980009867c08001704f890003e980005813c6ce9800078f0001209f0a0007c7800171478d3c78001f180007c7800170a7977c60000c20f8d000022cf1af840004439f4cf8f,
    0xf84000120df02000241be04000f84000143fe1c0006c0be0df180004c33e040005857c08001f080003c80001c027907c60000302f83000280a748000306fc380019ac7c5be1c0019a70001e9c000b827c3e69c001f100001809f099a70000244f207a7,
    0xc0a7c08001f0e0007c28001f0a0001c91e400009817c63e14000f840004e94000f840007c94000f880003e1c000f840001439f2e000043be31f080007c28001e3a000542ce74000211f880000a0cf857c20003e4bf1d,
    0x3e0c0002817c28000502f850003e0c000a0df0a800130939e7c18001004f810001e5c000f830003e5c0007977c18001004f810001211f040007870000a0cf813c70000908f820003e5c0006997c61e5c00060d7ca8002434f897c18003c39f0e,
    0xf880003e200001817c50000c047910007c7400040a9d2be20000f880000605f14000cd50003e4a00024166a9f100003c38001f18000f8e8001b10f870003e30000191f870001f18f870003ea8000f85000403b955f1d] = some [] := by
  decide +kernel

theorem c89_12 : mainCheck 89 13 1
    [0x3e1c000f870000e05f160000c11e44000290f868001e087977c38001f0e000141be2400078c000123f9240003cc3e3000139c0000609f0a0007ce0002738f870000609f0a0007ce0000304f859ce000041fc91000220734ef8c0000a43e1af9c,
    0xf870003e1c0001827c28001f18000706be540001887c63e1c000f870002805f160005009e4400050ef86800060a7917c38001f060007c1800021df0d0000228f06f870003e0c0001907c70000f1cf837c4800392fc910000c41f18f890005885f1d991,
    0x3e1c000f870001214f2a0007c60003e1a0007859e65f0e0007c38000c0878e0000604f26000f86800131739a7c38001f120007c4800021df1b0002215e12f870001e0c00038f7c7000120531d7c1800112199d0002204f20f830002647c27f0d,
    0x7c38001f0e0007c18001f06000307fc340001053c1be1c000f870001805f100003c60000a1bc920003e09f180003c70000e02f8a0003e380007137c11e38000f830003e38000b823c73e2400028ff0c0001f04f8c0004053e36f8e,
    0xa08f850001419f080009d10000b02f840007c88000f870003e2c0004817c30001f16000686f84c0002863cb3e2c000f820003e0800130d7c70001106f8b7c10001f04000f9100009227927c10000c1fe120003010f2cf820000cac72df29,
    0x1819f0a000440be2c0004817c30000d02f850003ca4000f870003e100001817c28001f08000f09800034c7937c20001f040007c1000061df0d0001025f08f820003e08000f220000e367440007c980018087937c10002e53f22] = some [] := by
  decide +kernel

theorem c89_13 : mainCheck 89 14 1
    [0x241669c00078c0000609f0a0000c13e1400018df0c00006033a07c60000508f870001211f0e0003c880039220006c23e1cf220007c18001f06000246f860000f837c60001f060003c6be6800078e7c1be24001f110003610f22f890002c35f35c91,
    0xa0673e000248be1c000f830003e0c00038d9c7800043531c7c3be240006027c38000902f870001a05f14000c487c7c00020dc95669df100001813e1c0007980007860000d817c41e60000f830000637e3e0000413e1df120003c90000f067920002440f1de12,
    0x1f06000240be140004817c28001f060005097c7c0013a27c3800130339f0001205f160007c1800061ff1f0003e0df0e000cd38000f02f820003e9c0006857c4669c0007817c10000f1a00080d1e3400008ff94800080af8b7c18003c30f8d,
    0x1f060007c60000502f870003e0c00068ecce8001718f860003e300004817c38001f060001874e3c0007837c30000f1a0003c0be08000f8d0000204f1af8c0004e94000f8d0000c96734000cd280005053a57c18000f1af9a,
    0xa02f860001405f0c0003c60000f0a000f898000f06f850001e640005037c10000f02f890007c640006828d01e640005037c10000f02f890007c64000e0acd39e6400028e9d10003e260007c3800051fc8e0000a44f1ef850001e84f1df13] = some [] := by
  decide +kernel

theorem c89_14 : mainCheck 89 15 1
    [0x506f890001229f0a000180be0c0003017c18001e22000240be28f220003043e1400139d000060df0a00078b8001f0c0007c10001f04000246e6840012a07c43e10000f820007c7400080c7c1be0800100df90800140af827c20003a2ff11,
    0x3e100009017c28001202f850003e1000068dcca800273cf84000180df04000301be08000f840000a3b92c0000819e19f160009ce8000502f820007c74000588cd4ce740002817c10000f240003ca9e4800100de4a8001f04f8b0000c3792cf92] = some [] := by
  decide +kernel

theorem c89_15 : mainCheck 89 16 1
    [0x1f0a0007c28000902796000281df14000f88000050a7907c58001f0a0005c39e440002817c50003e20000743ce81f0a0007c48001f120004c7723c0008877c53e140007830004c35f220007c3000131b99d000023a740f830007857c41f10,
    0x7c20000d06f850001a0df0a0007c2000311df2c000021df0af840002215f0c0009ce0001f080007ce000160af849ce0001f040007c10001e2c00094d1e58000f820003e70000903cd3be0800110df090000c04f817c20003935f16,
    0x1802f830000411f0a000180be0c0001817c1800031df100000405f133a07c18002738000180be0c0001817c18001f380007c0be1e7380007c10001f04000f8b00001139a77c10001f04000f8b000030a7967c1000011bc9b0002413356f820003041f39f16,
    0x1404f20000443be140005847c28000f06000986be44000f860003e2c000f8b0003205f18000f8b00011027967c58001f160009ce8003e2c000208ce75f160003c4800211cf910004e6df120007ce8001712f83000607cf3bf16,
    0x3e280001847c30000f220007c50001f220002c23e28f220009ce0000308f860003e28000f9c0004e85f140007c38001f0e0007ce0000f02f8c9d08001f0e0007c880005027917c3800301df0f0004c6df14f870004e35f44f91] = some [] := by
  decide +kernel

theorem c89_16 : mainCheck 89 17 1
    [0x1e280005017c58001f120007c4800301bf0f0001e51f140002c0be2c0001837c38000306f8700014439260000473e1df140009cf8001206f840007c7c0008827c24e7c000f890007c7c0013a47c48003c1de180000e52744f890001aaf931f1f,
    0x1e09f160004813e2c0009817c48001302f890000634f4c0000814e6b350f8b0001809f160009d28000604f890003e9400008188f3e2674a0000c23e2c0007940003c3c0005913c59e3c0001817c48001f4a0004413e2674a0007ca0000f127973ca0001f4bf0f,
    0x3e2c0002819cf8001f0e0007c3800281cf950001c59f16f870001e14000f8b0000205f080007878000b1ef850001605f060002c0be0c00088dcd10001f140007c38003c520005823e2df0e0009d480005099a97c38002759f0f,
    0x50339f0000c11f160007c18001f060002073e40000c817c33e0c0007850003205f0e000640be1c001f0f0003e28000a017c30001402f860007c3c0003247c33e14000f830001e9800078b7c33e0c001ca60000207352f830002e40f4df0f,
    0x16033a4000220673c0007c18001f060004c87c90000f887c58000f0a000640ce90000781cd38003e1e0006c53e140001843c800003087940007c3c000d8a7c28001f060000c6be4000139c7c5800311af940003822742f830001440f4df0f] = some [] := by
  decide +kernel

theorem c89_17 : mainCheck 89 18 1
    [0x4c0be2400078a0002405f100009d2800334a0004d53e280001837c3800273a000600be1c001f1d0001a55f1339d0000c05f0e000300be1c001c0ecc88001002f837c50000706f870007c74000b047c44e74001f25000184b3553a500018673239a5] = some [] := by
  decide +kernel

theorem c89_18 : mainCheck 89 19 2
    [0xf850003e14000f830003e0c00180df0d8000b30f8a7c28001f0a0000c13e1c00079200078480007193c93e1400078e0000a05f04000f870000a207977c28001f06000f87000090678e7c30001f240001009c49f04f830000e3fc25f0e,
    0x7c48001f12000480be2000078d00078340007977c49e34000f890004e940001817c20003e4a000240e6a9f120003c50000d0278f0003838f1e0003ca3e280001813ca0003e4a0009ce3e28001f0d0001648f2c78d0000e3fc1bf25,
    0xf890003e24000f8a0000605f08000f9280009039aa7c48001f12000600be1c0001817c2000221de0d000382e73af890003e28000b017c38000927c910003819f14f890000e0df0e000f928000a033a57c5000071ff0d0001e51f1739d000325bc1bf25,
    0x602f8a0002c0df0a0007c60000f08000906ce40000d887c20000f12000601be080004827c58001f4c0003c93e24000c037c10000904f8b0003e9800139f7c48001f18000d074e400007823cbbe3000060dcd40001b10f840002a4fc36fa6,
    0x1f08000500be240006027c48001f080009c80000b20f880003e28000f8a0003e1000090e3c78001404f8a7c20000f0a0000c09e50001f250001e29f0a000240e69c001f250002e29f0a000f880000f08f88000043fe55390,
    0x7c18000902f890001a09f120007c1800091dc900003e0df100000c0be100001817c20001f060000c77c5800038b9d33e0c0007850002c19f14000f868001f12f850002c19f14000f8680014027107c2800121de100000204f14f88000164b957f0d] = some [] := by
  decide +kernel

theorem c89_19 : mainCheck 89 21 2
    [0x1e100003827c18000704f830003e300009137c88000304f897c20001704f890000a05f0a0007c60003c200004012e15f08000cd500014053a40007ca80007869d166a80019a70001e9c0006817c2e69c001f100002205f199a70000835f347a7,
    0x120df12000281be24000c013cb80011027970002637e3200010cbe0e740f89000120df120000c1be2400078c00078400009837c2be30000f820003e08000192f0a0001002c873ccbe18000f820000637e320003809e65f0c000f880001f04f8c000643cf47e10,
    0x241be240005017c48001f0e0007c38000a1bf150000e24f2af870001e200008019cd0000d02f86000223df34000241ce69f100003cc8000d02f860007c640007907c40001f0e000f8c80017027997c38002821f200001a4e74af870007042759f19,
    0x7c20001f080007c18001f06000887724c0004917c1be30000f84000280a748000cd3800394e000640be1334e000640ce800003017c28001e200003c21e40000f830001a47e30000745ce91f060007d38001f0f9a77c18003937f10] = some [] := by
  decide +kernel

theorem c89_20 : mainCheck 89 23 4
    [] = some [] := by
  decide +kernel

theorem c89_21 : mainCheck 89 27 18
    [] = some [] := by
  decide +kernel

theorem sorted89 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 89 / 2 → Q 89 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 44 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_7 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_8 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_9 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_10 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 13 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_11 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_12 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 15 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_13 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_14 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 17 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_15 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 18 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_16 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 19 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_17 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 21 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_18 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 23 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_19 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 27 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_20 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c89_21 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol89 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 89 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 89 ≤ s * x i % (7 * 89) ∧ s * x i % (7 * 89) ≤ 6 * 89 :=
  solve_of_sorted 89 (by norm_num) (by norm_num) sorted89

theorem c101_0 : mainCheck 101 1 1
    [] = some [] := by
  decide +kernel

theorem c101_1 : mainCheck 101 2 1
    [0xf060007c20001d0af860000a2cf2c00014a665800059a3cb3e0c000f8400066c4000c889d00003e620004d8be0c0005867c280016107920000c3e7240003c8ce8df080001449e48001f310000420e0c793cd8800331f9920000620f347963c90002725f31,
    0x7c08001f020002c2be1c0003087c6000071fc9e0003829f18f840003e0400050d7c28002740000e5000011033a07c20001f120007c4800061fc9d0003e25f020007c48000623f2e0003e18001f200001a21f133a00004c47e5fca0,
    0x1f020007c08000a0a799000262e73a000847e6640013a47c18001f020004053e1400048b7c5000251fca40000405f193a67c18000f0c0007c40000721e250003e05f0c0007c4000051f9990000c59f12f86000063fc320002c5ce75f100001084e3fc4b999,
    0x7c08001f020007c30001f140008c84e50000f827c08001f020007c30000c10f8b000424272a0007c13e04000f870001221f18000047ce480002827c0be1c000f8a0003cc0000f850001eac0011209d58000661e2b,
    0xf810003e04000f860001e2800138f9ca0001d16f8a0003e04000f860003e2c0002939ca8001d04f847c08001f0e0001863e2400028f9c98001d04f817c38002756000f158001f0a0003d58000918f897c50001c57f30,
    0x3c30000904f810003e28000f8a0000e3f32c0002011e5df0c0007c38001f0e0007c580022213910003e2df0c0007c38001f180001494e44000301cd73e1c000f8a00078ac000081743e6c0001cab0002421f18f8a000083f32df30,
    0x7c20001f0c0007c20001f140001c7e6580000827c33e10000f860003e1000068b7c48000327391000140df0ef840003e1c000f8a00078ac0009889d5be18000a087c480006253910002605f08f870003eac0009897c64eac001f30,
    0xf870003e1c0001817c28001f14000f960000f34f8d0003e1c0019ae0003e28001f2e0001225f0af870001e18000c0b7c48003e580007c0be18000e897c60003e5c0007c0be1800010ff8a0000f34f8d0000c3fe5df2c,
    0xb02f840001605f080007c60001f180001484e3c000e887c23e300005817c2000335c0001443e34001f2e00066bf35c0002c0be140002887c68002521ca00001204f2cf857c68000f12000f97000135cf89000083f9240001443e29f12000807cc47e59f2e] = some [] := by
  decide +kernel

theorem c101_2 : mainCheck 101 3 1
    [0xf830003e0c0006043c90000512792000663f3240007c10001f060000c33e100007960007258000094145be0cf2c0009d0800050af8b0007c840013a27c1800050af8a0007c84000e897c24e8c001f1600042a4f24796000603f92efa3,
    0x7c18001f06000242ceac0009057c7000321fc960003e04000f830003e100003057c48001f4c00004f983274cf830003e10000f8d0007c74000d887c6be0c000f8d0007c740008049d54e74001caa0001e30f38f8d000644f92ff1d,
    0x28b3cb0001a10f8d000021273c000482be3400190fe4b0001f020003c18000b0af840001e5c001c970000c45f12f830004e74000a057c30003e3a0007c4be0c0013ab0007c740004049d5ce74001f170001816756797000264392df1d,
    0x1f060007c1800010939e0003019f1a000c87f258000f810003e0c0005857c2000050af8700042473260006c61e4df060009ce800140cf850007c740005847c1ce740013ab0007c740005049d5ce74001cab0003e21f1b3ab000644b92ff1d,
    0x7c18001f060001c2ce740009057c68003221c960003e04000f830003e10000797000725c0001919d33e0c000f840002615f1a000cc8663c0005843ccbe0c0013aa0003e980001049d34ea8001f170002a36754797000403f92afa6,
    0x7810003e0c0002857c4000190af8c00044439280003c1be04000f830004e98000797000725c000f820001e100005077c40001f48000182be0df080009d40001f480008523e10001f1700008167507970002044f50fa4,
    0x7810001e0c0002857c4000110af8d000264392c0005c1be04000f840003e10000797000725c000f820003e10000a067c2800111fe190004e85f060003ca800392a0006034ea1f08000f0a800181b3a83cb8000f51c95,
    0x3c08001f060005033e1c000a067c3800212d992000040e73af810003e0c000f840001e5c001c970002010f2ef810003e1000079900078640003857c23e0c0005057c48001f480000423e2e74c000f8b8000a0e7963cb8001f48fa6,
    0x7810001e0c0013a20002815f0c0007d10000f0cf810001e08000f840003215f100008c7f25c000e027c08001f08000282be2c00110fe4b8001708f820001e440019910002024f22f8400072440001913cc8003023e19,
    0xf810003e04000f840002421f0c0000c7f86c0007817c18001f020007c200033600009d80000604f847c0800050cf850000a19f0a0004c7fc78000f817c18000f180003d20001e08f8c0003c600003187c60000661c98,
    0x1f020007c08000b0af840001c15f12000887f258000808786ce8df020007c08001114f840001e64001e190000208f32f810004e7c0003077c48003e3e000604ce9673e0003c30003e3e0001443e11f0c000f8c8000f18f86000643fc38fa2,
    0x1f020007c08001f0c0007c30003e3e000140be1a73e0007c0800060af8400066c40019b1000165df08f820003e2c000f8b000444392c000280be2df040007c30003e3e0005c24e88001f310000415f18f8b0002643e3df1f,
    0xf810003e040013a40000e25f0e0007d20001206f819d30001f020009ce8000f36000f0d8001c0c79b7c18000f08000182be2000118fe4b8001f02f840002c15f0c000f8e8000f10f840003c640008323cc8000f4de19,
    0x7810000c0df04000281be080002857c50003e420003c13e040013a3000140df040000c2be24001f210001e09f020003c20000f180007d18000f30f840001e200019900003821f080009c80000b20f88000423fe43990,
    0xf850000c05f040003c20001f0a000489663c000f8c7c20001f060007c18001f0a00084966440008039d33e14000f830003e28001093cc78001204f8a7c1800140cf870002243322000040be0df08000907fca00004867c53e14001f1f] = some [] := by
  decide +kernel

theorem c101_3 : mainCheck 101 4 1
    [0x3c21e58000c847c68000608f8d0000e11f1a000509f240000f810003e0c000f830001e48001c920002a0f3627920003e0c0013ab00072ac000e079d5be0c00078f000723c0001839d11e3c001e0f000341871f3ab0001247957c8f,
    0x7820001e580004867c18000a0cf880007c58000f810001615f060000c2be0c0004897c28002021c920000825f0cf82000240df0a000283be14001f160001c21f0e7960001e3c001c8f000183f364000f078000f0838f9d2000181ff32,
    0x3c08000a0af830001415f060003c98003c260006c13e040005847c18000b08f830000c11f10000447f2440003827c08001f1a0007c68003e320005821e5df1a0007c68003e320002023e0f364000f8980001087937c68001f35f32,
    0x1e080019b20000615f060003c2be2c001f3200026c9f040000c2be0c00079b0001615f1a0007cd8000f08f820003e24000f89000784c00030acd8be24000f890003e6c000d0b7c49e6c000f930001018f26f890004041f39e13,
    0xf810003e04000a037c28000f1e000e47800080678f7c08001f02000142be0c0013a30004e8c0007859d4be04000f840003e10001810e488001f040007c20001e32000041be10f32000f878000d0838f9d20003e2ff19,
    0x7c08001f02000242be0c0004877c48003e620001483e273620007c08000f320001433e24001f190003e0df040000c2be0c000c057c30003e62000201be31f040003c20003e320006c43e1000060ff900000710f84000203fe63f19,
    0x781000060df040003cd0001f120007cd0000a0cf877c08001f140000c1be08000f8900072a4000f897c08000304f830003e2800079f0003c0db1539f0000611f0a00078c80002347990003e7c00050c7c53e24001f32,
    0xf810003e04000f8c0003e30001f190000208f32f810003e040009027c38000308f870007c640003973cd0000f060003c4800181fc910003c05f060003c30000c27f170003819f06000d07be44000b8c7c30003e2ef9a,
    0x480e6c0000f8d0001e5c000f8d0007c5c0001013cbbe340001827c08000304f810001e1800048fe490000718f860001e0c000f8d0003e680009ae7c18000908f890007c5c0000823c93e0c000810f090001b18f86000506334bf17,
    0x80be380003017c10000602f820002615f0800078c000020a7980003e0c000f830003e18000411e478000904f817c18001f060007c30003e620003c93e30000f890007cc40002817c4be0c000c90cc78000208f8a7c60000f3bf18,
    0x80be38000f830003e0c000f850001e7400041a6c3ce75f060007c10001f040007c4800291ff170001631f04f890003e08000f8b0001243e2c000100be0df040007c2800091ff160000205f06f820007c740007877c5be24001f18,
    0x8817c18001102f830000c05f1c0003c50000921c8f0000c05f1cf8a0001e580003017c10000308f860007c580008012cd1e58000f890003e24001f16000185b3600007c4800091ff180000a62746f890001647c1e0007c28001e35f30,
    0x1817c500033620007c30001f0c000f988001f060007c10001f040003c68001f340007823e34000f82000281df080007cd0000708f8c3cd0001f0c0007ce0000e0cf82cd78001421c8f0001011f0cf8d000423df38f9a] = some [] := by
  decide +kernel

theorem c101_4 : mainCheck 101 5 1
    [0x1e04000f820004e980003047c38001e260000413e11f020007c10000606f8a0004e90000f120001e49f020007c30001f0c000c07f84400070d7c33e08000f860007c980008085c54ea5f0c0007d200013593a07c30003e27f12,
    0xf810003e04000f860003e1800180ff088000204f867c08001f02000441be100013a00003c4c0001b23c98000f2e000441be10000f12000065cf240007c30001f2e0006023e18f2e000f900001e06f8ccd90003e27f12,
    0xf810003e04000f8a0003e2800060ff890000c027927c50001f02000243be1800079100078440000821c8be040013a70002615f0c000f93800150af829d50000f0600078a0001f14f830003e44000f8a7c18001b55f14,
    0x3e04000f810004ea00004857c48003e500002038c81f14f810003e040003087c38002744000e51000181d3a27c08001f0c0007c30002821f120004aa674ef810001e0c000f140001a51f060003c88000f22f830004043e25e11,
    0x1f020007c08001f160007c5800281ff12000200cf02f8b0003e040009057c30002742000e50800010339f9d18001f080007c20001f520004023e067520007c20001f520009cfbe2c001f21000120df08f8d0001841f53e23,
    0x3e04000f810003411f0c0007c68001f560007c13e04000f810003411f0c0007c68001f540007c13e04000f850003e14000faa0000609f1cf850003e14000f130003615f0e000687fc700009857c38001f55f13,
    0x781000300df12000141be1c00079000078400001033c83e04000f820003e080007837c30003e4e0007c4be04000f820003e10000fa90000c12752f820003e10001f27000180df0cf820007c40000f880007043e4efab,
    0xf810003e04000a047c18000908f830001e540003a63ca8001f020007c10000d08f860003ea4000b02cd83e04000f820000a0df10000307be5c0003057c13e040008067c18001f520006023e0a752000147be94000f870004041f2ef95,
    0x1f0e0000c13e04000f830003e0c000610f898001506f8d0004e980005817c10001f0e000f930001604f8c7c38000f2e0003023e14000f97000220a74c7970003e0c000f140001c0df140008083e68000b8d7c5000313df14,
    0x3017c48000a06f81000140df020003c28003c1e0001c7be14000f820003e08000f8e000304fe240007423e09f1c0007c10001f1800078a0000f2c7940003e30000f960000c0df10f820007c3c000f8a0003043c1ff14,
    0x3017c10000304f810001609f020002823e14000f280002219f053a80000609f020002c13e040013a40007890000d829d3ce90000f830003e0c00180f7cb8001e06f8a0003e0c0002107cb8000602f837c68001f48000781be28001f14,
    0xf8a0001209f020007c18001f06000f8a00001027947c18000904f810003e1c000f870007c500001019cf3e280007950001e14000f950000804f2af850003e0c000f950001c05f06f8d0005c3fe3c0007c6be14001f28,
    0x5017c48001f1a0000c1be04000f8d0007047e280006409e71f1a000041be040000837c08000f10000189fc500001017c4be200007820003e34000fa90000ca5f04000141be18000fa90000ca5f04000e087c64000f840005841f52fab] = some [] := by
  decide +kernel

theorem c101_5 : mainCheck 101 6 1
    [0xf020007c10002740000443be18000f100000209f08f810003e080003037c4000273c0007878000d1ef810003e14000f850003045f480006834eadf040007c28003e400007434e81f0a0007cf0000706f877c28003e21f0f,
    0xf020007c60000306f820003e300005117c90003162f81000160df040003c78001f1c000f878000164f810004e8c000f8c0003e8c000f823c8ce8c0001847c28003e1e000187ce90001c94f8c0001108f8c7c70003e1efa4,
    0x3c08000908f820001211f040003c50000f2a0006453e040013a30001e4c000e087c18001f260001d1be04000f860003e18001f100001608f20f860003e18001f100004e80f20000f8a8001f12f8a000064672c795,
    0x7c08001f020007c28001f0a000187be4c0009017c53e14000f810003e08000f8a0002443e1e0000454eadf020007c10001f1800010abe4c000f077c13e04000f850004843e1e0003033e15f0400030a7c540009837c53e14001f21,
    0xf020002c23e080005847c10000f0e000f87800170ef81000120df04000241be08000f880007c3c000a887c08001f0c0007c30001f440005c14e89f0c0007c30001f440003cabe38000895e4a0001910f870003443e41f0f,
    0x7810001e400001837c10001f0e000f880001b10f81000060df040009d20001f0e0007878000f10f810003e14000f850007c400000833c83e14000f850003e900007157c2ce90000894e4a8000806f0a7c40003c3bf0f,
    0x7c08001f02000444be140001837c28001e200008101e40000f810003e08000f86000183f9360000413e19f020007c10001f08000288fc3c000f8c7c40001f08000188be90000e857c23e08000c147cc000100679b7c40001641f10,
    0x1f020007c08001408f830001e54000795000160cf2af810003e04000f820001a11f0c0005087c3c000d029d4be04000f820000a0df100000887c3c0001057c13e040008067c18001620f91000260df14f820007c54000f870003c43e40795,
    0x1302f85000140df020007c58000f0c000f180001360f860003e08000f820000a15f080007d2000070af829d20001f040001423e0c0007910000e64f220007c58001421f0f000320df14f8b0001ea80010aa7c30000154f91,
    0x280be240019b20003e30000f8c0007c4000041734966c9f180009d10003362000242be1c000fa20000e09f179b10001e3c000b057c38003e1e000580be24f1e0007c60003e1e0005851e3df1800020a3e78000f840001041f45f0f,
    0xf830003e28000c817c28001f060003c8800071e7910003e08000f820003e0c000fa30002206746f830003e08000f870005043e1e0004c23e39f040007c48001e400005c4ce80000b95f0a0001908f867c18003e40f91,
    0x1f160000c0be2400078f0003e2c001f0f0003228f1ef8b0004e840002817c30001f16000f90800030cf897c68000502f860001e0df10000f908000226685cd64e840007840007c3c0007887c20000328f9f0000c15f16f840000245f47f0f] = some [] := by
  decide +kernel

theorem c101_6 : mainCheck 101 7 1
    [0xf8e0003e34000f8d000180df120005083e780003877c6be380004827c08001f1c000481be2400078f0000a05f0478f0003e34000c067c40001f58000400e6b1f1a0006033e20000fac0002419f1cf8d0000645f3e0007c28003e36f8f] = some [] := by
  decide +kernel

theorem c101_7 : mainCheck 101 8 1
    [0xf810003e040003037c70000104f8a0003c600008303cc0001f020000c13e34000797000785c0013297c54e8c000f840003e1000050f3c80001f1cf810003e1000018f3c8000101a9829d3be10000f97000160b35e797000083cf21f18,
    0x7980003e180005827c08001f0c000f8c0001f180007c58001f100007c40003e30000340be21f1c0007c18001f060000c7be6c0001817c5be0c000f830003cc4000f8ecd8800221fc900000a09f12f83000103f631f31,
    0xcd90000304f810001e340001827c30003e640009d53e34000f850000611f020007c2800273c0007c53e14000c017c30001f0a000f118000f04f859d18000304f830001e980010267c68003e3c0007c53e14001f19,
    0x7c60001f1a0007c48001f12000187be6c0002017843e35f120007c58001f160002421e70001f190001204f32f8b0003e2c0001823c88003e320006474e81f160007c48001f4e0007013e2df12000907ce44000f830005c66722fa7,
    0xf8b0003e2c000f8a0003e28001f250000209e1af8b0003e2c0006017c38003360000f8c00002039b07c68000f180000c1be1c001f180003e11f180007c50000b1f3910002009b14f8c0003ec0000f85000424f929f18] = some [] := by
  decide +kernel

theorem c101_8 : mainCheck 101 9 1
    [0x3e04000f810001e5c0009047c18001f2e000684be2e7420007c08001f180004823e0c000991e4e8000802f8c7c58001f0a0007c2800132338f0000604f1ef8b0003e14000f970000814f2ef8c0003c500007853ca0000251e14,
    0x1f0c000cd60000f300007c30001f300004813e1b358000200be1c0007970003e18000f970002604f267970003e10000f840007cb0000484cd63e20000f840003e5c000a023cc1e5c000c91cc800005047907c40002720fa3,
    0x140be2c0005037c08000a06f810001e1400138f0000807358f850001409f020007c70001f1c0007cc0000702f897c70000f180003ca0003c28000100e4b9f180007c70003e2c0003cb3e30001f0f0000409e1cf850000e43c2938f,
    0xf840004e880005827c08001f080007d100009033a27c38001f10000342be04000f840003c5800129e3cb0001f060007c18001f44000680e6c5f100007c18003123f2c0001e71f1c000147f264000f877c7000393df16,
    0x7c200027440007c70001f08000f8b000140af8e7c20000304f810000609f020007c20003e2c000040be29f0e0004013e040006037c10001f44000040be2335a0007c70000f320003853e09f1c000e4c8001308f87000083cf32fad] = some [] := by
  decide +kernel

theorem c101_9 : mainCheck 101 10 1
    [0x3c0800160539d0004ea4000f8800078480009897c08000f140006413e14000f88000603fe260003c1be04000f8c0003e30001caf00062bdf140007c600039220005413e15f18000f0880005087927c40000f55c91] = some [] := by
  decide +kernel

theorem c101_10 : mainCheck 101 11 1
    [0x1f020007c08000504f840000a09f080007890000904e813c90001f020001413e10000791000784400192d3c8be04000f830003e0c001a10f8d800151cf8a7c40001f06000c47fc6c0000982c53e11f060007c8800180439a7c18003649f12,
    0x1f020007c08001f060007c18003e240002c09e49f100007c08000b08f820004e84001f120003c31f02000cd70000b08f820003eb8000188cd73e04000f830003eb800070a7c63e18001f21000240a742f86000223fe49ca1,
    0x7c08001f020007c50000f2a0009ca800191a79c7c08001f020007c48000b08f820003e940002829d2be04000f89000140df040007ce0000806f897c08000504f830001845f4c000341be19f14000f8a8001f0e000208523df4b395,
    0x1f0a0003cd8000304f810003e14001f1b000121735e79b0000609f020009d20001f0a000f920001908f819d20001f060007c18003e360002c11e6df060007c18000f28000cd7e6b8001e14000061cf0af83000423cf29f24] = some [] := by
  decide +kernel

theorem c101_11 : mainCheck 101 12 1
    [0x781000220a7400000413e38000f87000124bc300003c13e040009037c480027560007c38003c1e0003c13e04000f840003e10000f100001e10f200007c20001f560001813e13364000f878000b1ef877c6000393ff10,
    0x7c08001f020007c48000704f870001249f22000386ce75f020007c08001f120001c13e1c000fab0004eaf3640007c60001f18000f880000c04f8c7c08000f08000f880001004f897c20002026f8f0002008f1ef84000203cf59f32,
    0x1f0c0007c60000302f830003e18001110e578000406f8c7c30000a04f810001e64000f860007c640005813ccbe180008027c08001f18000089783c0003129d4be300001837c10003e320006c0be28f320000c9e63c000284cd63e18000f91,
    0xf890002005f0a0007c48000504f860007ca80008829d53e240013ab0003e240003827c28003e54000203ce8a7540007c60001f18000788000080af813c80000f08000f990001f10000307fc5400078c7c20001d57f10,
    0x7c48001f120007c60001f18000f880001e073aa7c48001f120004c0be2c0004857c38001f440004454e89f120004c0be2c000b057c38001f44000100be267440007c60003e20000543be05f18000e0a663c000f84000103fe64fa2,
    0xf890003e240007900001e10001f100003e20000f890000815f020002413e28000f910001406754f890001415f020001c13e14000f910004ea8f220003c60003e200009cfbe30001993cc78001718f840001247e55f10] = some [] := by
  decide +kernel

theorem c101_12 : mainCheck 101 13 1
    [0xf810003e040002827c20000504f840002643e1e000341be21f020007c08001f0a0007c28003127f0f0001e05f0e0004813e0c0009027c1800101fc950001e21f0e0007c28000b219930001409f06f850003c70000f8e0002843e1fc9c,
    0xf810003e0400139f0000a09f08000f8f800160a7917c08001f020001413e140007960007858000d817c40001f060007c18000221f0f0001e05f100007c18003e3e0004c2ce9df160007cb0001b16f8e000303fe3fe16,
    0x1f020007c08001f0a0007c28000923f0f0004eadf180007c080013047900004e74001e1d000140e73af8100066bc000f8e0003ebc0002043ce3e04000f850003ebc0001849cfbe14000f9d0000c11f1cf85000444b357e1d,
    0x3e180019af0004e80000f860003e800001829d03e180001827c0800273e0007c30003e3e0001809e69f1a0002c13e0400078e0003ebc0009af7c70001604f830007c7c0008019d34e800010917ca8000f38f8e000607cf51f26] = some [] := by
  decide +kernel

theorem c101_13 : mainCheck 101 14 1
    [0xf0e0007c70001f180003c3000011ff150001e1df0c0007c70000304f810001e34001c9a0003e35f0e0009ce8000906f8a0003e74000f8b7c1be38000f8c0003e74000b819cebe30001f1a0002431f14f8600060bfe2bc9a,
    0xc0be100007950001e700001847c18003e2a0002429e6cf2a0002813e04000f890003e24000fa50000806752f890002009f020001413e0c001f150003e1c000f890007c700002819d2be24000fa90003011f133a9000183df4bf15,
    0xf860001e1c0001827c08001f0c0007d28000f36f870000609f020009ce8001f0c0007ce80003053a47c30001f060007c18001f4a0007c6be1c000f830003e7400098e9cebe0c000990e488001b06f8d0000a3cf2efa5,
    0x273a0000c13e040005017c38000f0c0009c88001f12f860003e20000f880001c09f120007ce8000712f817c40001f100007c5800191ef960002a2df1c0003c1800121fe140001e05f06000f888001c0cf830001051f3b391,
    0x1b02f870003605f0e0007c48001f12000147fc54000396cd63e24000f8e0003e38000c047c58003e380002409e71f1c0007c70000c08f8b0007c7000098a9d03e38000f890004845f1e000600be25f1c0000c84e44000f830004c6274ff1c,
    0x1f060007c600027560007c18003e56000300be31f060004013e040008027c08001f060008893e3c000f837c48000f0e0007c60001e480007863e1c0001847c10000f3a000602ceadf0e0008c878440007837c48003e48f9d,
    0x1f0a000681be0400078e0003e1400058fe498000608f857c7000273a000681be04000f850003e740004923c9be14000f820003e08000f9d000080673af820003e0800048ff8a8000f38f8e0000a47920000151be09f180001079e43926f9d] = some [] := by
  decide +kernel

theorem c101_14 : mainCheck 101 15 1
    [0x7c38001f0e000140be38000f8c0000643c26000100ce85f1a0007c38000902f8e0004e80001f1a0003e1df1a0007c48001f12000f8d000031279a7c38000f060009487c500000817c73e0c000fa00000206640f830003887e5ff1a,
    0xf870003e1c000f830003e0c000e137ca80012127837c68001f0e0007c70000f18000247f248000f827c60001f1c000380be28001f140001e34f340007c18003e280003c51e51f12000147f860000f827c60000f63f1a,
    0xe05f160007c68001f1a0000c13e14000fa9000240b35ef8d0002409f0e0009d10000f180007d10000f30f8c0003e0c000f830003ea40003297c4e6bc000f830003e880001039d13e3400010ff888001f06f8c0004249f2bf28,
    0x180be0c0002867c48000c02f830001405f060000c83ea4000f870003e100007950003e10000f950001c16748f840003e08000f8200072640008857c23e08000f820003e540001833cabe08001f190002615f08f82000123fe51c99] = some [] := by
  decide +kernel

theorem c101_15 : mainCheck 101 16 1
    [0xc2be340002819cf8000506f850000a0df0a000107f244000f860003e1c000f870003e2c000fad0001e15f0f9ad0003e1c000f8900078480006907c4be1c000f890003eb4000802cd6be1c000f920001808f22f890001245f5be12,
    0x1d1af870001245f0e0007c18001f060001c9ce3c0002079913e35f120003013e1c0003027c38000d02f8a0002241f340002452e1273ef870000c09f0e0003cc0003c300006c0be20f300007c1800021ef9a0003e1df120003c90000f067920002440f29e12,
    0x78c0000a11f0e0009cf8001302f890007c7c000f860001809f0e0001813e1c000c017c4800071fe120001015e10f8c0003e2c000f8b00024439220002c6be2df1c0003c18003e3e000785be0c00110ff888001e16f830000c3f955f1f,
    0xc097c38000432f870004e7c0006017c48003e3e000c563e1e73e0003053e1c0001837c38000f24000f090001f180007c10001f040008c87860000b053cc3e20000f820007c7c0000829d2be20000f920001e49f04000047a643c25f1f,
    0x1f1a0007c60001f180002c0be28000f930001604f26f8c0000c05f0e0007c68000b02f850003e4c0004823c9be34000f8c0001e240006129c78001b04f890001e0c000fa00003e1800088f7d38001712f830000a51f26fa0,
    0x7c60001f1a0007c48001f120007d00000c10f8d7c48001f1a0007c60001808f8b0007c640008847c69e640002827c38000502f8b0007c640001813ccbe34000f89000504b9220006861e69f12000907ce44000f830002643e32fa0,
    0xf8d0003e34000f890001e0c000fa00003e18000f870003e1c0001813cc0001f260007c3be30000f870002c11f0a0007c980004087937c38001f1200050972440005027c2be3000160f9c88000f12f83000443df26fa0] = some [] := by
  decide +kernel

theorem c101_16 : mainCheck 101 17 1
    [0xf0c0007c60001f140003c2800301ff11000203550cf850003e300004837c40000f16000e4b0001716f860004e780001827c18001f3c0004d6ce85f180007c50001f3c0003c84e79f14000f8b0001f16f8500034c3e2fc96,
    0x7c30001f0c000180be240007850003c4731e0006c53e14000f860003e30000c817c40001f48000200ce91f0c0007c60001902f880003e6000139dcd80000602f8e0003e600004887c23e30000a10f078000714f85000084f31efb0,
    0xf850001e180005817c60001f0a0007d50001360f860000a11f100009cf0001f0a0007cf000040539e7c28001f060007c18001f540007c1be18000f830003e780003829d1be0c0014137c80001f06f8b000663de52fb0,
    0x2405f060007c28001f1a0007c28001f480007c53e140005827c20000f0c0003cc8000f320007c13e18000f880003e1400079f0003e29f0a0007c40001020f920003e21f0c000f8c8001404f8d7c4000392df23,
    0x7c6000273c0007c60000702f870003e7800090b9cf3e30000f860003e180005037c48003e3a0008cebe31f0c0007c30000602f8d0007c740004019cf4e740001857c38003e52000180e6b5f0c000c47fc64000f840006043e3af9e] = some [] := by
  decide +kernel

theorem c101_17 : mainCheck 101 18 1
    [0x3e14000f850003e1c000f870003eb40002017c3be14000f850000621f08000180be20000f1600020b0f2c0007c10001f04000248f8400001037c13e18000f820003eb40000899d13e0800060f7c80000802f877c10001f5bf16,
    0xf860003e180009033c78000f14000f8b0000f28f8a0003e18000a813cb8002756000e558000d173ab7c30000f18000180be1c000f910003e19f180003c19e50000f910001e61f180007d58002740f8a000023f355f16] = some [] := by
  decide +kernel

theorem c101_18 : mainCheck 101 19 1
    [0x7827c58000304f860003e24000f890002843926000401be2df120003013e180006027c30000f1e000f078001f140003cd8001206f840003e6c0005013ca1e6c000f890003e6c0003157c71e6c001f0f0000204b1078f7c48001f37e0f,
    0x1c0be240009077c30000612f860002605f120001897c54000f850003e2c000f8b0001e3c001e0f0002c0a756f8b0003e2c000f8d0007c680007877c5be34000f8d0007c680008817c6be2c001f0f000140cf1ef8d000483df41f1a,
    0x702f890002409f0c0009d58001302f890003eac00010288f3e1a7560003013e180006027c30000604f890001a43e540002ca9859f12f8b0000611f0c0003ca0003c280003c31e58f280000c0be24000fab0003e2e7560007878000b247893c78000f57e0f,
    0xf840003e28000f8a0003e10000f900000408f20f840002405f0e000480be1c000f840003e400007847c60000f0a0002409e500007b00001e29f0a0002c09e4c0007ab0002e29f0a000148f23c000f847c60001e20fab] = some [] := by
  decide +kernel

theorem c101_19 : mainCheck 101 20 1
    [0x180be380009817c48001f100007c40001f48000705be227480003c78001f180007c60003e1e0004019608f1ef8c0002405f1a0000c0be24001f0f0003e14000f880007c500004017c63e200007ac0003005f18f880001e69f49f0f,
    0x1302f8e0002605f120007c68001f1a000148784c00139f9d23e3400078f0001605f060002c0be0c001f0f0003c0df0c78f0002405f10000480be20001f0f0003e14000f8d00072b0000801cd63e340007ac0002410f2cf8d0000843e1fcac,
    0x4c0be2400078f0002405f1a0000c0be24001f0f0003e14000f8e0003e20000f880001a433240004c13e21f1c0007c60001f18000f87800110678f7c60001f10000f8a0000802f8c7c40002323e120003005f1cf88000264bc31f0f,
    0x3c280013033a40003804f22000500be24000f0f000163df0a0007c70001f180007c60003e280007c50001f040007c10000a21e13000220df04f8e0003e08001f140003e11f040005096644000f847c1000274bf0f] = some [] := by
  decide +kernel

theorem c101_20 : mainCheck 101 21 1
    [] = some [] := by
  decide +kernel

theorem c101_21 : mainCheck 101 22 1
    [0xf840003e10000f830003e0c0004913c78000206f857c60001f08000140be080002817c10001020fa50004e8e750f840001e6c0002817c10003e360000428e08f36f840003e0c001f1b0001e6df060000c7f8540001819d23e30001f12,
    0x7827c200027400003c48000510f8d0007c800001813c9be24000f8e0003e380002877c58001f380002409e71f1c0007c70000502f8b0003e700000819d1be380007827c5800091fc910003e11f12000907ce44000f830001a3df39f20,
    0xf880002405f060003c90001f10000f890000e32f8d3cb80027400000c0be10000f880007c80000f8b7c40000302f890003209f16000f9000002027037c4ce8000078a0007c480005117c23e28000a10e478000f28f8a000183df39f12] = some [] := by
  decide +kernel

theorem c101_22 : mainCheck 101 23 1
    [0x7c48001f120007c60001f18000887f2400001037c63e24000f89000140df0a0001413e18000711e4c8000f1739d7c4800273e0001413e18000f9f0000209f133a70003e30000f9f0004e8df18000847fc64000f880003047921f27] = some [] := by
  decide +kernel

theorem c101_23 : mainCheck 101 24 1
    [0x6177c68000702f870000e05f0e0001411e4c000610cc98001f080007c48001f120003c60000723e10000020df12f8c0003e240003037c30001f3c0004434e79f120003c7800331e0000c13e34f1e000e478002748f8c0001041f3d98f,
    0x1f180001c0be1c0003817c38001f18000308664c000f840002e09f12000140be14000f8c0000e47c200001531e65f180009cf0000502f850003e780011a0cd8ce7800078f000663c0007017c49e3c001c8f0002205f1878f0004841f3d98f,
    0x906f89000140df120006419e640008813cd800211ff190000855706f899ce8000906f89000060df120003c60003c200004c1be15f180007c10001f0400088af8500008016439e65f0c0007c10000323f190004e75f0c000f880001f04f8c000643cf4fe10] = some [] := by
  decide +kernel

theorem c101_24 : mainCheck 101 25 2
    [0x3e1c000a017c600027480007c38003e48000584be39f0e0003c40000d02f860003e1c000910ccb0000f20f880003e08000f820001c4391e0007c13e20000f820001e640002857c34e90001c990000c08f32f8b000203fe48799,
    0xf080007c40001f1c0003c38001321f0f0002a1df080007c40000904f890001e2c001c960001e05f080009cf8000502f820007c7c000e897c53e20000f8e0007c7c00058c7c13e38001f160000405f16f870001c3fe3fc96,
    0xf10000540ce78000f850003e140006947c80001f18f880001e100002817c10001f16000f898001c10f840001e5c0002817c10001e1e0003c7be10000f850007c5c0007813cc9e5c000a127cf0001504f857c58002a27f0f,
    0x7c60001f18000140be200007890007c7c000f8c7c48001f080007c20000702f860007c3c000e017c43e10000f840003e34001f0f0001415f1af840001e08000faf0000c2df04000c08fc48000d897c10001f57f0f] = some [] := by
  decide +kernel

theorem c101_25 : mainCheck 101 27 2
    [] = some [] := by
  decide +kernel

theorem c101_26 : mainCheck 101 29 4
    [] = some [] := by
  decide +kernel

theorem c101_27 : mainCheck 101 33 18
    [] = some [] := by
  decide +kernel

theorem sorted101 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 101 / 2 → Q 101 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 50 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_0 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_1 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_2 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_3 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_4 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_5 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_6 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_7 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_8 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_9 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_10 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 13 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_11 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_12 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 15 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_13 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_14 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 17 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_15 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 18 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_16 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 19 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_17 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 20 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_18 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 21 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_19 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 22 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_20 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 23 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_21 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 24 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_22 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 25 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_23 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 27 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_24 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 29 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_25 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 33 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_26 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c101_27 a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol101 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 101 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 101 ≤ s * x i % (7 * 101) ∧ s * x i % (7 * 101) ≤ 6 * 101 :=
  solve_of_sorted 101 (by norm_num) (by norm_num) sorted101

end LR7

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H2_R1.H3 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [LR7.sol13, LR7.sol31, LR7.sol59, LR7.sol89, LR7.sol101]
