import OMAStatements.S_mo_337003

namespace Sol337003

def T (A B C : ℤ) (p : ℤ × ℤ) : Prop :=
  p.1 ≤ A ∧ p.2 ≤ B ∧ C ≤ p.1 + p.2

def altSum (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => altSum g k + (-1 : ℤ) ^ k * g k

def prefSum (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => prefSum g k + g k

def tri : ℕ → ℤ
  | 0 => 0
  | k + 1 => tri k + k

def tet : ℕ → ℤ
  | 0 => 0
  | k + 1 => tet k + tri k

def colExt (g : ℕ → ℤ) (c : ℤ) : ℕ → ℤ
  | 0 => c
  | k + 1 => -(colExt g c k) - g k

def AltGood (g : ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ k₁ k₂, k₁ ≤ N → k₂ ≤ N → k₁ % 2 = k₂ % 2 → altSum g k₁ = altSum g k₂ → k₁ = k₂

def edgeX (A B _C : ℤ) (val : ℤ × ℤ → ℤ) (k : ℕ) : ℤ :=
  val (A, B - k)

def edgeC (A _B C : ℤ) (val : ℤ × ℤ → ℤ) (k : ℕ) : ℤ :=
  val (A - k, C - A + k)

def edgeY (_A B C : ℤ) (val : ℤ × ℤ → ℤ) (k : ℕ) : ℤ :=
  val (C - B + k, B)

lemma neg_one_pow_sq (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1)
          = ((-1 : ℤ) ^ k * (-1)) * ((-1 : ℤ) ^ k * (-1)) := by rw [pow_succ]
      _ = (-1 : ℤ) ^ k * (-1 : ℤ) ^ k := by ring
      _ = 1 := ih

lemma neg_one_pow_even {k : ℕ} (hk : k % 2 = 0) : (-1 : ℤ) ^ k = 1 := by
  rw [← Nat.div_add_mod k 2, hk, add_zero, pow_mul]
  norm_num

lemma neg_one_pow_odd {k : ℕ} (hk : k % 2 = 1) : (-1 : ℤ) ^ k = -1 := by
  rw [← Nat.div_add_mod k 2, hk, pow_add, pow_mul]
  norm_num

lemma abs_neg_one_pow_mul (k : ℕ) (x : ℤ) : |(-1 : ℤ) ^ k * x| = |x| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

lemma colExt_eq (g : ℕ → ℤ) (c : ℤ) (k : ℕ) :
    colExt g c k = (-1 : ℤ) ^ k * (c + altSum g k) := by
  induction k with
  | zero => simp [colExt, altSum]
  | succ k ih =>
    rw [colExt, altSum, pow_succ]
    have h1 := neg_one_pow_sq k
    calc
      -colExt g c k - g k
          = -((-1 : ℤ) ^ k * (c + altSum g k)) - ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * g k := by
        rw [ih, h1, one_mul]
      _ = (-1 : ℤ) ^ k * (-1 : ℤ) * (c + (altSum g k + (-1 : ℤ) ^ k * g k)) := by ring

lemma altSum_step1 (c : ℤ) (h : ℕ → ℤ) (k : ℕ) :
    altSum (fun j => (-1 : ℤ) ^ j * (c + h j)) k = (k : ℤ) * c + prefSum h k := by
  induction k with
  | zero => simp [altSum, prefSum]
  | succ k ih =>
    rw [altSum, ih, prefSum]
    have h1 := neg_one_pow_sq k
    push_cast
    calc
      (k : ℤ) * c + prefSum h k + (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (c + h k))
          = (k : ℤ) * c + prefSum h k + ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * (c + h k) := by ring
      _ = ((k : ℤ) + 1) * c + (prefSum h k + h k) := by rw [h1]; ring

lemma altSum_step2 (c₁ c₂ : ℤ) (h : ℕ → ℤ) (k : ℕ) :
    altSum (fun j => (-1 : ℤ) ^ j * (c₂ + (j : ℤ) * c₁ + h j)) k =
      (k : ℤ) * c₂ + tri k * c₁ + prefSum h k := by
  induction k with
  | zero => simp [altSum, prefSum, tri]
  | succ k ih =>
    rw [altSum, ih, prefSum, tri]
    have h1 := neg_one_pow_sq k
    push_cast
    calc
      (k : ℤ) * c₂ + tri k * c₁ + prefSum h k + (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (c₂ + (k : ℤ) * c₁ + h k))
          = (k : ℤ) * c₂ + tri k * c₁ + prefSum h k + ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * (c₂ + (k : ℤ) * c₁ + h k) := by ring
      _ = ((k : ℤ) + 1) * c₂ + (tri k + (k : ℤ)) * c₁ + (prefSum h k + h k) := by rw [h1]; ring

lemma altSum_step3 (m c₁ c₂ : ℤ) (h : ℕ → ℤ) (k : ℕ) :
    altSum (fun j => (-1 : ℤ) ^ j * (m + (j : ℤ) * c₂ + tri j * c₁ + h j)) k =
      (k : ℤ) * m + tri k * c₂ + tet k * c₁ + prefSum h k := by
  induction k with
  | zero => simp [altSum, prefSum, tri, tet]
  | succ k ih =>
    rw [altSum, ih, prefSum, tri, tet]
    have h1 := neg_one_pow_sq k
    push_cast
    calc
      (k : ℤ) * m + tri k * c₂ + tet k * c₁ + prefSum h k +
          (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (m + (k : ℤ) * c₂ + tri k * c₁ + h k))
          = (k : ℤ) * m + tri k * c₂ + tet k * c₁ + prefSum h k +
          ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * (m + (k : ℤ) * c₂ + tri k * c₁ + h k) := by ring
      _ = ((k : ℤ) + 1) * m + (tri k + (k : ℤ)) * c₂ + (tet k + tri k) * c₁ + (prefSum h k + h k) := by
        rw [h1]; ring

lemma tri_nonneg (k : ℕ) : 0 ≤ tri k := by
  induction k with
  | zero => simp [tri]
  | succ k ih => rw [tri]; omega

lemma tet_nonneg (k : ℕ) : 0 ≤ tet k := by
  induction k with
  | zero => simp [tet]
  | succ k ih =>
    rw [tet]
    have := tri_nonneg k
    omega

lemma tri_le_sq (k : ℕ) : tri k ≤ (k : ℤ) ^ 2 := by
  induction k with
  | zero => simp [tri]
  | succ k ih =>
    rw [tri]
    have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith

lemma tet_le_cube (k : ℕ) : tet k ≤ (k : ℤ) ^ 3 := by
  induction k with
  | zero => simp [tet]
  | succ k ih =>
    rw [tet]
    have h1 := tri_le_sq k
    have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith

lemma tri_strict_mono {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) : tri k₁ < tri k₂ := by
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    rw [tri]
    by_cases h : k₁ = k₂
    · subst h; omega
    · have := ih (by omega)
      omega

lemma tri_pos {k : ℕ} (hk : 2 ≤ k) : 1 ≤ tri k := by
  have := tri_strict_mono (k₁ := 1) (k₂ := k) (by omega) (by omega)
  simp [tri] at this
  omega

lemma altSum_abs_bound (g : ℕ → ℤ) (M : ℤ) (N : ℕ)
    (hM : ∀ j, j < N → |g j| ≤ M) {k : ℕ} (hk : k ≤ N) :
    |altSum g k| ≤ (k : ℤ) * M := by
  induction k with
  | zero => simp [altSum]
  | succ k ih =>
    rw [altSum]
    have h1 := ih (by omega)
    have h2 : |g k| ≤ M := hM k (by omega)
    have h3 : |(-1 : ℤ) ^ k * g k| ≤ M := by
      rw [abs_neg_one_pow_mul]; exact h2
    calc
      |altSum g k + (-1 : ℤ) ^ k * g k|
          ≤ |altSum g k| + |(-1 : ℤ) ^ k * g k| := abs_add_le _ _
      _ ≤ (k : ℤ) * M + M := add_le_add h1 h3
      _ = ((k + 1 : ℕ) : ℤ) * M := by push_cast; ring

lemma prefSum_abs_bound (g : ℕ → ℤ) (B : ℤ) (d : ℕ) (hB0 : 0 ≤ B)
    (hB : ∀ j, |g j| ≤ (j : ℤ) ^ d * B) (k : ℕ) :
    |prefSum g k| ≤ (k : ℤ) ^ (d + 1) * B := by
  induction k with
  | zero => simp [prefSum]
  | succ k ih =>
    rw [prefSum]
    have h1 : |g k| ≤ (k : ℤ) ^ d * B := hB k
    have hpoly : (k : ℤ) ^ (d + 1) * B + (k : ℤ) ^ d * B ≤ ((k + 1 : ℕ) : ℤ) ^ (d + 1) * B := by
      have hpow : (k : ℤ) ^ d * ((k : ℤ) + 1) ≤ ((k + 1 : ℕ) : ℤ) ^ (d + 1) := by
        push_cast
        have hle : (k : ℤ) ^ d ≤ ((k : ℤ) + 1) ^ d :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) (by omega) d
        have hpos : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
        calc
          (k : ℤ) ^ d * ((k : ℤ) + 1) ≤ ((k : ℤ) + 1) ^ d * ((k : ℤ) + 1) :=
            mul_le_mul_of_nonneg_right hle hpos
          _ = ((k : ℤ) + 1) ^ (d + 1) := by ring
      calc
        (k : ℤ) ^ (d + 1) * B + (k : ℤ) ^ d * B
            = ((k : ℤ) ^ d * ((k : ℤ) + 1)) * B := by ring
        _ ≤ ((k + 1 : ℕ) : ℤ) ^ (d + 1) * B :=
            mul_le_mul_of_nonneg_right hpow hB0
    calc
      |prefSum g k + g k| ≤ |prefSum g k| + |g k| := abs_add_le _ _
      _ ≤ (k : ℤ) ^ (d + 1) * B + (k : ℤ) ^ d * B := add_le_add ih h1
      _ ≤ ((k + 1 : ℕ) : ℤ) ^ (d + 1) * B := hpoly

lemma altSum_prepend3 (v₀ v₁ v₂ : ℤ) (w : ℕ → ℤ) (k : ℕ) :
    altSum (fun j => match j with | 0 => v₀ | 1 => v₁ | 2 => v₂ | n + 3 => w n) (k + 3) =
      v₀ - v₁ + v₂ - altSum w k := by
  induction k with
  | zero =>
    simp [altSum]
    ring
  | succ k ih =>
    rw [altSum]
    dsimp only
    rw [ih, altSum]
    have hpow : (-1 : ℤ) ^ (k + 3) = -((-1 : ℤ) ^ k) := by
      rw [pow_add]
      norm_num
    rw [hpow]
    ring

lemma altSum_append_eq {f g : ℕ → ℤ} {N : ℕ} (hfg : ∀ j, j < N → f j = g j)
    {k : ℕ} (hk : k ≤ N) : altSum f k = altSum g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [altSum, altSum, ih (by omega), hfg k (by omega)]

lemma altGood_congr {f g : ℕ → ℤ} {N : ℕ} (hfg : ∀ j, j < N → f j = g j)
    (hf : AltGood f N) : AltGood g N := by
  intro k₁ k₂ hk₁ hk₂ hpar heq
  rw [← altSum_append_eq hfg hk₁, ← altSum_append_eq hfg hk₂] at heq
  exact hf k₁ k₂ hk₁ hk₂ hpar heq

structure State where
  A : ℤ
  B : ℤ
  C : ℤ
  hABC : C ≤ A + B
  val : ℤ × ℤ → ℤ
  bound : ℤ
  hbound0 : 0 ≤ bound
  hbound : ∀ p, T A B C p → |val p| ≤ bound
  inj : ∀ p q, T A B C p → T A B C q → val p = val q → p = q
  eq0 : ∀ x y, T A B C (x, y) → T A B C (x, y - 1) → T A B C (x - 1, y) →
    val (x, y) + val (x, y - 1) + val (x - 1, y) = 0
  altX : AltGood (edgeX A B C val) ((A + B - C).toNat + 1)
  altC : AltGood (edgeC A B C val) ((A + B - C).toNat + 1)
  altY : AltGood (edgeY A B C val) ((A + B - C).toNat + 1)

def rot (p : ℤ × ℤ) : ℤ × ℤ := (p.2, -p.1 - p.2)
def rotInv (p : ℤ × ℤ) : ℤ × ℤ := (-p.1 - p.2, p.1)

lemma rot_rotInv (p : ℤ × ℤ) : rot (rotInv p) = p := by
  rcases p with ⟨x, y⟩
  simp [rot, rotInv]

lemma rotInv_rot (p : ℤ × ℤ) : rotInv (rot p) = p := by
  rcases p with ⟨x, y⟩
  ext <;> simp [rot, rotInv] <;> try ring

lemma rotInv_rotInv (p : ℤ × ℤ) : rotInv (rotInv p) = rot p := by
  rcases p with ⟨x, y⟩
  simp [rot, rotInv]

lemma T_rotInv {A B C : ℤ} {p : ℤ × ℤ} (hp : T B (-C) (-A) p) :
    T A B C (rotInv p) := by
  rcases p with ⟨u, v⟩
  rcases hp with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [rotInv] <;> omega

lemma T_rot {A B C : ℤ} {p : ℤ × ℤ} (hp : T A B C p) :
    T B (-C) (-A) (rot p) := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [rot] <;> omega

def rotState (s : State) : State where
  A := s.B
  B := -s.C
  C := -s.A
  hABC := by have := s.hABC; omega
  val := fun p => s.val (rotInv p)
  bound := s.bound
  hbound0 := s.hbound0
  hbound := fun p hp => s.hbound (rotInv p) (T_rotInv hp)
  inj := by
    intro p q hp hq heq
    have h1 := s.inj (rotInv p) (rotInv q) (T_rotInv hp) (T_rotInv hq) heq
    have h2 := congrArg rot h1
    simpa [rot_rotInv] using h2
  eq0 := by
    intro u v ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩ ⟨h3a, h3b, h3c⟩
    have e1 : T s.A s.B s.C (-u - v + 1 - 1, u) := ⟨by omega, by omega, by omega⟩
    have e2 : T s.A s.B s.C (-u - v + 1, u) := ⟨by omega, by omega, by omega⟩
    have e3 : T s.A s.B s.C (-u - v + 1, u - 1) := ⟨by omega, by omega, by omega⟩
    have hsum := s.eq0 (-u - v + 1) u e2 e3 e1
    simp only [rotInv]
    have a1 : -u - (v - 1) = -u - v + 1 := by ring
    have a2 : -(u - 1) - v = -u - v + 1 := by ring
    have a3 : -u - v + 1 - 1 = -u - v := by ring
    rw [a1, a2]
    rw [a3] at hsum
    linarith [hsum]
  altX := by
    have hlen : (s.B + -s.C - -s.A).toNat + 1 = (s.A + s.B - s.C).toNat + 1 := by
      have : s.B + -s.C - -s.A = s.A + s.B - s.C := by ring
      rw [this]
    rw [hlen]
    refine altGood_congr (f := edgeY s.A s.B s.C s.val) ?_ s.altY
    intro j _
    simp [edgeY, edgeX, rotInv]
    ring_nf
  altC := by
    have hlen : (s.B + -s.C - -s.A).toNat + 1 = (s.A + s.B - s.C).toNat + 1 := by
      have : s.B + -s.C - -s.A = s.A + s.B - s.C := by ring
      rw [this]
    rw [hlen]
    refine altGood_congr (f := edgeX s.A s.B s.C s.val) ?_ s.altX
    intro j _
    simp [edgeX, edgeC, rotInv]
    ring_nf
  altY := by
    have hlen : (s.B + -s.C - -s.A).toNat + 1 = (s.A + s.B - s.C).toNat + 1 := by
      have : s.B + -s.C - -s.A = s.A + s.B - s.C := by ring
      rw [this]
    rw [hlen]
    refine altGood_congr (f := edgeC s.A s.B s.C s.val) ?_ s.altC
    intro j _
    simp [edgeC, edgeY, rotInv]
    ring_nf

section ExpandX

def expN (s : State) : ℕ := (s.A + s.B - s.C).toNat + 1

def expM0 (s : State) (m : ℤ) : ℤ := max s.bound |m| + 1

def expG0 (s : State) (k : ℕ) : ℤ :=
  if k < expN s then s.val (s.A, s.B - k) else 0

def expA1 (s : State) : ℕ → ℤ := altSum (expG0 s)
def expA2 (s : State) : ℕ → ℤ := prefSum (expA1 s)
def expA3 (s : State) : ℕ → ℤ := prefSum (expA2 s)
def expA4 (s : State) : ℕ → ℤ := prefSum (expA3 s)

def expK (s : State) (m : ℤ) : ℤ := ((expN s + 3 : ℤ) ^ 4 + 1) * expM0 s m
def expC1 (s : State) (m : ℤ) : ℤ := 10 * expK s m + 10 * expM0 s m
def expC2 (s : State) (m : ℤ) : ℤ :=
  10 * ((expN s + 4 : ℤ) ^ 3) * expC1 s m + 10 * expK s m + 10 * expM0 s m

noncomputable def expM' (s : State) (m : ℤ) : ℤ := by
  classical
  exact if ∃ p, T s.A s.B s.C p ∧ s.val p = m then expM0 s m else m

def expG1 (s : State) (m : ℤ) : ℕ → ℤ := colExt (expG0 s) (expC1 s m)
def expG2 (s : State) (m : ℤ) : ℕ → ℤ := colExt (expG1 s m) (expC2 s m)
noncomputable def expG3 (s : State) (m : ℤ) : ℕ → ℤ := colExt (expG2 s m) (expM' s m)

noncomputable def expVal (s : State) (m : ℤ) (p : ℤ × ℤ) : ℤ :=
  if p.1 = s.A + 1 then expG1 s m (s.B - p.2).toNat
  else if p.1 = s.A + 2 then expG2 s m (s.B - p.2).toNat
  else if p.1 = s.A + 3 then expG3 s m (s.B - p.2).toNat
  else s.val p

lemma expVal_A1 (s : State) (m y : ℤ) :
    expVal s m (s.A + 1, y) = expG1 s m (s.B - y).toNat := by
  simp [expVal]

lemma expVal_A2 (s : State) (m y : ℤ) :
    expVal s m (s.A + 2, y) = expG2 s m (s.B - y).toNat := by
  simp [expVal]

lemma expVal_A3 (s : State) (m y : ℤ) :
    expVal s m (s.A + 3, y) = expG3 s m (s.B - y).toNat := by
  simp [expVal]

lemma expVal_old (s : State) (m x y : ℤ) (hx : x ≤ s.A) :
    expVal s m (x, y) = s.val (x, y) := by
  simp [expVal, show x ≠ s.A + 1 by omega, show x ≠ s.A + 2 by omega, show x ≠ s.A + 3 by omega]

lemma expN_pos (s : State) : 1 ≤ expN s := by
  unfold expN; omega

lemma expN_int (s : State) : (expN s : ℤ) = s.A + s.B - s.C + 1 := by
  unfold expN
  have h := s.hABC
  omega

lemma expM0_pos (s : State) (m : ℤ) : 1 ≤ expM0 s m := by
  unfold expM0
  have := s.hbound0
  have := abs_nonneg m
  omega

lemma expM0_gt_old (s : State) (m : ℤ) {p : ℤ × ℤ} (hp : T s.A s.B s.C p) :
    |s.val p| < expM0 s m := by
  have h := s.hbound p hp
  unfold expM0
  have := le_max_left s.bound |m|
  omega

lemma expM'_abs (s : State) (m : ℤ) : |expM' s m| ≤ expM0 s m := by
  unfold expM'
  split_ifs
  · have hm0 := expM0_pos s m
    rw [abs_of_nonneg (by omega)]
  · unfold expM0
    exact le_trans (le_max_right s.bound |m|) (by omega)

lemma expM'_not_old (s : State) (m : ℤ) {p : ℤ × ℤ} (hp : T s.A s.B s.C p) :
    s.val p ≠ expM' s m := by
  unfold expM'
  split_ifs with h
  · intro heq
    have hlt := expM0_gt_old s m hp
    have hle := le_abs_self (s.val p)
    omega
  · intro heq
    exact h ⟨p, hp, heq⟩

lemma expG0_abs (s : State) (m : ℤ) (k : ℕ) : |expG0 s k| ≤ expM0 s m := by
  unfold expG0
  split_ifs with hk
  · have hT : T s.A s.B s.C (s.A, s.B - k) := by
      refine ⟨le_rfl, by omega, ?_⟩
      have hn := expN_int s
      omega
    exact le_of_lt (expM0_gt_old s m hT)
  · simp; exact le_of_lt (expM0_pos s m)

lemma expA1_bound (s : State) (m : ℤ) (k : ℕ) : |expA1 s k| ≤ (k : ℤ) * expM0 s m :=
  altSum_abs_bound (expG0 s) (expM0 s m) k (fun j _ => expG0_abs s m j) le_rfl

lemma expA2_bound (s : State) (m : ℤ) (k : ℕ) : |expA2 s k| ≤ (k : ℤ) ^ 2 * expM0 s m := by
  unfold expA2
  exact prefSum_abs_bound (expA1 s) (expM0 s m) 1 (by have := expM0_pos s m; omega)
    (fun j => by simpa using expA1_bound s m j) k

lemma expA3_bound (s : State) (m : ℤ) (k : ℕ) : |expA3 s k| ≤ (k : ℤ) ^ 3 * expM0 s m := by
  unfold expA3
  exact prefSum_abs_bound (expA2 s) (expM0 s m) 2 (by have := expM0_pos s m; omega)
    (fun j => expA2_bound s m j) k

lemma expA4_bound (s : State) (m : ℤ) (k : ℕ) : |expA4 s k| ≤ (k : ℤ) ^ 4 * expM0 s m := by
  unfold expA4
  exact prefSum_abs_bound (expA3 s) (expM0 s m) 3 (by have := expM0_pos s m; omega)
    (fun j => expA3_bound s m j) k

lemma pow_le_four_add_one {k N : ℕ} (d : ℕ) (hd : d ≤ 4) (hk : k ≤ N + 3) :
    (k : ℤ) ^ d ≤ (N + 3 : ℤ) ^ 4 + 1 := by
  have hkz : (k : ℤ) ≤ (N + 3 : ℤ) := by exact_mod_cast hk
  have h1 : (k : ℤ) ^ d ≤ (N + 3 : ℤ) ^ d :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) hkz d
  have h2 : (N + 3 : ℤ) ^ d ≤ (N + 3 : ℤ) ^ 4 :=
    pow_le_pow_right₀ (by omega) hd
  linarith

lemma expA1_le_K (s : State) (m : ℤ) {k : ℕ} (hk : k ≤ expN s + 3) :
    |expA1 s k| ≤ expK s m := by
  have h := expA1_bound s m k
  have hm0 : 0 ≤ expM0 s m := by have := expM0_pos s m; omega
  have hk1 := pow_le_four_add_one (N := expN s) 1 (by omega) hk
  rw [pow_one] at hk1
  unfold expK
  exact le_trans h (mul_le_mul_of_nonneg_right hk1 hm0)

lemma expA2_le_K (s : State) (m : ℤ) {k : ℕ} (hk : k ≤ expN s + 3) :
    |expA2 s k| ≤ expK s m := by
  have h := expA2_bound s m k
  have hm0 : 0 ≤ expM0 s m := by have := expM0_pos s m; omega
  have hk1 := pow_le_four_add_one (N := expN s) 2 (by omega) hk
  unfold expK
  exact le_trans h (mul_le_mul_of_nonneg_right hk1 hm0)

lemma expA3_le_K (s : State) (m : ℤ) {k : ℕ} (hk : k ≤ expN s + 3) :
    |expA3 s k| ≤ expK s m := by
  have h := expA3_bound s m k
  have hm0 : 0 ≤ expM0 s m := by have := expM0_pos s m; omega
  have hk1 := pow_le_four_add_one (N := expN s) 3 (by omega) hk
  unfold expK
  exact le_trans h (mul_le_mul_of_nonneg_right hk1 hm0)

lemma expA4_le_K (s : State) (m : ℤ) {k : ℕ} (hk : k ≤ expN s + 3) :
    |expA4 s k| ≤ expK s m := by
  have h := expA4_bound s m k
  have hm0 : 0 ≤ expM0 s m := by have := expM0_pos s m; omega
  have hk1 := pow_le_four_add_one (N := expN s) 4 (by omega) hk
  unfold expK
  exact le_trans h (mul_le_mul_of_nonneg_right hk1 hm0)

lemma expG1_eq (s : State) (m : ℤ) (k : ℕ) :
    expG1 s m k = (-1 : ℤ) ^ k * (expC1 s m + expA1 s k) :=
  colExt_eq (expG0 s) (expC1 s m) k

lemma expG2_eq (s : State) (m : ℤ) (k : ℕ) :
    expG2 s m k = (-1 : ℤ) ^ k * (expC2 s m + (k : ℤ) * expC1 s m + expA2 s k) := by
  unfold expG2
  rw [colExt_eq]
  have h1 : altSum (expG1 s m) k = (k : ℤ) * expC1 s m + expA2 s k := by
    have hfun : expG1 s m = fun (j : ℕ) => (-1 : ℤ) ^ j * (expC1 s m + expA1 s j) :=
      funext (expG1_eq s m)
    rw [hfun, altSum_step1]
    rfl
  rw [h1]
  ring_nf

lemma expG3_eq (s : State) (m : ℤ) (k : ℕ) :
    expG3 s m k = (-1 : ℤ) ^ k *
      (expM' s m + (k : ℤ) * expC2 s m + tri k * expC1 s m + expA3 s k) := by
  unfold expG3
  rw [colExt_eq]
  have h1 : altSum (expG2 s m) k = (k : ℤ) * expC2 s m + tri k * expC1 s m + expA3 s k := by
    have hfun : expG2 s m = fun (j : ℕ) => (-1 : ℤ) ^ j * (expC2 s m + (j : ℤ) * expC1 s m + expA2 s j) :=
      funext (expG2_eq s m)
    rw [hfun, altSum_step2]
    rfl
  rw [h1]
  ring_nf

lemma expAltG3_eq (s : State) (m : ℤ) (k : ℕ) :
    altSum (expG3 s m) k =
      (k : ℤ) * expM' s m + tri k * expC2 s m + tet k * expC1 s m + expA4 s k := by
  have hfun : expG3 s m = fun (j : ℕ) =>
      (-1 : ℤ) ^ j * (expM' s m + (j : ℤ) * expC2 s m + tri j * expC1 s m + expA3 s j) :=
    funext (expG3_eq s m)
  rw [hfun, altSum_step3]
  rfl

lemma expN_pow_le_L3 (s : State) (a : ℤ) (ha : a ≤ 3) (d : ℕ) (hd : d ≤ 3)
    (hnn : 0 ≤ (expN s : ℤ) + a) : ((expN s : ℤ) + a) ^ d ≤ ((expN s : ℤ) + 4) ^ 3 := by
  have h1 : ((expN s : ℤ) + a) ^ d ≤ ((expN s : ℤ) + 4) ^ d :=
    pow_le_pow_left₀ hnn (by omega) d
  have h2 : ((expN s : ℤ) + 4) ^ d ≤ ((expN s : ℤ) + 4) ^ 3 :=
    pow_le_pow_right₀ (by omega) hd
  exact le_trans h1 h2

lemma expL_cubed_ge (s : State) : (64 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
  have h : (4 : ℤ) ≤ (expN s + 4 : ℤ) := by omega
  have h1 := pow_le_pow_left₀ (by norm_num) h 3
  norm_num at h1
  exact h1

lemma exp_param_bounds (s : State) (m : ℤ) :
    1 ≤ expM0 s m ∧
    expM0 s m ≤ expK s m ∧
    9 * expK s m + 9 * expM0 s m < expC1 s m ∧
    ((expN s + 4 : ℤ) ^ 3) * expC1 s m + 9 * expK s m + 9 * expM0 s m < expC2 s m := by
  have hm0 := expM0_pos s m
  have hn := expN_pos s
  have hK : expM0 s m ≤ expK s m := by
    unfold expK
    have : (1 : ℤ) ≤ (expN s + 3 : ℤ) ^ 4 + 1 := by
      have : (0 : ℤ) ≤ (expN s + 3 : ℤ) ^ 4 := by positivity
      linarith
    nlinarith
  have hc1 : 9 * expK s m + 9 * expM0 s m < expC1 s m := by
    unfold expC1; omega
  have hc2 : ((expN s + 4 : ℤ) ^ 3) * expC1 s m + 9 * expK s m + 9 * expM0 s m < expC2 s m := by
    unfold expC2
    have hL : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
      simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
    have hc1p : 0 ≤ expC1 s m := by omega
    nlinarith
  exact ⟨hm0, hK, hc1, hc2⟩

lemma expG1_abs_lb (s : State) (m : ℤ) {k : ℕ} (hk : k ≤ expN s) :
    expC1 s m - expK s m ≤ |expG1 s m k| ∧ |expG1 s m k| ≤ expC1 s m + expK s m := by
  rw [expG1_eq, abs_neg_one_pow_mul]
  have hA := expA1_le_K s m (k := k) (by omega)
  have hpb := exp_param_bounds s m
  have hc1 : 0 ≤ expC1 s m + expA1 s k := by
    have := abs_le.mp hA; omega
  rw [abs_of_nonneg hc1]
  have := abs_le.mp hA
  omega

lemma expG2_abs_lb (s : State) (m : ℤ) {k : ℕ} (hk : k ≤ expN s + 1) :
    expC2 s m ≤ |expG2 s m k| ∧ |expG2 s m k| ≤ expC2 s m + (expN s + 1 : ℤ) * expC1 s m + expK s m := by
  rw [expG2_eq, abs_neg_one_pow_mul]
  have hA := expA2_le_K s m (k := k) (by omega)
  have hpb := exp_param_bounds s m
  have hkz : (0 : ℤ) ≤ k ∧ (k : ℤ) ≤ expN s + 1 := by
    constructor <;> [exact Nat.cast_nonneg k; exact_mod_cast hk]
  have hc1p : 0 ≤ expC1 s m := by omega
  have hL : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
  have hc2_lb : 2 * expK s m + 2 * expM0 s m < expC2 s m := by nlinarith
  have hmul : 0 ≤ (k : ℤ) * expC1 s m ∧ (k : ℤ) * expC1 s m ≤ (expN s + 1 : ℤ) * expC1 s m := by
    constructor <;> nlinarith
  have hpos : 0 ≤ expC2 s m + (k : ℤ) * expC1 s m + expA2 s k := by
    have := abs_le.mp hA; linarith
  rw [abs_of_nonneg hpos]
  have hA_le := abs_le.mp hA
  have hge : 0 ≤ (k : ℤ) * expC1 s m + expA2 s k := by
    by_cases hk0 : k = 0
    · subst hk0; simp [expA2, prefSum]
    · have hk1 : 1 ≤ k := by omega
      have hc1_le : expC1 s m ≤ (k : ℤ) * expC1 s m := by
        have : (1 : ℤ) ≤ k := by exact_mod_cast hk1
        nlinarith
      linarith
  constructor <;> linarith

lemma expG3_abs_lb (s : State) (m : ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ expN s + 2) :
    (k : ℤ) * expC2 s m - expM0 s m ≤ |expG3 s m k| ∧
    |expG3 s m k| ≤ (k : ℤ) * expC2 s m + tri (expN s + 2) * expC1 s m + expM0 s m + expK s m := by
  rw [expG3_eq, abs_neg_one_pow_mul]
  have hA := expA3_le_K s m (k := k) (by omega)
  have hm' := expM'_abs s m
  have hpb := exp_param_bounds s m
  have hc1p : 0 ≤ expC1 s m := by omega
  have hL : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
  have hc2p : 0 ≤ expC2 s m := by nlinarith
  have htri_nonneg : 0 ≤ tri k := tri_nonneg k
  have htri_le : tri k ≤ tri (expN s + 2) := by
    by_cases h : k = expN s + 2
    · subst h; exact le_rfl
    · by_cases h0 : k = 1
      · subst h0; rw [show tri 1 = 0 by simp [tri]]; exact tri_nonneg _
      · have := tri_strict_mono (k₁ := k) (k₂ := expN s + 2) (by omega) (by omega)
        omega
  have htri_le_sq : tri (expN s + 2) ≤ (expN s + 2 : ℤ) ^ 2 := by
    simpa using tri_le_sq (expN s + 2)
  have hpos : 0 ≤ expM' s m + (k : ℤ) * expC2 s m + tri k * expC1 s m + expA3 s k := by
    have h1 := abs_le.mp hA
    have h2 := abs_le.mp hm'
    have hkc : expC2 s m ≤ (k : ℤ) * expC2 s m := by
      have : (1 : ℤ) ≤ k := by exact_mod_cast hk1
      nlinarith
    have hc1c2 : (expN s + 2 : ℤ) ^ 2 * expC1 s m ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m := by
      have hpow := expN_pow_le_L3 s 2 (by omega) 2 (by omega) (by omega)
      nlinarith
    have htk : 0 ≤ tri k * expC1 s m := mul_nonneg htri_nonneg hc1p
    nlinarith
  rw [abs_of_nonneg hpos]
  have h1 := abs_le.mp hA
  have h2 := abs_le.mp hm'
  have htm : tri k * expC1 s m ≤ tri (expN s + 2) * expC1 s m :=
    mul_le_mul_of_nonneg_right htri_le hc1p
  have hkc : expC2 s m ≤ (k : ℤ) * expC2 s m := by
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hc1L : 0 ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m := mul_nonneg (by omega) hc1p
  have hge_tri : 0 ≤ tri k * expC1 s m + expA3 s k := by
    by_cases hk1_eq : k = 1
    · subst hk1_eq; simp [expA3, prefSum, expA2, tri]
    · have htri_ge : 1 ≤ tri k := tri_pos (by omega)
      have htc : expC1 s m ≤ tri k * expC1 s m := by nlinarith
      linarith
  constructor <;> linarith

lemma exp_vals_lt (s : State) (m : ℤ) {k₁ k₂ : ℕ} (hk1 : k₁ ≤ expN s) (hk2 : k₂ ≤ expN s + 1) :
    |expG1 s m k₁| < |expG2 s m k₂| := by
  have h1 := (expG1_abs_lb s m hk1).2
  have h2 := (expG2_abs_lb s m hk2).1
  have hpb := exp_param_bounds s m
  have hn : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
  have hc1p : 0 ≤ expC1 s m := by omega
  nlinarith

lemma expG1_gt_old (s : State) (m : ℤ) {k : ℕ} (hk : k ≤ expN s) :
    expM0 s m < |expG1 s m k| := by
  have h1 := (expG1_abs_lb s m hk).1
  have hpb := exp_param_bounds s m
  omega

lemma expG2_gt_old (s : State) (m : ℤ) {k : ℕ} (hk : k ≤ expN s + 1) :
    expM0 s m < |expG2 s m k| := by
  have h1 := (expG2_abs_lb s m hk).1
  have hpb := exp_param_bounds s m
  have hn : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
  have hc1p : 0 ≤ expC1 s m := by omega
  nlinarith

lemma expG3_gt_old (s : State) (m : ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ expN s + 2) :
    expM0 s m < |expG3 s m k| := by
  have h1 := (expG3_abs_lb s m hk1 hk2).1
  have hpb := exp_param_bounds s m
  have hn : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
  have hc1p : 0 ≤ expC1 s m := by omega
  have hc2p : 0 ≤ expC2 s m := by nlinarith
  have hkc : expC2 s m ≤ (k : ℤ) * expC2 s m := by
    have hk : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    nlinarith
  nlinarith

lemma expG3_gt_G1 (s : State) (m : ℤ) {k₁ k₂ : ℕ} (hk1 : k₁ ≤ expN s)
    (hk2a : 1 ≤ k₂) (hk2b : k₂ ≤ expN s + 2) :
    |expG1 s m k₁| < |expG3 s m k₂| := by
  have h1 := (expG1_abs_lb s m hk1).2
  have h2 := (expG3_abs_lb s m hk2a hk2b).1
  have hpb := exp_param_bounds s m
  have hc1p : 0 ≤ expC1 s m := by omega
  have hn : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
  have hc2p : 0 ≤ expC2 s m := by nlinarith
  have hkc : expC2 s m ≤ (k₂ : ℤ) * expC2 s m := by
    have hk : (1 : ℤ) ≤ k₂ := by exact_mod_cast hk2a
    nlinarith
  nlinarith

lemma expG3_ge2_gt_G2 (s : State) (m : ℤ) {k₁ k₂ : ℕ} (hk1 : k₁ ≤ expN s + 1)
    (hk2a : 2 ≤ k₂) (hk2b : k₂ ≤ expN s + 2) :
    |expG2 s m k₁| < |expG3 s m k₂| := by
  have h1 := (expG2_abs_lb s m hk1).2
  have h2 := (expG3_abs_lb s m (by omega) hk2b).1
  have hpb := exp_param_bounds s m
  have hc1p : 0 ≤ expC1 s m := by omega
  have hn : (expN s + 1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 1 (by omega) 1 (by omega) (by omega)
  have hL : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
  have hc2p : 0 ≤ expC2 s m := by nlinarith
  have hkc : 2 * expC2 s m ≤ (k₂ : ℤ) * expC2 s m := by
    have hk : (2 : ℤ) ≤ k₂ := by exact_mod_cast hk2a
    nlinarith
  nlinarith

lemma expG3_1_ne_G2 (s : State) (m : ℤ) {k₁ : ℕ} (hk1 : k₁ ≤ expN s + 1) :
    expG2 s m k₁ ≠ expG3 s m 1 := by
  rw [expG2_eq, expG3_eq]
  have hA2 := abs_le.mp (expA2_le_K s m (k := k₁) (by omega))
  have hA3 : expA3 s 1 = 0 := by simp [expA3, prefSum, expA2]
  have htri1 : tri 1 = 0 := by simp [tri]
  rw [hA3, htri1]
  have hm' := abs_le.mp (expM'_abs s m)
  have hpb := exp_param_bounds s m
  have hc1p : 0 ≤ expC1 s m := by omega
  have hkz : (0 : ℤ) ≤ k₁ := Nat.cast_nonneg k₁
  rcases Nat.mod_two_eq_zero_or_one k₁ with hk1m | hk1m
  · rw [neg_one_pow_even hk1m]
    simp only [pow_one, one_mul, neg_one_mul, add_zero, zero_mul]
    have hmul : 0 ≤ (k₁ : ℤ) * expC1 s m := by nlinarith
    have hn : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
      simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
    have h2 : expC1 s m ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m := by nlinarith
    omega
  · have hk1_pos : 1 ≤ k₁ := by omega
    rw [neg_one_pow_odd hk1m]
    simp only [pow_one, neg_one_mul, add_zero, zero_mul]
    have hmul : expC1 s m ≤ (k₁ : ℤ) * expC1 s m := by
      have : (1 : ℤ) ≤ k₁ := by exact_mod_cast hk1_pos
      nlinarith
    intro heq
    push_cast at heq
    have heq2 : (k₁ : ℤ) * expC1 s m + expA2 s k₁ = expM' s m := by linarith
    omega

lemma expG1_inj (s : State) (m : ℤ) {k₁ k₂ : ℕ} (hk1 : k₁ ≤ expN s) (hk2 : k₂ ≤ expN s)
    (heq : expG1 s m k₁ = expG1 s m k₂) : k₁ = k₂ := by
  by_contra hne
  have hA1 := abs_le.mp (expA1_le_K s m (k := k₁) (by omega))
  have hA2 := abs_le.mp (expA1_le_K s m (k := k₂) (by omega))
  have hpb := exp_param_bounds s m
  have heq' := heq
  rw [expG1_eq, expG1_eq] at heq'
  by_cases hpar : k₁ % 2 = k₂ % 2
  · have hp : (-1 : ℤ) ^ k₁ = (-1 : ℤ) ^ k₂ := by
      rcases Nat.mod_two_eq_zero_or_one k₁ with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one k₂ with h2 | h2
      · rw [neg_one_pow_even h1, neg_one_pow_even h2]
      · omega
      · omega
      · rw [neg_one_pow_odd h1, neg_one_pow_odd h2]
    rw [hp] at heq'
    have hmul : (-1 : ℤ) ^ k₂ ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcancel := mul_left_cancel₀ hmul heq'
    have hAeq : expA1 s k₁ = expA1 s k₂ := by linarith
    have hX := s.altX k₁ k₂ hk1 hk2 hpar
    have hax1 : altSum (expG0 s) k₁ = altSum (edgeX s.A s.B s.C s.val) k₁ :=
      altSum_append_eq (fun j hj => by simp [expG0, edgeX, show j < expN s by omega]) hk1
    have hax2 : altSum (expG0 s) k₂ = altSum (edgeX s.A s.B s.C s.val) k₂ :=
      altSum_append_eq (fun j hj => by simp [expG0, edgeX, show j < expN s by omega]) hk2
    have hax : altSum (edgeX s.A s.B s.C s.val) k₁ = altSum (edgeX s.A s.B s.C s.val) k₂ := by
      change expA1 s k₁ = expA1 s k₂ at hAeq
      unfold expA1 at hAeq
      linarith
    exact hne (hX hax)
  · rcases Nat.mod_two_eq_zero_or_one k₁ with hk1m | hk1m <;>
    rcases Nat.mod_two_eq_zero_or_one k₂ with hk2m | hk2m
    · omega
    · rw [neg_one_pow_even hk1m, neg_one_pow_odd hk2m] at heq'; omega
    · rw [neg_one_pow_odd hk1m, neg_one_pow_even hk2m] at heq'; omega
    · omega

lemma expG2_inj (s : State) (m : ℤ) {k₁ k₂ : ℕ} (hk1 : k₁ ≤ expN s + 1) (hk2 : k₂ ≤ expN s + 1)
    (heq : expG2 s m k₁ = expG2 s m k₂) : k₁ = k₂ := by
  by_contra hne
  have hA1 := abs_le.mp (expA2_le_K s m (k := k₁) (by omega))
  have hA2 := abs_le.mp (expA2_le_K s m (k := k₂) (by omega))
  have hpb := exp_param_bounds s m
  have hn : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
  have hc1p : 0 ≤ expC1 s m := by omega
  have hk1z : (0 : ℤ) ≤ k₁ ∧ (k₁ : ℤ) ≤ expN s + 1 := ⟨Nat.cast_nonneg _, by exact_mod_cast hk1⟩
  have hk2z : (0 : ℤ) ≤ k₂ ∧ (k₂ : ℤ) ≤ expN s + 1 := ⟨Nat.cast_nonneg _, by exact_mod_cast hk2⟩
  have heq' := heq
  rw [expG2_eq, expG2_eq] at heq'
  by_cases hpar : k₁ % 2 = k₂ % 2
  · have hp : (-1 : ℤ) ^ k₁ = (-1 : ℤ) ^ k₂ := by
      rcases Nat.mod_two_eq_zero_or_one k₁ with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one k₂ with h2 | h2
      · rw [neg_one_pow_even h1, neg_one_pow_even h2]
      · omega
      · omega
      · rw [neg_one_pow_odd h1, neg_one_pow_odd h2]
    rw [hp] at heq'
    have hmul : (-1 : ℤ) ^ k₂ ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcancel := mul_left_cancel₀ hmul heq'
    have hdiff : ((k₁ : ℤ) - (k₂ : ℤ)) * expC1 s m = expA2 s k₂ - expA2 s k₁ := by linarith
    have habs : |(k₁ : ℤ) - (k₂ : ℤ)| ≥ 1 := by
      have hne_z : (k₁ : ℤ) ≠ k₂ := by exact_mod_cast hne
      rcases le_total (k₁ : ℤ) k₂ with h | h
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    have hlhs : expC1 s m ≤ |((k₁ : ℤ) - (k₂ : ℤ)) * expC1 s m| := by
      rw [abs_mul, abs_of_nonneg hc1p]
      nlinarith
    have hrhs : |expA2 s k₂ - expA2 s k₁| ≤ 2 * expK s m := by
      rw [abs_le]; constructor <;> omega
    rw [hdiff] at hlhs
    linarith
  · rcases Nat.mod_two_eq_zero_or_one k₁ with hk1m | hk1m <;>
    rcases Nat.mod_two_eq_zero_or_one k₂ with hk2m | hk2m
    · omega
    · rw [neg_one_pow_even hk1m, neg_one_pow_odd hk2m] at heq'
      have h01 : 0 ≤ (k₁ : ℤ) * expC1 s m := mul_nonneg hk1z.1 hc1p
      have h02 : 0 ≤ (k₂ : ℤ) * expC1 s m := mul_nonneg hk2z.1 hc1p
      have hmul1 : (k₁ : ℤ) * expC1 s m ≤ (expN s + 1 : ℤ) * expC1 s m := by nlinarith
      have hmul2 : (k₂ : ℤ) * expC1 s m ≤ (expN s + 1 : ℤ) * expC1 s m := by nlinarith
      have hL1 : (expN s + 1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
        simpa using expN_pow_le_L3 s 1 (by omega) 1 (by omega) (by omega)
      have hmul3 : (expN s + 1 : ℤ) * expC1 s m ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m := by nlinarith
      linarith
    · rw [neg_one_pow_odd hk1m, neg_one_pow_even hk2m] at heq'
      have h01 : 0 ≤ (k₁ : ℤ) * expC1 s m := mul_nonneg hk1z.1 hc1p
      have h02 : 0 ≤ (k₂ : ℤ) * expC1 s m := mul_nonneg hk2z.1 hc1p
      have hmul1 : (k₁ : ℤ) * expC1 s m ≤ (expN s + 1 : ℤ) * expC1 s m := by nlinarith
      have hmul2 : (k₂ : ℤ) * expC1 s m ≤ (expN s + 1 : ℤ) * expC1 s m := by nlinarith
      have hL1 : (expN s + 1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
        simpa using expN_pow_le_L3 s 1 (by omega) 1 (by omega) (by omega)
      have hmul3 : (expN s + 1 : ℤ) * expC1 s m ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m := by nlinarith
      linarith
    · omega

lemma expG3_inj (s : State) (m : ℤ) {k₁ k₂ : ℕ} (hk1 : k₁ ≤ expN s + 2) (hk2 : k₂ ≤ expN s + 2)
    (heq : expG3 s m k₁ = expG3 s m k₂) : k₁ = k₂ := by
  by_contra hne
  by_cases hz1 : k₁ = 0
  · subst hz1
    have h0 : expG3 s m 0 = expM' s m := by simp [expG3, colExt]
    have hlt := expG3_gt_old s m (k := k₂) (by omega) hk2
    have hm' := expM'_abs s m
    rw [← heq, h0] at hlt
    linarith
  by_cases hz2 : k₂ = 0
  · subst hz2
    have h0 : expG3 s m 0 = expM' s m := by simp [expG3, colExt]
    have hlt := expG3_gt_old s m (k := k₁) (by omega) hk1
    have hm' := expM'_abs s m
    rw [heq, h0] at hlt
    linarith
  have hA1 := abs_le.mp (expA3_le_K s m (k := k₁) (by omega))
  have hA2 := abs_le.mp (expA3_le_K s m (k := k₂) (by omega))
  have hm' := abs_le.mp (expM'_abs s m)
  have hpb := exp_param_bounds s m
  have hc1p : 0 ≤ expC1 s m := by omega
  have hn : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
  have hc2p : 0 ≤ expC2 s m := by nlinarith
  have htri1 : 0 ≤ tri k₁ ∧ tri k₁ ≤ (expN s + 2 : ℤ) ^ 2 := by
    refine ⟨tri_nonneg k₁, ?_⟩
    have := tri_le_sq k₁
    have hkz : (k₁ : ℤ) ≤ expN s + 2 := by exact_mod_cast hk1
    have h0 : (0 : ℤ) ≤ k₁ := Nat.cast_nonneg _
    nlinarith
  have htri2 : 0 ≤ tri k₂ ∧ tri k₂ ≤ (expN s + 2 : ℤ) ^ 2 := by
    refine ⟨tri_nonneg k₂, ?_⟩
    have := tri_le_sq k₂
    have hkz : (k₂ : ℤ) ≤ expN s + 2 := by exact_mod_cast hk2
    have h0 : (0 : ℤ) ≤ k₂ := Nat.cast_nonneg _
    nlinarith
  have hpow : (expN s + 2 : ℤ) ^ 2 ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 2 (by omega) 2 (by omega) (by omega)
  have heq' := heq
  rw [expG3_eq, expG3_eq] at heq'
  by_cases hpar : k₁ % 2 = k₂ % 2
  · have hp : (-1 : ℤ) ^ k₁ = (-1 : ℤ) ^ k₂ := by
      rcases Nat.mod_two_eq_zero_or_one k₁ with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one k₂ with h2 | h2
      · rw [neg_one_pow_even h1, neg_one_pow_even h2]
      · omega
      · omega
      · rw [neg_one_pow_odd h1, neg_one_pow_odd h2]
    rw [hp] at heq'
    have hmul : (-1 : ℤ) ^ k₂ ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcancel := mul_left_cancel₀ hmul heq'
    have hdiff : ((k₁ : ℤ) - (k₂ : ℤ)) * expC2 s m =
        (tri k₂ - tri k₁) * expC1 s m + (expA3 s k₂ - expA3 s k₁) := by linarith
    have habs : |(k₁ : ℤ) - (k₂ : ℤ)| ≥ 1 := by
      have hne_z : (k₁ : ℤ) ≠ k₂ := by exact_mod_cast hne
      rcases le_total (k₁ : ℤ) k₂ with h | h
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    have hlhs : expC2 s m ≤ |((k₁ : ℤ) - (k₂ : ℤ)) * expC2 s m| := by
      rw [abs_mul, abs_of_nonneg hc2p]
      nlinarith
    have htri_diff : |tri k₂ - tri k₁| ≤ (expN s + 4 : ℤ) ^ 3 := by
      rw [abs_le]; constructor <;> nlinarith
    have hrhs : |(tri k₂ - tri k₁) * expC1 s m + (expA3 s k₂ - expA3 s k₁)| ≤
        ((expN s + 4 : ℤ) ^ 3) * expC1 s m + 2 * expK s m := by
      have htm : |(tri k₂ - tri k₁) * expC1 s m| ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m := by
        rw [abs_mul, abs_of_nonneg hc1p]
        exact mul_le_mul_of_nonneg_right htri_diff hc1p
      have hka : |expA3 s k₂ - expA3 s k₁| ≤ 2 * expK s m := by
        rw [abs_le]; constructor <;> omega
      calc
        |(tri k₂ - tri k₁) * expC1 s m + (expA3 s k₂ - expA3 s k₁)|
            ≤ |(tri k₂ - tri k₁) * expC1 s m| + |expA3 s k₂ - expA3 s k₁| := abs_add_le _ _
        _ ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m + 2 * expK s m := add_le_add htm hka
    rw [hdiff] at hlhs
    linarith
  · rcases Nat.mod_two_eq_zero_or_one k₁ with hk1m | hk1m <;>
    rcases Nat.mod_two_eq_zero_or_one k₂ with hk2m | hk2m
    · omega
    · rw [neg_one_pow_even hk1m, neg_one_pow_odd hk2m] at heq'
      have hk1ge : (1 : ℤ) ≤ k₁ := by exact_mod_cast (by omega : 1 ≤ k₁)
      have hk2ge : (1 : ℤ) ≤ k₂ := by exact_mod_cast (by omega : 1 ≤ k₂)
      have hc2s : 2 * expC2 s m ≤ ((k₁ : ℤ) + (k₂ : ℤ)) * expC2 s m := by nlinarith only [hk1ge, hk2ge, hc2p]
      have htc0 : 0 ≤ (tri k₁ + tri k₂) * expC1 s m := mul_nonneg (add_nonneg htri1.1 htri2.1) hc1p
      have hc1L0 : 0 ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m := mul_nonneg (by linarith only [hn]) hc1p
      have heq'' : ((k₁ : ℤ) + (k₂ : ℤ)) * expC2 s m + (tri k₁ + tri k₂) * expC1 s m +
          2 * expM' s m + expA3 s k₁ + expA3 s k₂ = 0 := by linear_combination heq'
      linarith only [heq'', hc2s, htc0, hc1L0, hm'.1, hA1.1, hA2.1, hpb.1, hpb.2.1, hpb.2.2.2]
    · rw [neg_one_pow_odd hk1m, neg_one_pow_even hk2m] at heq'
      have hk1ge : (1 : ℤ) ≤ k₁ := by exact_mod_cast (by omega : 1 ≤ k₁)
      have hk2ge : (1 : ℤ) ≤ k₂ := by exact_mod_cast (by omega : 1 ≤ k₂)
      have hc2s : 2 * expC2 s m ≤ ((k₁ : ℤ) + (k₂ : ℤ)) * expC2 s m := by nlinarith only [hk1ge, hk2ge, hc2p]
      have htc0 : 0 ≤ (tri k₁ + tri k₂) * expC1 s m := mul_nonneg (add_nonneg htri1.1 htri2.1) hc1p
      have hc1L0 : 0 ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m := mul_nonneg (by linarith only [hn]) hc1p
      have heq'' : ((k₁ : ℤ) + (k₂ : ℤ)) * expC2 s m + (tri k₁ + tri k₂) * expC1 s m +
          2 * expM' s m + expA3 s k₁ + expA3 s k₂ = 0 := by linear_combination -heq'
      linarith only [heq'', hc2s, htc0, hc1L0, hm'.1, hA1.1, hA2.1, hpb.1, hpb.2.1, hpb.2.2.2]
    · omega

lemma expAltX_good (s : State) (m : ℤ) :
    AltGood (edgeX (s.A + 3) s.B s.C (expVal s m)) (expN s + 3) := by
  have hfn : ∀ j, j < expN s + 3 →
      expG3 s m j = edgeX (s.A + 3) s.B s.C (expVal s m) j := by
    intro j _
    simp [edgeX, expVal_A3]
  refine altGood_congr (f := expG3 s m) hfn ?_
  suffices h : ∀ k₁ k₂, k₁ < k₂ → k₂ ≤ expN s + 3 → k₁ % 2 = k₂ % 2 →
      altSum (expG3 s m) k₁ ≠ altSum (expG3 s m) k₂ by
    intro k₁ k₂ hk1 hk2 hpar heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd heq (h k₁ k₂ hlt hk2 hpar)
    · rfl
    · exact absurd heq.symm (h k₂ k₁ hgt hk1 hpar.symm)
  intro k₁ k₂ hlt hk2 hpar heq
  have hk1 : k₁ ≤ expN s + 3 := by omega
  have hk2ge2 : 2 ≤ k₂ := by omega
  have htri_diff : 1 ≤ tri k₂ - tri k₁ := by
    by_cases hk1_0 : k₁ = 0
    · subst hk1_0; rw [show tri 0 = 0 by simp [tri], sub_zero]; exact tri_pos hk2ge2
    · have := tri_strict_mono (k₁ := k₁) (k₂ := k₂) (by omega) hlt
      omega
  have hpb := exp_param_bounds s m
  have hc1p : 0 ≤ expC1 s m := by omega
  have hn : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
  have hc2p : 0 ≤ expC2 s m := by nlinarith
  have hA1 := abs_le.mp (expA4_le_K s m (k := k₁) hk1)
  have hA2 := abs_le.mp (expA4_le_K s m (k := k₂) hk2)
  have hm' := abs_le.mp (expM'_abs s m)
  have htet1 : 0 ≤ tet k₁ ∧ tet k₁ ≤ (expN s + 3 : ℤ) ^ 3 := by
    refine ⟨tet_nonneg k₁, ?_⟩
    have := tet_le_cube k₁
    have hkz : (k₁ : ℤ) ≤ expN s + 3 := by exact_mod_cast hk1
    have h0 : (0 : ℤ) ≤ k₁ := Nat.cast_nonneg _
    have hpow1 : (k₁ : ℤ) ^ 3 ≤ (expN s + 3 : ℤ) ^ 3 := pow_le_pow_left₀ h0 hkz 3
    linarith only [this, hpow1]
  have htet2 : 0 ≤ tet k₂ ∧ tet k₂ ≤ (expN s + 3 : ℤ) ^ 3 := by
    refine ⟨tet_nonneg k₂, ?_⟩
    have := tet_le_cube k₂
    have hkz : (k₂ : ℤ) ≤ expN s + 3 := by exact_mod_cast hk2
    have h0 : (0 : ℤ) ≤ k₂ := Nat.cast_nonneg _
    have hpow2 : (k₂ : ℤ) ^ 3 ≤ (expN s + 3 : ℤ) ^ 3 := pow_le_pow_left₀ h0 hkz 3
    linarith only [this, hpow2]
  have hpow : (expN s + 3 : ℤ) ^ 3 ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 3 (by omega) 3 (by omega) (by omega)
  have htc : (tet k₂ - tet k₁) * expC1 s m ≥ -(((expN s + 4 : ℤ) ^ 3) * expC1 s m) := by
    have hd : -(expN s + 4 : ℤ) ^ 3 ≤ tet k₂ - tet k₁ := by linarith only [htet2.1, htet1.2, hpow]
    nlinarith only [hd, hc1p]
  have hmc : ((k₂ : ℤ) - (k₁ : ℤ)) * expM' s m ≥ -((expN s + 3 : ℤ) * expM0 s m) := by
    have hkz1 : (0 : ℤ) ≤ k₁ := Nat.cast_nonneg _
    have hkz2 : (k₂ : ℤ) ≤ expN s + 3 := by exact_mod_cast hk2
    have hkdiff : 0 ≤ (k₂ : ℤ) - (k₁ : ℤ) ∧ (k₂ : ℤ) - (k₁ : ℤ) ≤ expN s + 3 := by
      have : (k₁ : ℤ) < k₂ := by exact_mod_cast hlt
      constructor <;> linarith only [this, hkz1, hkz2]
    nlinarith only [hkdiff.1, hkdiff.2, hm'.1, hpb.1]
  have hc2m : expC2 s m ≤ (tri k₂ - tri k₁) * expC2 s m := by nlinarith only [htri_diff, hc2p]
  have hkm : (expN s + 3 : ℤ) * expM0 s m ≤ expK s m := by
    unfold expK
    have hpow4 : (expN s : ℤ) + 3 ≤ (expN s + 3 : ℤ) ^ 4 + 1 := by
      simpa using pow_le_four_add_one (N := expN s) 1 (by omega) le_rfl
    have hm0 : 0 ≤ expM0 s m := by omega
    nlinarith only [hpow4, hm0]
  rw [expAltG3_eq, expAltG3_eq] at heq
  have heq' : (tri k₂ - tri k₁) * expC2 s m + (tet k₂ - tet k₁) * expC1 s m +
      ((k₂ : ℤ) - (k₁ : ℤ)) * expM' s m + (expA4 s k₂ - expA4 s k₁) = 0 := by
    linear_combination -heq
  linarith only [heq', hA1.1, hA1.2, hA2.1, hA2.2, htc, hmc, hc2m, hkm, hpb.1, hpb.2.1, hpb.2.2.2]

lemma expAltY_good (s : State) (m : ℤ) :
    AltGood (edgeY (s.A + 3) s.B s.C (expVal s m)) (expN s + 3) := by
  let N := expN s
  let u := edgeY s.A s.B s.C s.val
  let u' := edgeY (s.A + 3) s.B s.C (expVal s m)
  have hu_old : ∀ j, j < N → u' j = u j := by
    intro j hj
    have hn := expN_int s
    simp only [u', u, edgeY]
    exact expVal_old s m (s.C - s.B + j) s.B (by omega)
  have hu_N : u' N = expC1 s m := by
    have hn := expN_int s
    simp only [u', edgeY]
    have hx : s.C - s.B + (N : ℤ) = s.A + 1 := by omega
    rw [hx, expVal_A1]
    simp [expG1, colExt]
  have hu_N1 : u' (N + 1) = expC2 s m := by
    have hn := expN_int s
    simp only [u', edgeY]
    have hx : s.C - s.B + ((N + 1 : ℕ) : ℤ) = s.A + 2 := by push_cast; omega
    rw [hx, expVal_A2]
    simp [expG2, colExt]
  have hu_N2 : u' (N + 2) = expM' s m := by
    have hn := expN_int s
    simp only [u', edgeY]
    have hx : s.C - s.B + ((N + 2 : ℕ) : ℤ) = s.A + 3 := by push_cast; omega
    rw [hx, expVal_A3]
    simp [expG3, colExt]
  have hu_abs : ∀ j, j < N → |u j| ≤ expM0 s m := by
    intro j hj
    have hn := expN_int s
    have hT : T s.A s.B s.C (s.C - s.B + j, s.B) := ⟨by omega, le_rfl, by omega⟩
    exact le_of_lt (expM0_gt_old s m hT)
  have hsum_le : ∀ k, k ≤ N → |altSum u' k| ≤ expK s m := by
    intro k hk
    rw [altSum_append_eq hu_old hk]
    have h1 := altSum_abs_bound u (expM0 s m) N hu_abs hk
    have hm0 : 0 ≤ expM0 s m := by have := expM0_pos s m; omega
    have hkn : (k : ℤ) ≤ (expN s + 3 : ℤ) ^ 4 + 1 := by
      have hk' : k ≤ expN s + 3 := by change k ≤ N at hk; omega
      simpa using pow_le_four_add_one (N := expN s) 1 (by omega) hk'
    unfold expK
    exact le_trans h1 (mul_le_mul_of_nonneg_right hkn hm0)
  have hpb := exp_param_bounds s m
  have hm' := abs_le.mp (expM'_abs s m)
  have hn_pos : (64 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := expL_cubed_ge s
  have hc1p : 0 ≤ expC1 s m := by omega
  have hc2p : 0 ≤ expC2 s m := by nlinarith only [hpb.1, hpb.2.1, hpb.2.2.1, hpb.2.2.2, hn_pos, hc1p]
  suffices h : ∀ k₁ k₂, k₁ < k₂ → k₂ ≤ N + 3 → k₁ % 2 = k₂ % 2 →
      altSum u' k₁ ≠ altSum u' k₂ by
    intro k₁ k₂ hk1 hk2 hpar heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd heq (h k₁ k₂ hlt hk2 hpar)
    · rfl
    · exact absurd heq.symm (h k₂ k₁ hgt hk1 hpar.symm)
  intro k₁ k₂ hlt hk2 hpar heq
  by_cases h2 : k₂ ≤ N
  · have h1 : k₁ ≤ N := by omega
    rw [altSum_append_eq hu_old h1, altSum_append_eq hu_old h2] at heq
    have := s.altY k₁ k₂ h1 h2 hpar heq
    omega
  by_cases h2N1 : k₂ = N + 1
  · subst h2N1
    have h1 : k₁ ≤ N := by omega
    have hs1 := abs_le.mp (hsum_le k₁ h1)
    have hsN := abs_le.mp (hsum_le N le_rfl)
    have heq2 : altSum u' (N + 1) = altSum u' N + (-1 : ℤ) ^ N * expC1 s m := by
      rw [altSum, hu_N]
    rw [heq2] at heq
    have hc1_abs : |(-1 : ℤ) ^ N * expC1 s m| = expC1 s m := by
      rw [abs_neg_one_pow_mul, abs_of_nonneg hc1p]
    have hsub : |altSum u' k₁ - altSum u' N| ≤ 2 * expK s m := by
      rw [abs_le]; constructor <;> omega
    have : |(-1 : ℤ) ^ N * expC1 s m| = |altSum u' k₁ - altSum u' N| := by
      congr 1; linarith
    omega
  by_cases h2N2 : k₂ = N + 2
  · subst h2N2
    have h1 : k₁ ≤ N + 1 := by omega
    have hsN1 : |altSum u' (N + 1)| ≤ expK s m + expC1 s m := by
      rw [altSum, hu_N]
      have := abs_le.mp (hsum_le N le_rfl)
      have hneg := abs_le.mp (show |(-1 : ℤ) ^ N * expC1 s m| ≤ expC1 s m by
        rw [abs_neg_one_pow_mul, abs_of_nonneg hc1p])
      rw [abs_le]; constructor <;> omega
    have hk1_bound : |altSum u' k₁| ≤ expK s m + expC1 s m := by
      by_cases hk1n : k₁ ≤ N
      · have := hsum_le k₁ hk1n; omega
      · have : k₁ = N + 1 := by omega
        subst this; exact hsN1
    have heq2 : altSum u' (N + 2) = altSum u' (N + 1) + (-1 : ℤ) ^ (N + 1) * expC2 s m := by
      rw [altSum, hu_N1]
    rw [heq2] at heq
    have hc2_abs : |(-1 : ℤ) ^ (N + 1) * expC2 s m| = expC2 s m := by
      rw [abs_neg_one_pow_mul, abs_of_nonneg hc2p]
    have hsub : |altSum u' k₁ - altSum u' (N + 1)| ≤ 2 * (expK s m + expC1 s m) := by
      have ha1 := abs_le.mp hk1_bound
      have ha2 := abs_le.mp hsN1
      rw [abs_le]; constructor <;> omega
    have : |(-1 : ℤ) ^ (N + 1) * expC2 s m| = |altSum u' k₁ - altSum u' (N + 1)| := by
      congr 1; linarith
    have hle : expC2 s m ≤ 2 * (expK s m + expC1 s m) := by linarith only [hc2_abs, hsub, this]
    have hc1L : 64 * expC1 s m ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m :=
      mul_le_mul_of_nonneg_right hn_pos hc1p
    linarith only [hle, hc1L, hc1p, hpb.2.2.2, hpb.1, hpb.2.1]
  · have h2N3 : k₂ = N + 3 := by omega
    subst h2N3
    have h1 : k₁ ≤ N + 1 := by omega
    have hsN1 : |altSum u' (N + 1)| ≤ expK s m + expC1 s m := by
      rw [altSum, hu_N]
      have := abs_le.mp (hsum_le N le_rfl)
      have hneg := abs_le.mp (show |(-1 : ℤ) ^ N * expC1 s m| ≤ expC1 s m by
        rw [abs_neg_one_pow_mul, abs_of_nonneg hc1p])
      rw [abs_le]; constructor <;> omega
    have hk1_bound : |altSum u' k₁| ≤ expK s m + expC1 s m := by
      by_cases hk1n : k₁ ≤ N
      · have := hsum_le k₁ hk1n; omega
      · have : k₁ = N + 1 := by omega
        subst this; exact hsN1
    have heq2 : altSum u' (N + 3) =
        altSum u' (N + 1) + (-1 : ℤ) ^ (N + 1) * expC2 s m + (-1 : ℤ) ^ (N + 2) * expM' s m := by
      rw [altSum, altSum, hu_N1, hu_N2]; try ring
    rw [heq2] at heq
    have hc2_abs : |(-1 : ℤ) ^ (N + 1) * expC2 s m| = expC2 s m := by
      rw [abs_neg_one_pow_mul, abs_of_nonneg hc2p]
    have hm_abs : |(-1 : ℤ) ^ (N + 2) * expM' s m| ≤ expM0 s m := by
      rw [abs_neg_one_pow_mul]; exact expM'_abs s m
    have hsub : |altSum u' k₁ - altSum u' (N + 1) - (-1 : ℤ) ^ (N + 2) * expM' s m| ≤
        2 * (expK s m + expC1 s m) + expM0 s m := by
      have ha1 := abs_le.mp hk1_bound
      have ha2 := abs_le.mp hsN1
      have ha3 := abs_le.mp hm_abs
      rw [abs_le]; constructor <;> omega
    have : |(-1 : ℤ) ^ (N + 1) * expC2 s m| =
        |altSum u' k₁ - altSum u' (N + 1) - (-1 : ℤ) ^ (N + 2) * expM' s m| := by
      congr 1; linarith only [heq]
    have hle : expC2 s m ≤ 2 * (expK s m + expC1 s m) + expM0 s m := by linarith only [hc2_abs, hsub, this]
    have hc1L : 64 * expC1 s m ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m :=
      mul_le_mul_of_nonneg_right hn_pos hc1p
    linarith only [hle, hc1L, hc1p, hpb.2.2.2, hpb.1, hpb.2.1]

lemma expAltC_good (s : State) (m : ℤ) :
    AltGood (edgeC (s.A + 3) s.B s.C (expVal s m)) (expN s + 3) := by
  let N := expN s
  let w := edgeC s.A s.B s.C s.val
  let w' := edgeC (s.A + 3) s.B s.C (expVal s m)
  have hw0 : w' 0 = expG3 s m (N + 2) := by
    have hn := expN_int s
    simp only [w', edgeC, Nat.cast_zero, sub_zero, add_zero]
    rw [expVal_A3]
    congr 1; omega
  have hw1 : w' 1 = expG2 s m (N + 1) := by
    have hn := expN_int s
    simp only [w', edgeC, Nat.cast_one]
    have hx : s.A + 3 - 1 = s.A + 2 := by ring
    rw [hx, expVal_A2]
    congr 1; omega
  have hw2 : w' 2 = expG1 s m N := by
    have hn := expN_int s
    simp only [w', edgeC]
    have hx : s.A + 3 - (2 : ℕ) = s.A + 1 := by norm_num; ring
    rw [hx, expVal_A1]
    congr 1; omega
  have hw_tail : ∀ j, j < N → w' (j + 3) = w j := by
    intro j _
    simp only [w', w, edgeC]
    have hx : s.A + 3 - ((j + 3 : ℕ) : ℤ) = s.A - j := by push_cast; ring
    have hy : s.C - (s.A + 3) + ((j + 3 : ℕ) : ℤ) = s.C - s.A + j := by push_cast; ring
    rw [hx, hy, expVal_old s m (s.A - j) _ (by omega)]
  let f := fun i => match i with | 0 => w' 0 | 1 => w' 1 | 2 => w' 2 | n + 3 => w n
  have hw_fun : ∀ j, j < N + 3 → f j = w' j := by
    intro j hj
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 => exact (hw_tail n (by omega)).symm
  refine altGood_congr (f := f) hw_fun ?_
  have hw_abs : ∀ j, j < N → |w j| ≤ expM0 s m := by
    intro j hj
    have hn := expN_int s
    have hT : T s.A s.B s.C (s.A - j, s.C - s.A + j) := ⟨by omega, by omega, by omega⟩
    exact le_of_lt (expM0_gt_old s m hT)
  have hsum_w : ∀ k, k ≤ N → |altSum w k| ≤ expK s m := by
    intro k hk
    have h1 := altSum_abs_bound w (expM0 s m) N hw_abs hk
    have hm0 : 0 ≤ expM0 s m := by have := expM0_pos s m; omega
    have hkn : (k : ℤ) ≤ (expN s + 3 : ℤ) ^ 4 + 1 := by
      have hk' : k ≤ expN s + 3 := by change k ≤ N at hk; omega
      simpa using pow_le_four_add_one (N := expN s) 1 (by omega) hk'
    unfold expK
    exact le_trans h1 (mul_le_mul_of_nonneg_right hkn hm0)
  have hpb := exp_param_bounds s m
  have hc1p : 0 ≤ expC1 s m := by omega
  have hn_pos : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
    simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
  have hc2p : 0 ≤ expC2 s m := by nlinarith
  have htri_le : tri (N + 2) ≤ (N + 2 : ℤ) ^ 2 := by simpa using tri_le_sq (N + 2)
  have hpow : (N + 2 : ℤ) ^ 2 ≤ (N + 4 : ℤ) ^ 3 := by
    simpa [N] using expN_pow_le_L3 s 2 (by omega) 2 (by omega) (by omega)
  have h1_bound := expG3_abs_lb s m (k := N + 2) (by omega) le_rfl
  have h2_bound := expG2_abs_lb s m (k := N + 1) le_rfl
  have h3_bound := expG1_abs_lb s m (k := N) le_rfl
  have hw01_lb : ((N : ℤ) + 3) * expC2 s m - ((N + 2 : ℤ) ^ 2 + (N + 1 : ℤ)) * expC1 s m - expM0 s m - 2 * expK s m ≤
      |w' 0 - w' 1| := by
    rw [hw0, hw1, expG3_eq, expG2_eq]
    have hp1 : (-1 : ℤ) ^ (N + 1) = -((-1 : ℤ) ^ N) := by rw [pow_succ]; ring
    have hp2 : (-1 : ℤ) ^ (N + 2) = (-1 : ℤ) ^ N := by rw [pow_add]; norm_num
    have heq : (-1 : ℤ) ^ (N + 2) * (expM' s m + ((N + 2 : ℕ) : ℤ) * expC2 s m + tri (N + 2) * expC1 s m + expA3 s (N + 2)) -
        (-1 : ℤ) ^ (N + 1) * (expC2 s m + ((N + 1 : ℕ) : ℤ) * expC1 s m + expA2 s (N + 1)) =
        (-1 : ℤ) ^ N * (((N : ℤ) + 3) * expC2 s m + (tri (N + 2) + (N + 1 : ℤ)) * expC1 s m + expM' s m + expA3 s (N + 2) + expA2 s (N + 1)) := by
      rw [hp1, hp2]; push_cast; ring
    rw [heq, abs_neg_one_pow_mul]
    have hA2 := abs_le.mp (expA2_le_K s m (k := N + 1) (by omega))
    have hA3 := abs_le.mp (expA3_le_K s m (k := N + 2) (by omega))
    have hm' := abs_le.mp (expM'_abs s m)
    have htri0 := tri_nonneg (N + 2)
    have hpos : 0 ≤ ((N : ℤ) + 3) * expC2 s m + (tri (N + 2) + (N + 1 : ℤ)) * expC1 s m + expM' s m + expA3 s (N + 2) + expA2 s (N + 1) := by
      have h0 : (0 : ℤ) ≤ N := Nat.cast_nonneg _
      nlinarith
    rw [abs_of_nonneg hpos]
    have htc1 : tri (N + 2) * expC1 s m ≤ (N + 2 : ℤ) ^ 2 * expC1 s m :=
      mul_le_mul_of_nonneg_right htri_le hc1p
    have htc0 : 0 ≤ tri (N + 2) * expC1 s m := mul_nonneg htri0 hc1p
    nlinarith
  have h1_le_w01 : |w' 0| + |w' 2| + expK s m < |w' 0 - w' 1| := by
    have h0u : |w' 0| ≤ ((N + 2 : ℕ) : ℤ) * expC2 s m + tri (N + 2) * expC1 s m + expM0 s m + expK s m := by
      rw [hw0]; exact h1_bound.2
    have h2u : |w' 2| ≤ expC1 s m + expK s m := by rw [hw2]; exact h3_bound.2
    have htc1 : tri (N + 2) * expC1 s m ≤ (N + 2 : ℤ) ^ 2 * expC1 s m :=
      mul_le_mul_of_nonneg_right htri_le hc1p
    have hbig : (2 * (N + 2 : ℤ) ^ 2 + (N + 2 : ℤ)) * expC1 s m + 2 * expM0 s m + 5 * expK s m < expC2 s m := by
      have hL1 : 2 * (N + 2 : ℤ) ^ 2 + (N + 2 : ℤ) ≤ (N + 4 : ℤ) ^ 3 := by
        have hsq : 2 * (N + 2 : ℤ) ^ 2 ≤ 2 * (N + 4 : ℤ) ^ 2 := by
          have : (0 : ℤ) ≤ N := Nat.cast_nonneg _; nlinarith
        have hcub : 2 * (N + 4 : ℤ) ^ 2 + (N + 4 : ℤ) ≤ (N + 4 : ℤ) ^ 3 := by
          have h4 : (4 : ℤ) ≤ N + 4 := by omega
          nlinarith [sq_nonneg ((N : ℤ) + 4)]
        linarith
      have hL2 : (2 * (N + 2 : ℤ) ^ 2 + (N + 2 : ℤ)) * expC1 s m ≤ ((N + 4 : ℤ) ^ 3) * expC1 s m :=
        mul_le_mul_of_nonneg_right hL1 hc1p
      linarith
    push_cast at h0u
    linarith only [hw01_lb, h0u, h2u, htc1, hbig]
  have hw01_pos : 0 < |w' 0 - w' 1| := by
    have h0 := abs_nonneg (w' 0)
    have h2 := abs_nonneg (w' 2)
    have hk : 0 ≤ expK s m := by linarith only [hpb.1, hpb.2.1]
    linarith only [h0, h2, hk, h1_le_w01]
  suffices h : ∀ k₁ k₂, k₁ < k₂ → k₂ ≤ N + 3 → k₁ % 2 = k₂ % 2 →
      altSum f k₁ ≠ altSum f k₂ by
    intro k₁ k₂ hk1 hk2 hpar heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd heq (h k₁ k₂ hlt hk2 hpar)
    · rfl
    · exact absurd heq.symm (h k₂ k₁ hgt hk1 hpar.symm)
  intro k₁ k₂ hlt hk2 hpar heq
  cases k₁ with
  | zero =>
    have hf0 : altSum f 0 = 0 := rfl
    rw [hf0] at heq
    rcases (show k₂ = 2 ∨ ∃ j, k₂ = j + 3 ∧ j ≤ N by
      rcases k₂ with _ | _ | _ | j
      · omega
      · omega
      · exact Or.inl rfl
      · exact Or.inr ⟨j, rfl, by omega⟩) with rfl | ⟨j, rfl, hj⟩
    · have hf2 : altSum f 2 = w' 0 - w' 1 := by simp [f, altSum]; ring
      rw [hf2] at heq
      have hzero : |w' 0 - w' 1| = 0 := by rw [← heq, abs_zero]
      linarith only [hzero, hw01_pos]
    · have hfj : altSum f (j + 3) = w' 0 - w' 1 + w' 2 - altSum w j :=
        altSum_prepend3 (w' 0) (w' 1) (w' 2) w j
      rw [hfj] at heq
      have h1 : |w' 0 - w' 1| = |w' 2 - altSum w j| := by
        rw [show w' 0 - w' 1 = -(w' 2 - altSum w j) by linarith only [heq], abs_neg]
      have h2 : |w' 2 - altSum w j| ≤ |w' 2| + expK s m := by
        have ha : |w' 2 - altSum w j| ≤ |w' 2| + |altSum w j| := abs_sub _ _
        have hb := hsum_w j hj
        linarith only [ha, hb]
      have h3 : 0 ≤ |w' 0| := abs_nonneg _
      linarith only [h1, h2, h3, h1_le_w01]
  | succ k₁ =>
    cases k₁ with
    | zero =>
      have hf1 : altSum f 1 = w' 0 := by simp [f, altSum]
      have hk2_ge3 : ∃ j, k₂ = j + 3 ∧ j ≤ N := by
        rcases k₂ with _ | _ | _ | j <;> [omega; omega; omega; exact ⟨j, rfl, by omega⟩]
      rcases hk2_ge3 with ⟨j, rfl, hj⟩
      have hfj : altSum f (j + 3) = w' 0 - w' 1 + w' 2 - altSum w j :=
        altSum_prepend3 (w' 0) (w' 1) (w' 2) w j
      rw [hf1, hfj] at heq
      have h1 : |w' 0 - w' 1| = |w' 0 - (w' 2 - altSum w j)| := by
        congr 1; linarith only [heq]
      have h2 : |w' 0 - (w' 2 - altSum w j)| ≤ |w' 0| + |w' 2| + expK s m := by
        have hsub1 : |w' 0 - (w' 2 - altSum w j)| ≤ |w' 0| + |w' 2 - altSum w j| := abs_sub _ _
        have hsub2 : |w' 2 - altSum w j| ≤ |w' 2| + |altSum w j| := abs_sub _ _
        have hb := hsum_w j hj
        linarith only [hsub1, hsub2, hb]
      linarith only [h1, h2, h1_le_w01]
    | succ k₁ =>
      cases k₁ with
      | zero =>
        have hf2 : altSum f 2 = w' 0 - w' 1 := by simp [f, altSum]; ring
        have hk2_ge3 : ∃ j, k₂ = j + 3 ∧ j ≤ N := by
          rcases k₂ with _ | _ | _ | j <;> [omega; omega; omega; exact ⟨j, rfl, by omega⟩]
        rcases hk2_ge3 with ⟨j, rfl, hj⟩
        have hfj : altSum f (j + 3) = w' 0 - w' 1 + w' 2 - altSum w j :=
          altSum_prepend3 (w' 0) (w' 1) (w' 2) w j
        rw [hf2, hfj] at heq
        have hw2_lb : expC1 s m - expK s m ≤ |w' 2| := by rw [hw2]; exact h3_bound.1
        have heqw : w' 2 = altSum w j := by linarith only [heq]
        have hw2_ub : |w' 2| ≤ expK s m := by rw [heqw]; exact hsum_w j hj
        linarith only [hw2_lb, hw2_ub, hpb.1, hpb.2.1, hpb.2.2.1]
      | succ j₁ =>
        have hk2_ge3 : ∃ j₂, k₂ = j₂ + 3 ∧ j₂ ≤ N := by
          rcases k₂ with _ | _ | _ | j₂ <;> [omega; omega; omega; exact ⟨j₂, rfl, by omega⟩]
        rcases hk2_ge3 with ⟨j₂, rfl, hj2⟩
        have hfj1 : altSum f (j₁ + 3) = w' 0 - w' 1 + w' 2 - altSum w j₁ :=
          altSum_prepend3 (w' 0) (w' 1) (w' 2) w j₁
        have hfj2 : altSum f (j₂ + 3) = w' 0 - w' 1 + w' 2 - altSum w j₂ :=
          altSum_prepend3 (w' 0) (w' 1) (w' 2) w j₂
        rw [hfj1, hfj2] at heq
        have hweq : altSum w j₁ = altSum w j₂ := by linarith only [heq]
        have hjlt : j₁ < j₂ := by
          have : j₁ + 3 < j₂ + 3 := hlt
          exact Nat.lt_of_add_lt_add_right this
        have hpar_j : j₁ % 2 = j₂ % 2 := by
          clear hw01_lb h1_le_w01 hw01_pos h1_bound h2_bound h3_bound
          omega
        have hjeq := s.altC j₁ j₂ (le_trans (le_of_lt hjlt) hj2) hj2 hpar_j hweq
        exact absurd hjeq (ne_of_lt hjlt)

noncomputable def expandX (s : State) (m : ℤ) : State where
  A := s.A + 3
  B := s.B
  C := s.C
  hABC := by have := s.hABC; omega
  val := expVal s m
  bound := ((expN s + 4 : ℤ) ^ 3) * expC2 s m
  hbound0 := by
    have hpb := exp_param_bounds s m
    have hc1p : 0 ≤ expC1 s m := by omega
    have hL : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
      simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
    have hc2 : 0 ≤ expC2 s m := by nlinarith
    exact mul_nonneg (by omega) hc2
  hbound := by
    intro p hp
    rcases p with ⟨x, y⟩
    rcases hp with ⟨hx, hy, hxy⟩
    have hpb := exp_param_bounds s m
    have hc1p : 0 ≤ expC1 s m := by omega
    have hn_pos : (64 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := expL_cubed_ge s
    have hc2p : 0 ≤ expC2 s m := by nlinarith only [hpb.1, hpb.2.1, hpb.2.2.1, hpb.2.2.2, hn_pos, hc1p]
    have hn := expN_int s
    by_cases h1 : x = s.A + 1
    · subst h1; rw [expVal_A1]
      have hk : (s.B - y).toNat ≤ expN s := by omega
      have h := (expG1_abs_lb s m hk).2
      nlinarith only [h, hpb.1, hpb.2.1, hpb.2.2.1, hpb.2.2.2, hn_pos, hc1p, hc2p]
    · by_cases h2 : x = s.A + 2
      · subst h2; rw [expVal_A2]
        have hk : (s.B - y).toNat ≤ expN s + 1 := by omega
        have h := (expG2_abs_lb s m hk).2
        have hL : (expN s + 1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
          simpa using expN_pow_le_L3 s 1 (by omega) 1 (by omega) (by omega)
        have hL1 : (expN s + 1 : ℤ) * expC1 s m ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m :=
          mul_le_mul_of_nonneg_right hL hc1p
        have hL2 : 64 * expC2 s m ≤ ((expN s + 4 : ℤ) ^ 3) * expC2 s m := by nlinarith only [hn_pos, hc2p]
        linarith only [h, hL1, hL2, hc2p, hpb.1, hpb.2.1, hpb.2.2.1, hpb.2.2.2]
      · by_cases h3 : x = s.A + 3
        · subst h3; rw [expVal_A3]
          have hk : (s.B - y).toNat ≤ expN s + 2 := by omega
          by_cases hk0 : (s.B - y).toNat = 0
          · rw [hk0]; simp [expG3, colExt]
            have := expM'_abs s m
            nlinarith
          · have h := (expG3_abs_lb s m (by omega) hk).2
            have htri : tri (expN s + 2) ≤ (expN s + 2 : ℤ) ^ 2 := by
              simpa using tri_le_sq (expN s + 2)
            have hpow : (expN s + 2 : ℤ) ^ 2 ≤ (expN s + 4 : ℤ) ^ 3 := by
              simpa using expN_pow_le_L3 s 2 (by omega) 2 (by omega) (by omega)
            have hkb : ((s.B - y).toNat : ℤ) ≤ expN s + 2 := by exact_mod_cast hk
            have htri_mul : tri (expN s + 2) * expC1 s m ≤ ((expN s + 4 : ℤ) ^ 3) * expC1 s m :=
              mul_le_mul_of_nonneg_right (le_trans htri hpow) hc1p
            have hkb_mul : ((s.B - y).toNat : ℤ) * expC2 s m ≤ (expN s + 2 : ℤ) * expC2 s m :=
              mul_le_mul_of_nonneg_right hkb hc2p
            have hpoly : (expN s + 3 : ℤ) * expC2 s m ≤ ((expN s + 4 : ℤ) ^ 3) * expC2 s m := by
              have hL3 : (expN s + 3 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
                simpa using expN_pow_le_L3 s 3 (by omega) 1 (by omega) (by omega)
              nlinarith
            linarith
        · have hxle : x ≤ s.A := by omega
          rw [expVal_old s m x y hxle]
          have h := le_of_lt (expM0_gt_old s m (p := (x, y)) ⟨hxle, hy, hxy⟩)
          nlinarith
  inj := by
    suffices h : ∀ x₁ y₁ x₂ y₂, x₁ ≤ x₂ →
        T (s.A + 3) s.B s.C (x₁, y₁) → T (s.A + 3) s.B s.C (x₂, y₂) →
        expVal s m (x₁, y₁) = expVal s m (x₂, y₂) → (x₁, y₁) = (x₂, y₂) by
      intro p q hp hq heq
      rcases p with ⟨x₁, y₁⟩
      rcases q with ⟨x₂, y₂⟩
      rcases le_total x₁ x₂ with hle | hle
      · exact h x₁ y₁ x₂ y₂ hle hp hq heq
      · exact (h x₂ y₂ x₁ y₁ hle hq hp heq.symm).symm
    intro x₁ y₁ x₂ y₂ hle ⟨hx1, hy1, hxy1⟩ ⟨hx2, hy2, hxy2⟩ heq
    have hn := expN_int s
    have hpb := exp_param_bounds s m
    have hc1p : 0 ≤ expC1 s m := by omega
    have hn_pos : (1 : ℤ) ≤ (expN s + 4 : ℤ) ^ 3 := by
      simpa using expN_pow_le_L3 s 0 (by omega) 0 (by omega) (by omega)
    have hc2p : 0 ≤ expC2 s m := by nlinarith
    by_cases h1old : x₁ ≤ s.A
    · rw [expVal_old s m x₁ y₁ h1old] at heq
      have hold := expM0_gt_old s m (p := (x₁, y₁)) ⟨h1old, hy1, hxy1⟩
      by_cases h2old : x₂ ≤ s.A
      · rw [expVal_old s m x₂ y₂ h2old] at heq
        exact s.inj (x₁, y₁) (x₂, y₂) ⟨h1old, hy1, hxy1⟩ ⟨h2old, hy2, hxy2⟩ heq
      · by_cases h21 : x₂ = s.A + 1
        · subst h21; rw [expVal_A1] at heq
          have hlt := expG1_gt_old s m (k := (s.B - y₂).toNat) (by omega)
          rw [← heq] at hlt; omega
        · by_cases h22 : x₂ = s.A + 2
          · subst h22; rw [expVal_A2] at heq
            have hlt := expG2_gt_old s m (k := (s.B - y₂).toNat) (by omega)
            rw [← heq] at hlt; omega
          · have h23 : x₂ = s.A + 3 := by omega
            subst h23; rw [expVal_A3] at heq
            by_cases hk0 : (s.B - y₂).toNat = 0
            · rw [hk0] at heq
              have hg30 : expG3 s m 0 = expM' s m := by simp [expG3, colExt]
              rw [hg30] at heq
              exact absurd heq (expM'_not_old s m ⟨h1old, hy1, hxy1⟩)
            · have hlt := expG3_gt_old s m (k := (s.B - y₂).toNat) (by omega) (by omega)
              rw [← heq] at hlt; omega
    · by_cases h11 : x₁ = s.A + 1
      · subst h11; rw [expVal_A1] at heq
        by_cases h21 : x₂ = s.A + 1
        · subst h21; rw [expVal_A1] at heq
          have hk := expG1_inj s m (k₁ := (s.B - y₁).toNat) (k₂ := (s.B - y₂).toNat)
            (by omega) (by omega) heq
          ext <;> omega
        · by_cases h22 : x₂ = s.A + 2
          · subst h22; rw [expVal_A2] at heq
            have hlt := exp_vals_lt s m (k₁ := (s.B - y₁).toNat) (k₂ := (s.B - y₂).toNat)
              (by omega) (by omega)
            rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
          · have h23 : x₂ = s.A + 3 := by omega
            subst h23; rw [expVal_A3] at heq
            by_cases hk0 : (s.B - y₂).toNat = 0
            · rw [hk0] at heq
              have hg30 : expG3 s m 0 = expM' s m := by simp [expG3, colExt]
              rw [hg30] at heq
              have hlt := expG1_gt_old s m (k := (s.B - y₁).toNat) (by omega)
              have hm' := expM'_abs s m
              rw [heq] at hlt; omega
            · have hlt := expG3_gt_G1 s m (k₁ := (s.B - y₁).toNat) (k₂ := (s.B - y₂).toNat)
                (by omega) (by omega) (by omega)
              rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
      · by_cases h12 : x₁ = s.A + 2
        · subst h12; rw [expVal_A2] at heq
          by_cases h22 : x₂ = s.A + 2
          · subst h22; rw [expVal_A2] at heq
            have hk := expG2_inj s m (k₁ := (s.B - y₁).toNat) (k₂ := (s.B - y₂).toNat)
              (by omega) (by omega) heq
            ext <;> omega
          · have h23 : x₂ = s.A + 3 := by omega
            subst h23; rw [expVal_A3] at heq
            rcases (show (s.B - y₂).toNat = 0 ∨ (s.B - y₂).toNat = 1 ∨ 2 ≤ (s.B - y₂).toNat by omega)
              with hk0 | hk1' | hk2'
            · rw [hk0] at heq
              have hg30 : expG3 s m 0 = expM' s m := by simp [expG3, colExt]
              rw [hg30] at heq
              have hlt := expG2_gt_old s m (k := (s.B - y₁).toNat) (by omega)
              have hm' := expM'_abs s m
              rw [heq] at hlt; omega
            · rw [hk1'] at heq
              exact absurd heq (expG3_1_ne_G2 s m (by omega))
            · have hlt := expG3_ge2_gt_G2 s m (k₁ := (s.B - y₁).toNat) (k₂ := (s.B - y₂).toNat)
                (by omega) hk2' (by omega)
              rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
        · have h13 : x₁ = s.A + 3 := by omega
          have h23 : x₂ = s.A + 3 := by omega
          subst h13; rw [h23, expVal_A3, expVal_A3] at heq
          have hk := expG3_inj s m (k₁ := (s.B - y₁).toNat) (k₂ := (s.B - y₂).toNat)
            (by omega) (by omega) heq
          ext <;> omega
  eq0 := by
    intro x y h1 h2 h3
    rcases h1 with ⟨hx1, hy1, hxy1⟩
    rcases h2 with ⟨hx2, hy2, hxy2⟩
    rcases h3 with ⟨hx3, hy3, hxy3⟩
    have hn := expN_int s
    by_cases ha1 : x = s.A + 1
    · subst ha1
      have hk_succ : (s.B - (y - 1)).toNat = (s.B - y).toNat + 1 := by omega
      have hk_lt : (s.B - y).toNat < expN s := by omega
      have hk_eq : s.B - ((s.B - y).toNat : ℤ) = y := by omega
      rw [expVal_A1, expVal_A1, show s.A + 1 - 1 = s.A by ring,
        expVal_old s m s.A y le_rfl, hk_succ]
      change expG1 s m (s.B - y).toNat + expG1 s m ((s.B - y).toNat + 1) +
          s.val (s.A, y) = 0
      unfold expG1
      rw [colExt]
      have hg0 : expG0 s (s.B - y).toNat = s.val (s.A, y) := by
        simp only [expG0, hk_lt, if_pos]
        rw [hk_eq]
      rw [hg0]
      ring
    · by_cases ha2 : x = s.A + 2
      · subst ha2
        have hk_succ : (s.B - (y - 1)).toNat = (s.B - y).toNat + 1 := by omega
        rw [expVal_A2, expVal_A2, show s.A + 2 - 1 = s.A + 1 by ring, expVal_A1, hk_succ]
        change expG2 s m (s.B - y).toNat + expG2 s m ((s.B - y).toNat + 1) +
            expG1 s m (s.B - y).toNat = 0
        unfold expG2
        rw [colExt]
        ring
      · by_cases ha3 : x = s.A + 3
        · subst ha3
          have hk_succ : (s.B - (y - 1)).toNat = (s.B - y).toNat + 1 := by omega
          rw [expVal_A3, expVal_A3, show s.A + 3 - 1 = s.A + 2 by ring, expVal_A2, hk_succ]
          change expG3 s m (s.B - y).toNat + expG3 s m ((s.B - y).toNat + 1) +
              expG2 s m (s.B - y).toNat = 0
          unfold expG3
          rw [colExt]
          ring
        · have hxle : x ≤ s.A := by omega
          rw [expVal_old s m x y hxle, expVal_old s m x (y - 1) hxle,
            expVal_old s m (x - 1) y (by omega)]
          exact s.eq0 x y ⟨hxle, hy1, hxy1⟩ ⟨hxle, hy2, hxy2⟩ ⟨by omega, hy3, hxy3⟩
  altX := by
    have hlen : (s.A + 3 + s.B - s.C).toNat + 1 = expN s + 3 := by
      have hn := expN_int s; omega
    rw [hlen]
    exact expAltX_good s m
  altC := by
    have hlen : (s.A + 3 + s.B - s.C).toNat + 1 = expN s + 3 := by
      have hn := expN_int s; omega
    rw [hlen]
    exact expAltC_good s m
  altY := by
    have hlen : (s.A + 3 + s.B - s.C).toNat + 1 = expN s + 3 := by
      have hn := expN_int s; omega
    rw [hlen]
    exact expAltY_good s m

lemma expandX_agrees (s : State) (m : ℤ) {p : ℤ × ℤ} (hp : T s.A s.B s.C p) :
    (expandX s m).val p = s.val p := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨hx, _, _⟩
  exact expVal_old s m x y hx

lemma expandX_hits (s : State) (m : ℤ) :
    ∃ p, T (s.A + 3) s.B s.C p ∧ (expandX s m).val p = m := by
  by_cases h : ∃ p, T s.A s.B s.C p ∧ s.val p = m
  · rcases h with ⟨p, hp, hval⟩
    refine ⟨p, ⟨by have := hp.1; omega, hp.2.1, hp.2.2⟩, ?_⟩
    rw [expandX_agrees s m hp, hval]
  · refine ⟨(s.A + 3, s.B), ⟨by omega, le_rfl, ?_⟩, ?_⟩
    · have := s.hABC; omega
    · change expVal s m (s.A + 3, s.B) = m
      rw [expVal_A3]
      simp [expG3, colExt, expM', h]

end ExpandX

def initState : State where
  A := 0
  B := 0
  C := 0
  hABC := le_rfl
  val := fun _ => 0
  bound := 0
  hbound0 := le_rfl
  hbound := by intro p _; simp
  inj := by
    intro p q hp hq _
    rcases p with ⟨x1, y1⟩
    rcases q with ⟨x2, y2⟩
    rcases hp with ⟨h1, h2, h3⟩
    rcases hq with ⟨h4, h5, h6⟩
    ext <;> omega
  eq0 := by
    intro x y h1 h2 h3
    rcases h1 with ⟨a1, a2, a3⟩
    rcases h2 with ⟨b1, b2, b3⟩
    rcases h3 with ⟨c1, c2, c3⟩
    omega
  altX := by
    intro k₁ k₂ hk1 hk2 hpar _
    have : k₁ ≤ 1 := hk1
    have : k₂ ≤ 1 := hk2
    omega
  altC := by
    intro k₁ k₂ hk1 hk2 hpar _
    have : k₁ ≤ 1 := hk1
    have : k₂ ≤ 1 := hk2
    omega
  altY := by
    intro k₁ k₂ hk1 hk2 hpar _
    have : k₁ ≤ 1 := hk1
    have : k₂ ≤ 1 := hk2
    omega

noncomputable def stepState (n : ℕ) (s : State) : State :=
  let m : ℤ := Equiv.intEquivNat.symm n
  if n % 3 = 0 then expandX s m
  else if n % 3 = 1 then rotState (rotState (expandX (rotState s) m))
  else rotState (expandX (rotState (rotState s)) m)

lemma stepState_agrees (n : ℕ) (s : State) {p : ℤ × ℤ} (hp : T s.A s.B s.C p) :
    (stepState n s).val p = s.val p := by
  unfold stepState
  split_ifs with h0 h1
  · exact expandX_agrees s _ hp
  · simp only [rotState]
    have hp1 : T (rotState s).A (rotState s).B (rotState s).C (rot p) := by
      simpa [rotState] using T_rot hp
    have heq := expandX_agrees (rotState s) (Equiv.intEquivNat.symm n) hp1
    simp only [rotState] at heq
    rw [rotInv_rotInv, heq, rotInv_rot]
  · simp only [rotState]
    have hp2 : T (rotState (rotState s)).A (rotState (rotState s)).B (rotState (rotState s)).C (rot (rot p)) := by
      have hp1 : T (rotState s).A (rotState s).B (rotState s).C (rot p) := T_rot hp
      have hp2' := T_rot hp1
      simpa [rotState] using hp2'
    have heq := expandX_agrees (rotState (rotState s)) (Equiv.intEquivNat.symm n) hp2
    simp only [rotState] at heq
    have hinv : rotInv p = rot (rot p) := by
      rcases p with ⟨x, y⟩; ext <;> simp [rot, rotInv] <;> ring
    rw [hinv, heq, rotInv_rot, rotInv_rot]

lemma stepState_hits (n : ℕ) (s : State) :
    ∃ p, T (stepState n s).A (stepState n s).B (stepState n s).C p ∧
      (stepState n s).val p = Equiv.intEquivNat.symm n := by
  unfold stepState
  split_ifs with h0 h1
  · exact expandX_hits s _
  · rcases expandX_hits (rotState s) (Equiv.intEquivNat.symm n) with ⟨q, hq, hval⟩
    refine ⟨rotInv q, ?_, ?_⟩
    · have hq' : T (s.B + 3) (-s.C) (-s.A) q := by simpa [rotState] using hq
      have hq1 : T s.A (s.B + 3) s.C (rotInv q) := T_rotInv hq'
      have a1 : -(s.B + 3) = -s.B - 3 := by ring
      have a2 : - -s.C = s.C := by ring
      have a3 : - -s.A = s.A := by ring
      simp only [rotState, expandX]
      rcases hq1 with ⟨c1, c2, c3⟩
      exact ⟨by omega, by omega, by omega⟩
    · simp only [rotState]
      rw [rotInv_rotInv, rot_rotInv]
      exact hval
  · rcases expandX_hits (rotState (rotState s)) (Equiv.intEquivNat.symm n) with ⟨q, hq, hval⟩
    refine ⟨rot q, ?_, ?_⟩
    · have hq' : T (-s.C + 3) s.A (-s.B) q := by simpa [rotState] using hq
      have hq1 : T s.A (-(-s.B)) (-(-s.C + 3)) (rot q) := T_rot hq'
      simp only [rotState, expandX]
      rcases hq1 with ⟨c1, c2, c3⟩
      exact ⟨by omega, by omega, by omega⟩
    · simp only [rotState]
      rw [rotInv_rot]
      exact hval

lemma stepState_bounds (n : ℕ) (s : State) :
    (n % 3 = 0 → (stepState n s).A = s.A + 3 ∧ (stepState n s).B = s.B ∧ (stepState n s).C = s.C) ∧
    (n % 3 = 1 → (stepState n s).A = s.A ∧ (stepState n s).B = s.B + 3 ∧ (stepState n s).C = s.C) ∧
    (n % 3 = 2 → (stepState n s).A = s.A ∧ (stepState n s).B = s.B ∧ (stepState n s).C = s.C - 3) := by
  unfold stepState
  refine ⟨?_, ?_, ?_⟩
  · intro h0; rw [if_pos h0]; simp [expandX]
  · intro h1
    rw [if_neg (by omega), if_pos h1]
    simp only [rotState, expandX]
    refine ⟨by ring, by ring, by ring⟩
  · intro h2
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [rotState, expandX]
    refine ⟨by ring, by ring, by ring⟩

noncomputable def seq : ℕ → State
  | 0 => initState
  | n + 1 => stepState n (seq n)

lemma seq_coords (k : ℕ) :
    (seq (3 * k)).A = 3 * (k : ℤ) ∧
    (seq (3 * k)).B = 3 * (k : ℤ) ∧
    (seq (3 * k)).C = -3 * (k : ℤ) := by
  induction k with
  | zero => simp [seq, initState]
  | succ k ih =>
    have h0 := (stepState_bounds (3 * k) (seq (3 * k))).1 (by omega)
    have h1 := (stepState_bounds (3 * k + 1) (seq (3 * k + 1))).2.1 (by omega)
    have h2 := (stepState_bounds (3 * k + 2) (seq (3 * k + 2))).2.2 (by omega)
    have h3 : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
    rw [h3]
    have s1 : (seq (3 * k + 1)).A = (seq (3 * k)).A + 3 ∧
        (seq (3 * k + 1)).B = (seq (3 * k)).B ∧
        (seq (3 * k + 1)).C = (seq (3 * k)).C := h0
    have s2 : (seq (3 * k + 2)).A = (seq (3 * k + 1)).A ∧
        (seq (3 * k + 2)).B = (seq (3 * k + 1)).B + 3 ∧
        (seq (3 * k + 2)).C = (seq (3 * k + 1)).C := h1
    have s3 : (seq (3 * k + 2 + 1)).A = (seq (3 * k + 2)).A ∧
        (seq (3 * k + 2 + 1)).B = (seq (3 * k + 2)).B ∧
        (seq (3 * k + 2 + 1)).C = (seq (3 * k + 2)).C - 3 := h2
    push_cast
    omega

lemma seq_mono_T {m n : ℕ} (hmn : m ≤ n) {p : ℤ × ℤ}
    (hp : T (seq m).A (seq m).B (seq m).C p) :
    T (seq n).A (seq n).B (seq n).C p ∧ (seq n).val p = (seq m).val p := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact ⟨hp, rfl⟩
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; exact ⟨hp, rfl⟩
    · have hm : m ≤ n := by omega
      rcases ih hm with ⟨hp_n, hval_n⟩
      have hb := stepState_bounds n (seq n)
      have hp_succ : T (seq (n + 1)).A (seq (n + 1)).B (seq (n + 1)).C p := by
        rcases hp_n with ⟨h1, h2, h3⟩
        rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1m | h2m
        · rcases hb.1 h0 with ⟨ha, hbb, hc⟩
          change T (stepState n (seq n)).A (stepState n (seq n)).B (stepState n (seq n)).C p
          refine ⟨by omega, by omega, by omega⟩
        · rcases hb.2.1 h1m with ⟨ha, hbb, hc⟩
          change T (stepState n (seq n)).A (stepState n (seq n)).B (stepState n (seq n)).C p
          refine ⟨by omega, by omega, by omega⟩
        · rcases hb.2.2 h2m with ⟨ha, hbb, hc⟩
          change T (stepState n (seq n)).A (stepState n (seq n)).B (stepState n (seq n)).C p
          refine ⟨by omega, by omega, by omega⟩
      refine ⟨hp_succ, ?_⟩
      change (stepState n (seq n)).val p = (seq m).val p
      rw [stepState_agrees n (seq n) hp_n, hval_n]

def ptIdx (p : ℤ × ℤ) : ℕ := 3 * (p.1.natAbs + p.2.natAbs + 1)

lemma pt_in_T_ptIdx (p : ℤ × ℤ) :
    T (seq (ptIdx p)).A (seq (ptIdx p)).B (seq (ptIdx p)).C p := by
  rcases seq_coords (p.1.natAbs + p.2.natAbs + 1) with ⟨ha, hb, hc⟩
  unfold ptIdx T
  rw [ha, hb, hc]
  omega

noncomputable def globalF (p : ℤ × ℤ) : ℤ :=
  (seq (ptIdx p)).val p

lemma globalF_eq_of_T {n : ℕ} {p : ℤ × ℤ} (hp : T (seq n).A (seq n).B (seq n).C p) :
    globalF p = (seq n).val p := by
  unfold globalF
  have h1 := (seq_mono_T (le_max_left n (ptIdx p)) hp).2
  have h2 := (seq_mono_T (le_max_right n (ptIdx p)) (pt_in_T_ptIdx p)).2
  linarith

end Sol337003

theorem OMA.solution : type_of% @OMA.S_mo_337003.main := by
  refine ⟨Sol337003.globalF, ⟨?_, ?_⟩, ?_⟩
  · intro p q heq
    let n := max (Sol337003.ptIdx p) (Sol337003.ptIdx q)
    have hp : Sol337003.T (Sol337003.seq n).A (Sol337003.seq n).B (Sol337003.seq n).C p :=
      (Sol337003.seq_mono_T (le_max_left (Sol337003.ptIdx p) (Sol337003.ptIdx q))
        (Sol337003.pt_in_T_ptIdx p)).1
    have hq : Sol337003.T (Sol337003.seq n).A (Sol337003.seq n).B (Sol337003.seq n).C q :=
      (Sol337003.seq_mono_T (le_max_right (Sol337003.ptIdx p) (Sol337003.ptIdx q))
        (Sol337003.pt_in_T_ptIdx q)).1
    have h1 := Sol337003.globalF_eq_of_T hp
    have h2 := Sol337003.globalF_eq_of_T hq
    exact (Sol337003.seq n).inj p q hp hq (by linarith)
  · intro m
    let n := Equiv.intEquivNat m
    rcases Sol337003.stepState_hits n (Sol337003.seq n) with ⟨p, hp, hval⟩
    refine ⟨p, ?_⟩
    have hp' : Sol337003.T (Sol337003.seq (n + 1)).A (Sol337003.seq (n + 1)).B (Sol337003.seq (n + 1)).C p := hp
    rw [Sol337003.globalF_eq_of_T hp']
    change (Sol337003.stepState n (Sol337003.seq n)).val p = m
    rw [hval]
    exact Equiv.intEquivNat.left_inv m
  · intro x y
    let n := max (Sol337003.ptIdx (x, y)) (max (Sol337003.ptIdx (x, y - 1)) (Sol337003.ptIdx (x - 1, y)))
    have h1 : Sol337003.T (Sol337003.seq n).A (Sol337003.seq n).B (Sol337003.seq n).C (x, y) :=
      (Sol337003.seq_mono_T (le_max_left _ _) (Sol337003.pt_in_T_ptIdx (x, y))).1
    have h2 : Sol337003.T (Sol337003.seq n).A (Sol337003.seq n).B (Sol337003.seq n).C (x, y - 1) :=
      (Sol337003.seq_mono_T (le_trans (le_max_left _ _) (le_max_right _ _))
        (Sol337003.pt_in_T_ptIdx (x, y - 1))).1
    have h3 : Sol337003.T (Sol337003.seq n).A (Sol337003.seq n).B (Sol337003.seq n).C (x - 1, y) :=
      (Sol337003.seq_mono_T (le_trans (le_max_right _ _) (le_max_right _ _))
        (Sol337003.pt_in_T_ptIdx (x - 1, y))).1
    rw [Sol337003.globalF_eq_of_T h1, Sol337003.globalF_eq_of_T h2, Sol337003.globalF_eq_of_T h3]
    exact (Sol337003.seq n).eq0 x y h1 h2 h3
