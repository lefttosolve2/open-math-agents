import OMAStatements.S_oeis_a400888

/-!
# OEIS A400888: every positive content occurs

Credit: @econman-aristotle.
The alternating-run column family and its local divisibility obstruction were
studied in csjune's reduction proposal and NOELOO6's partial result:
https://github.com/lefttosolve2/open-math-agents/pull/192249
https://github.com/NOELOO6/lean-conjecture-proofs/blob/main/solutions/A400888.md
Here the column identity is derived directly from the pinned recursive cells,
and an unrestricted block count is selected by an elementary CRT sieve. The two
exceptional exponent classes for each large prime share the same Lucas-order
modulus. The only prime-count estimate used is the elementary Chebyshev bound
for theta.
-/


/-!
Arithmetic core for the A400888 block word. This file does not prove the
surjectivity conjecture: it isolates the prime-divisor obstruction for the
specific word family, independently of its realization in the triangle.
-/

namespace A400888Core

/-- The two lower entries of the even power of the Lucas matrix. -/
def state {R : Type*} [CommRing R] (m : R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 =>
    let u := (state m n).1 + m * (state m n).2
    (u, (state m n).2 + m * u)

theorem det_state {R : Type*} [CommRing R] (m : R) (s : ℕ) :
    (state m s).1 * ((state m s).1 + m * (state m s).2) - (state m s).2 ^ 2 = 1 := by
  induction s with
  | zero => simp [state]
  | succ n ih =>
    simp only [state, Prod.fst, Prod.snd]
    convert ih using 1 <;> ring

theorem state_shape {R : Type*} [CommRing R] (m : R) (s : ℕ) :
    ∃ a b : R, (state m s).1 = 1 + m ^ 2 * a ∧
      (state m s).2 = m * ((s : R) + m ^ 2 * b) := by
  induction s with
  | zero => exact ⟨0, 0, by simp [state], by simp [state]⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    refine ⟨a + (n : R) + m ^ 2 * b, b + (a + (n : R) + m ^ 2 * b), ?_, ?_⟩ <;>
      simp only [state, Prod.fst, Prod.snd, ha, hb, Nat.cast_succ] <;> ring

theorem state_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m : R) (s : ℕ) :
    (f (state m s).1, f (state m s).2) = state (f m) s := by
  induction s with
  | zero => simp [state]
  | succ n ih =>
    have h₁ := congrArg Prod.fst ih
    have h₂ := congrArg Prod.snd ih
    change f (state m n).1 = (state (f m) n).1 at h₁
    change f (state m n).2 = (state (f m) n).2 at h₂
    simp only [state, Prod.fst, Prod.snd, map_add, map_mul]
    rw [h₁, h₂]

/-- Coordinates after the final one-bit deletion, and the Parikh correction. -/
def corr₁ {R : Type*} [CommRing R] (m : R) (s : ℕ) : R :=
  m * ((state m s).2 - s)

def corr₂ {R : Type*} [CommRing R] (m : R) (s : ℕ) : R :=
  (state m s).1 + (state m s).2 + m * s - 1

theorem obstruction {R : Type*} [Field R] {m : R} (hm : m ≠ 0) {s : ℕ}
    (h₁ : corr₁ m s = 0) (h₂ : corr₂ m s = 0) :
    state m s = (1, 0) ∨ ((s : R) - 1) * m - 2 = 0 := by
  have hv : (state m s).2 = s := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hm)
  have hu : (state m s).1 = 1 - (m + 1) * s := by
    unfold corr₂ at h₂
    rw [hv] at h₂
    linear_combination h₂
  have hd := det_state m s
  rw [hu, hv] at hd
  have hprod : (s : R) * (((s : R) - 1) * m - 2) = 0 := by
    calc
      _ = (1 - (m + 1) * (s : R)) * (1 - (m + 1) * (s : R) + m * s) - (s : R) ^ 2 - 1 := by ring
      _ = 0 := by rw [hd, sub_self]
  rcases mul_eq_zero.mp hprod with hs | hs
  · left
    apply Prod.ext
    · simp [hu, hs]
    · simp [hv, hs]
  · exact Or.inr hs

/-- Only a prime also dividing the block count can survive from the block length. -/
theorem corr₁_quot_mod {p m s : ℕ}
    (hm : 0 < m) (hpm : p ∣ m) (hps : ¬ p ∣ s) :
    ¬ (p : ℤ) ∣ corr₁ (m : ℤ) s / (m : ℤ) := by
  obtain ⟨a, b, ha, hb⟩ := state_shape (m : ℤ) s
  have hdiv : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
  have hcontra : ¬ (p : ℤ) ∣ (s : ℤ) := by exact_mod_cast hps
  rw [corr₁, Int.mul_ediv_cancel_left _ (by exact_mod_cast hm.ne')]
  intro hd
  apply hcontra
  have hz : (p : ℤ) ∣ (state (m : ℤ) s).2 := by
    rw [hb]
    exact dvd_mul_of_dvd_left hdiv _
  simpa using dvd_sub hz hd

/-- Multiplying by α with α² = mα + 1 realizes the Lucas matrix. -/
theorem power_state {R : Type*} [CommRing R] (m α : R) (hα : α ^ 2 = m * α + 1)
    (s : ℕ) :
    (α + 1) * α ^ (2 * s) =
      ((state m s).1 + (m + 1) * (state m s).2) * α +
      ((state m s).1 + (state m s).2) := by
  induction s with
  | zero => simp [state]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, ← mul_assoc, ih]
    simp only [state, Prod.fst, Prod.snd]
    linear_combination
      (((state m n).1 + (m + 1) * (state m n).2) * α +
        ((state m n).1 + (state m n).2) +
        m * ((state m n).1 + (m + 1) * (state m n).2)) * hα

theorem linear_factor_identity {R : Type*} [CommRing R] {m α : R}
    (hα : α ^ 2 = m * α + 1) {s : ℕ} (h₁ : corr₁ m s = 0) (h₂ : corr₂ m s = 0)
    (hℓ : ((s : R) - 1) * m - 2 = 0) :
    (α + 1) * α ^ (2 * s + 1) = 1 - α := by
  have hc : (state m s).1 + (m + 1) * (state m s).2 = 1 := by
    unfold corr₁ at h₁
    unfold corr₂ at h₂
    linear_combination h₁ + h₂
  have hd : (state m s).1 + (state m s).2 = -m - 1 := by
    unfold corr₂ at h₂
    linear_combination h₂ - hℓ
  rw [pow_succ, ← mul_assoc, power_state m α hα s, hc, hd, one_mul]
  linear_combination hα

def elimTerm {R : Type*} [CommRing R] (α : R) (m t : ℕ) : R :=
  (α + 1) ^ m * α ^ t - (1 - α) ^ m

/-- Once the exponent relation and the two Frobenius possibilities are supplied,
the prime obstruction reduces to one of two expressions independent of the prime. -/
theorem frobenius_elimination {R : Type*} [CommRing R] {α : R} {m s p : ℕ}
    (hpow : (α + 1) * α ^ (2 * s + 1) = 1 - α)
    (hF : α ^ p = α ∨ α ^ p * α = -1)
    (hexp : (2 * s + 1) * m = p * 2 + (3 * m + 4)) :
    elimTerm α m (3 * m + 6) = 0 ∨ elimTerm α m (3 * m + 2) = 0 := by
  have h := congrArg (fun t : R => t ^ m) hpow
  change ((α + 1) * α ^ (2 * s + 1)) ^ m = (1 - α) ^ m at h
  rw [mul_pow, ← pow_mul, hexp, pow_add, pow_mul] at h
  rcases hF with hF | hF
  · left
    rw [hF, ← pow_add] at h
    have hh : 2 + (3 * m + 4) = 3 * m + 6 := by omega
    rw [hh] at h
    exact sub_eq_zero.mpr h
  · right
    have hcancel : (α ^ p) ^ 2 * α ^ 2 = 1 := by
      rw [← mul_pow, hF]
      ring
    have hh : 3 * m + 4 = 2 + (3 * m + 2) := by omega
    rw [hh, pow_add α 2, ← mul_assoc ((α ^ p) ^ 2), hcancel, one_mul] at h
    exact sub_eq_zero.mpr h

end A400888Core

namespace A400888Proof

open A400888Core

private def step (pq : ℕ × ℕ) (b : ℕ) : ℕ × ℕ :=
  if b = 1 then (pq.1 + pq.2, pq.2) else (pq.1, pq.1 + pq.2)

private def block (m : ℕ) : List ℕ := List.replicate m 0 ++ List.replicate m 1

private def blocks (m s : ℕ) : List ℕ := (List.replicate s (block m)).flatten

def word (m s : ℕ) : List ℕ :=
  blocks m (s - 1) ++ (List.replicate m 0 ++ List.replicate (m - 1) 1)

private theorem blocks_succ (m s : ℕ) : blocks m (s + 1) = blocks m s ++ block m := by
  simp [blocks, List.replicate_add]

private theorem fold_zeros (m p q : ℕ) :
    (List.replicate m 0).foldl step (p, q) = (p, q + m * p) := by
  induction m generalizing p q with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons, step, Nat.zero_ne_one, if_false]
    rw [ih]
    congr 1
    ring

private theorem fold_ones (m p q : ℕ) :
    (List.replicate m 1).foldl step (p, q) = (p + m * q, q) := by
  induction m generalizing p q with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons, step, ↓reduceIte]
    rw [ih]
    congr 1
    ring

private theorem block_fold (m : ℕ) (pq : ℕ × ℕ) :
    (block m).foldl step pq = (pq.1 + m * (pq.2 + m * pq.1), pq.2 + m * pq.1) := by
  rcases pq with ⟨x, y⟩
  simp only [block, List.foldl_append, fold_zeros, fold_ones]

private theorem full_stern (m s : ℕ) :
    let pq := (blocks m s).foldl step (1, 1)
    ((pq.1 : ℤ) = (state (m : ℤ) s).1 + ((m : ℤ) + 1) * (state (m : ℤ) s).2) ∧
    ((pq.2 : ℤ) = (state (m : ℤ) s).1 + (state (m : ℤ) s).2) := by
  induction s with
  | zero => simp [blocks, state]
  | succ s ih =>
    obtain ⟨h₁, h₂⟩ := ih
    simp only [blocks_succ, List.foldl_append, block_fold, Nat.cast_add, Nat.cast_mul, h₁, h₂,
      state, Prod.fst, Prod.snd]
    constructor <;> ring

private theorem zero_count (m s : ℕ) : (blocks m s).count 0 = s * m := by
  induction s with
  | zero => simp [blocks]
  | succ s ih =>
    simp [blocks_succ, block, List.count_append, List.count_replicate, ih, Nat.add_mul]

private theorem one_count (m s : ℕ) : (blocks m s).count 1 = s * m := by
  induction s with
  | zero => simp [blocks]
  | succ s ih =>
    simp [blocks_succ, block, List.count_append, List.count_replicate, ih, Nat.add_mul]

private theorem full_word (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    blocks m s = word m s ++ [1] := by
  conv_lhs => rw [show s = (s - 1) + 1 by omega, blocks_succ]
  unfold word block
  have h : List.replicate m (1 : ℕ) = List.replicate (m - 1) 1 ++ [1] := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, List.replicate_add]
    rfl
  rw [h]
  simp only [List.append_assoc]

theorem exact_coordinates (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    let w := word m s
    let pq := OMA.S_oeis_a400888.sternVector w
    (((pq.1 : ℤ) - (w.count 0 : ℤ)), ((pq.2 : ℤ) + (w.count 1 : ℤ))) =
      (corr₁ (m : ℤ) s, corr₂ (m : ℤ) s) := by
  have hf := full_word m s hm hs
  have hz := zero_count m s
  have ho := one_count m s
  rw [hf] at hz ho
  simp [List.count_append] at hz ho
  have hz' : ((word m s).count 0 : ℤ) = (s : ℤ) * m := by exact_mod_cast hz
  have ho' : ((word m s).count 1 : ℤ) + 1 = (s : ℤ) * m := by exact_mod_cast ho
  have h := full_stern m s
  dsimp at h
  rw [hf, List.foldl_append] at h
  simp only [List.foldl_cons, List.foldl_nil, step, ↓reduceIte, Nat.cast_add] at h
  let q := (word m s).foldl step (1, 1)
  change (↑q.1 + ↑q.2 : ℤ) = _ ∧ (↑q.2 : ℤ) = _ at h
  change ((↑q.1 - ↑((word m s).count 0) : ℤ),
    (↑q.2 + ↑((word m s).count 1) : ℤ)) = _
  obtain ⟨h₁, h₂⟩ := h
  apply Prod.ext
  · simp only [Prod.fst, corr₁, hz']
    linear_combination h₁ - h₂
  · simp only [Prod.snd, corr₂]
    linear_combination h₂ + ho'

/-- This is the exact column-word statement at the explicit block index. -/
def BlockRealization : Prop :=
  ∀ m s : ℕ, 1 ≤ m → 1 ≤ s →
    OMA.S_oeis_a400888.V ((4 ^ s - 1) * 2 ^ (m - 1) - 2) = word m s

/-- The proof obligation left after the column realization: find an index in the
specific Lucas block family with exactly the desired content. -/
def BlockSample : Prop := ∀ m : ℕ, 1 ≤ m → ∃ s : ℕ, 1 ≤ s ∧
  Int.gcd (corr₁ (m : ℤ) s) (corr₂ (m : ℤ) s) = m

theorem root_from_blocks (hword : BlockRealization) (hsamp : BlockSample) :
    type_of% @OMA.S_oeis_a400888.main := by
  intro m hm
  obtain ⟨s, hs, hg⟩ := hsamp m hm
  refine ⟨(4 ^ s - 1) * 2 ^ (m - 1) - 2, ?_⟩
  unfold OMA.S_oeis_a400888.a
  rw [hword m s hm hs]
  have h := congrArg (fun p : ℤ × ℤ => Int.gcd p.1 p.2) (exact_coordinates m s hm hs)
  exact h.trans hg

end A400888Proof

/-! The two bad-exponent classes in the elementary A400888 sieve. -/

namespace A400888Period

open A400888Core

private def mat {R : Type*} [CommRing R] (m : R) : Matrix (Fin 2) (Fin 2) R :=
  !![m, 1; 1, 0]

private def form {R : Type*} [CommRing R] (m : R) (uv : R × R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![uv.1 + m * uv.2, uv.2; uv.2, uv.1]

private theorem pow_form {R : Type*} [CommRing R] (m : R) (s : ℕ) :
    (mat m ^ 2) ^ s = form m (state m s) := by
  induction s with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [form, state, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, ih, pow_two]
    simp only [form, mat, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [state] <;> ring

private def matUnit {R : Type*} [CommRing R] (m : R) :
    (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := mat m
  inv := !![0, 1; 1, -m]
  val_inv := by
    rw [mat, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  inv_val := by
    rw [mat, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

noncomputable def period {p : ℕ} (m : ZMod p) : ℕ := orderOf (matUnit m ^ 2)

theorem period_pos {p : ℕ} [Fact p.Prime] (m : ZMod p) : 0 < period m :=
  orderOf_pos (matUnit m ^ 2)

/-- The two lower entries determine the matrix and hence distinguish its exponents modulo its order. -/
theorem state_eq_iff {p : ℕ} (m : ZMod p) (a b : ℕ) :
    state m a = state m b ↔ a ≡ b [MOD period m] := by
  unfold period
  rw [← pow_eq_pow_iff_modEq]
  constructor
  · intro h
    apply Units.ext
    change (mat m ^ 2) ^ a = (mat m ^ 2) ^ b
    rw [pow_form, pow_form, h]
  · intro h
    have e := congrArg (fun x : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ => x.val) h
    change (mat m ^ 2) ^ a = (mat m ^ 2) ^ b at e
    rw [pow_form, pow_form] at e
    apply Prod.ext
    · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 1 1) e
    · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 1 0) e

/-- In characteristic `p`, a nonidentity element of order `p` in the two-dimensional
matrix algebra would have a repeated eigenvalue. Use trace and determinant directly. -/
theorem period_coprime {p : ℕ} [Fact p.Prime] (m : ZMod p) (h2 : (2 : ZMod p) ≠ 0)
    (hdisc : m ^ 2 + 4 ≠ 0) : p.Coprime (period m) := by
  have hp : p.Prime := Fact.out
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨k, hk⟩
  have hpos := period_pos m
  have hk0 : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hk
    omega
  have hsmall : k < period m := by
    rw [hk]
    nlinarith [hp.two_le]
  let u := (state m k).1
  let v := (state m k).2
  let X := form m (state m k)
  have hpow : X ^ p = 1 := by
    have h := pow_orderOf_eq_one (matUnit m ^ 2)
    change (matUnit m ^ 2) ^ period m = 1 at h
    rw [hk, mul_comm p k, pow_mul] at h
    have hh := congrArg (fun x : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ => x.val) h
    change (((mat m ^ 2) ^ k) ^ p) = 1 at hh
    rwa [pow_form] at hh
  have hn : (X - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right X), hpow, one_pow, sub_self]
  have hn' : (X - 1).det ^ p = 0 := by
    rw [← Matrix.det_pow, hn, Matrix.det_zero]
  have hn'' : (X - 1).det = 0 := by
    by_contra h
    exact pow_ne_zero p h hn'
  have hdet' : (u + m*v - 1) * (u-1) - v*v = 0 := by
    simpa [X, u, v, form, Matrix.det_fin_two, Matrix.sub_apply] using hn''
  have hdet : u * (u + m*v) - v^2 = 1 := det_state m k
  have ht : 2*u+m*v = 2 := by linear_combination hdet - hdet'
  have hz : (m^2+4)*v^2 = 0 := by
    linear_combination (2*u + m*v + 2)*ht - 4*hdet
  have hv : v = 0 := by
    by_contra h
    exact pow_ne_zero 2 h ((mul_eq_zero.mp hz).resolve_left hdisc)
  rw [hv, mul_zero, add_zero] at ht
  have hu : u = 1 := (mul_left_cancel₀ h2) (ht.trans (mul_one _).symm)
  have hs : state m k = state m 0 := by
    rw [state]
    exact Prod.ext hu hv
  exact (Nat.not_dvd_of_pos_of_lt hk0 hsmall)
    (Nat.modEq_zero_iff_dvd.mp ((state_eq_iff m k 0).mp hs))

private theorem bad_state {p : ℕ} [Fact p.Prime] {m : ZMod p} (hm : m ≠ 0) {s : ℕ}
    (h₁ : corr₁ m s = 0) (h₂ : corr₂ m s = 0) :
    state m s = (1 - (m + 1) * (s : ZMod p), (s : ZMod p)) := by
  have hv : (state m s).2 = s := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hm)
  apply Prod.ext
  · change (state m s).1 = 1 - (m + 1) * (s : ZMod p)
    unfold corr₂ at h₂
    rw [hv] at h₂
    linear_combination h₂
  · exact hv

/-- A bad exponent lies in the identity class or one other class modulo `p * period m`.
The second residue is chosen only when the linear branch has a witness. -/
theorem bad_covered {p : ℕ} [Fact p.Prime] (m : ZMod p) (hm : m ≠ 0)
    (hc : p.Coprime (period m)) :
    ∃ b : ℕ, ∀ s : ℕ, corr₁ m s = 0 → corr₂ m s = 0 →
      s ≡ 0 [MOD p * period m] ∨ s ≡ b [MOD p * period m] := by
  classical
  have hzero : ∀ s : ℕ, state m s = (1, 0) → corr₁ m s = 0 → s ≡ 0 [MOD p * period m] := by
    intro s hs h₁
    have hv : (state m s).2 = s := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hm)
    have hcast : (s : ZMod p) = (0 : ℕ) := by rw [hs] at hv; simpa using hv.symm
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    refine ⟨(ZMod.natCast_eq_natCast_iff s 0 p).mp hcast, (state_eq_iff m s 0).mp ?_⟩
    simpa only [state] using hs
  by_cases hb : ∃ b : ℕ, ((b : ZMod p) - 1) * m - 2 = 0 ∧ corr₁ m b = 0 ∧ corr₂ m b = 0
  · obtain ⟨b, hL, h₁b, h₂b⟩ := hb
    refine ⟨b, ?_⟩
    intro s h₁ h₂
    rcases obstruction hm h₁ h₂ with hs | hs
    · exact Or.inl (hzero s hs h₁)
    · right
      have hh : ((s : ZMod p) - (b : ZMod p)) * m = 0 := by
        linear_combination hs - hL
      have he := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hm)
      apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      refine ⟨(ZMod.natCast_eq_natCast_iff s b p).mp he, (state_eq_iff m s b).mp ?_⟩
      rw [bad_state hm h₁ h₂, bad_state hm h₁b h₂b, he]
  · refine ⟨0, ?_⟩
    intro s h₁ h₂
    rcases obstruction hm h₁ h₂ with hs | hs
    · exact Or.inl (hzero s hs h₁)
    · exact (hb ⟨s, hs, h₁, h₂⟩).elim

end A400888Period

/-! Polynomial cardinal bound for the short periods, without logarithms. -/

namespace A400888Bounds

open A400888Core
open Finset
open scoped BigOperators

/-- A nonzero off-diagonal entry of the even Lucas power, indexed from the first power. -/
def entry (m k : ℕ) : ℕ := ((state (m : ℤ) (k+1)).2).toNat

theorem state_growth (m s : ℕ) :
    let x := state (m : ℤ) s
    1 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ ((m : ℤ) + 1) ^ (2*s) := by
  induction s with
  | zero => simp [state]
  | succ s ih =>
    let u := (state (m : ℤ) s).1
    let v := (state (m : ℤ) s).2
    let w : ℤ := m
    obtain ⟨hu, hv, huv⟩ := ih
    change 1 ≤ u at hu
    change 0 ≤ v at hv
    change u+v ≤ (w+1)^(2*s) at huv
    change 1 ≤ u+w*v ∧ 0 ≤ v+w*(u+w*v) ∧
      u+w*v + (v+w*(u+w*v)) ≤ (w+1)^(2*(s+1))
    have hw : 0 ≤ w := Int.natCast_nonneg m
    have h₁ : 1 ≤ u+w*v := by linarith [mul_nonneg hw hv]
    have h₂ : 0 ≤ v+w*(u+w*v) := add_nonneg hv (mul_nonneg hw (by linarith))
    refine ⟨h₁, h₂, ?_⟩
    have h₃ : 0 ≤ w*(w+1)*u + w*v := by positivity
    calc
      _ ≤ (w+1)^2*(u+v) := by nlinarith only [h₃]
      _ ≤ (w+1)^2 * (w+1)^(2*s) := mul_le_mul_of_nonneg_left huv (sq_nonneg _)
      _ = _ := by rw [show 2*(s+1)=2+2*s by omega, pow_add]

private theorem entry_pos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < entry m k := by
  obtain ⟨hu, hv, _⟩ := state_growth m k
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h : 0 < (state (m : ℤ) (k+1)).2 := by
    change (1 : ℤ) ≤ (state (m : ℤ) k).1 at hu
    change (0 : ℤ) ≤ (state (m : ℤ) k).2 at hv
    simp only [state]
    positivity
  unfold entry
  omega

private theorem entry_pow_le (m k : ℕ) : entry m k ≤ 2^(2*m*(k+1)) := by
  obtain ⟨hu, hv, huv⟩ := state_growth m (k+1)
  change 1 ≤ (state (m : ℤ) (k+1)).1 at hu
  change 0 ≤ (state (m : ℤ) (k+1)).2 at hv
  have hb : (m : ℤ) + 1 ≤ (2:ℤ)^m := by
    have h : m < 2^m := Nat.lt_two_pow_self
    exact_mod_cast Nat.succ_le_of_lt h
  have hc : (state (m : ℤ) (k+1)).2 ≤ (2:ℤ)^(2*m*(k+1)) := by
    calc
      _ ≤ ((m : ℤ)+1)^(2*(k+1)) := by linarith
      _ ≤ ((2:ℤ)^m)^(2*(k+1)) := by gcongr <;> positivity
      _ = _ := by rw [← pow_mul, show m*(2*(k+1))=2*m*(k+1) by ring]
  have he : (entry m k : ℤ) = (state (m : ℤ) (k+1)).2 := Int.toNat_of_nonneg hv
  rw [← he] at hc
  exact_mod_cast hc

/-- If each prime in `S` divides one of the first `H` entries, there are at most
`2*m*H^2` of them. This applies in particular to primes of Lucas order at most H. -/
theorem short_order_card {m H : ℕ} (hm : 0 < m) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hentry : ∀ p ∈ S, ∃ k < H, p ∣ entry m k) : S.card ≤ 2*m*H^2 := by
  let N := ∏ k ∈ range H, entry m k
  have hN : 0 < N := Finset.prod_pos fun k _ => entry_pos hm k
  have hupper : N ≤ 2^(2*m*H^2) := by
    calc
      N ≤ ∏ _k ∈ range H, 2^(2*m*H) := by
        apply Finset.prod_le_prod'
        intro k hk
        have h := Nat.succ_le_of_lt (mem_range.mp hk)
        exact (entry_pow_le m k).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h))
      _ = _ := by rw [Finset.prod_const, card_range, ← pow_mul]; congr 1; ring
  have hdvd : (∏ p ∈ S, p) ∣ N := by
    apply Finset.prod_primes_dvd N
    · exact fun p hp => Nat.prime_iff.mp (hprime p hp)
    · intro p hp
      obtain ⟨k, hk, hpk⟩ := hentry p hp
      exact hpk.trans (Finset.dvd_prod_of_mem _ (mem_range.mpr hk))
  have hlower : 2^S.card ≤ ∏ p ∈ S,p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (hprime p hp).two_le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hlower.trans ((Nat.le_of_dvd hN hdvd).trans hupper))

end A400888Bounds

/-! Exact lifting recursions for the A400888 block-column family. -/

namespace A400888Columns

open OMA.S_oeis_a400888 (cells lift V)

def encode (r t : ℕ) : ℕ := 2 * r + t

def entry (e : Bool) (h x : ℕ) : ℕ :=
  encode (2 * (x / 2) + h) (if e then 1 - x % 2 else x % 2)

theorem lift_eq (e : Bool) (h : ℕ) (xs : List ℕ) : lift e h xs = xs.map (entry e h) := rfl

@[simp] theorem row_entry (e : Bool) (h x : ℕ) : (entry e h x) / 2 = 2 * (x / 2) + h := by
  unfold entry encode
  split <;> omega

@[simp] theorem bit_entry (e : Bool) (h x : ℕ) :
    entry e h x % 2 = if e then 1 - x % 2 else x % 2 := by
  unfold entry encode
  split <;> omega

theorem entry_encode (e : Bool) (h r t : ℕ) (ht : t < 2) :
    entry e h (encode r t) = encode (2 * r + h) (if e then 1 - t else t) := by
  have hr : encode r t / 2 = r := by unfold encode; omega
  have hb : encode r t % 2 = t := by unfold encode; omega
  simp [entry, hr, hb]

theorem entry_shift (e : Bool) (x : ℕ) : entry e 1 x = entry e 0 x + 2 := by
  unfold entry encode
  omega

private theorem cells_odd (m : ℕ) :
    cells (2 * m + 1) = lift (decide (m % 3 ≠ 2)) 1 (cells m) := by
  rw [cells]
  have h : (2 * m + 1) / 2 = m := by omega
  simp [h, show 2 * m + 1 ≠ 0 by omega, show (2 * m + 1) % 2 = 1 by omega]

private theorem cells_even (m : ℕ) (hm : 0 < m) :
    cells (2 * m) = lift (decide (m % 3 ≠ 0)) 0 (cells m) ++
      lift (decide (m % 3 ≠ 2)) 0 (cells (m - 1)) := by
  rw [cells]
  simp [show (2 * m) / 2 = m by omega, show 2 * m ≠ 0 by omega, show (2 * m) % 2 ≠ 1 by omega]

private theorem two_pow_mod_three (k : ℕ) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : k % 2 = 0
    · rw [if_pos h, if_neg (show (k + 1) % 2 ≠ 0 by omega)]
    · rw [if_neg h, if_pos (show (k + 1) % 2 = 0 by omega)]

private theorem two_pow_pos (k : ℕ) : 0 < 2 ^ k := by positivity

private theorem two_pow_succ (k : ℕ) : 2 ^ (k + 1) = 2 * 2 ^ k := by ring

private theorem cells_top (k : ℕ) :
    cells (2 ^ k - 1) = [encode (2 ^ k - 1) (if k % 2 = 0 then 1 else 0)] := by
  induction k with
  | zero => simp [cells, encode]
  | succ k ih =>
    have hp := two_pow_pos k
    have hi : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [two_pow_succ]; omega
    have hmod := two_pow_mod_three k
    have hb : (2 ^ k - 1) % 3 ≠ 2 := by split at hmod <;> omega
    conv_lhs => rw [hi, cells_odd, ih, lift_eq, List.map_singleton]
    rw [entry_encode _ _ _ _ (by split <;> omega)]
    simp only [decide_eq_true_eq.mpr hb, if_true, hi]
    by_cases hk : k % 2 = 0
    · simp [hk, show (k+1)%2 ≠ 0 by omega]
    · simp [hk, show (k+1)%2 = 0 by omega]

/-- The descending base column `2^k - 2` (the empty `k=0` case is auxiliary). -/
def base : ℕ → List ℕ
  | 0 => []
  | k + 1 => encode (2 ^ (k + 1) - 2) 1 :: (base k).map (entry true 0)

theorem cells_base (k : ℕ) : cells (2 ^ (k + 1) - 2) = base (k + 1) := by
  induction k with
  | zero => simp [cells, base, encode]
  | succ k ih =>
    have hp := two_pow_pos k
    have hp' : 2 ≤ 2 ^ (k + 1) := by rw [two_pow_succ]; omega
    have hi : 2 ^ (k + 1 + 1) - 2 = 2 * (2 ^ (k + 1) - 1) := by rw [two_pow_succ]; omega
    have htail : 2 ^ (k + 1) - 1 - 1 = 2 ^ (k + 1) - 2 := by omega
    have hmod := two_pow_mod_three (k+1)
    have hm : (2 ^ (k + 1) - 1) % 3 ≠ 2 := by split at hmod <;> omega
    conv_lhs => rw [hi, cells_even _ (by omega), cells_top, htail, ih, lift_eq, lift_eq, List.map_singleton]
    rw [entry_encode _ _ _ _ (by split <;> omega), base]
    simp only [decide_eq_true_eq.mpr hm, Nat.add_zero, List.singleton_append]
    congr 1
    by_cases hk : (k+1)%2=0
    · have hm' : (2 ^ (k + 1) - 1) % 3 = 0 := by rw [if_pos hk] at hmod; omega
      simp [hk, hm', hi]
    · have hm' : (2 ^ (k + 1) - 1) % 3 = 1 := by rw [if_neg hk] at hmod; omega
      simp [hk, hm', hi]

theorem cells_seed (s : ℕ) :
    let a := 4^(s+1)-1
    let xs := base (2*s+1+1)
    3 ≤ a ∧ a % 3 = 0 ∧ cells (a-1) = xs ∧ cells (a-2) = xs.tail.map (·+2) := by
  let k := 2*s+1
  have hk : k%2 ≠ 0 := by dsimp [k]; omega
  have hpv : 2 ≤ 2^k := by
    dsimp [k]
    rw [two_pow_succ]
    have := two_pow_pos (2*s)
    omega
  have he : 4^(s+1) = 2^(k+1) := by
    rw [show (4:ℕ)=2^2 by decide, ← pow_mul, show 2*(s+1)=k+1 by dsimp [k]; omega]
  have hmod : 2^k%3=2 := by simpa [hk] using two_pow_mod_three k
  have hmod' : 2^(k+1)%3=1 := by
    have hm : (k+1)%2=0 := by omega
    simpa [hm] using two_pow_mod_three (k+1)
  have hpv' : 4 ≤ 2^(k+1) := by rw [two_pow_succ]; omega
  change 3 ≤ 4^(s+1)-1 ∧ (4^(s+1)-1)%3=0 ∧
    cells (4^(s+1)-1-1)=base (k+1) ∧
    cells (4^(s+1)-1-2)=(base (k+1)).tail.map (·+2)
  rw [he]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [show 2^(k+1)-1-1=2^(k+1)-2 by omega, cells_base]
  · have hn : 2^(k+1)-1-2 = 2*(2^k-2)+1 := by rw [two_pow_succ]; omega
    have hm : (2^k-2)%3 ≠ 2 := by omega
    have hcell : cells (2^k-2) = base k := by simpa [k] using cells_base (2*s)
    have ht : (base (k+1)).tail = (base k).map (entry true 0) := rfl
    rw [hn, cells_odd, hcell, lift_eq, decide_eq_true_eq.mpr hm, ht, List.map_map]
    exact List.map_congr_left (fun x _ => entry_shift true x)

/-- Once the stem is 0 modulo 3, its two neighboring column families lift uniformly. -/
theorem cells_expand (a h : ℕ) (ha : 3 ≤ a) (ha3 : a % 3 = 0) :
    cells (a * 2 ^ (h+1) - 1) = lift false 1 (cells (a * 2 ^ h - 1)) ∧
    cells (a * 2 ^ (h+1) - 2) = lift true 0 (cells (a * 2 ^ h - 1)) ++
      lift false 0 (cells (a * 2 ^ h - 2)) := by
  let t := a * 2 ^ h
  have ht : 3 ≤ t := by
    have hm : 1 ≤ 2 ^ h := two_pow_pos h
    have := Nat.mul_le_mul_left a hm
    simpa [t] using ha.trans (by simpa using this)
  have ht3 : t % 3 = 0 := by simp [t, Nat.mul_mod, ha3]
  have hm : (t - 1) % 3 = 2 := by omega
  have he : a * 2 ^ (h+1) = 2 * t := by rw [two_pow_succ]; dsimp [t]; ring
  have hodd : 2 * t - 1 = 2 * (t - 1) + 1 := by omega
  have heven : 2 * t - 2 = 2 * (t - 1) := by omega
  have htail : t - 1 - 1 = t - 2 := by omega
  change cells (a*2^(h+1)-1) = lift false 1 (cells (t-1)) ∧
    cells (a*2^(h+1)-2) = lift true 0 (cells (t-1)) ++ lift false 0 (cells (t-2))
  rw [he]
  constructor
  · rw [hodd, cells_odd]
    simp [hm]
  · rw [heven, cells_even _ (by omega), htail]
    simp [hm]

end A400888Columns

/-! Rearrange the actual recursive list of cells into disjoint descending groups. -/

namespace A400888Columns

open OMA.S_oeis_a400888 (cells lift V)

/-- The h successive odd lifts of a single cell with its type unchanged. -/
def rise : ℕ → ℕ → ℕ
  | 0, x => x
  | h+1, x => entry false 1 (rise h x)

/-- Repeated insertions at the front of one descending group. -/
def grp (x : ℕ) (seed : List ℕ) : ℕ → List ℕ
  | 0 => seed
  | h+1 => entry true 0 (rise h x) :: (grp x seed h).map (entry false 0)

/-- All but the last group have one extra cell taken from the next base row. -/
def weave (h : ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => grp x [] h
  | x :: y :: ys => grp x [y+2] h ++ weave h (y :: ys)

private theorem weave_zero : ∀ xs : List ℕ, weave 0 xs = xs.tail.map (·+2)
  | [] => rfl
  | [x] => rfl
  | x :: y :: ys => by
    simp only [weave, grp, List.singleton_append, List.tail_cons, List.map_cons]
    rw [weave_zero (y :: ys), List.tail_cons]

private theorem weave_perm (h : ℕ) : ∀ xs : List ℕ,
    (weave (h+1) xs).Perm
      ((xs.map (fun x => entry true 0 (rise h x))) ++ (weave h xs).map (entry false 0))
  | [] => .refl _
  | [x] => .refl _
  | x :: y :: ys => by
    change (entry true 0 (rise h x) :: (grp x [y+2] h).map (entry false 0) ++ weave (h+1) (y::ys)).Perm _
    simp only [List.map_cons, List.cons_append, weave, List.map_append]
    apply List.Perm.cons
    let L := (grp x [y+2] h).map (entry false 0)
    let M := (y::ys).map (fun z => entry true 0 (rise h z))
    let R := (weave h (y::ys)).map (entry false 0)
    change (L ++ weave (h+1) (y::ys)).Perm (M ++ (L ++ R))
    exact (List.Perm.append_left L (weave_perm h (y::ys))).trans
      (by simpa only [List.append_assoc] using List.perm_append_comm_assoc L M R)

/-- A permutation statement for the original list (before its merge sort). -/
theorem cells_weave (a : ℕ) (ha : 3 ≤ a) (ha3 : a % 3 = 0) (xs : List ℕ)
    (hb : cells (a-1) = xs) (hc : cells (a-2) = xs.tail.map (·+2)) (h : ℕ) :
    (cells (a*2^h-2)).Perm (weave h xs) := by
  have hd (j : ℕ) : cells (a*2^j-1) = xs.map (rise j) := by
    induction j with
    | zero => simpa [rise] using hb
    | succ j ih =>
      rw [(cells_expand a j ha ha3).1, ih, lift_eq, List.map_map]
      rfl
  induction h with
  | zero => simpa [weave_zero, hc] using List.Perm.refl (xs.tail.map (·+2))
  | succ h ih =>
    rw [(cells_expand a h ha ha3).2, hd, lift_eq, lift_eq, List.map_map]
    exact ((List.Perm.refl _).append (ih.map _)).trans (weave_perm h xs).symm

private theorem rise_row (h x : ℕ) : rise h x / 2 + 1 = 2^h * (x/2+1) := by
  induction h with
  | zero => simp [rise]
  | succ h ih =>
    simp only [rise, row_entry]
    rw [pow_succ', mul_assoc, ← ih]
    omega

private theorem rise_bit (h x : ℕ) : rise h x % 2 = x % 2 := by
  induction h with
  | zero => rfl
  | succ h ih => simpa [rise] using ih

private theorem grp_range (x lo h : ℕ) (seed : List ℕ) (hx : lo ≤ x/2)
    (hseed : ∀ z ∈ seed, lo ≤ z/2 ∧ z/2+1 ≤ x/2) :
    ∀ z ∈ grp x seed h, 2^h*lo ≤ z/2 ∧ z/2+2 ≤ 2^h*(x/2+1) := by
  induction h with
  | zero =>
    intro z hz
    obtain ⟨h₁,h₂⟩ := hseed z hz
    simp only [pow_zero, one_mul]
    omega
  | succ h ih =>
    intro z hz
    simp only [grp, List.mem_cons, List.mem_map] at hz
    simp only [pow_succ', mul_assoc]
    rcases hz with rfl | ⟨w, hw, rfl⟩
    · rw [row_entry, Nat.add_zero, ← rise_row]
      have hmono := Nat.mul_le_mul_left (2^h) (show lo+1 ≤ x/2+1 by omega)
      rw [Nat.mul_add, mul_one, ← rise_row] at hmono
      have hpow : 0 < (2:ℕ)^h := by positivity
      omega
    · obtain ⟨hl, hu⟩ := ih w hw
      rw [row_entry, Nat.add_zero]
      omega

private theorem grp_sorted (x lo h : ℕ) (seed : List ℕ) (hx : lo ≤ x/2)
    (hseed : ∀ z ∈ seed, lo ≤ z/2 ∧ z/2+1 ≤ x/2)
    (hs : seed.Pairwise (fun z w => w / 2 < z / 2)) :
    (grp x seed h).Pairwise (fun z w => w / 2 < z / 2) := by
  induction h with
  | zero => exact hs
  | succ h ih =>
    simp only [grp, List.pairwise_cons, List.pairwise_map]
    constructor
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      rw [row_entry, row_entry]
      have hu := (grp_range x lo h seed hx hseed w hw).2
      rw [← rise_row] at hu
      omega
    · apply ih.imp
      intro u v huv
      simp only [row_entry, Nat.add_zero]
      omega

private theorem weave_order (h : ℕ) : ∀ xs : List ℕ, ∀ R : ℕ,
    xs.Pairwise (fun x y => y/2+2 ≤ x/2) → (∀ x ∈ xs, x/2 ≤ R) →
    (∀ z ∈ weave h xs, z/2+2 ≤ 2^h*(R+1)) ∧
      (weave h xs).Pairwise (fun z w => w/2 < z/2)
  | [], R, _, _ => by simp [weave]
  | [x], R, _, hR => by
    have hx := hR x (by simp)
    refine ⟨fun z hz => ?_, grp_sorted x 0 h [] (Nat.zero_le _) (by simp) (by simp)⟩
    exact ((grp_range x 0 h [] (Nat.zero_le _) (by simp) z hz).2).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hx _))
  | x :: y :: ys, R, hg, hR => by
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hg
    have hxy : y/2+2 ≤ x/2 := hh y (by simp)
    have hR' : ∀ z ∈ y::ys, z/2 ≤ y/2 := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · have := (List.pairwise_cons.mp ht).1 z hz
        omega
    have hb : ∀ z ∈ [y+2], y/2+1 ≤ z/2 ∧ z/2+1 ≤ x/2 := by
      intro z hz
      simp only [List.mem_singleton] at hz
      subst z
      omega
    have hl : y/2+1 ≤ x/2 := by omega
    have hrx := hR x (by simp)
    obtain ⟨har, has⟩ := weave_order h (y::ys) (y/2) ht hR'
    change (∀ z ∈ grp x [y+2] h ++ weave h (y::ys), z/2+2 ≤ 2^h*(R+1)) ∧ _
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases List.mem_append.mp hz with hp | hp
      · exact ((grp_range x (y/2+1) h [y+2] hl hb z hp).2).trans
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right hrx _))
      · exact (har z hp).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hR y (by simp)) _))
    · apply List.pairwise_append.mpr
      refine ⟨grp_sorted x (y/2+1) h [y+2] hl hb (by simp), has, ?_⟩
      intro a ha b hbb
      have ha' := (grp_range x (y/2+1) h [y+2] hl hb a ha).1
      have hb' := har b hbb
      omega

private theorem mem_le_sum (z : ℕ) (xs : List ℕ) (hz : z ∈ xs) : z ≤ xs.sum := by
  induction xs with
  | nil => simp at hz
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hz with rfl | h
    · omega
    · have := ih h
      omega

theorem weave_sorted (h : ℕ) (xs : List ℕ) (hg : xs.Pairwise (fun x y => y/2+2 ≤ x/2)) :
    (weave h xs).Pairwise (fun a b => b ≤ a) := by
  have hs := (weave_order h xs xs.sum hg (fun x hx => by
    have := mem_le_sum x xs hx
    omega)).2
  exact hs.imp (by intro a b h; omega)

end A400888Columns

/-! Sorting and reading the exact block column of the Gosper--Lafitte triangle. -/

namespace A400888Columns

open OMA.S_oeis_a400888 (cells lift V)

private theorem base_order (k : ℕ) : (∀ x ∈ base k, x/2+2 ≤ 2^k) ∧
    (base k).Pairwise (fun x y => y/2+2 ≤ x/2) := by
  induction k with
  | zero => simp [base]
  | succ k ih =>
    have hp : 0 < (2:ℕ)^k := by positivity
    have he : (2:ℕ)^(k+1) = 2*2^k := by rw [pow_succ']
    have hr : encode (2^(k+1)-2) 1 / 2 = 2^(k+1)-2 := by unfold encode; omega
    obtain ⟨hb,hg⟩ := ih
    simp only [base, List.mem_cons, List.mem_map, List.pairwise_cons, List.pairwise_map]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases hx with rfl | ⟨y,hy,rfl⟩
      · rw [hr, he]; omega
      · rw [row_entry, he]; have := hb y hy; omega
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := hy
      rw [row_entry, hr, he]
      have := hb z hz
      omega
    · apply hg.imp
      intro a b h
      rw [row_entry, row_entry]
      omega

private theorem sorted_V (a h : ℕ) (ha : 3 ≤ a) (ha3 : a%3=0) (xs : List ℕ)
    (hb : cells (a-1)=xs) (hc : cells (a-2)=xs.tail.map (·+2))
    (hg : xs.Pairwise (fun x y => y/2+2 ≤ x/2)) :
    V (a*2^h-2) = (weave h xs).map (·%2) := by
  let l := cells (a*2^h-2)
  have hp : (l.mergeSort (fun x y => decide (y≤x))).Perm (weave h xs) :=
    (List.mergeSort_perm _ _).trans (cells_weave a ha ha3 xs hb hc h)
  have h₁ : (l.mergeSort (fun x y => decide (y≤x))).SortedGE := List.sortedGE_mergeSort (l := l)
  have h₂ : (weave h xs).SortedGE := (weave_sorted h xs hg).sortedGE
  have he := hp.eq_of_sortedGE h₁ h₂
  unfold V
  change (l.mergeSort (fun x y => decide (y≤x))).map (·%2) = _
  rw [he]

private theorem group_bits (x : ℕ) (seed : List ℕ) (h : ℕ) :
    (grp x seed h).map (·%2) = List.replicate h (1-x%2) ++ seed.map (·%2) := by
  induction h with
  | zero => simp [grp]
  | succ h ih =>
    have hp (t : List ℕ) : ((t.map (entry false 0)).map (·%2)) = t.map (·%2) := by
      simp [List.map_map, Function.comp_def]
    have hr : rise h x % 2 = x % 2 := by
      clear ih
      induction h with
      | zero => rfl
      | succ h hh => simpa [rise] using hh
    simp [grp, hp, ih, hr, List.replicate_succ]

/-- The type-only version of the grouped list. The extra cell retains the type of the next base row. -/
private def bitsExpand (h : ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => List.replicate h (1-x)
  | x::y::ys => (List.replicate h (1-x) ++ [y]) ++ bitsExpand h (y::ys)

private theorem weave_bits (h : ℕ) : ∀ xs : List ℕ,
    (weave h xs).map (·%2) = bitsExpand h (xs.map (·%2))
  | [] => rfl
  | [x] => by simp [weave, group_bits, bitsExpand]
  | x::y::ys => by
    simp only [weave, List.map_append, group_bits, List.map_singleton, List.map_cons, bitsExpand]
    have he : (y+2)%2 = y%2 := by omega
    rw [he, weave_bits h (y::ys)]
    rfl

private def pat (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => b :: pat (1-b) k

private theorem pat_flip (b k : ℕ) : (pat b k).map (1-·) = pat (1-b) k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp only [pat, List.map_cons, ih]

private theorem base_bits (k : ℕ) : (base k).map (·%2) = pat 1 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ht (r : ℕ) : encode r 1 % 2 = 1 := by unfold encode; omega
    have hp : (((base k).map (entry true 0)).map (·%2)) = ((base k).map (·%2)).map (1-·) := by
      simp [List.map_map, Function.comp_def]
    simp only [base, List.map_cons, ht, hp, ih, pat_flip]
    rfl

private theorem read_even (h s : ℕ) : bitsExpand h (pat 1 (2*s+2)) =
    (List.replicate s (List.replicate (h+1) 0 ++ List.replicate (h+1) 1)).flatten ++
      (List.replicate (h+1) 0 ++ List.replicate h 1) := by
  induction s with
  | zero => simp [pat, bitsExpand, List.replicate_succ', List.append_assoc]
  | succ s ih =>
    have hs : pat 1 (2*(s+1)+2) = 1::0::1::pat 0 (2*s+1) := rfl
    have hs' : pat 1 (2*s+2) = 1::pat 0 (2*s+1) := rfl
    rw [hs, bitsExpand, bitsExpand, ← hs', ih]
    simp [List.replicate_succ, List.append_assoc, ← List.replicate_succ']

/-- Exact block realization used by the root adapter. -/
theorem realize_blocks : A400888Proof.BlockRealization := by
  intro m s hm hs
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  obtain ⟨ha,ha3,hb,hc⟩ := cells_seed t
  have hb' := (base_order (2*t+1+1)).2
  have hV := sorted_V (4^(t+1)-1) h ha ha3 _ hb hc hb'
  rw [weave_bits, base_bits] at hV
  change V ((4^(t+1)-1)*2^h-2) = A400888Proof.word (h+1) (t+1)
  rw [hV]
  change bitsExpand h (pat 1 (2*t+1+1)) =
    (List.replicate t (List.replicate (h+1) 0 ++ List.replicate (h+1) 1)).flatten ++
      (List.replicate (h+1) 0 ++ List.replicate h 1)
  rw [show 2*t+1+1=2*t+2 by omega]
  exact read_even h t

/-- Only the arithmetic existence theorem is needed once the column identity is checked. -/
theorem root_from_sample (h : A400888Proof.BlockSample) : type_of% @OMA.S_oeis_a400888.main :=
  A400888Proof.root_from_blocks realize_blocks h

end A400888Columns

/-! Link the sieve predicates to the exact corrected gcd; no sieving assumption is hidden. -/

namespace A400888Normalized

open A400888Core A400888Period

def q₁ (m s : ℕ) : ℤ := (state (m : ℤ) s).2 - s

def q₂ (m s : ℕ) : ℤ := corr₂ (m : ℤ) s / m

def bad (m p s : ℕ) : Prop := (p : ℤ) ∣ q₁ m s ∧ (p : ℤ) ∣ q₂ m s

def lin (m s : ℕ) : ℤ := ((s : ℤ)-1)*m-2

private theorem corr₂_dvd (m s : ℕ) : (m : ℤ) ∣ corr₂ (m : ℤ) s := by
  obtain ⟨a,b,ha,hb⟩ := state_shape (m : ℤ) s
  refine ⟨(m : ℤ)*a + 2*(s : ℤ) + (m : ℤ)^2*b, ?_⟩
  unfold corr₂
  linear_combination ha+hb

private theorem scale₂ (m s : ℕ) : (m : ℤ)*q₂ m s = corr₂ (m : ℤ) s :=
  Int.mul_ediv_cancel_of_dvd (corr₂_dvd m s)

theorem scale_gcd (m s : ℕ) : Int.gcd (corr₁ (m : ℤ) s) (corr₂ (m : ℤ) s) =
    m * Int.gcd (q₁ m s) (q₂ m s) := by
  have he : corr₁ (m : ℤ) s = (m : ℤ)*q₁ m s := rfl
  rw [he, ← scale₂, Int.gcd_mul_left]
  simp

private theorem cast_state₁ (p m s : ℕ) : ((state (m : ℤ) s).1 : ZMod p) = (state (m : ZMod p) s).1 := by
  simpa using congrArg Prod.fst (state_map (Int.castRingHom (ZMod p)) (m : ℤ) s)

private theorem cast_state₂ (p m s : ℕ) : ((state (m : ℤ) s).2 : ZMod p) = (state (m : ZMod p) s).2 := by
  simpa using congrArg Prod.snd (state_map (Int.castRingHom (ZMod p)) (m : ℤ) s)

theorem bad_cast {m p s : ℕ} (h : bad m p s) :
    corr₁ (m : ZMod p) s = 0 ∧ corr₂ (m : ZMod p) s = 0 := by
  have h₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd (q₁ m s) p).mpr h.1
  have h₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd (q₂ m s) p).mpr h.2
  constructor
  · rw [q₁, Int.cast_sub, Int.cast_natCast, cast_state₂] at h₁
    simp [corr₁, h₁]
  · have hh := congrArg (fun z : ℤ => (z : ZMod p)) (scale₂ m s)
    simp only [Int.cast_mul, Int.cast_natCast, corr₂, Int.cast_sub, Int.cast_add, Int.cast_one,
      cast_state₁, cast_state₂, h₂, mul_zero] at hh
    exact hh.symm

theorem bad_classes {m p : ℕ} [Fact p.Prime] (hm : (m : ZMod p) ≠ 0)
    (h2 : (2 : ZMod p) ≠ 0) (hdisc : (m : ZMod p)^2+4 ≠ 0) :
    ∃ b : ℕ, ∀ s : ℕ, bad m p s →
      s ≡ 0 [MOD p * period (m : ZMod p)] ∨ s ≡ b [MOD p * period (m : ZMod p)] := by
  obtain ⟨b,hb⟩ := bad_covered (m : ZMod p) hm (period_coprime (m : ZMod p) h2 hdisc)
  exact ⟨b,fun s hs => hb s (bad_cast hs).1 (bad_cast hs).2⟩

/-- Any offending odd prime divides one of two affine functions of the exponent. -/
theorem bad_local {m p s : ℕ} [Fact p.Prime] (hm : 0 < m) (h : bad m p s) :
    p ∣ s ∨ (p : ℤ) ∣ lin m s := by
  by_cases hp : p ∣ m
  · left
    by_contra hs
    apply corr₁_quot_mod hm hp hs
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    simpa [corr₁, Int.mul_ediv_cancel_left _ hm', q₁] using h.1
  · have hm' : (m : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hp
    obtain ⟨h₁,h₂⟩ := bad_cast h
    rcases obstruction hm' h₁ h₂ with hr | hl
    · left
      have hcast : (s : ZMod p) = 0 := by
        have hv : (state (m : ZMod p) s).2 = s :=
          sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hm')
        rw [hr] at hv
        exact hv.symm
      exact (ZMod.natCast_eq_zero_iff s p).mp hcast
    · right
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (lin m s) p).mp
      simpa [lin] using hl

/-- The special prime 2 is excluded by the even / not-multiple-of-three choice. -/
theorem not_bad_two {m s : ℕ} (hm : m%2=1) (hs : s%2=0) (h3 : s%3≠0) : ¬bad m 2 s := by
  have hm' : (m : ZMod 2) = 1 := (ZMod.natCast_eq_natCast_iff m 1 2).mpr (by exact hm)
  have hs' : (s : ZMod 2) = 0 := (ZMod.natCast_eq_natCast_iff s 0 2).mpr (by exact hs)
  have hp : period (1 : ZMod 2) ∣ 3 := Nat.modEq_zero_iff_dvd.mp
    ((state_eq_iff (1 : ZMod 2) 3 0).mp (by decide))
  have he : s ≡ s%3 [MOD 3] := by simp [Nat.ModEq]
  have hv := (state_eq_iff (1 : ZMod 2) s (s%3)).mpr (he.of_dvd hp)
  have ht : (state (1 : ZMod 2) (s%3)).2 = 1 := by
    rcases (show s%3=1 ∨ s%3=2 by omega) with h | h <;> rw [h] <;> decide
  intro hb
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (q₁ m s) 2).mpr hb.1
  rw [q₁, Int.cast_sub, Int.cast_natCast, cast_state₂, hm', hs', sub_zero, hv, ht] at h
  exact one_ne_zero h

theorem gcd_of_not_bad {m s : ℕ} (h : ∀ p, p.Prime → ¬bad m p s) :
    Int.gcd (corr₁ (m : ℤ) s) (corr₂ (m : ℤ) s) = m := by
  rw [scale_gcd, show Int.gcd (q₁ m s) (q₂ m s) = 1 from ?_, mul_one]
  exact Nat.eq_one_iff_not_exists_prime_dvd.mpr (fun p hp hd => h p hp (Int.dvd_gcd_iff.mp hd))

theorem sample_even {m : ℕ} (hm : 0 < m) (h : m%2=0) :
    Int.gcd (corr₁ (m : ℤ) 1) (corr₂ (m : ℤ) 1) = m := by
  have h₁ : corr₁ (m : ℤ) 1 = (m : ℤ)*((m : ℤ)-1) := by simp [corr₁,state]
  have h₂ : corr₂ (m : ℤ) 1 = (m : ℤ)*2 := by simp [corr₂,state]; ring
  rw [h₁,h₂,Int.gcd_mul_left, Int.natAbs_natCast, show Int.gcd ((m : ℤ)-1) 2 = 1 from ?_, mul_one]
  rw [Int.gcd_def]
  apply Nat.Coprime.gcd_eq_one
  rw [Nat.coprime_comm]
  change Nat.Coprime 2 ((m : ℤ)-1).natAbs
  rw [Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  have he : ((m : ℤ)-1).natAbs = m-1 := by omega
  rw [he]
  omega

theorem sample_one : Int.gcd (corr₁ (1 : ℤ) 2) (corr₂ (1 : ℤ) 2) = 1 := by decide

end A400888Normalized

/-! Finite CRT counts for the elementary A400888 sieve. -/

namespace A400888CRT

open Finset
open scoped BigOperators

noncomputable def allowed (Q : Finset ℕ) (I : ℕ → Finset ℕ) : Finset ℕ := by
  classical
  exact (range (∏ q ∈ Q, q)).filter (fun n => ∀ q ∈ Q, n%q ∈ I q)

private theorem mem_allowed {Q : Finset ℕ} {I : ℕ → Finset ℕ} {n : ℕ} :
    n ∈ allowed Q I ↔ n < ∏ q ∈ Q, q ∧ ∀ q ∈ Q, n%q ∈ I q := by
  classical
  simp [allowed]

private theorem mod_product {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {a b : ℕ}
    (he : ∀ q ∈ Q, a ≡ b [MOD q]) : a ≡ b [MOD ∏ q ∈ Q, q] := by
  have aux (x y : ℕ) (hxy : x ≤ y) (h : ∀ q ∈ Q, x ≡ y [MOD q]) :
      x ≡ y [MOD ∏ q ∈ Q, q] := by
    rw [Nat.modEq_iff_dvd' hxy]
    exact Finset.prod_primes_dvd (y-x) (fun q hq => Nat.prime_iff.mp (hQ q hq))
      (fun q hq => (Nat.modEq_iff_dvd' hxy).mp (h q hq))
  rcases le_total a b with h | h
  · exact aux a b h he
  · exact (aux b a h (fun q hq => (he q hq).symm)).symm

/-- Independent local residue sets multiply, including the empty-set cases. -/
theorem allowed_card (Q : Finset ℕ) (I : ℕ → Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hI : ∀ q ∈ Q, ∀ a ∈ I q, a < q) : (allowed Q I).card = ∏ q ∈ Q, (I q).card := by
  classical
  let G := ∀ q : Q, ↥(I q)
  let f : (allowed Q I) → G := fun x q => ⟨(x : ℕ) % (q : ℕ),
    (mem_allowed.mp x.prop).2 q q.prop⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    have hh : ∀ q ∈ Q, (a : ℕ) ≡ (b : ℕ) [MOD q] := by
      intro q hq
      exact congrArg (fun g : G => (g ⟨q,hq⟩).val) h
    exact (mod_product hQ hh).eq_of_lt_of_lt (mem_allowed.mp a.prop).1 (mem_allowed.mp b.prop).1
  have hsurj : Function.Surjective f := by
    intro b
    let g (q : ℕ) : ℕ := if hq : q ∈ Q then (b ⟨q,hq⟩).val else 0
    have hnz : ∀ q ∈ Q, (id q : ℕ) ≠ 0 := fun q hq => (hQ q hq).ne_zero
    have hcop : Set.Pairwise (Q : Set ℕ) Nat.Coprime := by
      intro p hp q hq hne
      exact (Nat.coprime_primes (hQ p hp) (hQ q hq)).2 hne
    let n := Nat.chineseRemainderOfFinset g id Q hnz hcop
    have hlt : (n : ℕ) < ∏ q ∈ Q, q := Nat.chineseRemainderOfFinset_lt_prod g id hnz hcop
    have he (q : ℕ) (hq : q ∈ Q) : (n : ℕ)%q = (b ⟨q,hq⟩).val := by
      have hh := n.prop q hq
      have hb := hI q hq _ (b ⟨q,hq⟩).prop
      have hg : g q = (b ⟨q,hq⟩).val := dif_pos hq
      change (n : ℕ)%q = (g q)%q at hh
      simpa only [hg, Nat.mod_eq_of_lt hb] using hh
    refine ⟨⟨n, mem_allowed.mpr ⟨hlt, fun q hq => ?_⟩⟩, ?_⟩
    · rw [he q hq]; exact (b ⟨q,hq⟩).prop
    · funext q
      apply Subtype.ext
      exact he q q.prop
  have h := Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)
  calc
    _ = ∏ q : Q, (I q).card := by simpa only [G, Fintype.card_coe, Fintype.card_pi] using h
    _ = _ := Finset.prod_coe_sort Q (fun q => (I q).card)

/-- Assigning one residue at each shared prime leaves no more choices than the
product of sizes at the unshared primes. -/
theorem overlap_card_le (Q : Finset ℕ) (I : ℕ → Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hI : ∀ q ∈ Q, ∀ a ∈ I q, a < q) (d b : ℕ) :
    ((allowed Q I).filter (fun n => ∀ q ∈ Q, q∣d → n%q = b%q)).card ≤
      ∏ q ∈ Q.filter (fun q => ¬ q∣d), (I q).card := by
  classical
  let J := fun q => (I q).filter (fun v => q∣d → v=b%q)
  have he : (allowed Q I).filter (fun n => ∀ q ∈ Q, q∣d → n%q = b%q) = allowed Q J := by
    ext n
    simp only [Finset.mem_filter, mem_allowed, J]
    constructor
    · rintro ⟨⟨hl, h₁⟩, h₂⟩
      exact ⟨hl, fun q hq => ⟨h₁ q hq, h₂ q hq⟩⟩
    · rintro ⟨hl,h⟩
      exact ⟨⟨hl, fun q hq => (h q hq).1⟩, fun q hq => (h q hq).2⟩
  have hJ : ∀ q ∈ Q, ∀ a ∈ J q, a < q := by
    intro q hq a ha
    exact hI q hq a (Finset.mem_filter.mp ha).1
  rw [he, allowed_card _ _ hQ hJ, Finset.prod_filter]
  apply Finset.prod_le_prod'
  intro q hq
  by_cases hd : q∣d
  · simp only [hd, not_true_eq_false, if_false]
    apply Finset.card_le_one.mpr
    intro a ha c hc
    exact ((Finset.mem_filter.mp ha).2 hd).trans ((Finset.mem_filter.mp hc).2 hd).symm
  · simp [J, hd]

/-- A single residue class has at most `X/d + 1` representatives below `X`. -/
theorem residue_count_le (X d b : ℕ) :
    ((range X).filter (fun n => n ≡ b [MOD d])).card ≤ X/d+1 := by
  rw [← card_range (X/d+1)]
  apply Finset.card_le_card_of_injOn (fun n : ℕ => n/d)
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, mem_range] at hn ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.le)
  · intro n hn k hk he
    simp only [Finset.mem_coe, Finset.mem_filter, mem_range] at hn hk
    exact (Nat.modEq_iff_eq_of_div_eq he).mp (hn.2.trans hk.2.symm)

end A400888CRT

/-! Finite interval counts: exact base mass and an upper bound for a bad class. -/

namespace A400888CRT

open Finset
open scoped BigOperators

noncomputable def candidates (Q : Finset ℕ) (I : ℕ → Finset ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter (fun n => ∀ q ∈ Q, n%q ∈ I q)

private theorem mem_candidates {Q : Finset ℕ} {I : ℕ → Finset ℕ} {X n : ℕ} :
    n ∈ candidates Q I X ↔ n < X ∧ ∀ q ∈ Q, n%q ∈ I q := by
  classical
  simp [candidates]

private theorem mem_allowed' {Q : Finset ℕ} {I : ℕ → Finset ℕ} {n : ℕ} :
    n ∈ allowed Q I ↔ n < (∏ q ∈ Q, q) ∧ ∀ q ∈ Q, n%q ∈ I q := by
  classical
  simp [allowed]

private theorem mod_prod_residue (Q : Finset ℕ) {q : ℕ} (hq : q ∈ Q) (n : ℕ) :
    (n % (∏ p ∈ Q,p)) % q = n % q :=
  Nat.mod_mod_of_dvd n (dvd_prod_of_mem id hq)

private theorem prod_pos_of_primes (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    0 < ∏ q ∈ Q,q := Finset.prod_pos fun q hq => (hQ q hq).pos

/-- For an interval comprising N complete periods, the candidate count is exact. -/
theorem interval_count_eq (Q : Finset ℕ) (I : ℕ → Finset ℕ) (N : ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) :
    (candidates Q I ((∏ q ∈ Q,q)*N)).card = (allowed Q I).card*N := by
  classical
  let D := ∏ q ∈ Q,q
  have hD := prod_pos_of_primes Q hQ
  change (candidates Q I (D*N)).card = _
  conv_rhs => rw [← card_range N, ← card_product]
  refine card_bij (fun n _ => (n%D,n/D)) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hx,hi⟩ := mem_candidates.mp hn
    apply mem_product.mpr
    constructor
    · apply mem_allowed'.mpr
      exact ⟨Nat.mod_lt n hD, fun q hq => by rw [mod_prod_residue Q hq]; exact hi q hq⟩
    · apply mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul hD).2 (by simpa [mul_comm] using hx)
  · intro a ha b hb h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have ha' := Nat.mod_add_div a D
    have hb' := Nat.mod_add_div b D
    change a%D=b%D at h₁
    change a/D=b/D at h₂
    rw [h₁,h₂] at ha'
    exact ha'.symm.trans hb'
  · rintro ⟨a,j⟩ h
    obtain ⟨ha,hj⟩ := mem_product.mp h
    obtain ⟨haD,hai⟩ := mem_allowed'.mp ha
    have hjN := mem_range.mp hj
    change a<D at haD
    change j<N at hjN
    change ∀ q ∈ Q, a%q ∈ I q at hai
    let n := a+D*j
    have hre : n%D=a := by
      dsimp [n]
      simp [Nat.add_mod, Nat.mod_eq_of_lt haD]
    have hqu : n/D=j := by
      dsimp [n]
      rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt haD, zero_add]
    refine ⟨n,mem_candidates.mpr ⟨?_,fun q hq => ?_⟩,Prod.ext hre hqu⟩
    · have hm := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hjN)
      rw [Nat.mul_succ] at hm
      dsimp [n]
      omega
    · rw [← mod_prod_residue Q hq, hre]
      exact hai q hq

/-- Count an additional residue restriction without multiplying its main term by
all of the small-prime modulus. The quotient is taken modulo the product of d
and the part of the small-prime modulus coprime to d. -/
theorem interval_class_count_le (Q : Finset ℕ) (I : ℕ → Finset ℕ) (X d b : ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (hI : ∀ q ∈ Q, ∀ a ∈ I q, a<q) :
    let U := Q.filter (fun q => ¬ q∣d)
    let L := (∏ q ∈ U,q)*d
    ((candidates Q I X).filter (fun n => n ≡ b [MOD d])).card ≤
      (∏ q ∈ U,(I q).card)*(X/L+1) := by
  classical
  let U := Q.filter (fun q => ¬ q∣d)
  let E := ∏ q ∈ U,q
  let D := ∏ q ∈ Q,q
  let L := E*d
  let R := (allowed Q I).filter (fun n => ∀ q ∈ Q, q∣d → n%q=b%q)
  let S := (candidates Q I X).filter (fun n => n ≡ b [MOD d])
  have hED : E∣D := Finset.prod_dvd_prod_of_subset U Q id (filter_subset _ _)
  have hD := prod_pos_of_primes Q hQ
  have hcop : E.Coprime d := by
    by_contra h
    obtain ⟨p,hp,hpE,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨q,hq,hpq⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff id).mp hpE
    obtain ⟨hqQ,hqd⟩ := mem_filter.mp hq
    exact hqd ((Nat.prime_dvd_prime_iff_eq hp (hQ q hqQ)).mp hpq ▸ hpd)
  have hcard : S.card ≤ R.card*(X/L+1) := by
    rw [← card_range (X/L+1), ← card_product]
    apply card_le_card_of_injOn (fun n : ℕ => (n%D,n/L))
    · intro n hn
      have ⟨hc, hd⟩ := mem_filter.mp (show n∈S from hn)
      obtain ⟨hx,hi⟩ := mem_candidates.mp hc
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_allowed'.mpr ⟨Nat.mod_lt _ hD, ?_⟩,?_⟩,?_⟩
      · intro q hq
        rw [mod_prod_residue Q hq]
        exact hi q hq
      · intro q hq hqd
        rw [mod_prod_residue Q hq]
        exact hd.of_dvd hqd
      · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx.le))
    · intro n hn k hk he
      have hn' := (mem_filter.mp (show n∈S from hn)).2
      have hk' := (mem_filter.mp (show k∈S from hk)).2
      have h₁ : n ≡ k [MOD D] := congrArg Prod.fst he
      have h₂ : n/L=k/L := congrArg Prod.snd he
      have hh : n ≡ k [MOD L] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨h₁.of_dvd hED,hn'.trans hk'.symm⟩
      exact (Nat.modEq_iff_eq_of_div_eq h₂).mp hh
  change S.card ≤ (∏ q ∈ U,(I q).card)*(X/L+1)
  exact hcard.trans (Nat.mul_le_mul_right _ (overlap_card_le Q I hQ hI d b))

end A400888CRT

/-! An explicit geometric majorant for the CRT sieve tail. -/

namespace A400888Tail

open Finset A400888Core A400888Period A400888Bounds
open scoped BigOperators

noncomputable def weight (m p : ℕ) : ℝ := 1 / ((p : ℝ) * Real.sqrt (period (m : ZMod p) : ℝ))

private theorem period_entry_dvd {p m : ℕ} (hp : p.Prime) :
    p ∣ entry m (period (m : ZMod p) - 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  let r := period (m : ZMod p)
  have hr : 0 < r := period_pos _
  have hmod : r ≡ 0 [MOD r] := by simp [Nat.ModEq]
  have hs := (state_eq_iff (m : ZMod p) r 0).mpr hmod
  have hv : (state (m : ZMod p) r).2 = 0 := by rw [hs]; rfl
  have hc : ((state (m : ℤ) r).2 : ZMod p)=0 := by
    have he := congrArg Prod.snd (state_map (Int.castRingHom (ZMod p)) (m : ℤ) r)
    simpa [hv] using he
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  obtain ⟨_,hpos,_⟩ := state_growth m r
  have hn : (((state (m : ℤ) r).2).toNat : ℤ) = (state (m : ℤ) r).2 := Int.toNat_of_nonneg hpos
  change p ∣ ((state (m : ℤ) ((r-1)+1)).2).toNat
  rw [show r-1+1=r by omega]
  rw [← hn] at hd
  exact_mod_cast hd

private theorem card_short {m B : ℕ} (hm : 0 < m) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ period (m : ZMod p) ≤ B) : S.card ≤ 2*m*B^2 := by
  apply short_order_card hm S (fun p hp => (hS p hp).1)
  intro p hp
  obtain ⟨hpp,hpr⟩ := hS p hp
  haveI : Fact p.Prime := ⟨hpp⟩
  have hpos := period_pos (m : ZMod p)
  exact ⟨period (m : ZMod p)-1, by omega, period_entry_dvd hpp⟩

/-- In any interval `[B^6, 64 B^6)`, the short and long periods give the two displayed bounds. -/
theorem block_mass {m B : ℕ} (hm : 0 < m) (hB : 0 < B) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ B^6 ≤ p ∧ p < 64*B^6) :
    (∑ p ∈ S, weight m p) ≤ (2*(m : ℝ))/(B : ℝ)^2 + 64/(B : ℝ) := by
  classical
  let low := fun p : ℕ => period (m : ZMod p) ≤ B^2
  have hpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hshort : (∑ p ∈ S.filter low, weight m p) ≤ 2*(m : ℝ)/(B : ℝ)^2 := by
    have hcard := card_short hm (S.filter low) fun p hp =>
      ⟨(hS p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
    have hc : (2*(m : ℝ)*(B : ℝ)^4) / (B : ℝ)^6 = 2*(m : ℝ)/(B : ℝ)^2 := by
      field_simp <;> ring
    calc
      _ ≤ ∑ _p ∈ S.filter low, 1/(B : ℝ)^6 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpp,hpl,_⟩ := hS p (mem_filter.mp hp).1
        haveI : Fact p.Prime := ⟨hpp⟩
        have hs : 1 ≤ Real.sqrt (period (m : ZMod p) : ℝ) := by
          rw [Real.one_le_sqrt]
          exact_mod_cast period_pos (m : ZMod p)
        have hl : (B : ℝ)^6 ≤ p := by exact_mod_cast hpl
        unfold weight
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) p)]
      _ ≤ (2*(m : ℝ)*(B : ℝ)^4) / (B : ℝ)^6 := by
        rw [sum_const, nsmul_eq_mul]
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (show (S.filter low).card ≤ 2*m*B^4 by
          simpa [← pow_mul] using hcard)
      _ = _ := hc
  have hlng : (∑ p ∈ S.filter (fun p => ¬low p), weight m p) ≤ 64/(B : ℝ) := by
    have hcard : (S.filter (fun p => ¬low p)).card ≤ 64*B^6 := by
      rw [← card_range (64*B^6)]
      exact card_le_card (fun p hp => mem_range.mpr (hS p (mem_filter.mp hp).1).2.2)
    calc
      _ ≤ ∑ _p ∈ S.filter (fun p => ¬low p), 1/(B : ℝ)^7 := by
        apply sum_le_sum
        intro p hp
        have hpr : B^2 ≤ period (m : ZMod p) := le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hp).2)
        have hs : (B : ℝ) ≤ Real.sqrt (period (m : ZMod p) : ℝ) :=
          Real.le_sqrt_of_sq_le (by exact_mod_cast hpr)
        have hl : (B : ℝ)^6 ≤ p := by exact_mod_cast (hS p (mem_filter.mp hp).1).2.1
        unfold weight
        apply one_div_le_one_div_of_le (by positivity)
        rw [show 7=6+1 by decide, pow_add, pow_one]
        exact mul_le_mul hl hs hpos.le (Nat.cast_nonneg _)
      _ ≤ 64*(B : ℝ)^6 / (B : ℝ)^7 := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by field_simp <;> ring
  rw [← Finset.sum_filter_add_sum_filter_not S low]
  linarith

/-- The complete Lucas-period tail is summable (all primes, not just a finite sample). -/
theorem weight_summable {m : ℕ} (hm : 0 < m) :
    Summable (fun p : ℕ => if p.Prime then weight m p else 0) := by
  classical
  let c (j : ℕ) : ℝ := 2*(m : ℝ)*(1/4 : ℝ)^j + 64*(1/2 : ℝ)^j
  have hc : Summable c :=
    ((summable_geometric_of_abs_lt_one (by norm_num : |(1/4 : ℝ)| < 1)).mul_left _).add
      ((summable_geometric_of_abs_lt_one (by norm_num : |(1/2 : ℝ)| < 1)).mul_left _)
  apply summable_of_sum_le (c := ∑' j, c j)
  · intro p
    change 0 ≤ (if p.Prime then weight m p else 0)
    split
    · unfold weight; positivity
    · exact le_rfl
  · intro T
    let S := T.filter Nat.Prime
    let j := Nat.log 64
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (t := S.image j) (g := j)
      (fun p hp => mem_image_of_mem j hp) (weight m)]
    calc
      _ ≤ ∑ n ∈ S.image j, c n := by
        apply sum_le_sum
        intro n hn
        let B := 2^n
        let U := S.filter (fun p => j p = n)
        have hB : B^6 = (64:ℕ)^n := by
          dsimp [B]
          rw [← pow_mul, Nat.mul_comm n 6, pow_mul]
          rfl
        have hU : ∀ p ∈ U, p.Prime ∧ B^6 ≤ p ∧ p < 64*B^6 := by
          intro p hp
          obtain ⟨hps,hpn⟩ := mem_filter.mp hp
          have hpp := (mem_filter.mp hps).2
          have hl := Nat.pow_log_le_self 64 hpp.ne_zero
          have hu := Nat.lt_pow_succ_log_self (by decide : 1<64) p
          change Nat.log 64 p = n at hpn
          rw [hpn] at hl hu
          refine ⟨hpp, ?_, ?_⟩
          · rw [hB]; exact hl
          · rw [pow_succ'] at hu
            rw [hB]; exact hu
        refine (block_mass hm (by dsimp [B]; positivity) U hU).trans ?_
        have htw : ((B : ℕ) : ℝ) = 2^n := by simp [B]
        rw [htw]
        dsimp [c]
        rw [← pow_mul, Nat.mul_comm n 2, pow_mul, div_eq_mul_inv, div_eq_mul_inv,
          ← inv_pow, ← inv_pow]
        norm_num <;> rw [← inv_pow] <;> norm_num
      _ ≤ _ := hc.sum_le_tsum _ (fun i _ => by dsimp [c]; positivity)

end A400888Tail

/-! The explicit prime-count bound used for the sieve's endpoint error. -/

namespace A400888PrimeCount

open Finset
open scoped BigOperators

/-- Split the primes at `4^k` and use Chebyshev's elementary bound for theta.
The adjustable linear coefficient suffices; no prime number theorem is needed. -/
theorem primesLE_card_le (X k : ℕ) (hk : 0 < k) :
    ((Nat.primesLE X).card : ℝ) ≤ (4 : ℝ)^k + (X : ℝ)/k := by
  let S := Nat.primesLE X
  let K : ℕ := 4^k
  let L := S.filter (fun p => p<K)
  let U := S.filter (fun p => ¬p<K)
  have hL : L.card ≤ K := by
    rw [← card_range K]
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : (U.card : ℝ)*((k : ℝ)*Real.log 4) ≤ Chebyshev.theta (X : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const, Chebyshev.theta_eq_sum_primesLE_log]
    calc
      _ ≤ ∑ p ∈ U, Real.log (p : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hl : (4:ℝ)^k ≤ p := by exact_mod_cast Nat.le_of_not_lt (mem_filter.mp hp).2
        have hl' := Real.log_le_log (by positivity : (0 : ℝ)<4^k) hl
        simpa [Real.log_pow] using hl'
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
        intro p hp _
        exact Real.log_nonneg (by exact_mod_cast Nat.le_of_lt (Nat.one_lt_of_mem_primesLE hp))
  have hU : (U.card : ℝ) ≤ (X : ℝ)/k := by
    apply (le_div_iff₀ hk').mpr
    by_contra! hh
    have hl := mul_lt_mul_of_pos_right hh h4
    have htheta := Chebyshev.theta_le_log4_mul_x (x := (X : ℝ)) (by positivity)
    nlinarith only [hl, hsum, htheta]
  change (S.card : ℝ) ≤ _
  have he : L.card+U.card=S.card := by
    exact Finset.card_filter_add_card_filter_not (s := S) (fun p => p<K)
  have he' : (L.card : ℝ)+(U.card : ℝ)=S.card := by exact_mod_cast he
  have hL' : (L.card : ℝ) ≤ (4 : ℝ)^k := by exact_mod_cast hL
  linarith only [hL',hU,he']

end A400888PrimeCount

/-! Local small-prime exclusions and an explicit bound on every offending prime. -/

namespace A400888Local

open Finset A400888Normalized

noncomputable def localAllowed (m p : ℕ) : Finset ℕ := by
  classical
  exact if p=2 then {0} else (range p).filter (fun n => n≠0 ∧ ¬(p : ℤ)∣lin m n)

private theorem lin_cast (m p s : ℕ) : ((lin m s : ℤ) : ZMod p) = ((s : ZMod p)-1)*m-2 := by
  simp [lin]

private theorem cast_two_ne_zero {p : ℕ} (hp : p.Prime) (hn : p≠2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hn (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp hd)

/-- In a complete residue system, `lin m s` can vanish at at most one residue. -/
private theorem linear_card (m p : ℕ) [Fact p.Prime] (hn : p≠2) :
    ((range p).filter (fun n => (p : ℤ)∣lin m n)).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha₀,ha₁⟩ := mem_filter.mp ha
  obtain ⟨hb₀,hb₁⟩ := mem_filter.mp hb
  have ha' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ha₁
  have hb' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hb₁
  rw [lin_cast] at ha' hb'
  have h2 := cast_two_ne_zero (Fact.out : p.Prime) hn
  have hm : (m : ZMod p) ≠ 0 := by
    intro h
    apply h2
    simpa [h] using ha'
  have he : ((a : ZMod p)-(b : ZMod p))*m=0 := by linear_combination ha'-hb'
  exact ((ZMod.natCast_eq_natCast_iff a b p).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hm))).eq_of_lt_of_lt
    (mem_range.mp ha₀) (mem_range.mp hb₀)

theorem local_allowed_lt (m p a : ℕ) (ha : a ∈ localAllowed m p) : a < p := by
  classical
  by_cases h : p=2
  · subst p
    simp [localAllowed] at ha
    omega
  · simp only [localAllowed, if_neg h, mem_filter, mem_range] at ha
    exact ha.1

theorem local_allowed_card (m p : ℕ) (hp : p.Prime) :
    0 < (localAllowed m p).card ∧ p-2 ≤ (localAllowed m p).card := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hn : p=2
  · subst p
    simp [localAllowed]
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  let P n := n≠0 ∧ ¬(p:ℤ)∣lin m n
  let C := (range p).filter (fun n => ¬P n)
  let L := (range p).filter (fun n => (p:ℤ)∣lin m n)
  have hsub : C ⊆ ({0} : Finset ℕ) ∪ L := by
    intro n hn
    obtain ⟨hnp,hh⟩ := mem_filter.mp hn
    by_cases hz : n=0
    · simp [hz]
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hnp,by
        by_contra h
        exact hh ⟨hz,h⟩⟩))
  have hC : C.card ≤ 2 := by
    have he := card_union_le ({0} : Finset ℕ) L
    have hl : L.card ≤ 1 := linear_card m p hn
    have hs := card_le_card hsub
    simp only [card_singleton] at he
    omega
  have he : (localAllowed m p).card+C.card=p := by
    have h := card_filter_add_card_filter_not (s := range p) P
    simpa only [localAllowed,if_neg hn,card_range] using h
  omega

/-- Apply the local restrictions at the base primes. -/
theorem safe_at_prime {m p s : ℕ} (hm : 0 < m) (hm2 : m%2=1) (hp : p.Prime)
    (h2 : s%2 ∈ localAllowed m 2) (h3 : s%3 ∈ localAllowed m 3)
    (hs : s%p ∈ localAllowed m p) : ¬bad m p s := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have h2' : s%2=0 := by simpa [localAllowed] using h2
  have h3' : s%3≠0 := by
    simp [localAllowed] at h3
    exact h3.2.1
  by_cases hp2 : p=2
  · subst p
    exact not_bad_two hm2 h2' h3'
  · simp only [localAllowed,if_neg hp2,mem_filter] at hs
    intro hb
    rcases bad_local hm hb with hd | hd
    · exact hs.2.1 (Nat.mod_eq_zero_of_dvd hd)
    · apply hs.2.2
      have he : ((s%p : ℕ) : ZMod p) = s :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simp [Nat.ModEq])
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
      rw [lin_cast] at h
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      rw [lin_cast, he]
      exact h

/-- No bad prime can enter from above `m*X+2` for a positive exponent below X. -/
theorem bad_cutoff {m p X s : ℕ} (hm : 3 ≤ m) (hs : 0<s) (hX : s<X) (hp : p.Prime)
    (hb : bad m p s) : p ≤ m*X+2 := by
  letI : Fact p.Prime := ⟨hp⟩
  rcases bad_local (by omega : 0 < m) hb with hd | hd
  · calc
      _ ≤ s := Nat.le_of_dvd hs hd
      _ ≤ m*X := (Nat.le_of_lt hX).trans (Nat.le_mul_of_pos_left _ (by omega))
      _ ≤ m*X+2 := Nat.le_add_right _ _
  · have hn : lin m s ≠ 0 := by
      intro hz
      have h : (m : ℤ)∣2 := ⟨(s : ℤ)-1, by unfold lin at hz; linear_combination -hz⟩
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < m) (by exact_mod_cast h)
    have hd' : p∣(lin m s).natAbs := by exact_mod_cast Int.dvd_natAbs.mpr hd
    have hp' := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd'
    refine hp'.trans ?_
    have h₁ : (0 : ℤ) ≤ (s : ℤ)-1 := by omega
    have h₂ : (s : ℤ)-1 ≤ X := by omega
    have hm₀ : (0 : ℤ) ≤ m := by positivity
    have h₃ := mul_nonneg h₁ hm₀
    have h₄ := mul_le_mul_of_nonneg_right h₂ hm₀
    have h : ((lin m s).natAbs : ℤ) ≤ (m:ℤ)*X+2 := by
      rw [Int.natCast_natAbs, abs_le]
      unfold lin
      constructor <;> nlinarith
    exact_mod_cast h

end A400888Local

/-! Relative mass of one bad class. Only overlap primes can make the CRT loss larger. -/

namespace A400888Mass

open Finset A400888CRT A400888Tail A400888Period
open scoped BigOperators

private theorem prime_ratio {q t : ℕ} (hq : q.Prime) (ht : 0<t) (ht' : q-2 ≤ t) :
    (q : ℝ)/t ≤ (if q≤3 then (q:ℝ) else 1)*Real.sqrt (q : ℝ) := by
  have ht0 : (0:ℝ)<t := by exact_mod_cast ht
  have hq0 : (0:ℝ)≤q := by positivity
  have hq2 : (2:ℝ)≤q := by exact_mod_cast hq.two_le
  split
  · have he : (1:ℝ) ≤ t := by exact_mod_cast ht
    have hs : 1 ≤ Real.sqrt (q : ℝ) := Real.one_le_sqrt.mpr (by linarith)
    apply (div_le_iff₀ ht0).mpr
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hs),
      mul_nonneg (mul_nonneg hq0 (Real.sqrt_nonneg (q : ℝ))) (sub_nonneg.mpr he)]
  · rename_i hq3
    have hq4 : (4:ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hq3)
    have ht2' : ((q-2 : ℕ) : ℝ) ≤ t := by exact_mod_cast ht'
    have ht2 : (q : ℝ)-2≤t := by simpa [Nat.cast_sub hq.two_le] using ht2'
    have hs : Real.sqrt (q : ℝ) ≤ (q:ℝ)-2 := Real.sqrt_le_iff.mpr
      ⟨by linarith, by nlinarith [sq_nonneg ((q : ℝ)-4)]⟩
    simp only [one_mul]
    apply (div_le_iff₀ ht0).mpr
    calc
      _ = Real.sqrt (q : ℝ)*Real.sqrt (q : ℝ) := by rw [← sq, Real.sq_sqrt hq0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs.trans ht2) (Real.sqrt_nonneg _)

/-- The small-prime overlap factor is at most six times the square root of the overlap modulus. -/
theorem overlap_ratio (G : Finset ℕ) (t : ℕ → ℕ)
    (hG : ∀ q ∈ G, q.Prime) (ht : ∀ q ∈ G, 0 < t q ∧ q - 2 ≤ t q) :
    ((∏ q ∈ G, q : ℕ) : ℝ) / ((∏ q ∈ G, t q : ℕ) : ℝ) ≤
      6 * Real.sqrt ((∏ q ∈ G, q : ℕ) : ℝ) := by
  classical
  push_cast
  rw [← Finset.prod_div_distrib]
  let a (q : ℕ) : ℝ := if q≤3 then q else 1
  have ha : (∏ q ∈ G, a q) ≤ 6 := by
    dsimp [a]
    rw [← Finset.prod_filter]
    have hsub : G.filter (fun q => q≤3) ⊆ ({2,3} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqG,hq3⟩ := mem_filter.mp hq
      have hq2 := (hG q hqG).two_le
      simp only [mem_insert, mem_singleton]
      omega
    refine (Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => by positivity) ?_).trans ?_
    · intro q hq _
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl <;> norm_num
    · norm_num
  calc
    _ ≤ ∏ q ∈ G, a q * Real.sqrt (q : ℝ) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
      intro q hq
      exact prime_ratio (hG q hq) (ht q hq).1 (ht q hq).2
    _ = (∏ q ∈ G, a q) * Real.sqrt (∏ q ∈ G, (q : ℝ)) := by
      rw [Finset.prod_mul_distrib, Real.sqrt_prod G (fun _ _ => by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)

set_option maxHeartbeats 2000000 in
/-- The number of admissible exponents in one large-prime class, with its endpoint error. -/
theorem interval_class_mass (Q : Finset ℕ) (I : ℕ → Finset ℕ) (X p r b : ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (hI : ∀ q ∈ Q, ∀ a ∈ I q, a<q)
    (ht : ∀ q ∈ Q, 0 < (I q).card ∧ q-2 ≤ (I q).card)
    (hp : p.Prime) (hpn : p ∉ Q) (hr : 0<r) :
    (((candidates Q I X).filter (fun n => n ≡ b [MOD p*r])).card : ℝ) ≤
      6 * ((allowed Q I).card : ℝ) * (X : ℝ) / ((∏ q ∈ Q,q : ℕ) : ℝ) *
        (1/((p : ℝ)*Real.sqrt (r : ℝ))) + (allowed Q I).card := by
  classical
  let d := p*r
  let G := Q.filter (fun q => q∣d)
  let U := Q.filter (fun q => ¬q∣d)
  let J := ∏ q ∈ G,q
  let E := ∏ q ∈ U,q
  let D := ∏ q ∈ Q,q
  let T := ∏ q ∈ G,(I q).card
  let A := ∏ q ∈ U,(I q).card
  let C := (allowed Q I).card
  let L := E*d
  let S := (candidates Q I X).filter (fun n => n ≡ b [MOD d])
  have hD : J*E=D := Finset.prod_filter_mul_prod_filter_not Q (fun q => q∣d) id
  have hC : T*A=C := (Finset.prod_filter_mul_prod_filter_not Q (fun q => q∣d) (fun q => (I q).card)).trans
    (allowed_card Q I hQ hI).symm
  have hG (q : ℕ) (hq : q∈G) : q.Prime := hQ q (mem_filter.mp hq).1
  have hJ : J∣r := by
    apply Finset.prod_primes_dvd r (fun q hq => Nat.prime_iff.mp (hG q hq))
    intro q hq
    obtain ⟨hqQ,hqd⟩ := mem_filter.mp hq
    rcases (hG q hq).dvd_mul.mp hqd with hqp | hqr
    · exact (hpn ((Nat.prime_dvd_prime_iff_eq (hG q hq) hp).mp hqp ▸ hqQ)).elim
    · exact hqr
  have hrat : (J : ℝ)/T ≤ 6 * Real.sqrt (r : ℝ) := (overlap_ratio G (fun q => (I q).card) hG
    (fun q hq => ht q (mem_filter.mp hq).1)).trans (by
      gcongr
      exact_mod_cast Nat.le_of_dvd hr hJ)
  have hT : 0<T := Finset.prod_pos fun q hq => (ht q (mem_filter.mp hq).1).1
  have hE : 0<E := Finset.prod_pos fun q hq => (hQ q (mem_filter.mp hq).1).pos
  have hJn : 0<J := Finset.prod_pos fun q hq => (hG q hq).pos
  have hd : 0<d := Nat.mul_pos hp.pos hr
  have hAC : A ≤ C := by rw [← hC]; exact Nat.le_mul_of_pos_left _ hT

  have hcnt₀ : S.card ≤ A*(X/L+1) := interval_class_count_le Q I X d b hQ hI
  have hcnt₁ : (S.card : ℝ) ≤ (A : ℝ)*((X/L : ℕ)+1) := by exact_mod_cast hcnt₀
  have ha : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hfD : (J:ℝ)*E=D := by exact_mod_cast hD
  have hfC : (T:ℝ)*A=C := by exact_mod_cast hC
  have hL : (L:ℝ)=(E:ℝ)*d := Nat.cast_mul E d
  have hT' : (T:ℝ)≠0 := by exact_mod_cast hT.ne'
  have hE' : (E:ℝ)≠0 := by exact_mod_cast hE.ne'
  have hJ' : (J:ℝ)≠0 := by exact_mod_cast hJn.ne'
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have hh : (A:ℝ)*((X:ℝ)/L) = (C:ℝ)*X/D*((J:ℝ)/T)/d := by
    rw [hL, ← hfD, ← hfC]
    field_simp <;> ring
  change (S.card : ℝ) ≤ _
  calc
    _ ≤ (A : ℝ)*((X/L : ℕ)+1) := hcnt₁
    _ ≤ (A : ℝ)*((X : ℝ)/L)+C := by
      rw [mul_add, mul_one]
      linarith [mul_le_mul_of_nonneg_left (Nat.cast_div_le (α := ℝ) (m := X) (n := L)) ha,
        show (A:ℝ) ≤ C from by exact_mod_cast hAC]
    _ = (C:ℝ)*X/D*((J:ℝ)/T)/d+C := by rw [hh]
    _ ≤ (C:ℝ)*X/D*(6*Real.sqrt (r:ℝ))/d+C := by gcongr
    _ = _ := by
      have hr' : (0:ℝ) < r := by exact_mod_cast hr
      have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
      have hs' := Real.sqrt_pos.mpr hr'
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ r by positivity)
      have he : Real.sqrt (r:ℝ) / ((p:ℝ)*r) = 1 / ((p:ℝ)*Real.sqrt (r:ℝ)) := by
        apply (div_eq_div_iff (mul_pos hp' hr').ne' (mul_pos hp' hs').ne').2
        calc
          _ = (p:ℝ)*(Real.sqrt (r:ℝ))^2 := by ring
          _ = _ := by rw [hsq,one_mul]
      change _ = 6*(C:ℝ)*X/D*(1/((p:ℝ)*Real.sqrt (r:ℝ)))+C
      rw [show (d:ℝ)=(p:ℝ)*r by simp [d]]
      calc
        _ = 6*(C:ℝ)*X/D*(Real.sqrt (r:ℝ)/((p:ℝ)*r))+C := by ring
        _ = _ := by rw [he]

end A400888Mass

/-! Combine the checked local and finite bounds to select an unrestricted block count. -/

namespace A400888Selection

open Finset A400888Core A400888Period A400888Tail A400888CRT A400888Mass
open A400888Local A400888Normalized A400888PrimeCount
open scoped BigOperators

private theorem large_tail (m : ℕ) (hm : 0 < m) : ∃ P : ℕ, 3 ≤ P ∧ m^2+4 ≤ P ∧
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ P < p) → (∑ p ∈ T, weight m p) < 1/48 := by
  classical
  obtain ⟨S,hS⟩ := (summable_iff_vanishing_norm.mp (weight_summable hm)) (1/48) (by norm_num)
  let P := max (max 3 (m^2+4)) (S.sup id)
  have hP : S.sup id ≤ P := le_max_right _ _
  refine ⟨P,(le_max_left 3 _).trans (le_max_left _ _), (le_max_right 3 _).trans (le_max_left _ _),?_⟩
  intro T hT
  have hd : Disjoint T S := Finset.disjoint_left.mpr fun p hp hps =>
    ((Finset.le_sup (f := id) hps).trans hP).not_gt (hT p hp).2
  have he : (∑ p ∈ T, if p.Prime then weight m p else 0) = ∑ p ∈ T, weight m p := by
    exact sum_congr rfl (fun p hp => if_pos (hT p hp).1)
  have hh := hS T hd
  rw [he] at hh
  exact (le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using hh)

set_option maxHeartbeats 1200000 in
private theorem primes_sparse_at (m D : ℕ) : ∃ N : ℕ, 0 < N ∧
    ((Nat.primesLE (m*(D*N)+2)).card : ℝ) ≤ (N : ℝ)/8 := by
  let A := m*D+2
  let k := 16*A
  let N := 16*4^k
  have hk : 0 < k := by dsimp [k,A]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨N,hN,?_⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hA : (A:ℝ) = (m:ℝ)*D+2 := by simp only [A, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hkn : (k:ℝ)=16*(A:ℝ) := by simp only [k, Nat.cast_mul, Nat.cast_ofNat]
  have hNn : (N:ℝ)=16*(4:ℝ)^k := by simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hbound : ((m*(D*N)+2 : ℕ) : ℝ)/k ≤ (N:ℝ)/16 := by
    apply (div_le_iff₀ hk').mpr
    push_cast
    rw [hkn,hA]
    nlinarith only [hN']
  have ht := primesLE_card_le (m*(D*N)+2) k hk
  linarith only [ht,hbound,hNn]

set_option maxHeartbeats 2000000 in
/-- Exclude all common prime divisors of the two normalized coordinates. -/
theorem select (m : ℕ) (hm : 3 ≤ m) (hm2 : m%2=1) : ∃ s : ℕ, 0 < s ∧
    (∀ p, p.Prime → ¬bad m p s) := by
  classical
  obtain ⟨P,hP3,hPm,hTail⟩ := large_tail m (by omega)
  let Q := Nat.primesLE P
  let I := localAllowed m
  let C := (allowed Q I).card
  let D := ∏ q ∈ Q,q
  have hQ (q : ℕ) (hq : q ∈ Q) : q.Prime := Nat.prime_of_mem_primesLE hq
  have hI (q : ℕ) (hq : q ∈ Q) (a : ℕ) (ha : a ∈ I q) : a < q := local_allowed_lt m q a ha
  have ht (q : ℕ) (hq : q ∈ Q) : 0 < (I q).card ∧ q-2 ≤ (I q).card := local_allowed_card m q (hQ q hq)
  have hC : 0 < C := by
    change 0 < (allowed Q I).card
    rw [allowed_card Q I hQ hI]
    exact prod_pos (fun q hq => (ht q hq).1)
  have hD : 0 < D := prod_pos fun q hq => (hQ q hq).pos
  obtain ⟨N,hN,hsmall⟩ := primes_sparse_at m D
  let X := D*N
  let Y := m*X+2
  let T := (Nat.primesLE Y).filter (fun p => P < p)
  let S := candidates Q I X
  let F (p : ℕ) := S.filter (bad m p)
  let U := T.biUnion F
  have hCount : S.card=C*N := interval_count_eq Q I N hQ
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ P < p :=
    ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have hMass (p : ℕ) (hpT : p ∈ T) : ((F p).card : ℝ) ≤
      12*(C:ℝ)*N*weight m p+2*C := by
    obtain ⟨hp,hpP⟩ := hT p hpT
    letI : Fact p.Prime := ⟨hp⟩
    let r := period (m : ZMod p)
    have hr : 0 < r := period_pos _
    have hpQ : p ∉ Q := fun h => hpP.not_ge (Nat.le_of_mem_primesLE h)
    have hp₂ : (2:ZMod p)≠0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p) hd
    have hpₘ : (m:ZMod p)≠0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      apply Nat.not_dvd_of_pos_of_lt (by omega : 0 < m)
      nlinarith
    have hpDisc : (m:ZMod p)^2+4≠0 := by
      intro h
      have hcast : ((m^2+4 : ℕ):ZMod p)=0 := by push_cast; exact h
      exact Nat.not_dvd_of_pos_of_lt (by positivity : 0 < m^2+4) (by omega : m^2+4 < p)
        ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
    obtain ⟨b,hb⟩ := bad_classes hpₘ hp₂ hpDisc
    let R (a : ℕ) := S.filter (fun n => n ≡ a [MOD p*r])
    have hR (a : ℕ) : ((R a).card : ℝ) ≤ 6*(C:ℝ)*N*weight m p+C := by
      have he : (6:ℝ)*C*X/D = 6*(C:ℝ)*N := by
        have hD' : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
        have hX : (X:ℝ) = (D:ℝ)*N := Nat.cast_mul D N
        rw [hX]
        field_simp <;> ring
      have h := interval_class_mass Q I X p r a hQ hI ht hp hpQ hr
      change ((R a).card : ℝ) ≤ 6*(C:ℝ)*X/D*weight m p+C at h
      rwa [he] at h
    have hsub : F p ⊆ R 0 ∪ R b := by
      intro s hs
      obtain ⟨hsS,hsb⟩ := mem_filter.mp hs
      rcases hb s hsb with h | h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hsS,h⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hsS,h⟩))
    have hc : ((F p).card : ℝ) ≤ (R 0).card+(R b).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le (R 0) (R b))
    linarith only [hc,hR 0,hR b]
  have hU : (U.card : ℝ) ≤ 12*(C:ℝ)*N*(∑ p ∈ T, weight m p)+2*(C:ℝ)*T.card := by
    calc
      _ ≤ ∑ p ∈ T, ((F p).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ p ∈ T, (12*(C:ℝ)*N*weight m p+2*C) := sum_le_sum hMass
      _ = _ := by rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]; ring
  have hTπ : (T.card : ℝ) ≤ (N:ℝ)/8 := by
    have h : (T.card : ℝ) ≤ (Nat.primesLE Y).card := by
      exact_mod_cast card_le_card (filter_subset (fun p => P < p) (Nat.primesLE Y))
    exact h.trans hsmall
  have hU' : U.card < S.card := by
    have hC' : (0:ℝ) < C := by exact_mod_cast hC
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have hprod : (0:ℝ) < (C:ℝ)*N := mul_pos hC' hN'
    have hh₁ := mul_lt_mul_of_pos_left (hTail T hT) (show (0:ℝ) < 12*(C:ℝ)*N by positivity)
    have hh₂ := mul_le_mul_of_nonneg_left hTπ (show (0:ℝ) ≤ 2*(C:ℝ) by positivity)
    have he : (S.card : ℝ) = (C:ℝ)*N := by exact_mod_cast hCount
    exact_mod_cast (show (U.card : ℝ) < S.card by nlinarith only [hU,hh₁,hh₂,he,hprod])
  obtain ⟨s,hsS,hsU⟩ := exists_mem_notMem_of_card_lt_card hU'
  have hs : s < X ∧ ∀ q ∈ Q, s%q ∈ I q := by
    simpa [S,candidates] using hsS
  have hs₂ := hs.2 2 (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩)
  have hs₃ := hs.2 3 (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_three⟩)
  have hs0 : 0 < s := by
    by_contra! hn
    have h0 : s=0 := by omega
    simp [h0,I,localAllowed] at hs₃
  refine ⟨s,hs0,?_⟩
  intro p hp
  by_cases hpP : p ≤ P
  · exact safe_at_prime (by omega) hm2 hp hs₂ hs₃ (hs.2 p (Nat.mem_primesLE.mpr ⟨hpP,hp⟩))
  · intro hb
    have hpY := bad_cutoff hm hs0 hs.1 hp hb
    have hpT : p ∈ T := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpY,hp⟩,Nat.lt_of_not_ge hpP⟩
    exact hsU (mem_biUnion.mpr ⟨p,hpT,mem_filter.mpr ⟨hsS,hb⟩⟩)

theorem block_sample : A400888Proof.BlockSample := by
  intro m hm
  by_cases he : m%2=0
  · exact ⟨1,by decide,sample_even hm he⟩
  · by_cases hone : m=1
    · subst m
      exact ⟨2,by decide,sample_one⟩
    · obtain ⟨s,hs,h⟩ := select m (by omega) (by omega)
      exact ⟨s,hs,gcd_of_not_bad h⟩

end A400888Selection

theorem OMA.solution : type_of% @OMA.S_oeis_a400888.main :=
  A400888Columns.root_from_sample A400888Selection.block_sample
