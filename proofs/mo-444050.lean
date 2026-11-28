import OMAStatements.S_mo_444050
import Mathlib.Data.Nat.Basic

/-!
A blockwise proof of the main permutation conjecture in MO444050.
On the Fibonacci interval [F_(k+1),F_(k+2)), the map is a translated
permutation P_k of [0,F_k). The identity
  P_(k+3) = rotate(F_(k+1),F_k) composed with P_(k+2)
proves this by induction; rotate(p,q) rotates the finite interval1..p+q
and has inverse rotate(q,p). The proof includes the indexing bounds and
the equivalence between zero offset and the Fibonacci-number branch.

The source question links Mikhail Kurkov's related OEIS A358733 (2023),
https://oeis.org/A358733 . That sequence has an additional recursive
correction a(h(n))-h(n), so it is distinct from the explicit map proved
here. We use Mathlib's existing Fibonacci facts. This submission concerns
the source's explicit Fibonacci permutation, not its separate request
for a binary analogue, and makes no research or formalization-priority claim.
-/

namespace OMA.S_mo_444050

private lemma arg_le_fib (k : ℕ) : k ≤ Nat.fib (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
      have hrec : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
        simpa only [Nat.add_assoc] using Nat.fib_add_two (n := k + 1)
      change k + 2 ≤ Nat.fib (k + 3)
      change k + 1 ≤ Nat.fib (k + 2) at ih
      omega

@[simp] private lemma idx_zero : idx 0 = 0 := rfl

private lemma idx_lower {n : ℕ} (hn : 0 < n) : Nat.fib (idx n + 1) ≤ n := by
  exact Nat.findGreatest_spec (P := fun k => Nat.fib (k + 1) ≤ n)
    (m := 0) (Nat.zero_le n) (by simpa using (show 1 ≤ n by omega))

private lemma idx_upper (n : ℕ) : n < Nat.fib (idx n + 2) := by
  by_contra hn
  have h : Nat.fib (idx n + 1 + 1) ≤ n := by
    simpa only [Nat.add_assoc] using (show Nat.fib (idx n + 2) ≤ n by omega)
  have hb : idx n + 1 ≤ n := (arg_le_fib (idx n + 1)).trans h
  have hm : idx n + 1 ≤ idx n := Nat.le_findGreatest hb h
  omega

private lemma idx_pos {n : ℕ} (hn : 0 < n) : 0 < idx n := by
  have h : 1 ≤ idx n := Nat.le_findGreatest (m := 1) (by omega) (by simpa using (show 1 ≤ n by omega))
  omega

private lemma idx_eq {n k : ℕ} (hl : Nat.fib (k + 1) ≤ n)
    (hu : n < Nat.fib (k + 2)) : idx n = k := by
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨(arg_le_fib k).trans hl, fun _ => hl, ?_⟩
  intro m hkm _ hm
  have hmono := Nat.fib_mono (show k + 2 ≤ m + 1 by omega)
  omega

private lemma offset_zero_iff {n : ℕ} (hn : 0 < n) :
    offset n = 0 ↔ ∃ k : ℕ, Nat.fib k = n := by
  have hl := idx_lower hn
  have hu := idx_upper n
  constructor
  · intro h
    refine ⟨idx n + 1, ?_⟩
    unfold offset at h
    omega
  · rintro ⟨k, hk⟩
    have hki : k ≤ idx n + 1 := by
      by_contra h
      have hm := Nat.fib_mono (show idx n + 2 ≤ k by omega)
      omega
    have hm := Nat.fib_mono hki
    unfold offset
    omega

private lemma inner_bounds {x : ℕ} (hx : 0 < x) :
    Nat.fib (idx (x - 1)) < x ∧ x ≤ Nat.fib (idx (x - 1) + 2) := by
  have hu := idx_upper (x - 1)
  constructor
  · by_cases h1 : x = 1
    · simp [h1]
    · have hl := idx_lower (show 0 < x - 1 by omega)
      have hm := Nat.fib_le_fib_succ (n := idx (x - 1))
      omega
  · omega

private lemma inner_zero {x : ℕ} (hx : 0 < x) : idx (x - 1) = 0 ↔ x = 1 := by
  constructor
  · intro h
    have hu := idx_upper (x - 1)
    simp only [h, Nat.zero_add, Nat.fib_two] at hu
    omega
  · intro h
    simp [h]

private def rotate (p q x : ℕ) : ℕ :=
  if x = 0 then 0 else if x ≤ q then x + p else if x ≤ p + q then x - q else x

private lemma rotate_inverse (p q x : ℕ) : rotate q p (rotate p q x) = x := by
  unfold rotate
  split_ifs <;> omega

private lemma rotate_bijective (p q : ℕ) : Function.Bijective (rotate p q) :=
  ⟨Function.LeftInverse.injective (rotate_inverse p q),
    Function.RightInverse.surjective (rotate_inverse q p)⟩

private def block (k x : ℕ) : ℕ :=
  if x = 0 ∨ Nat.fib k ≤ x then x else
  x - Nat.fib (idx (x - 1)) +
    if k % 2 = idx (x - 1) % 2 then Nat.fib (k - 2) else 0

@[simp] private lemma block_zero (k : ℕ) : block k 0 = 0 := by simp [block]
private lemma block_outside {k x : ℕ} (hx : Nat.fib k ≤ x) : block k x = x := by simp [block, hx]
private lemma block_inside {k x : ℕ} (h0 : 0 < x) (hx : x < Nat.fib k) :
    block k x = x - Nat.fib (idx (x - 1)) +
      if k % 2 = idx (x - 1) % 2 then Nat.fib (k - 2) else 0 := by
  simp [block, Nat.ne_of_gt h0, Nat.not_le.mpr hx]

private lemma idx_le_of_lt {n k : ℕ} (hn : n < Nat.fib (k + 2)) : idx n ≤ k := by
  by_cases h0 : n = 0
  · simp [h0]
  · have hl := idx_lower (show 0 < n by omega)
    by_contra hk
    have hm := Nat.fib_mono (show k + 2 ≤ idx n + 1 by omega)
    omega

private lemma inner_endpoint (k : ℕ) : idx (Nat.fib (k + 2) - 1) = k := by
  by_cases hk : k = 0
  · simp [hk]
  · apply idx_eq
    · have hs : Nat.fib (k + 1) < Nat.fib (k + 2) := by
        simpa only [Nat.add_assoc] using Nat.fib_lt_fib_succ (n := k + 1) (by omega)
      omega
    · have hp : 0 < Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
      omega

private lemma block_recurrence (k x : ℕ) :
    block (k + 3) x = rotate (Nat.fib (k + 1)) (Nat.fib k) (block (k + 2) x) := by
  have hf := Nat.fib_add_two (n := k)
  have hg : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
    simpa only [Nat.add_assoc] using Nat.fib_add_two (n := k + 1)
  have hsub : k + 3 - 2 = k + 1 := by omega
  have hfg : Nat.fib (k + 2) < Nat.fib (k + 3) :=
    Nat.fib_lt_fib_succ (by omega)
  by_cases h0 : x = 0
  · simp [h0, rotate]
  have hx0 : 0 < x := by omega
  by_cases ho : Nat.fib (k + 3) ≤ x
  · rw [block_outside ho, block_outside (by omega)]
    simp only [rotate]
    split_ifs <;> omega
  have hinside : x < Nat.fib (k + 3) := by omega
  rw [block_inside hx0 hinside]
  simp only [hsub]
  by_cases hm : Nat.fib (k + 2) ≤ x
  · rw [block_outside hm]
    by_cases he : x = Nat.fib (k + 2)
    · subst x
      rw [inner_endpoint]
      have hp : (k + 3) % 2 ≠ k % 2 := by omega
      simp only [hp, ↓reduceIte]
      unfold rotate
      split_ifs <;> omega
    · have hj : idx (x - 1) = k + 1 := by
        apply idx_eq
        · change Nat.fib (k + 2) ≤ x - 1
          omega
        · change x - 1 < Nat.fib (k + 3)
          omega
      rw [hj]
      have hp : (k + 3) % 2 = (k + 1) % 2 := by omega
      simp only [hp, ↓reduceIte]
      unfold rotate
      split_ifs <;> omega
  · have hxprev : x < Nat.fib (k + 2) := by omega
    rw [block_inside hx0 hxprev]
    have hj : idx (x - 1) ≤ k := idx_le_of_lt (by omega)
    obtain ⟨hbpos, hbupper⟩ := inner_bounds hx0
    have hjrec := Nat.fib_add_two (n := idx (x - 1))
    have hfmono := Nat.fib_mono (show idx (x - 1) + 1 ≤ k + 1 by omega)
    by_cases hp : (k + 2) % 2 = idx (x - 1) % 2
    · have hpnew : (k + 3) % 2 ≠ idx (x - 1) % 2 := by omega
      simp only [hp, hpnew, ↓reduceIte, Nat.add_sub_cancel, Nat.add_zero]
      unfold rotate
      split_ifs <;> omega
    · have hpnew : (k + 3) % 2 = idx (x - 1) % 2 := by omega
      have hjstrict : idx (x - 1) + 1 ≤ k := by omega
      have hfsmall := Nat.fib_mono hjstrict
      simp only [hp, hpnew, ↓reduceIte, Nat.add_zero]
      unfold rotate
      split_ifs <;> omega

private lemma block_bijective (k : ℕ) : Function.Bijective (block k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | _ | k
    · have he : block 0 = id := by funext x; simp [block]
      rw [he]
      exact Function.bijective_id
    · have he : block 1 = id := by funext x; simp [block]
      rw [he]
      exact Function.bijective_id
    · have he : block 2 = id := by funext x; simp [block]
      rw [he]
      exact Function.bijective_id
    · have he : block (k + 3) =
          rotate (Nat.fib (k + 1)) (Nat.fib k) ∘ block (k + 2) := by
        funext x
        exact block_recurrence k x
      rw [he]
      exact (rotate_bijective _ _).comp (ih (k + 2) (by omega))

private lemma sequence_block {n : ℕ} (hn : 0 < n) :
    sequence n = Nat.fib (idx n + 1) + block (idx n) (offset n) := by
  have hl := idx_lower hn
  have hu := idx_upper n
  have hf := Nat.fib_add_two (n := idx n)
  have hb : offset n < Nat.fib (idx n) := by unfold offset; omega
  by_cases h0 : offset n = 0
  · simp only [sequence, h0, or_true, ↓reduceIte, block_zero, Nat.add_zero]
    unfold offset at h0
    omega
  · have hx : 0 < offset n := by omega
    rw [block_inside hx hb]
    have hib := (inner_bounds hx).1
    simp only [sequence, Nat.ne_of_gt hn, h0, or_self, ↓reduceIte]
    unfold offset at *
    split_ifs <;> omega


private theorem blockwise_bijective
    (f g : ℕ → ℕ) (P : ℕ → ℕ → ℕ) (a : ℕ → ℕ)
    (a0 : a 0 = 0)
    (lower : ∀ n : ℕ, 0 < n → f (g n + 1) ≤ n)
    (upper : ∀ n : ℕ, 0 < n → n < f (g n + 2))
    (geq : ∀ n k : ℕ, f (k + 1) ≤ n → n < f (k + 2) → g n = k)
    (fpos : ∀ k : ℕ, 0 < f (k + 1))
    (fadd : ∀ k : ℕ, f (k + 2) = f (k + 1) + f k)
    (Pbij : ∀ k : ℕ, Function.Bijective (P k))
    (Pout : ∀ k x : ℕ, f k ≤ x → P k x = x)
    (ablock : ∀ n : ℕ, 0 < n →
      a n = f (g n + 1) + P (g n) (n - f (g n + 1))) :
    Function.Bijective a := by
  have Pin (k x : ℕ) : P k x < f k ↔ x < f k := by
    constructor
    · intro hp
      by_cases hx : x < f k
      · exact hx
      · have hfx : f k ≤ x := by omega
        rw [Pout k x hfx] at hp
        exact hp
    · intro hx
      by_cases hp : P k x < f k
      · exact hp
      · have hfp : f k ≤ P k x := by omega
        have hfix : P k x = x := (Pbij k).1 (Pout k (P k x) hfp)
        omega
  have offset_lt (n : ℕ) (hn : 0 < n) : n - f (g n + 1) < f (g n) := by
    have hl := lower n hn
    have hu := upper n hn
    rw [fadd] at hu
    omega
  have apos (n : ℕ) (hn : 0 < n) : 0 < a n := by
    rw [ablock n hn]
    have hp := fpos (g n)
    omega
  have ga (n : ℕ) (hn : 0 < n) : g (a n) = g n := by
    apply geq
    · rw [ablock n hn]
      omega
    · have hp := (Pin (g n) (n - f (g n + 1))).mpr (offset_lt n hn)
      rw [ablock n hn, fadd]
      omega
  constructor
  · intro x y hxy
    by_cases hx : x = 0
    · subst x
      by_cases hy : y = 0
      · exact hy.symm
      · have hp := apos y (by omega)
        rw [a0] at hxy
        omega
    · by_cases hy : y = 0
      · subst y
        have hp := apos x (by omega)
        rw [a0] at hxy
        omega
      · have hxpos : 0 < x := by omega
        have hypos : 0 < y := by omega
        have hg : g x = g y := by rw [← ga x hxpos, ← ga y hypos, hxy]
        have hp : P (g y) (x - f (g y + 1)) =
            P (g y) (y - f (g y + 1)) := by
          rw [ablock x hxpos, ablock y hypos, hg] at hxy
          omega
        have he := (Pbij (g y)).1 hp
        have hlx := lower x hxpos
        have hly := lower y hypos
        rw [hg] at hlx
        omega
  · intro y
    by_cases hy : y = 0
    · subst y
      exact ⟨0, a0⟩
    · have hypos : 0 < y := by omega
      obtain ⟨x, hx⟩ := (Pbij (g y)).2 (y - f (g y + 1))
      have hxi : x < f (g y) := (Pin (g y) x).mp (by
        rw [hx]
        exact offset_lt y hypos)
      have hn : 0 < f (g y + 1) + x := by
        have hf := fpos (g y)
        omega
      have hgn : g (f (g y + 1) + x) = g y := by
        apply geq
        · omega
        · rw [fadd]
          omega
      refine ⟨f (g y + 1) + x, ?_⟩
      rw [ablock _ hn, hgn, Nat.add_sub_cancel_left, hx]
      exact Nat.add_sub_of_le (lower y hypos)


private theorem sequence_bijective : Function.Bijective sequence := by
  apply blockwise_bijective Nat.fib idx block sequence
  · simp [sequence]
  · exact fun _ hn => idx_lower hn
  · exact fun n _ => idx_upper n
  · exact fun _ _ hl hu => idx_eq hl hu
  · exact fun _ => Nat.fib_pos.mpr (by omega)
  · intro k
    rw [Nat.fib_add_two, Nat.add_comm]
  · exact block_bijective
  · exact fun _ _ hx => block_outside hx
  · exact fun _ hn => sequence_block hn


end OMA.S_mo_444050

theorem OMA.solution : type_of% @OMA.S_mo_444050.main :=
  OMA.S_mo_444050.sequence_bijective
