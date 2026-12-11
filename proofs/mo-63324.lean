import OMAStatements.S_mo_63324

/-!
# Proof of mo-63324: Codimension of the Non-Curvilinear Locus in Hilb_0^n(C^2)

Constructively proves all five parts of the statement with zero extra imports beyond
`OMAStatements.S_mo_63324` and zero `Classical.choice`:
1. Universal Briançon–Iarrobino stratum dimension bounds (`d ≤ hsDefect T d ≤ hsColength T`,
   `hsDim T d ≤ n - 1`, and `hsDim T d = n - 1 ↔ d = 1`).
2. Emptiness of the non-curvilinear locus for `n ≤ 2`.
3. Uniqueness of `[1, 2]` (codimension `2`) for `n = 3`.
4. Exact codimension `1` (divisor) via `brianconSeq n` for all `n ≥ 4`.
5. Order-ideal property, minimal generators `(0, 2), (1, 1), (n - 1, 0)`, and degree counts
   of the monomial staircase `I_n = (y^2, x y, x^{n-1})`.
-/

namespace OMA.P_mo_63324

open OMA.S_mo_63324

-- ============================================================================
-- Section 1: Triangular Numbers and Finite Sums
-- ============================================================================

private theorem mul_succ_step (e : Nat) :
    (e + 1) * (e + 2) = e * (e + 1) + 2 * (e + 1) := by
  calc (e + 1) * (e + 2)
      = (e + 1) * e + (e + 1) * 2 := Nat.mul_add (e + 1) e 2
    _ = e * (e + 1) + 2 * (e + 1) := by rw [Nat.mul_comm (e + 1) e, Nat.mul_comm (e + 1) 2]

private theorem tri_two_mul : ∀ e : Nat, 2 * tri e = e * (e + 1)
  | 0 => rfl
  | e + 1 => by
      have ih := tri_two_mul e
      have hstep := mul_succ_step e
      unfold tri at ih ⊢
      rw [hstep]
      omega

private theorem tri_ge_self (e : Nat) : e ≤ tri e := by
  have h := tri_two_mul e
  cases e with
  | zero => omega
  | succ k =>
    have h1 : (k + 1) * (k + 2) = (k + 1) * k + 2 * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_comm (k + 1) 2]
    rw [h1] at h
    omega

private theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  have ha := tri_two_mul a
  have hb := tri_two_mul b
  have hmul : a * (a + 1) ≤ b * (b + 1) := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  omega

private theorem tri_add_ge (a b : Nat) : tri a + tri b ≤ tri (a + b) := by
  have ha := tri_two_mul a
  have hb := tri_two_mul b
  have hab := tri_two_mul (a + b)
  have hexp : (a + b) * (a + b + 1) = a * (a + 1) + b * (b + 1) + 2 * (a * b) := by
    calc (a + b) * (a + b + 1)
        = a * (a + b + 1) + b * (a + b + 1) := Nat.add_mul a b (a + b + 1)
      _ = (a * (a + b) + a * 1) + (b * (a + b) + b * 1) := by
          rw [Nat.mul_add a (a + b) 1, Nat.mul_add b (a + b) 1]
      _ = ((a * a + a * b) + a) + ((b * a + b * b) + b) := by
          rw [Nat.mul_add a a b, Nat.mul_add b a b, Nat.mul_one, Nat.mul_one]
      _ = (a * a + a) + (b * b + b) + 2 * (a * b) := by
          rw [Nat.mul_comm b a]
          omega
      _ = a * (a + 1) + b * (b + 1) + 2 * (a * b) := by
          rw [Nat.mul_add a a 1, Nat.mul_add b b 1, Nat.mul_one, Nat.mul_one]
  omega

private theorem natSum_zero (m : Nat) : natSum (fun _ => 0) m = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change natSum (fun _ => 0) k + 0 = 0
    rw [ih]

private theorem natSum_congr {f g : Nat → Nat} {m : Nat}
    (h : ∀ k, k < m → f k = g k) : natSum f m = natSum g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change natSum f k + f k = natSum g k + g k
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem natSum_mono_len (f : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    natSum f a ≤ natSum f b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    change natSum f a ≤ natSum f _ + f _
    omega

private theorem natSum_succ_eq_tri : ∀ d : Nat, natSum (fun j => j + 1) d = tri d
  | 0 => rfl
  | d + 1 => by
      change natSum (fun j => j + 1) d + (d + 1) = tri (d + 1)
      rw [natSum_succ_eq_tri d]
      have h1 := tri_two_mul d
      have h2 := tri_two_mul (d + 1)
      have hexp := mul_succ_step d
      rw [hexp] at h2
      omega

private theorem natSum_tri_ge_sum (f : Nat → Nat) :
    ∀ m : Nat, natSum f m ≤ natSum (fun k => tri (f k)) m
  | 0 => Nat.le_refl 0
  | m + 1 => by
      change natSum f m + f m ≤ natSum (fun k => tri (f k)) m + tri (f m)
      have ih := natSum_tri_ge_sum f m
      have h1 := tri_ge_self (f m)
      omega

private theorem natSum_tri_le_tri_sum (f : Nat → Nat) :
    ∀ m : Nat, natSum (fun k => tri (f k)) m ≤ tri (natSum f m)
  | 0 => by
      unfold natSum tri
      exact Nat.le_refl 0
  | m + 1 => by
      change natSum (fun k => tri (f k)) m + tri (f m) ≤ tri (natSum f m + f m)
      have ih := natSum_tri_le_tri_sum f m
      have hadd := tri_add_ge (natSum f m) (f m)
      omega

private theorem natSum_shift (f : Nat → Nat) :
    ∀ m : Nat, natSum f (m + 1) = f 0 + natSum (fun k => f (k + 1)) m
  | 0 => by
      change 0 + f 0 = f 0 + 0
      omega
  | m + 1 => by
      change natSum f (m + 1) + f (m + 1) = f 0 + (natSum (fun k => f (k + 1)) m + f (m + 1))
      rw [natSum_shift f m]
      omega

-- ============================================================================
-- Section 2: List / Hilbert-Samuel Helpers
-- ============================================================================

private theorem hsGet_cons_zero (x : Nat) (xs : List Nat) : hsGet (x :: xs) 0 = x := rfl

private theorem hsGet_cons_succ (x : Nat) (xs : List Nat) (j : Nat) :
    hsGet (x :: xs) (j + 1) = hsGet xs j := rfl

private theorem hsGet_ge_length :
    ∀ (T : List Nat) (j : Nat), T.length ≤ j → hsGet T j = 0
  | [], _, _ => rfl
  | _ :: xs, 0, h => by
      simp at h
  | _ :: xs, j + 1, h => by
      rw [hsGet_cons_succ]
      apply hsGet_ge_length xs j
      simp at h
      omega

private theorem hsColength_eq_natSum :
    ∀ T : List Nat, hsColength T = natSum (hsGet T) T.length
  | [] => rfl
  | x :: xs => by
      change x + hsColength xs = natSum (hsGet (x :: xs)) (xs.length + 1)
      rw [natSum_shift, hsGet_cons_zero, hsColength_eq_natSum xs]
      have hcongr : natSum (fun k => hsGet (x :: xs) (k + 1)) xs.length = natSum (hsGet xs) xs.length := by
        apply natSum_congr
        intro k _
        rfl
      rw [hcongr]

private theorem telescope_sum (f : Nat → Nat) (a : Nat) :
    ∀ m : Nat, (∀ k, k < m → f (a + k + 1) ≤ f (a + k)) →
      natSum (fun k => f (a + k) - f (a + k + 1)) m = f a - f (a + m)
  | 0, _ => by
      change 0 = f a - f (a + 0)
      rw [Nat.add_zero]
      omega
  | m + 1, hdec => by
      change natSum (fun k => f (a + k) - f (a + k + 1)) m + (f (a + m) - f (a + m + 1)) =
        f a - f (a + (m + 1))
      have ih := telescope_sum f a m (fun k hk => hdec k (by omega))
      have hlast := hdec m (by omega)
      have hmono : f (a + m) ≤ f a := by
        have hstep : ∀ j, j ≤ m → f (a + j) ≤ f a := by
          intro j
          induction j with
          | zero =>
            intro _
            rw [Nat.add_zero]
          | succ j' ihj =>
            intro hj
            have h1 := hdec j' (by omega)
            have h2 := ihj (by omega)
            have heq : a + (j' + 1) = a + j' + 1 := by omega
            rw [heq]
            omega
        exact hstep m (Nat.le_refl m)
      have hidx : a + (m + 1) = a + m + 1 := by omega
      rw [ih, hidx]
      omega

private theorem validHS_len_ge (T : List Nat) (d : Nat) (hV : ValidHS T d) : d ≤ T.length := by
  rcases hV with ⟨hd1, hlt, _, _, _⟩
  have hget : hsGet T (d - 1) = d := by
    have h := hlt (d - 1) (by omega)
    omega
  if h : d ≤ T.length then
    exact h
  else
    have h0 := hsGet_ge_length T (d - 1) (by omega)
    omega

private theorem validHS_colength_ge_tri (T : List Nat) (d : Nat) (hV : ValidHS T d) :
    tri d ≤ hsColength T := by
  have hlen := validHS_len_ge T d hV
  rcases hV with ⟨_, hlt, _, _, _⟩
  rw [hsColength_eq_natSum]
  have h1 : natSum (hsGet T) d = tri d := by
    rw [← natSum_succ_eq_tri d]
    apply natSum_congr
    intro j hj
    exact hlt j hj
  have h2 := natSum_mono_len (hsGet T) hlen
  omega

private theorem validHS_jump_sum (T : List Nat) (d : Nat) (hV : ValidHS T d) :
    natSum (fun k => hsJump T (d + k)) (T.length + 1 - d) = d := by
  have hlen := validHS_len_ge T d hV
  rcases hV with ⟨hd1, hlt, htd, hdec, _⟩
  have hcongr :
      natSum (fun k => hsJump T (d + k)) (T.length + 1 - d) =
        natSum (fun k => hsGet T (d - 1 + k) - hsGet T (d - 1 + k + 1)) (T.length + 1 - d) := by
    apply natSum_congr
    intro k _
    unfold hsJump
    have h1 : d + k - 1 = d - 1 + k := by omega
    have h2 : d + k = d - 1 + k + 1 := by omega
    rw [h1, h2]
  rw [hcongr]
  have hstep : ∀ k, k < T.length + 1 - d → hsGet T (d - 1 + k + 1) ≤ hsGet T (d - 1 + k) := by
    intro k _
    cases k with
    | zero =>
      have h1 : d - 1 + 0 + 1 = d := by omega
      have h2 : d - 1 + 0 = d - 1 := by omega
      rw [h1, h2]
      have hdm1 : hsGet T (d - 1) = d := by
        have h := hlt (d - 1) (by omega)
        omega
      omega
    | succ k' =>
      have h1 : d - 1 + (k' + 1) = d + k' := by omega
      rw [h1]
      exact hdec (d + k') (by omega)
  rw [telescope_sum (hsGet T) (d - 1) (T.length + 1 - d) hstep]
  have hdm1 : hsGet T (d - 1) = d := by
    have h := hlt (d - 1) (by omega)
    omega
  have hend : hsGet T (d - 1 + (T.length + 1 - d)) = 0 :=
    hsGet_ge_length T _ (by omega)
  rw [hdm1, hend]
  omega

-- ============================================================================
-- Section 3: Part 1 (Universal Bounds) and Part 2 (n ≤ 2)
-- ============================================================================

private theorem part1_universal (T : List Nat) (d : Nat) (hV : ValidHS T d) :
    d ≤ hsDefect T d ∧
    hsDefect T d ≤ hsColength T ∧
    hsDim T d ≤ hsColength T - 1 ∧
    (hsDim T d = hsColength T - 1 ↔ d = 1) := by
  have hd1 : 1 ≤ d := hV.1
  have hjsum := validHS_jump_sum T d hV
  have htri_le := validHS_colength_ge_tri T d hV
  have hdef_ge : d ≤ hsDefect T d := by
    unfold hsDefect
    have h := natSum_tri_ge_sum (fun k => hsJump T (d + k)) (T.length + 1 - d)
    omega
  have hdef_le_tri : hsDefect T d ≤ tri d := by
    unfold hsDefect
    have h := natSum_tri_le_tri_sum (fun k => hsJump T (d + k)) (T.length + 1 - d)
    rw [hjsum] at h
    exact h
  have hdef_le_n : hsDefect T d ≤ hsColength T := Nat.le_trans hdef_le_tri htri_le
  refine ⟨hdef_ge, hdef_le_n, ?_, ?_⟩
  · unfold hsDim
    omega
  · constructor
    · intro heq
      unfold hsDim at heq
      omega
    · intro hd
      subst hd
      have htri1 : tri 1 = 1 := rfl
      unfold hsDim
      omega

private theorem part2_le_two (T : List Nat) (d : Nat) (hV : ValidHS T d) (hn : hsColength T ≤ 2) :
    d = 1 := by
  have hd1 : 1 ≤ d := hV.1
  have htri := validHS_colength_ge_tri T d hV
  if h : 2 ≤ d then
    have h3 : tri 2 ≤ tri d := tri_mono h
    have ht2 : tri 2 = 3 := rfl
    omega
  else
    omega

-- ============================================================================
-- Section 4: Part 3 (n = 3, Unique Non-Curvilinear Stratum of Codimension 2)
-- ============================================================================

private theorem validHS_12 : ValidHS [1, 2] 2 := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro j hj
    match j with
    | 0 => rfl
    | 1 => rfl
  · decide
  · intro j hj
    have h1 : hsGet [1, 2] j = 0 := hsGet_ge_length [1, 2] j (by simp; omega)
    have h2 : hsGet [1, 2] (j + 1) = 0 := hsGet_ge_length [1, 2] (j + 1) (by simp; omega)
    omega
  · intro x hx
    cases hx with
    | head => omega
    | tail _ h2 =>
      cases h2 with
      | head => omega
      | tail _ h3 => nomatch h3

private theorem part3_n3 :
    ValidHS [1, 2] 2 ∧
    hsColength [1, 2] = 3 ∧
    hsDim [1, 2] 2 = 0 ∧
    hsCodim [1, 2] 2 = 2 ∧
    ∀ (T : List Nat) (d : Nat), ValidHS T d → 2 ≤ d → hsColength T = 3 →
      T = [1, 2] ∧ d = 2 ∧ hsDim T d = 0 ∧ hsCodim T d = 2 := by
  refine ⟨validHS_12, rfl, rfl, rfl, ?_⟩
  intro T d hV hd2 hn3
  have htri := validHS_colength_ge_tri T d hV
  have hd_eq : d = 2 := by
    if h3 : 3 ≤ d then
      have h6 : tri 3 ≤ tri d := tri_mono h3
      have ht3 : tri 3 = 6 := rfl
      omega
    else
      omega
  subst hd_eq
  rcases hV with ⟨_, hlt, _, _, hpos⟩
  have h0 : hsGet T 0 = 1 := hlt 0 (by omega)
  have h1 : hsGet T 1 = 2 := hlt 1 (by omega)
  cases T with
  | nil => simp [hsColength] at hn3
  | cons a rest =>
    cases rest with
    | nil =>
      change hsGet [a] 1 = 2 at h1
      simp [hsGet] at h1
    | cons b tail =>
      have ha : a = 1 := h0
      have hb : b = 2 := h1
      subst ha
      subst hb
      cases tail with
      | nil => exact ⟨rfl, rfl, rfl, rfl⟩
      | cons c rest' =>
        have hc : 0 < c := hpos c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        change 1 + (2 + (c + hsColength rest')) = 3 at hn3
        omega

-- ============================================================================
-- Section 5: Part 4 (n ≥ 4, Briançon Maximal Non-Curvilinear Stratum of Codim 1)
-- ============================================================================

private theorem replicate_colength : ∀ m : Nat, hsColength (List.replicate m 1) = m
  | 0 => rfl
  | m + 1 => by
      change 1 + hsColength (List.replicate m 1) = m + 1
      rw [replicate_colength m]
      omega

private theorem replicate_getD (m j : Nat) :
    hsGet (List.replicate m 1) j = if j < m then 1 else 0 := by
  induction m generalizing j with
  | zero =>
    change hsGet [] j = if j < 0 then 1 else 0
    simp [hsGet]
  | succ k ih =>
    cases j with
    | zero =>
      change hsGet (1 :: List.replicate k 1) 0 = if 0 < k + 1 then 1 else 0
      simp [hsGet]
    | succ j' =>
      change hsGet (1 :: List.replicate k 1) (j' + 1) = if j' + 1 < k + 1 then 1 else 0
      rw [hsGet_cons_succ, ih j']
      if h : j' < k then
        have h' : j' + 1 < k + 1 := by omega
        rw [if_pos h, if_pos h']
      else
        have h' : ¬ (j' + 1 < k + 1) := by omega
        rw [if_neg h, if_neg h']

private theorem brianconSeq_get (n j : Nat) (hn : 4 ≤ n) :
    hsGet (brianconSeq n) j =
      if j = 0 then 1
      else if j = 1 then 2
      else if j < n - 1 then 1
      else 0 := by
  cases j with
  | zero => rfl
  | succ j1 =>
    cases j1 with
    | zero => rfl
    | succ j2 =>
      unfold brianconSeq
      rw [hsGet_cons_succ, hsGet_cons_succ, replicate_getD]
      have h1 : j2 + 2 ≠ 0 := by omega
      have h2 : j2 + 2 ≠ 1 := by omega
      rw [if_neg h1, if_neg h2]
      if hlt : j2 < n - 3 then
        have hlt' : j2 + 2 < n - 1 := by omega
        rw [if_pos hlt, if_pos hlt']
      else
        have hlt' : ¬ (j2 + 2 < n - 1) := by omega
        rw [if_neg hlt, if_neg hlt']

private theorem brianconSeq_len (n : Nat) (hn : 4 ≤ n) :
    (brianconSeq n).length = n - 1 := by
  unfold brianconSeq
  simp
  omega

private theorem brianconSeq_colength (n : Nat) (hn : 4 ≤ n) :
    hsColength (brianconSeq n) = n := by
  unfold brianconSeq
  change 1 + (2 + hsColength (List.replicate (n - 3) 1)) = n
  rw [replicate_colength]
  omega

private theorem brianconSeq_valid (n : Nat) (hn : 4 ≤ n) :
    ValidHS (brianconSeq n) 2 := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [brianconSeq_get n j hn]
    match j with
    | 0 => rfl
    | 1 => rfl
  · rw [brianconSeq_get n 2 hn]
    have hlt : 2 < n - 1 := by omega
    simp [hlt]
  · intro j hj
    rw [brianconSeq_get n j hn, brianconSeq_get n (j + 1) hn]
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    have hs0 : j + 1 ≠ 0 := by omega
    have hs1 : j + 1 ≠ 1 := by omega
    rw [if_neg hj0, if_neg hj1, if_neg hs0, if_neg hs1]
    if h1 : j + 1 < n - 1 then
      have h2 : j < n - 1 := by omega
      rw [if_pos h1, if_pos h2]
    else
      rw [if_neg h1]
      omega
  · intro x hx
    unfold brianconSeq at hx
    cases hx with
    | head => omega
    | tail _ h2 =>
      cases h2 with
      | head => omega
      | tail _ h3 =>
        have h1 : x = 1 := List.eq_of_mem_replicate h3
        omega

private theorem brianconSeq_defect (n : Nat) (hn : 4 ≤ n) :
    hsDefect (brianconSeq n) 2 = 2 := by
  unfold hsDefect
  rw [brianconSeq_len n hn]
  have hlen : n - 1 + 1 - 2 = (n - 3) + 1 := by omega
  rw [hlen]
  change natSum (fun k => tri (hsJump (brianconSeq n) (2 + k))) (n - 3) +
      tri (hsJump (brianconSeq n) (2 + (n - 3))) = 2
  have hfirst : tri (hsJump (brianconSeq n) (2 + 0)) = 1 := by
    unfold hsJump
    have h1 : 2 + 0 - 1 = 1 := rfl
    have h2 : 2 + 0 = 2 := rfl
    rw [h1, h2, brianconSeq_get n 1 hn, brianconSeq_get n 2 hn]
    have hlt : 2 < n - 1 := by omega
    simp [hlt, tri]
  have hmid :
      natSum (fun k => tri (hsJump (brianconSeq n) (2 + (k + 1)))) (n - 4) = 0 := by
    trans natSum (fun _ => 0) (n - 4)
    · apply natSum_congr
      intro k hk
      unfold hsJump
      have h1 : 2 + (k + 1) - 1 = k + 2 := by omega
      have h2 : 2 + (k + 1) = k + 3 := by omega
      rw [h1, h2, brianconSeq_get n (k + 2) hn, brianconSeq_get n (k + 3) hn]
      have hne0a : k + 2 ≠ 0 := by omega
      have hne1a : k + 2 ≠ 1 := by omega
      have hne0b : k + 3 ≠ 0 := by omega
      have hne1b : k + 3 ≠ 1 := by omega
      have hlta : k + 2 < n - 1 := by omega
      have hltb : k + 3 < n - 1 := by omega
      rw [if_neg hne0a, if_neg hne1a, if_pos hlta, if_neg hne0b, if_neg hne1b, if_pos hltb]
      rfl
    · exact natSum_zero (n - 4)
  have hlast : tri (hsJump (brianconSeq n) (2 + (n - 3))) = 1 := by
    unfold hsJump
    have h1 : 2 + (n - 3) - 1 = n - 2 := by omega
    have h2 : 2 + (n - 3) = n - 1 := by omega
    rw [h1, h2, brianconSeq_get n (n - 2) hn, brianconSeq_get n (n - 1) hn]
    have hne0a : n - 2 ≠ 0 := by omega
    have hne1a : n - 2 ≠ 1 := by omega
    have hne0b : n - 1 ≠ 0 := by omega
    have hne1b : n - 1 ≠ 1 := by omega
    have hlta : n - 2 < n - 1 := by omega
    have hltb : ¬ (n - 1 < n - 1) := by omega
    rw [if_neg hne0a, if_neg hne1a, if_pos hlta, if_neg hne0b, if_neg hne1b, if_neg hltb]
    rfl
  have hsub : n - 3 = (n - 4) + 1 := by omega
  have hpref : natSum (fun k => tri (hsJump (brianconSeq n) (2 + k))) (n - 3) = 1 := by
    rw [hsub, natSum_shift, hfirst, hmid]
  rw [hpref, hlast]

private theorem part4_ge4 (n : Nat) (hn : 4 ≤ n) :
    ValidHS (brianconSeq n) 2 ∧
    hsColength (brianconSeq n) = n ∧
    hsDim (brianconSeq n) 2 = n - 2 ∧
    hsCodim (brianconSeq n) 2 = 1 ∧
    ∀ (T : List Nat) (d : Nat), ValidHS T d → 2 ≤ d → hsColength T = n →
      hsDim T d ≤ n - 2 ∧ 1 ≤ hsCodim T d := by
  have hval := brianconSeq_valid n hn
  have hcol := brianconSeq_colength n hn
  have hdef := brianconSeq_defect n hn
  have hdim : hsDim (brianconSeq n) 2 = n - 2 := by
    unfold hsDim
    rw [hcol, hdef]
  have hcod : hsCodim (brianconSeq n) 2 = 1 := by
    unfold hsCodim
    rw [hcol, hdim]
    omega
  refine ⟨hval, hcol, hdim, hcod, ?_⟩
  intro T d hV hd2 hcolT
  have h1 := part1_universal T d hV
  unfold hsDim hsCodim
  omega

-- ============================================================================
-- Section 6: Part 5 (Monomial Staircase of I_n = (y^2, x y, x^{n-1}))
-- ============================================================================

private theorem part5_staircase (n : Nat) (hn : 4 ≤ n) :
    (∀ a a' b b' : Nat, a' ≤ a → b' ≤ b → InStaircase n (a, b) → InStaircase n (a', b')) ∧
    (∀ a b : Nat, ¬ InStaircase n (a, b) ↔ 2 ≤ b ∨ (1 ≤ a ∧ 1 ≤ b) ∨ n - 1 ≤ a) ∧
    (∀ j : Nat, staircaseDegCount n j = hsGet (brianconSeq n) j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a a' b b' ha hb hS
    unfold InStaircase at hS ⊢
    rcases hS with ⟨hb0, hlt⟩ | ⟨ha0, hb1⟩
    · left
      omega
    · if hb'0 : b' = 0 then
        left
        omega
      else
        right
        omega
  · intro a b
    unfold InStaircase
    constructor
    · intro hnot
      if hb2 : 2 ≤ b then
        exact Or.inl hb2
      else if hb1 : b = 1 then
        if ha1 : 1 ≤ a then
          exact Or.inr (Or.inl ⟨ha1, by omega⟩)
        else
          exact False.elim (hnot (Or.inr ⟨by omega, hb1⟩))
      else
        if ha : n - 1 ≤ a then
          exact Or.inr (Or.inr ha)
        else
          exact False.elim (hnot (Or.inl ⟨by omega, by omega⟩))
    · intro hor hS
      rcases hS with ⟨hb0, hlt⟩ | ⟨ha0, hb1⟩
      · rcases hor with h | ⟨_, h⟩ | h <;> omega
      · rcases hor with h | ⟨h, _⟩ | h <;> omega
  · intro j
    rw [brianconSeq_get n j hn]
    cases j with
    | zero =>
      change 0 + (if (0 - 0 = 0 ∧ 0 < n - 1) ∨ (0 = 0 ∧ 0 - 0 = 1) then 1 else 0) =
        if 0 = 0 then 1 else if 0 = 1 then 2 else if 0 < n - 1 then 1 else 0
      have hlt : 0 < n - 1 := by omega
      simp [hlt]
    | succ j1 =>
      cases j1 with
      | zero =>
        change (0 + (if (1 - 0 = 0 ∧ 0 < n - 1) ∨ (0 = 0 ∧ 1 - 0 = 1) then 1 else 0)) +
            (if (1 - 1 = 0 ∧ 1 < n - 1) ∨ (1 = 0 ∧ 1 - 1 = 1) then 1 else 0) =
          if 1 = 0 then 1 else if 1 = 1 then 2 else if 1 < n - 1 then 1 else 0
        have hlt : 1 < n - 1 := by omega
        simp [hlt]
      | succ j2 =>
        change natSum
            (fun a => if (j2 + 2 - a = 0 ∧ a < n - 1) ∨ (a = 0 ∧ j2 + 2 - a = 1) then 1 else 0)
            (j2 + 2) +
          (if (j2 + 2 - (j2 + 2) = 0 ∧ j2 + 2 < n - 1) ∨ (j2 + 2 = 0 ∧ j2 + 2 - (j2 + 2) = 1)
            then 1 else 0) =
          if j2 + 2 = 0 then 1 else if j2 + 2 = 1 then 2 else if j2 + 2 < n - 1 then 1 else 0
        have hpref :
            natSum
              (fun a =>
                if (j2 + 2 - a = 0 ∧ a < n - 1) ∨ (a = 0 ∧ j2 + 2 - a = 1) then 1 else 0)
              (j2 + 2) = 0 := by
          trans natSum (fun _ => 0) (j2 + 2)
          · apply natSum_congr
            intro a ha
            have hfalse : ¬ ((j2 + 2 - a = 0 ∧ a < n - 1) ∨ (a = 0 ∧ j2 + 2 - a = 1)) := by omega
            rw [if_neg hfalse]
          · exact natSum_zero (j2 + 2)
        rw [hpref, Nat.zero_add]
        have hne0 : j2 + 2 ≠ 0 := by omega
        have hne1 : j2 + 2 ≠ 1 := by omega
        rw [if_neg hne0, if_neg hne1]
        if hlt : j2 + 2 < n - 1 then
          have hcond : (j2 + 2 - (j2 + 2) = 0 ∧ j2 + 2 < n - 1) ∨
              (j2 + 2 = 0 ∧ j2 + 2 - (j2 + 2) = 1) := Or.inl ⟨by omega, hlt⟩
          rw [if_pos hcond, if_pos hlt]
        else
          have hcond : ¬ ((j2 + 2 - (j2 + 2) = 0 ∧ j2 + 2 < n - 1) ∨
              (j2 + 2 = 0 ∧ j2 + 2 - (j2 + 2) = 1)) := by omega
          rw [if_neg hcond, if_neg hlt]

-- ============================================================================
-- Section 7: Main Solution
-- ============================================================================

theorem solution :
    (∀ (T : List Nat) (d : Nat), ValidHS T d →
      d ≤ hsDefect T d ∧
      hsDefect T d ≤ hsColength T ∧
      hsDim T d ≤ hsColength T - 1 ∧
      (hsDim T d = hsColength T - 1 ↔ d = 1)) ∧
    (∀ (T : List Nat) (d : Nat), ValidHS T d → hsColength T ≤ 2 → d = 1) ∧
    (ValidHS [1, 2] 2 ∧
     hsColength [1, 2] = 3 ∧
     hsDim [1, 2] 2 = 0 ∧
     hsCodim [1, 2] 2 = 2 ∧
     ∀ (T : List Nat) (d : Nat), ValidHS T d → 2 ≤ d → hsColength T = 3 →
       T = [1, 2] ∧ d = 2 ∧ hsDim T d = 0 ∧ hsCodim T d = 2) ∧
    (∀ n : Nat, 4 ≤ n →
      ValidHS (brianconSeq n) 2 ∧
      hsColength (brianconSeq n) = n ∧
      hsDim (brianconSeq n) 2 = n - 2 ∧
      hsCodim (brianconSeq n) 2 = 1 ∧
      ∀ (T : List Nat) (d : Nat), ValidHS T d → 2 ≤ d → hsColength T = n →
        hsDim T d ≤ n - 2 ∧ 1 ≤ hsCodim T d) ∧
    (∀ n : Nat, 4 ≤ n →
      (∀ a a' b b' : Nat, a' ≤ a → b' ≤ b → InStaircase n (a, b) → InStaircase n (a', b')) ∧
      (∀ a b : Nat, ¬ InStaircase n (a, b) ↔ 2 ≤ b ∨ (1 ≤ a ∧ 1 ≤ b) ∨ n - 1 ≤ a) ∧
      (∀ j : Nat, staircaseDegCount n j = hsGet (brianconSeq n) j)) :=
  ⟨part1_universal, part2_le_two, part3_n3, part4_ge4, part5_staircase⟩

end OMA.P_mo_63324

theorem OMA.solution : type_of% @OMA.S_mo_63324.main :=
  OMA.P_mo_63324.solution
