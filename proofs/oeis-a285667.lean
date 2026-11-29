import OMAStatements.S_oeis_a285667

/-!
# Proof of OEIS A285667

We establish that the left-to-right replacement rule `00 -> 001`, `01 -> 0010`, `1 -> 010`
starting from `00` is conjugate to the standard 3-letter Tribonacci morphism
`Z -> Z Y`, `Y -> Z X`, `X -> Z` under the block decoding
`Z = 0010`, `Y = 010`, `X = 10`.

Using this morphism we prove:
1. `replace` is prefix-monotone, so `stage k` is a prefix of `stage l` for `k <= l`.
2. Every `stage k` is sandwiched between `decode (W m)` words, where `W m` is built from
   iterates `T j = sig^[j] [Z]`, giving existence and uniqueness of `Occurs bit n p` and
   an exact formula `position true n = decLen ((W m).take n) - 1`.
3. Letting `l` be the real root of `x^3 = x^2 + x + 1` in `(18392/10000, 18393/10000)`,
   `m = l^2`, and `z = (l + 1)/2`, the discrepancy `d k = f (T k)` satisfies the exact
   second-order recurrence `d (k+2) + (l - 1) * d (k+1) + (1/l) * d k = 0` and an exact
   quadratic Lyapunov decay `E (k+1) = (1/l) * E k`, yielding `|d k| <= (11/10) * (3/4)^k`.
4. Decomposing prefixes of `W` into full `T j` blocks plus a prefix of `T M` yields
   sharp uniform discrepancy bounds for `position true n - m * n`, and complementary
   counting yields sharp bounds for `position false n - z * n`, establishing both limits,
   the global ratio bounds, and the four extremal values.
-/

namespace OMA.S_oeis_a285667_Proof

open OMA.S_oeis_a285667

/-! ### Part 1: Prefix-monotonicity of `replace` and `stage` -/

private theorem replace_isPrefix_replace :
    ∀ u v : List Bool, u.IsPrefix v → (replace u).IsPrefix (replace v)
  | [], _, _ => List.nil_prefix
  | [false], v, h => by
    rcases h with ⟨t, rfl⟩
    cases t with
    | nil => exact List.prefix_rfl
    | cons b t' =>
      cases b
      · exact ⟨[false, true] ++ replace t', by simp [replace]⟩
      · exact ⟨[false, true, false] ++ replace t', by simp [replace]⟩
  | false :: false :: u', v, h => by
    rcases h with ⟨t, rfl⟩
    have hrec := replace_isPrefix_replace u' (u' ++ t) ⟨t, rfl⟩
    rcases hrec with ⟨r, hr⟩
    exact ⟨r, by simp [replace, hr]⟩
  | false :: true :: u', v, h => by
    rcases h with ⟨t, rfl⟩
    have hrec := replace_isPrefix_replace u' (u' ++ t) ⟨t, rfl⟩
    rcases hrec with ⟨r, hr⟩
    exact ⟨r, by simp [replace, hr]⟩
  | true :: u', v, h => by
    rcases h with ⟨t, rfl⟩
    have hrec := replace_isPrefix_replace u' (u' ++ t) ⟨t, rfl⟩
    rcases hrec with ⟨r, hr⟩
    exact ⟨r, by simp [replace, hr]⟩

private theorem stage_succ (k : ℕ) : stage (k + 1) = replace (stage k) := by
  simp [stage, Function.iterate_succ_apply']

private theorem stage_isPrefix_succ (k : ℕ) : (stage k).IsPrefix (stage (k + 1)) := by
  induction k with
  | zero => exact ⟨[true], by decide⟩
  | succ k ih =>
    rw [stage_succ (k + 1)]
    conv_lhs => rw [stage_succ k]
    exact replace_isPrefix_replace _ _ ih

private theorem stage_isPrefix {k l : ℕ} (h : k ≤ l) : (stage k).IsPrefix (stage l) := by
  induction l with
  | zero =>
    have hk : k = 0 := Nat.le_zero.mp h
    subst hk
    exact List.prefix_rfl
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact List.prefix_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (stage_isPrefix_succ l)

/-! ### Part 2: Exact 3-letter Tribonacci morphism -/

private inductive Tri where
  | Z
  | Y
  | X
  deriving DecidableEq

private def decTri : Tri → List Bool
  | .Z => [false, false, true, false]
  | .Y => [false, true, false]
  | .X => [true, false]

private def decLenTri : Tri → ℕ
  | .Z => 4
  | .Y => 3
  | .X => 2

private def decode (w : List Tri) : List Bool :=
  w.flatMap decTri

private def decLen (w : List Tri) : ℕ :=
  (w.map decLenTri).sum

private def sigTri : Tri → List Tri
  | .Z => [.Z, .Y]
  | .Y => [.Z, .X]
  | .X => [.Z]

private def sig (w : List Tri) : List Tri :=
  w.flatMap sigTri

private theorem decode_nil : decode [] = [] := rfl

private theorem decode_append (u v : List Tri) :
    decode (u ++ v) = decode u ++ decode v := by
  simp [decode, List.flatMap_append]

private theorem sig_append (u v : List Tri) :
    sig (u ++ v) = sig u ++ sig v := by
  simp [sig, List.flatMap_append]

private theorem decLen_append (u v : List Tri) :
    decLen (u ++ v) = decLen u + decLen v := by
  simp [decLen, List.map_append, List.sum_append]

private theorem decode_length (w : List Tri) : (decode w).length = decLen w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [decode, decLen, decTri, decLenTri, List.flatMap_cons] at ih ⊢ <;> omega

private theorem decode_count_true (w : List Tri) : (decode w).count true = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [decode, decTri, List.flatMap_cons] at ih ⊢ <;> omega

private theorem decode_count_false_ge (w : List Tri) : w.length ≤ (decode w).count false := by
  induction w with
  | nil => simp [decode]
  | cons a w ih =>
    cases a <;> simp [decode, decTri, List.flatMap_cons] at ih ⊢ <;> omega

private theorem replace_false_decode (w : List Tri) (xs : List Bool) :
    replace (false :: (decode w ++ xs)) = decode (sig w) ++ replace (false :: xs) := by
  induction w with
  | nil => simp [decode, sig]
  | cons a w ih =>
    cases a
    · simp only [decode, sig, List.flatMap_cons, decTri, sigTri, List.cons_append, List.nil_append]
      change [false, false, true] ++ ([false, false, true, false] ++ replace (false :: (decode w ++ xs))) =
        [false, false, true, false, false, true, false] ++ (decode (sig w) ++ replace (false :: xs))
      rw [ih]
      simp
    · simp only [decode, sig, List.flatMap_cons, decTri, sigTri, List.cons_append, List.nil_append]
      change [false, false, true] ++ ([false, true, false] ++ replace (false :: (decode w ++ xs))) =
        [false, false, true, false, true, false] ++ (decode (sig w) ++ replace (false :: xs))
      rw [ih]
      simp
    · simp only [decode, sig, List.flatMap_cons, decTri, sigTri, List.cons_append, List.nil_append]
      change [false, false, true, false] ++ replace (false :: (decode w ++ xs)) =
        [false, false, true, false] ++ (decode (sig w) ++ replace (false :: xs))
      rw [ih]

private def T : ℕ → List Tri
  | 0 => [.Z]
  | k + 1 => sig (T k)

private theorem T_rec (k : ℕ) : T (k + 3) = T (k + 2) ++ T (k + 1) ++ T k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change sig (T (k + 3)) = sig (T (k + 2)) ++ sig (T (k + 1)) ++ sig (T k)
    rw [ih, sig_append, sig_append]

private theorem T_starts_Z (k : ℕ) : ∃ u, T k = .Z :: u := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    rcases ih with ⟨u, hu⟩
    refine ⟨.Y :: sig u, ?_⟩
    simp [T, hu, sig, sigTri]

private theorem T_length_pos (k : ℕ) : 1 ≤ (T k).length := by
  rcases T_starts_Z k with ⟨u, hu⟩
  rw [hu]
  simp

private def W : ℕ → List Tri
  | 0 => [.Z, .X]
  | m + 1 => W m ++ T m

private theorem W_prefix_succ (m : ℕ) : (W m).IsPrefix (W (m + 1)) :=
  ⟨T m, rfl⟩

private theorem W_prefix {m n : ℕ} (h : m ≤ n) : (W m).IsPrefix (W n) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp h
    subst hm
    exact List.prefix_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact List.prefix_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (W_prefix_succ n)

private theorem W_length_ge (m : ℕ) : m + 2 ≤ (W m).length := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hT := T_length_pos m
    simp only [W, List.length_append]
    omega

private theorem W_starts_Z_sig (m : ℕ) :
    ∃ u, W m = .Z :: u ∧ sig (.Y :: u) = W (m + 1) := by
  induction m with
  | zero => exact ⟨[.X], rfl, rfl⟩
  | succ m ih =>
    rcases ih with ⟨u, hu, hsig⟩
    refine ⟨u ++ T m, ?_, ?_⟩
    · simp [W, hu]
    · change sig (.Y :: u ++ T m) = W (m + 1) ++ T (m + 1)
      rw [sig_append, hsig]
      rfl

private theorem replace_decode_W (m : ℕ) (xs : List Bool) :
    replace (decode (W m) ++ xs) = decode (W (m + 1)) ++ replace (false :: xs) := by
  rcases W_starts_Z_sig m with ⟨u, hu, hsig⟩
  have hdec : decode (W m) = false :: decode (.Y :: u) := by
    rw [hu]
    simp [decode, decTri, List.flatMap_cons]
  rw [hdec, List.cons_append, replace_false_decode, hsig]

private theorem decode_W_isPrefix_stage (m : ℕ) :
    (decode (W m)).IsPrefix (stage (m + 2)) := by
  induction m with
  | zero => exact ⟨[], by decide⟩
  | succ m ih =>
    rcases ih with ⟨xs, hxs⟩
    rw [stage_succ (m + 2), ← hxs, replace_decode_W]
    exact ⟨replace (false :: xs), rfl⟩

private theorem stage_isPrefix_decode_W (k : ℕ) :
    (stage k).IsPrefix (decode (W (2 * k))) := by
  induction k with
  | zero => exact ⟨[true, false, true, false], by decide⟩
  | succ k ih =>
    rw [stage_succ k]
    have h1 := replace_isPrefix_replace _ _ ih
    have h2 : replace (decode (W (2 * k))) = decode (W (2 * k + 1)) ++ [false] := by
      have := replace_decode_W (2 * k) []
      simpa [replace] using this
    rw [h2] at h1
    have h3 : (decode (W (2 * k + 1)) ++ [false]).IsPrefix (decode (W (2 * (k + 1)))) := by
      have hW : W (2 * (k + 1)) = W (2 * k + 1) ++ T (2 * k + 1) := by
        have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [this, W]
      rcases T_starts_Z (2 * k + 1) with ⟨u, hu⟩
      rw [hW, decode_append, hu]
      exact ⟨[false, true, false] ++ decode u, by simp [decode, decTri, List.flatMap_cons]⟩
    exact h1.trans h3

/-! ### Part 3: `Occurs`, uniqueness, existence, and exact formula for `position true n` -/

private theorem list_split_count_exists :
    ∀ (s : List Bool) (bit : Bool) (n : ℕ), 0 < n → n ≤ s.count bit →
      ∃ u v : List Bool, s = u ++ bit :: v ∧ n = u.count bit + 1
  | [], _, _, hn, hle => by simp at hle; omega
  | a :: s, bit, n, hn, hle => by
    by_cases hab : a = bit
    · subst hab
      by_cases hn1 : n = 1
      · subst hn1
        exact ⟨[], s, rfl, by simp⟩
      · have hle' : n - 1 ≤ s.count a := by
          simp only [List.count_cons_self] at hle
          omega
        rcases list_split_count_exists s a (n - 1) (by omega) hle' with ⟨u, v, hs, hu⟩
        refine ⟨a :: u, v, ?_, ?_⟩
        · simp [hs]
        · simp only [List.count_cons_self]; omega
    · have hle' : n ≤ s.count bit := by
        have hne : (a == bit) = false := beq_false_of_ne hab
        simpa [List.count_cons, hne] using hle
      rcases list_split_count_exists s bit n hn hle' with ⟨u, v, hs, hu⟩
      refine ⟨a :: u, v, ?_, ?_⟩
      · simp [hs]
      · have hne : (a == bit) = false := beq_false_of_ne hab
        simpa [List.count_cons, hne] using hu

private theorem split_count_unique {s u₁ v₁ u₂ v₂ : List Bool} {bit : Bool}
    (h₁ : s = u₁ ++ bit :: v₁) (h₂ : s = u₂ ++ bit :: v₂)
    (hc : u₁.count bit = u₂.count bit) : u₁.length = u₂.length := by
  by_contra hne
  wlog hlt : u₁.length < u₂.length generalizing u₁ v₁ u₂ v₂
  · exact this h₂ h₁ hc.symm (Ne.symm hne) (by omega)
  have hEq : u₁ ++ bit :: v₁ = u₂ ++ bit :: v₂ := h₁.symm.trans h₂
  have htake : (u₁ ++ bit :: v₁).take u₂.length = (u₂ ++ bit :: v₂).take u₂.length :=
    congrArg (List.take u₂.length) hEq
  rw [List.take_left] at htake
  have hsub : (u₁ ++ bit :: v₁).take u₂.length = u₁ ++ bit :: v₁.take (u₂.length - u₁.length - 1) := by
    rw [List.take_append, List.take_of_length_le (by omega)]
    have hpos : u₂.length - u₁.length = (u₂.length - u₁.length - 1) + 1 := by omega
    conv_lhs => rw [hpos, List.take_succ_cons]
  rw [hsub] at htake
  have hcount := congrArg (List.count bit) htake
  simp only [List.count_append, List.count_cons_self] at hcount
  omega

private theorem occurs_unique {bit : Bool} {n p₁ p₂ : ℕ}
    (h₁ : Occurs bit n p₁) (h₂ : Occurs bit n p₂) : p₁ = p₂ := by
  rcases h₁ with ⟨k₁, u₁, v₁, hs₁, hn₁, hp₁⟩
  rcases h₂ with ⟨k₂, u₂, v₂, hs₂, hn₂, hp₂⟩
  rcases stage_isPrefix (le_max_left k₁ k₂) with ⟨r₁, hr₁⟩
  rcases stage_isPrefix (le_max_right k₁ k₂) with ⟨r₂, hr₂⟩
  have heq₁ : stage (max k₁ k₂) = u₁ ++ bit :: (v₁ ++ r₁) := by
    rw [← hr₁, hs₁]; simp [List.append_assoc]
  have heq₂ : stage (max k₁ k₂) = u₂ ++ bit :: (v₂ ++ r₂) := by
    rw [← hr₂, hs₂]; simp [List.append_assoc]
  have hlen := split_count_unique heq₁ heq₂ (by omega)
  omega

private theorem occurs_exists (bit : Bool) (n : ℕ) (hn : 0 < n) :
    ∃ p, Occurs bit n p := by
  rcases decode_W_isPrefix_stage n with ⟨r, hr⟩
  have hcnt : n ≤ (stage (n + 2)).count bit := by
    rw [← hr, List.count_append]
    have hW : n ≤ (W n).length := by
      have := W_length_ge n; omega
    cases bit
    · have := decode_count_false_ge (W n); omega
    · have := decode_count_true (W n); omega
  rcases list_split_count_exists (stage (n + 2)) bit n hn hcnt with ⟨u, v, hs, hu⟩
  exact ⟨u.length + 1, n + 2, u, v, hs, hu, rfl⟩

private theorem occurs_existsUnique (bit : Bool) (n : ℕ) (hn : 0 < n) :
    ∃! p, Occurs bit n p := by
  rcases occurs_exists bit n hn with ⟨p, hp⟩
  exact ⟨p, hp, fun q hq => occurs_unique hq hp⟩

private theorem position_eq_of_occurs {bit : Bool} {n p : ℕ} (hp : Occurs bit n p) :
    position bit n = p := by
  unfold position
  have hset : {q | Occurs bit n q} = {p} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hq => occurs_unique hq hp, fun hq => hq ▸ hp⟩
  rw [hset, csInf_singleton]

private theorem position_occurs {bit : Bool} {n : ℕ} (hn : 0 < n) :
    Occurs bit n (position bit n) := by
  rcases occurs_exists bit n hn with ⟨p, hp⟩
  rw [position_eq_of_occurs hp]
  exact hp

private def initTri : Tri → List Bool
  | .Z => [false, false]
  | .Y => [false]
  | .X => []

private theorem decTri_eq_init (t : Tri) :
    decTri t = initTri t ++ [true, false] := by
  cases t <;> rfl

private theorem initTri_count_true (t : Tri) : (initTri t).count true = 0 := by
  cases t <;> rfl

private theorem position_true_eq_decLen {m n : ℕ} (hn : 0 < n) (hle : n ≤ (W m).length) :
    position true n = decLen ((W m).take n) - 1 := by
  set w := (W m).take n with hw_def
  have hw_len : w.length = n := by simp [hw_def, hle]
  have hw_ne : w ≠ [] := by intro h; simp [h] at hw_len; omega
  have hlast := List.dropLast_append_getLast hw_ne
  set w' := w.dropLast
  set t := w.getLast hw_ne
  have hw'_len : w'.length = n - 1 := by simp [w', hw_len]
  have hw_pref : w.IsPrefix (W m) := List.take_prefix n (W m)
  rcases hw_pref with ⟨rest, hrest⟩
  rcases decode_W_isPrefix_stage m with ⟨r, hr⟩
  have hstage : stage (m + 2) =
      (decode w' ++ initTri t) ++ true :: ([false] ++ decode rest ++ r) := by
    rw [← hr, ← hrest, decode_append, ← hlast, decode_append]
    simp only [decode, List.flatMap_cons, List.flatMap_nil, List.append_nil, decTri_eq_init]
    simp [List.append_assoc]
  have hocc : Occurs true n ((decode w' ++ initTri t).length + 1) := by
    refine ⟨m + 2, decode w' ++ initTri t, [false] ++ decode rest ++ r, hstage, ?_, rfl⟩
    rw [List.count_append, decode_count_true, initTri_count_true, hw'_len]
    omega
  rw [position_eq_of_occurs hocc]
  have hlen : (decode w).length = (decode w' ++ initTri t).length + 2 := by
    rw [← hlast, decode_append]
    simp only [decode, List.flatMap_cons, List.flatMap_nil, List.append_nil, decTri_eq_init,
      List.length_append, List.length_cons, List.length_nil]
    omega
  rw [← decode_length w, hlen]
  omega

/-! ### Part 4: The Tribonacci constant `l` and exact Lyapunov decay -/

private theorem exists_tribonacci_const :
    ∃ l : ℝ, (183928 : ℝ) / 100000 < l ∧ l < (183929 : ℝ) / 100000 ∧ l ^ 3 = l ^ 2 + l + 1 := by
  let g : ℝ → ℝ := fun x => x ^ 3 - x ^ 2 - x - 1
  have hcont : ContinuousOn g (Set.Icc ((183928 : ℝ) / 100000) ((183929 : ℝ) / 100000)) := by
    fun_prop
  have ha : g ((183928 : ℝ) / 100000) < 0 := by
    dsimp [g]; norm_num
  have hb : 0 < g ((183929 : ℝ) / 100000) := by
    dsimp [g]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (g ((183928 : ℝ) / 100000)) (g ((183929 : ℝ) / 100000)) :=
    ⟨le_of_lt ha, le_of_lt hb⟩
  have hab : (183928 : ℝ) / 100000 ≤ (183929 : ℝ) / 100000 := by norm_num
  rcases intermediate_value_Icc hab hcont hmem with ⟨l, hl_mem, hl_zero⟩
  have hl_ne_a : l ≠ (183928 : ℝ) / 100000 := by
    intro h; rw [h] at hl_zero; linarith
  have hl_ne_b : l ≠ (183929 : ℝ) / 100000 := by
    intro h; rw [h] at hl_zero; linarith
  refine ⟨l, lt_of_le_of_ne hl_mem.1 (Ne.symm hl_ne_a),
    lt_of_le_of_ne hl_mem.2 hl_ne_b, ?_⟩
  dsimp [g] at hl_zero
  linarith

section Analytic

variable (l : ℝ)
variable (hl_lo : (183928 : ℝ) / 100000 < l)
variable (hl_hi : l < (183929 : ℝ) / 100000)
variable (hl_eq : l ^ 3 = l ^ 2 + l + 1)

private def fTri (l : ℝ) : Tri → ℝ
  | .Z => 4 - l ^ 2
  | .Y => 3 - l ^ 2
  | .X => 2 - l ^ 2

private def f (l : ℝ) (w : List Tri) : ℝ :=
  (w.map (fTri l)).sum

private theorem f_nil (l : ℝ) : f l [] = 0 := rfl

private theorem f_append (l : ℝ) (u v : List Tri) :
    f l (u ++ v) = f l u + f l v := by
  simp [f, List.map_append, List.sum_append]

private theorem decLen_sub_eq_f (l : ℝ) (w : List Tri) :
    (decLen w : ℝ) - l ^ 2 * (w.length : ℝ) = f l w := by
  induction w with
  | nil => simp [decLen, f]
  | cons a w ih =>
    cases a <;>
      simp only [decLen, f, List.map_cons, List.sum_cons, List.length_cons,
        decLenTri, fTri, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at ih ⊢ <;>
      linarith

private def d (l : ℝ) (k : ℕ) : ℝ := f l (T k)

private theorem d_zero (l : ℝ) : d l 0 = 4 - l ^ 2 := by
  simp [d, T, f, fTri]

private theorem d_one (l : ℝ) : d l 1 = 7 - 2 * l ^ 2 := by
  simp [d, T, sig, sigTri, f, fTri]; ring

private theorem d_two (l : ℝ) : d l 2 = 13 - 4 * l ^ 2 := by
  simp [d, T, sig, sigTri, f, fTri]; ring

private theorem d_rec (l : ℝ) (k : ℕ) :
    d l (k + 3) = d l (k + 2) + d l (k + 1) + d l k := by
  simp only [d, T_rec, f_append]

private theorem d_rec2 (l : ℝ) (hl_pos : 0 < l) (hl_eq : l ^ 3 = l ^ 2 + l + 1) (k : ℕ) :
    d l (k + 2) + (l - 1) * d l (k + 1) + (1 / l) * d l k = 0 := by
  induction k with
  | zero =>
    rw [d_two, d_one, d_zero]
    have hne : l ≠ 0 := ne_of_gt hl_pos
    field_simp [hne]
    nlinarith [hl_eq]
  | succ k ih =>
    rw [d_rec]
    have hne : l ≠ 0 := ne_of_gt hl_pos
    have hfac : d l (k + 2) + d l (k + 1) + d l k + (l - 1) * d l (k + 2) + (1 / l) * d l (k + 1) =
        l * (d l (k + 2) + (l - 1) * d l (k + 1) + (1 / l) * d l k) := by
      have hcoeff : 1 + 1 / l = l * (l - 1) := by
        field_simp [hne]
        nlinarith [hl_eq]
      calc d l (k + 2) + d l (k + 1) + d l k + (l - 1) * d l (k + 2) + (1 / l) * d l (k + 1)
          = l * d l (k + 2) + (1 + 1 / l) * d l (k + 1) + d l k := by ring
        _ = l * d l (k + 2) + (l * (l - 1)) * d l (k + 1) + l * ((1 / l) * d l k) := by
            rw [hcoeff]; field_simp [hne]
        _ = l * (d l (k + 2) + (l - 1) * d l (k + 1) + (1 / l) * d l k) := by ring
    rw [hfac, ih, mul_zero]

private noncomputable def E (l : ℝ) (k : ℕ) : ℝ :=
  (d l (k + 1)) ^ 2 + (l - 1) * d l (k + 1) * d l k + (1 / l) * (d l k) ^ 2

private theorem E_succ (l : ℝ) (hl_pos : 0 < l) (hl_eq : l ^ 3 = l ^ 2 + l + 1) (k : ℕ) :
    E l (k + 1) = (1 / l) * E l k := by
  have hrec := d_rec2 l hl_pos hl_eq k
  have hd2 : d l (k + 2) = -(l - 1) * d l (k + 1) - (1 / l) * d l k := by linarith
  unfold E
  rw [hd2]
  ring

private theorem E_eq (l : ℝ) (hl_pos : 0 < l) (hl_eq : l ^ 3 = l ^ 2 + l + 1) (k : ℕ) :
    E l k = (1 / l) ^ k * E l 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [E_succ l hl_pos hl_eq k, ih, pow_succ]
    ring

private theorem abs_d_le (l : ℝ) (hl_lo : (183928 : ℝ) / 100000 < l)
    (hl_hi : l < (183929 : ℝ) / 100000) (hl_eq : l ^ 3 = l ^ 2 + l + 1) (k : ℕ) :
    |d l k| ≤ (11 / 10 : ℝ) * (3 / 4 : ℝ) ^ k := by
  have hl_pos : 0 < l := by linarith
  have hinv_le : 1 / l ≤ 9 / 16 := by
    rw [div_le_div_iff₀ hl_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  have hinv_ge : (543 / 1000 : ℝ) ≤ 1 / l := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1000) hl_pos]
    linarith
  have hE0_le : E l 0 ≤ 39 / 100 := by
    unfold E
    rw [d_one, d_zero]
    have hinv_le' : 1 / l ≤ 544 / 1000 := by
      rw [div_le_div_iff₀ hl_pos (by norm_num : (0 : ℝ) < 1000)]
      linarith
    have hd0_sq : (4 - l ^ 2) ^ 2 ≤ 4 / 10 := by nlinarith
    have h1 : (7 - 2 * l ^ 2) ^ 2 + (l - 1) * (7 - 2 * l ^ 2) * (4 - l ^ 2) ≤ 176 / 1000 := by
      have hm_lo : (33826 / 10000 : ℝ) < l ^ 2 := by nlinarith
      have hm_hi : l ^ 2 < (33831 / 10000 : ℝ) := by nlinarith
      nlinarith
    nlinarith
  have hdisc : (36 / 100 : ℝ) * (d l k) ^ 2 ≤ E l k := by
    unfold E
    have hcomp : (d l (k + 1) + (l - 1) / 2 * d l k) ^ 2 ≥ 0 := sq_nonneg _
    have hcoef : (36 / 100 : ℝ) ≤ 1 / l - (l - 1) ^ 2 / 4 := by
      nlinarith
    nlinarith [sq_nonneg (d l k)]
  have hE_le : E l k ≤ ((9 / 16 : ℝ) ^ k) * (39 / 100) := by
    rw [E_eq l hl_pos hl_eq k]
    have hpow : (1 / l) ^ k ≤ (9 / 16 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hinv_le k
    have hE0_nonneg : 0 ≤ E l 0 := by
      have := hdisc
      have h0 : (36 / 100 : ℝ) * (d l 0) ^ 2 ≤ E l 0 := by
        unfold E
        have hcomp : (d l 1 + (l - 1) / 2 * d l 0) ^ 2 ≥ 0 := sq_nonneg _
        have hcoef : (36 / 100 : ℝ) ≤ 1 / l - (l - 1) ^ 2 / 4 := by nlinarith
        nlinarith [sq_nonneg (d l 0)]
      nlinarith [sq_nonneg (d l 0)]
    exact mul_le_mul hpow hE0_le hE0_nonneg (by positivity)
  have hsq : (d l k) ^ 2 ≤ ((11 / 10 : ℝ) * (3 / 4 : ℝ) ^ k) ^ 2 := by
    have hpow9 : ((3 / 4 : ℝ) ^ k) ^ 2 = (9 / 16 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [mul_pow, hpow9]
    nlinarith
  have hrhs_nonneg : 0 ≤ (11 / 10 : ℝ) * (3 / 4 : ℝ) ^ k := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (d l k - (11 / 10 : ℝ) * (3 / 4 : ℝ) ^ k),
    sq_nonneg (d l k + (11 / 10 : ℝ) * (3 / 4 : ℝ) ^ k)]

private theorem sum_geom_tail (K N : ℕ) :
    ∑ j ∈ (Finset.range N).filter (fun j => K ≤ j), (11 / 10 : ℝ) * (3 / 4 : ℝ) ^ j ≤
      (22 / 5 : ℝ) * (3 / 4 : ℝ) ^ K := by
  by_cases hKN : N ≤ K
  · have hemp : (Finset.range N).filter (fun j => K ≤ j) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    positivity
  · have hsub : (Finset.range N).filter (fun j => K ≤ j) =
        (Finset.range (N - K)).image (fun i => K + i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hjN, hKj⟩
        exact ⟨j - K, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [hsub, Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
    have hpull : ∀ i, (11 / 10 : ℝ) * (3 / 4 : ℝ) ^ (K + i) =
        ((11 / 10 : ℝ) * (3 / 4 : ℝ) ^ K) * (3 / 4 : ℝ) ^ i := by
      intro i; rw [pow_add]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    have hgeom : ∑ i ∈ Finset.range (N - K), (3 / 4 : ℝ) ^ i ≤ 4 := by
      rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
      have hpos : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (N - K) := by positivity
      have hdiv : ((3 / 4 : ℝ) ^ (N - K) - 1) / (3 / 4 - 1) = 4 - 4 * (3 / 4 : ℝ) ^ (N - K) := by
        ring
      linarith
    have hcoeff : 0 ≤ (11 / 10 : ℝ) * (3 / 4 : ℝ) ^ K := by positivity
    calc ((11 / 10 : ℝ) * (3 / 4 : ℝ) ^ K) * ∑ i ∈ Finset.range (N - K), (3 / 4 : ℝ) ^ i
        ≤ ((11 / 10 : ℝ) * (3 / 4 : ℝ) ^ K) * 4 := mul_le_mul_of_nonneg_left hgeom hcoeff
      _ = (22 / 5 : ℝ) * (3 / 4 : ℝ) ^ K := by ring

private theorem finset_sum_abs_d_tail (l : ℝ) (hl_lo : (183928 : ℝ) / 100000 < l)
    (hl_hi : l < (183929 : ℝ) / 100000) (hl_eq : l ^ 3 = l ^ 2 + l + 1)
    {S : Finset ℕ} {K N : ℕ} (hSN : S ⊆ Finset.range N) :
    ∑ j ∈ S.filter (fun j => K ≤ j), |d l j| ≤ (22 / 5 : ℝ) * (3 / 4 : ℝ) ^ K := by
  calc ∑ j ∈ S.filter (fun j => K ≤ j), |d l j|
      ≤ ∑ j ∈ S.filter (fun j => K ≤ j), (11 / 10 : ℝ) * (3 / 4 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j _
        exact abs_d_le l hl_lo hl_hi hl_eq j
    _ ≤ ∑ j ∈ (Finset.range N).filter (fun j => K ≤ j), (11 / 10 : ℝ) * (3 / 4 : ℝ) ^ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset_filter _ hSN
        · intro j _ _; positivity
    _ ≤ (22 / 5 : ℝ) * (3 / 4 : ℝ) ^ K := sum_geom_tail K N

/-! ### Part 5: Prefix decomposition of `T M` and `W` -/

private theorem prefix_append_cases {α : Type*} {u a b : List α} (h : u.IsPrefix (a ++ b)) :
    u.IsPrefix a ∨ ∃ v, u = a ++ v ∧ v.IsPrefix b := by
  by_cases hle : u.length ≤ a.length
  · left
    rcases h with ⟨t, ht⟩
    have h1 := congrArg (List.take a.length) ht
    rw [List.take_left] at h1
    have h2 : (u ++ t).take a.length = u ++ t.take (a.length - u.length) := by
      rw [List.take_append, List.take_of_length_le hle]
    rw [h2] at h1
    exact ⟨t.take (a.length - u.length), h1⟩
  · right
    rcases h with ⟨t, ht⟩
    have htake_u : u.take a.length = a := by
      have hEq := congrArg (List.take a.length) ht
      rw [List.take_left, List.take_append] at hEq
      have h0 : a.length - u.length = 0 := by omega
      simpa [h0] using hEq
    refine ⟨u.drop a.length, ?_, ?_⟩
    · conv_lhs => rw [← List.take_append_drop a.length u, htake_u]
    · have hdrop := congrArg (List.drop a.length) ht
      rw [List.drop_left] at hdrop
      have hdu : (u ++ t).drop a.length = u.drop a.length ++ t := by
        rw [List.drop_append]
        have h0 : a.length - u.length = 0 := by omega
        simp [h0]
      rw [hdu] at hdrop
      exact ⟨t, hdrop⟩

private theorem prefix_T_sum (l : ℝ) :
    ∀ M : ℕ, ∀ u : List Tri, u.IsPrefix (T M) →
      ∃ S : Finset ℕ, S ⊆ Finset.range (M + 1) ∧ f l u = ∑ j ∈ S, d l j := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro u hu
    match M with
    | 0 =>
      have hT : T 0 = [.Z] := rfl
      rw [hT] at hu
      rcases hu with ⟨t, ht⟩
      cases u with
      | nil => exact ⟨∅, by simp, by simp [f]⟩
      | cons a u' =>
        cases u' with
        | nil =>
          simp at ht
          rcases ht with ⟨rfl, _⟩
          exact ⟨{0}, by simp, by simp [d, T, f]⟩
        | cons b u'' => simp at ht
    | 1 =>
      have hT : T 1 = [.Z, .Y] := rfl
      rw [hT] at hu
      rcases hu with ⟨t, ht⟩
      cases u with
      | nil => exact ⟨∅, by simp, by simp [f]⟩
      | cons a u' =>
        cases u' with
        | nil =>
          simp at ht
          rcases ht with ⟨rfl, _⟩
          exact ⟨{0}, by simp, by simp [d, T, f]⟩
        | cons b u'' =>
          cases u'' with
          | nil =>
            simp at ht
            rcases ht with ⟨rfl, rfl, _⟩
            exact ⟨{1}, by simp, by simp [d, T, sig, sigTri, f]⟩
          | cons c u''' => simp at ht
    | 2 =>
      have hT : T 2 = [.Z, .Y, .Z, .X] := rfl
      rw [hT] at hu
      rcases hu with ⟨t, ht⟩
      cases u with
      | nil => exact ⟨∅, by simp, by simp [f]⟩
      | cons a u1 =>
        cases u1 with
        | nil =>
          simp at ht; rcases ht with ⟨rfl, _⟩
          exact ⟨{0}, by simp, by simp [d, T, f]⟩
        | cons b u2 =>
          cases u2 with
          | nil =>
            simp at ht; rcases ht with ⟨rfl, rfl, _⟩
            exact ⟨{1}, by simp, by simp [d, T, sig, sigTri, f]⟩
          | cons c u3 =>
            cases u3 with
            | nil =>
              simp at ht; rcases ht with ⟨rfl, rfl, rfl, _⟩
              refine ⟨{0, 1}, by decide, ?_⟩
              simp [d, T, sig, sigTri, f, fTri]
              ring
            | cons e u4 =>
              cases u4 with
              | nil =>
                simp at ht; rcases ht with ⟨rfl, rfl, rfl, rfl, _⟩
                exact ⟨{2}, by simp, by simp [d, T, sig, sigTri, f]⟩
              | cons g u5 => simp at ht
    | m + 3 =>
      rw [T_rec m] at hu
      rcases prefix_append_cases (a := T (m + 2)) (b := T (m + 1) ++ T m) (by simpa [List.append_assoc] using hu) with
        h1 | ⟨v, rfl, hv⟩
      · rcases ih (m + 2) (by omega) u h1 with ⟨S, hS, hf⟩
        exact ⟨S, hS.trans (Finset.range_mono (by omega)), hf⟩
      · rcases prefix_append_cases hv with h2 | ⟨w, rfl, hw⟩
        · rcases ih (m + 1) (by omega) v h2 with ⟨S, hS, hf⟩
          have hmem : m + 2 ∉ S := by
            intro hm; have := Finset.mem_range.mp (hS hm); omega
          refine ⟨insert (m + 2) S, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxS
            · simp
            · exact Finset.range_mono (by omega) (hS hxS)
          · rw [f_append, Finset.sum_insert hmem, ← hf]; rfl
        · rcases ih m (by omega) w hw with ⟨S, hS, hf⟩
          have hm1 : m + 1 ∉ S := by
            intro hm; have := Finset.mem_range.mp (hS hm); omega
          have hm2 : m + 2 ∉ insert (m + 1) S := by
            intro hm
            rcases Finset.mem_insert.mp hm with h | h
            · omega
            · have := Finset.mem_range.mp (hS h); omega
          refine ⟨insert (m + 2) (insert (m + 1) S), ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · simp
            · rcases Finset.mem_insert.mp hx1 with rfl | hxS
              · simp
              · exact Finset.range_mono (by omega) (hS hxS)
          · rw [f_append, f_append, Finset.sum_insert hm2, Finset.sum_insert hm1, ← hf]
            change d l (m + 2) + (d l (m + 1) + f l w) = d l (m + 2) + (d l (m + 1) + f l w)
            rfl

private theorem f_W (l : ℝ) (M : ℕ) :
    f l (W M) = (6 - 2 * l ^ 2) + ∑ j ∈ Finset.range M, d l j := by
  induction M with
  | zero =>
    simp [W, f, fTri]
    ring
  | succ M ih =>
    rw [W, f_append, ih, Finset.sum_range_succ]
    change (6 - 2 * l ^ 2) + (∑ j ∈ Finset.range M, d l j) + d l M =
      (6 - 2 * l ^ 2) + ((∑ j ∈ Finset.range M, d l j) + d l M)
    ring

private theorem exists_W_bracket {n : ℕ} (hn : 2 ≤ n) :
    ∃ M : ℕ, (W M).length ≤ n ∧ n ≤ (W (M + 1)).length := by
  by_cases hn2 : n = 2
  · subst hn2
    exact ⟨0, by decide, by decide⟩
  · have hex : ∃ k, n ≤ (W k).length := ⟨n, by have := W_length_ge n; omega⟩
    set k := Nat.find hex
    have hk_ge : n ≤ (W k).length := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_ge
      have : (W 0).length = 2 := rfl
      omega
    refine ⟨k - 1, ?_, ?_⟩
    · have hlt := Nat.find_min hex (m := k - 1) (by omega)
      omega
    · have : k - 1 + 1 = k := by omega
      rw [this]
      exact hk_ge

private theorem position_true_sub_eq {n M : ℕ} (hn : 0 < n) (hlo : (W M).length ≤ n)
    (hhi : n ≤ (W (M + 1)).length) (l : ℝ) :
    ∃ S : Finset ℕ, S ⊆ Finset.range (M + 1) ∧
      (position true n : ℝ) - l ^ 2 * (n : ℝ) =
        (5 - 2 * l ^ 2) + (∑ j ∈ Finset.range M, d l j) + (∑ j ∈ S, d l j) := by
  have hpos := position_true_eq_decLen hn hhi
  have hdec_pos : 1 ≤ decLen ((W (M + 1)).take n) := by
    rw [← decode_length]
    have hcnt := decode_count_true ((W (M + 1)).take n)
    have hlen : ((W (M + 1)).take n).length = n := by simp [hhi]
    have hle_cnt : (decode ((W (M + 1)).take n)).count true ≤ (decode ((W (M + 1)).take n)).length :=
      List.count_le_length
    omega
  have hcast : (position true n : ℝ) = (decLen ((W (M + 1)).take n) : ℝ) - 1 := by
    rw [hpos, Nat.cast_sub hdec_pos, Nat.cast_one]
  have htake : (W (M + 1)).take n = W M ++ (T M).take (n - (W M).length) := by
    rw [W, List.take_append]
    have h1 : (W M).take n = W M := List.take_of_length_le hlo
    rw [h1]
  rcases prefix_T_sum l M ((T M).take (n - (W M).length)) (List.take_prefix _ _) with ⟨S, hS, hfS⟩
  refine ⟨S, hS, ?_⟩
  have hlen : ((W (M + 1)).take n).length = n := by simp [hhi]
  calc (position true n : ℝ) - l ^ 2 * (n : ℝ)
      = ((decLen ((W (M + 1)).take n) : ℝ) - l ^ 2 * (((W (M + 1)).take n).length : ℝ)) - 1 := by
        rw [hcast, hlen]; ring
    _ = f l ((W (M + 1)).take n) - 1 := by rw [decLen_sub_eq_f]
    _ = f l (W M) + f l ((T M).take (n - (W M).length)) - 1 := by rw [htake, f_append]
    _ = (5 - 2 * l ^ 2) + (∑ j ∈ Finset.range M, d l j) + (∑ j ∈ S, d l j) := by
        rw [f_W, hfS]; ring

private theorem position_true_discrepancy_abs (l : ℝ) (hl_lo : (183928 : ℝ) / 100000 < l)
    (hl_hi : l < (183929 : ℝ) / 100000) (hl_eq : l ^ 3 = l ^ 2 + l + 1)
    {n : ℕ} (hn : 0 < n) :
    |(position true n : ℝ) - l ^ 2 * (n : ℝ)| ≤ 11 := by
  by_cases hn1 : n = 1
  · subst hn1
    have hp1 : position true 1 = 3 := by
      have := position_true_eq_decLen (m := 0) (n := 1) (by decide) (by decide)
      simpa [W, decLen, decLenTri] using this
    rw [hp1]
    simp only [Nat.cast_ofNat, Nat.cast_one, mul_one, abs_le]
    constructor <;> nlinarith
  · rcases exists_W_bracket (by omega : 2 ≤ n) with ⟨M, hlo, hhi⟩
    rcases position_true_sub_eq hn hlo hhi l with ⟨S, hS, heq⟩
    rw [heq]
    have h1 : |5 - 2 * l ^ 2| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have h2 : |∑ j ∈ Finset.range M, d l j| ≤ 22 / 5 := by
      calc |∑ j ∈ Finset.range M, d l j|
          ≤ ∑ j ∈ Finset.range M, |d l j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ (Finset.range M).filter (fun j => 0 ≤ j), |d l j| := by simp
        _ ≤ (22 / 5 : ℝ) * (3 / 4 : ℝ) ^ 0 :=
            finset_sum_abs_d_tail l hl_lo hl_hi hl_eq (Finset.Subset.refl _)
        _ = 22 / 5 := by norm_num
    have h3 : |∑ j ∈ S, d l j| ≤ 22 / 5 := by
      calc |∑ j ∈ S, d l j|
          ≤ ∑ j ∈ S, |d l j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ S.filter (fun j => 0 ≤ j), |d l j| := by simp
        _ ≤ (22 / 5 : ℝ) * (3 / 4 : ℝ) ^ 0 :=
            finset_sum_abs_d_tail l hl_lo hl_hi hl_eq hS
        _ = 22 / 5 := by norm_num
    calc |(5 - 2 * l ^ 2) + (∑ j ∈ Finset.range M, d l j) + (∑ j ∈ S, d l j)|
        ≤ |(5 - 2 * l ^ 2) + (∑ j ∈ Finset.range M, d l j)| + |∑ j ∈ S, d l j| := abs_add_le _ _
      _ ≤ |5 - 2 * l ^ 2| + |∑ j ∈ Finset.range M, d l j| + |∑ j ∈ S, d l j| := by
          linarith [abs_add_le (5 - 2 * l ^ 2) (∑ j ∈ Finset.range M, d l j)]
      _ ≤ 2 + 22 / 5 + 22 / 5 := by linarith
      _ ≤ 11 := by norm_num

private theorem d_explicit_values (l : ℝ) :
    d l 0 = 4 - l ^ 2 ∧
    d l 1 = 7 - 2 * l ^ 2 ∧
    d l 2 = 13 - 4 * l ^ 2 ∧
    d l 3 = 24 - 7 * l ^ 2 ∧
    d l 4 = 44 - 13 * l ^ 2 ∧
    d l 5 = 81 - 24 * l ^ 2 ∧
    d l 6 = 149 - 44 * l ^ 2 ∧
    d l 7 = 274 - 81 * l ^ 2 ∧
    d l 8 = 504 - 149 * l ^ 2 := by
  have h0 := d_zero l
  have h1 := d_one l
  have h2 := d_two l
  have h3 : d l 3 = d l 2 + d l 1 + d l 0 := d_rec l 0
  have h4 : d l 4 = d l 3 + d l 2 + d l 1 := d_rec l 1
  have h5 : d l 5 = d l 4 + d l 3 + d l 2 := d_rec l 2
  have h6 : d l 6 = d l 5 + d l 4 + d l 3 := d_rec l 3
  have h7 : d l 7 = d l 6 + d l 5 + d l 4 := d_rec l 4
  have h8 : d l 8 = d l 7 + d l 6 + d l 5 := d_rec l 5
  refine ⟨h0, h1, h2, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem T_lengths_small :
    (T 0).length = 1 ∧ (T 1).length = 2 ∧ (T 2).length = 4 ∧
    (T 3).length = 7 ∧ (T 4).length = 13 ∧ (T 5).length = 24 ∧
    (T 6).length = 44 ∧ (T 7).length = 81 ∧ (T 8).length = 149 ∧
    (T 9).length = 274 := by
  have h0 : (T 0).length = 1 := rfl
  have h1 : (T 1).length = 2 := rfl
  have h2 : (T 2).length = 4 := rfl
  have hrec : ∀ k, (T (k + 3)).length = (T (k + 2)).length + (T (k + 1)).length + (T k).length := by
    intro k; rw [T_rec]; simp only [List.length_append]
  have h3 := hrec 0; have h4 := hrec 1; have h5 := hrec 2
  have h6 := hrec 3; have h7 := hrec 4; have h8 := hrec 5; have h9 := hrec 6
  simp only [Nat.reduceAdd] at h3 h4 h5 h6 h7 h8 h9
  omega

private theorem T_decLens_small :
    decLen (T 0) = 4 ∧ decLen (T 1) = 7 ∧ decLen (T 2) = 13 ∧
    decLen (T 3) = 24 ∧ decLen (T 4) = 44 ∧ decLen (T 5) = 81 ∧
    decLen (T 6) = 149 ∧ decLen (T 7) = 274 ∧ decLen (T 8) = 504 ∧
    decLen (T 9) = 927 := by
  have h0 : decLen (T 0) = 4 := rfl
  have h1 : decLen (T 1) = 7 := rfl
  have h2 : decLen (T 2) = 13 := rfl
  have hrec : ∀ k, decLen (T (k + 3)) = decLen (T (k + 2)) + decLen (T (k + 1)) + decLen (T k) := by
    intro k; rw [T_rec, decLen_append, decLen_append]
  have h3 := hrec 0; have h4 := hrec 1; have h5 := hrec 2
  have h6 := hrec 3; have h7 := hrec 4; have h8 := hrec 5; have h9 := hrec 6
  simp only [Nat.reduceAdd] at h3 h4 h5 h6 h7 h8 h9
  omega

private theorem W_lengths_small :
    (W 6).length = 53 ∧ (W 9).length = 327 ∧ (W 10).length = 601 := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := T_lengths_small
  have hW : ∀ m, (W (m + 1)).length = (W m).length + (T m).length := by
    intro m; simp [W, List.length_append]
  have w0 : (W 0).length = 2 := rfl
  have w1 := hW 0; have w2 := hW 1; have w3 := hW 2; have w4 := hW 3
  have w5 := hW 4; have w6 := hW 5; have w7 := hW 6; have w8 := hW 7
  have w9 := hW 8; have w10 := hW 9
  simp only [Nat.reduceAdd] at w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
  omega

private theorem W_decLens_small :
    decLen (W 6) = 179 := by
  have ⟨t0, t1, t2, t3, t4, t5, _, _, _, _⟩ := T_decLens_small
  have hW : ∀ m, decLen (W (m + 1)) = decLen (W m) + decLen (T m) := by
    intro m; simp [W, decLen_append]
  have w0 : decLen (W 0) = 6 := rfl
  have w1 := hW 0; have w2 := hW 1; have w3 := hW 2; have w4 := hW 3
  have w5 := hW 4; have w6 := hW 5
  simp only [Nat.reduceAdd] at w1 w2 w3 w4 w5 w6
  omega

private theorem position_true_upper_large (l : ℝ) (hl_lo : (183928 : ℝ) / 100000 < l)
    (hl_hi : l < (183929 : ℝ) / 100000) (hl_eq : l ^ 3 = l ^ 2 + l + 1)
    {n : ℕ} (hn : 510 ≤ n) :
    (position true n : ℝ) - l ^ 2 * (n : ℝ) ≤ 4 / 5 := by
  rcases exists_W_bracket (by omega : 2 ≤ n) with ⟨M, hlo, hhi⟩
  have hM9 : 9 ≤ M := by
    by_contra hlt
    have hle : M + 1 ≤ 9 := by omega
    have hpref := W_prefix hle
    have hlen : (W (M + 1)).length ≤ (W 9).length := hpref.length_le
    have hW9 : (W 9).length = 327 := W_lengths_small.2.1
    omega
  rcases position_true_sub_eq (by omega) hlo hhi l with ⟨S, hS, heq⟩
  rw [heq]
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := d_explicit_values l
  have hm_lo : (338295 / 100000 : ℝ) < l ^ 2 := by nlinarith
  have hm_hi : l ^ 2 < (338299 / 100000 : ℝ) := by nlinarith
  -- Split ∑_{j < M} d j into j < 9 and j ≥ 9
  have hsplitM : ∑ j ∈ Finset.range M, d l j =
      (∑ j ∈ Finset.range 9, d l j) + ∑ j ∈ (Finset.range M).filter (fun j => 9 ≤ j), d l j := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun j => 9 ≤ j)]
    have hlt9 : (Finset.range M).filter (fun j => ¬ 9 ≤ j) = Finset.range 9 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hlt9, add_comm]
  have hsum9 : ∑ j ∈ Finset.range 9, d l j = 1100 - 325 * l ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    linarith
  have htailM : ∑ j ∈ (Finset.range M).filter (fun j => 9 ≤ j), d l j ≤ (22 / 5 : ℝ) * (3 / 4 : ℝ) ^ 9 := by
    calc ∑ j ∈ (Finset.range M).filter (fun j => 9 ≤ j), d l j
        ≤ ∑ j ∈ (Finset.range M).filter (fun j => 9 ≤ j), |d l j| :=
          Finset.sum_le_sum (fun j _ => le_abs_self _)
      _ ≤ (22 / 5 : ℝ) * (3 / 4 : ℝ) ^ 9 :=
          finset_sum_abs_d_tail l hl_lo hl_hi hl_eq (Finset.Subset.refl _)
  -- Split ∑_{j ∈ S} d j into j < 9 and j ≥ 9
  have hsplitS : ∑ j ∈ S, d l j =
      (∑ j ∈ S.filter (fun j => ¬ 9 ≤ j), d l j) + ∑ j ∈ S.filter (fun j => 9 ≤ j), d l j := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun j => 9 ≤ j), add_comm]
  have htailS : ∑ j ∈ S.filter (fun j => 9 ≤ j), d l j ≤ (22 / 5 : ℝ) * (3 / 4 : ℝ) ^ 9 := by
    calc ∑ j ∈ S.filter (fun j => 9 ≤ j), d l j
        ≤ ∑ j ∈ S.filter (fun j => 9 ≤ j), |d l j| :=
          Finset.sum_le_sum (fun j _ => le_abs_self _)
      _ ≤ (22 / 5 : ℝ) * (3 / 4 : ℝ) ^ 9 :=
          finset_sum_abs_d_tail l hl_lo hl_hi hl_eq hS
  have hheadS : ∑ j ∈ S.filter (fun j => ¬ 9 ≤ j), d l j ≤
      d l 0 + d l 1 + d l 3 + d l 4 + d l 6 := by
    have hsub : S.filter (fun j => ¬ 9 ≤ j) ⊆ Finset.range 9 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    calc ∑ j ∈ S.filter (fun j => ¬ 9 ≤ j), d l j
        ≤ ∑ j ∈ S.filter (fun j => ¬ 9 ≤ j), max (d l j) 0 :=
          Finset.sum_le_sum (fun j _ => le_max_left _ _)
      _ ≤ ∑ j ∈ Finset.range 9, max (d l j) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => le_max_right _ _)
      _ = d l 0 + d l 1 + d l 3 + d l 4 + d l 6 := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          rw [max_eq_left (by linarith : 0 ≤ d l 0),
              max_eq_left (by linarith : 0 ≤ d l 1),
              max_eq_right (by linarith : d l 2 ≤ 0),
              max_eq_left (by linarith : 0 ≤ d l 3),
              max_eq_left (by linarith : 0 ≤ d l 4),
              max_eq_right (by linarith : d l 5 ≤ 0),
              max_eq_left (by linarith : 0 ≤ d l 6),
              max_eq_right (by linarith : d l 7 ≤ 0),
              max_eq_right (by linarith : d l 8 ≤ 0)]
          ring
  have htail_num : (22 / 5 : ℝ) * (3 / 4 : ℝ) ^ 9 ≤ 34 / 100 := by norm_num
  rw [hsplitM, hsum9, hsplitS]
  linarith

/-! ### Part 6: Complementary bounds for `position false n` -/

private theorem position_false_bracket (n : ℕ) (hn : 0 < n) :
    ∃ c : ℕ, position false n = n + c ∧
      (0 < c → position true c < n + c) ∧
      n + c < position true (c + 1) := by
  have hocc := position_occurs (bit := false) hn
  rcases hocc with ⟨k, u, v, hstage, hn_eq, hp_eq⟩
  set c := u.count true with hc_def
  have hlen_all : ∀ xs : List Bool, xs.length = xs.count false + xs.count true := by
    intro xs
    induction xs with
    | nil => simp
    | cons b xs ih =>
      cases b <;> simp <;> omega
  have hlen : u.length = u.count false + u.count true := hlen_all u
  have hp_val : position false n = n + c := by omega
  refine ⟨c, hp_val, ?_, ?_⟩
  · intro hc_pos
    rcases list_split_count_exists u true c hc_pos (le_refl c) with ⟨u₁, v₁, hu_eq, hc_eq⟩
    have hocc_c : Occurs true c (u₁.length + 1) := by
      refine ⟨k, u₁, v₁ ++ false :: v, ?_, hc_eq, rfl⟩
      rw [hstage, hu_eq]; simp [List.append_assoc]
    rw [position_eq_of_occurs hocc_c]
    have hulen : u.length = u₁.length + 1 + v₁.length := by
      rw [hu_eq]; simp; omega
    omega
  · have hocc_c1 := position_occurs (bit := true) (Nat.succ_pos c)
    rcases hocc_c1 with ⟨k', u', v', hstage', hc1_eq, hp1_eq⟩
    by_contra hle
    have hle' : u'.length ≤ u.length := by
      have : n + c = u.length + 1 := by omega
      have : position true (c + 1) = u'.length + 1 := hp1_eq
      omega
    rcases stage_isPrefix (le_max_left k k') with ⟨r₁, hr₁⟩
    rcases stage_isPrefix (le_max_right k k') with ⟨r₂, hr₂⟩
    have hEq : u ++ false :: (v ++ r₁) = u' ++ true :: (v' ++ r₂) := by
      have h1 : stage (max k k') = u ++ false :: (v ++ r₁) := by
        rw [← hr₁, hstage]; simp [List.append_assoc]
      have h2 : stage (max k k') = u' ++ true :: (v' ++ r₂) := by
        rw [← hr₂, hstage']; simp [List.append_assoc]
      exact h1.symm.trans h2
    have htake := congrArg (List.take (u'.length + 1)) hEq
    have hrhs : (u' ++ true :: (v' ++ r₂)).take (u'.length + 1) = u' ++ [true] := by
      rw [List.take_append, List.take_of_length_le (by omega)]
      have h1 : u'.length + 1 - u'.length = 1 := by omega
      rw [h1]
      rfl
    have hlhs : (u ++ false :: (v ++ r₁)).take (u'.length + 1) =
        (u ++ [false]).take (u'.length + 1) := by
      have h1 : u ++ false :: (v ++ r₁) = (u ++ [false]) ++ (v ++ r₁) := by simp [List.append_assoc]
      rw [h1, List.take_append_of_le_length (by simp; omega)]
    rw [hlhs, hrhs] at htake
    have hcnt : ((u ++ [false]).take (u'.length + 1)).count true ≤ (u ++ [false]).count true := by
      rcases List.take_prefix (u'.length + 1) (u ++ [false]) with ⟨rest, hrest⟩
      have h1 := congrArg (List.count true) hrest
      rw [List.count_append] at h1
      omega
    rw [htake] at hcnt
    simp only [List.count_append, List.count_singleton', Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
    omega

private theorem ratio_false_bounds (l : ℝ) (hl_lo : (183928 : ℝ) / 100000 < l)
    (hl_hi : l < (183929 : ℝ) / 100000) (hl_eq : l ^ 3 = l ^ 2 + l + 1)
    {n : ℕ} (hn : 0 < n) :
    (l + 1) / 2 - (l ^ 2 + 11) / ((l ^ 2 - 1) * (n : ℝ)) < ratio false n ∧
    ratio false n < (l + 1) / 2 + 11 / ((l ^ 2 - 1) * (n : ℝ)) := by
  rcases position_false_bracket n hn with ⟨c, hp_eq, hlo_c, hhi_c⟩
  have hm1_pos : (0 : ℝ) < l ^ 2 - 1 := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hz_id : 1 + 1 / (l ^ 2 - 1) = (l + 1) / 2 := by
    have hne : l ^ 2 - 1 ≠ 0 := ne_of_gt hm1_pos
    field_simp [hne]
    nlinarith [hl_eq]
  have hupper_c : (c : ℝ) < ((n : ℝ) + 11) / (l ^ 2 - 1) := by
    rw [lt_div_iff₀ hm1_pos]
    by_cases hc0 : c = 0
    · subst hc0; simp; linarith
    · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
      have hdisc := position_true_discrepancy_abs l hl_lo hl_hi hl_eq hc_pos
      have h1 : l ^ 2 * (c : ℝ) - 11 ≤ (position true c : ℝ) := by linarith [(abs_le.mp hdisc).1]
      have h2 : (position true c : ℝ) < (n : ℝ) + (c : ℝ) := by exact_mod_cast hlo_c hc_pos
      linarith
  have hlower_c : ((n : ℝ) - l ^ 2 - 11) / (l ^ 2 - 1) < (c : ℝ) := by
    rw [div_lt_iff₀ hm1_pos]
    have hdisc := position_true_discrepancy_abs l hl_lo hl_hi hl_eq (Nat.succ_pos c)
    have h1 : (position true (c + 1) : ℝ) ≤ l ^ 2 * ((c + 1 : ℕ) : ℝ) + 11 := by
      linarith [(abs_le.mp hdisc).2]
    have h2 : (n : ℝ) + (c : ℝ) < (position true (c + 1) : ℝ) := by exact_mod_cast hhi_c
    simp only [Nat.cast_add, Nat.cast_one] at h1
    linarith
  have hratio : ratio false n = 1 + (c : ℝ) / (n : ℝ) := by
    unfold ratio
    rw [hp_eq, Nat.cast_add, add_div, div_self (ne_of_gt hn_pos)]
  rw [hratio]
  constructor
  · have hstep : ((n : ℝ) - l ^ 2 - 11) / ((l ^ 2 - 1) * (n : ℝ)) < (c : ℝ) / (n : ℝ) := by
      rw [div_lt_div_iff₀ (mul_pos hm1_pos hn_pos) hn_pos]
      have := (div_lt_iff₀ hm1_pos).mp hlower_c
      nlinarith
    have hrew : 1 + ((n : ℝ) - l ^ 2 - 11) / ((l ^ 2 - 1) * (n : ℝ)) =
        (l + 1) / 2 - (l ^ 2 + 11) / ((l ^ 2 - 1) * (n : ℝ)) := by
      have hne1 : l ^ 2 - 1 ≠ 0 := ne_of_gt hm1_pos
      have hne2 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      rw [← hz_id]
      field_simp [hne1, hne2]
      ring
    linarith
  · have hstep : (c : ℝ) / (n : ℝ) < ((n : ℝ) + 11) / ((l ^ 2 - 1) * (n : ℝ)) := by
      rw [div_lt_div_iff₀ hn_pos (mul_pos hm1_pos hn_pos)]
      have := (lt_div_iff₀ hm1_pos).mp hupper_c
      nlinarith
    have hrew : 1 + ((n : ℝ) + 11) / ((l ^ 2 - 1) * (n : ℝ)) =
        (l + 1) / 2 + 11 / ((l ^ 2 - 1) * (n : ℝ)) := by
      have hne1 : l ^ 2 - 1 ≠ 0 := ne_of_gt hm1_pos
      have hne2 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      rw [← hz_id]
      field_simp [hne1, hne2]
      ring
    linarith

/-! ### Part 7: Finite verification for small `n` -/

private def checkTruePrefixAux : List Tri → ℕ → ℕ → Bool
  | [], _, _ => true
  | t :: ts, n, acc =>
    let acc' := acc + decLenTri t
    let n' := n + 1
    let p := acc' - 1
    if 5 * n' ≤ 2 * p && 13 * p ≤ 44 * n' then
      checkTruePrefixAux ts n' acc'
    else
      false

private theorem checkTruePrefixAux_sound :
    ∀ (w : List Tri) (n acc : ℕ),
      checkTruePrefixAux w n acc = true →
      ∀ k, 1 ≤ k → k ≤ w.length →
        5 * (n + k) ≤ 2 * (acc + decLen (w.take k) - 1) ∧
        13 * (acc + decLen (w.take k) - 1) ≤ 44 * (n + k)
  | [], _, _, _, k, hk1, hk2 => by simp at hk2; omega
  | t :: ts, n, acc, hchk, k, hk1, hk2 => by
    simp only [checkTruePrefixAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    split at hchk
    · rename_i hcond
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero =>
          simpa [decLen, decLenTri] using hcond
        | succ k'' =>
          have hrec := checkTruePrefixAux_sound ts (n + 1) (acc + decLenTri t) hchk
            (k'' + 1) (by omega) (by simp at hk2; omega)
          have h1 : n + 1 + (k'' + 1) = n + (k'' + 1 + 1) := by omega
          have h2 : acc + decLenTri t + decLen (ts.take (k'' + 1)) =
              acc + decLen ((t :: ts).take (k'' + 1 + 1)) := by
            simp [decLen, List.take_succ_cons]; omega
          rw [h1, h2] at hrec
          exact hrec
    · contradiction

private theorem checkTruePrefixAux_append (u v : List Tri) (n acc : ℕ) :
    checkTruePrefixAux (u ++ v) n acc =
      (checkTruePrefixAux u n acc && checkTruePrefixAux v (n + u.length) (acc + decLen u)) := by
  induction u generalizing n acc with
  | nil => simp [checkTruePrefixAux, decLen]
  | cons t ts ih =>
    simp only [List.cons_append, checkTruePrefixAux]
    split
    · rw [ih]
      have h1 : n + 1 + ts.length = n + (ts.length + 1) := by omega
      have h2 : acc + decLenTri t + decLen ts = acc + decLen (t :: ts) := by
        simp [decLen]; omega
      simp [h1, h2]
    · simp

private theorem checkTrue_W10 : checkTruePrefixAux (W 10) 0 0 = true := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := T_lengths_small
  have ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := T_decLens_small
  have hw6 : (W 6).length = 53 := W_lengths_small.1
  have hdw6 : decLen (W 6) = 179 := W_decLens_small
  have hT7 : ∀ n acc, checkTruePrefixAux (T 7) n acc =
      (checkTruePrefixAux (T 6) n acc &&
       checkTruePrefixAux (T 5) (n + 44) (acc + 149) &&
       checkTruePrefixAux (T 4) (n + 68) (acc + 230)) := by
    intro n acc
    rw [T_rec 4, checkTruePrefixAux_append, checkTruePrefixAux_append,
      List.length_append, decLen_append, t6, t5, d6, d5]
  have hT8 : ∀ n acc, checkTruePrefixAux (T 8) n acc =
      (checkTruePrefixAux (T 7) n acc &&
       checkTruePrefixAux (T 6) (n + 81) (acc + 274) &&
       checkTruePrefixAux (T 5) (n + 125) (acc + 423)) := by
    intro n acc
    rw [T_rec 5, checkTruePrefixAux_append, checkTruePrefixAux_append,
      List.length_append, decLen_append, t7, t6, d7, d6]
  have hT9 : ∀ n acc, checkTruePrefixAux (T 9) n acc =
      (checkTruePrefixAux (T 8) n acc &&
       checkTruePrefixAux (T 7) (n + 149) (acc + 504) &&
       checkTruePrefixAux (T 6) (n + 230) (acc + 778)) := by
    intro n acc
    rw [T_rec 6, checkTruePrefixAux_append, checkTruePrefixAux_append,
      List.length_append, decLen_append, t8, t7, d8, d7]
  have hW10 : W 10 = W 6 ++ T 6 ++ T 7 ++ T 8 ++ T 9 := by
    simp [W, List.append_assoc]
  rw [hW10]
  simp only [checkTruePrefixAux_append, List.length_append, decLen_append,
    hw6, hdw6, t6, t7, t8, d6, d7, d8, hT9, hT8, hT7]
  decide

private theorem small_true_bounds {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 601) :
    (5 / 2 : ℝ) ≤ ratio true n ∧ ratio true n ≤ 44 / 13 := by
  have hW10_len : (W 10).length = 601 := W_lengths_small.2.2
  have hchk : checkTruePrefixAux (W 10) 0 0 = true := checkTrue_W10
  have hnat := checkTruePrefixAux_sound (W 10) 0 0 hchk n hn1 (by omega)
  simp only [zero_add] at hnat
  have hpos := position_true_eq_decLen (m := 10) (n := n) (by omega) (by omega)
  rw [← hpos] at hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold ratio
  constructor
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hn_pos]
    have hcast : (5 : ℝ) * (n : ℝ) ≤ 2 * (position true n : ℝ) := by exact_mod_cast hnat.1
    linarith
  · rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 13)]
    have hcast : (13 : ℝ) * (position true n : ℝ) ≤ 44 * (n : ℝ) := by exact_mod_cast hnat.2
    linarith

private def checkFalsePrefixAux : List Bool → ℕ → ℕ → Bool
  | [], _, _ => true
  | b :: bs, n, p =>
    let p' := p + 1
    if b == false then
      let n' := n + 1
      if 2 * p' ≤ 3 * n' then
        checkFalsePrefixAux bs n' p'
      else
        false
    else
      checkFalsePrefixAux bs n p'

private theorem checkFalsePrefixAux_sound :
    ∀ (s : List Bool) (n p : ℕ),
      checkFalsePrefixAux s n p = true →
      ∀ u v : List Bool, s = u ++ false :: v →
        2 * (p + u.length + 1) ≤ 3 * (n + u.count false + 1)
  | [], _, _, _, u, v, h => by simp at h
  | b :: bs, n, p, hchk, u, v, h => by
    cases b
    · simp only [checkFalsePrefixAux, beq_self_eq_true, ↓reduceIte] at hchk
      split at hchk
      · rename_i hcond
        cases u with
        | nil => simpa using hcond
        | cons a u' =>
          simp at h
          rcases h with ⟨rfl, hs⟩
          have hrec := checkFalsePrefixAux_sound bs (n + 1) (p + 1) hchk u' v hs
          simp only [List.length_cons, List.count_cons_self]
          omega
      · contradiction
    · simp only [checkFalsePrefixAux] at hchk
      cases u with
      | nil => simp at h
      | cons a u' =>
        simp at h
        rcases h with ⟨rfl, hs⟩
        have hrec := checkFalsePrefixAux_sound bs n (p + 1) hchk u' v hs
        simp only [List.length_cons, List.count_cons]
        omega

private theorem checkFalsePrefixAux_append (s t : List Bool) (n p : ℕ) :
    checkFalsePrefixAux (s ++ t) n p =
      (checkFalsePrefixAux s n p && checkFalsePrefixAux t (n + s.count false) (p + s.length)) := by
  induction s generalizing n p with
  | nil => simp [checkFalsePrefixAux]
  | cons b bs ih =>
    cases b
    · simp only [List.cons_append, checkFalsePrefixAux, beq_self_eq_true, ↓reduceIte]
      split
      · rw [ih]
        have h1 : n + 1 + bs.count false = n + (bs.count false + 1) := by omega
        have h2 : p + 1 + bs.length = p + (bs.length + 1) := by omega
        simp [h1, h2]
      · simp
    · simp [checkFalsePrefixAux, ih]
      congr 2
      omega

private theorem small_false_upper {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 60) :
    ratio false n ≤ 3 / 2 := by
  have hdec5 : decode (W 5) = decode (W 4) ++ decode (T 4) := by
    rw [W, decode_append]
  have hcnt : 60 ≤ (decode (W 5)).count false := by
    rw [hdec5, List.count_append]
    have h1 : (decode (W 4)).count false = 38 := by decide
    have h2 : (decode (T 4)).count false = 31 := by decide
    omega
  have hchk : checkFalsePrefixAux (decode (W 5)) 0 0 = true := by
    rw [hdec5, checkFalsePrefixAux_append]
    have h1 : (decode (W 4)).count false = 38 := by decide
    have h2 : (decode (W 4)).length = 54 := by decide
    rw [h1, h2]
    decide
  rcases list_split_count_exists (decode (W 5)) false n (by omega) (by omega) with ⟨u, v, hdec, hn_eq⟩
  have hnat := checkFalsePrefixAux_sound (decode (W 5)) 0 0 hchk u v hdec
  simp only [zero_add] at hnat
  rcases decode_W_isPrefix_stage 5 with ⟨r, hr⟩
  have hocc : Occurs false n (u.length + 1) := by
    refine ⟨7, u, v ++ r, ?_, hn_eq, rfl⟩
    rw [← hr, hdec]; simp [List.append_assoc]
  have hpos := position_eq_of_occurs hocc
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold ratio
  rw [hpos, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : 2 * (u.length + 1) ≤ 3 * n := by omega
  have hcast : (2 : ℝ) * ((u.length + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h2
  linarith

private theorem exact_values :
    ratio true 2 = 5 / 2 ∧
    ratio true 52 = 44 / 13 ∧
    ratio false 1 = 1 ∧
    ratio false 4 = 3 / 2 := by
  have hp_t2 : position true 2 = 5 := by
    have := position_true_eq_decLen (m := 0) (n := 2) (by decide) (by decide)
    have hval : decLen ((W 0).take 2) - 1 = 5 := by decide
    omega
  have hp_t52 : position true 52 = 176 := by
    have hW6 : (W 6).length = 53 := W_lengths_small.1
    have := position_true_eq_decLen (m := 6) (n := 52) (by decide) (by omega)
    have hval : decLen ((W 6).take 52) - 1 = 176 := by decide
    omega
  have hp_f1 : position false 1 = 1 := by
    have hocc : Occurs false 1 1 := ⟨0, [], [false], rfl, rfl, rfl⟩
    exact position_eq_of_occurs hocc
  have hp_f4 : position false 4 = 6 := by
    have hocc : Occurs false 4 6 :=
      ⟨2, [false, false, true, false, true], [], by decide, by decide, by decide⟩
    exact position_eq_of_occurs hocc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold ratio
  · rw [hp_t2]; norm_num
  · rw [hp_t52]; norm_num
  · rw [hp_f1]; norm_num
  · rw [hp_f4]; norm_num

end Analytic

/-! ### Part 8: Assembly of `Statement` -/

private theorem main_proof : Statement := by
  refine ⟨fun k l h => stage_isPrefix h, fun bit n hn => occurs_existsUnique bit n hn, ?_⟩
  rcases exists_tribonacci_const with ⟨l, hl_lo, hl_hi, hl_eq⟩
  refine ⟨l, l ^ 2, (l + 1) / 2, by linarith, by linarith, hl_eq, rfl, rfl,
    by nlinarith, by nlinarith, by linarith, by linarith, ?_, ?_, ?_, ?_, exact_values⟩
  · -- Tendsto (ratio true) atTop (nhds (l^2))
    have hlim_lo : Filter.Tendsto (fun n : ℕ => l ^ 2 - 11 / (n : ℝ)) Filter.atTop (nhds (l ^ 2)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (11 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := l ^ 2)).sub h0
    have hlim_hi : Filter.Tendsto (fun n : ℕ => l ^ 2 + 11 / (n : ℝ)) Filter.atTop (nhds (l ^ 2)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (11 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := l ^ 2)).add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hdisc := position_true_discrepancy_abs l hl_lo hl_hi hl_eq hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      unfold ratio
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
      have h1 := (abs_le.mp hdisc).1
      nlinarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hdisc := position_true_discrepancy_abs l hl_lo hl_hi hl_eq hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      unfold ratio
      rw [div_le_iff₀ hn_pos]
      have h2 := (abs_le.mp hdisc).2
      have hmul : (l ^ 2 + 11 / (n : ℝ)) * (n : ℝ) = l ^ 2 * (n : ℝ) + 11 := by
        field_simp [ne_of_gt hn_pos]
      linarith
  · -- Tendsto (ratio false) atTop (nhds ((l + 1)/2))
    have hlim_lo : Filter.Tendsto
        (fun n : ℕ => (l + 1) / 2 - (l ^ 2 + 11) / ((l ^ 2 - 1) * (n : ℝ)))
        Filter.atTop (nhds ((l + 1) / 2)) := by
      have hden : Filter.Tendsto (fun n : ℕ => (l ^ 2 - 1) * (n : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by nlinarith) tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
    have hlim_hi : Filter.Tendsto
        (fun n : ℕ => (l + 1) / 2 + 11 / ((l ^ 2 - 1) * (n : ℝ)))
        Filter.atTop (nhds ((l + 1) / 2)) := by
      have hden : Filter.Tendsto (fun n : ℕ => (l ^ 2 - 1) * (n : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by nlinarith) tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact le_of_lt (ratio_false_bounds l hl_lo hl_hi hl_eq hn).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact le_of_lt (ratio_false_bounds l hl_lo hl_hi hl_eq hn).2
  · -- |ratio true n - l^2| < 1 ∧ |ratio false n - (l+1)/2| < 1
    intro n hn
    have hbounds : (5 / 2 : ℝ) ≤ ratio true n ∧ ratio true n ≤ 44 / 13 ∧
        1 ≤ ratio false n ∧ ratio false n ≤ 3 / 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases hle : n ≤ 601
        · exact (small_true_bounds hn hle).1
        · have hdisc := position_true_discrepancy_abs l hl_lo hl_hi hl_eq hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hn_ge : (601 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 601 ≤ n)
          unfold ratio
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hn_pos]
          nlinarith [(abs_le.mp hdisc).1]
      · by_cases hle : n ≤ 601
        · exact (small_true_bounds hn hle).2
        · have hup := position_true_upper_large l hl_lo hl_hi hl_eq (by omega : 510 ≤ n)
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hn_ge : (510 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 510 ≤ n)
          unfold ratio
          rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 13)]
          nlinarith
      · rcases position_false_bracket n hn with ⟨c, hp_eq, _, _⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        unfold ratio
        rw [hp_eq, one_le_div hn_pos]
        exact_mod_cast (Nat.le_add_right n c)
      · by_cases hle : n ≤ 60
        · exact small_false_upper hn hle
        · have hup := (ratio_false_bounds l hl_lo hl_hi hl_eq hn).2
          have hn_ge : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 60 ≤ n)
          have hm1 : (238 / 100 : ℝ) ≤ l ^ 2 - 1 := by nlinarith
          have hdiv : 11 / ((l ^ 2 - 1) * (n : ℝ)) ≤ 11 / ((238 / 100 : ℝ) * 60) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            nlinarith
          linarith
    constructor
    · rw [abs_lt]; constructor <;> nlinarith [hbounds.1, hbounds.2.1]
    · rw [abs_lt]; constructor <;> linarith [hbounds.2.2.1, hbounds.2.2.2]
  · -- 5/2 ≤ ratio true n ≤ 44/13 ∧ 1 ≤ ratio false n ≤ 3/2
    intro n hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hle : n ≤ 601
      · exact (small_true_bounds hn hle).1
      · have hdisc := position_true_discrepancy_abs l hl_lo hl_hi hl_eq hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hn_ge : (601 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 601 ≤ n)
        unfold ratio
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hn_pos]
        nlinarith [(abs_le.mp hdisc).1]
    · by_cases hle : n ≤ 601
      · exact (small_true_bounds hn hle).2
      · have hup := position_true_upper_large l hl_lo hl_hi hl_eq (by omega : 510 ≤ n)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hn_ge : (510 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 510 ≤ n)
        unfold ratio
        rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 13)]
        nlinarith
    · rcases position_false_bracket n hn with ⟨c, hp_eq, _, _⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      unfold ratio
      rw [hp_eq, one_le_div hn_pos]
      exact_mod_cast (Nat.le_add_right n c)
    · by_cases hle : n ≤ 60
      · exact small_false_upper hn hle
      · have hup := (ratio_false_bounds l hl_lo hl_hi hl_eq hn).2
        have hn_ge : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 60 ≤ n)
        have hm1 : (238 / 100 : ℝ) ≤ l ^ 2 - 1 := by nlinarith
        have hdiv : 11 / ((l ^ 2 - 1) * (n : ℝ)) ≤ 11 / ((238 / 100 : ℝ) * 60) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith
        linarith

end OMA.S_oeis_a285667_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a285667.main :=
  OMA.S_oeis_a285667_Proof.main_proof
