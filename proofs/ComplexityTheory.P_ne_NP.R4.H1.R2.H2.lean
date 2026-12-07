import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2
/-!
Part A: Pure-`ℚ` counting proof of Yao's weak-to-strong OWF amplification
(`ComplexityTheory.P_ne_NP.R4.H1.R2.H2`), parameterized by poly-time realizability of
`invert0`, `ampG`, and `ampInvertF`.
-/
noncomputable section
namespace YaoPartA
open ComplexityTheory Turing
def enc (p : ℕ × List Bool × List Bool) : List (Option Bool) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
/- ## Prefix-free list-of-bitstrings encoding -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l
def encList (xs : List (List Bool)) : List Bool :=
  (xs.map delimit).flatten
private lemma delimit_append_inj {a b r₁ r₂ : List Bool}
    (h : delimit a ++ r₁ = delimit b ++ r₂) : a = b ∧ r₁ = r₂ := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil =>
      simp [delimit] at h
      exact ⟨rfl, h⟩
    | cons c cs =>
      simp [delimit] at h
  | cons x xs ih =>
    cases b with
    | nil =>
      simp [delimit] at h
    | cons y ys =>
      simp [delimit] at h
      rcases h with ⟨rfl, htail⟩
      rcases ih htail with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
lemma encList_injective : Function.Injective encList := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      simp [encList] at h
      cases b <;> simp [delimit] at h
  | cons a as ih =>
    cases ys with
    | nil =>
      simp [encList] at h
      cases a <;> simp [delimit] at h
    | cons b bs =>
      simp only [encList, List.map_cons, List.flatten_cons] at h
      rcases delimit_append_inj h with ⟨rfl, htail⟩
      exact congrArg (a :: ·) (ih htail)
/- ## Power-of-2 block parameters and amplified function `ampG` -/
def ampE (d n : ℕ) : ℕ := (Nat.log 2 n - 1) / d
def ampL (d n : ℕ) : ℕ := 2 ^ ampE d n
def ampM (c n : ℕ) : ℕ := 2 ^ ((c + 1) * ampE (c + 2) n + 1)
def ampG (c : ℕ) (f : List Bool → List Bool) (z : List Bool) : List Bool :=
  if z.length < 2 then []
  else
    let ℓ := ampL (c + 2) z.length
    let m := ampM c z.length
    encList ((List.range m).map fun j => f ((z.drop (j * ℓ)).take ℓ))
lemma ampE_bounds {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    2 ^ (d * ampE d n + 1) ≤ n ∧ n < 2 ^ (d * (ampE d n + 1) + 1) := by
  have hlog_ge : 1 ≤ Nat.log 2 n := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    omega
  have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hdiv_le : d * ampE d n ≤ Nat.log 2 n - 1 := Nat.mul_div_le (Nat.log 2 n - 1) d
  have hlt_div : Nat.log 2 n - 1 < d * (ampE d n + 1) := by
    unfold ampE
    have := Nat.lt_mul_div_succ (Nat.log 2 n - 1) hd
    linarith
  constructor
  · calc
      2 ^ (d * ampE d n + 1) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n := hpow_le
  · calc
      n < 2 ^ (Nat.log 2 n + 1) := hlt_pow
      _ ≤ 2 ^ (d * (ampE d n + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
lemma ampM_mul_ampL (c n : ℕ) :
    ampM c n * ampL (c + 2) n = 2 ^ ((c + 2) * ampE (c + 2) n + 1) := by
  unfold ampM ampL
  rw [← pow_add]
  congr 1
  ring
lemma ampM_mul_ampL_le {c n : ℕ} (hn : 2 ≤ n) : ampM c n * ampL (c + 2) n ≤ n := by
  rw [ampM_mul_ampL]
  exact (ampE_bounds (d := c + 2) (by omega) hn).1
lemma ampG_ne_nil {c : ℕ} {f : List Bool → List Bool} {z : List Bool} (hz : 2 ≤ z.length) :
    ampG c f z ≠ [] := by
  unfold ampG
  rw [if_neg (by omega)]
  dsimp only
  have hm : 0 < ampM c z.length := by unfold ampM; positivity
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [hm', List.range_succ_eq_map, List.map_cons, encList, List.map_cons, List.flatten_cons]
  cases f ((z.drop (0 * ampL (c + 2) z.length)).take (ampL (c + 2) z.length)) <;>
    simp [delimit]
lemma ampG_eq_imp_blocks_eq {c : ℕ} {f : List Bool → List Bool} {z z' : List Bool}
    (hz : 2 ≤ z.length) (heq : ampG c f z' = ampG c f z) :
    2 ≤ z'.length ∧
    ampE (c + 2) z'.length = ampE (c + 2) z.length ∧
    ∀ j < ampM c z.length,
      f ((z'.drop (j * ampL (c + 2) z.length)).take (ampL (c + 2) z.length)) =
      f ((z.drop (j * ampL (c + 2) z.length)).take (ampL (c + 2) z.length)) := by
  have hz' : 2 ≤ z'.length := by
    by_contra hlt
    push Not at hlt
    have h1 : ampG c f z' = [] := by unfold ampG; exact if_pos hlt
    exact ampG_ne_nil hz (heq.symm.trans h1)
  have hlist :
      (List.range (ampM c z'.length)).map (fun j =>
        f ((z'.drop (j * ampL (c + 2) z'.length)).take (ampL (c + 2) z'.length))) =
      (List.range (ampM c z.length)).map (fun j =>
        f ((z.drop (j * ampL (c + 2) z.length)).take (ampL (c + 2) z.length))) := by
    apply encList_injective
    simpa [ampG, Nat.not_lt.mpr hz', Nat.not_lt.mpr hz] using heq
  have hmlen : ampM c z'.length = ampM c z.length := by
    have := congrArg List.length hlist
    simpa using this
  have he : ampE (c + 2) z'.length = ampE (c + 2) z.length := by
    unfold ampM at hmlen
    have hexp : (c + 1) * ampE (c + 2) z'.length + 1 = (c + 1) * ampE (c + 2) z.length + 1 :=
      Nat.pow_right_injective (by norm_num) hmlen
    have hmul : (c + 1) * ampE (c + 2) z'.length = (c + 1) * ampE (c + 2) z.length := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos c) hmul
  have hl : ampL (c + 2) z'.length = ampL (c + 2) z.length := by
    unfold ampL; rw [he]
  refine ⟨hz', he, fun j hj => ?_⟩
  have hget := congrArg (fun l => l[j]?) hlist
  have hj' : j < ampM c z'.length := hmlen.symm ▸ hj
  simp only [List.getElem?_map, List.getElem?_range hj', List.getElem?_range hj, Option.map_some,
    Option.some.injEq] at hget
  simpa [hl] using hget
/- ## Elementary rational and exponential inequalities -/
lemma one_sub_inv_pow_lt_half {a : ℕ} (ha : 2 ≤ a) :
    (1 - 1 / (a : ℚ)) ^ a < 1 / 2 := by
  have ha_pos : (0 : ℚ) < (a : ℚ) := by positivity
  have ha1_pos : (0 : ℚ) < (a : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    linarith
  have hinv : (1 - 1 / (a : ℚ)) * (1 + 1 / ((a : ℚ) - 1)) = 1 := by
    field_simp
    ring
  have hmul : (1 - 1 / (a : ℚ)) ^ a * (1 + 1 / ((a : ℚ) - 1)) ^ a = 1 := by
    rw [← mul_pow, hinv, one_pow]
  have hbern : 1 + (a : ℚ) * (1 / ((a : ℚ) - 1)) ≤ (1 + 1 / ((a : ℚ) - 1)) ^ a :=
    one_add_mul_le_pow (by linarith [div_nonneg (show (0 : ℚ) ≤ 1 by norm_num) (le_of_lt ha1_pos)]) a
  have hgt2 : (2 : ℚ) < (1 + 1 / ((a : ℚ) - 1)) ^ a := by
    have hstep : (2 : ℚ) < 1 + (a : ℚ) * (1 / ((a : ℚ) - 1)) := by
      have : (1 : ℚ) < (a : ℚ) / ((a : ℚ) - 1) := by
        rw [one_lt_div ha1_pos]
        linarith
      linarith [mul_one_div (a : ℚ) ((a : ℚ) - 1)]
    exact lt_of_lt_of_le hstep hbern
  have hpos_pow : (0 : ℚ) < (1 + 1 / ((a : ℚ) - 1)) ^ a := by positivity
  have hnonneg : (0 : ℚ) ≤ (1 - 1 / (a : ℚ)) ^ a := by
    apply pow_nonneg
    have : (1 : ℚ) / (a : ℚ) ≤ 1 := by
      rw [div_le_one ha_pos]
      have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      linarith
    linarith
  nlinarith
lemma sq_le_two_pow {e : ℕ} (he : 4 ≤ e) : e * e ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2k : 2 * k + 1 ≤ k * k := by nlinarith
    calc
      (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
      _ ≤ k * k + k * k := by omega
      _ = 2 * (k * k) := by ring
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring
lemma linear_le_two_pow (A B : ℕ) : ∃ E : ℕ, ∀ e ≥ E, A * e + B ≤ 2 ^ e := by
  refine ⟨max 4 (A + B), fun e he => ?_⟩
  have he4 : 4 ≤ e := le_trans (le_max_left _ _) he
  have heAB : A + B ≤ e := le_trans (le_max_right _ _) he
  calc
    A * e + B ≤ A * e + B * e := by
      have : B ≤ B * e := Nat.le_mul_of_pos_right B (by omega)
      omega
    _ = (A + B) * e := by ring
    _ ≤ e * e := Nat.mul_le_mul_right e heAB
    _ ≤ 2 ^ e := sq_le_two_pow he4
/- ## Case `c = 0` -/
def invert0 (p : ℕ × List Bool × List Bool) : List Bool :=
  List.replicate p.1 false
lemma case_c_zero (f : List Bool → List Bool)
    (hweak : ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id invert) →
      ∃ N : ℕ, ∀ n ≥ N,
        1 / (n : ℚ) ^ 0 ≤
          ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := f (List.ofFn z.1)
            f (invert (n, y, List.ofFn z.2)) ≠ y).card : ℚ) / (2 : ℚ) ^ (n + coins.eval n))
    (h0 : Nonempty (TM2ComputableInPolyTime enc id invert0)) : False := by
  obtain ⟨N, hN⟩ := hweak invert0 0 h0
  have h := hN N le_rfl
  let S : Finset ((Fin N → Bool) × (Fin ((0 : Polynomial ℕ).eval N) → Bool)) :=
    Finset.univ.filter fun z =>
      let y := f (List.ofFn z.1)
      f (invert0 (N, y, List.ofFn z.2)) ≠ y
  let z0 : (Fin N → Bool) × (Fin ((0 : Polynomial ℕ).eval N) → Bool) :=
    (fun _ => false, fun _ => false)
  have hz0_not : z0 ∉ S := by
    intro hmem
    have hne : f (invert0 (N, f (List.ofFn z0.1), List.ofFn z0.2)) ≠ f (List.ofFn z0.1) :=
      (Finset.mem_filter.mp hmem).2
    apply hne
    unfold invert0
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp [z0]
  have hlt : S.card <
      (Finset.univ : Finset ((Fin N → Bool) × (Fin ((0 : Polynomial ℕ).eval N) → Bool))).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq => hz0_not (heq.symm ▸ Finset.mem_univ z0)⟩)
  have hcard_univ :
      (Finset.univ : Finset ((Fin N → Bool) × (Fin ((0 : Polynomial ℕ).eval N) → Bool))).card =
        2 ^ (N + (0 : Polynomial ℕ).eval N) := by
    simp [pow_add]
  rw [hcard_univ] at hlt
  have hlt_q : (S.card : ℚ) < (2 : ℚ) ^ (N + (0 : Polynomial ℕ).eval N) := by exact_mod_cast hlt
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (N + (0 : Polynomial ℕ).eval N) := by positivity
  have hdiv_lt : (S.card : ℚ) / (2 : ℚ) ^ (N + (0 : Polynomial ℕ).eval N) < 1 :=
    (div_lt_one hpos).mpr hlt_q
  simp only [pow_zero, div_one] at h
  exact not_lt_of_ge h hdiv_lt
/- ## Randomized inverter `ampInvertF` and its coin polynomial `ampCoinsF` -/
def ampTPoly (c k : ℕ) : Polynomial ℕ :=
  Polynomial.C (4 * (2 ^ (c + 3)) ^ k) * Polynomial.X ^ (c + 2 + (c + 2) * k)
def ampSlicePoly (c : ℕ) (coins_g : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X ^ (c + 2) +
    coins_g.comp (Polynomial.C (2 ^ (c + 3)) * Polynomial.X ^ (c + 2))
def ampCoinsF (c k : ℕ) (coins_g : Polynomial ℕ) : Polynomial ℕ :=
  ampTPoly c k * ampSlicePoly c coins_g
def buildY (f : List Bool → List Bool) (y w : List Bool) (ℓ m j : ℕ) : List Bool :=
  encList ((List.range m).map fun i => if i = j then y else f ((w.drop (i * ℓ)).take ℓ))
def tryJ (f : List Bool → List Bool) (invert_g : ℕ × List Bool × List Bool → List Bool)
    (y w r_g : List Bool) (n ℓ m j : ℕ) : Option (List Bool) :=
  let Y := buildY f y w ℓ m j
  let z' := invert_g (n, Y, r_g)
  let x' := (z'.drop (j * ℓ)).take ℓ
  if f x' = y then some x' else none
def tryAllJ (f : List Bool → List Bool) (invert_g : ℕ × List Bool × List Bool → List Bool)
    (y w r_g : List Bool) (n ℓ m : ℕ) : ℕ → ℕ → Option (List Bool)
  | _, 0 => none
  | jCur, jRem + 1 =>
    match tryJ f invert_g y w r_g n ℓ m jCur with
    | some x' => some x'
    | none => tryAllJ f invert_g y w r_g n ℓ m (jCur + 1) jRem
def tryAllN (f : List Bool → List Bool) (invert_g : ℕ × List Bool × List Bool → List Bool)
    (coins_g : Polynomial ℕ) (y w r_g_buf : List Bool) (ℓ m : ℕ) : ℕ → ℕ → Option (List Bool)
  | _, 0 => none
  | nCur, nRem + 1 =>
    match tryAllJ f invert_g y w (r_g_buf.take (coins_g.eval nCur)) nCur ℓ m 0 m with
    | some x' => some x'
    | none => tryAllN f invert_g coins_g y w r_g_buf ℓ m (nCur + 1) nRem
def tryAllT (f : List Bool → List Bool) (invert_g : ℕ × List Bool × List Bool → List Bool)
    (coins_g : Polynomial ℕ) (y : List Bool) (ℓ m n_lo n_span c_max : ℕ) :
    ℕ → List Bool → Option (List Bool)
  | 0, _ => none
  | tRem + 1, r_f =>
    let w := r_f.take n_lo
    let rest1 := r_f.drop n_lo
    let r_g_buf := rest1.take c_max
    let rest2 := rest1.drop c_max
    match tryAllN f invert_g coins_g y w r_g_buf ℓ m n_lo n_span with
    | some x' => some x'
    | none => tryAllT f invert_g coins_g y ℓ m n_lo n_span c_max tRem rest2
def ampInvertF (c k : ℕ) (f : List Bool → List Bool)
    (invert_g : ℕ × List Bool × List Bool → List Bool) (coins_g : Polynomial ℕ)
    (p : ℕ × List Bool × List Bool) : List Bool :=
  let ℓ := p.1
  let y := p.2.1
  let r_f := p.2.2
  let e := Nat.log 2 ℓ
  if ℓ = 2 ^ e then
    let d := c + 2
    let m := 2 ^ ((c + 1) * e + 1)
    let n_lo := 2 ^ (d * e + 1)
    let n_hi := 2 ^ (d * (e + 1) + 1)
    let T := (ampTPoly c k).eval ℓ
    let c_max := coins_g.eval n_hi
    match tryAllT f invert_g coins_g y ℓ m n_lo (n_hi - n_lo) c_max T r_f with
    | some x' => x'
    | none => []
  else []
/- ## Correctness lemmas for `tryAllJ`, `tryAllN`, `tryAllT` -/
private lemma tryJ_some_eq {f : List Bool → List Bool}
    {invert_g : ℕ × List Bool × List Bool → List Bool} {y w r_g : List Bool} {n ℓ m j : ℕ}
    {x' : List Bool} (h : tryJ f invert_g y w r_g n ℓ m j = some x') : f x' = y := by
  unfold tryJ at h
  dsimp only at h
  split_ifs at h with hfx
  · injection h with h'; subst h'; exact hfx
private lemma tryAllJ_some_eq {f : List Bool → List Bool}
    {invert_g : ℕ × List Bool × List Bool → List Bool} {y w r_g : List Bool}
    {n ℓ m jCur jRem : ℕ} {x' : List Bool}
    (h : tryAllJ f invert_g y w r_g n ℓ m jCur jRem = some x') : f x' = y := by
  induction jRem generalizing jCur with
  | zero => simp [tryAllJ] at h
  | succ r ih =>
    unfold tryAllJ at h
    cases hj : tryJ f invert_g y w r_g n ℓ m jCur with
    | some x0 =>
      rw [hj] at h; injection h with h'; subst h'; exact tryJ_some_eq hj
    | none =>
      rw [hj] at h; exact ih h
private lemma tryAllN_some_eq {f : List Bool → List Bool}
    {invert_g : ℕ × List Bool × List Bool → List Bool} {coins_g : Polynomial ℕ}
    {y w r_g_buf : List Bool} {ℓ m nCur nRem : ℕ} {x' : List Bool}
    (h : tryAllN f invert_g coins_g y w r_g_buf ℓ m nCur nRem = some x') : f x' = y := by
  induction nRem generalizing nCur with
  | zero => simp [tryAllN] at h
  | succ r ih =>
    unfold tryAllN at h
    cases hn : tryAllJ f invert_g y w (r_g_buf.take (coins_g.eval nCur)) nCur ℓ m 0 m with
    | some x0 =>
      rw [hn] at h; injection h with h'; subst h'; exact tryAllJ_some_eq hn
    | none =>
      rw [hn] at h; exact ih h
private lemma tryAllT_some_eq {f : List Bool → List Bool}
    {invert_g : ℕ × List Bool × List Bool → List Bool} {coins_g : Polynomial ℕ}
    {y : List Bool} {ℓ m n_lo n_span c_max tRem : ℕ} {r_f x' : List Bool}
    (h : tryAllT f invert_g coins_g y ℓ m n_lo n_span c_max tRem r_f = some x') : f x' = y := by
  induction tRem generalizing r_f with
  | zero => simp [tryAllT] at h
  | succ r ih =>
    unfold tryAllT at h
    dsimp only at h
    cases ht : tryAllN f invert_g coins_g y (r_f.take n_lo) ((r_f.drop n_lo).take c_max)
        ℓ m n_lo n_span with
    | some x0 =>
      rw [ht] at h; injection h with h'; subst h'; exact tryAllN_some_eq ht
    | none =>
      rw [ht] at h; exact ih h
private lemma tryAllJ_none_imp {f : List Bool → List Bool}
    {invert_g : ℕ × List Bool × List Bool → List Bool} {y w r_g : List Bool}
    {n ℓ m jCur jRem : ℕ}
    (h : tryAllJ f invert_g y w r_g n ℓ m jCur jRem = none)
    {j : ℕ} (hj1 : jCur ≤ j) (hj2 : j < jCur + jRem) :
    tryJ f invert_g y w r_g n ℓ m j = none := by
  induction jRem generalizing jCur with
  | zero => omega
  | succ r ih =>
    unfold tryAllJ at h
    cases h0 : tryJ f invert_g y w r_g n ℓ m jCur with
    | some x0 => rw [h0] at h; cases h
    | none =>
      rw [h0] at h
      by_cases heq : j = jCur
      · subst heq; exact h0
      · exact ih h (by omega) (by omega)
private lemma tryAllN_none_imp {f : List Bool → List Bool}
    {invert_g : ℕ × List Bool × List Bool → List Bool} {coins_g : Polynomial ℕ}
    {y w r_g_buf : List Bool} {ℓ m nCur nRem : ℕ}
    (h : tryAllN f invert_g coins_g y w r_g_buf ℓ m nCur nRem = none)
    {n : ℕ} (hn1 : nCur ≤ n) (hn2 : n < nCur + nRem) :
    tryAllJ f invert_g y w (r_g_buf.take (coins_g.eval n)) n ℓ m 0 m = none := by
  induction nRem generalizing nCur with
  | zero => omega
  | succ r ih =>
    unfold tryAllN at h
    cases h0 : tryAllJ f invert_g y w (r_g_buf.take (coins_g.eval nCur)) nCur ℓ m 0 m with
    | some x0 => rw [h0] at h; cases h
    | none =>
      rw [h0] at h
      by_cases heq : n = nCur
      · subst heq; exact h0
      · exact ih h (by omega) (by omega)
private lemma tryAllT_none_imp {f : List Bool → List Bool}
    {invert_g : ℕ × List Bool × List Bool → List Bool} {coins_g : Polynomial ℕ}
    {y : List Bool} {ℓ m n_lo n_span c_max tRem : ℕ} {r_f : List Bool}
    (h : tryAllT f invert_g coins_g y ℓ m n_lo n_span c_max tRem r_f = none)
    {t : ℕ} (ht : t < tRem) :
    let slice := (r_f.drop (t * (n_lo + c_max))).take (n_lo + c_max)
    tryAllN f invert_g coins_g y (slice.take n_lo) ((slice.drop n_lo).take c_max)
      ℓ m n_lo n_span = none := by
  induction tRem generalizing r_f t with
  | zero => omega
  | succ r ih =>
    unfold tryAllT at h
    dsimp only at h
    cases h0 : tryAllN f invert_g coins_g y (r_f.take n_lo) ((r_f.drop n_lo).take c_max)
        ℓ m n_lo n_span with
    | some x0 => rw [h0] at h; cases h
    | none =>
      rw [h0] at h
      cases t with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
        have hdrop : (r_f.take (n_lo + c_max)).drop n_lo = (r_f.drop n_lo).take c_max := by
          rw [List.drop_take]
          simp
        rw [hdrop, List.take_take, min_self]
        exact h0
      | succ t' =>
        have hrec := ih h (t := t') (by omega)
        have hdrop_eq : (r_f.drop n_lo).drop c_max = r_f.drop (n_lo + c_max) := by
          rw [List.drop_drop]
        rw [hdrop_eq, List.drop_drop] at hrec
        have hmul : n_lo + c_max + t' * (n_lo + c_max) = (t' + 1) * (n_lo + c_max) := by ring
        simpa [hmul] using hrec
/- ## Finite-set equivalences for block splitting and independent slices -/
def splitBitsEquiv {n m ℓ : ℕ} (h : m * ℓ ≤ n) :
    (Fin n → Bool) ≃ (Fin m → (Fin ℓ → Bool)) × (Fin (n - m * ℓ) → Bool) :=
  (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le h).symm) (Equiv.refl Bool)).trans
    ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin (m * ℓ)) (Fin (n - m * ℓ)) Bool).trans
        (Equiv.prodCongr
          ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
            (Equiv.curry (Fin m) (Fin ℓ) Bool))
          (Equiv.refl _))))
lemma splitBitsEquiv_block {n m ℓ : ℕ} (h : m * ℓ ≤ n) (z : Fin n → Bool) (j : Fin m) :
    ((List.ofFn z).drop (j.val * ℓ)).take ℓ = List.ofFn ((splitBitsEquiv h z).1 j) := by
  have hjℓ : j.val * ℓ + ℓ ≤ n := by
    have : (j.val + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ j.isLt
    linarith
  apply List.ext_getElem
  · simp [Nat.min_eq_left (by omega : ℓ ≤ n - j.val * ℓ)]
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have hi : i < ℓ := by simpa using hi2
    simp only [splitBitsEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.prodCongr_apply,
      Prod.map_fst, Equiv.curry_apply, finCongr_symm, finCongr_apply, finSumFinEquiv_apply_left]
    congr 1
    ext
    simp [finProdFinEquiv, Fin.castAdd]
    ring
def sliceEquiv (T sliceLen : ℕ) :
    (Fin (T * sliceLen) → Bool) ≃ (Fin T → (Fin sliceLen → Bool)) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry (Fin T) (Fin sliceLen) Bool)
lemma sliceEquiv_slice {T sliceLen : ℕ} (r : Fin (T * sliceLen) → Bool) (t : Fin T) :
    ((List.ofFn r).drop (t.val * sliceLen)).take sliceLen = List.ofFn (sliceEquiv T sliceLen r t) := by
  have hts : t.val * sliceLen + sliceLen ≤ T * sliceLen := by
    have : (t.val + 1) * sliceLen ≤ T * sliceLen := Nat.mul_le_mul_right sliceLen t.isLt
    linarith
  apply List.ext_getElem
  · simp [Nat.min_eq_left (by omega : sliceLen ≤ T * sliceLen - t.val * sliceLen)]
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have hi : i < sliceLen := by simpa using hi2
    simp only [sliceEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.curry_apply]
    congr 1
    ext
    simp [finProdFinEquiv]
    ring
def slicePartsEquiv {m ℓ c_n c_max : ℕ} (hc : c_n ≤ c_max) :
    (Fin (m * ℓ + c_max) → Bool) ≃
      ((Fin m → (Fin ℓ → Bool)) × (Fin c_n → Bool)) × (Fin (c_max - c_n) → Bool) :=
  let e1 : (Fin (m * ℓ + c_max) → Bool) ≃ (Fin (m * ℓ) → Bool) × (Fin c_max → Bool) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow (Fin (m * ℓ)) (Fin c_max) Bool)
  let e2 : (Fin (m * ℓ) → Bool) ≃ (Fin m → (Fin ℓ → Bool)) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin m) (Fin ℓ) Bool)
  let e3 : (Fin c_max → Bool) ≃ (Fin c_n → Bool) × (Fin (c_max - c_n) → Bool) :=
    (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hc).symm) (Equiv.refl Bool)).trans
      ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
        (Equiv.sumArrowEquivProdArrow (Fin c_n) (Fin (c_max - c_n)) Bool))
  e1.trans ((Equiv.prodCongr e2 e3).trans (Equiv.prodAssoc _ _ _).symm)
lemma slicePartsEquiv_w_block {m ℓ c_n c_max : ℕ} (hc : c_n ≤ c_max)
    (s : Fin (m * ℓ + c_max) → Bool) (i : Fin m) :
    (((List.ofFn s).take (m * ℓ)).drop (i.val * ℓ)).take ℓ =
      List.ofFn ((slicePartsEquiv hc s).1.1 i) := by
  have hiℓ : i.val * ℓ + ℓ ≤ m * ℓ := by
    have : (i.val + 1) * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ i.isLt
    linarith
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.le_add_right (m * ℓ) c_max),
      Nat.min_eq_left (by omega : ℓ ≤ m * ℓ - i.val * ℓ)]
  · intro b hb1 hb2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have hb : b < ℓ := by simpa using hb2
    simp only [slicePartsEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.prodCongr_apply,
      Prod.map_fst, Equiv.prodAssoc_symm_apply, Equiv.curry_apply, finSumFinEquiv_apply_left]
    congr 1
    ext
    simp [finProdFinEquiv, Fin.castAdd]
    ring
lemma slicePartsEquiv_rg {m ℓ c_n c_max : ℕ} (hc : c_n ≤ c_max)
    (s : Fin (m * ℓ + c_max) → Bool) :
    (((List.ofFn s).drop (m * ℓ)).take c_max).take c_n =
      List.ofFn (slicePartsEquiv hc s).1.2 := by
  rw [List.take_take, Nat.min_eq_left hc]
  apply List.ext_getElem
  · simp [hc]
  · intro b hb1 hb2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have hb : b < c_n := by simpa using hb2
    simp only [slicePartsEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
      Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.prodCongr_apply, Prod.map_snd,
      Equiv.prodAssoc_symm_apply]
    congr 1
/- ## Helper lemmas for Yao counting -/
lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
private def Yof (f : List Bool → List Bool) {m ℓ : ℕ} (x : Fin m → (Fin ℓ → Bool)) : List Bool :=
  encList ((List.range m).map fun j =>
    if h : j < m then f (List.ofFn (x ⟨j, h⟩)) else [])
private lemma ampG_ofFn_eq_Yof {c n : ℕ} (f : List Bool → List Bool) (hn2 : 2 ≤ n)
    (z : Fin n → Bool) :
    ampG c f (List.ofFn z) =
      Yof f (splitBitsEquiv (ampM_mul_ampL_le (c := c) hn2) z).1 := by
  have hlen : (List.ofFn z).length = n := List.length_ofFn
  unfold ampG
  rw [if_neg (by omega), hlen]
  dsimp only
  unfold Yof
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [dif_pos hj]
  exact congrArg f (splitBitsEquiv_block (ampM_mul_ampL_le (c := c) hn2) z ⟨j, hj⟩)
private lemma yao_block_prob_eq {c n c_n : ℕ} (f : List Bool → List Bool)
    (invert_g : ℕ × List Bool × List Bool → List Bool) (hn2 : 2 ≤ n) :
    let m := ampM c n
    let ℓ := ampL (c + 2) n
    ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin c_n → Bool) =>
      let y := ampG c f (List.ofFn z.1)
      ampG c f (invert_g (n, y, List.ofFn z.2)) = y).card : ℚ) / (2 : ℚ) ^ (n + c_n) =
    ((Finset.univ.filter fun p : (Fin m → (Fin ℓ → Bool)) × (Fin c_n → Bool) =>
      ampG c f (invert_g (n, Yof f p.1, List.ofFn p.2)) = Yof f p.1).card : ℚ) /
      (2 : ℚ) ^ (m * ℓ + c_n) := by
  intro m ℓ
  have hmℓ_le : m * ℓ ≤ n := ampM_mul_ampL_le hn2
  let origS : Finset ((Fin n → Bool) × (Fin c_n → Bool)) :=
    Finset.univ.filter fun z =>
      let y := ampG c f (List.ofFn z.1)
      ampG c f (invert_g (n, y, List.ofFn z.2)) = y
  let S_g : Finset ((Fin m → (Fin ℓ → Bool)) × (Fin c_n → Bool)) :=
    Finset.univ.filter fun p =>
      ampG c f (invert_g (n, Yof f p.1, List.ofFn p.2)) = Yof f p.1
  let eTot : ((Fin n → Bool) × (Fin c_n → Bool)) ≃
      ((Fin m → (Fin ℓ → Bool)) × (Fin c_n → Bool)) × (Fin (n - m * ℓ) → Bool) :=
    (Equiv.prodCongr (splitBitsEquiv hmℓ_le) (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
          (Equiv.prodAssoc _ _ _).symm))
  have horig_card : origS.card = S_g.card * 2 ^ (n - m * ℓ) := by
    have hbij : origS.card = (S_g ×ˢ (Finset.univ : Finset (Fin (n - m * ℓ) → Bool))).card := by
      refine Finset.card_bij (fun z _ => eTot z) ?_ (fun _ _ _ _ h => eTot.injective h) ?_
      · intro z hz
        have hz' := (Finset.mem_filter.mp hz).2
        rw [Finset.mem_product]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        have hfst : (eTot z).1.1 = (splitBitsEquiv hmℓ_le z.1).1 := rfl
        have hsnd : (eTot z).1.2 = z.2 := rfl
        rw [hfst, hsnd]
        rwa [ampG_ofFn_eq_Yof f hn2 z.1] at hz'
      · intro p hp
        refine ⟨eTot.symm p, ?_, eTot.apply_symm_apply p⟩
        have hp' := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : (splitBitsEquiv hmℓ_le (eTot.symm p).1).1 = p.1.1 :=
          congrArg (fun q => q.1.1) (eTot.apply_symm_apply p)
        have h2 : (eTot.symm p).2 = p.1.2 :=
          congrArg (fun q => q.1.2) (eTot.apply_symm_apply p)
        rw [ampG_ofFn_eq_Yof f hn2, h1, h2]
        exact hp'
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hpow_split : (2 : ℚ) ^ (n + c_n) = (2 : ℚ) ^ (m * ℓ + c_n) * (2 : ℚ) ^ (n - m * ℓ) := by
    rw [← pow_add]
    congr 1; omega
  change (origS.card : ℚ) / (2 : ℚ) ^ (n + c_n) = (S_g.card : ℚ) / (2 : ℚ) ^ (m * ℓ + c_n)
  rw [horig_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow_split]
  exact mul_div_mul_right _ _ (by positivity)
private lemma yao_bad_set_bound {c n k c_n m ℓ : ℕ}
    (S_g : Finset ((Fin m → (Fin ℓ → Bool)) × (Fin c_n → Bool)))
    (hn_pos : 0 < n) (hℓ_pos : 0 < ℓ) (hm_pos : 0 < m)
    (hm_eq : m = ℓ * (2 * ℓ ^ c))
    (h2l_ge_nk : 2 * n ^ k ≤ 2 ^ ℓ)
    (hSg_ge : 1 / (n : ℚ) ^ k ≤ (S_g.card : ℚ) / (2 : ℚ) ^ (m * ℓ + c_n)) :
    let denomRest : ℚ := (2 : ℚ) ^ ((m - 1) * ℓ + c_n)
    let B : Finset (Fin ℓ → Bool) :=
      Finset.univ.filter fun x0 =>
        ∀ j : Fin m, ((S_g.filter fun p => p.1 j = x0).card : ℚ) / denomRest <
          1 / (2 * (m : ℚ) * (n : ℚ) ^ k)
    (B.card : ℚ) / (2 : ℚ) ^ ℓ < 1 / (2 * (ℓ : ℚ) ^ c) := by
  intro denomRest B
  by_cases hBne : B.Nonempty
  · have hdenom_mul : (2 : ℚ) ^ ℓ * denomRest = (2 : ℚ) ^ (m * ℓ + c_n) := by
      unfold denomRest
      rw [← pow_add]
      congr 1
      have : ℓ + (m - 1) * ℓ = m * ℓ := by
        cases m with
        | zero => omega
        | succ m' => simp [Nat.succ_mul]; ring
      omega
    let S_bad : Finset ((Fin m → (Fin ℓ → Bool)) × (Fin c_n → Bool)) :=
      S_g.filter fun p => ∃ j : Fin m, p.1 j ∈ B
    let S_good : Finset ((Fin m → (Fin ℓ → Bool)) × (Fin c_n → Bool)) :=
      Finset.univ.filter fun p => ∀ j : Fin m, p.1 j ∉ B
    have hSg_sub : S_g ⊆ S_bad ∪ S_good := by
      intro p hp
      by_cases h : ∃ j : Fin m, p.1 j ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · push Not at h
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hSg_le_sum : S_g.card ≤ S_bad.card + S_good.card :=
      le_trans (Finset.card_le_card hSg_sub) (Finset.card_union_le _ _)
    have hSbad_sub : S_bad ⊆ Finset.univ.biUnion fun j : Fin m =>
        S_g.filter fun p => p.1 j ∈ B := by
      intro p hp
      obtain ⟨hpS, j, hjB⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hpS, hjB⟩⟩
    have hSbad_le : (S_bad.card : ℚ) ≤
        ∑ j : Fin m, ((S_g.filter fun p => p.1 j ∈ B).card : ℚ) := by
      have h1 := le_trans (Finset.card_le_card hSbad_sub) Finset.card_biUnion_le
      exact_mod_cast h1
    have hSbad_lt : (S_bad.card : ℚ) <
        (1 / (2 * (n : ℚ) ^ k)) * (2 : ℚ) ^ (m * ℓ + c_n) := by
      have hterm : ∀ j : Fin m,
          ((S_g.filter fun p => p.1 j ∈ B).card : ℚ) <
            (B.card : ℚ) * (denomRest / (2 * (m : ℚ) * (n : ℚ) ^ k)) := by
        intro j
        have hpart : (S_g.filter fun p => p.1 j ∈ B).card =
            ∑ x0 ∈ B, (S_g.filter fun p => p.1 j = x0).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p
            simp only [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun ⟨hp, hB⟩ => ⟨p.1 j, hB, hp, rfl⟩,
              fun ⟨x0, hx0, hp, heq⟩ => ⟨hp, heq ▸ hx0⟩⟩
          · intro a _ b _ hab
            refine Finset.disjoint_left.mpr fun p hpa hpb => ?_
            exact hab ((Finset.mem_filter.mp hpa).2.symm.trans (Finset.mem_filter.mp hpb).2)
        rw [hpart, Nat.cast_sum]
        have hlt_each : ∀ x0 ∈ B,
            ((S_g.filter fun p => p.1 j = x0).card : ℚ) <
              denomRest / (2 * (m : ℚ) * (n : ℚ) ^ k) := by
          intro x0 hx0
          have hxB := (Finset.mem_filter.mp hx0).2 j
          have hdp : 0 < denomRest := by unfold denomRest; positivity
          have h1 := (div_lt_iff₀ hdp).mp hxB
          simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
        have hsum_lt := Finset.sum_lt_sum_of_nonempty hBne hlt_each
        simpa [Finset.sum_const, nsmul_eq_mul] using hsum_lt
      have hsum_j : ∑ j : Fin m, ((S_g.filter fun p => p.1 j ∈ B).card : ℚ) <
          (m : ℚ) * ((B.card : ℚ) * (denomRest / (2 * (m : ℚ) * (n : ℚ) ^ k))) := by
        have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩
        have := Finset.sum_lt_sum_of_nonempty hm_ne fun j _ => hterm j
        simpa [Finset.sum_const, nsmul_eq_mul] using this
      have hB_le_2l : (B.card : ℚ) ≤ (2 : ℚ) ^ ℓ := by
        have : B.card ≤ (Finset.univ : Finset (Fin ℓ → Bool)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        simpa using (Nat.cast_le (α := ℚ)).mpr this
      have hstep : (m : ℚ) * ((B.card : ℚ) * (denomRest / (2 * (m : ℚ) * (n : ℚ) ^ k))) ≤
          (1 / (2 * (n : ℚ) ^ k)) * (2 : ℚ) ^ (m * ℓ + c_n) := by
        rw [← hdenom_mul]
        have hm_ne0 : (m : ℚ) ≠ 0 := by positivity
        have hnk_pos : (0 : ℚ) < 2 * (n : ℚ) ^ k := by positivity
        have hdn_pos : (0 : ℚ) < denomRest := by unfold denomRest; positivity
        have hlhs : (m : ℚ) * ((B.card : ℚ) * (denomRest / (2 * (m : ℚ) * (n : ℚ) ^ k))) =
            (B.card : ℚ) * (denomRest / (2 * (n : ℚ) ^ k)) := by field_simp
        have hrhs : (1 / (2 * (n : ℚ) ^ k)) * ((2 : ℚ) ^ ℓ * denomRest) =
            (2 : ℚ) ^ ℓ * (denomRest / (2 * (n : ℚ) ^ k)) := by ring
        rw [hlhs, hrhs]
        exact mul_le_mul_of_nonneg_right hB_le_2l (by positivity)
      exact lt_of_le_of_lt hSbad_le (lt_of_lt_of_le hsum_j hstep)
    have hSgood_card : S_good.card = (2 ^ ℓ - B.card) ^ m * 2 ^ c_n := by
      let Bc : Finset (Fin ℓ → Bool) := Finset.univ \ B
      have hBc_card : Bc.card = 2 ^ ℓ - B.card := by
        rw [Finset.card_sdiff]
        simp
      have hEq : S_good =
          (Fintype.piFinset fun _ : Fin m => Bc) ×ˢ (Finset.univ : Finset (Fin c_n → Bool)) := by
        ext ⟨x, r⟩
        simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          and_true, Fintype.mem_piFinset, Bc, Finset.mem_sdiff]
      rw [hEq, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hBc_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    have hgood_gt : 1 / (2 * (n : ℚ) ^ k) < (1 - (B.card : ℚ) / (2 : ℚ) ^ ℓ) ^ m := by
      have hB_le : B.card ≤ 2 ^ ℓ := by
        have := Finset.card_le_card (Finset.subset_univ B)
        simpa using this
      have hgood_div : (S_good.card : ℚ) / (2 : ℚ) ^ (m * ℓ + c_n) =
          (1 - (B.card : ℚ) / (2 : ℚ) ^ ℓ) ^ m := by
        rw [hSgood_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hB_le, Nat.cast_pow,
          Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_div_mul_right _ _ (by positivity)]
        rw [mul_comm m ℓ, pow_mul, ← div_pow]
        congr 1
        rw [sub_div, div_self (by positivity)]
      have hbad_div : (S_bad.card : ℚ) / (2 : ℚ) ^ (m * ℓ + c_n) <
          1 / (2 * (n : ℚ) ^ k) :=
        (div_lt_iff₀ (by positivity)).mpr hSbad_lt
      have htot_le : (S_g.card : ℚ) / (2 : ℚ) ^ (m * ℓ + c_n) ≤
          (S_bad.card : ℚ) / (2 : ℚ) ^ (m * ℓ + c_n) +
          (S_good.card : ℚ) / (2 : ℚ) ^ (m * ℓ + c_n) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hSg_le_sum) (by positivity)
      have hhalf : 1 / (n : ℚ) ^ k = 1 / (2 * (n : ℚ) ^ k) + 1 / (2 * (n : ℚ) ^ k) := by ring
      linarith
    by_contra hge
    push Not at hge
    have hsub_le : 1 - (B.card : ℚ) / (2 : ℚ) ^ ℓ ≤ 1 - 1 / (2 * (ℓ : ℚ) ^ c) := by linarith
    have hsub_nonneg : 0 ≤ 1 - (B.card : ℚ) / (2 : ℚ) ^ ℓ := by
      have hB_le : (B.card : ℚ) ≤ (2 : ℚ) ^ ℓ := by
        have := Finset.card_le_card (Finset.subset_univ B)
        simpa using (Nat.cast_le (α := ℚ)).mpr this
      have : (B.card : ℚ) / (2 : ℚ) ^ ℓ ≤ 1 := (div_le_one (by positivity)).mpr hB_le
      linarith
    have hpow_le1 : (1 - (B.card : ℚ) / (2 : ℚ) ^ ℓ) ^ m ≤
        (1 - 1 / (2 * (ℓ : ℚ) ^ c)) ^ m := pow_le_pow_left₀ hsub_nonneg hsub_le m
    have ha_ge2 : 2 ≤ 2 * ℓ ^ c := by
      have : 1 ≤ ℓ ^ c := Nat.one_le_pow c ℓ hℓ_pos
      omega
    have hpow_lt_half : (1 - 1 / (2 * (ℓ : ℚ) ^ c)) ^ (2 * ℓ ^ c) < 1 / 2 := by
      have := one_sub_inv_pow_lt_half ha_ge2
      simpa using this
    have hpow_lt_2l : (1 - 1 / (2 * (ℓ : ℚ) ^ c)) ^ m < 1 / (2 : ℚ) ^ ℓ := by
      rw [hm_eq, mul_comm ℓ, pow_mul]
      have hbase_nn : 0 ≤ (1 - 1 / (2 * (ℓ : ℚ) ^ c)) ^ (2 * ℓ ^ c) := by
        apply pow_nonneg
        have : 1 / (2 * (ℓ : ℚ) ^ c) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (2 : ℚ) ≤ 2 * (ℓ : ℚ) ^ c := by exact_mod_cast ha_ge2
          linarith
        linarith
      have := pow_lt_pow_left₀ hpow_lt_half hbase_nn (Nat.ne_of_gt hℓ_pos)
      simpa [one_div, inv_pow] using this
    have h2l_le_nk : 1 / (2 : ℚ) ^ ℓ ≤ 1 / (2 * (n : ℚ) ^ k) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast h2l_ge_nk
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    rw [hBne, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
private lemma yao_good_x_fail_bound {c n k : ℕ}
    (f : List Bool → List Bool)
    (invert_g : ℕ × List Bool × List Bool → List Bool)
    (coins_g : Polynomial ℕ) (hn2 : 2 ≤ n)
    (x0 : Fin (ampL (c + 2) n) → Bool) (j0 : Fin (ampM c n))
    (hj0 : 1 / (2 * (ampM c n : ℚ) * (n : ℚ) ^ k) ≤
      (((Finset.univ.filter fun p : (Fin (ampM c n) → (Fin (ampL (c + 2) n) → Bool)) ×
          (Fin (coins_g.eval n) → Bool) =>
        ampG c f (invert_g (n, Yof f p.1, List.ofFn p.2)) = Yof f p.1).filter
          fun p => p.1 j0 = x0).card : ℚ) /
        (2 : ℚ) ^ ((ampM c n - 1) * ampL (c + 2) n + coins_g.eval n)) :
    let ℓ := ampL (c + 2) n
    ((Finset.univ.filter fun r_f : Fin ((ampCoinsF c k coins_g).eval ℓ) → Bool =>
      let y := f (List.ofFn x0)
      f (ampInvertF c k f invert_g coins_g (ℓ, y, List.ofFn r_f)) ≠ y).card : ℚ) <
    (1 / (2 : ℚ) ^ ℓ) * (2 : ℚ) ^ ((ampCoinsF c k coins_g).eval ℓ) := by
  intro ℓ
  let d : ℕ := c + 2
  let e : ℕ := ampE d n
  let m : ℕ := ampM c n
  let n_lo : ℕ := 2 ^ (d * e + 1)
  let n_hi : ℕ := 2 ^ (d * (e + 1) + 1)
  let T : ℕ := (ampTPoly c k).eval ℓ
  let c_max : ℕ := coins_g.eval n_hi
  let sliceLen : ℕ := n_lo + c_max
  let Q : ℕ := 2 * m * n_hi ^ k
  have he_bounds : n_lo ≤ n ∧ n < n_hi := ampE_bounds (d := d) (by omega) hn2
  have hmℓ_eq : m * ℓ = n_lo := ampM_mul_ampL c n
  have hmℓ_le : m * ℓ ≤ n := hmℓ_eq ▸ he_bounds.1
  have hℓ_pos : 0 < ℓ := by unfold ℓ ampL; positivity
  have hm_pos : 0 < m := by unfold m ampM; positivity
  have hQ_ge2 : 2 ≤ Q := by
    have h1 : 1 ≤ n_hi ^ k := Nat.one_le_pow k n_hi (by unfold n_hi; positivity)
    have h3 : 1 ≤ m * n_hi ^ k := Nat.mul_pos hm_pos h1
    unfold Q
    calc 2 = 2 * 1 := by norm_num
      _ ≤ 2 * (m * n_hi ^ k) := Nat.mul_le_mul_left 2 h3
      _ = 2 * m * n_hi ^ k := by ring
  have hT_eq : T = ℓ * Q := by
    unfold T ampTPoly Q m ampM n_hi ℓ ampL
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h1 : 2 ^ ((c + 1) * e + 1) = 2 * (2 ^ e) ^ (c + 1) := by
      rw [← pow_mul, ← pow_succ']; congr 1; ring
    have h2 : 2 ^ (d * (e + 1) + 1) = 2 ^ (c + 3) * (2 ^ e) ^ (c + 2) := by
      unfold d; rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [h1, h2, mul_pow, ← pow_mul]
    have hexp : (2 ^ e) ^ (c + 2 + (c + 2) * k) =
        2 ^ e * (2 ^ e) ^ (c + 1) * (2 ^ e) ^ ((c + 2) * k) := by
      rw [← pow_succ', ← pow_add]
    rw [hexp]; ring
  have hslice_eq : (ampSlicePoly c coins_g).eval ℓ = sliceLen := by
    unfold ampSlicePoly sliceLen n_lo c_max n_hi ℓ ampL d
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_comp]
    have h1 : 2 * (2 ^ e) ^ (c + 2) = 2 ^ ((c + 2) * e + 1) := by
      rw [← pow_mul, ← pow_succ']; congr 1; ring
    have h2 : 2 ^ (c + 3) * (2 ^ e) ^ (c + 2) = 2 ^ ((c + 2) * (e + 1) + 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [h1, h2]
  have hcoinsF_eq : (ampCoinsF c k coins_g).eval ℓ = T * sliceLen := by
    unfold ampCoinsF
    rw [Polynomial.eval_mul, hslice_eq]
  have hcn_le : coins_g.eval n ≤ c_max := poly_eval_mono coins_g (le_of_lt he_bounds.2)
  let S_g : Finset ((Fin m → (Fin ℓ → Bool)) × (Fin (coins_g.eval n) → Bool)) :=
    Finset.univ.filter fun p =>
      ampG c f (invert_g (n, Yof f p.1, List.ofFn p.2)) = Yof f p.1
  let sliceBad : Finset (Fin sliceLen → Bool) :=
    Finset.univ.filter fun s =>
      tryJ f invert_g (f (List.ofFn x0)) ((List.ofFn s).take n_lo)
        ((((List.ofFn s).drop n_lo).take c_max).take (coins_g.eval n)) n ℓ m j0.val = none
  let failR : Finset (Fin ((ampCoinsF c k coins_g).eval ℓ) → Bool) :=
    Finset.univ.filter fun r_f =>
      let y := f (List.ofFn x0)
      f (ampInvertF c k f invert_g coins_g (ℓ, y, List.ofFn r_f)) ≠ y
  have hfailR_card_le : failR.card ≤ sliceBad.card ^ T := by
    let eR : (Fin ((ampCoinsF c k coins_g).eval ℓ) → Bool) ≃
        (Fin T → (Fin sliceLen → Bool)) :=
      (Equiv.arrowCongr (finCongr hcoinsF_eq) (Equiv.refl Bool)).trans (sliceEquiv T sliceLen)
    have hle : failR.card ≤ (Fintype.piFinset fun _ : Fin T => sliceBad).card := by
      refine Finset.card_le_card_of_injOn (fun r => eR r) ?_ (fun _ _ _ _ h => eR.injective h)
      intro r hr
      have hr' : f (ampInvertF c k f invert_g coins_g (ℓ, f (List.ofFn x0), List.ofFn r)) ≠
          f (List.ofFn x0) := (Finset.mem_filter.mp hr).2
      refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun t => ?_)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hℓ_pow : ℓ = 2 ^ Nat.log 2 ℓ := by
        unfold ℓ ampL; rw [Nat.log_pow (by norm_num)]
      have hlog_eq : Nat.log 2 ℓ = e := by
        unfold ℓ ampL; exact Nat.log_pow (by norm_num) e
      have htryT_none : tryAllT f invert_g coins_g (f (List.ofFn x0)) ℓ m n_lo (n_hi - n_lo)
          c_max T (List.ofFn r) = none := by
        by_contra hne
        obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp hne
        have hfx' : f x' = f (List.ofFn x0) := tryAllT_some_eq hx'
        have hinv_eq : ampInvertF c k f invert_g coins_g (ℓ, f (List.ofFn x0), List.ofFn r) =
            x' := by
          unfold ampInvertF
          dsimp only
          rw [if_pos hℓ_pow]
          simp only [hlog_eq]
          change (match tryAllT f invert_g coins_g (f (List.ofFn x0)) ℓ m n_lo (n_hi - n_lo)
              c_max T (List.ofFn r) with | some x' => x' | none => []) = x'
          rw [hx']
        exact hr' (hinv_eq.symm ▸ hfx')
      have htryN := tryAllT_none_imp htryT_none t.isLt
      have htryJ_all := tryAllN_none_imp htryN he_bounds.1 (by omega : n < n_lo + (n_hi - n_lo))
      have htryJ := tryAllJ_none_imp htryJ_all (Nat.zero_le j0.val) (by omega : j0.val < 0 + m)
      have hslice_eq_list :
          ((List.ofFn r).drop (t.val * sliceLen)).take sliceLen = List.ofFn (eR r t) := by
        have hr_cast : List.ofFn r = List.ofFn (r ∘ (finCongr hcoinsF_eq).symm) := by
          apply List.ext_getElem
          · simp [hcoinsF_eq]
          · intro i _ _; simp
        rw [hr_cast]
        exact sliceEquiv_slice (r ∘ (finCongr hcoinsF_eq).symm) t
      simpa [sliceLen, hslice_eq_list] using htryJ
    simpa [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hle
  let sliceGood : Finset (Fin sliceLen → Bool) := Finset.univ \ sliceBad
  have hsliceGood_ge :
      (S_g.filter fun p => p.1 j0 = x0).card * 2 ^ ℓ * 2 ^ (c_max - coins_g.eval n) ≤
        sliceGood.card := by
    have hsl : sliceLen = m * ℓ + c_max := by unfold sliceLen; rw [hmℓ_eq]
    let eS : (Fin sliceLen → Bool) ≃
        ((Fin m → (Fin ℓ → Bool)) × (Fin (coins_g.eval n) → Bool)) ×
          (Fin (c_max - coins_g.eval n) → Bool) :=
      (Equiv.arrowCongr (finCongr hsl) (Equiv.refl Bool)).trans (slicePartsEquiv hcn_le)
    let src := ((S_g.filter fun p => p.1 j0 = x0) ×ˢ
        (Finset.univ : Finset (Fin ℓ → Bool))) ×ˢ
        (Finset.univ : Finset (Fin (c_max - coins_g.eval n) → Bool))
    have hsrc_card : src.card =
        (S_g.filter fun p => p.1 j0 = x0).card * 2 ^ ℓ * 2 ^ (c_max - coins_g.eval n) := by
      simp [src, Finset.card_product]
    rw [← hsrc_card]
    let mkSlice : (((Fin m → (Fin ℓ → Bool)) × (Fin (coins_g.eval n) → Bool)) ×
        (Fin ℓ → Bool)) × (Fin (c_max - coins_g.eval n) → Bool) → (Fin sliceLen → Bool) :=
      fun q => eS.symm ((Function.update q.1.1.1 j0 q.1.2, q.1.1.2), q.2)
    refine Finset.card_le_card_of_injOn mkSlice ?_ ?_
    · intro q hq
      have hq1 := (Finset.mem_product.mp (Finset.mem_product.mp hq).1).1
      have hpS : ampG c f (invert_g (n, Yof f q.1.1.1, List.ofFn q.1.1.2)) = Yof f q.1.1.1 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2
      have hpj0 : q.1.1.1 j0 = x0 := (Finset.mem_filter.mp hq1).2
      refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hbad => ?_⟩)
      have htryNone := (Finset.mem_filter.mp hbad).2
      set s := mkSlice q
      have hs_parts : eS s = ((Function.update q.1.1.1 j0 q.1.2, q.1.1.2), q.2) :=
        eS.apply_symm_apply _
      have hs_cast : List.ofFn s = List.ofFn (s ∘ (finCongr hsl).symm) := by
        apply List.ext_getElem
        · simp [hsl]
        · intro idx _ _; simp
      have hbuildY : buildY f (f (List.ofFn x0)) ((List.ofFn s).take n_lo) ℓ m j0.val =
          Yof f q.1.1.1 := by
        unfold buildY Yof
        congr 1
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        rw [dif_pos hi]
        by_cases hij : i = j0.val
        · rw [if_pos hij]
          have hfin : (⟨i, hi⟩ : Fin m) = j0 := Fin.ext hij
          rw [hfin, hpj0]
        · rw [if_neg hij]
          have hfin : (⟨i, hi⟩ : Fin m) ≠ j0 := fun h => hij (congrArg Fin.val h)
          have hblk := slicePartsEquiv_w_block hcn_le (s ∘ (finCongr hsl).symm) ⟨i, hi⟩
          have hupd : (slicePartsEquiv hcn_le (s ∘ (finCongr hsl).symm)).1.1 ⟨i, hi⟩ =
              q.1.1.1 ⟨i, hi⟩ := by
            have h1 : (slicePartsEquiv hcn_le (s ∘ (finCongr hsl).symm)).1.1 =
                Function.update q.1.1.1 j0 q.1.2 :=
              congrArg (fun u => u.1.1) hs_parts
            rw [h1, Function.update_of_ne hfin]
          rw [← hmℓ_eq, hs_cast, hblk, hupd]
      have hrg_eq : (((List.ofFn s).drop n_lo).take c_max).take (coins_g.eval n) =
          List.ofFn q.1.1.2 := by
        rw [← hmℓ_eq, hs_cast, slicePartsEquiv_rg hcn_le]
        have h1 : (slicePartsEquiv hcn_le (s ∘ (finCongr hsl).symm)).1.2 = q.1.1.2 :=
          congrArg (fun u => u.1.2) hs_parts
        rw [h1]
      set z' := invert_g (n, Yof f q.1.1.1, List.ofFn q.1.1.2)
      obtain ⟨z0, hz0⟩ : ∃ z0 : Fin n → Bool, (splitBitsEquiv hmℓ_le z0).1 = q.1.1.1 :=
        ⟨(splitBitsEquiv hmℓ_le).symm (q.1.1.1, fun _ => false), by simp⟩
      have hampG_eq : ampG c f z' = ampG c f (List.ofFn z0) := by
        rw [ampG_ofFn_eq_Yof f hn2 z0, hz0]
        exact hpS
      have hblocks := ampG_eq_imp_blocks_eq (by simp; omega : 2 ≤ (List.ofFn z0).length) hampG_eq
      have hj0_blk := hblocks.2.2 j0.val (by simpa using j0.isLt)
      have hlen_z0 : (List.ofFn z0).length = n := List.length_ofFn
      rw [hlen_z0] at hj0_blk
      have hfx'_eq : f ((z'.drop (j0.val * ℓ)).take ℓ) = f (List.ofFn x0) := by
        have h1 := splitBitsEquiv_block hmℓ_le z0 j0
        rw [hz0, hpj0] at h1
        simpa [ℓ, h1] using hj0_blk
      unfold tryJ at htryNone
      dsimp only at htryNone
      rw [hbuildY, hrg_eq] at htryNone
      change (if f ((z'.drop (j0.val * ℓ)).take ℓ) = f (List.ofFn x0) then
        some ((z'.drop (j0.val * ℓ)).take ℓ) else none) = none at htryNone
      rw [if_pos hfx'_eq] at htryNone
      cases htryNone
    · intro a ha b hb hab
      have ha1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp ha).1).1).2
      have hb1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hb).1).1).2
      have hinj := eS.symm.injective hab
      have h2 : a.2 = b.2 := congrArg (fun u => u.2) hinj
      have hrg : a.1.1.2 = b.1.1.2 := congrArg (fun u => u.1.2) hinj
      have hupd : Function.update a.1.1.1 j0 a.1.2 = Function.update b.1.1.1 j0 b.1.2 :=
        congrArg (fun u => u.1.1) hinj
      have h12 : a.1.2 = b.1.2 := by
        have := congrFun hupd j0
        simpa using this
      have h111 : a.1.1.1 = b.1.1.1 := by
        funext j
        by_cases hjj : j = j0
        · rw [hjj, ha1, hb1]
        · have := congrFun hupd j
          simpa [Function.update_of_ne hjj] using this
      exact Prod.ext (Prod.ext (Prod.ext h111 hrg) h12) h2
  have hsliceBad_le : (sliceBad.card : ℚ) / (2 : ℚ) ^ sliceLen ≤ 1 - 1 / (Q : ℚ) := by
    have hcard_add : sliceBad.card + sliceGood.card = 2 ^ sliceLen := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ sliceBad)
      have h2 : (Finset.univ : Finset (Fin sliceLen → Bool)).card = 2 ^ sliceLen := by simp
      change sliceGood.card + sliceBad.card = _ at h1
      omega
    let denomRest : ℚ := (2 : ℚ) ^ ((m - 1) * ℓ + coins_g.eval n)
    have hslicePow : (2 : ℚ) ^ sliceLen =
        denomRest * (2 : ℚ) ^ ℓ * (2 : ℚ) ^ (c_max - coins_g.eval n) := by
      unfold denomRest sliceLen
      rw [← hmℓ_eq, ← pow_add, ← pow_add]
      congr 1
      have : (m - 1) * ℓ + ℓ = m * ℓ := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm_pos]
      omega
    have hgood_frac : 1 / (Q : ℚ) ≤ (sliceGood.card : ℚ) / (2 : ℚ) ^ sliceLen := by
      have h1 : 1 / (Q : ℚ) ≤ 1 / (2 * (m : ℚ) * (n : ℚ) ^ k) := by
        apply one_div_le_one_div_of_le (by positivity)
        unfold Q
        exact_mod_cast Nat.mul_le_mul_left (2 * m) (Nat.pow_le_pow_left (le_of_lt he_bounds.2) k)
      have h2 : ((S_g.filter fun p => p.1 j0 = x0).card : ℚ) / denomRest ≤
          (sliceGood.card : ℚ) / (2 : ℚ) ^ sliceLen := by
        rw [hslicePow]
        have hnum : ((S_g.filter fun p => p.1 j0 = x0).card : ℚ) * (2 : ℚ) ^ ℓ *
            (2 : ℚ) ^ (c_max - coins_g.eval n) ≤ (sliceGood.card : ℚ) := by
          exact_mod_cast hsliceGood_ge
        have hpos2 : (0 : ℚ) < denomRest := by unfold denomRest; positivity
        rw [div_le_div_iff₀ hpos2 (by positivity)]
        nlinarith
      exact le_trans h1 (le_trans hj0 h2)
    have hsum_q : (sliceBad.card : ℚ) / (2 : ℚ) ^ sliceLen +
        (sliceGood.card : ℚ) / (2 : ℚ) ^ sliceLen = 1 := by
      rw [← add_div, ← Nat.cast_add, hcard_add, Nat.cast_pow, Nat.cast_ofNat,
        div_self (by positivity)]
    linarith
  have hfail_div : (failR.card : ℚ) / (2 : ℚ) ^ ((ampCoinsF c k coins_g).eval ℓ) <
      1 / (2 : ℚ) ^ ℓ := by
    have h1 : (failR.card : ℚ) / (2 : ℚ) ^ ((ampCoinsF c k coins_g).eval ℓ) ≤
        ((sliceBad.card : ℚ) / (2 : ℚ) ^ sliceLen) ^ T := by
      have hpow : (2 : ℚ) ^ ((ampCoinsF c k coins_g).eval ℓ) = ((2 : ℚ) ^ sliceLen) ^ T := by
        rw [hcoinsF_eq, mul_comm T sliceLen, pow_mul]
      rw [hpow, div_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hfailR_card_le) (by positivity)
    have h2 : ((sliceBad.card : ℚ) / (2 : ℚ) ^ sliceLen) ^ T ≤ (1 - 1 / (Q : ℚ)) ^ T :=
      pow_le_pow_left₀ (by positivity) hsliceBad_le T
    have h3 : (1 - 1 / (Q : ℚ)) ^ T < 1 / (2 : ℚ) ^ ℓ := by
      rw [hT_eq, mul_comm ℓ Q, pow_mul]
      have hbase_nn : 0 ≤ (1 - 1 / (Q : ℚ)) ^ Q := by
        apply pow_nonneg
        have : 1 / (Q : ℚ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (2 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hQ_ge2
          linarith
        linarith
      have hlt := pow_lt_pow_left₀ (one_sub_inv_pow_lt_half hQ_ge2) hbase_nn (Nat.ne_of_gt hℓ_pos)
      simpa [one_div, inv_pow] using hlt
    exact lt_of_le_of_lt (le_trans h1 h2) h3
  exact (div_lt_iff₀ (by positivity)).mp hfail_div
/- ## Main Yao Amplification Counting Theorem -/
theorem yao_amplification_security
    (f : List Bool → List Bool) (c : ℕ) (hc : 1 ≤ c)
    (hweak : ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id invert) →
      ∃ N : ℕ, ∀ n ≥ N,
        1 / (n : ℚ) ^ c ≤
          ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := f (List.ofFn z.1)
            f (invert (n, y, List.ofFn z.2)) ≠ y).card : ℚ) / (2 : ℚ) ^ (n + coins.eval n))
    (invert_g : ℕ × List Bool × List Bool → List Bool) (coins_g : Polynomial ℕ) (k : ℕ)
    (h_if : Nonempty (TM2ComputableInPolyTime enc id (ampInvertF c k f invert_g coins_g))) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins_g.eval n) → Bool) =>
        let y := ampG c f (List.ofFn z.1)
        ampG c f (invert_g (n, y, List.ofFn z.2)) = y).card : ℚ) /
        (2 : ℚ) ^ (n + coins_g.eval n) < 1 / (n : ℚ) ^ k := by
  by_contra h_all
  push Not at h_all
  obtain ⟨N_w, hNw⟩ := hweak (ampInvertF c k f invert_g coins_g) (ampCoinsF c k coins_g) h_if
  set d : ℕ := c + 2
  obtain ⟨E1, hE1⟩ := linear_le_two_pow (k * d) (k * (d + 1) + 1)
  obtain ⟨E2, hE2⟩ := linear_le_two_pow c 1
  set E0 : ℕ := max N_w (max E1 E2)
  set N0 : ℕ := 2 ^ (d * E0 + 1)
  obtain ⟨n, hn_ge, hPg_ge⟩ := h_all N0 (by positivity)
  have hn2 : 2 ≤ n := by
    have h1 : 2 ≤ N0 := by
      have : 1 ≤ d * E0 + 1 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d * E0 + 1) := Nat.pow_le_pow_right (by norm_num) this
    omega
  set e : ℕ := ampE d n
  set ℓ : ℕ := ampL d n
  set m : ℕ := ampM c n
  set n_hi : ℕ := 2 ^ (d * (e + 1) + 1)
  have he_bounds : 2 ^ (d * e + 1) ≤ n ∧ n < n_hi := ampE_bounds (d := d) (by omega) hn2
  have he_ge_E0 : E0 ≤ e := by
    have hlog : d * E0 + 1 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hn_ge
    unfold e ampE
    have h1 : d * E0 ≤ Nat.log 2 n - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hℓ_ge_Nw : N_w ≤ ℓ := by
    have h1 : N_w ≤ e := le_trans (le_max_left _ _) he_ge_E0
    exact le_trans h1 (le_of_lt Nat.lt_two_pow_self)
  have h2pow_ge_nhi : 2 * n_hi ^ k ≤ 2 ^ ℓ := by
    have hlin : k * d * e + (k * (d + 1) + 1) ≤ 2 ^ e :=
      hE1 e (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) he_ge_E0)
    have hexp : 2 * n_hi ^ k = 2 ^ (k * d * e + (k * (d + 1) + 1)) := by
      unfold n_hi; rw [← pow_mul, ← pow_succ']; congr 1; ring
    rw [hexp]; exact Nat.pow_le_pow_right (by norm_num) hlin
  have h2pow_ge_nk : 2 * n ^ k ≤ 2 ^ ℓ :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (le_of_lt he_bounds.2) k)) h2pow_ge_nhi
  have h2pow_ge_lc : 2 * ℓ ^ c ≤ 2 ^ ℓ := by
    have hlin : c * e + 1 ≤ 2 ^ e :=
      hE2 e (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) he_ge_E0)
    have hexp : 2 * ℓ ^ c = 2 ^ (c * e + 1) := by
      unfold ℓ ampL; rw [← pow_mul, ← pow_succ']; congr 1; ring
    rw [hexp]; exact Nat.pow_le_pow_right (by norm_num) hlin
  have hm_eq : m = ℓ * (2 * ℓ ^ c) := by
    unfold m ampM ℓ ampL
    rw [← pow_mul, ← pow_succ', ← pow_add]; congr 1; ring
  have hℓ_pos : 0 < ℓ := by unfold ℓ ampL; positivity
  have hm_pos : 0 < m := by unfold m ampM; positivity
  let S_g : Finset ((Fin m → (Fin ℓ → Bool)) × (Fin (coins_g.eval n) → Bool)) :=
    Finset.univ.filter fun p =>
      ampG c f (invert_g (n, Yof f p.1, List.ofFn p.2)) = Yof f p.1
  have hSg_ge : 1 / (n : ℚ) ^ k ≤ (S_g.card : ℚ) / (2 : ℚ) ^ (m * ℓ + coins_g.eval n) := by
    rw [← yao_block_prob_eq f invert_g hn2]
    exact hPg_ge
  let denomRest : ℚ := (2 : ℚ) ^ ((m - 1) * ℓ + coins_g.eval n)
  let B : Finset (Fin ℓ → Bool) :=
    Finset.univ.filter fun x0 =>
      ∀ j : Fin m, ((S_g.filter fun p => p.1 j = x0).card : ℚ) / denomRest <
        1 / (2 * (m : ℚ) * (n : ℚ) ^ k)
  have hB_bound : (B.card : ℚ) / (2 : ℚ) ^ ℓ < 1 / (2 * (ℓ : ℚ) ^ c) :=
    yao_bad_set_bound S_g (by omega) hℓ_pos hm_pos hm_eq h2pow_ge_nk hSg_ge
  have hweak_ℓ := hNw ℓ hℓ_ge_Nw
  let C_f := (ampCoinsF c k coins_g).eval ℓ
  let failAll : Finset ((Fin ℓ → Bool) × (Fin C_f → Bool)) :=
    Finset.univ.filter fun z =>
      let y := f (List.ofFn z.1)
      f (ampInvertF c k f invert_g coins_g (ℓ, y, List.ofFn z.2)) ≠ y
  have hfailAll_sum : (failAll.card : ℚ) =
      ∑ x0 : Fin ℓ → Bool,
        ((Finset.univ.filter fun r_f : Fin C_f → Bool =>
          let y := f (List.ofFn x0)
          f (ampInvertF c k f invert_g coins_g (ℓ, y, List.ofFn r_f)) ≠ y).card : ℚ) := by
    norm_cast
    have hcard_img : ∀ x0 : Fin ℓ → Bool,
        (Finset.univ.filter fun r_f : Fin C_f → Bool =>
          let y := f (List.ofFn x0)
          f (ampInvertF c k f invert_g coins_g (ℓ, y, List.ofFn r_f)) ≠ y).card =
        ((Finset.univ.filter fun r_f : Fin C_f → Bool =>
          let y := f (List.ofFn x0)
          f (ampInvertF c k f invert_g coins_g (ℓ, y, List.ofFn r_f)) ≠ y).image
          (fun r_f => (x0, r_f))).card := fun x0 =>
      (Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)).symm
    simp_rw [hcard_img]
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨x0, r_f⟩
      simp [failAll]
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun z hza hzb => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hza
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hzb
      exact hab (congrArg Prod.fst hEq).symm
  have hfailAll_lt : (failAll.card : ℚ) < (1 / (ℓ : ℚ) ^ c) * (2 : ℚ) ^ (ℓ + C_f) := by
    have hsplit : (failAll.card : ℚ) =
        (∑ x0 ∈ B, ((Finset.univ.filter fun r_f : Fin C_f → Bool =>
          let y := f (List.ofFn x0)
          f (ampInvertF c k f invert_g coins_g (ℓ, y, List.ofFn r_f)) ≠ y).card : ℚ)) +
        (∑ x0 ∈ Finset.univ \ B, ((Finset.univ.filter fun r_f : Fin C_f → Bool =>
          let y := f (List.ofFn x0)
          f (ampInvertF c k f invert_g coins_g (ℓ, y, List.ofFn r_f)) ≠ y).card : ℚ)) := by
      rw [hfailAll_sum, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    have hB_sum : (∑ x0 ∈ B, ((Finset.univ.filter fun r_f : Fin C_f → Bool =>
          let y := f (List.ofFn x0)
          f (ampInvertF c k f invert_g coins_g (ℓ, y, List.ofFn r_f)) ≠ y).card : ℚ)) ≤
        (B.card : ℚ) * (2 : ℚ) ^ C_f := by
      calc
        _ ≤ ∑ _x0 ∈ B, (2 : ℚ) ^ C_f := by
          refine Finset.sum_le_sum fun x0 _ => ?_
          have := Finset.card_le_card (Finset.subset_univ (Finset.univ.filter fun r_f : Fin C_f → Bool =>
            let y := f (List.ofFn x0)
            f (ampInvertF c k f invert_g coins_g (ℓ, y, List.ofFn r_f)) ≠ y))
          simpa using (Nat.cast_le (α := ℚ)).mpr this
        _ = (B.card : ℚ) * (2 : ℚ) ^ C_f := by simp
    have hBc_sum : (∑ x0 ∈ Finset.univ \ B, ((Finset.univ.filter fun r_f : Fin C_f → Bool =>
          let y := f (List.ofFn x0)
          f (ampInvertF c k f invert_g coins_g (ℓ, y, List.ofFn r_f)) ≠ y).card : ℚ)) ≤
        (2 : ℚ) ^ C_f := by
      calc
        _ ≤ ∑ _x0 ∈ Finset.univ \ B, (1 / (2 : ℚ) ^ ℓ) * (2 : ℚ) ^ C_f := by
          refine Finset.sum_le_sum fun x0 hx0 => ?_
          have hx0_notB : x0 ∉ B := (Finset.mem_sdiff.mp hx0).2
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hx0_notB
          obtain ⟨j0, hj0⟩ := hx0_notB
          exact le_of_lt (yao_good_x_fail_bound f invert_g coins_g hn2 x0 j0 hj0)
        _ = ((Finset.univ \ B).card : ℚ) * ((1 / (2 : ℚ) ^ ℓ) * (2 : ℚ) ^ C_f) := by simp
        _ ≤ (2 : ℚ) ^ ℓ * ((1 / (2 : ℚ) ^ ℓ) * (2 : ℚ) ^ C_f) := by
          have hle : ((Finset.univ \ B).card : ℚ) ≤ (2 : ℚ) ^ ℓ := by
            have := Finset.card_le_card (Finset.subset_univ (Finset.univ \ B))
            simpa using (Nat.cast_le (α := ℚ)).mpr this
          exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (2 : ℚ) ^ C_f := by field_simp
    have hB_strict : (B.card : ℚ) * (2 : ℚ) ^ C_f <
        (1 / (2 * (ℓ : ℚ) ^ c)) * (2 : ℚ) ^ (ℓ + C_f) := by
      rw [pow_add]
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ ℓ)).mp hB_bound
      nlinarith [pow_pos (by norm_num : (0 : ℚ) < 2) C_f]
    have h2l_le_lc : (2 : ℚ) ^ C_f ≤ (1 / (2 * (ℓ : ℚ) ^ c)) * (2 : ℚ) ^ (ℓ + C_f) := by
      rw [pow_add]
      have hle : (2 * (ℓ : ℚ) ^ c) ≤ (2 : ℚ) ^ ℓ := by exact_mod_cast h2pow_ge_lc
      have hpos1 : (0 : ℚ) < 2 * (ℓ : ℚ) ^ c := by positivity
      have hpos2 : (0 : ℚ) < (2 : ℚ) ^ C_f := by positivity
      have : (1 : ℚ) ≤ (1 / (2 * (ℓ : ℚ) ^ c)) * (2 : ℚ) ^ ℓ := by
        rw [one_div, inv_mul_eq_div, one_le_div hpos1]; exact hle
      nlinarith
    have hhalf_lc : (1 / (2 * (ℓ : ℚ) ^ c)) * (2 : ℚ) ^ (ℓ + C_f) +
        (1 / (2 * (ℓ : ℚ) ^ c)) * (2 : ℚ) ^ (ℓ + C_f) =
        (1 / (ℓ : ℚ) ^ c) * (2 : ℚ) ^ (ℓ + C_f) := by ring
    linarith
  have hfail_lt : (failAll.card : ℚ) / (2 : ℚ) ^ (ℓ + C_f) < 1 / (ℓ : ℚ) ^ c :=
    (div_lt_iff₀ (by positivity)).mpr hfailAll_lt
  exact not_lt_of_ge hweak_ℓ hfail_lt
end YaoPartA
end

/-!
Part B:
1. `rIn` reachability helpers and general TM2 output-length bound `tm2_output_length_le`.
2. Poly-time `FinTM2` for `invert0` (`c = 0` case).
3. Poly-time `FinTM2` for `ampG c f` (`1 ≤ c`).
-/
noncomputable section
namespace YaoPartB
open Function (update update_comm update_eq_self update_idem update_of_ne update_self)
open ComplexityTheory Turing YaoPartA
/- ## Reachability helpers (`rIn`) -/
def rIn (tm : FinTM2) (c₁ c₂ : tm.Cfg) (B : ℕ) : Prop :=
  ∃ n ≤ B, (flip bind tm.step)^[n] (some c₁) = some c₂
lemma rIn_zero {tm : FinTM2} (c : tm.Cfg) : rIn tm c c 0 :=
  ⟨0, le_rfl, rfl⟩
lemma rIn_step {tm : FinTM2} {c₁ c₂ : tm.Cfg} (h : tm.step c₁ = some c₂) :
    rIn tm c₁ c₂ 1 :=
  ⟨1, le_rfl, by simp only [Function.iterate_one, flip, Option.bind_some]; exact h⟩
lemma rIn_trans {tm : FinTM2} {c₁ c₂ c₃ : tm.Cfg} {B₁ B₂ : ℕ}
    (h₁ : rIn tm c₁ c₂ B₁) (h₂ : rIn tm c₂ c₃ B₂) :
    rIn tm c₁ c₃ (B₁ + B₂) := by
  rcases h₁ with ⟨n₁, hn₁, he₁⟩
  rcases h₂ with ⟨n₂, hn₂, he₂⟩
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, he₁, he₂]
lemma rIn_mono {tm : FinTM2} {c₁ c₂ : tm.Cfg} {B₁ B₂ : ℕ}
    (h : rIn tm c₁ c₂ B₁) (hle : B₁ ≤ B₂) : rIn tm c₁ c₂ B₂ := by
  rcases h with ⟨n, hn, he⟩
  exact ⟨n, le_trans hn hle, he⟩
lemma rIn_step_trans {tm : FinTM2} {c₁ c₂ c₃ : tm.Cfg} {B : ℕ}
    (h₁ : tm.step c₁ = some c₂) (h₂ : rIn tm c₂ c₃ B) :
    rIn tm c₁ c₃ (B + 1) := by
  have := rIn_trans (rIn_step h₁) h₂
  rwa [Nat.add_comm] at this
/- ## General TM2 output-length bound -/
def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ s => stmtPushes s + 1
  | .peek _ _ s => stmtPushes s
  | .pop _ _ s => stmtPushes s
  | .branch _ s₁ s₂ => max (stmtPushes s₁) (stmtPushes s₂)
  | .goto _ => 0
  | .halt => 0
  | .load _ s => stmtPushes s
private lemma stepAux_len_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k₀ : K) :
    ((TM2.stepAux s v S).stk k₀).length ≤ (S k₀).length + stmtPushes s := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [TM2.stepAux, stmtPushes]
    refine le_trans (ih _ _) ?_
    by_cases h : k₀ = k
    · subst h; simp only [update_self, List.length_cons]; omega
    · simp only [update_of_ne h]; omega
  | peek k f s ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ _
  | pop k f s ih =>
    simp only [TM2.stepAux, stmtPushes]
    refine le_trans (ih _ _) ?_
    by_cases h : k₀ = k
    · subst h; cases S k₀ <;> simp only [update_self, List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] <;> omega
    · simp only [update_of_ne h]; omega
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    by_cases h : f v
    · simp only [cond_true, h]
      exact le_trans (ih₁ _ _) (by omega)
    · simp only [cond_false, h]
      exact le_trans (ih₂ _ _) (by omega)
  | goto _ =>
    simp [TM2.stepAux, stmtPushes]
  | halt =>
    simp [TM2.stepAux, stmtPushes]
  | load _ s ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ _
def tmMaxPush (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  (Finset.univ : Finset tm.Λ).sup (fun q => stmtPushes (tm.m q))
private lemma iterate_step_len_le {tm : FinTM2} :
    ∀ (n : ℕ) (cfg₁ cfg₂ : tm.Cfg),
      (flip bind tm.step)^[n] (some cfg₁) = some cfg₂ →
      ∀ k : tm.K, (cfg₂.stk k).length ≤ (cfg₁.stk k).length + tmMaxPush tm * n
  | 0, cfg₁, cfg₂, h, k => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; simp
  | n + 1, cfg₁, cfg₂, h, k => by
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step cfg₁) = some cfg₂ at h
    cases hs : tm.step cfg₁ with
    | none =>
      rw [hs] at h
      have hnone : ∀ m, (flip bind tm.step)^[m] none = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hnone] at h; cases h
    | some cfg' =>
      rw [hs] at h
      have hrec := iterate_step_len_le n cfg' cfg₂ h k
      have h1 : (cfg'.stk k).length ≤ (cfg₁.stk k).length + tmMaxPush tm := by
        rcases cfg₁ with ⟨l₁, v₁, S₁⟩
        cases l₁ with
        | none => simp [FinTM2.step, TM2.step] at hs
        | some q =>
          simp only [FinTM2.step, TM2.step] at hs
          injection hs with hs
          subst hs
          let := tm.ΛFin
          have hle : stmtPushes (tm.m q) ≤ tmMaxPush tm :=
            Finset.le_sup (f := fun q => stmtPushes (tm.m q)) (Finset.mem_univ q)
          have hst := @stepAux_len_le tm.K tm.decidableEqK tm.Γ tm.Λ tm.σ (tm.m q) v₁ S₁ k
          exact le_trans hst (Nat.add_le_add_left hle _)
      calc
        (cfg₂.stk k).length ≤ (cfg'.stk k).length + tmMaxPush tm * n := hrec
        _ ≤ (cfg₁.stk k).length + tmMaxPush tm + tmMaxPush tm * n := by omega
        _ = (cfg₁.stk k).length + tmMaxPush tm * (n + 1) := by ring
lemma tm2_output_length_le {α β Γα Γβ : Type} {ea : α → List Γα} {eb : β → List Γβ} {fn : α → β}
    (M : TM2ComputableInPolyTime ea eb fn) (a : α) :
    (eb (fn a)).length ≤ (ea a).length + tmMaxPush M.tm * M.time.eval (ea a).length := by
  obtain ⟨⟨n, hn⟩, htime⟩ := M.outputsFun a
  have hlen := iterate_step_len_le n _ _ hn M.tm.k₁
  have hout : ((haltList M.tm ((eb (fn a)).map M.outputAlphabet.invFun)).stk M.tm.k₁).length =
      (eb (fn a)).length := by
    simp [haltList]
  have hin : ((initList M.tm ((ea a).map M.inputAlphabet.invFun)).stk M.tm.k₁).length ≤
      (ea a).length := by
    have hgen : ∀ k : M.tm.K,
        ((initList M.tm ((ea a).map M.inputAlphabet.invFun)).stk k).length ≤ (ea a).length := by
      intro k; by_cases hk : k = M.tm.k₀
      · subst hk; simp [initList]
      · simp [initList, hk]
    exact hgen M.tm.k₁
  rw [hout] at hlen
  change n ≤ M.time.eval (ea a).length at htime
  have hmul : tmMaxPush M.tm * n ≤ tmMaxPush M.tm * M.time.eval (ea a).length :=
    Nat.mul_le_mul_left _ htime
  omega
/- ## Poly-time TM2 for `invert0` (`c = 0`) -/
private abbrev invert0Γ : Fin 2 → Type
  | ⟨0, _⟩ => Option Bool
  | ⟨1, _⟩ => Bool
private def invert0TM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ := invert0Γ
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  Λ := Fin 2
  main := 0
  σ := Option (Option Bool)
  initialState := none
  m := fun q =>
    match q with
    | ⟨0, _⟩ =>
      TM2.Stmt.pop (0 : Fin 2) (fun _ o => o)
        (TM2.Stmt.branch (fun s => s == some (some true))
          (TM2.Stmt.push (1 : Fin 2) (fun _ => false) (TM2.Stmt.goto fun _ => 0))
          (TM2.Stmt.branch (fun s => s.isSome)
            (TM2.Stmt.goto fun _ => 1)
            TM2.Stmt.halt))
    | ⟨1, _⟩ =>
      TM2.Stmt.pop (0 : Fin 2) (fun _ o => o)
        (TM2.Stmt.branch (fun s => s.isSome)
          (TM2.Stmt.goto fun _ => 1)
          TM2.Stmt.halt)
private lemma invert0TM_drain (rest : List (Option Bool)) (out : List Bool) (v : Option (Option Bool)) :
    rIn invert0TM
      ⟨some (1 : Fin 2), v, fun k => match k with | ⟨0, _⟩ => rest | ⟨1, _⟩ => out⟩
      (haltList invert0TM out) (rest.length + 1) := by
  induction rest generalizing v with
  | nil =>
    refine rIn_step ?_
    change some (TM2.stepAux (invert0TM.m (1 : Fin 2)) v _) = _
    simp only [invert0TM, TM2.stepAux, haltList]
    simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1; congr 1; funext k; fin_cases k <;> simp [update] <;> rfl
  | cons a tl ih =>
    have hstep : invert0TM.step
        ⟨some (1 : Fin 2), v, fun k => match k with | ⟨0, _⟩ => a :: tl | ⟨1, _⟩ => out⟩ =
        some ⟨some (1 : Fin 2), some a, fun k => match k with | ⟨0, _⟩ => tl | ⟨1, _⟩ => out⟩ := by
      change some (TM2.stepAux (invert0TM.m (1 : Fin 2)) v _) = _
      simp only [invert0TM, TM2.stepAux]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      congr 1; congr 1; funext k; fin_cases k <;> simp [update]
    exact rIn_step_trans hstep (ih (some a))
private lemma invert0TM_readN (n : ℕ) (tail : List (Option Bool)) (out : List Bool)
    (v : Option (Option Bool)) :
    rIn invert0TM
      ⟨some (0 : Fin 2), v, fun k => match k with
        | ⟨0, _⟩ => List.replicate n (some true) ++ [none] ++ tail
        | ⟨1, _⟩ => out⟩
      (haltList invert0TM (List.replicate n false ++ out)) (n + tail.length + 2) := by
  induction n generalizing out v with
  | zero =>
    have hstep : invert0TM.step
        ⟨some (0 : Fin 2), v, fun k => match k with
          | ⟨0, _⟩ => none :: tail
          | ⟨1, _⟩ => out⟩ =
        some ⟨some (1 : Fin 2), some none, fun k => match k with | ⟨0, _⟩ => tail | ⟨1, _⟩ => out⟩ := by
      change some (TM2.stepAux (invert0TM.m (0 : Fin 2)) v _) = _
      simp only [invert0TM, TM2.stepAux]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
        show (some (none : Option Bool) == some (some true)) = false by decide, cond_false]
      congr 1; congr 1; funext k; fin_cases k <;> simp [update]
    have h1 := rIn_step_trans hstep (invert0TM_drain tail out (some none))
    exact rIn_mono h1 (by omega)
  | succ n ih =>
    have hstep : invert0TM.step
        ⟨some (0 : Fin 2), v, fun k => match k with
          | ⟨0, _⟩ => some true :: (List.replicate n (some true) ++ [none] ++ tail)
          | ⟨1, _⟩ => out⟩ =
        some ⟨some (0 : Fin 2), some (some true), fun k => match k with
          | ⟨0, _⟩ => List.replicate n (some true) ++ [none] ++ tail
          | ⟨1, _⟩ => false :: out⟩ := by
      change some (TM2.stepAux (invert0TM.m (0 : Fin 2)) v _) = _
      simp only [invert0TM, TM2.stepAux]
      simp only [List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
      congr 1; congr 1; funext k; fin_cases k <;> simp [update]
    have h1 := rIn_step_trans hstep (ih (false :: out) (some (some true)))
    have hrep : List.replicate n false ++ false :: out = List.replicate (n + 1) false ++ out := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep] at h1
    exact rIn_mono h1 (by omega)
theorem invert0_poly : Nonempty (TM2ComputableInPolyTime enc id invert0) := by
  refine ⟨{
    tm := invert0TM
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun ⟨n, y, r⟩ => ?_
  }⟩
  have h := invert0TM_readN n (y.map some ++ [none] ++ r.map some) [] none
  have hinit : initList invert0TM ((enc (n, y, r)).map (Equiv.refl _).symm) =
      ⟨some (0 : Fin 2), none, fun k => match k with
        | ⟨0, _⟩ => List.replicate n (some true) ++ [none] ++ (y.map some ++ [none] ++ r.map some)
        | ⟨1, _⟩ => []⟩ := by
    simp only [initList, invert0TM, enc, Equiv.refl_symm, Equiv.refl_apply, List.map_id',
      List.append_assoc]
    congr 1; funext k; fin_cases k <;> simp [update] <;> rfl
  have hlen : n + (y.map some ++ [none] ++ r.map some).length + 2 ≤
      (Polynomial.X + Polynomial.C 2).eval (enc (n, y, r)).length := by
    simp [enc, List.length_append]
  rw [List.append_nil] at h
  have hmono : rIn invert0TM
      (initList invert0TM (List.map (Equiv.refl (invert0TM.Γ invert0TM.k₀)).invFun (enc (n, y, r))))
      (haltList invert0TM (List.map (Equiv.refl (invert0TM.Γ invert0TM.k₁)).invFun (invert0 (n, y, r))))
      ((Polynomial.X + Polynomial.C 2).eval (enc (n, y, r)).length) := by
    have h1 : List.map (Equiv.refl (invert0TM.Γ invert0TM.k₀)).invFun (enc (n, y, r)) =
        List.map (⇑(Equiv.refl (invert0TM.Γ invert0TM.k₀)).symm) (enc (n, y, r)) := rfl
    have h2 : List.map (Equiv.refl (invert0TM.Γ invert0TM.k₁)).invFun (invert0 (n, y, r)) =
        invert0 (n, y, r) := List.map_id _
    rw [h1, h2, hinit]
    exact rIn_mono h hlen
  exact ⟨⟨Classical.choose hmono, (Classical.choose_spec hmono).2⟩, (Classical.choose_spec hmono).1⟩
/- ## Poly-time TM2 for `ampG c f` -/
private inductive AuxKG
  | io | zTmp | zBuf | nStk | nTmp | lStk | lTmp | mStk | mTmp | pStk | candStk | candTmp | outRev
  deriving DecidableEq
private def auxKGEquiv : AuxKG ≃ Fin 13 where
  toFun
    | .io => 0 | .zTmp => 1 | .zBuf => 2 | .nStk => 3 | .nTmp => 4
    | .lStk => 5 | .lTmp => 6 | .mStk => 7 | .mTmp => 8 | .pStk => 9
    | .candStk => 10 | .candTmp => 11 | .outRev => 12
  invFun
    | ⟨0, _⟩ => .io | ⟨1, _⟩ => .zTmp | ⟨2, _⟩ => .zBuf | ⟨3, _⟩ => .nStk | ⟨4, _⟩ => .nTmp
    | ⟨5, _⟩ => .lStk | ⟨6, _⟩ => .lTmp | ⟨7, _⟩ => .mStk | ⟨8, _⟩ => .mTmp | ⟨9, _⟩ => .pStk
    | ⟨10, _⟩ => .candStk | ⟨11, _⟩ => .candTmp | ⟨12, _⟩ => .outRev
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
private instance : Fintype AuxKG := Fintype.ofEquiv (Fin 13) auxKGEquiv.symm
private abbrev auxGG : AuxKG → Type
  | .io | .zTmp | .zBuf | .outRev => Bool
  | _ => Unit
private inductive CtrlΛG (c : ℕ)
  | readIO | revZ | checkGe2 | checkGe2b | restoreNInit
  | copyPToCand | restoreP
  | dblCand (i : Fin (c + 2)) | moveCand (i : Fin (c + 2))
  | cmpCandN | cmpCandNb | cmpRestoreTrue | clearPForStep | moveCandTmpToP
  | dblL | moveL
  | dblM (i : Fin (c + 1)) | moveM (i : Fin (c + 1))
  | mainLoop | loadBlock | loadBlockBit | restoreL | pushToMf | afterMf
  | clearAux (j : Fin 11) | revOut
  deriving DecidableEq
private def ctrlΛGEquiv (c : ℕ) :
    CtrlΛG c ≃ Fin 21 ⊕ Fin (c + 2) ⊕ Fin (c + 2) ⊕ Fin (c + 1) ⊕ Fin (c + 1) ⊕ Fin 11 where
  toFun
    | .readIO => Sum.inl 0
    | .revZ => Sum.inl 1
    | .checkGe2 => Sum.inl 2
    | .checkGe2b => Sum.inl 3
    | .restoreNInit => Sum.inl 4
    | .copyPToCand => Sum.inl 5
    | .restoreP => Sum.inl 6
    | .cmpCandN => Sum.inl 7
    | .cmpCandNb => Sum.inl 8
    | .cmpRestoreTrue => Sum.inl 9
    | .clearPForStep => Sum.inl 10
    | .moveCandTmpToP => Sum.inl 11
    | .dblL => Sum.inl 12
    | .moveL => Sum.inl 13
    | .mainLoop => Sum.inl 14
    | .loadBlock => Sum.inl 15
    | .loadBlockBit => Sum.inl 16
    | .restoreL => Sum.inl 17
    | .pushToMf => Sum.inl 18
    | .afterMf => Sum.inl 19
    | .revOut => Sum.inl 20
    | .dblCand i => Sum.inr (Sum.inl i)
    | .moveCand i => Sum.inr (Sum.inr (Sum.inl i))
    | .dblM i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .moveM i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | .clearAux j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))
  invFun
    | Sum.inl ⟨0, _⟩ => .readIO
    | Sum.inl ⟨1, _⟩ => .revZ
    | Sum.inl ⟨2, _⟩ => .checkGe2
    | Sum.inl ⟨3, _⟩ => .checkGe2b
    | Sum.inl ⟨4, _⟩ => .restoreNInit
    | Sum.inl ⟨5, _⟩ => .copyPToCand
    | Sum.inl ⟨6, _⟩ => .restoreP
    | Sum.inl ⟨7, _⟩ => .cmpCandN
    | Sum.inl ⟨8, _⟩ => .cmpCandNb
    | Sum.inl ⟨9, _⟩ => .cmpRestoreTrue
    | Sum.inl ⟨10, _⟩ => .clearPForStep
    | Sum.inl ⟨11, _⟩ => .moveCandTmpToP
    | Sum.inl ⟨12, _⟩ => .dblL
    | Sum.inl ⟨13, _⟩ => .moveL
    | Sum.inl ⟨14, _⟩ => .mainLoop
    | Sum.inl ⟨15, _⟩ => .loadBlock
    | Sum.inl ⟨16, _⟩ => .loadBlockBit
    | Sum.inl ⟨17, _⟩ => .restoreL
    | Sum.inl ⟨18, _⟩ => .pushToMf
    | Sum.inl ⟨19, _⟩ => .afterMf
    | Sum.inl ⟨20, _⟩ => .revOut
    | Sum.inl ⟨n + 21, h⟩ => absurd h (by omega)
    | Sum.inr (Sum.inl i) => .dblCand i
    | Sum.inr (Sum.inr (Sum.inl i)) => .moveCand i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .dblM i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .moveM i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) => .clearAux j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | b | b | b | b | b
    · fin_cases a <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
private instance (c : ℕ) : Fintype (CtrlΛG c) :=
  Fintype.ofEquiv _ (ctrlΛGEquiv c).symm
private def clearAuxKey : Fin 11 → AuxKG
  | ⟨0, _⟩ => .zTmp | ⟨1, _⟩ => .zBuf | ⟨2, _⟩ => .nStk | ⟨3, _⟩ => .nTmp
  | ⟨4, _⟩ => .lStk | ⟨5, _⟩ => .lTmp | ⟨6, _⟩ => .mStk | ⟨7, _⟩ => .mTmp
  | ⟨8, _⟩ => .pStk | ⟨9, _⟩ => .candStk | ⟨10, _⟩ => .candTmp
private structure GCtx where
  c : ℕ
  f : List Bool → List Bool
  M : TM2ComputableInPolyTime id id f
namespace GCtx
variable (C : GCtx)
abbrev KN : Type := AuxKG ⊕ C.M.tm.K
abbrev GN : C.KN → Type
  | Sum.inl k => auxGG k
  | Sum.inr k => C.M.tm.Γ k
abbrev ΛN : Type := CtrlΛG C.c ⊕ C.M.tm.Λ
abbrev σN : Type := Option Bool × C.M.tm.σ
def empSub : ∀ k : C.M.tm.K, List (C.M.tm.Γ k) := fun _ => []
def mkStk (io zTmp zBuf : List Bool) (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit)
    (outRev : List Bool) (sub : ∀ k : C.M.tm.K, List (C.M.tm.Γ k)) :
    ∀ k : C.KN, List (C.GN k)
  | Sum.inl .io => io
  | Sum.inl .zTmp => zTmp
  | Sum.inl .zBuf => zBuf
  | Sum.inl .nStk => nStk
  | Sum.inl .nTmp => nTmp
  | Sum.inl .lStk => lStk
  | Sum.inl .lTmp => lTmp
  | Sum.inl .mStk => mStk
  | Sum.inl .mTmp => mTmp
  | Sum.inl .pStk => pStk
  | Sum.inl .candStk => candStk
  | Sum.inl .candTmp => candTmp
  | Sum.inl .outRev => outRev
  | Sum.inr k => sub k
def liftStmt : TM2.Stmt C.M.tm.Γ C.M.tm.Λ C.M.tm.σ → TM2.Stmt C.GN C.ΛN C.σN
  | .push k f s => .push (Sum.inr k) (fun v => f v.2) (liftStmt s)
  | .peek k f s => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (liftStmt s)
  | .pop k f s => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (liftStmt s)
  | .branch f s₁ s₂ => .branch (fun v => f v.2) (liftStmt s₁) (liftStmt s₂)
  | .goto f => .goto (fun v => Sum.inr (f v.2))
  | .halt => .goto (fun _ => Sum.inl .afterMf)
  | .load f s => .load (fun v => (v.1, f v.2)) (liftStmt s)
def ctrlStmt : CtrlΛG C.c → TM2.Stmt C.GN C.ΛN C.σN
  | .readIO =>
    .pop (Sum.inl .io) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .zTmp) (fun v => v.1.getD false)
          (.push (Sum.inl .nStk) (fun _ => ()) (.goto fun _ => Sum.inl .readIO)))
        (.push (Sum.inl .lStk) (fun _ => ())
          (.push (Sum.inl .mStk) (fun _ => ())
            (.push (Sum.inl .mStk) (fun _ => ())
              (.push (Sum.inl .pStk) (fun _ => ())
                (.push (Sum.inl .pStk) (fun _ => ())
                  (.goto fun _ => Sum.inl .revZ)))))))
  | .revZ =>
    .pop (Sum.inl .zTmp) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .zBuf) (fun v => v.1.getD false) (.goto fun _ => Sum.inl .revZ))
        (.goto fun _ => Sum.inl .checkGe2))
  | .checkGe2 =>
    .pop (Sum.inl .nStk) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .nTmp) (fun _ => ()) (.goto fun _ => Sum.inl .checkGe2b))
        (.goto fun _ => Sum.inl (.clearAux 0)))
  | .checkGe2b =>
    .pop (Sum.inl .nStk) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .nTmp) (fun _ => ()) (.goto fun _ => Sum.inl .restoreNInit))
        (.goto fun _ => Sum.inl (.clearAux 0)))
  | .restoreNInit =>
    .pop (Sum.inl .nTmp) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .nStk) (fun _ => ()) (.goto fun _ => Sum.inl .restoreNInit))
        (.goto fun _ => Sum.inl .copyPToCand))
  | .copyPToCand =>
    .pop (Sum.inl .pStk) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .candStk) (fun _ => ())
          (.push (Sum.inl .candTmp) (fun _ => ()) (.goto fun _ => Sum.inl .copyPToCand)))
        (.goto fun _ => Sum.inl .restoreP))
  | .restoreP =>
    .pop (Sum.inl .candTmp) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .pStk) (fun _ => ()) (.goto fun _ => Sum.inl .restoreP))
        (.goto fun _ => Sum.inl (.dblCand ⟨0, by omega⟩)))
  | .dblCand i =>
    .pop (Sum.inl .candStk) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .candTmp) (fun _ => ())
          (.push (Sum.inl .candTmp) (fun _ => ()) (.goto fun _ => Sum.inl (.dblCand i))))
        (.goto fun _ => Sum.inl (.moveCand i)))
  | .moveCand i =>
    .pop (Sum.inl .candTmp) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .candStk) (fun _ => ()) (.goto fun _ => Sum.inl (.moveCand i)))
        (.goto fun _ =>
          if h : i.val + 1 < C.c + 2 then Sum.inl (.dblCand ⟨i.val + 1, h⟩)
          else Sum.inl .cmpCandN))
  | .cmpCandN =>
    .pop (Sum.inl .candStk) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .candTmp) (fun _ => ()) (.goto fun _ => Sum.inl .cmpCandNb))
        (.goto fun _ => Sum.inl .cmpRestoreTrue))
  | .cmpCandNb =>
    .pop (Sum.inl .nStk) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .nTmp) (fun _ => ()) (.goto fun _ => Sum.inl .cmpCandN))
        (.goto fun _ => Sum.inl .mainLoop))
  | .cmpRestoreTrue =>
    .pop (Sum.inl .nTmp) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .nStk) (fun _ => ()) (.goto fun _ => Sum.inl .cmpRestoreTrue))
        (.goto fun _ => Sum.inl .clearPForStep))
  | .clearPForStep =>
    .pop (Sum.inl .pStk) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.goto fun _ => Sum.inl .clearPForStep)
        (.goto fun _ => Sum.inl .moveCandTmpToP))
  | .moveCandTmpToP =>
    .pop (Sum.inl .candTmp) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .pStk) (fun _ => ()) (.goto fun _ => Sum.inl .moveCandTmpToP))
        (.goto fun _ => Sum.inl .dblL))
  | .dblL =>
    .pop (Sum.inl .lStk) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .lTmp) (fun _ => ())
          (.push (Sum.inl .lTmp) (fun _ => ()) (.goto fun _ => Sum.inl .dblL)))
        (.goto fun _ => Sum.inl .moveL))
  | .moveL =>
    .pop (Sum.inl .lTmp) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .lStk) (fun _ => ()) (.goto fun _ => Sum.inl .moveL))
        (.goto fun _ => Sum.inl (.dblM ⟨0, by omega⟩)))
  | .dblM i =>
    .pop (Sum.inl .mStk) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .mTmp) (fun _ => ())
          (.push (Sum.inl .mTmp) (fun _ => ()) (.goto fun _ => Sum.inl (.dblM i))))
        (.goto fun _ => Sum.inl (.moveM i)))
  | .moveM i =>
    .pop (Sum.inl .mTmp) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .mStk) (fun _ => ()) (.goto fun _ => Sum.inl (.moveM i)))
        (.goto fun _ =>
          if h : i.val + 1 < C.c + 1 then Sum.inl (.dblM ⟨i.val + 1, h⟩)
          else Sum.inl .copyPToCand))
  | .mainLoop =>
    .pop (Sum.inl .mStk) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.goto fun _ => Sum.inl .loadBlock)
        (.goto fun _ => Sum.inl (.clearAux 0)))
  | .loadBlock =>
    .pop (Sum.inl .lStk) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .lTmp) (fun _ => ()) (.goto fun _ => Sum.inl .loadBlockBit))
        (.goto fun _ => Sum.inl .restoreL))
  | .loadBlockBit =>
    .pop (Sum.inl .zBuf) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .zTmp) (fun v => v.1.getD false) (.goto fun _ => Sum.inl .loadBlock))
        (.goto fun _ => Sum.inl .loadBlock))
  | .restoreL =>
    .pop (Sum.inl .lTmp) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .lStk) (fun _ => ()) (.goto fun _ => Sum.inl .restoreL))
        (.goto fun _ => Sum.inl .pushToMf))
  | .pushToMf =>
    .pop (Sum.inl .zTmp) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr C.M.tm.k₀) (fun v => C.M.inputAlphabet.symm (v.1.getD false))
          (.goto fun _ => Sum.inl .pushToMf))
        (.load (fun _ => (none, C.M.tm.initialState)) (.goto fun _ => Sum.inr C.M.tm.main)))
  | .afterMf =>
    .pop (Sum.inr C.M.tm.k₁) (fun v o => (o.map C.M.outputAlphabet, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .outRev) (fun _ => true)
          (.push (Sum.inl .outRev) (fun v => v.1.getD false)
            (.goto fun _ => Sum.inl .afterMf)))
        (.push (Sum.inl .outRev) (fun _ => false)
          (.goto fun _ => Sum.inl .mainLoop)))
  | .clearAux j =>
    .pop (Sum.inl (clearAuxKey j)) (fun v o => (o.map fun _ => true, v.2))
      (.branch (fun v => v.1.isSome)
        (.goto fun _ => Sum.inl (.clearAux j))
        (.goto fun _ =>
          if h : j.val + 1 < 11 then Sum.inl (.clearAux ⟨j.val + 1, h⟩)
          else Sum.inl .revOut))
  | .revOut =>
    .pop (Sum.inl .outRev) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl .io) (fun v => v.1.getD false) (.goto fun _ => Sum.inl .revOut))
        (.load (fun _ => (none, C.M.tm.initialState)) .halt))
def N : FinTM2 :=
  letI : Fintype C.M.tm.K := C.M.tm.kFin
  letI : Fintype C.M.tm.Λ := C.M.tm.ΛFin
  letI : Fintype C.M.tm.σ := C.M.tm.σFin
  { K := C.KN
    k₀ := Sum.inl .io
    k₁ := Sum.inl .io
    Γ := C.GN
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    Λ := C.ΛN
    main := Sum.inl .readIO
    σ := C.σN
    initialState := (none, C.M.tm.initialState)
    m := Sum.elim C.ctrlStmt (fun q => C.liftStmt (C.M.tm.m q)) }
/- ### Stack update simp lemmas -/
@[local simp] lemma upd_io {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .io))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .io) v =
    C.mkStk v zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_zTmp {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .zTmp))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .zTmp) v =
    C.mkStk io v zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_zBuf {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .zBuf))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .zBuf) v =
    C.mkStk io zTmp v nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_nStk {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .nStk))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .nStk) v =
    C.mkStk io zTmp zBuf v nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_nTmp {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .nTmp))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .nTmp) v =
    C.mkStk io zTmp zBuf nStk v lStk lTmp mStk mTmp pStk candStk candTmp outRev sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_lStk {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .lStk))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .lStk) v =
    C.mkStk io zTmp zBuf nStk nTmp v lTmp mStk mTmp pStk candStk candTmp outRev sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_lTmp {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .lTmp))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .lTmp) v =
    C.mkStk io zTmp zBuf nStk nTmp lStk v mStk mTmp pStk candStk candTmp outRev sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_mStk {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .mStk))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .mStk) v =
    C.mkStk io zTmp zBuf nStk nTmp lStk lTmp v mTmp pStk candStk candTmp outRev sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_mTmp {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .mTmp))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .mTmp) v =
    C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk v pStk candStk candTmp outRev sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_pStk {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .pStk))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .pStk) v =
    C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp v candStk candTmp outRev sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_candStk {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .candStk))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .candStk) v =
    C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk v candTmp outRev sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_candTmp {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .candTmp))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .candTmp) v =
    C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk v outRev sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_outRev {_ : DecidableEq C.KN} (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (sub : ∀ k, List (C.M.tm.Γ k)) (v : List (C.GN (Sum.inl .outRev))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inl .outRev) v =
    C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp v sub := by
  funext k; rcases k with ak | k'
  · cases ak <;> first | exact update_self _ _ _ | exact update_of_ne (by intro h; injection h with h; cases h) _ _
  · exact update_of_ne (by intro h; cases h) _ _
@[local simp] lemma upd_sub {_ : DecidableEq C.KN} {_ : DecidableEq C.M.tm.K}
    (io zTmp zBuf : List Bool) (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit)
    (outRev : List Bool) (sub : ∀ k, List (C.M.tm.Γ k)) (k₀ : C.M.tm.K)
    (v : List (C.GN (Sum.inr k₀))) :
    update (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub)
      (Sum.inr k₀) v =
    C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev
      (update sub k₀ v) := by
  funext k; rcases k with ak | k'
  · rw [update_of_ne (by intro h; cases h)]; cases ak <;> rfl
  · by_cases h : k' = k₀
    · subst h; rw [update_self]; simp only [mkStk]; rw [update_self]
    · rw [update_of_ne (by intro he; injection he with he; exact h he)]
      simp only [mkStk]; rw [update_of_ne h]
lemma step_cfg (q : CtrlΛG C.c) (v : C.σN) (S : ∀ k : C.KN, List (C.GN k)) :
    C.N.step ⟨some (Sum.inl q), v, S⟩ = some (TM2.stepAux (C.ctrlStmt q) v S) := rfl
/- ### Sub-machine lifting for `M_f` -/
def liftCfg (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (c : C.M.tm.Cfg) : C.N.Cfg :=
  ⟨c.l.map Sum.inr, (none, c.var),
    C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev c.stk⟩
lemma stepAux_lift (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool)
    (s : TM2.Stmt C.M.tm.Γ C.M.tm.Λ C.M.tm.σ) (b : Option Bool) (v : C.M.tm.σ)
    (sub : ∀ k, List (C.M.tm.Γ k)) :
    let res := TM2.stepAux s v sub
    TM2.stepAux (C.liftStmt s) (b, v)
      (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub) =
    ⟨res.l.elim (some (Sum.inl .afterMf)) (fun q => some (Sum.inr q)), (b, res.var),
      C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev res.stk⟩ := by
  induction s generalizing b v sub with
  | push k f s ih =>
    simp only [liftStmt, TM2.stepAux, upd_sub]
    exact ih b v _
  | peek k f s ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    exact ih b _ sub
  | pop k f s ih =>
    simp only [liftStmt, TM2.stepAux, mkStk, upd_sub]
    exact ih b _ _
  | branch f s₁ s₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ b v sub
    · exact ih₁ b v sub
  | goto f =>
    simp [liftStmt, TM2.stepAux]
  | halt =>
    simp [liftStmt, TM2.stepAux]
  | load f s ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih b _ sub
lemma iterate_lift_to_halt (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool) :
    ∀ (t : ℕ) (c₁ : C.M.tm.Cfg) (v₂ : C.M.tm.σ) (sub₂ : ∀ k, List (C.M.tm.Γ k)),
      c₁.l.isSome →
      (flip bind C.M.tm.step)^[t] (some c₁) = some ⟨none, v₂, sub₂⟩ →
      (flip bind C.N.step)^[t]
        (some (C.liftCfg io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev c₁)) =
      some ⟨some (Sum.inl .afterMf), (none, v₂),
        C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev sub₂⟩ := by
  intro t
  induction t with
  | zero =>
    intro c₁ v₂ sub₂ hl₁ h
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    rcases c₁ with ⟨l₁, v₁, S₁⟩
    cases h
    simp at hl₁
  | succ t ih =>
    intro c₁ v₂ sub₂ hl₁ h
    rw [Function.iterate_succ_apply] at h
    change (flip bind C.M.tm.step)^[t] (C.M.tm.step c₁) = some ⟨none, v₂, sub₂⟩ at h
    rcases c₁ with ⟨l₁, v₁, S₁⟩
    cases l₁ with
    | none => simp at hl₁
    | some q₁ =>
      change (flip bind C.M.tm.step)^[t] (some (TM2.stepAux (C.M.tm.m q₁) v₁ S₁)) = _ at h
      set res := TM2.stepAux (C.M.tm.m q₁) v₁ S₁
      have hstepN : C.N.step
          (C.liftCfg io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev
            ⟨some q₁, v₁, S₁⟩) =
          some ⟨res.l.elim (some (Sum.inl .afterMf)) (fun q => some (Sum.inr q)),
            (none, res.var),
            C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev res.stk⟩ := by
        change some (TM2.stepAux (C.liftStmt (C.M.tm.m q₁)) (none, v₁) _) = _
        exact congrArg some (C.stepAux_lift io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk
          candStk candTmp outRev (C.M.tm.m q₁) none v₁ S₁)
      cases hrl : res.l with
      | none =>
        cases t with
        | zero =>
          simp only [Function.iterate_zero, id_eq] at h
          have h' : res = ⟨none, v₂, sub₂⟩ := Option.some.inj h
          have hv : res.var = v₂ := congrArg TM2.Cfg.var h'
          have hs : res.stk = sub₂ := congrArg TM2.Cfg.stk h'
          rw [Function.iterate_one]
          dsimp only [flip, Bind.bind, Option.bind]
          rw [hstepN, hrl, Option.elim_none, hv, hs]
        | succ t' =>
          rw [Function.iterate_succ_apply] at h
          have hstep0 : C.M.tm.step res = none := by
            rcases res with ⟨rl, rv, rs⟩
            dsimp only at hrl; subst hrl; rfl
          change (flip bind C.M.tm.step)^[t'] (C.M.tm.step res) = _ at h
          rw [hstep0] at h
          have hnone : ∀ m, (flip bind C.M.tm.step)^[m] none = none := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
          rw [hnone] at h; cases h
      | some q' =>
        have hrun := ih res v₂ sub₂ (by simp [hrl]) h
        have hcfg : (⟨some (Sum.inr q'), (none, res.var),
            C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev res.stk⟩ : C.N.Cfg) =
            C.liftCfg io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev res := by
          simp only [liftCfg, hrl]; rfl
        rw [Function.iterate_succ_apply]
        dsimp only [flip, Bind.bind, Option.bind]
        rw [hstepN, hrl, Option.elim_some, hcfg]
        exact hrun
/- ### Phase run lemmas for `ampG` -/
def cfgV (q : CtrlΛG C.c) (v : C.σN) (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool) :
    C.N.Cfg :=
  ⟨some (Sum.inl q), v,
    C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev C.empSub⟩
lemma revOut_run (outRev io : List Bool) (v : C.σN) :
    rIn C.N (C.cfgV .revOut v io [] [] [] [] [] [] [] [] [] [] [] outRev)
      (haltList C.N (outRev.reverse ++ io)) (outRev.length + 1) := by
  induction outRev generalizing io v with
  | nil =>
    refine rIn_step ?_
    rw [cfgV, C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, haltList, upd_outRev, List.reverse_nil, List.nil_append]
    congr 1; congr 1
    funext k; rcases k with ak | k'
    · cases ak <;> simp [mkStk, N] <;> rfl
    · simp [mkStk, N, empSub]
  | cons b tl ih =>
    have hstep : C.N.step (C.cfgV .revOut v io [] [] [] [] [] [] [] [] [] [] [] (b :: tl)) =
        some (C.cfgV .revOut (some b, v.2) (b :: io) [] [] [] [] [] [] [] [] [] [] [] tl) := by
      rw [cfgV, C.step_cfg]
      simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_outRev]; rfl
    have h1 := rIn_step_trans hstep (ih (b :: io) (some b, v.2))
    simpa [List.reverse_cons, List.append_assoc] using h1
private lemma clearAuxOne_run (j : Fin 11) (v : C.σN)
    (S : ∀ k : C.KN, List (C.GN k)) :
    ∃ v', rIn C.N ⟨some (Sum.inl (.clearAux j)), v, S⟩
      ⟨some (Sum.inl (if h : j.val + 1 < 11 then .clearAux ⟨j.val + 1, h⟩ else .revOut)),
        v', update S (Sum.inl (clearAuxKey j)) []⟩
      ((S (Sum.inl (clearAuxKey j))).length + 1) := by
  generalize hlen : (S (Sum.inl (clearAuxKey j))).length = L
  induction L generalizing v S with
  | zero =>
    have hemp : S (Sum.inl (clearAuxKey j)) = [] := List.eq_nil_of_length_eq_zero hlen
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, hemp, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, cond_false]
    split_ifs <;> rfl
  | succ L ih =>
    cases hcons : S (Sum.inl (clearAuxKey j)) with
    | nil => rw [hcons] at hlen; simp at hlen
    | cons a tl =>
      rw [hcons, List.length_cons] at hlen
      have htl_len : tl.length = L := by omega
      have hstep : C.N.step ⟨some (Sum.inl (.clearAux j)), v, S⟩ =
          some ⟨some (Sum.inl (.clearAux j)), (some true, v.2),
            update S (Sum.inl (clearAuxKey j)) tl⟩ := by
        rw [C.step_cfg]
        simp only [ctrlStmt, TM2.stepAux, hcons, List.head?_cons, List.tail_cons, Option.map_some,
          Option.isSome_some, cond_true]
        rfl
      have hupd_len : (update S (Sum.inl (clearAuxKey j)) tl (Sum.inl (clearAuxKey j))).length = L := by
        rw [update_self]; exact htl_len
      obtain ⟨v', hrec⟩ := ih (some true, v.2) (update S (Sum.inl (clearAuxKey j)) tl) hupd_len
      refine ⟨v', ?_⟩
      have h1 := rIn_step_trans hstep hrec
      have hstk : update (update S (Sum.inl (clearAuxKey j)) tl)
          (Sum.inl (clearAuxKey j)) [] = update S (Sum.inl (clearAuxKey j)) [] := by
        funext k; by_cases hk : k = Sum.inl (clearAuxKey j)
        · subst hk; rw [update_self, update_self]
        · rw [update_of_ne hk, update_of_ne hk, update_of_ne hk]
      exact hstk ▸ h1
lemma clearAuxAll_run (v : C.σN) (io zTmp zBuf : List Bool)
    (nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp : List Unit) (outRev : List Bool) :
    ∃ v', rIn C.N
      (C.cfgV (.clearAux 0) v io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev)
      (C.cfgV .revOut v' io [] [] [] [] [] [] [] [] [] [] [] outRev)
      (zTmp.length + zBuf.length + nStk.length + nTmp.length + lStk.length + lTmp.length +
        mStk.length + mTmp.length + pStk.length + candStk.length + candTmp.length + 11) := by
  obtain ⟨v0, h0⟩ := C.clearAuxOne_run ⟨0, by omega⟩ v
    (C.mkStk io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev C.empSub)
  have h0' : rIn C.N (C.cfgV (.clearAux ⟨0, by omega⟩) v io zTmp zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev)
      (C.cfgV (.clearAux ⟨1, by omega⟩) v0 io [] zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev) (zTmp.length + 1) := by
    simp only [clearAuxKey, mkStk, show 0 + 1 < 11 by omega, dite_true] at h0; exact (congrArg (fun S' => rIn C.N _ ⟨some (Sum.inl (.clearAux ⟨1, by omega⟩)), v0, S'⟩ _) (C.upd_zTmp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).mp h0
  obtain ⟨v1, h1⟩ := C.clearAuxOne_run ⟨1, by omega⟩ v0
    (C.mkStk io [] zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev C.empSub)
  have h1' : rIn C.N (C.cfgV (.clearAux ⟨1, by omega⟩) v0 io [] zBuf nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev)
      (C.cfgV (.clearAux ⟨2, by omega⟩) v1 io [] [] nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev) (zBuf.length + 1) := by
    simp only [clearAuxKey, mkStk, show 1 + 1 < 11 by omega, dite_true] at h1; exact (congrArg (fun S' => rIn C.N _ ⟨some (Sum.inl (.clearAux ⟨2, by omega⟩)), v1, S'⟩ _) (C.upd_zBuf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).mp h1
  obtain ⟨v2, h2⟩ := C.clearAuxOne_run ⟨2, by omega⟩ v1
    (C.mkStk io [] [] nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev C.empSub)
  have h2' : rIn C.N (C.cfgV (.clearAux ⟨2, by omega⟩) v1 io [] [] nStk nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev)
      (C.cfgV (.clearAux ⟨3, by omega⟩) v2 io [] [] [] nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev) (nStk.length + 1) := by
    simp only [clearAuxKey, mkStk, show 2 + 1 < 11 by omega, dite_true] at h2; exact (congrArg (fun S' => rIn C.N _ ⟨some (Sum.inl (.clearAux ⟨3, by omega⟩)), v2, S'⟩ _) (C.upd_nStk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).mp h2
  obtain ⟨v3, h3⟩ := C.clearAuxOne_run ⟨3, by omega⟩ v2
    (C.mkStk io [] [] [] nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev C.empSub)
  have h3' : rIn C.N (C.cfgV (.clearAux ⟨3, by omega⟩) v2 io [] [] [] nTmp lStk lTmp mStk mTmp pStk candStk candTmp outRev)
      (C.cfgV (.clearAux ⟨4, by omega⟩) v3 io [] [] [] [] lStk lTmp mStk mTmp pStk candStk candTmp outRev) (nTmp.length + 1) := by
    simp only [clearAuxKey, mkStk, show 3 + 1 < 11 by omega, dite_true] at h3; exact (congrArg (fun S' => rIn C.N _ ⟨some (Sum.inl (.clearAux ⟨4, by omega⟩)), v3, S'⟩ _) (C.upd_nTmp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).mp h3
  obtain ⟨v4, h4⟩ := C.clearAuxOne_run ⟨4, by omega⟩ v3
    (C.mkStk io [] [] [] [] lStk lTmp mStk mTmp pStk candStk candTmp outRev C.empSub)
  have h4' : rIn C.N (C.cfgV (.clearAux ⟨4, by omega⟩) v3 io [] [] [] [] lStk lTmp mStk mTmp pStk candStk candTmp outRev)
      (C.cfgV (.clearAux ⟨5, by omega⟩) v4 io [] [] [] [] [] lTmp mStk mTmp pStk candStk candTmp outRev) (lStk.length + 1) := by
    simp only [clearAuxKey, mkStk, show 4 + 1 < 11 by omega, dite_true] at h4; exact (congrArg (fun S' => rIn C.N _ ⟨some (Sum.inl (.clearAux ⟨5, by omega⟩)), v4, S'⟩ _) (C.upd_lStk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).mp h4
  obtain ⟨v5, h5⟩ := C.clearAuxOne_run ⟨5, by omega⟩ v4
    (C.mkStk io [] [] [] [] [] lTmp mStk mTmp pStk candStk candTmp outRev C.empSub)
  have h5' : rIn C.N (C.cfgV (.clearAux ⟨5, by omega⟩) v4 io [] [] [] [] [] lTmp mStk mTmp pStk candStk candTmp outRev)
      (C.cfgV (.clearAux ⟨6, by omega⟩) v5 io [] [] [] [] [] [] mStk mTmp pStk candStk candTmp outRev) (lTmp.length + 1) := by
    simp only [clearAuxKey, mkStk, show 5 + 1 < 11 by omega, dite_true] at h5; exact (congrArg (fun S' => rIn C.N _ ⟨some (Sum.inl (.clearAux ⟨6, by omega⟩)), v5, S'⟩ _) (C.upd_lTmp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).mp h5
  obtain ⟨v6, h6⟩ := C.clearAuxOne_run ⟨6, by omega⟩ v5
    (C.mkStk io [] [] [] [] [] [] mStk mTmp pStk candStk candTmp outRev C.empSub)
  have h6' : rIn C.N (C.cfgV (.clearAux ⟨6, by omega⟩) v5 io [] [] [] [] [] [] mStk mTmp pStk candStk candTmp outRev)
      (C.cfgV (.clearAux ⟨7, by omega⟩) v6 io [] [] [] [] [] [] [] mTmp pStk candStk candTmp outRev) (mStk.length + 1) := by
    simp only [clearAuxKey, mkStk, show 6 + 1 < 11 by omega, dite_true] at h6; exact (congrArg (fun S' => rIn C.N _ ⟨some (Sum.inl (.clearAux ⟨7, by omega⟩)), v6, S'⟩ _) (C.upd_mStk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).mp h6
  obtain ⟨v7, h7⟩ := C.clearAuxOne_run ⟨7, by omega⟩ v6
    (C.mkStk io [] [] [] [] [] [] [] mTmp pStk candStk candTmp outRev C.empSub)
  have h7' : rIn C.N (C.cfgV (.clearAux ⟨7, by omega⟩) v6 io [] [] [] [] [] [] [] mTmp pStk candStk candTmp outRev)
      (C.cfgV (.clearAux ⟨8, by omega⟩) v7 io [] [] [] [] [] [] [] [] pStk candStk candTmp outRev) (mTmp.length + 1) := by
    simp only [clearAuxKey, mkStk, show 7 + 1 < 11 by omega, dite_true] at h7; exact (congrArg (fun S' => rIn C.N _ ⟨some (Sum.inl (.clearAux ⟨8, by omega⟩)), v7, S'⟩ _) (C.upd_mTmp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).mp h7
  obtain ⟨v8, h8⟩ := C.clearAuxOne_run ⟨8, by omega⟩ v7
    (C.mkStk io [] [] [] [] [] [] [] [] pStk candStk candTmp outRev C.empSub)
  have h8' : rIn C.N (C.cfgV (.clearAux ⟨8, by omega⟩) v7 io [] [] [] [] [] [] [] [] pStk candStk candTmp outRev)
      (C.cfgV (.clearAux ⟨9, by omega⟩) v8 io [] [] [] [] [] [] [] [] [] candStk candTmp outRev) (pStk.length + 1) := by
    simp only [clearAuxKey, mkStk, show 8 + 1 < 11 by omega, dite_true] at h8; exact (congrArg (fun S' => rIn C.N _ ⟨some (Sum.inl (.clearAux ⟨9, by omega⟩)), v8, S'⟩ _) (C.upd_pStk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).mp h8
  obtain ⟨v9, h9⟩ := C.clearAuxOne_run ⟨9, by omega⟩ v8
    (C.mkStk io [] [] [] [] [] [] [] [] [] candStk candTmp outRev C.empSub)
  have h9' : rIn C.N (C.cfgV (.clearAux ⟨9, by omega⟩) v8 io [] [] [] [] [] [] [] [] [] candStk candTmp outRev)
      (C.cfgV (.clearAux ⟨10, by omega⟩) v9 io [] [] [] [] [] [] [] [] [] [] candTmp outRev) (candStk.length + 1) := by
    simp only [clearAuxKey, mkStk, show 9 + 1 < 11 by omega, dite_true] at h9; exact (congrArg (fun S' => rIn C.N _ ⟨some (Sum.inl (.clearAux ⟨10, by omega⟩)), v9, S'⟩ _) (C.upd_candStk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).mp h9
  obtain ⟨v10, h10⟩ := C.clearAuxOne_run ⟨10, by omega⟩ v9
    (C.mkStk io [] [] [] [] [] [] [] [] [] [] candTmp outRev C.empSub)
  have h10' : rIn C.N (C.cfgV (.clearAux ⟨10, by omega⟩) v9 io [] [] [] [] [] [] [] [] [] [] candTmp outRev)
      (C.cfgV .revOut v10 io [] [] [] [] [] [] [] [] [] [] [] outRev) (candTmp.length + 1) := by
    simp only [clearAuxKey, mkStk, show ¬(10 + 1 < 11) by omega, dite_false] at h10; exact (congrArg (fun S' => rIn C.N _ ⟨some (Sum.inl .revOut), v10, S'⟩ _) (C.upd_candTmp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).mp h10
  refine ⟨v10, rIn_mono
    (rIn_trans h0' (rIn_trans h1' (rIn_trans h2' (rIn_trans h3' (rIn_trans h4'
      (rIn_trans h5' (rIn_trans h6' (rIn_trans h7' (rIn_trans h8' (rIn_trans h9' h10'))))))))))
    (by omega)⟩
lemma readIO_run (io zTmp : List Bool) (nStk : List Unit) (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV .readIO v io zTmp [] nStk [] [] [] [] [] [] [] [] [])
      (C.cfgV .revZ v' [] (io.reverse ++ zTmp) []
        (List.replicate io.length () ++ nStk) [] [()] [] [(), ()] [] [(), ()] [] [] [])
      (io.length + 1) := by
  induction io generalizing zTmp nStk v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
  | cons b tl ih =>
    have hstep : C.N.step (C.cfgV .readIO v (b :: tl) zTmp [] nStk [] [] [] [] [] [] [] [] []) =
        some (C.cfgV .readIO (some b, v.2) tl (b :: zTmp) [] (() :: nStk) [] [] [] [] [] [] [] [] []) := by
      rw [cfgV, C.step_cfg]
      simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (b :: zTmp) (() :: nStk) (some b, v.2)
    refine ⟨v', ?_⟩
    have h1 := rIn_step_trans hstep hrec
    have hrep : List.replicate tl.length () ++ () :: nStk =
        List.replicate (tl.length + 1) () ++ nStk := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep] at h1
    simpa [List.reverse_cons, List.append_assoc] using h1
lemma revZ_run (zTmp zBuf : List Bool) (nStk lStk mStk pStk : List Unit) (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV .revZ v [] zTmp zBuf nStk [] lStk [] mStk [] pStk [] [] [])
      (C.cfgV .checkGe2 v' [] [] (zTmp.reverse ++ zBuf) nStk [] lStk [] mStk [] pStk [] [] [])
      (zTmp.length + 1) := by
  induction zTmp generalizing zBuf v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
  | cons b tl ih =>
    have hstep : C.N.step (C.cfgV .revZ v [] (b :: tl) zBuf nStk [] lStk [] mStk [] pStk [] [] []) =
        some (C.cfgV .revZ (some b, v.2) [] tl (b :: zBuf) nStk [] lStk [] mStk [] pStk [] [] []) := by
      rw [cfgV, C.step_cfg]
      simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (b :: zBuf) (some b, v.2)
    refine ⟨v', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using rIn_step_trans hstep hrec
lemma restoreNInit_run (zBuf : List Bool) (nStk nTmp lStk mStk pStk : List Unit) (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV .restoreNInit v [] [] zBuf nStk nTmp lStk [] mStk [] pStk [] [] [])
      (C.cfgV .copyPToCand v' [] [] zBuf (List.replicate nTmp.length () ++ nStk) [] lStk [] mStk [] pStk [] [] [])
      (nTmp.length + 1) := by
  induction nTmp generalizing nStk v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
  | cons u tl ih =>
    have hstep : C.N.step (C.cfgV .restoreNInit v [] [] zBuf nStk (u :: tl) lStk [] mStk [] pStk [] [] []) =
        some (C.cfgV .restoreNInit (some true, v.2) [] [] zBuf (() :: nStk) tl lStk [] mStk [] pStk [] [] []) := by
      rw [cfgV, C.step_cfg]
      simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (() :: nStk) (some true, v.2)
    refine ⟨v', ?_⟩
    have hrep : List.replicate tl.length () ++ () :: nStk =
        List.replicate (tl.length + 1) () ++ nStk := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep] at hrec
    exact rIn_step_trans hstep hrec
private lemma list_unit_eq_replicate (l : List Unit) : l = List.replicate l.length () := by
  induction l with
  | nil => rfl
  | cons u tl ih =>
    cases u; simp only [List.length_cons, List.replicate_succ]; exact congrArg (() :: ·) ih
lemma copyPToCand_run (zBuf : List Bool) (nStk lStk mStk pStk candStk candTmp : List Unit) (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV .copyPToCand v [] [] zBuf nStk [] lStk [] mStk [] pStk candStk candTmp [])
      (C.cfgV .restoreP v' [] [] zBuf nStk [] lStk [] mStk [] []
        (List.replicate pStk.length () ++ candStk) (List.replicate pStk.length () ++ candTmp) [])
      (pStk.length + 1) := by
  induction pStk generalizing candStk candTmp v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
  | cons u tl ih =>
    have hstep : C.N.step (C.cfgV .copyPToCand v [] [] zBuf nStk [] lStk [] mStk [] (u :: tl) candStk candTmp []) =
        some (C.cfgV .copyPToCand (some true, v.2) [] [] zBuf nStk [] lStk [] mStk [] tl
          (() :: candStk) (() :: candTmp) []) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (() :: candStk) (() :: candTmp) (some true, v.2)
    refine ⟨v', ?_⟩
    have h1 : List.replicate tl.length () ++ () :: candStk = List.replicate (tl.length + 1) () ++ candStk := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    have h2 : List.replicate tl.length () ++ () :: candTmp = List.replicate (tl.length + 1) () ++ candTmp := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [h1, h2] at hrec
    exact rIn_step_trans hstep hrec
lemma restoreP_run (zBuf : List Bool) (nStk lStk mStk pStk candStk candTmp : List Unit) (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV .restoreP v [] [] zBuf nStk [] lStk [] mStk [] pStk candStk candTmp [])
      (C.cfgV (.dblCand ⟨0, by omega⟩) v' [] [] zBuf nStk [] lStk [] mStk []
        (List.replicate candTmp.length () ++ pStk) candStk [] [])
      (candTmp.length + 1) := by
  induction candTmp generalizing pStk v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
  | cons u tl ih =>
    have hstep : C.N.step (C.cfgV .restoreP v [] [] zBuf nStk [] lStk [] mStk [] pStk candStk (u :: tl) []) =
        some (C.cfgV .restoreP (some true, v.2) [] [] zBuf nStk [] lStk [] mStk [] (() :: pStk) candStk tl []) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (() :: pStk) (some true, v.2)
    refine ⟨v', ?_⟩
    have h1 : List.replicate tl.length () ++ () :: pStk = List.replicate (tl.length + 1) () ++ pStk := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [h1] at hrec
    exact rIn_step_trans hstep hrec
lemma dblCandOne_run (i : Fin (C.c + 2)) (zBuf : List Bool) (nStk lStk mStk pStk candStk candTmp : List Unit)
    (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV (.dblCand i) v [] [] zBuf nStk [] lStk [] mStk [] pStk candStk candTmp [])
      (C.cfgV (.moveCand i) v' [] [] zBuf nStk [] lStk [] mStk [] pStk []
        (List.replicate (2 * candStk.length) () ++ candTmp) [])
      (candStk.length + 1) := by
  induction candStk generalizing candTmp v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
  | cons u tl ih =>
    have hstep : C.N.step (C.cfgV (.dblCand i) v [] [] zBuf nStk [] lStk [] mStk [] pStk (u :: tl) candTmp []) =
        some (C.cfgV (.dblCand i) (some true, v.2) [] [] zBuf nStk [] lStk [] mStk [] pStk tl
          (() :: () :: candTmp) []) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (() :: () :: candTmp) (some true, v.2)
    refine ⟨v', ?_⟩
    have h1 : List.replicate (2 * tl.length) () ++ () :: () :: candTmp =
        List.replicate (2 * (tl.length + 1)) () ++ candTmp := by
      have : 2 * (tl.length + 1) = 2 * tl.length + 2 := by ring
      rw [this, List.replicate_add, List.append_assoc]; rfl
    rw [h1] at hrec
    exact rIn_step_trans hstep hrec
lemma moveCandOne_run (i : Fin (C.c + 2)) (zBuf : List Bool) (nStk lStk mStk pStk candStk candTmp : List Unit)
    (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV (.moveCand i) v [] [] zBuf nStk [] lStk [] mStk [] pStk candStk candTmp [])
      (C.cfgV (if h : i.val + 1 < C.c + 2 then .dblCand ⟨i.val + 1, h⟩ else .cmpCandN)
        v' [] [] zBuf nStk [] lStk [] mStk [] pStk (List.replicate candTmp.length () ++ candStk) [] [])
      (candTmp.length + 1) := by
  induction candTmp generalizing candStk v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, Option.map_none, Option.isSome_none, cond_false,
      upd_candTmp, List.length_nil, List.replicate_zero, List.nil_append]
    split_ifs <;> rfl
  | cons u tl ih =>
    have hstep : C.N.step (C.cfgV (.moveCand i) v [] [] zBuf nStk [] lStk [] mStk [] pStk candStk (u :: tl) []) =
        some (C.cfgV (.moveCand i) (some true, v.2) [] [] zBuf nStk [] lStk [] mStk [] pStk (() :: candStk) tl []) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (() :: candStk) (some true, v.2)
    refine ⟨v', ?_⟩
    have h1 : List.replicate tl.length () ++ () :: candStk = List.replicate (tl.length + 1) () ++ candStk := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [h1] at hrec
    exact rIn_step_trans hstep hrec
lemma dblCandAll_run (r : ℕ) (hr : r ≤ C.c + 2) (zBuf : List Bool)
    (nStk lStk mStk pStk : List Unit) (k : ℕ) (v : C.σN) (hr_pos : 0 < r) :
    let i : Fin (C.c + 2) := ⟨C.c + 2 - r, by omega⟩
    ∃ v', rIn C.N (C.cfgV (.dblCand i) v [] [] zBuf nStk [] lStk [] mStk [] pStk (List.replicate k ()) [] [])
      (C.cfgV .cmpCandN v' [] [] zBuf nStk [] lStk [] mStk [] pStk (List.replicate (2 ^ r * k) ()) [] [])
      (r * (3 * 2 ^ r * k + 2)) := by
  induction r generalizing k v with
  | zero => omega
  | succ r' ih =>
    intro i
    obtain ⟨v1, h1⟩ := C.dblCandOne_run i zBuf nStk lStk mStk pStk (List.replicate k ()) [] v
    simp only [List.length_replicate, List.append_nil] at h1
    obtain ⟨v2, h2⟩ := C.moveCandOne_run i zBuf nStk lStk mStk pStk [] (List.replicate (2 * k) ()) v1
    simp only [List.length_replicate, List.append_nil] at h2
    by_cases hr' : r' = 0
    · subst hr'
      have hnot : ¬(i.val + 1 < C.c + 2) := by dsimp [i]; omega
      simp only [hnot, dite_false] at h2
      refine ⟨v2, rIn_mono (rIn_trans h1 h2) ?_⟩
      simp; omega
    · have hlt : i.val + 1 < C.c + 2 := by dsimp [i]; omega
      simp only [hlt, dite_true] at h2
      have hi' : (⟨i.val + 1, hlt⟩ : Fin (C.c + 2)) = ⟨C.c + 2 - r', by omega⟩ := by
        ext; dsimp [i]; omega
      rw [hi'] at h2
      obtain ⟨v3, h3⟩ := ih (by omega) (2 * k) v2 (by omega)
      have hpow : 2 ^ r' * (2 * k) = 2 ^ (r' + 1) * k := by rw [pow_succ]; ring
      rw [hpow] at h3
      refine ⟨v3, rIn_mono (rIn_trans (rIn_trans h1 h2) h3) ?_⟩
      have h1 : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow _ 2 (by norm_num)
      have h2pow : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ]; ring
      nlinarith
lemma cmpCandN_run (zBuf : List Bool) (nStk nTmp lStk mStk pStk candStk candTmp : List Unit) (v : C.σN) :
    if candStk.length ≤ nStk.length then
      ∃ v', rIn C.N (C.cfgV .cmpCandN v [] [] zBuf nStk nTmp lStk [] mStk [] pStk candStk candTmp [])
        (C.cfgV .cmpRestoreTrue v' [] [] zBuf
          (List.replicate (nStk.length - candStk.length) ())
          (List.replicate (candStk.length + nTmp.length) ())
          lStk [] mStk [] pStk []
          (List.replicate (candStk.length + candTmp.length) ()) [])
        (2 * candStk.length + 1)
    else
      ∃ v' nRem cRem cTmp', rIn C.N (C.cfgV .cmpCandN v [] [] zBuf nStk nTmp lStk [] mStk [] pStk candStk candTmp [])
        (C.cfgV .mainLoop v' [] [] zBuf [] nRem lStk [] mStk [] pStk cRem cTmp' [])
        (2 * nStk.length + 2) ∧
        nRem.length = nStk.length + nTmp.length ∧
        cRem.length ≤ candStk.length ∧
        cTmp'.length ≤ candStk.length + candTmp.length := by
  induction candStk generalizing nStk nTmp candTmp v with
  | nil =>
    simp only [List.length_nil, Nat.zero_le, ite_true, Nat.sub_zero, Nat.zero_add, Nat.mul_zero]
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, cond_false, upd_candStk, cfgV]
    congr 1; congr 1
    rw [← list_unit_eq_replicate nStk, ← list_unit_eq_replicate nTmp,
      ← list_unit_eq_replicate candTmp]
  | cons u cs ih =>
    cases nStk with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.not_le_of_gt (Nat.succ_pos _), ite_false,
        Nat.mul_zero, Nat.zero_add]
      have hstep1 : C.N.step (C.cfgV .cmpCandN v [] [] zBuf [] nTmp lStk [] mStk [] pStk (u :: cs) candTmp []) =
          some (C.cfgV .cmpCandNb (some true, v.2) [] [] zBuf [] nTmp lStk [] mStk [] pStk cs (() :: candTmp) []) := by
        rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
      have hstep2 : C.N.step (C.cfgV .cmpCandNb (some true, v.2) [] [] zBuf [] nTmp lStk [] mStk [] pStk cs (() :: candTmp) []) =
          some (C.cfgV .mainLoop (none, v.2) [] [] zBuf [] nTmp lStk [] mStk [] pStk cs (() :: candTmp) []) := by
        rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
      exact ⟨(none, v.2), nTmp, cs, () :: candTmp, rIn_trans (rIn_step hstep1) (rIn_step hstep2),
        by simp, by simp, by simp⟩
    | cons w ns =>
      have hstep1 : C.N.step (C.cfgV .cmpCandN v [] [] zBuf (w :: ns) nTmp lStk [] mStk [] pStk (u :: cs) candTmp []) =
          some (C.cfgV .cmpCandNb (some true, v.2) [] [] zBuf (w :: ns) nTmp lStk [] mStk [] pStk cs (() :: candTmp) []) := by
        rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
      have hstep2 : C.N.step (C.cfgV .cmpCandNb (some true, v.2) [] [] zBuf (w :: ns) nTmp lStk [] mStk [] pStk cs (() :: candTmp) []) =
          some (C.cfgV .cmpCandN (some true, v.2) [] [] zBuf ns (() :: nTmp) lStk [] mStk [] pStk cs (() :: candTmp) []) := by
        rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
      have hrec := ih ns (() :: nTmp) (() :: candTmp) (some true, v.2)
      by_cases hle : cs.length ≤ ns.length
      · have hle' : (u :: cs).length ≤ (w :: ns).length := by simp; omega
        rw [if_pos hle] at hrec; rw [if_pos hle']
        obtain ⟨v', hr⟩ := hrec
        refine ⟨v', ?_⟩
        have h1 := rIn_trans (rIn_trans (rIn_step hstep1) (rIn_step hstep2)) hr
        have h1' : rIn C.N
            (C.cfgV .cmpCandN v [] [] zBuf (w :: ns) nTmp lStk [] mStk [] pStk (u :: cs) candTmp [])
            (C.cfgV .cmpRestoreTrue v' [] [] zBuf
              (List.replicate ((w :: ns).length - (u :: cs).length) ())
              (List.replicate ((u :: cs).length + nTmp.length) ())
              lStk [] mStk [] pStk []
              (List.replicate ((u :: cs).length + candTmp.length) ()) [])
            (1 + 1 + (2 * cs.length + 1)) := by
          simpa [Nat.succ_sub_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
        exact rIn_mono h1' (by simp only [List.length_cons]; omega)
      · have hle' : ¬((u :: cs).length ≤ (w :: ns).length) := by simp; omega
        rw [if_neg hle] at hrec; rw [if_neg hle']
        obtain ⟨v', nRem, cRem, cTmp', hr, hnr, hcr, hct⟩ := hrec
        simp only [List.length_cons] at hnr hcr hct
        refine ⟨v', nRem, cRem, cTmp', ?_, by simp only [List.length_cons]; omega,
          by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
        exact rIn_mono (rIn_trans (rIn_trans (rIn_step hstep1) (rIn_step hstep2)) hr) (by simp; omega)
lemma cmpRestoreTrue_run (zBuf : List Bool) (nStk nTmp lStk mStk pStk candTmp : List Unit) (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV .cmpRestoreTrue v [] [] zBuf nStk nTmp lStk [] mStk [] pStk [] candTmp [])
      (C.cfgV .clearPForStep v' [] [] zBuf (List.replicate (nTmp.length + nStk.length) ()) []
        lStk [] mStk [] pStk [] candTmp [])
      (nTmp.length + 1) := by
  induction nTmp generalizing nStk v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, cond_false, upd_nTmp, List.length_nil, Nat.zero_add, cfgV]
    congr 1; congr 1; congr 1; rw [← list_unit_eq_replicate nStk]
  | cons u tl ih =>
    have hstep : C.N.step (C.cfgV .cmpRestoreTrue v [] [] zBuf nStk (u :: tl) lStk [] mStk [] pStk [] candTmp []) =
        some (C.cfgV .cmpRestoreTrue (some true, v.2) [] [] zBuf (() :: nStk) tl lStk [] mStk [] pStk [] candTmp []) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (() :: nStk) (some true, v.2)
    refine ⟨v', ?_⟩
    have h1 : tl.length + (() :: nStk).length = (u :: tl).length + nStk.length := by simp; omega
    rw [h1] at hrec
    exact rIn_step_trans hstep hrec
lemma clearPForStep_run (zBuf : List Bool) (nStk lStk mStk pStk candTmp : List Unit) (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV .clearPForStep v [] [] zBuf nStk [] lStk [] mStk [] pStk [] candTmp [])
      (C.cfgV .moveCandTmpToP v' [] [] zBuf nStk [] lStk [] mStk [] [] [] candTmp [])
      (pStk.length + 1) := by
  induction pStk generalizing v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
  | cons u tl ih =>
    have hstep : C.N.step (C.cfgV .clearPForStep v [] [] zBuf nStk [] lStk [] mStk [] (u :: tl) [] candTmp []) =
        some (C.cfgV .clearPForStep (some true, v.2) [] [] zBuf nStk [] lStk [] mStk [] tl [] candTmp []) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (some true, v.2)
    exact ⟨v', rIn_step_trans hstep hrec⟩
lemma moveCandTmpToP_run (zBuf : List Bool) (nStk lStk mStk pStk candTmp : List Unit) (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV .moveCandTmpToP v [] [] zBuf nStk [] lStk [] mStk [] pStk [] candTmp [])
      (C.cfgV .dblL v' [] [] zBuf nStk [] lStk [] mStk [] (List.replicate (candTmp.length + pStk.length) ()) [] [] [])
      (candTmp.length + 1) := by
  induction candTmp generalizing pStk v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, cond_false, upd_candTmp, List.length_nil, Nat.zero_add, cfgV]
    congr 1; congr 1; congr 1; rw [← list_unit_eq_replicate pStk]
  | cons u tl ih =>
    have hstep : C.N.step (C.cfgV .moveCandTmpToP v [] [] zBuf nStk [] lStk [] mStk [] pStk [] (u :: tl) []) =
        some (C.cfgV .moveCandTmpToP (some true, v.2) [] [] zBuf nStk [] lStk [] mStk [] (() :: pStk) [] tl []) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (() :: pStk) (some true, v.2)
    refine ⟨v', ?_⟩
    have h1 : tl.length + (() :: pStk).length = (u :: tl).length + pStk.length := by simp; omega
    rw [h1] at hrec
    exact rIn_step_trans hstep hrec
lemma dblL_run (zBuf : List Bool) (nStk lStk lTmp mStk pStk : List Unit) (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV .dblL v [] [] zBuf nStk [] lStk lTmp mStk [] pStk [] [] [])
      (C.cfgV .moveL v' [] [] zBuf nStk [] [] (List.replicate (2 * lStk.length + lTmp.length) ()) mStk [] pStk [] [] [])
      (lStk.length + 1) := by
  induction lStk generalizing lTmp v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, cond_false, upd_lStk, List.length_nil, Nat.mul_zero, Nat.zero_add, cfgV]
    congr 1; congr 1; congr 1; rw [← list_unit_eq_replicate lTmp]
  | cons u tl ih =>
    have hstep : C.N.step (C.cfgV .dblL v [] [] zBuf nStk [] (u :: tl) lTmp mStk [] pStk [] [] []) =
        some (C.cfgV .dblL (some true, v.2) [] [] zBuf nStk [] tl (() :: () :: lTmp) mStk [] pStk [] [] []) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (() :: () :: lTmp) (some true, v.2)
    refine ⟨v', ?_⟩
    have h1 : 2 * tl.length + (() :: () :: lTmp).length = 2 * (u :: tl).length + lTmp.length := by
      simp; omega
    rw [h1] at hrec
    exact rIn_step_trans hstep hrec
lemma moveL_run (zBuf : List Bool) (nStk lStk lTmp mStk pStk : List Unit) (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV .moveL v [] [] zBuf nStk [] lStk lTmp mStk [] pStk [] [] [])
      (C.cfgV (.dblM ⟨0, by omega⟩) v' [] [] zBuf nStk [] (List.replicate (lTmp.length + lStk.length) ()) [] mStk [] pStk [] [] [])
      (lTmp.length + 1) := by
  induction lTmp generalizing lStk v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, cond_false, upd_lTmp, List.length_nil, Nat.zero_add, cfgV]
    congr 1; congr 1; congr 1; rw [← list_unit_eq_replicate lStk]
  | cons u tl ih =>
    have hstep : C.N.step (C.cfgV .moveL v [] [] zBuf nStk [] lStk (u :: tl) mStk [] pStk [] [] []) =
        some (C.cfgV .moveL (some true, v.2) [] [] zBuf nStk [] (() :: lStk) tl mStk [] pStk [] [] []) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (() :: lStk) (some true, v.2)
    refine ⟨v', ?_⟩
    have h1 : tl.length + (() :: lStk).length = (u :: tl).length + lStk.length := by simp; omega
    rw [h1] at hrec
    exact rIn_step_trans hstep hrec
lemma dblMOne_run (i : Fin (C.c + 1)) (zBuf : List Bool) (nStk lStk mStk mTmp pStk : List Unit) (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV (.dblM i) v [] [] zBuf nStk [] lStk [] mStk mTmp pStk [] [] [])
      (C.cfgV (.moveM i) v' [] [] zBuf nStk [] lStk [] [] (List.replicate (2 * mStk.length + mTmp.length) ()) pStk [] [] [])
      (mStk.length + 1) := by
  induction mStk generalizing mTmp v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, cond_false, upd_mStk, List.length_nil, Nat.mul_zero, Nat.zero_add, cfgV]
    congr 1; congr 1; congr 1; rw [← list_unit_eq_replicate mTmp]
  | cons u tl ih =>
    have hstep : C.N.step (C.cfgV (.dblM i) v [] [] zBuf nStk [] lStk [] (u :: tl) mTmp pStk [] [] []) =
        some (C.cfgV (.dblM i) (some true, v.2) [] [] zBuf nStk [] lStk [] tl (() :: () :: mTmp) pStk [] [] []) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (() :: () :: mTmp) (some true, v.2)
    refine ⟨v', ?_⟩
    have h1 : 2 * tl.length + (() :: () :: mTmp).length = 2 * (u :: tl).length + mTmp.length := by
      simp; omega
    rw [h1] at hrec
    exact rIn_step_trans hstep hrec
lemma moveMOne_run (i : Fin (C.c + 1)) (zBuf : List Bool) (nStk lStk mStk mTmp pStk : List Unit) (v : C.σN) :
    ∃ v', rIn C.N (C.cfgV (.moveM i) v [] [] zBuf nStk [] lStk [] mStk mTmp pStk [] [] [])
      (C.cfgV (if h : i.val + 1 < C.c + 1 then .dblM ⟨i.val + 1, h⟩ else .copyPToCand)
        v' [] [] zBuf nStk [] lStk [] (List.replicate (mTmp.length + mStk.length) ()) [] pStk [] [] [])
      (mTmp.length + 1) := by
  induction mTmp generalizing mStk v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, cond_false, upd_mTmp, List.length_nil, Nat.zero_add, cfgV]
    split_ifs <;> (congr 1; congr 1; congr 1; rw [← list_unit_eq_replicate mStk])
  | cons u tl ih =>
    have hstep : C.N.step (C.cfgV (.moveM i) v [] [] zBuf nStk [] lStk [] mStk (u :: tl) pStk [] [] []) =
        some (C.cfgV (.moveM i) (some true, v.2) [] [] zBuf nStk [] lStk [] (() :: mStk) tl pStk [] [] []) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (() :: mStk) (some true, v.2)
    refine ⟨v', ?_⟩
    have h1 : tl.length + (() :: mStk).length = (u :: tl).length + mStk.length := by simp; omega
    rw [h1] at hrec
    exact rIn_step_trans hstep hrec
lemma dblMAll_run (r : ℕ) (hr : r ≤ C.c + 1) (zBuf : List Bool)
    (nStk lStk pStk : List Unit) (k : ℕ) (v : C.σN) (hr_pos : 0 < r) :
    let i : Fin (C.c + 1) := ⟨C.c + 1 - r, by omega⟩
    ∃ v', rIn C.N (C.cfgV (.dblM i) v [] [] zBuf nStk [] lStk [] (List.replicate k ()) [] pStk [] [] [])
      (C.cfgV .copyPToCand v' [] [] zBuf nStk [] lStk [] (List.replicate (2 ^ r * k) ()) [] pStk [] [] [])
      (r * (3 * 2 ^ r * k + 2)) := by
  induction r generalizing k v with
  | zero => omega
  | succ r' ih =>
    intro i
    obtain ⟨v1, h1⟩ := C.dblMOne_run i zBuf nStk lStk (List.replicate k ()) [] pStk v
    simp only [List.length_replicate, List.length_nil, Nat.add_zero] at h1
    obtain ⟨v2, h2⟩ := C.moveMOne_run i zBuf nStk lStk [] (List.replicate (2 * k) ()) pStk v1
    simp only [List.length_replicate, List.length_nil, Nat.add_zero] at h2
    by_cases hr' : r' = 0
    · subst hr'
      have hnot : ¬(i.val + 1 < C.c + 1) := by dsimp [i]; omega
      simp only [hnot, dite_false] at h2
      refine ⟨v2, rIn_mono (rIn_trans h1 h2) ?_⟩
      simp; omega
    · have hlt : i.val + 1 < C.c + 1 := by dsimp [i]; omega
      simp only [hlt, dite_true] at h2
      have hi' : (⟨i.val + 1, hlt⟩ : Fin (C.c + 1)) = ⟨C.c + 1 - r', by omega⟩ := by
        ext; dsimp [i]; omega
      rw [hi'] at h2
      obtain ⟨v3, h3⟩ := ih (by omega) (2 * k) v2 (by omega)
      have hpow : 2 ^ r' * (2 * k) = 2 ^ (r' + 1) * k := by rw [pow_succ]; ring
      rw [hpow] at h3
      refine ⟨v3, rIn_mono (rIn_trans (rIn_trans h1 h2) h3) ?_⟩
      have h1 : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow _ 2 (by norm_num)
      have h2pow : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ]; ring
      nlinarith
lemma findE_run (zBuf : List Bool) (n : ℕ) (hn : 2 ≤ n) :
    let d := C.c + 2
    let e := ampE d n
    ∀ (cur : ℕ) (hcur : cur ≤ e) (v : C.σN),
      ∃ v' nRem cRem cTmp',
        rIn C.N
          (C.cfgV .copyPToCand v [] [] zBuf (List.replicate n ()) []
            (List.replicate (2 ^ cur) ()) []
            (List.replicate (2 ^ ((C.c + 1) * cur + 1)) ()) []
            (List.replicate (2 ^ (d * cur + 1)) ()) [] [] [])
          (C.cfgV .mainLoop v' [] [] zBuf [] nRem
            (List.replicate (2 ^ e) ()) []
            (List.replicate (2 ^ ((C.c + 1) * e + 1)) ()) []
            (List.replicate (2 ^ (d * e + 1)) ()) cRem cTmp' [])
          ((e - cur + 1) * ((6 * d + 12) * 2 ^ d * (n + 1) + 20)) ∧
        nRem.length ≤ n ∧ cRem.length ≤ 2 ^ d * n ∧ cTmp'.length ≤ 2 ^ d * n := by
  intro d e cur hcur v
  generalize hdiff : e - cur = rem
  induction rem generalizing cur v with
  | zero =>
    have hcur_eq : cur = e := by omega
    subst hcur_eq
    obtain ⟨v1, h1⟩ := C.copyPToCand_run zBuf (List.replicate n ())
      (List.replicate (2 ^ e) ()) (List.replicate (2 ^ ((C.c + 1) * e + 1)) ())
      (List.replicate (2 ^ (d * e + 1)) ()) [] [] v
    simp only [List.length_replicate, List.append_nil] at h1
    obtain ⟨v2, h2⟩ := C.restoreP_run zBuf (List.replicate n ())
      (List.replicate (2 ^ e) ()) (List.replicate (2 ^ ((C.c + 1) * e + 1)) ())
      [] (List.replicate (2 ^ (d * e + 1)) ()) (List.replicate (2 ^ (d * e + 1)) ()) v1
    simp only [List.length_replicate, List.append_nil] at h2
    obtain ⟨v3, h3⟩ := C.dblCandAll_run d le_rfl zBuf (List.replicate n ())
      (List.replicate (2 ^ e) ()) (List.replicate (2 ^ ((C.c + 1) * e + 1)) ())
      (List.replicate (2 ^ (d * e + 1)) ()) (2 ^ (d * e + 1)) v2 (by omega)
    have hidx0 : (⟨C.c + 2 - d, by omega⟩ : Fin (C.c + 2)) = ⟨0, by omega⟩ := by ext; dsimp [d]; omega
    rw [hidx0] at h3
    have hcand_pow : 2 ^ d * 2 ^ (d * e + 1) = 2 ^ (d * (e + 1) + 1) := by
      rw [← pow_add]; congr 1; ring
    rw [hcand_pow] at h3
    have hcmp := C.cmpCandN_run zBuf (List.replicate n ()) []
      (List.replicate (2 ^ e) ()) (List.replicate (2 ^ ((C.c + 1) * e + 1)) ())
      (List.replicate (2 ^ (d * e + 1)) ()) (List.replicate (2 ^ (d * (e + 1) + 1)) ()) [] v3
    have hgt : ¬(2 ^ (d * (e + 1) + 1) ≤ n) := by
      have := (ampE_bounds (d := d) (by dsimp [d]; omega) hn).2
      dsimp [e]; omega
    simp only [List.length_replicate, hgt, ite_false] at hcmp
    obtain ⟨v4, nRem, cRem, cTmp', h4, hnr, hcr, hct⟩ := hcmp
    have hp_le_n : 2 ^ (d * e + 1) ≤ n := (ampE_bounds (d := d) (by dsimp [d]; omega) hn).1
    have hcand_le : 2 ^ (d * (e + 1) + 1) ≤ 2 ^ d * n := by
      rw [← hcand_pow]; exact Nat.mul_le_mul_left (2 ^ d) hp_le_n
    simp only [List.length_nil, Nat.add_zero] at hnr hcr hct
    refine ⟨v4, nRem, cRem, cTmp', rIn_mono (rIn_trans (rIn_trans (rIn_trans h1 h2) h3) h4) ?_,
      by omega, by omega, by omega⟩
    have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    nlinarith
  | succ rem' ih =>
    have hcur_lt : cur < e := by omega
    obtain ⟨v1, h1⟩ := C.copyPToCand_run zBuf (List.replicate n ())
      (List.replicate (2 ^ cur) ()) (List.replicate (2 ^ ((C.c + 1) * cur + 1)) ())
      (List.replicate (2 ^ (d * cur + 1)) ()) [] [] v
    simp only [List.length_replicate, List.append_nil] at h1
    obtain ⟨v2, h2⟩ := C.restoreP_run zBuf (List.replicate n ())
      (List.replicate (2 ^ cur) ()) (List.replicate (2 ^ ((C.c + 1) * cur + 1)) ())
      [] (List.replicate (2 ^ (d * cur + 1)) ()) (List.replicate (2 ^ (d * cur + 1)) ()) v1
    simp only [List.length_replicate, List.append_nil] at h2
    obtain ⟨v3, h3⟩ := C.dblCandAll_run d le_rfl zBuf (List.replicate n ())
      (List.replicate (2 ^ cur) ()) (List.replicate (2 ^ ((C.c + 1) * cur + 1)) ())
      (List.replicate (2 ^ (d * cur + 1)) ()) (2 ^ (d * cur + 1)) v2 (by omega)
    have hidx0 : (⟨C.c + 2 - d, by omega⟩ : Fin (C.c + 2)) = ⟨0, by omega⟩ := by ext; dsimp [d]; omega
    rw [hidx0] at h3
    have hcand_pow : 2 ^ d * 2 ^ (d * cur + 1) = 2 ^ (d * (cur + 1) + 1) := by
      rw [← pow_add]; congr 1; ring
    rw [hcand_pow] at h3
    have hcand_le_n : 2 ^ (d * (cur + 1) + 1) ≤ n := by
      have h1' : d * (cur + 1) + 1 ≤ d * e + 1 := by
        have := Nat.mul_le_mul_left d (show cur + 1 ≤ e by omega); omega
      exact le_trans (Nat.pow_le_pow_right (by norm_num) h1') (ampE_bounds (d := d) (by dsimp [d]; omega) hn).1
    have hp_le_n : 2 ^ (d * cur + 1) ≤ n := by
      have h1' : d * cur + 1 ≤ d * (cur + 1) + 1 := by
        have := Nat.mul_le_mul_left d (Nat.le_succ cur)
        rw [Nat.succ_eq_add_one] at this; omega
      exact le_trans (Nat.pow_le_pow_right (by norm_num) h1') hcand_le_n
    have hcmp := C.cmpCandN_run zBuf (List.replicate n ()) []
      (List.replicate (2 ^ cur) ()) (List.replicate (2 ^ ((C.c + 1) * cur + 1)) ())
      (List.replicate (2 ^ (d * cur + 1)) ()) (List.replicate (2 ^ (d * (cur + 1) + 1)) ()) [] v3
    simp only [List.length_replicate, List.length_nil, Nat.add_zero, hcand_le_n, ite_true] at hcmp
    obtain ⟨v4, h4⟩ := hcmp
    obtain ⟨v5, h5⟩ := C.cmpRestoreTrue_run zBuf
      (List.replicate (n - 2 ^ (d * (cur + 1) + 1)) ())
      (List.replicate (2 ^ (d * (cur + 1) + 1)) ())
      (List.replicate (2 ^ cur) ()) (List.replicate (2 ^ ((C.c + 1) * cur + 1)) ())
      (List.replicate (2 ^ (d * cur + 1)) ()) (List.replicate (2 ^ (d * (cur + 1) + 1)) ()) v4
    simp only [List.length_replicate, Nat.add_sub_of_le hcand_le_n] at h5
    obtain ⟨v6, h6⟩ := C.clearPForStep_run zBuf (List.replicate n ())
      (List.replicate (2 ^ cur) ()) (List.replicate (2 ^ ((C.c + 1) * cur + 1)) ())
      (List.replicate (2 ^ (d * cur + 1)) ()) (List.replicate (2 ^ (d * (cur + 1) + 1)) ()) v5
    simp only [List.length_replicate] at h6
    obtain ⟨v7, h7⟩ := C.moveCandTmpToP_run zBuf (List.replicate n ())
      (List.replicate (2 ^ cur) ()) (List.replicate (2 ^ ((C.c + 1) * cur + 1)) ())
      [] (List.replicate (2 ^ (d * (cur + 1) + 1)) ()) v6
    simp only [List.length_replicate, List.length_nil, Nat.add_zero] at h7
    obtain ⟨v8, h8⟩ := C.dblL_run zBuf (List.replicate n ())
      (List.replicate (2 ^ cur) ()) [] (List.replicate (2 ^ ((C.c + 1) * cur + 1)) ())
      (List.replicate (2 ^ (d * (cur + 1) + 1)) ()) v7
    simp only [List.length_replicate, List.length_nil, Nat.add_zero] at h8
    obtain ⟨v9, h9⟩ := C.moveL_run zBuf (List.replicate n ())
      [] (List.replicate (2 * 2 ^ cur) ()) (List.replicate (2 ^ ((C.c + 1) * cur + 1)) ())
      (List.replicate (2 ^ (d * (cur + 1) + 1)) ()) v8
    simp only [List.length_replicate, List.length_nil, Nat.add_zero] at h9
    have hl_pow : 2 * 2 ^ cur = 2 ^ (cur + 1) := by rw [pow_succ']
    rw [hl_pow] at h8 h9
    obtain ⟨v10, h10⟩ := C.dblMAll_run (C.c + 1) le_rfl zBuf (List.replicate n ())
      (List.replicate (2 ^ (cur + 1)) ()) (List.replicate (2 ^ (d * (cur + 1) + 1)) ())
      (2 ^ ((C.c + 1) * cur + 1)) v9 (by omega)
    have hidxm0 : (⟨C.c + 1 - (C.c + 1), by omega⟩ : Fin (C.c + 1)) = ⟨0, by omega⟩ := by ext; simp
    rw [hidxm0] at h10
    have hm_pow : 2 ^ (C.c + 1) * 2 ^ ((C.c + 1) * cur + 1) = 2 ^ ((C.c + 1) * (cur + 1) + 1) := by
      rw [← pow_add]; congr 1; ring
    rw [hm_pow] at h10
    obtain ⟨vEnd, nRem, cRem, cTmp', hrec, hnr, hcr, hct⟩ := ih (cur + 1) (by omega) v10 (by omega)
    have hl_le_n : 2 ^ cur ≤ n := by
      have hposd : 0 < d := by dsimp [d]; omega
      have hmul1 : cur ≤ d * cur := Nat.le_mul_of_pos_left cur hposd
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ_of_le hmul1)) hp_le_n
    have hcd : C.c + 1 ≤ d := by dsimp [d]; omega
    have hm_le_n : 2 ^ ((C.c + 1) * cur + 1) ≤ n := by
      have hmul : (C.c + 1) * cur ≤ d * cur := Nat.mul_le_mul_right cur hcd
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hmul 1)) hp_le_n
    have h2c1_le_2d : 2 ^ (C.c + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by dsimp [d]; omega)
    have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    have hstep_all := rIn_trans h1 (rIn_trans h2 (rIn_trans h3 (rIn_trans h4
      (rIn_trans h5 (rIn_trans h6 (rIn_trans h7 (rIn_trans h8 (rIn_trans h9 (rIn_trans h10 hrec)))))))))
    refine ⟨vEnd, nRem, cRem, cTmp', rIn_mono hstep_all ?_, hnr, hcr, hct⟩
    have hsub : e - (cur + 1) + 1 + 1 = e - cur + 1 := by omega
    have hiter_le :
        (2 ^ (d * cur + 1) + 1) + (2 ^ (d * cur + 1) + 1) +
        d * (3 * 2 ^ d * 2 ^ (d * cur + 1) + 2) +
        (2 * 2 ^ (d * (cur + 1) + 1) + 1) + (2 ^ (d * (cur + 1) + 1) + 1) +
        (2 ^ (d * cur + 1) + 1) + (2 ^ (d * (cur + 1) + 1) + 1) +
        (2 ^ cur + 1) + (2 * 2 ^ cur + 1) +
        (C.c + 1) * (3 * 2 ^ (C.c + 1) * 2 ^ ((C.c + 1) * cur + 1) + 2) ≤
        (6 * d + 12) * 2 ^ d * (n + 1) + 20 := by
      have h1a : 3 * 2 ^ d * 2 ^ (d * cur + 1) ≤ 3 * 2 ^ d * n := Nat.mul_le_mul_left _ hp_le_n
      have h1b : d * (3 * 2 ^ d * 2 ^ (d * cur + 1) + 2) ≤ 3 * d * 2 ^ d * n + 2 * d := by nlinarith
      have h2a : 2 ^ (C.c + 1) * 2 ^ ((C.c + 1) * cur + 1) ≤ 2 ^ d * n :=
        Nat.mul_le_mul h2c1_le_2d hm_le_n
      have h2b : (C.c + 1) * (3 * 2 ^ (C.c + 1) * 2 ^ ((C.c + 1) * cur + 1) + 2) ≤
          d * (3 * 2 ^ d * n + 2) :=
        Nat.mul_le_mul hcd (by linarith [h2a])
      have h3 : (2 ^ (d * cur + 1) + 1) + (2 ^ (d * cur + 1) + 1) +
          (2 * 2 ^ (d * (cur + 1) + 1) + 1) + (2 ^ (d * (cur + 1) + 1) + 1) +
          (2 ^ (d * cur + 1) + 1) + (2 ^ (d * (cur + 1) + 1) + 1) +
          (2 ^ cur + 1) + (2 * 2 ^ cur + 1) ≤ 10 * n + 8 := by omega
      have h4' : 3 * d * 2 ^ d * n + 2 * d + d * (3 * 2 ^ d * n + 2) ≤
          6 * d * 2 ^ d * n + 4 * d := by nlinarith
      have h5' : 6 * d * 2 ^ d * n + 4 * d + (10 * n + 8) ≤
          (6 * d + 12) * 2 ^ d * (n + 1) + 20 := by nlinarith
      linarith
    have hmul_split : (e - cur + 1) * ((6 * d + 12) * 2 ^ d * (n + 1) + 20) =
        ((6 * d + 12) * 2 ^ d * (n + 1) + 20) +
        (e - (cur + 1) + 1) * ((6 * d + 12) * 2 ^ d * (n + 1) + 20) := by
      rw [← hsub, Nat.add_mul, one_mul, add_comm]
    linarith
/- ### Phase 3: Main loop over `m` blocks -/
lemma loadBlock_run (zTmp zBuf : List Bool) (nRem lStk lTmp mStk pStk cRem cTmp outRev : List Unit)
    (outRevB : List Bool) (v : C.σN) :
    ∃ v', rIn C.N
      (C.cfgV .loadBlock v [] zTmp zBuf [] nRem lStk lTmp mStk [] pStk cRem cTmp outRevB)
      (C.cfgV .restoreL v' [] ((zBuf.take lStk.length).reverse ++ zTmp) (zBuf.drop lStk.length)
        [] nRem [] (List.replicate (lStk.length + lTmp.length) ()) mStk [] pStk cRem cTmp outRevB)
      (2 * lStk.length + 1) := by
  induction lStk generalizing zTmp zBuf lTmp v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, cond_false, upd_lStk, List.length_nil, List.take_zero, List.reverse_nil,
      List.nil_append, List.drop_zero, Nat.zero_add, cfgV]
    congr 1; congr 1; congr 1; rw [← list_unit_eq_replicate lTmp]
  | cons u ls ih =>
    have hstep1 : C.N.step
        (C.cfgV .loadBlock v [] zTmp zBuf [] nRem (u :: ls) lTmp mStk [] pStk cRem cTmp outRevB) =
        some (C.cfgV .loadBlockBit (some true, v.2) [] zTmp zBuf [] nRem ls (() :: lTmp) mStk [] pStk cRem cTmp outRevB) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    cases zBuf with
    | nil =>
      have hstep2 : C.N.step
          (C.cfgV .loadBlockBit (some true, v.2) [] zTmp [] [] nRem ls (() :: lTmp) mStk [] pStk cRem cTmp outRevB) =
          some (C.cfgV .loadBlock (none, v.2) [] zTmp [] [] nRem ls (() :: lTmp) mStk [] pStk cRem cTmp outRevB) := by
        rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
      obtain ⟨v', hrec⟩ := ih zTmp [] (() :: lTmp) (none, v.2)
      refine ⟨v', ?_⟩
      have h1 : ls.length + (() :: lTmp).length = (u :: ls).length + lTmp.length := by
        simp only [List.length_cons]; omega
      rw [h1] at hrec
      have h2 := rIn_mono (rIn_trans (rIn_trans (rIn_step hstep1) (rIn_step hstep2)) hrec)
        (B₂ := 2 * (u :: ls).length + 1) (by simp only [List.length_cons]; omega)
      rw [List.take_nil, List.drop_nil, List.reverse_nil, List.nil_append] at h2 ⊢
      exact h2
    | cons b bs =>
      have hstep2 : C.N.step
          (C.cfgV .loadBlockBit (some true, v.2) [] zTmp (b :: bs) [] nRem ls (() :: lTmp) mStk [] pStk cRem cTmp outRevB) =
          some (C.cfgV .loadBlock (some b, v.2) [] (b :: zTmp) bs [] nRem ls (() :: lTmp) mStk [] pStk cRem cTmp outRevB) := by
        rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
      obtain ⟨v', hrec⟩ := ih (b :: zTmp) bs (() :: lTmp) (some b, v.2)
      refine ⟨v', ?_⟩
      have h1 : ls.length + (() :: lTmp).length = (u :: ls).length + lTmp.length := by
        simp only [List.length_cons]; omega
      rw [h1] at hrec
      have h2 := rIn_mono (rIn_trans (rIn_trans (rIn_step hstep1) (rIn_step hstep2)) hrec)
        (B₂ := 2 * (u :: ls).length + 1) (by simp only [List.length_cons]; omega)
      simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons, List.reverse_cons,
        List.append_assoc] at h2 ⊢
      exact h2
lemma restoreL_run (zTmp zBuf : List Bool) (nRem lStk lTmp mStk pStk cRem cTmp : List Unit)
    (outRev : List Bool) (v : C.σN) :
    ∃ v', rIn C.N
      (C.cfgV .restoreL v [] zTmp zBuf [] nRem lStk lTmp mStk [] pStk cRem cTmp outRev)
      (C.cfgV .pushToMf v' [] zTmp zBuf [] nRem (List.replicate (lTmp.length + lStk.length) ()) [] mStk [] pStk cRem cTmp outRev)
      (lTmp.length + 1) := by
  induction lTmp generalizing lStk v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil, Option.map_none,
      Option.isSome_none, cond_false, upd_lTmp, List.length_nil, Nat.zero_add, cfgV]
    congr 1; congr 1; congr 1; rw [← list_unit_eq_replicate lStk]
  | cons u tl ih =>
    have hstep : C.N.step
        (C.cfgV .restoreL v [] zTmp zBuf [] nRem lStk (u :: tl) mStk [] pStk cRem cTmp outRev) =
        some (C.cfgV .restoreL (some true, v.2) [] zTmp zBuf [] nRem (() :: lStk) tl mStk [] pStk cRem cTmp outRev) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v', hrec⟩ := ih (() :: lStk) (some true, v.2)
    refine ⟨v', ?_⟩
    have h1 : tl.length + (() :: lStk).length = (u :: tl).length + lStk.length := by simp; omega
    rw [h1] at hrec
    exact rIn_step_trans hstep hrec
lemma pushToMf_run (zTmp zBuf : List Bool) (nRem lStk mStk pStk cRem cTmp : List Unit)
    (outRev : List Bool) (inp : List Bool) (v : C.σN) :
    rIn C.N
      ⟨some (Sum.inl .pushToMf), v,
        C.mkStk [] zTmp zBuf [] nRem lStk [] mStk [] pStk cRem cTmp outRev
          (update C.empSub C.M.tm.k₀ (inp.map C.M.inputAlphabet.symm))⟩
      (C.liftCfg [] [] zBuf [] nRem lStk [] mStk [] pStk cRem cTmp outRev
        (initList C.M.tm ((zTmp.reverse ++ inp).map C.M.inputAlphabet.symm)))
      (zTmp.length + 1) := by
  induction zTmp generalizing inp v with
  | nil =>
    refine rIn_step ?_
    rw [C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, upd_zTmp, List.reverse_nil, List.nil_append, liftCfg, initList, Option.map_some]
    congr 1; congr 1; congr 1; funext k
    by_cases hk : k = C.M.tm.k₀
    · subst hk; simp [update]
    · simp [update, hk, empSub]
  | cons b tl ih =>
    have hstep : C.N.step
        ⟨some (Sum.inl .pushToMf), v,
          C.mkStk [] (b :: tl) zBuf [] nRem lStk [] mStk [] pStk cRem cTmp outRev
            (update C.empSub C.M.tm.k₀ (inp.map C.M.inputAlphabet.symm))⟩ =
        some ⟨some (Sum.inl .pushToMf), (some b, v.2),
          C.mkStk [] tl zBuf [] nRem lStk [] mStk [] pStk cRem cTmp outRev
            (update C.empSub C.M.tm.k₀ ((b :: inp).map C.M.inputAlphabet.symm))⟩ := by
      rw [C.step_cfg]
      simp only [ctrlStmt, TM2.stepAux, mkStk, List.head?_cons, List.tail_cons, Option.isSome_some,
        cond_true, Option.getD_some, upd_zTmp, upd_sub, update_self, update_idem,
        List.map_cons]; rfl
    have h1 := rIn_step_trans hstep (ih (b :: inp) (some b, v.2))
    simpa [List.reverse_cons, List.append_assoc] using h1
lemma afterMf_run (zBuf : List Bool) (nRem lStk mStk pStk cRem cTmp : List Unit)
    (outRev y : List Bool) (v : C.σN) :
    ∃ v', rIn C.N
      ⟨some (Sum.inl .afterMf), v,
        C.mkStk [] [] zBuf [] nRem lStk [] mStk [] pStk cRem cTmp outRev
          (update C.empSub C.M.tm.k₁ (y.map C.M.outputAlphabet.symm))⟩
      (C.cfgV .mainLoop v' [] [] zBuf [] nRem lStk [] mStk [] pStk cRem cTmp
        ((delimit y).reverse ++ outRev))
      (y.length + 1) := by
  induction y generalizing outRev v with
  | nil =>
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [C.step_cfg]
    simp only [ctrlStmt, TM2.stepAux, mkStk, update_self, List.map_nil, List.head?_nil,
      List.tail_nil, Option.map_none, Option.isSome_none, cond_false, upd_sub, upd_outRev, delimit,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, cfgV]
    congr 1; congr 1; congr 1; funext k
    by_cases hk : k = C.M.tm.k₁
    · subst hk; simp [update, empSub]
    · simp [update, hk, empSub]
  | cons b tl ih =>
    have hstep : C.N.step
        ⟨some (Sum.inl .afterMf), v,
          C.mkStk [] [] zBuf [] nRem lStk [] mStk [] pStk cRem cTmp outRev
            (update C.empSub C.M.tm.k₁ ((b :: tl).map C.M.outputAlphabet.symm))⟩ =
        some ⟨some (Sum.inl .afterMf), (some b, v.2),
          C.mkStk [] [] zBuf [] nRem lStk [] mStk [] pStk cRem cTmp (b :: true :: outRev)
            (update C.empSub C.M.tm.k₁ (tl.map C.M.outputAlphabet.symm))⟩ := by
      rw [C.step_cfg]
      simp only [ctrlStmt, TM2.stepAux, mkStk, update_self, List.map_cons, List.head?_cons,
        List.tail_cons, Option.map_some, Equiv.apply_symm_apply, Option.isSome_some, cond_true,
        Option.getD_some, upd_sub, update_idem, upd_outRev]; rfl
    obtain ⟨v', hrec⟩ := ih (b :: true :: outRev) (some b, v.2)
    refine ⟨v', ?_⟩
    have hrev : (delimit tl).reverse ++ b :: true :: outRev =
        (delimit (b :: tl)).reverse ++ outRev := by
      simp [delimit, List.reverse_cons, List.append_assoc]
    rw [hrev] at hrec
    exact rIn_step_trans hstep hrec
lemma mainLoop_run (ℓ : ℕ) (nRem pStk cRem cTmp : List Unit) :
    ∀ (m : ℕ) (zBuf outRev : List Bool) (v : C.σN),
      ∃ v', rIn C.N
        (C.cfgV .mainLoop v [] [] zBuf [] nRem (List.replicate ℓ ()) []
          (List.replicate m ()) [] pStk cRem cTmp outRev)
        (C.cfgV (.clearAux 0) v' [] [] (zBuf.drop (m * ℓ)) [] nRem (List.replicate ℓ ()) []
          [] [] pStk cRem cTmp
          ((encList ((List.range m).map fun j => C.f ((zBuf.drop (j * ℓ)).take ℓ))).reverse ++ outRev))
        (m * (5 * ℓ + (tmMaxPush C.M.tm + 1) * C.M.time.eval ℓ + 6) + 1) := by
  intro m
  induction m with
  | zero =>
    intro zBuf outRev v
    simp only [Nat.zero_mul, Nat.zero_add]
    refine ⟨(none, v.2), rIn_step ?_⟩
    rw [cfgV, C.step_cfg]
    simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, encList, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
  | succ m' ih =>
    intro zBuf outRev v
    have hstep0 : C.N.step
        (C.cfgV .mainLoop v [] [] zBuf [] nRem (List.replicate ℓ ()) []
          (List.replicate (m' + 1) ()) [] pStk cRem cTmp outRev) =
        some (C.cfgV .loadBlock (some true, v.2) [] [] zBuf [] nRem (List.replicate ℓ ()) []
          (List.replicate m' ()) [] pStk cRem cTmp outRev) := by
      rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, List.replicate_succ, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
    obtain ⟨v1, h1⟩ := C.loadBlock_run [] zBuf nRem (List.replicate ℓ ()) []
      (List.replicate m' ()) pStk cRem cTmp [] outRev (some true, v.2)
    simp only [List.length_replicate, List.length_nil, Nat.add_zero, List.append_nil] at h1
    obtain ⟨v2, h2⟩ := C.restoreL_run (zBuf.take ℓ).reverse (zBuf.drop ℓ) nRem []
      (List.replicate ℓ ()) (List.replicate m' ()) pStk cRem cTmp outRev v1
    simp only [List.length_replicate, List.length_nil, Nat.add_zero] at h2
    have hpush := C.pushToMf_run (zBuf.take ℓ).reverse (zBuf.drop ℓ) nRem (List.replicate ℓ ())
      (List.replicate m' ()) pStk cRem cTmp outRev [] v2
    simp only [List.reverse_reverse, List.append_nil, List.map_nil] at hpush
    have hemp_upd : update C.empSub C.M.tm.k₀ [] = C.empSub := by
      funext k; by_cases hk : k = C.M.tm.k₀
      · subst hk; rw [update_self]; rfl
      · rw [update_of_ne hk]
    rw [hemp_upd] at hpush
    obtain ⟨⟨nF, hnF⟩, htimeF⟩ := C.M.outputsFun (zBuf.take ℓ)
    have hlF := C.iterate_lift_to_halt [] [] (zBuf.drop ℓ) [] nRem
      (List.replicate ℓ ()) [] (List.replicate m' ()) [] pStk cRem cTmp outRev
      nF _ _ _ (by simp [initList]) hnF
    have hrunF : rIn C.N
        (C.liftCfg [] [] (zBuf.drop ℓ) [] nRem (List.replicate ℓ ()) [] (List.replicate m' ()) []
          pStk cRem cTmp outRev (initList C.M.tm ((zBuf.take ℓ).map C.M.inputAlphabet.symm)))
        ⟨some (Sum.inl .afterMf), (none, C.M.tm.initialState),
          C.mkStk [] [] (zBuf.drop ℓ) [] nRem (List.replicate ℓ ()) [] (List.replicate m' ()) []
            pStk cRem cTmp outRev
            (update C.empSub C.M.tm.k₁ ((C.f (zBuf.take ℓ)).map C.M.outputAlphabet.symm))⟩
        (C.M.time.eval ℓ) := by
      refine ⟨nF, le_trans htimeF (poly_eval_mono C.M.time (List.length_take_le ℓ zBuf)), ?_⟩
      refine hlF.trans ?_
      congr 1; congr 1; congr 1; funext k
      by_cases hk : k = C.M.tm.k₁
      · subst hk; simp [update, haltList]
      · simp [update, haltList, hk, empSub]
    obtain ⟨v3, h3⟩ := C.afterMf_run (zBuf.drop ℓ) nRem (List.replicate ℓ ())
      (List.replicate m' ()) pStk cRem cTmp outRev (C.f (zBuf.take ℓ)) (none, C.M.tm.initialState)
    obtain ⟨v4, h4⟩ := ih (zBuf.drop ℓ) ((delimit (C.f (zBuf.take ℓ))).reverse ++ outRev) v3
    have hfx_len : (C.f (zBuf.take ℓ)).length ≤ ℓ + tmMaxPush C.M.tm * C.M.time.eval ℓ := by
      have hlen1 := tm2_output_length_le C.M (zBuf.take ℓ)
      dsimp only [id] at hlen1
      have hlt : (zBuf.take ℓ).length ≤ ℓ := List.length_take_le ℓ zBuf
      have htm : C.M.time.eval (zBuf.take ℓ).length ≤ C.M.time.eval ℓ :=
        poly_eval_mono C.M.time hlt
      have hmul : tmMaxPush C.M.tm * C.M.time.eval (zBuf.take ℓ).length ≤
          tmMaxPush C.M.tm * C.M.time.eval ℓ := Nat.mul_le_mul_left _ htm
      omega
    have hdrop_eq : (zBuf.drop ℓ).drop (m' * ℓ) = zBuf.drop ((m' + 1) * ℓ) := by
      rw [List.drop_drop]; congr 1; ring
    have henc_eq :
        (encList ((List.range m').map fun j => C.f (((zBuf.drop ℓ).drop (j * ℓ)).take ℓ))).reverse ++
          ((delimit (C.f (zBuf.take ℓ))).reverse ++ outRev) =
        (encList ((List.range (m' + 1)).map fun j => C.f ((zBuf.drop (j * ℓ)).take ℓ))).reverse ++
          outRev := by
      unfold encList
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons,
        List.flatten_cons, List.reverse_append, List.append_assoc]
      congr 1
      · congr 1; congr 1
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply]
        have hdj : (zBuf.drop ℓ).drop (j * ℓ) = zBuf.drop (j.succ * ℓ) := by
          rw [List.drop_drop]; congr 1; simp [Nat.succ_mul, add_comm]
        rw [hdj]
      · simp
    rw [hdrop_eq, henc_eq] at h4
    have htake_len : (zBuf.take ℓ).reverse.length ≤ ℓ := by simp [List.length_take_le]
    refine ⟨v4, rIn_mono
      (rIn_step_trans hstep0 (rIn_trans h1 (rIn_trans h2 (rIn_trans hpush (rIn_trans hrunF (rIn_trans h3 h4))))))
      ?_⟩
    have hmul_step : (m' + 1) * (5 * ℓ + (tmMaxPush C.M.tm + 1) * C.M.time.eval ℓ + 6) + 1 =
        (5 * ℓ + (tmMaxPush C.M.tm + 1) * C.M.time.eval ℓ + 6) +
        (m' * (5 * ℓ + (tmMaxPush C.M.tm + 1) * C.M.time.eval ℓ + 6) + 1) := by ring
    nlinarith
lemma initList_N (z : List Bool) :
    initList C.N z = C.cfgV .readIO (none, C.M.tm.initialState) z [] [] [] [] [] [] [] [] [] [] [] [] := by
  simp only [initList, N, cfgV]
  congr 1; funext k; rcases k with ak | k'
  · cases ak <;> simp [mkStk] <;> rfl
  · simp [mkStk, empSub]
lemma ampG_isPolyTime : Nonempty (TM2ComputableInPolyTime id id (ampG C.c C.f)) := by
  let d := C.c + 2
  let Bpush := tmMaxPush C.M.tm
  let P_find : Polynomial ℕ :=
    (Polynomial.X + 1) * (Polynomial.C ((6 * d + 12) * 2 ^ d) * (Polynomial.X + 1) + 20)
  let P_loop : Polynomial ℕ :=
    Polynomial.X * (5 * Polynomial.X + Polynomial.C (Bpush + 1) * C.M.time + 6) + 1
  let P_out : Polynomial ℕ :=
    Polynomial.X * (2 * Polynomial.X + Polynomial.C (2 * Bpush) * C.M.time + 2)
  let P_time : Polynomial ℕ :=
    4 * Polynomial.X + 30 + P_find + P_loop + Polynomial.C (2 * 2 ^ d + 6) * Polynomial.X + P_out + 20
  refine ⟨{
    tm := C.N
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := P_time
    outputsFun := fun z => ?_
  }⟩
  have hrun : rIn C.N (initList C.N z) (haltList C.N (ampG C.c C.f z)) (P_time.eval z.length) := by
    rw [C.initList_N]
    obtain ⟨v1, h1⟩ := C.readIO_run z [] [] (none, C.M.tm.initialState)
    simp only [List.append_nil] at h1
    obtain ⟨v2, h2⟩ := C.revZ_run z.reverse [] (List.replicate z.length ()) [()] [(), ()] [(), ()] v1
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
    by_cases hz2 : z.length < 2
    · have hamp : ampG C.c C.f z = [] := by unfold ampG; exact if_pos hz2
      rw [hamp]
      cases hzlen : z.length with
      | zero =>
        rw [hzlen] at h1 h2
        have hst : C.N.step (C.cfgV .checkGe2 v2 [] [] z [] [] [()] [] [(), ()] [] [(), ()] [] [] []) =
            some (C.cfgV (.clearAux 0) (none, v2.2) [] [] z [] [] [()] [] [(), ()] [] [(), ()] [] [] []) := by
          rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
        obtain ⟨v3, h3⟩ := C.clearAuxAll_run (none, v2.2) [] [] z [] [] [()] [] [(), ()] [] [(), ()] [] [] []
        have h4 := C.revOut_run [] [] v3
        refine rIn_mono (rIn_trans h1 (rIn_trans h2 (rIn_step_trans hst (rIn_trans h3 h4)))) ?_
        simp [P_time, P_find, P_loop, P_out, hzlen]
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0
        rw [hzlen] at h1 h2
        have hst1 : C.N.step (C.cfgV .checkGe2 v2 [] [] z [()] [] [()] [] [(), ()] [] [(), ()] [] [] []) =
            some (C.cfgV .checkGe2b (some true, v2.2) [] [] z [] [()] [()] [] [(), ()] [] [(), ()] [] [] []) := by
          rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
        have hst2 : C.N.step (C.cfgV .checkGe2b (some true, v2.2) [] [] z [] [()] [()] [] [(), ()] [] [(), ()] [] [] []) =
            some (C.cfgV (.clearAux 0) (none, v2.2) [] [] z [] [()] [()] [] [(), ()] [] [(), ()] [] [] []) := by
          rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
        obtain ⟨v3, h3⟩ := C.clearAuxAll_run (none, v2.2) [] [] z [] [()] [()] [] [(), ()] [] [(), ()] [] [] []
        have h4 := C.revOut_run [] [] v3
        refine rIn_mono (rIn_trans h1 (rIn_trans h2 (rIn_step_trans hst1 (rIn_step_trans hst2 (rIn_trans h3 h4))))) ?_
        simp [P_time, P_find, P_loop, P_out, hzlen]; omega
    · have hn2 : 2 ≤ z.length := by omega
      have hamp : ampG C.c C.f z =
          encList ((List.range (ampM C.c z.length)).map fun j =>
            C.f ((z.drop (j * ampL d z.length)).take (ampL d z.length))) := by
        unfold ampG; exact if_neg hz2
      rw [hamp]
      have hrep2 : List.replicate z.length () = () :: () :: List.replicate (z.length - 2) () := by
        conv_lhs => rw [show z.length = (z.length - 2) + 2 by omega]
        rfl
      rw [hrep2] at h1 h2
      have hst1 : C.N.step (C.cfgV .checkGe2 v2 [] [] z (() :: () :: List.replicate (z.length - 2) ()) [] [()] [] [(), ()] [] [(), ()] [] [] []) =
          some (C.cfgV .checkGe2b (some true, v2.2) [] [] z (() :: List.replicate (z.length - 2) ()) [()] [()] [] [(), ()] [] [(), ()] [] [] []) := by
        rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
      have hst2 : C.N.step (C.cfgV .checkGe2b (some true, v2.2) [] [] z (() :: List.replicate (z.length - 2) ()) [()] [()] [] [(), ()] [] [(), ()] [] [] []) =
          some (C.cfgV .restoreNInit (some true, v2.2) [] [] z (List.replicate (z.length - 2) ()) [(), ()] [()] [] [(), ()] [] [(), ()] [] [] []) := by
        rw [cfgV, C.step_cfg]; simp [ctrlStmt, TM2.stepAux, mkStk, cfgV, upd_io, upd_zTmp, upd_zBuf, upd_nStk, upd_nTmp, upd_lStk, upd_lTmp, upd_mStk, upd_mTmp, upd_pStk, upd_candStk, upd_candTmp, upd_outRev, upd_sub]; rfl
      obtain ⟨v3, h3⟩ := C.restoreNInit_run z (List.replicate (z.length - 2) ()) [(), ()] [()] [(), ()] [(), ()] (some true, v2.2)
      have hrest_eq : List.replicate 2 () ++ List.replicate (z.length - 2) () = List.replicate z.length () := by
        rw [← List.replicate_add]; congr 1; omega
      simp only [List.length_cons, List.length_nil, hrest_eq] at h3
      obtain ⟨v4, nRem, cRem, cTmp', h4, hnr, hcr, hct⟩ :=
        C.findE_run z z.length hn2 0 (Nat.zero_le _) v3
      simp only [Nat.pow_zero, Nat.mul_zero, Nat.zero_add, pow_one, Nat.sub_zero] at h4
      obtain ⟨v5, h5⟩ := C.mainLoop_run (ampL d z.length) nRem
        (List.replicate (2 ^ (d * ampE d z.length + 1)) ()) cRem cTmp'
        (ampM C.c z.length) z [] v4
      simp only [List.append_nil] at h5
      set outList := encList ((List.range (ampM C.c z.length)).map fun j =>
        C.f ((z.drop (j * ampL d z.length)).take (ampL d z.length)))
      obtain ⟨v6, h6⟩ := C.clearAuxAll_run v5 [] [] (z.drop (ampM C.c z.length * ampL d z.length))
        [] nRem (List.replicate (ampL d z.length) ()) [] [] []
        (List.replicate (2 ^ (d * ampE d z.length + 1)) ()) cRem cTmp' outList.reverse
      have h7 := C.revOut_run outList.reverse [] v6
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h7
      have hp_le : 2 ^ (d * ampE d z.length + 1) ≤ z.length :=
        (ampE_bounds (d := d) (by omega) hn2).1
      have he_le : ampE d z.length ≤ z.length := by
        have : ampE d z.length < 2 ^ ampE d z.length := Nat.lt_two_pow_self
        have : 2 ^ ampE d z.length ≤ 2 ^ (d * ampE d z.length + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by
            have : ampE d z.length ≤ d * ampE d z.length := Nat.le_mul_of_pos_left _ (by omega)
            omega)
        omega
      have hl_le : ampL d z.length ≤ z.length := by
        unfold ampL
        have : 2 ^ ampE d z.length ≤ 2 ^ (d * ampE d z.length + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by
            have : ampE d z.length ≤ d * ampE d z.length := Nat.le_mul_of_pos_left _ (by omega)
            omega)
        omega
      have hm_le : ampM C.c z.length ≤ z.length := by
        have hmul := ampM_mul_ampL_le (c := C.c) hn2
        have hl_pos : 1 ≤ ampL d z.length := Nat.one_le_pow _ 2 (by norm_num)
        exact le_trans (Nat.le_mul_of_pos_right _ hl_pos) hmul
      have htime_mono : C.M.time.eval (ampL d z.length) ≤ C.M.time.eval z.length :=
        poly_eval_mono C.M.time hl_le
      have hout_len : outList.length ≤ P_out.eval z.length := by
        have hda : ∀ a : List Bool, (delimit a).length = 2 * a.length + 1 := by
          intro a; induction a with
          | nil => rfl
          | cons _ t iht => simp only [delimit, List.length_cons]; omega
        have hdel : ∀ xs : List (List Bool),
            (∀ x ∈ xs, x.length ≤ z.length + Bpush * C.M.time.eval z.length) →
            (encList xs).length ≤ xs.length * (2 * z.length + 2 * Bpush * C.M.time.eval z.length + 1) := by
          intro xs hxs
          induction xs with
          | nil => simp [encList]
          | cons a as ihas =>
            have ha := hxs a (by simp)
            have has := ihas (fun x hx => hxs x (by simp [hx]))
            simp only [encList, List.map_cons, List.flatten_cons, List.length_append,
              List.length_cons] at has ⊢
            rw [hda a]
            nlinarith
        have hblk : ∀ x ∈ ((List.range (ampM C.c z.length)).map fun j =>
            C.f ((z.drop (j * ampL d z.length)).take (ampL d z.length))),
            x.length ≤ z.length + Bpush * C.M.time.eval z.length := by
          intro x hx
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
          have h1 := tm2_output_length_le C.M ((z.drop (j * ampL d z.length)).take (ampL d z.length))
          dsimp only [id] at h1
          have hlen_in : ((z.drop (j * ampL d z.length)).take (ampL d z.length)).length ≤ z.length :=
            le_trans (List.length_take_le _ _) hl_le
          have htm := poly_eval_mono C.M.time hlen_in
          have hmul : Bpush * C.M.time.eval ((z.drop (j * ampL d z.length)).take (ampL d z.length)).length ≤
              Bpush * C.M.time.eval z.length := Nat.mul_le_mul_left _ htm
          dsimp only [Bpush] at hmul ⊢
          omega
        have h1 := hdel _ hblk
        simp only [List.length_map, List.length_range] at h1
        have h2 : ampM C.c z.length * (2 * z.length + 2 * Bpush * C.M.time.eval z.length + 1) ≤
            z.length * (2 * z.length + 2 * Bpush * C.M.time.eval z.length + 2) :=
          Nat.mul_le_mul hm_le (by omega)
        refine le_trans (le_trans h1 h2) ?_
        simp [P_out]
      have hfind_le : (ampE d z.length + 1) * ((6 * d + 12) * 2 ^ d * (z.length + 1) + 20) ≤
          P_find.eval z.length := by
        simp only [P_find, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        exact Nat.mul_le_mul_right _ (by omega)
      have hloop_le :
          ampM C.c z.length * (5 * ampL d z.length + (Bpush + 1) * C.M.time.eval (ampL d z.length) + 6) + 1 ≤
          P_loop.eval z.length := by
        simp only [P_loop, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        have hinner : 5 * ampL d z.length + (Bpush + 1) * C.M.time.eval (ampL d z.length) + 6 ≤
            5 * z.length + (Bpush + 1) * C.M.time.eval z.length + 6 := by
          have := Nat.mul_le_mul_left (Bpush + 1) htime_mono
          omega
        exact Nat.add_le_add_right (Nat.mul_le_mul hm_le hinner) 1
      have hdrop_len : (z.drop (ampM C.c z.length * ampL d z.length)).length ≤ z.length := by
        simp
      refine rIn_mono
        (rIn_trans h1 (rIn_trans h2 (rIn_step_trans hst1 (rIn_step_trans hst2
          (rIn_trans h3 (rIn_trans h4 (rIn_trans h5 (rIn_trans h6 h7)))))))) ?_
      simp only [P_time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_ofNat, List.length_nil, List.length_replicate] at hout_len ⊢
      have hclear_le :
          (z.drop (ampM C.c z.length * ampL d z.length)).length + nRem.length + ampL d z.length +
            2 ^ (d * ampE d z.length + 1) + cRem.length + cTmp'.length ≤
          (2 * 2 ^ d + 6) * z.length := by
        nlinarith
      have hP : P_time.eval z.length =
          4 * z.length + 30 + P_find.eval z.length + P_loop.eval z.length +
            (2 * 2 ^ d + 6) * z.length + P_out.eval z.length + 20 := by
        simp [P_time]
      dsimp only [d, Bpush] at hfind_le hloop_le hclear_le hP ⊢
      linarith [hP, hfind_le, hloop_le, hout_len, hclear_le, hdrop_len]
  have hrun' : rIn C.N
      (initList C.N (List.map (Equiv.refl Bool).invFun z))
      (haltList C.N (List.map (Equiv.refl Bool).invFun (ampG C.c C.f z)))
      (P_time.eval z.length) := by
    have h1 : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => by
      induction l with
      | nil => rfl
      | cons a t ih => exact congrArg (a :: ·) ih
    have hi : initList C.N (List.map (Equiv.refl Bool).invFun z) = initList C.N z :=
      congrArg (initList C.N) (h1 z)
    have ho : haltList C.N (List.map (Equiv.refl Bool).invFun (ampG C.c C.f z)) =
        haltList C.N (ampG C.c C.f z) :=
      congrArg (haltList C.N) (h1 (ampG C.c C.f z))
    exact hi ▸ ho ▸ hrun
  exact ⟨⟨Classical.choose hrun', (Classical.choose_spec hrun').2⟩, (Classical.choose_spec hrun').1⟩
end GCtx
theorem ampG_poly (c : ℕ) (f : List Bool → List Bool)
    (hf : Nonempty (TM2ComputableInPolyTime id id f)) :
    Nonempty (TM2ComputableInPolyTime id id (ampG c f)) := by
  rcases hf with ⟨M⟩
  exact (GCtx.mk c f M).ampG_isPolyTime
end YaoPartB
end

/-!
# Yao's Weak-to-Strong One-Way Function Amplification — Part C
Polynomial-time TM2 implementation of `ampInvertF`.
-/
noncomputable section
namespace YaoPartC
open Function (update update_comm update_eq_self update_idem update_of_ne update_self)
open ComplexityTheory Turing
open YaoPartA YaoPartB
/- ## Auxiliary stack keys split by alphabet type (`Option Bool`, `Bool`, `Unit`) -/
private inductive AuxOpt
  | ioIn | mgInRev
  deriving DecidableEq
private def auxOptEquiv : AuxOpt ≃ Fin 2 where
  toFun | .ioIn => 0 | .mgInRev => 1
  invFun | ⟨0, _⟩ => .ioIn | ⟨1, _⟩ => .mgInRev
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
private instance : Fintype AuxOpt := Fintype.ofEquiv _ auxOptEquiv.symm
private inductive AuxBool
  | ioOut | yStk | yTmp | rStk | wStk | wTmp | rgBuf | blkRev | xCand
  deriving DecidableEq
private def auxBoolEquiv : AuxBool ≃ Fin 9 where
  toFun
    | .ioOut => 0 | .yStk => 1 | .yTmp => 2 | .rStk => 3 | .wStk => 4
    | .wTmp => 5 | .rgBuf => 6 | .blkRev => 7 | .xCand => 8
  invFun
    | ⟨0, _⟩ => .ioOut | ⟨1, _⟩ => .yStk | ⟨2, _⟩ => .yTmp | ⟨3, _⟩ => .rStk
    | ⟨4, _⟩ => .wStk | ⟨5, _⟩ => .wTmp | ⟨6, _⟩ => .rgBuf | ⟨7, _⟩ => .blkRev
    | ⟨8, _⟩ => .xCand
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
private instance : Fintype AuxBool := Fintype.ofEquiv _ auxBoolEquiv.symm
private inductive AuxUnit
  | lStk | lCur | mStk | nLoStk | nHiStk | tStk | cMaxStk | nCurStk | nRemStk
  | cStk | jCurStk | jRemStk | iCnt | pArg | pAcc | uTmp | uTmp2
  deriving DecidableEq
private def auxUnitEquiv : AuxUnit ≃ Fin 17 where
  toFun
    | .lStk => 0 | .lCur => 1 | .mStk => 2 | .nLoStk => 3 | .nHiStk => 4
    | .tStk => 5 | .cMaxStk => 6 | .nCurStk => 7 | .nRemStk => 8 | .cStk => 9
    | .jCurStk => 10 | .jRemStk => 11 | .iCnt => 12 | .pArg => 13 | .pAcc => 14
    | .uTmp => 15 | .uTmp2 => 16
  invFun
    | ⟨0, _⟩ => .lStk | ⟨1, _⟩ => .lCur | ⟨2, _⟩ => .mStk | ⟨3, _⟩ => .nLoStk
    | ⟨4, _⟩ => .nHiStk | ⟨5, _⟩ => .tStk | ⟨6, _⟩ => .cMaxStk | ⟨7, _⟩ => .nCurStk
    | ⟨8, _⟩ => .nRemStk | ⟨9, _⟩ => .cStk | ⟨10, _⟩ => .jCurStk | ⟨11, _⟩ => .jRemStk
    | ⟨12, _⟩ => .iCnt | ⟨13, _⟩ => .pArg | ⟨14, _⟩ => .pAcc | ⟨15, _⟩ => .uTmp
    | ⟨16, _⟩ => .uTmp2
    | ⟨n + 17, h⟩ => absurd h (by omega)
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
private instance : Fintype AuxUnit := Fintype.ofEquiv _ auxUnitEquiv.symm
private abbrev AuxKI := AuxOpt ⊕ AuxBool ⊕ AuxUnit
private abbrev auxGI : AuxKI → Type
  | Sum.inl _ => Option Bool
  | Sum.inr (Sum.inl _) => Bool
  | Sum.inr (Sum.inr _) => Unit
private def clearAuxKeyI : Fin 27 → AuxKI
  | ⟨0, _⟩ => Sum.inr (Sum.inl .xCand)
  | ⟨1, _⟩ => Sum.inl .ioIn
  | ⟨2, _⟩ => Sum.inl .mgInRev
  | ⟨3, _⟩ => Sum.inr (Sum.inl .yStk)
  | ⟨4, _⟩ => Sum.inr (Sum.inl .yTmp)
  | ⟨5, _⟩ => Sum.inr (Sum.inl .rStk)
  | ⟨6, _⟩ => Sum.inr (Sum.inl .wStk)
  | ⟨7, _⟩ => Sum.inr (Sum.inl .wTmp)
  | ⟨8, _⟩ => Sum.inr (Sum.inl .rgBuf)
  | ⟨9, _⟩ => Sum.inr (Sum.inl .blkRev)
  | ⟨10, _⟩ => Sum.inr (Sum.inr .lStk)
  | ⟨11, _⟩ => Sum.inr (Sum.inr .lCur)
  | ⟨12, _⟩ => Sum.inr (Sum.inr .mStk)
  | ⟨13, _⟩ => Sum.inr (Sum.inr .nLoStk)
  | ⟨14, _⟩ => Sum.inr (Sum.inr .nHiStk)
  | ⟨15, _⟩ => Sum.inr (Sum.inr .tStk)
  | ⟨16, _⟩ => Sum.inr (Sum.inr .cMaxStk)
  | ⟨17, _⟩ => Sum.inr (Sum.inr .nCurStk)
  | ⟨18, _⟩ => Sum.inr (Sum.inr .nRemStk)
  | ⟨19, _⟩ => Sum.inr (Sum.inr .cStk)
  | ⟨20, _⟩ => Sum.inr (Sum.inr .jCurStk)
  | ⟨21, _⟩ => Sum.inr (Sum.inr .jRemStk)
  | ⟨22, _⟩ => Sum.inr (Sum.inr .iCnt)
  | ⟨23, _⟩ => Sum.inr (Sum.inr .pArg)
  | ⟨24, _⟩ => Sum.inr (Sum.inr .pAcc)
  | ⟨25, _⟩ => Sum.inr (Sum.inr .uTmp)
  | ⟨26, _⟩ => Sum.inr (Sum.inr .uTmp2)
  | ⟨n + 27, h⟩ => absurd h (by omega)
private lemma clearAuxKeyI_inj {a b : Fin 27} (h : clearAuxKeyI a = clearAuxKeyI b) : a = b := by
  have hall : ∀ x y : Fin 27, clearAuxKeyI x = clearAuxKeyI y → x = y := by decide
  exact hall a b h
private lemma clearAuxKeyI_ne_ioOut (j : Fin 27) :
    clearAuxKeyI j ≠ Sum.inr (Sum.inl .ioOut) := by
  have hall : ∀ x : Fin 27, clearAuxKeyI x ≠ Sum.inr (Sum.inl .ioOut) := by decide
  exact hall j
private lemma clearAuxKeyI_ne_xCand (j : Fin 27) (hj : j.val ≠ 0) :
    clearAuxKeyI j ≠ Sum.inr (Sum.inl .xCand) := by
  have hall : ∀ x : Fin 27, x.val ≠ 0 → clearAuxKeyI x ≠ Sum.inr (Sum.inl .xCand) := by decide
  exact hall j hj
/- ## Control states for `ampInvertF` -/
private inductive CtrlΛI (c k D : ℕ)
  | parseL | parseY | revY | parseR | revR
  | initParams
  | initNHi (i : Fin (c + 3)) | initNHiMove (i : Fin (c + 3))
  | initT (i : Fin (2 + (c + 3) * k)) | initTMove (i : Fin (2 + (c + 3) * k))
  | checkPow2 | checkPow2b | halveL | halveLb | moveLHalf
  | dblM (i : Fin (c + 1)) | moveM (i : Fin (c + 1))
  | dblNLo (i : Fin (c + 2)) | moveNLo (i : Fin (c + 2))
  | dblNHi (i : Fin (c + 2)) | moveNHi (i : Fin (c + 2))
  | dblT (i : Fin (c + 2 + (c + 2) * k)) | moveT (i : Fin (c + 2 + (c + 2) * k))
  | copyNHiToArg | restNHi
  | polyAdd (i : Fin (D + 1)) | polyMulOuter (i : Fin (D + 1))
  | polyMulCopy (i : Fin (D + 1)) | polyMulRest (i : Fin (D + 1)) | polyMulMove (i : Fin (D + 1))
  | polyDone
  | moveAccToCMax | clearPArgMax | subNLo | restNLoSub
  | moveAccToCStk | clearPArgN | copyMToJRem | restMJRem
  | tryAllT
  | takeW | restNLoW | revW
  | takeRG | restCMaxRG | revRG
  | copyNLoToNCur | restNLoNCur | copyNHiToNRem | restNHiNRem
  | tryAllN
  | endNClearNCur | endNClearW | endNClearRG
  | copyNCurToArg | restNCurArg
  | tryAllJ
  | endJClearJCur | endJClearC
  | pushN | restNPush
  | copyJCurToICnt | restJCurICnt
  | iBefore | iBeforeLoad | iBeforeRestL | iBeforePushMf | afterMfBefore
  | emitYSkip | emitYRestL | emitYCopy | emitYRest | copyJRemToICnt | restJRemICnt
  | iAfter | iAfterLoad | iAfterRestL | iAfterPushMf | afterMfAfter
  | restW
  | pushRG | restCPushRG | restRGPush
  | loadMg
  | copyJCurSkip | restJCurSkip | skipBlocks | skipOne | skipRestL
  | takeXCand | takeXRestL | drainMg | loadXCand
  | cmpY | cmpFailDrainMf | cmpFailRestY | cmpFailClearX
  | clearAux (j : Fin 27) | revXToBlk | revBlkToOut
  deriving DecidableEq
private def ctrlΛIEquiv (c k D : ℕ) :
    CtrlΛI c k D ≃
      Fin 82 ⊕
      Fin (c + 3) ⊕ Fin (c + 3) ⊕
      Fin (2 + (c + 3) * k) ⊕ Fin (2 + (c + 3) * k) ⊕
      Fin (c + 1) ⊕ Fin (c + 1) ⊕
      Fin (c + 2) ⊕ Fin (c + 2) ⊕
      Fin (c + 2) ⊕ Fin (c + 2) ⊕
      Fin (c + 2 + (c + 2) * k) ⊕ Fin (c + 2 + (c + 2) * k) ⊕
      Fin (D + 1) ⊕ Fin (D + 1) ⊕ Fin (D + 1) ⊕ Fin (D + 1) ⊕ Fin (D + 1) ⊕
      Fin 27 where
  toFun
    | .parseL => Sum.inl 0 | .parseY => Sum.inl 1 | .revY => Sum.inl 2
    | .parseR => Sum.inl 3 | .revR => Sum.inl 4 | .initParams => Sum.inl 5
    | .checkPow2 => Sum.inl 6 | .checkPow2b => Sum.inl 7 | .halveL => Sum.inl 8
    | .halveLb => Sum.inl 9 | .moveLHalf => Sum.inl 10
    | .copyNHiToArg => Sum.inl 11 | .restNHi => Sum.inl 12 | .polyDone => Sum.inl 13
    | .moveAccToCMax => Sum.inl 14 | .clearPArgMax => Sum.inl 15
    | .subNLo => Sum.inl 16 | .restNLoSub => Sum.inl 17
    | .moveAccToCStk => Sum.inl 18 | .clearPArgN => Sum.inl 19
    | .copyMToJRem => Sum.inl 20 | .restMJRem => Sum.inl 21
    | .tryAllT => Sum.inl 22
    | .takeW => Sum.inl 23 | .restNLoW => Sum.inl 24 | .revW => Sum.inl 25
    | .takeRG => Sum.inl 26 | .restCMaxRG => Sum.inl 27 | .revRG => Sum.inl 28
    | .copyNLoToNCur => Sum.inl 29 | .restNLoNCur => Sum.inl 30
    | .copyNHiToNRem => Sum.inl 31 | .restNHiNRem => Sum.inl 32
    | .tryAllN => Sum.inl 33
    | .endNClearNCur => Sum.inl 34 | .endNClearW => Sum.inl 35 | .endNClearRG => Sum.inl 36
    | .copyNCurToArg => Sum.inl 37 | .restNCurArg => Sum.inl 38
    | .tryAllJ => Sum.inl 39 | .endJClearJCur => Sum.inl 40 | .endJClearC => Sum.inl 41
    | .pushN => Sum.inl 42 | .restNPush => Sum.inl 43
    | .copyJCurToICnt => Sum.inl 44 | .restJCurICnt => Sum.inl 45
    | .iBefore => Sum.inl 46 | .iBeforeLoad => Sum.inl 47 | .iBeforeRestL => Sum.inl 48
    | .iBeforePushMf => Sum.inl 49 | .afterMfBefore => Sum.inl 50
    | .emitYSkip => Sum.inl 51 | .emitYRestL => Sum.inl 52 | .emitYCopy => Sum.inl 53
    | .emitYRest => Sum.inl 54 | .copyJRemToICnt => Sum.inl 55 | .restJRemICnt => Sum.inl 56
    | .iAfter => Sum.inl 57 | .iAfterLoad => Sum.inl 58 | .iAfterRestL => Sum.inl 59
    | .iAfterPushMf => Sum.inl 60 | .afterMfAfter => Sum.inl 61
    | .restW => Sum.inl 62
    | .pushRG => Sum.inl 63 | .restCPushRG => Sum.inl 64 | .restRGPush => Sum.inl 65
    | .loadMg => Sum.inl 66
    | .copyJCurSkip => Sum.inl 67 | .restJCurSkip => Sum.inl 68
    | .skipBlocks => Sum.inl 69 | .skipOne => Sum.inl 70 | .skipRestL => Sum.inl 71
    | .takeXCand => Sum.inl 72 | .takeXRestL => Sum.inl 73
    | .drainMg => Sum.inl 74 | .loadXCand => Sum.inl 75
    | .cmpY => Sum.inl 76 | .cmpFailDrainMf => Sum.inl 77
    | .cmpFailRestY => Sum.inl 78 | .cmpFailClearX => Sum.inl 79
    | .revXToBlk => Sum.inl 80 | .revBlkToOut => Sum.inl 81
    | .initNHi i => Sum.inr (Sum.inl i)
    | .initNHiMove i => Sum.inr (Sum.inr (Sum.inl i))
    | .initT i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .initTMove i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    | .dblM i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    | .moveM i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
    | .dblNLo i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))
    | .moveNLo i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))
    | .dblNHi i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))
    | .moveNHi i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))))
    | .dblT i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))))
    | .moveT i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))))))
    | .polyAdd i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))))))
    | .polyMulOuter i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))))))))
    | .polyMulCopy i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))))))))
    | .polyMulRest i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))))))))))
    | .polyMulMove i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))))))))))
    | .clearAux j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))))))))))))))))
  invFun
    | Sum.inl ⟨0, _⟩ => .parseL | Sum.inl ⟨1, _⟩ => .parseY | Sum.inl ⟨2, _⟩ => .revY
    | Sum.inl ⟨3, _⟩ => .parseR | Sum.inl ⟨4, _⟩ => .revR | Sum.inl ⟨5, _⟩ => .initParams
    | Sum.inl ⟨6, _⟩ => .checkPow2 | Sum.inl ⟨7, _⟩ => .checkPow2b | Sum.inl ⟨8, _⟩ => .halveL
    | Sum.inl ⟨9, _⟩ => .halveLb | Sum.inl ⟨10, _⟩ => .moveLHalf
    | Sum.inl ⟨11, _⟩ => .copyNHiToArg | Sum.inl ⟨12, _⟩ => .restNHi | Sum.inl ⟨13, _⟩ => .polyDone
    | Sum.inl ⟨14, _⟩ => .moveAccToCMax | Sum.inl ⟨15, _⟩ => .clearPArgMax
    | Sum.inl ⟨16, _⟩ => .subNLo | Sum.inl ⟨17, _⟩ => .restNLoSub
    | Sum.inl ⟨18, _⟩ => .moveAccToCStk | Sum.inl ⟨19, _⟩ => .clearPArgN
    | Sum.inl ⟨20, _⟩ => .copyMToJRem | Sum.inl ⟨21, _⟩ => .restMJRem
    | Sum.inl ⟨22, _⟩ => .tryAllT
    | Sum.inl ⟨23, _⟩ => .takeW | Sum.inl ⟨24, _⟩ => .restNLoW | Sum.inl ⟨25, _⟩ => .revW
    | Sum.inl ⟨26, _⟩ => .takeRG | Sum.inl ⟨27, _⟩ => .restCMaxRG | Sum.inl ⟨28, _⟩ => .revRG
    | Sum.inl ⟨29, _⟩ => .copyNLoToNCur | Sum.inl ⟨30, _⟩ => .restNLoNCur
    | Sum.inl ⟨31, _⟩ => .copyNHiToNRem | Sum.inl ⟨32, _⟩ => .restNHiNRem
    | Sum.inl ⟨33, _⟩ => .tryAllN
    | Sum.inl ⟨34, _⟩ => .endNClearNCur | Sum.inl ⟨35, _⟩ => .endNClearW | Sum.inl ⟨36, _⟩ => .endNClearRG
    | Sum.inl ⟨37, _⟩ => .copyNCurToArg | Sum.inl ⟨38, _⟩ => .restNCurArg
    | Sum.inl ⟨39, _⟩ => .tryAllJ | Sum.inl ⟨40, _⟩ => .endJClearJCur | Sum.inl ⟨41, _⟩ => .endJClearC
    | Sum.inl ⟨42, _⟩ => .pushN | Sum.inl ⟨43, _⟩ => .restNPush
    | Sum.inl ⟨44, _⟩ => .copyJCurToICnt | Sum.inl ⟨45, _⟩ => .restJCurICnt
    | Sum.inl ⟨46, _⟩ => .iBefore | Sum.inl ⟨47, _⟩ => .iBeforeLoad | Sum.inl ⟨48, _⟩ => .iBeforeRestL
    | Sum.inl ⟨49, _⟩ => .iBeforePushMf | Sum.inl ⟨50, _⟩ => .afterMfBefore
    | Sum.inl ⟨51, _⟩ => .emitYSkip | Sum.inl ⟨52, _⟩ => .emitYRestL | Sum.inl ⟨53, _⟩ => .emitYCopy
    | Sum.inl ⟨54, _⟩ => .emitYRest | Sum.inl ⟨55, _⟩ => .copyJRemToICnt | Sum.inl ⟨56, _⟩ => .restJRemICnt
    | Sum.inl ⟨57, _⟩ => .iAfter | Sum.inl ⟨58, _⟩ => .iAfterLoad | Sum.inl ⟨59, _⟩ => .iAfterRestL
    | Sum.inl ⟨60, _⟩ => .iAfterPushMf | Sum.inl ⟨61, _⟩ => .afterMfAfter
    | Sum.inl ⟨62, _⟩ => .restW
    | Sum.inl ⟨63, _⟩ => .pushRG | Sum.inl ⟨64, _⟩ => .restCPushRG | Sum.inl ⟨65, _⟩ => .restRGPush
    | Sum.inl ⟨66, _⟩ => .loadMg
    | Sum.inl ⟨67, _⟩ => .copyJCurSkip | Sum.inl ⟨68, _⟩ => .restJCurSkip
    | Sum.inl ⟨69, _⟩ => .skipBlocks | Sum.inl ⟨70, _⟩ => .skipOne | Sum.inl ⟨71, _⟩ => .skipRestL
    | Sum.inl ⟨72, _⟩ => .takeXCand | Sum.inl ⟨73, _⟩ => .takeXRestL
    | Sum.inl ⟨74, _⟩ => .drainMg | Sum.inl ⟨75, _⟩ => .loadXCand
    | Sum.inl ⟨76, _⟩ => .cmpY | Sum.inl ⟨77, _⟩ => .cmpFailDrainMf
    | Sum.inl ⟨78, _⟩ => .cmpFailRestY | Sum.inl ⟨79, _⟩ => .cmpFailClearX
    | Sum.inl ⟨80, _⟩ => .revXToBlk | Sum.inl ⟨81, _⟩ => .revBlkToOut
    | Sum.inl ⟨n + 82, h⟩ => absurd h (by omega)
    | Sum.inr (Sum.inl i) => .initNHi i
    | Sum.inr (Sum.inr (Sum.inl i)) => .initNHiMove i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .initT i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => .initTMove i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => .dblM i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) => .moveM i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))) => .dblNLo i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))) => .moveNLo i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))) => .dblNHi i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))) => .moveNHi i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))))) => .dblT i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))))) => .moveT i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))))))) => .polyAdd i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))))))) => .polyMulOuter i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))))))))) => .polyMulCopy i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))))))))))) => .polyMulRest i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))))))))))))) => .polyMulMove i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))))))))))))))) => .clearAux j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b | b
    · fin_cases a <;> rfl
    all_goals rfl
private instance (c k D : ℕ) : Fintype (CtrlΛI c k D) :=
  Fintype.ofEquiv _ (ctrlΛIEquiv c k D).symm
/- ## Context `ICtx` -/
private structure ICtx where
  c : ℕ
  k : ℕ
  f : List Bool → List Bool
  invert_g : ℕ × List Bool × List Bool → List Bool
  coins_g : Polynomial ℕ
  Mf : TM2ComputableInPolyTime id id f
  Mg : TM2ComputableInPolyTime enc id invert_g
namespace ICtx
variable (C : ICtx)
abbrev D : ℕ := C.coins_g.natDegree
abbrev KN : Type := AuxKI ⊕ C.Mf.tm.K ⊕ C.Mg.tm.K
abbrev GN : C.KN → Type
  | Sum.inl k => auxGI k
  | Sum.inr (Sum.inl k) => C.Mf.tm.Γ k
  | Sum.inr (Sum.inr k) => C.Mg.tm.Γ k
abbrev ΛN : Type := CtrlΛI C.c C.k C.D ⊕ C.Mf.tm.Λ ⊕ C.Mg.tm.Λ
abbrev σN : Type := Option (Option Bool) × Fin 3 × Bool × C.Mf.tm.σ × C.Mg.tm.σ
abbrev kO (k : AuxOpt) : C.KN := Sum.inl (Sum.inl k)
abbrev kB (k : AuxBool) : C.KN := Sum.inl (Sum.inr (Sum.inl k))
abbrev kU (k : AuxUnit) : C.KN := Sum.inl (Sum.inr (Sum.inr k))
abbrev kF (k : C.Mf.tm.K) : C.KN := Sum.inr (Sum.inl k)
abbrev kG (k : C.Mg.tm.K) : C.KN := Sum.inr (Sum.inr k)
def empO : AuxOpt → List (Option Bool) := fun _ => []
def empB : AuxBool → List Bool := fun _ => []
def empU : AuxUnit → List Unit := fun _ => []
def empF : ∀ k : C.Mf.tm.K, List (C.Mf.tm.Γ k) := fun _ => []
def empG : ∀ k : C.Mg.tm.K, List (C.Mg.tm.Γ k) := fun _ => []
def mkStk (sO : AuxOpt → List (Option Bool)) (sB : AuxBool → List Bool)
    (sU : AuxUnit → List Unit)
    (subF : ∀ k : C.Mf.tm.K, List (C.Mf.tm.Γ k))
    (subG : ∀ k : C.Mg.tm.K, List (C.Mg.tm.Γ k)) :
    ∀ k : C.KN, List (C.GN k)
  | Sum.inl (Sum.inl k) => sO k
  | Sum.inl (Sum.inr (Sum.inl k)) => sB k
  | Sum.inl (Sum.inr (Sum.inr k)) => sU k
  | Sum.inr (Sum.inl k) => subF k
  | Sum.inr (Sum.inr k) => subG k
@[local simp] lemma mkStk_O (sO sB sU subF subG) (k : AuxOpt) :
    C.mkStk sO sB sU subF subG (C.kO k) = sO k := rfl
@[local simp] lemma mkStk_B (sO sB sU subF subG) (k : AuxBool) :
    C.mkStk sO sB sU subF subG (C.kB k) = sB k := rfl
@[local simp] lemma mkStk_U (sO sB sU subF subG) (k : AuxUnit) :
    C.mkStk sO sB sU subF subG (C.kU k) = sU k := rfl
@[local simp] lemma mkStk_F (sO sB sU subF subG) (k : C.Mf.tm.K) :
    C.mkStk sO sB sU subF subG (C.kF k) = subF k := rfl
@[local simp] lemma mkStk_G (sO sB sU subF subG) (k : C.Mg.tm.K) :
    C.mkStk sO sB sU subF subG (C.kG k) = subG k := rfl
/- ## Sub-machine statement lifting (`Mf` and `Mg`) -/
def liftStmtF : TM2.Stmt C.Mf.tm.Γ C.Mf.tm.Λ C.Mf.tm.σ → TM2.Stmt C.GN C.ΛN C.σN
  | .push k f q => .push (C.kF k) (fun s => f s.2.2.2.1) (liftStmtF q)
  | .peek k f q => .peek (C.kF k) (fun s o => (s.1, s.2.1, s.2.2.1, f s.2.2.2.1 o, s.2.2.2.2)) (liftStmtF q)
  | .pop k f q => .pop (C.kF k) (fun s o => (s.1, s.2.1, s.2.2.1, f s.2.2.2.1 o, s.2.2.2.2)) (liftStmtF q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2.2.1) (liftStmtF q₁) (liftStmtF q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.2.2.1)))
  | .halt =>
    .branch (fun s => s.2.1 == 0)
      (.goto fun _ => Sum.inl .afterMfBefore)
      (.branch (fun s => s.2.1 == 1)
        (.goto fun _ => Sum.inl .afterMfAfter)
        (.goto fun _ => Sum.inl .cmpY))
  | .load f q => .load (fun s => (s.1, s.2.1, s.2.2.1, f s.2.2.2.1, s.2.2.2.2)) (liftStmtF q)
def liftStmtG : TM2.Stmt C.Mg.tm.Γ C.Mg.tm.Λ C.Mg.tm.σ → TM2.Stmt C.GN C.ΛN C.σN
  | .push k f q => .push (C.kG k) (fun s => f s.2.2.2.2) (liftStmtG q)
  | .peek k f q => .peek (C.kG k) (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, f s.2.2.2.2 o)) (liftStmtG q)
  | .pop k f q => .pop (C.kG k) (fun s o => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, f s.2.2.2.2 o)) (liftStmtG q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2.2.2) (liftStmtG q₁) (liftStmtG q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inr (f s.2.2.2.2)))
  | .halt => .goto fun _ => Sum.inl .copyJCurSkip
  | .load f q => .load (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, f s.2.2.2.2)) (liftStmtG q)
/- ## Reusable control-statement combinators -/
def setOpt (v : C.σN) (o : Option (Option Bool)) : C.σN :=
  (o, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2)
def pushUnitsN (n : ℕ) (u : AuxUnit) (next : TM2.Stmt C.GN C.ΛN C.σN) :
    TM2.Stmt C.GN C.ΛN C.σN :=
  Nat.rec next (fun _ acc => .push (C.kU u) (fun _ => ()) acc) n
def drainUnitStmt (self next : CtrlΛI C.c C.k C.D) (u : AuxUnit) : TM2.Stmt C.GN C.ΛN C.σN :=
  .pop (C.kU u) (fun s o => C.setOpt s (o.map fun _ => none))
    (.branch (fun s => s.1.isSome) (.goto fun _ => Sum.inl self) (.goto fun _ => Sum.inl next))
def moveUnitStmt (self next : CtrlΛI C.c C.k C.D) (src dst : AuxUnit) : TM2.Stmt C.GN C.ΛN C.σN :=
  .pop (C.kU src) (fun s o => C.setOpt s (o.map fun _ => none))
    (.branch (fun s => s.1.isSome)
      (.push (C.kU dst) (fun _ => ()) (.goto fun _ => Sum.inl self))
      (.goto fun _ => Sum.inl next))
def copyUnitStmt (self next : CtrlΛI C.c C.k C.D) (src dst tmp : AuxUnit) :
    TM2.Stmt C.GN C.ΛN C.σN :=
  .pop (C.kU src) (fun s o => C.setOpt s (o.map fun _ => none))
    (.branch (fun s => s.1.isSome)
      (.push (C.kU dst) (fun _ => ())
        (.push (C.kU tmp) (fun _ => ()) (.goto fun _ => Sum.inl self)))
      (.goto fun _ => Sum.inl next))
def dblUnitStmt (self next : CtrlΛI C.c C.k C.D) (src tmp : AuxUnit) :
    TM2.Stmt C.GN C.ΛN C.σN :=
  .pop (C.kU src) (fun s o => C.setOpt s (o.map fun _ => none))
    (.branch (fun s => s.1.isSome)
      (.push (C.kU tmp) (fun _ => ())
        (.push (C.kU tmp) (fun _ => ()) (.goto fun _ => Sum.inl self)))
      (.goto fun _ => Sum.inl next))
def drainBoolStmt (self next : CtrlΛI C.c C.k C.D) (b : AuxBool) : TM2.Stmt C.GN C.ΛN C.σN :=
  .pop (C.kB b) (fun s o => C.setOpt s (o.map some))
    (.branch (fun s => s.1.isSome) (.goto fun _ => Sum.inl self) (.goto fun _ => Sum.inl next))
def moveBoolStmt (self next : CtrlΛI C.c C.k C.D) (src dst : AuxBool) :
    TM2.Stmt C.GN C.ΛN C.σN :=
  .pop (C.kB src) (fun s o => C.setOpt s (o.map some))
    (.branch (fun s => s.1.isSome)
      (.push (C.kB dst) (fun s => s.1 == some (some true)) (.goto fun _ => Sum.inl self))
      (.goto fun _ => Sum.inl next))
/- ## Control transition function `ctrlStmt` -/
def ctrlStmt : CtrlΛI C.c C.k C.D → TM2.Stmt C.GN C.ΛN C.σN
  | .parseL =>
    .pop (C.kO .ioIn) (fun s o => C.setOpt s o)
      (.branch (fun s => s.1 == some (some true))
        (.push (C.kU .lStk) (fun _ => ())
          (.push (C.kU .lCur) (fun _ => ()) (.goto fun _ => Sum.inl .parseL)))
        (.branch (fun s => s.1 == some none)
          (.goto fun _ => Sum.inl .parseY)
          (.goto fun _ => Sum.inl (.clearAux 0))))
  | .parseY =>
    .pop (C.kO .ioIn) (fun s o => C.setOpt s o)
      (.branch (fun s => s.1 == some (some true))
        (.push (C.kB .yTmp) (fun _ => true) (.goto fun _ => Sum.inl .parseY))
        (.branch (fun s => s.1 == some (some false))
          (.push (C.kB .yTmp) (fun _ => false) (.goto fun _ => Sum.inl .parseY))
          (.branch (fun s => s.1 == some none)
            (.goto fun _ => Sum.inl .revY)
            (.goto fun _ => Sum.inl (.clearAux 0)))))
  | .revY => C.moveBoolStmt .revY .parseR .yTmp .yStk
  | .parseR =>
    .pop (C.kO .ioIn) (fun s o => C.setOpt s o)
      (.branch (fun s => s.1 == some (some true))
        (.push (C.kB .wTmp) (fun _ => true) (.goto fun _ => Sum.inl .parseR))
        (.branch (fun s => s.1 == some (some false))
          (.push (C.kB .wTmp) (fun _ => false) (.goto fun _ => Sum.inl .parseR))
          (.goto fun _ => Sum.inl .revR)))
  | .revR => C.moveBoolStmt .revR .initParams .wTmp .rStk
  | .initParams =>
    .push (C.kU .mStk) (fun _ => ())
      (.push (C.kU .mStk) (fun _ => ())
        (.push (C.kU .nLoStk) (fun _ => ())
          (.push (C.kU .nLoStk) (fun _ => ())
            (.push (C.kU .nHiStk) (fun _ => ())
              (.push (C.kU .tStk) (fun _ => ())
                (.goto fun _ => Sum.inl (.initNHi ⟨0, by omega⟩)))))))
  | .initNHi i => C.dblUnitStmt (.initNHi i) (.initNHiMove i) .nHiStk .uTmp
  | .initNHiMove i =>
    C.moveUnitStmt (.initNHiMove i)
      (if h : i.val + 1 < C.c + 3 then .initNHi ⟨i.val + 1, h⟩ else .initT ⟨0, by omega⟩)
      .uTmp .nHiStk
  | .initT i => C.dblUnitStmt (.initT i) (.initTMove i) .tStk .uTmp
  | .initTMove i =>
    C.moveUnitStmt (.initTMove i)
      (if h : i.val + 1 < 2 + (C.c + 3) * C.k then .initT ⟨i.val + 1, h⟩ else .checkPow2)
      .uTmp .tStk
  | .checkPow2 =>
    .pop (C.kU .lCur) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl .checkPow2b)
        (.goto fun _ => Sum.inl (.clearAux 0)))
  | .checkPow2b =>
    .pop (C.kU .lCur) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .uTmp) (fun _ => ()) (.goto fun _ => Sum.inl .halveL))
        (.goto fun _ => Sum.inl .copyNHiToArg))
  | .halveL =>
    .pop (C.kU .lCur) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl .halveLb)
        (.goto fun _ => Sum.inl .moveLHalf))
  | .halveLb =>
    .pop (C.kU .lCur) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .uTmp) (fun _ => ()) (.goto fun _ => Sum.inl .halveL))
        (.goto fun _ => Sum.inl (.clearAux 0)))
  | .moveLHalf => C.moveUnitStmt .moveLHalf (.dblM ⟨0, by omega⟩) .uTmp .lCur
  | .dblM i => C.dblUnitStmt (.dblM i) (.moveM i) .mStk .uTmp
  | .moveM i =>
    C.moveUnitStmt (.moveM i)
      (if h : i.val + 1 < C.c + 1 then .dblM ⟨i.val + 1, h⟩ else .dblNLo ⟨0, by omega⟩)
      .uTmp .mStk
  | .dblNLo i => C.dblUnitStmt (.dblNLo i) (.moveNLo i) .nLoStk .uTmp
  | .moveNLo i =>
    C.moveUnitStmt (.moveNLo i)
      (if h : i.val + 1 < C.c + 2 then .dblNLo ⟨i.val + 1, h⟩ else .dblNHi ⟨0, by omega⟩)
      .uTmp .nLoStk
  | .dblNHi i => C.dblUnitStmt (.dblNHi i) (.moveNHi i) .nHiStk .uTmp
  | .moveNHi i =>
    C.moveUnitStmt (.moveNHi i)
      (if h : i.val + 1 < C.c + 2 then .dblNHi ⟨i.val + 1, h⟩ else .dblT ⟨0, by omega⟩)
      .uTmp .nHiStk
  | .dblT i => C.dblUnitStmt (.dblT i) (.moveT i) .tStk .uTmp
  | .moveT i =>
    C.moveUnitStmt (.moveT i)
      (if h : i.val + 1 < C.c + 2 + (C.c + 2) * C.k then .dblT ⟨i.val + 1, h⟩ else .checkPow2)
      .uTmp .tStk
  | .copyNHiToArg => C.copyUnitStmt .copyNHiToArg .restNHi .nHiStk .pArg .uTmp
  | .restNHi =>
    .pop (C.kU .uTmp) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .nHiStk) (fun _ => ()) (.goto fun _ => Sum.inl .restNHi))
        (.load (fun s => (s.1, s.2.1, false, s.2.2.2.1, s.2.2.2.2))
          (.goto fun _ => Sum.inl (.polyAdd ⟨0, Nat.zero_lt_succ _⟩))))
  | .polyAdd i =>
    C.pushUnitsN (C.coins_g.coeff (C.D - i.val)) .pAcc
      (if _ : i.val < C.D then .goto fun _ => Sum.inl (.polyMulOuter i)
       else .goto fun _ => Sum.inl .polyDone)
  | .polyMulOuter i =>
    .pop (C.kU .pAcc) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl (.polyMulCopy i))
        (.goto fun _ => Sum.inl (.polyMulMove i)))
  | .polyMulCopy i => C.copyUnitStmt (.polyMulCopy i) (.polyMulRest i) .pArg .uTmp .uTmp2
  | .polyMulRest i => C.moveUnitStmt (.polyMulRest i) (.polyMulOuter i) .uTmp2 .pArg
  | .polyMulMove i =>
    C.moveUnitStmt (.polyMulMove i)
      (if h : i.val + 1 < C.D + 1 then .polyAdd ⟨i.val + 1, h⟩ else .polyDone)
      .uTmp .pAcc
  | .polyDone =>
    .branch (fun s => s.2.2.1)
      (.goto fun _ => Sum.inl .moveAccToCStk)
      (.goto fun _ => Sum.inl .moveAccToCMax)
  | .moveAccToCMax => C.moveUnitStmt .moveAccToCMax .clearPArgMax .pAcc .cMaxStk
  | .clearPArgMax => C.drainUnitStmt .clearPArgMax .subNLo .pArg
  | .subNLo =>
    .pop (C.kU .nLoStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .uTmp) (fun _ => ())
          (.pop (C.kU .nHiStk) (fun s _ => s) (.goto fun _ => Sum.inl .subNLo)))
        (.goto fun _ => Sum.inl .restNLoSub))
  | .restNLoSub => C.moveUnitStmt .restNLoSub .tryAllT .uTmp .nLoStk
  | .moveAccToCStk => C.moveUnitStmt .moveAccToCStk .clearPArgN .pAcc .cStk
  | .clearPArgN => C.drainUnitStmt .clearPArgN .copyMToJRem .pArg
  | .copyMToJRem => C.copyUnitStmt .copyMToJRem .restMJRem .mStk .jRemStk .uTmp
  | .restMJRem => C.moveUnitStmt .restMJRem .tryAllJ .uTmp .mStk
  | .tryAllT =>
    .pop (C.kU .tStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl .takeW)
        (.goto fun _ => Sum.inl (.clearAux 0)))
  | .takeW =>
    .pop (C.kU .nLoStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .uTmp) (fun _ => ())
          (.pop (C.kB .rStk) (fun s o => C.setOpt s (o.map some))
            (.branch (fun s => s.1.isSome)
              (.push (C.kB .wTmp) (fun s => s.1 == some (some true)) (.goto fun _ => Sum.inl .takeW))
              (.goto fun _ => Sum.inl .takeW))))
        (.goto fun _ => Sum.inl .restNLoW))
  | .restNLoW => C.moveUnitStmt .restNLoW .revW .uTmp .nLoStk
  | .revW => C.moveBoolStmt .revW .takeRG .wTmp .wStk
  | .takeRG =>
    .pop (C.kU .cMaxStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .uTmp) (fun _ => ())
          (.pop (C.kB .rStk) (fun s o => C.setOpt s (o.map some))
            (.branch (fun s => s.1.isSome)
              (.push (C.kB .wTmp) (fun s => s.1 == some (some true)) (.goto fun _ => Sum.inl .takeRG))
              (.goto fun _ => Sum.inl .takeRG))))
        (.goto fun _ => Sum.inl .restCMaxRG))
  | .restCMaxRG => C.moveUnitStmt .restCMaxRG .revRG .uTmp .cMaxStk
  | .revRG => C.moveBoolStmt .revRG .copyNLoToNCur .wTmp .rgBuf
  | .copyNLoToNCur => C.copyUnitStmt .copyNLoToNCur .restNLoNCur .nLoStk .nCurStk .uTmp
  | .restNLoNCur => C.moveUnitStmt .restNLoNCur .copyNHiToNRem .uTmp .nLoStk
  | .copyNHiToNRem => C.copyUnitStmt .copyNHiToNRem .restNHiNRem .nHiStk .nRemStk .uTmp
  | .restNHiNRem => C.moveUnitStmt .restNHiNRem .tryAllN .uTmp .nHiStk
  | .tryAllN =>
    .pop (C.kU .nRemStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl .copyNCurToArg)
        (.goto fun _ => Sum.inl .endNClearNCur))
  | .endNClearNCur => C.drainUnitStmt .endNClearNCur .endNClearW .nCurStk
  | .endNClearW => C.drainBoolStmt .endNClearW .endNClearRG .wStk
  | .endNClearRG => C.drainBoolStmt .endNClearRG .tryAllT .rgBuf
  | .copyNCurToArg => C.copyUnitStmt .copyNCurToArg .restNCurArg .nCurStk .pArg .uTmp
  | .restNCurArg =>
    .pop (C.kU .uTmp) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .nCurStk) (fun _ => ()) (.goto fun _ => Sum.inl .restNCurArg))
        (.load (fun s => (s.1, s.2.1, true, s.2.2.2.1, s.2.2.2.2))
          (.goto fun _ => Sum.inl (.polyAdd ⟨0, Nat.zero_lt_succ _⟩))))
  | .tryAllJ =>
    .pop (C.kU .jRemStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl .pushN)
        (.goto fun _ => Sum.inl .endJClearJCur))
  | .endJClearJCur => C.drainUnitStmt .endJClearJCur .endJClearC .jCurStk
  | .endJClearC =>
    .pop (C.kU .cStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl .endJClearC)
        (.push (C.kU .nCurStk) (fun _ => ()) (.goto fun _ => Sum.inl .tryAllN)))
  | .pushN =>
    .pop (C.kU .nCurStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .uTmp) (fun _ => ())
          (.push (C.kO .mgInRev) (fun _ => some true) (.goto fun _ => Sum.inl .pushN)))
        (.push (C.kO .mgInRev) (fun _ => none) (.goto fun _ => Sum.inl .restNPush)))
  | .restNPush => C.moveUnitStmt .restNPush .copyJCurToICnt .uTmp .nCurStk
  | .copyJCurToICnt => C.copyUnitStmt .copyJCurToICnt .restJCurICnt .jCurStk .iCnt .uTmp
  | .restJCurICnt => C.moveUnitStmt .restJCurICnt .iBefore .uTmp .jCurStk
  | .iBefore =>
    .pop (C.kU .iCnt) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl .iBeforeLoad)
        (.goto fun _ => Sum.inl .emitYSkip))
  | .iBeforeLoad =>
    .pop (C.kU .lStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .uTmp) (fun _ => ())
          (.pop (C.kB .wStk) (fun s o => C.setOpt s (o.map some))
            (.branch (fun s => s.1.isSome)
              (.push (C.kB .wTmp) (fun s => s.1 == some (some true))
                (.push (C.kB .blkRev) (fun s => s.1 == some (some true))
                  (.goto fun _ => Sum.inl .iBeforeLoad)))
              (.goto fun _ => Sum.inl .iBeforeLoad))))
        (.goto fun _ => Sum.inl .iBeforeRestL))
  | .iBeforeRestL => C.moveUnitStmt .iBeforeRestL .iBeforePushMf .uTmp .lStk
  | .iBeforePushMf =>
    .pop (C.kB .blkRev) (fun s o => C.setOpt s (o.map some))
      (.branch (fun s => s.1.isSome)
        (.push (C.kF C.Mf.tm.k₀)
          (fun s => C.Mf.inputAlphabet.invFun (s.1 == some (some true)))
          (.goto fun _ => Sum.inl .iBeforePushMf))
        (.load (fun s => (s.1, 0, s.2.2.1, C.Mf.tm.initialState, s.2.2.2.2))
          (.goto fun _ => Sum.inr (Sum.inl C.Mf.tm.main))))
  | .afterMfBefore =>
    .pop (C.kF C.Mf.tm.k₁) (fun s o => C.setOpt s (o.map fun g => some (C.Mf.outputAlphabet g)))
      (.branch (fun s => s.1.isSome)
        (.push (C.kO .mgInRev) (fun _ => some true)
          (.push (C.kO .mgInRev) (fun s => some (s.1 == some (some true)))
            (.goto fun _ => Sum.inl .afterMfBefore)))
        (.push (C.kO .mgInRev) (fun _ => some false) (.goto fun _ => Sum.inl .iBefore)))
  | .emitYSkip =>
    .pop (C.kU .lStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .uTmp) (fun _ => ())
          (.pop (C.kB .wStk) (fun s o => C.setOpt s (o.map some))
            (.branch (fun s => s.1.isSome)
              (.push (C.kB .wTmp) (fun s => s.1 == some (some true))
                (.goto fun _ => Sum.inl .emitYSkip))
              (.goto fun _ => Sum.inl .emitYSkip))))
        (.goto fun _ => Sum.inl .emitYRestL))
  | .emitYRestL => C.moveUnitStmt .emitYRestL .emitYCopy .uTmp .lStk
  | .emitYCopy =>
    .pop (C.kB .yStk) (fun s o => C.setOpt s (o.map some))
      (.branch (fun s => s.1.isSome)
        (.push (C.kB .yTmp) (fun s => s.1 == some (some true))
          (.push (C.kO .mgInRev) (fun _ => some true)
            (.push (C.kO .mgInRev) (fun s => some (s.1 == some (some true)))
              (.goto fun _ => Sum.inl .emitYCopy))))
        (.push (C.kO .mgInRev) (fun _ => some false) (.goto fun _ => Sum.inl .emitYRest)))
  | .emitYRest => C.moveBoolStmt .emitYRest .copyJRemToICnt .yTmp .yStk
  | .copyJRemToICnt => C.copyUnitStmt .copyJRemToICnt .restJRemICnt .jRemStk .iCnt .uTmp
  | .restJRemICnt => C.moveUnitStmt .restJRemICnt .iAfter .uTmp .jRemStk
  | .iAfter =>
    .pop (C.kU .iCnt) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl .iAfterLoad)
        (.goto fun _ => Sum.inl .restW))
  | .iAfterLoad =>
    .pop (C.kU .lStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .uTmp) (fun _ => ())
          (.pop (C.kB .wStk) (fun s o => C.setOpt s (o.map some))
            (.branch (fun s => s.1.isSome)
              (.push (C.kB .wTmp) (fun s => s.1 == some (some true))
                (.push (C.kB .blkRev) (fun s => s.1 == some (some true))
                  (.goto fun _ => Sum.inl .iAfterLoad)))
              (.goto fun _ => Sum.inl .iAfterLoad))))
        (.goto fun _ => Sum.inl .iAfterRestL))
  | .iAfterRestL => C.moveUnitStmt .iAfterRestL .iAfterPushMf .uTmp .lStk
  | .iAfterPushMf =>
    .pop (C.kB .blkRev) (fun s o => C.setOpt s (o.map some))
      (.branch (fun s => s.1.isSome)
        (.push (C.kF C.Mf.tm.k₀)
          (fun s => C.Mf.inputAlphabet.invFun (s.1 == some (some true)))
          (.goto fun _ => Sum.inl .iAfterPushMf))
        (.load (fun s => (s.1, 1, s.2.2.1, C.Mf.tm.initialState, s.2.2.2.2))
          (.goto fun _ => Sum.inr (Sum.inl C.Mf.tm.main))))
  | .afterMfAfter =>
    .pop (C.kF C.Mf.tm.k₁) (fun s o => C.setOpt s (o.map fun g => some (C.Mf.outputAlphabet g)))
      (.branch (fun s => s.1.isSome)
        (.push (C.kO .mgInRev) (fun _ => some true)
          (.push (C.kO .mgInRev) (fun s => some (s.1 == some (some true)))
            (.goto fun _ => Sum.inl .afterMfAfter)))
        (.push (C.kO .mgInRev) (fun _ => some false) (.goto fun _ => Sum.inl .iAfter)))
  | .restW =>
    .pop (C.kB .wTmp) (fun s o => C.setOpt s (o.map some))
      (.branch (fun s => s.1.isSome)
        (.push (C.kB .wStk) (fun s => s.1 == some (some true)) (.goto fun _ => Sum.inl .restW))
        (.push (C.kO .mgInRev) (fun _ => none) (.goto fun _ => Sum.inl .pushRG)))
  | .pushRG =>
    .pop (C.kU .cStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .uTmp) (fun _ => ())
          (.pop (C.kB .rgBuf) (fun s o => C.setOpt s (o.map some))
            (.branch (fun s => s.1.isSome)
              (.push (C.kB .wTmp) (fun s => s.1 == some (some true))
                (.push (C.kO .mgInRev) (fun s => some (s.1 == some (some true)))
                  (.goto fun _ => Sum.inl .pushRG)))
              (.goto fun _ => Sum.inl .pushRG))))
        (.goto fun _ => Sum.inl .restCPushRG))
  | .restCPushRG => C.moveUnitStmt .restCPushRG .restRGPush .uTmp .cStk
  | .restRGPush => C.moveBoolStmt .restRGPush .loadMg .wTmp .rgBuf
  | .loadMg =>
    .pop (C.kO .mgInRev) (fun s o => C.setOpt s o)
      (.branch (fun s => s.1 == some (some true))
        (.push (C.kG C.Mg.tm.k₀) (fun _ => C.Mg.inputAlphabet.invFun (some true))
          (.goto fun _ => Sum.inl .loadMg))
        (.branch (fun s => s.1 == some (some false))
          (.push (C.kG C.Mg.tm.k₀) (fun _ => C.Mg.inputAlphabet.invFun (some false))
            (.goto fun _ => Sum.inl .loadMg))
          (.branch (fun s => s.1 == some none)
            (.push (C.kG C.Mg.tm.k₀) (fun _ => C.Mg.inputAlphabet.invFun none)
              (.goto fun _ => Sum.inl .loadMg))
            (.load (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, C.Mg.tm.initialState))
              (.goto fun _ => Sum.inr (Sum.inr C.Mg.tm.main))))))
  | .copyJCurSkip => C.copyUnitStmt .copyJCurSkip .restJCurSkip .jCurStk .iCnt .uTmp
  | .restJCurSkip => C.moveUnitStmt .restJCurSkip .skipBlocks .uTmp .jCurStk
  | .skipBlocks =>
    .pop (C.kU .iCnt) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl .skipOne)
        (.goto fun _ => Sum.inl .takeXCand))
  | .skipOne =>
    .pop (C.kU .lStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .uTmp) (fun _ => ())
          (.pop (C.kG C.Mg.tm.k₁) (fun s _ => s) (.goto fun _ => Sum.inl .skipOne)))
        (.goto fun _ => Sum.inl .skipRestL))
  | .skipRestL => C.moveUnitStmt .skipRestL .skipBlocks .uTmp .lStk
  | .takeXCand =>
    .pop (C.kU .lStk) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.push (C.kU .uTmp) (fun _ => ())
          (.pop (C.kG C.Mg.tm.k₁)
            (fun s o => C.setOpt s (o.map fun g => some (C.Mg.outputAlphabet g)))
            (.branch (fun s => s.1.isSome)
              (.push (C.kB .blkRev) (fun s => s.1 == some (some true))
                (.goto fun _ => Sum.inl .takeXCand))
              (.goto fun _ => Sum.inl .takeXCand))))
        (.goto fun _ => Sum.inl .takeXRestL))
  | .takeXRestL => C.moveUnitStmt .takeXRestL .drainMg .uTmp .lStk
  | .drainMg =>
    .pop (C.kG C.Mg.tm.k₁) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl .drainMg)
        (.goto fun _ => Sum.inl .loadXCand))
  | .loadXCand =>
    .pop (C.kB .blkRev) (fun s o => C.setOpt s (o.map some))
      (.branch (fun s => s.1.isSome)
        (.push (C.kB .xCand) (fun s => s.1 == some (some true))
          (.push (C.kF C.Mf.tm.k₀)
            (fun s => C.Mf.inputAlphabet.invFun (s.1 == some (some true)))
            (.goto fun _ => Sum.inl .loadXCand)))
        (.load (fun s => (s.1, 2, s.2.2.1, C.Mf.tm.initialState, s.2.2.2.2))
          (.goto fun _ => Sum.inr (Sum.inl C.Mf.tm.main))))
  | .cmpY =>
    .pop (C.kF C.Mf.tm.k₁) (fun s o => C.setOpt s (o.map fun g => some (C.Mf.outputAlphabet g)))
      (.branch (fun s => s.1 == some (some true))
        (.pop (C.kB .yStk) (fun s o => C.setOpt s (o.map some))
          (.branch (fun s => s.1 == some (some true))
            (.push (C.kB .yTmp) (fun _ => true) (.goto fun _ => Sum.inl .cmpY))
            (.branch (fun s => s.1 == some (some false))
              (.push (C.kB .yTmp) (fun _ => false) (.goto fun _ => Sum.inl .cmpFailDrainMf))
              (.goto fun _ => Sum.inl .cmpFailDrainMf))))
        (.branch (fun s => s.1 == some (some false))
          (.pop (C.kB .yStk) (fun s o => C.setOpt s (o.map some))
            (.branch (fun s => s.1 == some (some false))
              (.push (C.kB .yTmp) (fun _ => false) (.goto fun _ => Sum.inl .cmpY))
              (.branch (fun s => s.1 == some (some true))
                (.push (C.kB .yTmp) (fun _ => true) (.goto fun _ => Sum.inl .cmpFailDrainMf))
                (.goto fun _ => Sum.inl .cmpFailDrainMf))))
          (.pop (C.kB .yStk) (fun s o => C.setOpt s (o.map some))
            (.branch (fun s => s.1.isSome)
              (.push (C.kB .yTmp) (fun s => s.1 == some (some true))
                (.goto fun _ => Sum.inl .cmpFailRestY))
              (.goto fun _ => Sum.inl (.clearAux ⟨1, by omega⟩))))))
  | .cmpFailDrainMf =>
    .pop (C.kF C.Mf.tm.k₁) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl .cmpFailDrainMf)
        (.goto fun _ => Sum.inl .cmpFailRestY))
  | .cmpFailRestY => C.moveBoolStmt .cmpFailRestY .cmpFailClearX .yTmp .yStk
  | .cmpFailClearX =>
    .pop (C.kB .xCand) (fun s o => C.setOpt s (o.map some))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl .cmpFailClearX)
        (.push (C.kU .jCurStk) (fun _ => ()) (.goto fun _ => Sum.inl .tryAllJ)))
  | .clearAux j =>
    .pop (Sum.inl (clearAuxKeyI j)) (fun s o => C.setOpt s (o.map fun _ => none))
      (.branch (fun s => s.1.isSome)
        (.goto fun _ => Sum.inl (.clearAux j))
        (if h : j.val + 1 < 27 then .goto fun _ => Sum.inl (.clearAux ⟨j.val + 1, h⟩)
         else .goto fun _ => Sum.inl .revXToBlk))
  | .revXToBlk => C.moveBoolStmt .revXToBlk .revBlkToOut .xCand .blkRev
  | .revBlkToOut =>
    .pop (C.kB .blkRev) (fun s o => C.setOpt s (o.map some))
      (.branch (fun s => s.1.isSome)
        (.push (C.kB .ioOut) (fun s => s.1 == some (some true)) (.goto fun _ => Sum.inl .revBlkToOut))
        (.load (fun _ => (none, 0, false, C.Mf.tm.initialState, C.Mg.tm.initialState)) .halt))
def N : FinTM2 where
  K := C.KN
  kFin := by
    let := C.Mf.tm.kFin
    let := C.Mg.tm.kFin
    infer_instance
  k₀ := C.kO .ioIn
  k₁ := C.kB .ioOut
  Γ := C.GN
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  Λ := C.ΛN
  ΛFin := by
    let := C.Mf.tm.ΛFin
    let := C.Mg.tm.ΛFin
    infer_instance
  main := Sum.inl .parseL
  σ := C.σN
  σFin := by
    let := C.Mf.tm.σFin
    let := C.Mg.tm.σFin
    infer_instance
  initialState := (none, 0, false, C.Mf.tm.initialState, C.Mg.tm.initialState)
  m := fun
    | Sum.inl q => C.ctrlStmt q
    | Sum.inr (Sum.inl q) => C.liftStmtF (C.Mf.tm.m q)
    | Sum.inr (Sum.inr q) => C.liftStmtG (C.Mg.tm.m q)
def initV : C.σN := (none, 0, false, C.Mf.tm.initialState, C.Mg.tm.initialState)
def cfgV (q : CtrlΛI C.c C.k C.D) (v : C.σN)
    (sO : AuxOpt → List (Option Bool)) (sB : AuxBool → List Bool)
    (sU : AuxUnit → List Unit)
    (subF : ∀ k : C.Mf.tm.K, List (C.Mf.tm.Γ k))
    (subG : ∀ k : C.Mg.tm.K, List (C.Mg.tm.Γ k)) : TM2.Cfg C.N.Γ C.N.Λ C.N.σ :=
  ⟨some (Sum.inl q), v, C.mkStk sO sB sU subF subG⟩
@[local simp] lemma upd_O (sO sB sU subF subG) (k : AuxOpt) (xs : List (Option Bool)) :
    @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK
        (C.mkStk sO sB sU subF subG) (C.kO k) xs =
      C.mkStk (update sO k xs) sB sU subF subG := by
  funext j; simp only [update]; split_ifs with h1
  · subst h1; simp [mkStk, update]
  · rcases j with (j | j | j) | j | j
    · have hne : j ≠ k := fun h => h1 (by subst h; rfl)
      simp [mkStk, update, hne]
    all_goals rfl
@[local simp] lemma upd_B (sO sB sU subF subG) (k : AuxBool) (xs : List Bool) :
    @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK
        (C.mkStk sO sB sU subF subG) (C.kB k) xs =
      C.mkStk sO (update sB k xs) sU subF subG := by
  funext j; simp only [update]; split_ifs with h1
  · subst h1; simp [mkStk, update]
  · rcases j with (j | j | j) | j | j
    · rfl
    · have hne : j ≠ k := fun h => h1 (by subst h; rfl)
      simp [mkStk, update, hne]
    all_goals rfl
@[local simp] lemma upd_U (sO sB sU subF subG) (k : AuxUnit) (xs : List Unit) :
    @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK
        (C.mkStk sO sB sU subF subG) (C.kU k) xs =
      C.mkStk sO sB (update sU k xs) subF subG := by
  funext j; simp only [update]; split_ifs with h1
  · subst h1; simp [mkStk, update]
  · rcases j with (j | j | j) | j | j
    · rfl
    · rfl
    · have hne : j ≠ k := fun h => h1 (by subst h; rfl)
      simp [mkStk, update, hne]
    all_goals rfl
@[local simp] lemma upd_F (sO sB sU subF subG) (k : C.Mf.tm.K) (xs : List (C.Mf.tm.Γ k)) :
    @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK
        (C.mkStk sO sB sU subF subG) (C.kF k) xs =
      C.mkStk sO sB sU (@update _ _ C.Mf.tm.decidableEqK subF k xs) subG := by
  funext j; simp only [update]; split_ifs with h1
  · subst h1; simp [mkStk, update]
  · rcases j with (j | j | j) | j | j
    · rfl
    · rfl
    · rfl
    · have hne : j ≠ k := fun h => h1 (by subst h; rfl)
      simp [mkStk, update, hne]
    · rfl
@[local simp] lemma upd_G (sO sB sU subF subG) (k : C.Mg.tm.K) (xs : List (C.Mg.tm.Γ k)) :
    @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK
        (C.mkStk sO sB sU subF subG) (C.kG k) xs =
      C.mkStk sO sB sU subF (@update _ _ C.Mg.tm.decidableEqK subG k xs) := by
  funext j; simp only [update]; split_ifs with h1
  · subst h1; simp [mkStk, update]
  · rcases j with (j | j | j) | j | j
    · rfl
    · rfl
    · rfl
    · rfl
    · have hne : j ≠ k := fun h => h1 (by subst h; rfl)
      simp [mkStk, update, hne]
lemma setOpt_setOpt (v : C.σN) (o₁ o₂ : Option (Option Bool)) :
    C.setOpt (C.setOpt v o₁) o₂ = C.setOpt v o₂ := rfl
lemma step_ctrl (q : CtrlΛI C.c C.k C.D) (v : C.σN) (sO sB sU subF subG) :
    C.N.step (C.cfgV q v sO sB sU subF subG) =
      some (@TM2.stepAux C.KN C.GN C.ΛN C.σN C.N.decidableEqK
        (C.ctrlStmt q) v (C.mkStk sO sB sU subF subG)) := rfl
/- ## Sub-machine lifting lemmas (`Mf` and `Mg`) -/
def mfRetTarget (r : Fin 3) : CtrlΛI C.c C.k C.D :=
  if r == 0 then .afterMfBefore else if r == 1 then .afterMfAfter else .cmpY
lemma stepAux_liftF (st : TM2.Stmt C.Mf.tm.Γ C.Mf.tm.Λ C.Mf.tm.σ)
    (vOpt : Option (Option Bool)) (ret : Fin 3) (pr : Bool)
    (sf : C.Mf.tm.σ) (sg : C.Mg.tm.σ) (sO sB sU subF subG) :
    let res := @TM2.stepAux C.Mf.tm.K C.Mf.tm.Γ C.Mf.tm.Λ C.Mf.tm.σ C.Mf.tm.decidableEqK st sf subF
    @TM2.stepAux C.KN C.GN C.ΛN C.σN C.N.decidableEqK (C.liftStmtF st)
        (vOpt, ret, pr, sf, sg) (C.mkStk sO sB sU subF subG) =
      ⟨match res.l with
        | some q => some (Sum.inr (Sum.inl q))
        | none => some (Sum.inl (C.mfRetTarget ret)),
       (vOpt, ret, pr, res.var, sg),
       C.mkStk sO sB sU res.stk subG⟩ := by
  induction st generalizing sf subF with
  | push k f q ih =>
    simp only [liftStmtF, TM2.stepAux]
    rw [C.upd_F]
    exact ih sf (@update _ _ C.Mf.tm.decidableEqK subF k (f sf :: subF k))
  | peek k f q ih =>
    simp only [liftStmtF, TM2.stepAux, mkStk_F]
    exact ih (f sf (subF k).head?) subF
  | pop k f q ih =>
    simp only [liftStmtF, TM2.stepAux, mkStk_F]
    rw [C.upd_F]
    exact ih (f sf (subF k).head?) (@update _ _ C.Mf.tm.decidableEqK subF k (subF k).tail)
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmtF, TM2.stepAux]
    cases f sf
    · exact ih₂ sf subF
    · exact ih₁ sf subF
  | goto f =>
    simp [liftStmtF, TM2.stepAux]
  | halt =>
    simp only [liftStmtF, TM2.stepAux, mfRetTarget]
    fin_cases ret <;> rfl
  | load f q ih =>
    simp only [liftStmtF, TM2.stepAux]
    exact ih (f sf) subF
lemma iterate_liftF_to_halt (n : ℕ) (q : C.Mf.tm.Λ)
    (vOpt : Option (Option Bool)) (ret : Fin 3) (pr : Bool)
    (sf sf' : C.Mf.tm.σ) (sg : C.Mg.tm.σ) (sO sB sU subF subF' subG)
    (h : (Option.bind · C.Mf.tm.step)^[n] (some ⟨some q, sf, subF⟩) = some ⟨none, sf', subF'⟩) :
    rIn C.N
      ⟨some (Sum.inr (Sum.inl q)), (vOpt, ret, pr, sf, sg), C.mkStk sO sB sU subF subG⟩
      (C.cfgV (C.mfRetTarget ret) (vOpt, ret, pr, sf', sg) sO sB sU subF' subG) n := by
  induction n generalizing q sf subF with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at h
    injection h with h
    have hq : (some q : Option C.Mf.tm.Λ) = none := congrArg TM2.Cfg.l h
    exact absurd hq (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    let := C.Mf.tm.decidableEqK
    let := C.N.decidableEqK
    have hstep1 : (some ⟨some q, sf, subF⟩).bind C.Mf.tm.step =
        some (TM2.stepAux (C.Mf.tm.m q) sf subF) := rfl
    rw [hstep1] at h
    set mid := TM2.stepAux (C.Mf.tm.m q) sf subF with hmid
    have hNstep : C.N.step
        ⟨some (Sum.inr (Sum.inl q)), (vOpt, ret, pr, sf, sg), C.mkStk sO sB sU subF subG⟩ =
        some ⟨match mid.l with
          | some q' => some (Sum.inr (Sum.inl q'))
          | none => some (Sum.inl (C.mfRetTarget ret)),
          (vOpt, ret, pr, mid.var, sg), C.mkStk sO sB sU mid.stk subG⟩ := by
      change some (TM2.stepAux (C.liftStmtF (C.Mf.tm.m q)) (vOpt, ret, pr, sf, sg)
        (C.mkStk sO sB sU subF subG)) = _
      exact congrArg some (C.stepAux_liftF (C.Mf.tm.m q) vOpt ret pr sf sg sO sB sU subF subG)
    cases hl : mid.l with
    | none =>
      cases n with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at h
        have hmid_eq : mid = ⟨none, sf', subF'⟩ := Option.some.inj h
        rw [hl] at hNstep
        have hfin : (⟨some (Sum.inl (C.mfRetTarget ret)), (vOpt, ret, pr, mid.var, sg),
              C.mkStk sO sB sU mid.stk subG⟩ : C.N.Cfg) =
            C.cfgV (C.mfRetTarget ret) (vOpt, ret, pr, sf', sg) sO sB sU subF' subG := by
          rw [hmid_eq]; rfl
        rw [hfin] at hNstep
        exact rIn_step hNstep
      | succ n' =>
        have h' : (Option.bind · C.Mf.tm.step)^[n'] ((some mid).bind C.Mf.tm.step) =
            some ⟨none, sf', subF'⟩ := h
        have hnone : (some mid).bind C.Mf.tm.step = none := by
          cases hmid_eq : mid with
          | mk l v s =>
            rw [hmid_eq] at hl; dsimp only at hl; subst hl; rfl
        rw [hnone] at h'
        have hstay : ∀ m, (Option.bind · C.Mf.tm.step)^[m] none = none := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
        rw [hstay] at h'
        exact absurd h' (by simp)
    | some q' =>
      rw [hl] at hNstep
      have hmid' : mid = ⟨some q', mid.var, mid.stk⟩ := by
        cases hmid_eq : mid with
        | mk l v s =>
          rw [hmid_eq] at hl
          dsimp only at hl
          subst hl
          rfl
      rw [hmid'] at h
      exact rIn_step_trans hNstep (ih q' mid.var mid.stk h)
lemma stepAux_liftG (st : TM2.Stmt C.Mg.tm.Γ C.Mg.tm.Λ C.Mg.tm.σ)
    (vOpt : Option (Option Bool)) (ret : Fin 3) (pr : Bool)
    (sf : C.Mf.tm.σ) (sg : C.Mg.tm.σ) (sO sB sU subF subG) :
    let res := @TM2.stepAux C.Mg.tm.K C.Mg.tm.Γ C.Mg.tm.Λ C.Mg.tm.σ C.Mg.tm.decidableEqK st sg subG
    @TM2.stepAux C.KN C.GN C.ΛN C.σN C.N.decidableEqK (C.liftStmtG st)
        (vOpt, ret, pr, sf, sg) (C.mkStk sO sB sU subF subG) =
      ⟨match res.l with
        | some q => some (Sum.inr (Sum.inr q))
        | none => some (Sum.inl .copyJCurSkip),
       (vOpt, ret, pr, sf, res.var),
       C.mkStk sO sB sU subF res.stk⟩ := by
  induction st generalizing sg subG with
  | push k f q ih =>
    simp only [liftStmtG, TM2.stepAux]
    rw [C.upd_G]
    exact ih sg (@update _ _ C.Mg.tm.decidableEqK subG k (f sg :: subG k))
  | peek k f q ih =>
    simp only [liftStmtG, TM2.stepAux, mkStk_G]
    exact ih (f sg (subG k).head?) subG
  | pop k f q ih =>
    simp only [liftStmtG, TM2.stepAux, mkStk_G]
    rw [C.upd_G]
    exact ih (f sg (subG k).head?) (@update _ _ C.Mg.tm.decidableEqK subG k (subG k).tail)
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmtG, TM2.stepAux]
    cases f sg
    · exact ih₂ sg subG
    · exact ih₁ sg subG
  | goto f =>
    simp [liftStmtG, TM2.stepAux]
  | halt =>
    simp [liftStmtG, TM2.stepAux]
  | load f q ih =>
    simp only [liftStmtG, TM2.stepAux]
    exact ih (f sg) subG
lemma iterate_liftG_to_halt (n : ℕ) (q : C.Mg.tm.Λ)
    (vOpt : Option (Option Bool)) (ret : Fin 3) (pr : Bool)
    (sf : C.Mf.tm.σ) (sg sg' : C.Mg.tm.σ) (sO sB sU subF subG subG')
    (h : (Option.bind · C.Mg.tm.step)^[n] (some ⟨some q, sg, subG⟩) = some ⟨none, sg', subG'⟩) :
    rIn C.N
      ⟨some (Sum.inr (Sum.inr q)), (vOpt, ret, pr, sf, sg), C.mkStk sO sB sU subF subG⟩
      (C.cfgV .copyJCurSkip (vOpt, ret, pr, sf, sg') sO sB sU subF subG') n := by
  induction n generalizing q sg subG with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at h
    injection h with h
    have hq : (some q : Option C.Mg.tm.Λ) = none := congrArg TM2.Cfg.l h
    exact absurd hq (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    let := C.Mg.tm.decidableEqK
    let := C.N.decidableEqK
    have hstep1 : (some ⟨some q, sg, subG⟩).bind C.Mg.tm.step =
        some (TM2.stepAux (C.Mg.tm.m q) sg subG) := rfl
    rw [hstep1] at h
    set mid := TM2.stepAux (C.Mg.tm.m q) sg subG with hmid
    have hNstep : C.N.step
        ⟨some (Sum.inr (Sum.inr q)), (vOpt, ret, pr, sf, sg), C.mkStk sO sB sU subF subG⟩ =
        some ⟨match mid.l with
          | some q' => some (Sum.inr (Sum.inr q'))
          | none => some (Sum.inl .copyJCurSkip),
          (vOpt, ret, pr, sf, mid.var), C.mkStk sO sB sU subF mid.stk⟩ := by
      change some (TM2.stepAux (C.liftStmtG (C.Mg.tm.m q)) (vOpt, ret, pr, sf, sg)
        (C.mkStk sO sB sU subF subG)) = _
      exact congrArg some (C.stepAux_liftG (C.Mg.tm.m q) vOpt ret pr sf sg sO sB sU subF subG)
    cases hl : mid.l with
    | none =>
      cases n with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at h
        have hmid_eq : mid = ⟨none, sg', subG'⟩ := Option.some.inj h
        rw [hl] at hNstep
        have hfin : (⟨some (Sum.inl .copyJCurSkip), (vOpt, ret, pr, sf, mid.var),
              C.mkStk sO sB sU subF mid.stk⟩ : C.N.Cfg) =
            C.cfgV .copyJCurSkip (vOpt, ret, pr, sf, sg') sO sB sU subF subG' := by
          rw [hmid_eq]; rfl
        rw [hfin] at hNstep
        exact rIn_step hNstep
      | succ n' =>
        have h' : (Option.bind · C.Mg.tm.step)^[n'] ((some mid).bind C.Mg.tm.step) =
            some ⟨none, sg', subG'⟩ := h
        have hnone : (some mid).bind C.Mg.tm.step = none := by
          cases hmid_eq : mid with
          | mk l v s =>
            rw [hmid_eq] at hl; dsimp only at hl; subst hl; rfl
        rw [hnone] at h'
        have hstay : ∀ m, (Option.bind · C.Mg.tm.step)^[m] none = none := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm]; rfl
        rw [hstay] at h'
        exact absurd h' (by simp)
    | some q' =>
      rw [hl] at hNstep
      have hmid' : mid = ⟨some q', mid.var, mid.stk⟩ := by
        cases hmid_eq : mid with
        | mk l v s =>
          rw [hmid_eq] at hl
          dsimp only at hl
          subst hl
          rfl
      rw [hmid'] at h
      exact rIn_step_trans hNstep (ih q' mid.var mid.stk h)
/- ## Generic combinator `rIn` lemmas -/
lemma drainUnit_run {q next : CtrlΛI C.c C.k C.D} {u : AuxUnit}
    (hm : C.ctrlStmt q = C.drainUnitStmt q next u)
    (v : C.σN) (sO sB sU subF subG) (xs : List Unit) :
    rIn C.N
      (C.cfgV q v sO sB (update sU u xs) subF subG)
      (C.cfgV next (C.setOpt v none) sO sB (update sU u []) subF subG)
      (xs.length + 1) := by
  induction xs generalizing v with
  | nil =>
    have hstep : C.N.step (C.cfgV q v sO sB (update sU u []) subF subG) =
        some (C.cfgV next (C.setOpt v none) sO sB (update sU u []) subF subG) := by
      rw [step_ctrl, hm]
      simp [drainUnitStmt, TM2.stepAux, List.head?_nil, List.tail_nil, setOpt, cfgV]; rfl
    exact rIn_step hstep
  | cons a tl ih =>
    have hstep : C.N.step (C.cfgV q v sO sB (update sU u (a :: tl)) subF subG) =
        some (C.cfgV q (C.setOpt v (some none)) sO sB (update sU u tl) subF subG) := by
      rw [step_ctrl, hm]
      simp [drainUnitStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
        update_idem]; rfl
    have h1 := rIn_step_trans hstep (ih (C.setOpt v (some none)))
    simpa [setOpt_setOpt] using h1
lemma moveUnit_run {q next : CtrlΛI C.c C.k C.D} {src dst : AuxUnit}
    (hne : src ≠ dst) (hm : C.ctrlStmt q = C.moveUnitStmt q next src dst)
    (v : C.σN) (sO sB sU subF subG) (xs ys : List Unit) :
    rIn C.N
      (C.cfgV q v sO sB (update (update sU src xs) dst ys) subF subG)
      (C.cfgV next (C.setOpt v none) sO sB
        (update (update sU src []) dst (xs ++ ys)) subF subG)
      (xs.length + 1) := by
  induction xs generalizing v ys with
  | nil =>
    have hstep : C.N.step
        (C.cfgV q v sO sB (update (update sU src []) dst ys) subF subG) =
        some (C.cfgV next (C.setOpt v none) sO sB
          (update (update sU src []) dst ys) subF subG) := by
      rw [step_ctrl, hm]
      have hsrc : update (update sU src []) dst ys src = [] := by
        simp [update, hne]
      simp [moveUnitStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k
      by_cases hk : k = src
      · subst hk; simp [update, hne]
      · simp [update, hk]
    exact rIn_step hstep
  | cons a tl ih =>
    have hstep : C.N.step
        (C.cfgV q v sO sB (update (update sU src (a :: tl)) dst ys) subF subG) =
        some (C.cfgV q (C.setOpt v (some none)) sO sB
          (update (update sU src tl) dst (() :: ys)) subF subG) := by
      rw [step_ctrl, hm]
      have hsrc : update (update sU src (a :: tl)) dst ys src = a :: tl := by
        simp [update, hne]
      simp [moveUnitStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k
      by_cases hk2 : k = dst
      · subst hk2; simp [update, hne.symm]
      · by_cases hk1 : k = src
        · subst hk1; simp [update, hne]
        · simp [update, hk1, hk2]
    have h1 := rIn_step_trans hstep (ih (C.setOpt v (some none)) (() :: ys))
    have hlen : ∀ (l₁ l₂ : List Unit), l₁ ++ () :: l₂ = () :: l₁ ++ l₂ := by
      intro l₁ l₂; induction l₁ with
      | nil => rfl
      | cons b t ih' => cases b; exact congrArg (() :: ·) ih'
    cases a
    simpa [setOpt_setOpt, hlen] using h1
lemma copyUnit_run {q next : CtrlΛI C.c C.k C.D} {src dst tmp : AuxUnit}
    (h12 : src ≠ dst) (h13 : src ≠ tmp) (h23 : dst ≠ tmp)
    (hm : C.ctrlStmt q = C.copyUnitStmt q next src dst tmp)
    (v : C.σN) (sO sB sU subF subG) (xs ys zs : List Unit) :
    rIn C.N
      (C.cfgV q v sO sB
        (update (update (update sU src xs) dst ys) tmp zs) subF subG)
      (C.cfgV next (C.setOpt v none) sO sB
        (update (update (update sU src []) dst (xs ++ ys)) tmp (xs ++ zs))
        subF subG)
      (xs.length + 1) := by
  induction xs generalizing v ys zs with
  | nil =>
    have hstep : C.N.step
        (C.cfgV q v sO sB
          (update (update (update sU src []) dst ys) tmp zs) subF subG) =
        some (C.cfgV next (C.setOpt v none) sO sB
          (update (update (update sU src []) dst ys) tmp zs) subF subG) := by
      rw [step_ctrl, hm]
      have hcomm : update (update (update sU src []) dst ys) tmp zs src = [] := by
        simp [update, h12, h13]
      simp [copyUnitStmt, TM2.stepAux, hcomm, List.head?_nil, List.tail_nil, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k
      by_cases hk : k = src
      · subst hk; simp [update, h12, h13]
      · simp [update, hk]
    exact rIn_step hstep
  | cons a tl ih =>
    have ha : a = () := rfl
    subst ha
    have hstep : C.N.step
        (C.cfgV q v sO sB
          (update (update (update sU src (() :: tl)) dst ys) tmp zs)
          subF subG) =
        some (C.cfgV q (C.setOpt v (some none)) sO sB
          (update (update (update sU src tl) dst (() :: ys)) tmp (() :: zs))
          subF subG) := by
      rw [step_ctrl, hm]
      have hsrc : update (update (update sU src (() :: tl)) dst ys) tmp zs src =
          () :: tl := by simp [update, h12, h13]
      simp [copyUnitStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k
      by_cases hk3 : k = tmp
      · subst hk3; simp [update, h13.symm, h23.symm]
      · by_cases hk2 : k = dst
        · subst hk2; simp [update, h12.symm, h23]
        · by_cases hk1 : k = src
          · subst hk1; simp [update, h12, h13]
          · simp [update, hk1, hk2, hk3]
    have h1 := rIn_step_trans hstep (ih (C.setOpt v (some none)) (() :: ys) (() :: zs))
    have hunit : ∀ (l₁ l₂ : List Unit), l₁ ++ () :: l₂ = () :: l₁ ++ l₂ := by
      intro l₁ l₂; induction l₁ with
      | nil => rfl
      | cons b t iht => cases b; simp [iht]
    simpa [setOpt_setOpt, hunit] using h1
lemma dblUnit_run {q next : CtrlΛI C.c C.k C.D} {src tmp : AuxUnit}
    (hne : src ≠ tmp) (hm : C.ctrlStmt q = C.dblUnitStmt q next src tmp)
    (v : C.σN) (sO sB sU subF subG) (xs ys : List Unit) :
    rIn C.N
      (C.cfgV q v sO sB (update (update sU src xs) tmp ys) subF subG)
      (C.cfgV next (C.setOpt v none) sO sB
        (update (update sU src []) tmp (List.replicate (2 * xs.length) () ++ ys))
        subF subG)
      (xs.length + 1) := by
  induction xs generalizing v ys with
  | nil =>
    have hstep : C.N.step
        (C.cfgV q v sO sB (update (update sU src []) tmp ys) subF subG) =
        some (C.cfgV next (C.setOpt v none) sO sB
          (update (update sU src []) tmp ys) subF subG) := by
      rw [step_ctrl, hm]
      have hsrc : update (update sU src []) tmp ys src = [] := by
        simp [update, hne]
      simp [dblUnitStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k
      by_cases hk : k = src
      · subst hk; simp [update, hne]
      · simp [update, hk]
    exact rIn_step hstep
  | cons a tl ih =>
    have hstep : C.N.step
        (C.cfgV q v sO sB (update (update sU src (a :: tl)) tmp ys) subF subG) =
        some (C.cfgV q (C.setOpt v (some none)) sO sB
          (update (update sU src tl) tmp (() :: () :: ys)) subF subG) := by
      rw [step_ctrl, hm]
      have hsrc : update (update sU src (a :: tl)) tmp ys src = a :: tl := by
        simp [update, hne]
      simp [dblUnitStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k
      by_cases hk2 : k = tmp
      · subst hk2; simp [update, hne.symm]
      · by_cases hk1 : k = src
        · subst hk1; simp [update, hne]
        · simp [update, hk1, hk2]
    have h1 := rIn_step_trans hstep (ih (C.setOpt v (some none)) (() :: () :: ys))
    have hrep : List.replicate (2 * tl.length) () ++ () :: () :: ys =
        List.replicate (2 * (tl.length + 1)) () ++ ys := by
      have : 2 * (tl.length + 1) = 2 * tl.length + 2 := by ring
      rw [this, List.replicate_add, List.append_assoc]; rfl
    simpa [setOpt_setOpt, hrep] using h1
lemma dblChain_run {r : ℕ} (dbl mov : Fin r → CtrlΛI C.c C.k C.D)
    (after : CtrlΛI C.c C.k C.D) {src tmp : AuxUnit} (hne : src ≠ tmp)
    (hdbl : ∀ i : Fin r, C.ctrlStmt (dbl i) = C.dblUnitStmt (dbl i) (mov i) src tmp)
    (hmov : ∀ i : Fin r, C.ctrlStmt (mov i) =
      C.moveUnitStmt (mov i) (if h : i.val + 1 < r then dbl ⟨i.val + 1, h⟩ else after) tmp src)
    (idx : ℕ) (hidx : idx < r) (v : C.σN) (sO sB sU subF subG) (a : ℕ) :
    rIn C.N
      (C.cfgV (dbl ⟨idx, hidx⟩) v sO sB
        (update (update sU src (List.replicate a ())) tmp []) subF subG)
      (C.cfgV after (C.setOpt v none) sO sB
        (update (update sU src (List.replicate (2 ^ (r - idx) * a) ())) tmp [])
        subF subG)
      (3 * (2 ^ (r - idx) - 1) * a + 2 * (r - idx)) := by
  have hgen : ∀ (rem : ℕ) (hrem : rem ≤ r) (hpos : 0 < rem) (v : C.σN) (a : ℕ),
      rIn C.N
        (C.cfgV (dbl ⟨r - rem, by omega⟩) v sO sB
          (update (update sU src (List.replicate a ())) tmp []) subF subG)
        (C.cfgV after (C.setOpt v none) sO sB
          (update (update sU src (List.replicate (2 ^ rem * a) ())) tmp [])
          subF subG)
        (3 * (2 ^ rem - 1) * a + 2 * rem) := by
    intro rem
    induction rem with
    | zero => intro _ hpos; omega
    | succ rem ih =>
      intro hrem _ v a
      set i : Fin r := ⟨r - (rem + 1), by omega⟩
      have h1 := C.dblUnit_run hne (hdbl i) v sO sB sU subF subG (List.replicate a ()) []
      simp only [List.length_replicate, List.append_nil] at h1
      have h2 := C.moveUnit_run hne.symm (hmov i) (C.setOpt v none) sO sB sU subF subG
        (List.replicate (2 * a) ()) []
      simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at h2
      rw [update_comm hne.symm] at h2
      have h2' : rIn C.N
          (C.cfgV (mov i) (C.setOpt v none) sO sB
            (update (update sU src []) tmp (List.replicate (2 * a) ())) subF subG)
          (C.cfgV (if h : i.val + 1 < r then dbl ⟨i.val + 1, h⟩ else after) (C.setOpt v none) sO sB
            (update (update sU src (List.replicate (2 * a) ())) tmp []) subF subG)
          (2 * a + 1) := by
        simpa [update_comm hne] using h2
      have h12 := rIn_trans h1 h2'
      cases rem with
      | zero =>
        have hnot : ¬ (i.val + 1 < r) := by simp [i]; omega
        simp only [hnot, dite_false] at h12
        simpa [pow_one] using rIn_mono h12 (by omega)
      | succ rem' =>
        have hlt : i.val + 1 < r := by simp [i]; omega
        simp only [hlt, dite_true] at h12
        have hi_eq : (⟨i.val + 1, hlt⟩ : Fin r) = ⟨r - (rem' + 1), by omega⟩ := by
          ext; simp [i]; omega
        rw [hi_eq] at h12
        have hrec := ih (by omega) (by omega) (C.setOpt v none) (2 * a)
        simp only [setOpt_setOpt] at hrec
        have hpow : 2 ^ (rem' + 1) * (2 * a) = 2 ^ (rem' + 2) * a := by ring
        rw [hpow] at hrec
        have htot := rIn_trans h12 hrec
        have hbd : a + 1 + (2 * a + 1) + (3 * (2 ^ (rem' + 1) - 1) * (2 * a) + 2 * (rem' + 1)) ≤
            3 * (2 ^ (rem' + 2) - 1) * a + 2 * (rem' + 2) := by
          have hp : 2 ^ (rem' + 2) = 2 * 2 ^ (rem' + 1) := by ring
          have hge : 1 ≤ 2 ^ (rem' + 1) := Nat.one_le_two_pow
          zify [hge, show 1 ≤ 2 ^ (rem' + 2) from Nat.one_le_two_pow]
          linarith
        exact rIn_mono htot hbd
  have h0 := hgen (r - idx) (by omega) (by omega) v a
  have hlt_sub : r - (r - idx) < r := by omega
  have heq : (⟨r - (r - idx), hlt_sub⟩ : Fin r) = ⟨idx, hidx⟩ :=
    Fin.ext (Nat.sub_sub_self (Nat.le_of_lt hidx))
  rw [heq] at h0
  exact h0
lemma drainBool_run {q next : CtrlΛI C.c C.k C.D} {b : AuxBool}
    (hm : C.ctrlStmt q = C.drainBoolStmt q next b)
    (v : C.σN) (sO sB sU subF subG) (xs : List Bool) :
    rIn C.N
      (C.cfgV q v sO (update sB b xs) sU subF subG)
      (C.cfgV next (C.setOpt v none) sO (update sB b []) sU subF subG)
      (xs.length + 1) := by
  induction xs generalizing v with
  | nil =>
    have hstep : C.N.step (C.cfgV q v sO (update sB b []) sU subF subG) =
        some (C.cfgV next (C.setOpt v none) sO (update sB b []) sU subF subG) := by
      rw [step_ctrl, hm]
      simp [drainBoolStmt, TM2.stepAux, List.head?_nil, List.tail_nil, setOpt, cfgV]; rfl
    exact rIn_step hstep
  | cons a tl ih =>
    have hstep : C.N.step (C.cfgV q v sO (update sB b (a :: tl)) sU subF subG) =
        some (C.cfgV q (C.setOpt v (some (some a))) sO (update sB b tl) sU subF subG) := by
      rw [step_ctrl, hm]
      simp [drainBoolStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
        update_idem]; rfl
    have h1 := rIn_step_trans hstep (ih (C.setOpt v (some (some a))))
    simpa [setOpt_setOpt] using h1
lemma moveBool_run {q next : CtrlΛI C.c C.k C.D} {src dst : AuxBool}
    (hne : src ≠ dst) (hm : C.ctrlStmt q = C.moveBoolStmt q next src dst)
    (v : C.σN) (sO sB sU subF subG) (xs ys : List Bool) :
    rIn C.N
      (C.cfgV q v sO (update (update sB src xs) dst ys) sU subF subG)
      (C.cfgV next (C.setOpt v none) sO
        (update (update sB src []) dst (xs.reverse ++ ys)) sU subF subG)
      (xs.length + 1) := by
  induction xs generalizing v ys with
  | nil =>
    have hstep : C.N.step
        (C.cfgV q v sO (update (update sB src []) dst ys) sU subF subG) =
        some (C.cfgV next (C.setOpt v none) sO
          (update (update sB src []) dst ys) sU subF subG) := by
      rw [step_ctrl, hm]
      have hsrc : update (update sB src []) dst ys src = [] := by
        simp [update, hne]
      simp [moveBoolStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO f sU subF subG)
      funext k
      by_cases hk : k = src
      · subst hk; simp [update, hne]
      · simp [update, hk]
    exact rIn_step hstep
  | cons a tl ih =>
    have hstep : C.N.step
        (C.cfgV q v sO (update (update sB src (a :: tl)) dst ys) sU subF subG) =
        some (C.cfgV q (C.setOpt v (some (some a))) sO
          (update (update sB src tl) dst (a :: ys)) sU subF subG) := by
      rw [step_ctrl, hm]
      have hsrc : update (update sB src (a :: tl)) dst ys src = a :: tl := by
        simp [update, hne]
      cases a <;> (
        simp [moveBoolStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk sO f sU subF subG)
        funext k
        by_cases hk2 : k = dst
        · subst hk2; simp [update, hne.symm]
        · by_cases hk1 : k = src
          · subst hk1; simp [update, hne]
          · simp [update, hk1, hk2])
    have h1 := rIn_step_trans hstep (ih (C.setOpt v (some (some a))) (a :: ys))
    simpa [setOpt_setOpt, List.reverse_cons, List.append_assoc] using h1
/- ## Exit phase: `clearAux` + `revXToBlk` + `revBlkToOut` -/
def auxLenSum (sO : AuxOpt → List (Option Bool)) (sB : AuxBool → List Bool)
    (sU : AuxUnit → List Unit) : ℕ :=
  (Finset.univ : Finset (Fin 27)).sum fun j =>
    (C.mkStk sO sB sU C.empF C.empG (Sum.inl (clearAuxKeyI j))).length
lemma clearAuxOne_run (j : Fin 27) (v : C.σN) (S : ∀ k : C.KN, List (C.GN k)) :
    rIn C.N
      ⟨some (Sum.inl (.clearAux j)), v, S⟩
      ⟨some (Sum.inl (if h : j.val + 1 < 27 then .clearAux ⟨j.val + 1, h⟩ else .revXToBlk)),
        C.setOpt v none,
        @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK S
          (Sum.inl (clearAuxKeyI j)) []⟩
      ((S (Sum.inl (clearAuxKeyI j))).length + 1) := by
  generalize hxs : S (Sum.inl (clearAuxKeyI j)) = xs
  induction xs generalizing v S with
  | nil =>
    have hstep : C.N.step ⟨some (Sum.inl (.clearAux j)), v, S⟩ =
        some ⟨some (Sum.inl (if h : j.val + 1 < 27 then .clearAux ⟨j.val + 1, h⟩ else .revXToBlk)),
          C.setOpt v none,
          @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK S
            (Sum.inl (clearAuxKeyI j)) []⟩ := by
      change some (@TM2.stepAux C.KN C.GN C.ΛN C.σN C.N.decidableEqK
        (C.ctrlStmt (.clearAux j)) v S) = _
      simp only [ctrlStmt, TM2.stepAux, hxs, List.head?_nil, List.tail_nil, Option.map_none,
        setOpt, Option.isSome_none, cond_false]
      split_ifs <;> rfl
    exact rIn_step hstep
  | cons a tl ih =>
    have hstep : C.N.step ⟨some (Sum.inl (.clearAux j)), v, S⟩ =
        some ⟨some (Sum.inl (.clearAux j)), C.setOpt v (some none),
          @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK S
            (Sum.inl (clearAuxKeyI j)) tl⟩ := by
      change some (@TM2.stepAux C.KN C.GN C.ΛN C.σN C.N.decidableEqK
        (C.ctrlStmt (.clearAux j)) v S) = _
      simp only [ctrlStmt, TM2.stepAux, hxs, List.head?_cons, List.tail_cons, Option.map_some,
        setOpt, Option.isSome_some, cond_true]
      rfl
    let S' := @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK S
      (Sum.inl (clearAuxKeyI j)) tl
    have hS' : S' (Sum.inl (clearAuxKeyI j)) = tl := by
      letI : DecidableEq C.KN := C.N.decidableEqK
      exact update_self _ _ _
    have hrec := ih (C.setOpt v (some none)) S' hS'
    have hupd : @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK S'
        (Sum.inl (clearAuxKeyI j)) [] =
        @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK S
          (Sum.inl (clearAuxKeyI j)) [] := by
      letI : DecidableEq C.KN := C.N.decidableEqK
      exact update_idem _ _ _
    rw [hupd, setOpt_setOpt] at hrec
    exact rIn_step_trans hstep hrec
lemma revBlkToOut_run (v : C.σN) (sO sB sU subF subG) (xs ys : List Bool)
    (hO : sO = empO) (hU : sU = empU) (hF : subF = C.empF) (hG : subG = C.empG)
    (hB : ∀ k : AuxBool, k ≠ .blkRev → k ≠ .ioOut → sB k = []) :
    rIn C.N
      (C.cfgV .revBlkToOut v sO (update (update sB .blkRev xs) .ioOut ys)
        sU subF subG)
      (haltList C.N (xs.reverse ++ ys)) (xs.length + 1) := by
  induction xs generalizing v ys with
  | nil =>
    have hstep : C.N.step
        (C.cfgV .revBlkToOut v sO (update (update sB .blkRev []) .ioOut ys)
          sU subF subG) =
        some (haltList C.N ys) := by
      rw [step_ctrl]
      have hsrc : update (update sB .blkRev []) .ioOut ys .blkRev = [] := by
        simp [update]
      simp only [ctrlStmt, TM2.stepAux, mkStk_B, hsrc, List.head?_nil, List.tail_nil,
        Option.map_none, setOpt, Option.isSome_none, cond_false, upd_B]
      subst hO; subst hU; subst hF; subst hG
      change some (⟨none, C.N.initialState, _⟩ : C.N.Cfg) = some ⟨none, C.N.initialState, _⟩
      congr 1; congr 1
      funext k; rcases k with (k | k | k) | k | k
      · simp [haltList, N, kB, mkStk, empO]
      · letI : DecidableEq C.KN := C.N.decidableEqK
        cases k with
        | ioOut =>
          simp only [haltList, N, kB, mkStk, update, ↓reduceDIte]
          rfl
        | blkRev => simp [haltList, N, kB, mkStk, update]
        | yStk => simp [haltList, N, kB, mkStk, update, hB .yStk (by decide) (by decide)]
        | yTmp => simp [haltList, N, kB, mkStk, update, hB .yTmp (by decide) (by decide)]
        | rStk => simp [haltList, N, kB, mkStk, update, hB .rStk (by decide) (by decide)]
        | wStk => simp [haltList, N, kB, mkStk, update, hB .wStk (by decide) (by decide)]
        | wTmp => simp [haltList, N, kB, mkStk, update, hB .wTmp (by decide) (by decide)]
        | rgBuf => simp [haltList, N, kB, mkStk, update, hB .rgBuf (by decide) (by decide)]
        | xCand => simp [haltList, N, kB, mkStk, update, hB .xCand (by decide) (by decide)]
      · simp [haltList, N, kB, mkStk, empU]
      · simp [haltList, N, kB, mkStk, empF]
      · simp [haltList, N, kB, mkStk, empG]
    exact rIn_step hstep
  | cons a tl ih =>
    have hstep : C.N.step
        (C.cfgV .revBlkToOut v sO
          (update (update sB .blkRev (a :: tl)) .ioOut ys) sU subF subG) =
        some (C.cfgV .revBlkToOut (C.setOpt v (some (some a))) sO
          (update (update sB .blkRev tl) .ioOut (a :: ys)) sU subF subG) := by
      rw [step_ctrl]
      have hsrc : update (update sB .blkRev (a :: tl)) .ioOut ys .blkRev =
          a :: tl := by simp [update]
      cases a <;> (
        simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk sO f sU subF subG)
        funext k; cases k <;> simp [update])
    have h1 := rIn_step_trans hstep (ih (C.setOpt v (some (some a))) (a :: ys))
    simpa [List.reverse_cons, List.append_assoc] using h1
lemma clearAux_from_run (start : ℕ) (hstart : start ≤ 1) (v : C.σN)
    (sO sB sU) (hOut : sB .ioOut = []) :
    rIn C.N
      (C.cfgV (if h : start < 27 then .clearAux ⟨start, h⟩ else .revXToBlk)
        v sO sB sU C.empF C.empG)
      (haltList C.N (if start = 0 then [] else sB .xCand))
      (C.auxLenSum sO sB sU + 2 * (sB .xCand).length + 30) := by
  have hloop : ∀ (rem : ℕ) (hrem : rem ≤ 27) (v : C.σN) (S : ∀ k : C.KN, List (C.GN k)),
      (∀ i : Fin 27, 1 ≤ i.val → i.val < 27 - rem → S (Sum.inl (clearAuxKeyI i)) = []) →
      S (C.kB .ioOut) = [] →
      (∀ k, S (C.kF k) = []) → (∀ k, S (C.kG k) = []) →
      rIn C.N
        ⟨some (Sum.inl (if h : 27 - rem < 27 then .clearAux ⟨27 - rem, h⟩ else .revXToBlk)), v, S⟩
        (haltList C.N (if 27 - rem = 0 then [] else S (C.kB .xCand)))
        (((Finset.univ : Finset (Fin 27)).filter fun i => 27 - rem ≤ i.val).sum
          (fun i => (S (Sum.inl (clearAuxKeyI i))).length + 1) +
          2 * (S (C.kB .xCand)).length + 2) := by
    intro rem
    induction rem with
    | zero =>
      intro _ v S hcleared hio hF hG
      simp only [Nat.sub_zero, lt_self_iff_false, dite_false, OfNat.ofNat_ne_zero, ite_false]
      have hS_eq : S = C.mkStk empO
          (update (update (update empB .xCand (S (C.kB .xCand))) .blkRev []) .ioOut [])
          empU C.empF C.empG := by
        funext k; rcases k with (k | k | k) | k | k
        · cases k with
          | ioIn => exact hcleared ⟨1, by omega⟩ (by simp) (by simp)
          | mgInRev => exact hcleared ⟨2, by omega⟩ (by simp) (by simp)
        · cases k with
          | ioOut => simpa [mkStk, update] using hio
          | xCand => simp [mkStk, update]
          | yStk => exact hcleared ⟨3, by omega⟩ (by simp) (by simp)
          | yTmp => exact hcleared ⟨4, by omega⟩ (by simp) (by simp)
          | rStk => exact hcleared ⟨5, by omega⟩ (by simp) (by simp)
          | wStk => exact hcleared ⟨6, by omega⟩ (by simp) (by simp)
          | wTmp => exact hcleared ⟨7, by omega⟩ (by simp) (by simp)
          | rgBuf => exact hcleared ⟨8, by omega⟩ (by simp) (by simp)
          | blkRev => exact hcleared ⟨9, by omega⟩ (by simp) (by simp)
        · cases k with
          | lStk => exact hcleared ⟨10, by omega⟩ (by simp) (by simp)
          | lCur => exact hcleared ⟨11, by omega⟩ (by simp) (by simp)
          | mStk => exact hcleared ⟨12, by omega⟩ (by simp) (by simp)
          | nLoStk => exact hcleared ⟨13, by omega⟩ (by simp) (by simp)
          | nHiStk => exact hcleared ⟨14, by omega⟩ (by simp) (by simp)
          | tStk => exact hcleared ⟨15, by omega⟩ (by simp) (by simp)
          | cMaxStk => exact hcleared ⟨16, by omega⟩ (by simp) (by simp)
          | nCurStk => exact hcleared ⟨17, by omega⟩ (by simp) (by simp)
          | nRemStk => exact hcleared ⟨18, by omega⟩ (by simp) (by simp)
          | cStk => exact hcleared ⟨19, by omega⟩ (by simp) (by simp)
          | jCurStk => exact hcleared ⟨20, by omega⟩ (by simp) (by simp)
          | jRemStk => exact hcleared ⟨21, by omega⟩ (by simp) (by simp)
          | iCnt => exact hcleared ⟨22, by omega⟩ (by simp) (by simp)
          | pArg => exact hcleared ⟨23, by omega⟩ (by simp) (by simp)
          | pAcc => exact hcleared ⟨24, by omega⟩ (by simp) (by simp)
          | uTmp => exact hcleared ⟨25, by omega⟩ (by simp) (by simp)
          | uTmp2 => exact hcleared ⟨26, by omega⟩ (by simp) (by simp)
        · exact hF k
        · exact hG k
      have h1 := C.moveBool_run (q := .revXToBlk) (next := .revBlkToOut) (src := .xCand)
        (dst := .blkRev) (by decide) rfl v empO (update empB .ioOut [])
        empU C.empF C.empG (S (C.kB .xCand)) []
      simp only [List.append_nil] at h1
      have h1_lhs : update (update (update empB .ioOut []) .xCand (S (C.kB .xCand))) .blkRev [] =
          update (update (update empB .xCand (S (C.kB .xCand))) .blkRev []) .ioOut [] := by
        funext b; cases b <;> simp [update]
      rw [h1_lhs] at h1
      have h1_cfg : C.cfgV .revXToBlk v empO
          (update (update (update empB .xCand (S (C.kB .xCand))) .blkRev []) .ioOut [])
          empU C.empF C.empG = ⟨some (Sum.inl .revXToBlk), v, S⟩ := by
        unfold cfgV; rw [← hS_eq]
      rw [h1_cfg] at h1
      have h2 := C.revBlkToOut_run (C.setOpt v none) empO
        (update empB .xCand []) empU C.empF C.empG
        (S (C.kB .xCand)).reverse [] rfl rfl rfl rfl (by intro b hb1 hb2; cases b <;> simp [update, empB])
      simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
      have h2_lhs : update (update (update empB .xCand []) .blkRev (S (C.kB .xCand)).reverse) .ioOut [] =
          update (update (update empB .ioOut []) .xCand []) .blkRev (S (C.kB .xCand)).reverse := by
        funext b; cases b <;> simp [update]
      rw [h2_lhs] at h2
      exact rIn_mono (rIn_trans h1 h2) (by omega)
    | succ rem ih =>
      intro hrem v S hcleared hio hF hG
      have hlt : 27 - (rem + 1) < 27 := by omega
      simp only [hlt, dite_true]
      set j : Fin 27 := ⟨27 - (rem + 1), hlt⟩
      have h1 := C.clearAuxOne_run j v S
      let S' := @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK S
        (Sum.inl (clearAuxKeyI j)) []
      have hnext_eq : ((if h : j.val + 1 < 27 then CtrlΛI.clearAux ⟨j.val + 1, h⟩ else .revXToBlk) : CtrlΛI C.c C.k C.D) =
          (if h : 27 - rem < 27 then .clearAux ⟨27 - rem, h⟩ else .revXToBlk) := by
        by_cases h : j.val + 1 < 27
        · have h' : 27 - rem < 27 := by simp [j] at h; omega
          simp only [h, h', dite_true]
          congr 1; ext; simp [j]; omega
        · have h' : ¬ (27 - rem < 27) := by simp [j] at h; omega
          simp only [h, h', dite_false]
      rw [hnext_eq] at h1
      have hcleared' : ∀ i : Fin 27, 1 ≤ i.val → i.val < 27 - rem → S' (Sum.inl (clearAuxKeyI i)) = [] := by
        intro i hi1 hi
        dsimp only [S']
        by_cases hij : i = j
        · subst hij
          simp only [update, ↓reduceDIte]
        · have hne : (Sum.inl (clearAuxKeyI i) : C.KN) ≠ Sum.inl (clearAuxKeyI j) := by
            intro he; exact hij (clearAuxKeyI_inj (Sum.inl.inj he))
          simp only [update, hne, ↓reduceDIte]
          apply hcleared i hi1
          have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp [j] at hne_val ⊢; omega
      have hio' : S' (C.kB .ioOut) = [] := by
        dsimp only [S']
        have hne : (C.kB .ioOut : C.KN) ≠ Sum.inl (clearAuxKeyI j) := by
          intro he; exact clearAuxKeyI_ne_ioOut j (Sum.inl.inj he).symm
        simp only [update, hne, ↓reduceDIte]; exact hio
      have hF' : ∀ k, S' (C.kF k) = [] := by
        intro k; dsimp only [S']
        have hne : (C.kF k : C.KN) ≠ Sum.inl (clearAuxKeyI j) := by intro h; cases h
        simp only [update, hne, ↓reduceDIte]; exact hF k
      have hG' : ∀ k, S' (C.kG k) = [] := by
        intro k; dsimp only [S']
        have hne : (C.kG k : C.KN) ≠ Sum.inl (clearAuxKeyI j) := by intro h; cases h
        simp only [update, hne, ↓reduceDIte]; exact hG k
      have hrec := ih (by omega) (C.setOpt v none) S' hcleared' hio' hF' hG'
      have hres_eq : (if 27 - rem = 0 then ([] : List Bool) else S' (C.kB .xCand)) =
          (if 27 - (rem + 1) = 0 then [] else S (C.kB .xCand)) := by
        have hpos : 27 - rem ≠ 0 := by omega
        simp only [hpos, ite_false]
        by_cases hz : 27 - (rem + 1) = 0
        · simp only [hz, ite_true]
          have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by simp [j]; omega)
          dsimp only [S']
          rw [hj0]
          change @update C.KN (fun i => List (C.GN i)) C.N.decidableEqK S
            (C.kB .xCand) [] (C.kB .xCand) = []
          simp only [update, ↓reduceDIte]
        · simp only [hz, ite_false]
          have hjpos : j.val ≠ 0 := by simp [j]; omega
          have hne : (C.kB .xCand : C.KN) ≠ Sum.inl (clearAuxKeyI j) := by
            intro he; exact clearAuxKeyI_ne_xCand j hjpos (Sum.inl.inj he).symm
          dsimp only [S']
          simp only [update, hne, ↓reduceDIte]
      have hhalt : haltList C.N (if 27 - rem = 0 then [] else S' (C.kB .xCand)) =
          haltList C.N (if 27 - (rem + 1) = 0 then [] else S (C.kB .xCand)) :=
        congrArg (haltList C.N) hres_eq
      rw [hhalt] at hrec
      have hx_le : (S' (C.kB .xCand)).length ≤ (S (C.kB .xCand)).length := by
        dsimp only [S']
        by_cases hj0 : j.val = 0
        · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj']
          change (@update C.KN (fun i => List (C.GN i)) C.N.decidableEqK S
            (C.kB .xCand) [] (C.kB .xCand)).length ≤ _
          simp only [update, ↓reduceDIte, List.length_nil, Nat.zero_le]
        · have hne : (C.kB .xCand : C.KN) ≠ Sum.inl (clearAuxKeyI j) := by
            intro he; exact clearAuxKeyI_ne_xCand j hj0 (Sum.inl.inj he).symm
          simp only [update, hne, ↓reduceDIte, le_refl]
      have hsum_eq :
          ((Finset.univ : Finset (Fin 27)).filter fun i => 27 - (rem + 1) ≤ i.val).sum
            (fun i => (S (Sum.inl (clearAuxKeyI i))).length + 1) =
          (S (Sum.inl (clearAuxKeyI j))).length + 1 +
            ((Finset.univ : Finset (Fin 27)).filter fun i => 27 - rem ≤ i.val).sum
              (fun i => (S' (Sum.inl (clearAuxKeyI i))).length + 1) := by
        have hfilt : ((Finset.univ : Finset (Fin 27)).filter fun i => 27 - (rem + 1) ≤ i.val) =
            insert j ((Finset.univ : Finset (Fin 27)).filter fun i => 27 - rem ≤ i.val) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; by_cases hij : i = j
            · left; exact hij
            · right; have : i.val ≠ j.val := fun he => hij (Fin.ext he); simp [j] at this ⊢; omega
          · rintro (rfl | h)
            · simp [j]
            · simp [j]; omega
        have hj_not : j ∉ ((Finset.univ : Finset (Fin 27)).filter fun i => 27 - rem ≤ i.val) := by
          simp [j]; omega
        rw [hfilt, Finset.sum_insert hj_not]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hij : i ≠ j := fun h => by subst h; simp [j] at hi; omega
        have hne : (Sum.inl (clearAuxKeyI i) : C.KN) ≠ Sum.inl (clearAuxKeyI j) := by
          intro he; exact hij (clearAuxKeyI_inj (Sum.inl.inj he))
        dsimp only [S']
        simp only [update, hne, ↓reduceDIte]
      exact rIn_mono (rIn_trans h1 hrec) (by omega)
  have h0 := hloop (27 - start) (by omega) v (C.mkStk sO sB sU C.empF C.empG)
    (by intro i hi1 hi2; omega) (by simpa [mkStk_B] using hOut)
    (fun _ => rfl) (fun _ => rfl)
  have hsub : 27 - (27 - start) = start := by omega
  rw [hsub] at h0
  have hsum_le : ((Finset.univ : Finset (Fin 27)).filter fun i => start ≤ i.val).sum
      (fun i => (C.mkStk sO sB sU C.empF C.empG (Sum.inl (clearAuxKeyI i))).length + 1) ≤
      C.auxLenSum sO sB sU + 27 := by
    calc ((Finset.univ : Finset (Fin 27)).filter fun i => start ≤ i.val).sum
          (fun i => (C.mkStk sO sB sU C.empF C.empG (Sum.inl (clearAuxKeyI i))).length + 1)
        ≤ (Finset.univ : Finset (Fin 27)).sum
          (fun i => (C.mkStk sO sB sU C.empF C.empG (Sum.inl (clearAuxKeyI i))).length + 1) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = C.auxLenSum sO sB sU + 27 := by
          rw [Finset.sum_add_distrib]; simp [auxLenSum]
  exact rIn_mono h0 (by simp only [mkStk_B]; omega)
/- ## Phase 2: Horner polynomial evaluation `polyEval_run` -/
lemma polyEval_run (mfRet : Fin 3) (pr : Bool) (sf : C.Mf.tm.σ) (sg : C.Mg.tm.σ)
    (sO sB sU subF subG) (n : ℕ)
    (hArg : sU .pArg = List.replicate n ())
    (hAcc : sU .pAcc = []) (hT1 : sU .uTmp = []) (hT2 : sU .uTmp2 = []) :
    rIn C.N
      (C.cfgV (.polyAdd ⟨0, Nat.zero_lt_succ _⟩) (none, mfRet, pr, sf, sg) sO sB sU subF subG)
      (C.cfgV .polyDone (none, mfRet, pr, sf, sg) sO sB
        (update sU .pAcc (List.replicate (C.coins_g.eval n) ())) subF subG)
      ((C.D + 1) * (C.coins_g.eval (n + 1) * (3 * n + 4) + 5)) := by
  set v0 : C.σN := (none, mfRet, pr, sf, sg) with hv0
  have hv0_opt : C.setOpt v0 none = v0 := rfl
  have hmul_step : ∀ (i : Fin (C.D + 1)) (v : C.σN) (sU : AuxUnit → List Unit) (a b : ℕ),
      sU .pArg = List.replicate n () → sU .pAcc = List.replicate a () →
      sU .uTmp = List.replicate b () → sU .uTmp2 = [] →
      rIn C.N
        (C.cfgV (.polyMulOuter i) v sO sB sU subF subG)
        (C.cfgV (if h : i.val + 1 < C.D + 1 then .polyAdd ⟨i.val + 1, h⟩ else .polyDone)
          (C.setOpt v none) sO sB
          (update (update sU .pAcc (List.replicate (a * n + b) ())) .uTmp [])
          subF subG)
        (a * (2 * n + 3) + (a * n + b) + 2) := by
    intro i v sU a
    induction a generalizing v sU with
    | zero =>
      intro b hArg' hAcc' hT1' hT2'
      have hstep : C.N.step (C.cfgV (.polyMulOuter i) v sO sB sU subF subG) =
          some (C.cfgV (.polyMulMove i) (C.setOpt v none) sO sB sU subF subG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, hAcc', List.head?_nil, List.tail_nil, setOpt, cfgV]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk sO sB f subF subG)
        funext k; by_cases hk : k = .pAcc
        · subst hk; simp [update, hAcc']
        · simp [update, hk]
      have hmov := C.moveUnit_run (q := .polyMulMove i)
        (next := if h : i.val + 1 < C.D + 1 then .polyAdd ⟨i.val + 1, h⟩ else .polyDone)
        (src := .uTmp) (dst := .pAcc) (by decide) rfl
        (C.setOpt v none) sO sB sU subF subG (List.replicate b ()) []
      simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hmov
      have hsu_eq : update (update sU .uTmp (List.replicate b ())) .pAcc [] = sU := by
        funext k; cases k <;> simp [update, hT1', hAcc']
      rw [hsu_eq] at hmov
      have hsu_end : update (update sU .uTmp []) .pAcc (List.replicate b ()) =
          update (update sU .pAcc (List.replicate (0 * n + b) ())) .uTmp [] := by
        simp only [zero_mul, zero_add]
        funext k; cases k <;> simp [update]
      rw [hsu_end] at hmov
      exact rIn_mono (rIn_step_trans hstep hmov) (by omega)
    | succ a ih =>
      intro b hArg' hAcc' hT1' hT2'
      have hstep : C.N.step (C.cfgV (.polyMulOuter i) v sO sB sU subF subG) =
          some (C.cfgV (.polyMulCopy i) (C.setOpt v (some none)) sO sB
            (update sU .pAcc (List.replicate a ())) subF subG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, hAcc', List.replicate_succ, List.head?_cons, List.tail_cons,
          setOpt, cfgV]
        rfl
      let sU1 := update sU .pAcc (List.replicate a ())
      have hcp := C.copyUnit_run (q := .polyMulCopy i) (next := .polyMulRest i)
        (src := .pArg) (dst := .uTmp) (tmp := .uTmp2) (by decide) (by decide) (by decide) rfl
        (C.setOpt v (some none)) sO sB sU1 subF subG
        (List.replicate n ()) (List.replicate b ()) []
      simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hcp
      have hsU1_eq : update (update (update sU1 .pArg (List.replicate n ()))
          .uTmp (List.replicate b ())) .uTmp2 [] = sU1 := by
        funext k; cases k <;> simp [sU1, update, hArg', hT1', hT2']
      rw [hsU1_eq] at hcp
      have hrep_nb : List.replicate n () ++ List.replicate b () = List.replicate (n + b) () := by
        rw [← List.replicate_add]
      rw [hrep_nb] at hcp
      let sU2 := update (update (update sU1 .pArg [])
        .uTmp (List.replicate (n + b) ())) .uTmp2 (List.replicate n ())
      have hrst := C.moveUnit_run (q := .polyMulRest i) (next := .polyMulOuter i)
        (src := .uTmp2) (dst := .pArg) (by decide) rfl
        (C.setOpt v none) sO sB sU2 subF subG (List.replicate n ()) []
      simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hrst
      have hsU2_eq : update (update sU2 .uTmp2 (List.replicate n ())) .pArg [] = sU2 := by
        funext k; cases k <;> simp [sU2, update]
      rw [hsU2_eq] at hrst
      let sU3 := update (update sU2 .uTmp2 []) .pArg (List.replicate n ())
      have hrec := ih (C.setOpt v none) sU3 (n + b)
        (by simp [sU3, update]) (by simp [sU3, sU2, sU1, update])
        (by simp [sU3, sU2, update]) (by simp [sU3, update])
      simp only [setOpt_setOpt] at hrec
      have hfin_eq : update (update sU3 .pAcc (List.replicate (a * n + (n + b)) ())) .uTmp [] =
          update (update sU .pAcc (List.replicate ((a + 1) * n + b) ())) .uTmp [] := by
        have har : a * n + (n + b) = (a + 1) * n + b := by ring
        rw [har]
        funext k; cases k <;> simp [sU3, sU2, sU1, update, hArg', hT2']
      rw [hfin_eq] at hrec
      have htot := rIn_step_trans hstep (rIn_trans hcp (rIn_trans hrst hrec))
      have hbd : (n + 1) + ((n + 1) + (a * (2 * n + 3) + (a * n + (n + b)) + 2)) + 1 ≤
          (a + 1) * (2 * n + 3) + ((a + 1) * n + b) + 2 := by nlinarith
      exact rIn_mono htot hbd
  have hpushN : ∀ (cnt : ℕ) (next : TM2.Stmt C.GN C.ΛN C.σN) (v' : C.σN) (sU' : AuxUnit → List Unit),
      @TM2.stepAux C.KN C.GN C.ΛN C.σN C.N.decidableEqK (C.pushUnitsN cnt .pAcc next)
        v' (C.mkStk sO sB sU' subF subG) =
      @TM2.stepAux C.KN C.GN C.ΛN C.σN C.N.decidableEqK next v'
        (C.mkStk sO sB (update sU' .pAcc (List.replicate cnt () ++ sU' .pAcc)) subF subG) := by
    intro cnt next v'
    induction cnt with
    | zero =>
      intro sU'
      simp [pushUnitsN, update_eq_self]
    | succ cnt ihc =>
      intro sU'
      change @TM2.stepAux C.KN C.GN C.ΛN C.σN C.N.decidableEqK
        (TM2.Stmt.push (C.kU .pAcc) (fun _ => ()) (C.pushUnitsN cnt .pAcc next)) v'
        (C.mkStk sO sB sU' subF subG) = _
      simp only [TM2.stepAux, upd_U, mkStk_U]
      rw [ihc]
      congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k; by_cases hk : k = .pAcc
      · subst hk; simp [update, List.replicate_succ']
      · simp [update, hk]
  let horner : ℕ → ℕ := fun m =>
    Nat.rec 0 (fun j acc => acc * n + C.coins_g.coeff (C.D - j)) m
  have hhorner_sum : ∀ m ≤ C.D + 1, horner m =
      (Finset.range m).sum fun j => C.coins_g.coeff (C.D - j) * n ^ (m - 1 - j) := by
    intro m; induction m with
    | zero => intro _; simp [horner]
    | succ m ihm =>
      intro hm
      change horner m * n + C.coins_g.coeff (C.D - m) = _
      rw [ihm (by omega), Finset.sum_range_succ, Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_range] at hj
        have he : m - 1 - j + 1 = m + 1 - 1 - j := by omega
        rw [mul_assoc, ← pow_succ, he]
      · simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  have hhorner_eval : horner (C.D + 1) = C.coins_g.eval n := by
    rw [hhorner_sum (C.D + 1) (le_refl _),
      Polynomial.eval_eq_sum_range' (n := C.D + 1) (Nat.lt_succ_self _)]
    simpa only [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun k => C.coins_g.coeff k * n ^ k) (C.D + 1)
  have hhorner_le : ∀ m ≤ C.D + 1, horner m ≤ C.coins_g.eval (n + 1) := by
    intro m hm
    rw [hhorner_sum m hm, Polynomial.eval_eq_sum_range' (n := C.D + 1) (Nat.lt_succ_self _)]
    calc (Finset.range m).sum (fun j => C.coins_g.coeff (C.D - j) * n ^ (m - 1 - j))
        ≤ (Finset.range m).sum (fun j => C.coins_g.coeff (C.D - j) * (n + 1) ^ (C.D - j)) := by
          apply Finset.sum_le_sum; intro j hj
          simp only [Finset.mem_range] at hj
          apply Nat.mul_le_mul_left
          calc n ^ (m - 1 - j) ≤ (n + 1) ^ (m - 1 - j) := Nat.pow_le_pow_left (by omega) _
            _ ≤ (n + 1) ^ (C.D - j) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (Finset.range (C.D + 1)).sum (fun j => C.coins_g.coeff (C.D - j) * (n + 1) ^ (C.D - j)) := by
          apply Finset.sum_le_sum_of_subset
          intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      _ = (Finset.range (C.D + 1)).sum (fun k => C.coins_g.coeff k * (n + 1) ^ k) := by
          simpa only [Nat.add_sub_cancel] using
            Finset.sum_range_reflect (fun k => C.coins_g.coeff k * (n + 1) ^ k) (C.D + 1)
  have hloop : ∀ (rem : ℕ) (hrem : rem ≤ C.D + 1) (hpos : 0 < rem),
      rIn C.N
        (C.cfgV (.polyAdd ⟨C.D + 1 - rem, by omega⟩) v0 sO sB
          (update sU .pAcc (List.replicate (horner (C.D + 1 - rem) * n) ())) subF subG)
        (C.cfgV .polyDone v0 sO sB
          (update sU .pAcc (List.replicate (horner (C.D + 1)) ())) subF subG)
        (rem * (C.coins_g.eval (n + 1) * (3 * n + 4) + 5)) := by
    intro rem
    induction rem with
    | zero => intro _ hpos; omega
    | succ rem ih =>
      intro hrem _
      set i : Fin (C.D + 1) := ⟨C.D + 1 - (rem + 1), by omega⟩
      let accIn := horner i.val * n
      let accAfter := horner (i.val + 1)
      have hacc_eq : C.coins_g.coeff (C.D - i.val) + accIn = accAfter := by
        change C.coins_g.coeff (C.D - i.val) + horner i.val * n =
          horner i.val * n + C.coins_g.coeff (C.D - i.val)
        omega
      let sU_in := update sU .pAcc (List.replicate accIn ())
      let sU_after := update sU .pAcc (List.replicate accAfter ())
      have hstep1 : C.N.step (C.cfgV (.polyAdd i) v0 sO sB sU_in subF subG) =
          some (C.cfgV (if _ : i.val < C.D then .polyMulOuter i else .polyDone) v0 sO sB
            sU_after subF subG) := by
        rw [step_ctrl]
        change some (@TM2.stepAux C.KN C.GN C.ΛN C.σN C.N.decidableEqK
          (C.pushUnitsN (C.coins_g.coeff (C.D - i.val)) .pAcc _) v0 _) = _
        rw [hpushN]
        have hupd_eq : update sU_in .pAcc
            (List.replicate (C.coins_g.coeff (C.D - i.val)) () ++ sU_in .pAcc) = sU_after := by
          funext k; by_cases hk : k = .pAcc
          · subst hk
            simp only [sU_in, sU_after, update_self, ← List.replicate_add, hacc_eq]
          · simp [sU_in, sU_after, update, hk]
        rw [hupd_eq]
        split_ifs <;> rfl
      cases rem with
      | zero =>
        have hi_eq : i.val = C.D := by simp [i]
        have hnot : ¬ (i.val < C.D) := by omega
        simp only [hnot, dite_false] at hstep1
        have hsU_fin : sU_after = update sU .pAcc (List.replicate (horner (C.D + 1)) ()) := by
          simp [sU_after, accAfter, hi_eq]
        rw [hsU_fin] at hstep1
        exact rIn_mono (rIn_step hstep1) (by omega)
      | succ rem' =>
        have hlt : i.val < C.D := by simp [i]; omega
        simp only [hlt, dite_true] at hstep1
        have hmul := hmul_step i v0 sU_after accAfter 0
          (by simp [sU_after, update, hArg])
          (by simp [sU_after, update])
          (by simp [sU_after, update, hT1])
          (by simp [sU_after, update, hT2])
        have hlt2 : i.val + 1 < C.D + 1 := by omega
        simp only [hlt2, dite_true, add_zero, hv0_opt] at hmul
        have hsU_mul : update (update sU_after .pAcc
            (List.replicate (accAfter * n) ())) .uTmp [] =
            update sU .pAcc (List.replicate (horner (C.D + 1 - (rem' + 1)) * n) ()) := by
          have hi1 : i.val + 1 = C.D + 1 - (rem' + 1) := by simp [i]; omega
          rw [← hi1]
          funext k; cases k <;> simp [sU_after, update, hT1, accAfter]
        rw [hsU_mul] at hmul
        have hi_fin : (⟨i.val + 1, hlt2⟩ : Fin (C.D + 1)) = ⟨C.D + 1 - (rem' + 1), by omega⟩ :=
          Fin.ext (by simp [i]; omega)
        rw [hi_fin] at hmul
        have hrec := ih (by omega) (by omega)
        have hacc_le : accAfter ≤ C.coins_g.eval (n + 1) := hhorner_le (i.val + 1) (by omega)
        have htot := rIn_step_trans hstep1 (rIn_trans hmul hrec)
        have hbd : (accAfter * (2 * n + 3) + accAfter * n + 2) +
            (rem' + 1) * (C.coins_g.eval (n + 1) * (3 * n + 4) + 5) + 1 ≤
            (rem' + 2) * (C.coins_g.eval (n + 1) * (3 * n + 4) + 5) := by
          have h1 : accAfter * (2 * n + 3) + accAfter * n + 3 ≤
              C.coins_g.eval (n + 1) * (3 * n + 4) + 5 := by nlinarith
          nlinarith
        exact rIn_mono htot hbd
  have h0 := hloop (C.D + 1) (le_refl _) (Nat.zero_lt_succ _)
  have hsub : C.D + 1 - (C.D + 1) = 0 := Nat.sub_self _
  have hfin_eq : (⟨C.D + 1 - (C.D + 1), by omega⟩ : Fin (C.D + 1)) = ⟨0, Nat.zero_lt_succ _⟩ :=
    Fin.ext hsub
  rw [hfin_eq, hsub, hhorner_eval] at h0
  have hhorner0 : horner 0 * n = 0 := by simp [horner]
  rw [hhorner0] at h0
  have hsU0 : update sU .pAcc (List.replicate 0 ()) = sU := by
    funext k; by_cases hk : k = .pAcc
    · subst hk; simp [update, hAcc]
    · simp [update, hk]
  rw [hsU0] at h0
  exact h0
/- ## Phase 0: Parse `enc (ℓ, y, r_f)` -/
lemma parse_run (ℓ : ℕ) (y r_f : List Bool) :
    rIn C.N
      (initList C.N (enc (ℓ, y, r_f)))
      (C.cfgV .initParams C.N.initialState empO
        (update (update empB .yStk y) .rStk r_f)
        (update (update empU .lStk (List.replicate ℓ ())) .lCur (List.replicate ℓ ()))
        C.empF C.empG)
      (ℓ + 2 * y.length + 2 * r_f.length + 10) := by
  have hparseL : ∀ (n a : ℕ) (tail : List (Option Bool)) (v : C.σN),
      rIn C.N
        (C.cfgV .parseL v (update empO .ioIn (List.replicate n (some true) ++ [none] ++ tail))
          empB
          (update (update empU .lStk (List.replicate a ())) .lCur (List.replicate a ()))
          C.empF C.empG)
        (C.cfgV .parseY (C.setOpt v (some none)) (update empO .ioIn tail) empB
          (update (update empU .lStk (List.replicate (n + a) ()))
            .lCur (List.replicate (n + a) ()))
          C.empF C.empG)
        (n + 1) := by
    intro n; induction n with
    | zero =>
      intro a tail v
      have hstep : C.N.step
          (C.cfgV .parseL v (update empO .ioIn (none :: tail)) empB
            (update (update empU .lStk (List.replicate a ())) .lCur (List.replicate a ()))
            C.empF C.empG) =
          some (C.cfgV .parseY (C.setOpt v (some none)) (update empO .ioIn tail) empB
            (update (update empU .lStk (List.replicate a ())) .lCur (List.replicate a ()))
            C.empF C.empG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
          update_idem]; rfl
      simpa using rIn_step hstep
    | succ n ih =>
      intro a tail v
      have hstep : C.N.step
          (C.cfgV .parseL v
            (update empO .ioIn (some true :: (List.replicate n (some true) ++ [none] ++ tail)))
            empB
            (update (update empU .lStk (List.replicate a ())) .lCur (List.replicate a ()))
            C.empF C.empG) =
          some (C.cfgV .parseL (C.setOpt v (some (some true)))
            (update empO .ioIn (List.replicate n (some true) ++ [none] ++ tail))
            empB
            (update (update empU .lStk (List.replicate (a + 1) ()))
              .lCur (List.replicate (a + 1) ()))
            C.empF C.empG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
          List.replicate_succ]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk _ empB f C.empF C.empG)
        funext k; cases k <;> simp [update]
      have hrec := ih (a + 1) tail (C.setOpt v (some (some true)))
      simp only [setOpt_setOpt] at hrec
      have har : n + (a + 1) = n + 1 + a := by omega
      rw [har] at hrec
      simpa [List.replicate_succ, List.cons_append] using rIn_step_trans hstep hrec
  have hparseY : ∀ (ys acc : List Bool) (tail : List (Option Bool)) (v : C.σN) (sU : AuxUnit → List Unit),
      rIn C.N
        (C.cfgV .parseY v (update empO .ioIn (ys.map some ++ [none] ++ tail))
          (update empB .yTmp acc) sU C.empF C.empG)
        (C.cfgV .revY (C.setOpt v (some none)) (update empO .ioIn tail)
          (update empB .yTmp (ys.reverse ++ acc)) sU C.empF C.empG)
        (ys.length + 1) := by
    intro ys; induction ys with
    | nil =>
      intro acc tail v sU
      have hstep : C.N.step
          (C.cfgV .parseY v (update empO .ioIn (none :: tail))
            (update empB .yTmp acc) sU C.empF C.empG) =
          some (C.cfgV .revY (C.setOpt v (some none)) (update empO .ioIn tail)
            (update empB .yTmp acc) sU C.empF C.empG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
          update_idem]; rfl
      simpa using rIn_step hstep
    | cons b tl ih =>
      intro acc tail v sU
      have hstep : C.N.step
          (C.cfgV .parseY v (update empO .ioIn (some b :: (tl.map some ++ [none] ++ tail)))
            (update empB .yTmp acc) sU C.empF C.empG) =
          some (C.cfgV .parseY (C.setOpt v (some (some b)))
            (update empO .ioIn (tl.map some ++ [none] ++ tail))
            (update empB .yTmp (b :: acc)) sU C.empF C.empG) := by
        rw [step_ctrl]
        cases b <;> (simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
          update_idem]; rfl)
      have hrec := ih (b :: acc) tail (C.setOpt v (some (some b))) sU
      simp only [setOpt_setOpt] at hrec
      have htot := rIn_step_trans hstep hrec
      simpa [List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc] using htot
  have hparseR : ∀ (rs acc : List Bool) (v : C.σN) (sB : AuxBool → List Bool) (sU : AuxUnit → List Unit),
      rIn C.N
        (C.cfgV .parseR v (update empO .ioIn (rs.map some))
          (update sB .wTmp acc) sU C.empF C.empG)
        (C.cfgV .revR (C.setOpt v none) empO
          (update sB .wTmp (rs.reverse ++ acc)) sU C.empF C.empG)
        (rs.length + 1) := by
    intro rs; induction rs with
    | nil =>
      intro acc v sB sU
      have hstep : C.N.step
          (C.cfgV .parseR v (update empO .ioIn [])
            (update sB .wTmp acc) sU C.empF C.empG) =
          some (C.cfgV .revR (C.setOpt v none) empO
            (update sB .wTmp acc) sU C.empF C.empG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, List.head?_nil, List.tail_nil, setOpt, cfgV]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk f _ sU C.empF C.empG)
        funext k; cases k <;> simp [update, empO]
      simpa using rIn_step hstep
    | cons b tl ih =>
      intro acc v sB sU
      have hstep : C.N.step
          (C.cfgV .parseR v (update empO .ioIn (some b :: tl.map some))
            (update sB .wTmp acc) sU C.empF C.empG) =
          some (C.cfgV .parseR (C.setOpt v (some (some b)))
            (update empO .ioIn (tl.map some))
            (update sB .wTmp (b :: acc)) sU C.empF C.empG) := by
        rw [step_ctrl]
        cases b <;> (simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
          update_idem]; rfl)
      have hrec := ih (b :: acc) (C.setOpt v (some (some b))) sB sU
      simp only [setOpt_setOpt] at hrec
      have htot := rIn_step_trans hstep hrec
      simpa [List.map_cons, List.reverse_cons, List.append_assoc] using htot
  let sU0 := update (update empU .lStk (List.replicate ℓ ())) .lCur (List.replicate ℓ ())
  have hinit : initList C.N (enc (ℓ, y, r_f)) =
      C.cfgV .parseL C.N.initialState
        (update empO .ioIn (List.replicate ℓ (some true) ++ [none] ++ (y.map some ++ [none] ++ r_f.map some)))
        empB (update (update empU .lStk (List.replicate 0 ())) .lCur (List.replicate 0 ()))
        C.empF C.empG := by
    unfold initList cfgV enc
    congr 1
    funext k; rcases k with (k | k | k) | k | k
    · letI : DecidableEq C.KN := C.N.decidableEqK
      cases k with
      | ioIn => simp [N, kO, mkStk, update, List.append_assoc]; rfl
      | mgInRev => simp [N, kO, mkStk, update, empO]
    · cases k <;> simp [N, kO, kB, mkStk, empB]
    · cases k <;> simp [N, kO, kU, mkStk, update, empU]
    · simp [N, kO, kF, mkStk, empF]
    · simp [N, kO, kG, mkStk, empG]
  rw [hinit]
  have h1 := hparseL ℓ 0 (y.map some ++ [none] ++ r_f.map some) C.N.initialState
  simp only [add_zero] at h1
  have h2 := hparseY y [] (r_f.map some) (C.setOpt C.N.initialState (some none)) sU0
  simp only [List.append_nil, setOpt_setOpt] at h2
  have hb0 : update empB .yTmp [] = empB := by
    funext k; cases k <;> simp [update, empB]
  rw [hb0] at h2
  have h3 := C.moveBool_run (q := .revY) (next := .parseR) (src := .yTmp) (dst := .yStk)
    (by decide) rfl (C.setOpt C.N.initialState (some none))
    (update empO .ioIn (r_f.map some)) empB sU0 C.empF C.empG y.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, setOpt_setOpt] at h3
  have hb1 : update (update empB .yTmp y.reverse) .yStk [] =
      update empB .yTmp y.reverse := by
    funext k; cases k <;> simp [update, empB]
  rw [hb1] at h3
  have hb2 : update (update empB .yTmp []) .yStk y =
      update empB .yStk y := by
    funext k; cases k <;> simp [update, empB]
  rw [hb2] at h3
  have h4 := hparseR r_f [] (C.setOpt C.N.initialState none) (update empB .yStk y) sU0
  simp only [List.append_nil, setOpt_setOpt] at h4
  have hb3 : update (update empB .yStk y) .wTmp [] =
      update empB .yStk y := by
    funext k; cases k <;> simp [update, empB]
  rw [hb3] at h4
  have h5 := C.moveBool_run (q := .revR) (next := .initParams) (src := .wTmp) (dst := .rStk)
    (by decide) rfl (C.setOpt C.N.initialState none) empO
    (update empB .yStk y) sU0 C.empF C.empG r_f.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, setOpt_setOpt] at h5
  have hb4 : update (update (update empB .yStk y) .wTmp r_f.reverse) .rStk [] =
      update (update empB .yStk y) .wTmp r_f.reverse := by
    funext k; cases k <;> simp [update, empB]
  rw [hb4] at h5
  have hb5 : update (update (update empB .yStk y) .wTmp []) .rStk r_f =
      update (update empB .yStk y) .rStk r_f := by
    funext k; cases k <;> simp [update, empB]
  rw [hb5] at h5
  have hv_init : C.setOpt C.N.initialState none = C.N.initialState := rfl
  rw [hv_init] at h5
  exact rIn_mono (rIn_trans h1 (rIn_trans h2 (rIn_trans h3 (rIn_trans h4 h5)))) (by omega)
/- ## Phase 1: Parameter initialization & power-of-2 check (`init_and_pow2_run`) -/
def mkUParams (ℓ m nLo nHi T : ℕ) : AuxUnit → List Unit
  | .lStk => List.replicate ℓ ()
  | .mStk => List.replicate m ()
  | .nLoStk => List.replicate nLo ()
  | .nHiStk => List.replicate nHi ()
  | .tStk => List.replicate T ()
  | _ => []
lemma halveL_even_run (v : C.σN) (sO sB sU subF subG) (q acc : ℕ) :
    rIn C.N
      (C.cfgV .halveL v sO sB
        (update (update sU .lCur (List.replicate (2 * q) ()))
          .uTmp (List.replicate acc ())) subF subG)
      (C.cfgV .moveLHalf (C.setOpt v none) sO sB
        (update (update sU .lCur [])
          .uTmp (List.replicate (q + acc) ())) subF subG)
      (2 * q + 1) := by
  induction q generalizing v acc with
  | zero =>
    have hstep : C.N.step
        (C.cfgV .halveL v sO sB
          (update (update sU .lCur []) .uTmp (List.replicate acc ())) subF subG) =
        some (C.cfgV .moveLHalf (C.setOpt v none) sO sB
          (update (update sU .lCur []) .uTmp (List.replicate acc ())) subF subG) := by
      rw [step_ctrl]
      have hsrc : update (update sU .lCur []) .uTmp (List.replicate acc ()) .lCur = [] := by
        simp [update]
      simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k; cases k <;> simp [update]
    simpa using rIn_step hstep
  | succ q ih =>
    have hrep2 : List.replicate (2 * (q + 1)) () = () :: () :: List.replicate (2 * q) () := by
      have : 2 * (q + 1) = 2 * q + 2 := by ring
      rw [this, List.replicate_succ, List.replicate_succ]
    have hstep1 : C.N.step
        (C.cfgV .halveL v sO sB
          (update (update sU .lCur (() :: () :: List.replicate (2 * q) ()))
            .uTmp (List.replicate acc ())) subF subG) =
        some (C.cfgV .halveLb (C.setOpt v (some none)) sO sB
          (update (update sU .lCur (() :: List.replicate (2 * q) ()))
            .uTmp (List.replicate acc ())) subF subG) := by
      rw [step_ctrl]
      have hsrc : update (update sU .lCur (() :: () :: List.replicate (2 * q) ()))
          .uTmp (List.replicate acc ()) .lCur = () :: () :: List.replicate (2 * q) () := by
        simp [update]
      simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k; cases k <;> simp [update]
    have hstep2 : C.N.step
        (C.cfgV .halveLb (C.setOpt v (some none)) sO sB
          (update (update sU .lCur (() :: List.replicate (2 * q) ()))
            .uTmp (List.replicate acc ())) subF subG) =
        some (C.cfgV .halveL (C.setOpt v (some none)) sO sB
          (update (update sU .lCur (List.replicate (2 * q) ()))
            .uTmp (List.replicate (acc + 1) ())) subF subG) := by
      rw [step_ctrl]
      have hsrc : update (update sU .lCur (() :: List.replicate (2 * q) ()))
          .uTmp (List.replicate acc ()) .lCur = () :: List.replicate (2 * q) () := by
        simp [update]
      simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV,
        List.replicate_succ]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k; cases k <;> simp [update]
    have hrec := ih (C.setOpt v (some none)) (acc + 1)
    simp only [setOpt_setOpt] at hrec
    have har : q + (acc + 1) = q + 1 + acc := by omega
    rw [har] at hrec
    rw [hrep2]
    exact rIn_mono (rIn_step_trans hstep1 (rIn_step_trans hstep2 hrec)) (by omega)
lemma halveL_odd_run (v : C.σN) (sO sB sU subF subG) (q acc : ℕ) :
    rIn C.N
      (C.cfgV .halveL v sO sB
        (update (update sU .lCur (List.replicate (2 * q + 1) ()))
          .uTmp (List.replicate acc ())) subF subG)
      (C.cfgV (.clearAux 0) (C.setOpt v none) sO sB
        (update (update sU .lCur [])
          .uTmp (List.replicate (q + acc) ())) subF subG)
      (2 * q + 2) := by
  induction q generalizing v acc with
  | zero =>
    have hstep1 : C.N.step
        (C.cfgV .halveL v sO sB
          (update (update sU .lCur [()]) .uTmp (List.replicate acc ())) subF subG) =
        some (C.cfgV .halveLb (C.setOpt v (some none)) sO sB
          (update (update sU .lCur []) .uTmp (List.replicate acc ())) subF subG) := by
      rw [step_ctrl]
      have hsrc : update (update sU .lCur [()]) .uTmp (List.replicate acc ()) .lCur = [()] := by
        simp [update]
      simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k; cases k <;> simp [update]
    have hstep2 : C.N.step
        (C.cfgV .halveLb (C.setOpt v (some none)) sO sB
          (update (update sU .lCur []) .uTmp (List.replicate acc ())) subF subG) =
        some (C.cfgV (.clearAux 0) (C.setOpt v none) sO sB
          (update (update sU .lCur []) .uTmp (List.replicate acc ())) subF subG) := by
      rw [step_ctrl]
      have hsrc : update (update sU .lCur []) .uTmp (List.replicate acc ()) .lCur = [] := by
        simp [update]
      simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k; cases k <;> simp [update]
    simpa using rIn_step_trans hstep1 (rIn_step hstep2)
  | succ q ih =>
    have hrep2 : List.replicate (2 * (q + 1) + 1) () = () :: () :: List.replicate (2 * q + 1) () := by
      have : 2 * (q + 1) + 1 = 2 * q + 1 + 2 := by ring
      rw [this, List.replicate_succ, List.replicate_succ]
    have hstep1 : C.N.step
        (C.cfgV .halveL v sO sB
          (update (update sU .lCur (() :: () :: List.replicate (2 * q + 1) ()))
            .uTmp (List.replicate acc ())) subF subG) =
        some (C.cfgV .halveLb (C.setOpt v (some none)) sO sB
          (update (update sU .lCur (() :: List.replicate (2 * q + 1) ()))
            .uTmp (List.replicate acc ())) subF subG) := by
      rw [step_ctrl]
      have hsrc : update (update sU .lCur (() :: () :: List.replicate (2 * q + 1) ()))
          .uTmp (List.replicate acc ()) .lCur = () :: () :: List.replicate (2 * q + 1) () := by
        simp [update]
      simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k; cases k <;> simp [update]
    have hstep2 : C.N.step
        (C.cfgV .halveLb (C.setOpt v (some none)) sO sB
          (update (update sU .lCur (() :: List.replicate (2 * q + 1) ()))
            .uTmp (List.replicate acc ())) subF subG) =
        some (C.cfgV .halveL (C.setOpt v (some none)) sO sB
          (update (update sU .lCur (List.replicate (2 * q + 1) ()))
            .uTmp (List.replicate (acc + 1) ())) subF subG) := by
      rw [step_ctrl]
      have hsrc : update (update sU .lCur (() :: List.replicate (2 * q + 1) ()))
          .uTmp (List.replicate acc ()) .lCur = () :: List.replicate (2 * q + 1) () := by
        simp [update]
      simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV,
        List.replicate_succ]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO sB f subF subG)
      funext k; cases k <;> simp [update]
    have hrec := ih (C.setOpt v (some none)) (acc + 1)
    simp only [setOpt_setOpt] at hrec
    have har : q + (acc + 1) = q + 1 + acc := by omega
    rw [har] at hrec
    rw [hrep2]
    exact rIn_mono (rIn_step_trans hstep1 (rIn_step_trans hstep2 hrec)) (by omega)
lemma checkPow2_step_even (ℓ q m nLo nHi T : ℕ) (hq : 1 ≤ q)
    (v : C.σN) (sB : AuxBool → List Bool) :
    rIn C.N
      (C.cfgV .checkPow2 v empO sB
        (update (mkUParams ℓ m nLo nHi T) .lCur (List.replicate (2 * q) ())) C.empF C.empG)
      (C.cfgV .checkPow2 (C.setOpt v none) empO sB
        (update
          (mkUParams ℓ (2 ^ (C.c + 1) * m) (2 ^ (C.c + 2) * nLo)
            (2 ^ (C.c + 2) * nHi) (2 ^ (C.c + 2 + (C.c + 2) * C.k) * T))
          .lCur (List.replicate q ())) C.empF C.empG)
      (3 * q + 3 * 2 ^ (C.c + 1) * m + 3 * 2 ^ (C.c + 2) * nLo + 3 * 2 ^ (C.c + 2) * nHi +
        3 * 2 ^ (C.c + 2 + (C.c + 2) * C.k) * T + 2 * (4 * C.c + 7 + (C.c + 2) * C.k) + 10) := by
  have hrep : List.replicate (2 * q) () = () :: () :: List.replicate (2 * (q - 1)) () := by
    have : 2 * q = 2 * (q - 1) + 2 := by omega
    rw [this, List.replicate_succ, List.replicate_succ]
  let sU0 := mkUParams ℓ m nLo nHi T
  have hstep1 : C.N.step
      (C.cfgV .checkPow2 v empO sB
        (update sU0 .lCur (() :: () :: List.replicate (2 * (q - 1)) ())) C.empF C.empG) =
      some (C.cfgV .checkPow2b (C.setOpt v (some none)) empO sB
        (update sU0 .lCur (() :: List.replicate (2 * (q - 1)) ())) C.empF C.empG) := by
    rw [step_ctrl]
    simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
      update_idem]; rfl
  have hstep2 : C.N.step
      (C.cfgV .checkPow2b (C.setOpt v (some none)) empO sB
        (update sU0 .lCur (() :: List.replicate (2 * (q - 1)) ())) C.empF C.empG) =
      some (C.cfgV .halveL (C.setOpt v (some none)) empO sB
        (update (update sU0 .lCur (List.replicate (2 * (q - 1)) ()))
          .uTmp (List.replicate 1 ())) C.empF C.empG) := by
    rw [step_ctrl]
    simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
      update_idem]; rfl
  have hhalve := C.halveL_even_run (C.setOpt v (some none)) empO sB sU0 C.empF C.empG (q - 1) 1
  simp only [setOpt_setOpt, show q - 1 + 1 = q from by omega] at hhalve
  have hmovL := C.moveUnit_run (q := .moveLHalf) (next := .dblM ⟨0, by omega⟩)
    (src := .uTmp) (dst := .lCur) (by decide) rfl
    (C.setOpt v none) empO sB sU0 C.empF C.empG (List.replicate q ()) []
  simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hmovL
  have hmovL_lhs : update (update sU0 .uTmp (List.replicate q ())) .lCur [] =
      update (update sU0 .lCur []) .uTmp (List.replicate q ()) := by
    funext k; cases k <;> simp [update]
  rw [hmovL_lhs] at hmovL
  let sU1 := update sU0 .lCur (List.replicate q ())
  have hmovL_rhs : update (update sU0 .uTmp []) .lCur (List.replicate q ()) = sU1 := by
    funext k; cases k <;> simp [sU1, sU0, mkUParams, update]
  rw [hmovL_rhs] at hmovL
  have hdblM := C.dblChain_run CtrlΛI.dblM CtrlΛI.moveM (.dblNLo ⟨0, by omega⟩) (by decide)
    (fun _ => rfl) (fun _ => rfl) 0 (by omega) (C.setOpt v none) empO sB sU1 C.empF C.empG m
  simp only [Nat.sub_zero, setOpt_setOpt] at hdblM
  have hsU1_m : update (update sU1 .mStk (List.replicate m ())) .uTmp [] = sU1 := by
    funext k; cases k <;> simp [sU1, sU0, mkUParams, update]
  rw [hsU1_m] at hdblM
  let sU2 := update (mkUParams ℓ (2 ^ (C.c + 1) * m) nLo nHi T) .lCur (List.replicate q ())
  have hsU2_eq : update (update sU1 .mStk (List.replicate (2 ^ (C.c + 1) * m) ())) .uTmp [] = sU2 := by
    funext k; cases k <;> simp [sU2, sU1, sU0, mkUParams, update]
  rw [hsU2_eq] at hdblM
  have hdblNLo := C.dblChain_run CtrlΛI.dblNLo CtrlΛI.moveNLo (.dblNHi ⟨0, by omega⟩) (by decide)
    (fun _ => rfl) (fun _ => rfl) 0 (by omega) (C.setOpt v none) empO sB sU2 C.empF C.empG nLo
  simp only [Nat.sub_zero, setOpt_setOpt] at hdblNLo
  have hsU2_nlo : update (update sU2 .nLoStk (List.replicate nLo ())) .uTmp [] = sU2 := by
    funext k; cases k <;> simp [sU2, mkUParams, update]
  rw [hsU2_nlo] at hdblNLo
  let sU3 := update (mkUParams ℓ (2 ^ (C.c + 1) * m) (2 ^ (C.c + 2) * nLo) nHi T) .lCur (List.replicate q ())
  have hsU3_eq : update (update sU2 .nLoStk (List.replicate (2 ^ (C.c + 2) * nLo) ())) .uTmp [] = sU3 := by
    funext k; cases k <;> simp [sU3, sU2, mkUParams, update]
  rw [hsU3_eq] at hdblNLo
  have hdblNHi := C.dblChain_run CtrlΛI.dblNHi CtrlΛI.moveNHi (.dblT ⟨0, by omega⟩) (by decide)
    (fun _ => rfl) (fun _ => rfl) 0 (by omega) (C.setOpt v none) empO sB sU3 C.empF C.empG nHi
  simp only [Nat.sub_zero, setOpt_setOpt] at hdblNHi
  have hsU3_nhi : update (update sU3 .nHiStk (List.replicate nHi ())) .uTmp [] = sU3 := by
    funext k; cases k <;> simp [sU3, mkUParams, update]
  rw [hsU3_nhi] at hdblNHi
  let sU4 := update (mkUParams ℓ (2 ^ (C.c + 1) * m) (2 ^ (C.c + 2) * nLo) (2 ^ (C.c + 2) * nHi) T)
    .lCur (List.replicate q ())
  have hsU4_eq : update (update sU3 .nHiStk (List.replicate (2 ^ (C.c + 2) * nHi) ())) .uTmp [] = sU4 := by
    funext k; cases k <;> simp [sU4, sU3, mkUParams, update]
  rw [hsU4_eq] at hdblNHi
  have hdblT := C.dblChain_run CtrlΛI.dblT CtrlΛI.moveT .checkPow2 (by decide)
    (fun _ => rfl) (fun _ => rfl) 0 (by omega) (C.setOpt v none) empO sB sU4 C.empF C.empG T
  simp only [Nat.sub_zero, setOpt_setOpt] at hdblT
  have hsU4_t : update (update sU4 .tStk (List.replicate T ())) .uTmp [] = sU4 := by
    funext k; cases k <;> simp [sU4, mkUParams, update]
  rw [hsU4_t] at hdblT
  let sU5 := update
    (mkUParams ℓ (2 ^ (C.c + 1) * m) (2 ^ (C.c + 2) * nLo) (2 ^ (C.c + 2) * nHi)
      (2 ^ (C.c + 2 + (C.c + 2) * C.k) * T)) .lCur (List.replicate q ())
  have hsU5_eq : update (update sU4 .tStk
      (List.replicate (2 ^ (C.c + 2 + (C.c + 2) * C.k) * T) ())) .uTmp [] = sU5 := by
    funext k; cases k <;> simp [sU5, sU4, mkUParams, update]
  rw [hsU5_eq] at hdblT
  rw [hrep]
  have htot := rIn_step_trans hstep1 (rIn_step_trans hstep2
    (rIn_trans hhalve (rIn_trans hmovL (rIn_trans hdblM (rIn_trans hdblNLo (rIn_trans hdblNHi hdblT))))))
  have hbd :
      2 * (q - 1) + 1 + (q + 1 + (3 * (2 ^ (C.c + 1) - 1) * m + 2 * (C.c + 1) +
        (3 * (2 ^ (C.c + 2) - 1) * nLo + 2 * (C.c + 2) +
          (3 * (2 ^ (C.c + 2) - 1) * nHi + 2 * (C.c + 2) +
            (3 * (2 ^ (C.c + 2 + (C.c + 2) * C.k) - 1) * T + 2 * (C.c + 2 + (C.c + 2) * C.k)))))) + 1 + 1 ≤
      3 * q + 3 * 2 ^ (C.c + 1) * m + 3 * 2 ^ (C.c + 2) * nLo + 3 * 2 ^ (C.c + 2) * nHi +
        3 * 2 ^ (C.c + 2 + (C.c + 2) * C.k) * T + 2 * (4 * C.c + 7 + (C.c + 2) * C.k) + 10 := by
    have hm_le : 3 * (2 ^ (C.c + 1) - 1) * m ≤ 3 * 2 ^ (C.c + 1) * m := by
      rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right m (Nat.sub_le _ _))
    have hnlo_le : 3 * (2 ^ (C.c + 2) - 1) * nLo ≤ 3 * 2 ^ (C.c + 2) * nLo := by
      rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right nLo (Nat.sub_le _ _))
    have hnhi_le : 3 * (2 ^ (C.c + 2) - 1) * nHi ≤ 3 * 2 ^ (C.c + 2) * nHi := by
      rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right nHi (Nat.sub_le _ _))
    have ht_le : 3 * (2 ^ (C.c + 2 + (C.c + 2) * C.k) - 1) * T ≤ 3 * 2 ^ (C.c + 2 + (C.c + 2) * C.k) * T := by
      rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right T (Nat.sub_le _ _))
    omega
  exact rIn_mono htot hbd
lemma initParams_run (ℓ : ℕ) (sB : AuxBool → List Bool) :
    rIn C.N
      (C.cfgV .initParams C.initV empO sB
        (update (update empU .lStk (List.replicate ℓ ())) .lCur (List.replicate ℓ ()))
        C.empF C.empG)
      (C.cfgV .checkPow2 C.initV empO sB
        (update (mkUParams ℓ 2 2 (2 ^ (C.c + 3)) (2 ^ (2 + (C.c + 3) * C.k)))
          .lCur (List.replicate ℓ ())) C.empF C.empG)
      (3 * (2 ^ (C.c + 3) - 1) + 2 * (C.c + 3) +
        (3 * (2 ^ (2 + (C.c + 3) * C.k) - 1) + 2 * (2 + (C.c + 3) * C.k)) + 1) := by
  have hinit1 : C.N.step
      (C.cfgV .initParams C.initV empO sB
        (update (update empU .lStk (List.replicate ℓ ())) .lCur (List.replicate ℓ ()))
        C.empF C.empG) =
      some (C.cfgV (.initNHi ⟨0, by omega⟩) C.initV empO sB
        (update (mkUParams ℓ 2 2 1 1) .lCur (List.replicate ℓ ())) C.empF C.empG) := by
    rw [step_ctrl]
    simp [ctrlStmt, TM2.stepAux, cfgV]
    congr 1; congr 1
    apply congrArg (fun f => C.mkStk empO sB f C.empF C.empG)
    funext k; cases k <;> simp [mkUParams, empU, update]
  let sUi1 := update (mkUParams ℓ 2 2 1 1) .lCur (List.replicate ℓ ())
  have hvi : C.setOpt C.initV none = C.initV := rfl
  have hinitNHi := C.dblChain_run CtrlΛI.initNHi CtrlΛI.initNHiMove (.initT ⟨0, by omega⟩) (by decide)
    (fun _ => rfl) (fun _ => rfl) 0 (by omega) C.initV empO sB sUi1 C.empF C.empG 1
  simp only [Nat.sub_zero, mul_one, hvi] at hinitNHi
  have hsUi1_eq : update (update sUi1 .nHiStk (List.replicate 1 ())) .uTmp [] = sUi1 := by
    funext k; cases k <;> simp [sUi1, mkUParams, update]
  rw [hsUi1_eq] at hinitNHi
  let sUi2 := update (mkUParams ℓ 2 2 (2 ^ (C.c + 3)) 1) .lCur (List.replicate ℓ ())
  have hsUi2_eq : update (update sUi1 .nHiStk (List.replicate (2 ^ (C.c + 3)) ())) .uTmp [] = sUi2 := by
    funext k; cases k <;> simp [sUi2, sUi1, mkUParams, update]
  rw [hsUi2_eq] at hinitNHi
  have hinitT := C.dblChain_run CtrlΛI.initT CtrlΛI.initTMove .checkPow2 (by decide)
    (fun _ => rfl) (fun _ => rfl) 0 (by omega) C.initV empO sB sUi2 C.empF C.empG 1
  simp only [Nat.sub_zero, mul_one, hvi] at hinitT
  have hsUi2_t : update (update sUi2 .tStk (List.replicate 1 ())) .uTmp [] = sUi2 := by
    funext k; cases k <;> simp [sUi2, mkUParams, update]
  rw [hsUi2_t] at hinitT
  let T0 := 2 ^ (2 + (C.c + 3) * C.k)
  let sUi3 := update (mkUParams ℓ 2 2 (2 ^ (C.c + 3)) T0) .lCur (List.replicate ℓ ())
  have hsUi3_eq : update (update sUi2 .tStk (List.replicate T0 ())) .uTmp [] = sUi3 := by
    funext k; cases k <;> simp [sUi3, sUi2, T0, mkUParams, update]
  rw [hsUi3_eq] at hinitT
  exact rIn_step_trans hinit1 (rIn_trans hinitNHi hinitT)
lemma checkPow2_pow_run (ℓ e : ℕ) (hℓ : ℓ = 2 ^ e) (sB : AuxBool → List Bool) :
    let m := 2 ^ ((C.c + 1) * e + 1)
    let nLo := 2 ^ ((C.c + 2) * e + 1)
    let nHi := 2 ^ ((C.c + 2) * (e + 1) + 1)
    let T := (ampTPoly C.c C.k).eval ℓ
    rIn C.N
      (C.cfgV .initParams C.initV empO sB
        (update (update empU .lStk (List.replicate ℓ ())) .lCur (List.replicate ℓ ()))
        C.empF C.empG)
      (C.cfgV .copyNHiToArg C.initV empO sB
        (mkUParams ℓ m nLo nHi T) C.empF C.empG)
      (20 * (ℓ + 1) * (nHi + T + C.c + (C.c + 3) * C.k + 10)) := by
  have hinit := C.initParams_run ℓ sB
  have hvi : C.setOpt C.initV none = C.initV := rfl
  let T0 := 2 ^ (2 + (C.c + 3) * C.k)
  have hpow_loop : ∀ (j : ℕ) (m0 nLo0 nHi0 Tcur : ℕ),
      rIn C.N
        (C.cfgV .checkPow2 C.initV empO sB
          (update (mkUParams ℓ m0 nLo0 nHi0 Tcur) .lCur (List.replicate (2 ^ j) ()))
          C.empF C.empG)
        (C.cfgV .copyNHiToArg C.initV empO sB
          (mkUParams ℓ
            (2 ^ ((C.c + 1) * j) * m0)
            (2 ^ ((C.c + 2) * j) * nLo0)
            (2 ^ ((C.c + 2) * j) * nHi0)
            (2 ^ ((C.c + 2 + (C.c + 2) * C.k) * j) * Tcur))
          C.empF C.empG)
        ((j + 1) * (3 * 2 ^ j + 3 * (2 ^ ((C.c + 1) * j) * m0) +
          3 * (2 ^ ((C.c + 2) * j) * nLo0) + 3 * (2 ^ ((C.c + 2) * j) * nHi0) +
          3 * (2 ^ ((C.c + 2 + (C.c + 2) * C.k) * j) * Tcur) +
          2 * (4 * C.c + 7 + (C.c + 2) * C.k) + 10)) := by
    intro j; induction j with
    | zero =>
      intro m0 nLo0 nHi0 Tcur
      simp only [pow_zero, mul_zero, one_mul]
      have h1 : C.N.step
          (C.cfgV .checkPow2 C.initV empO sB
            (update (mkUParams ℓ m0 nLo0 nHi0 Tcur) .lCur [()]) C.empF C.empG) =
          some (C.cfgV .checkPow2b (C.setOpt C.initV (some none)) empO sB
            (update (mkUParams ℓ m0 nLo0 nHi0 Tcur) .lCur []) C.empF C.empG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
          update_idem]; rfl
      have h2 : C.N.step
          (C.cfgV .checkPow2b (C.setOpt C.initV (some none)) empO sB
            (update (mkUParams ℓ m0 nLo0 nHi0 Tcur) .lCur []) C.empF C.empG) =
          some (C.cfgV .copyNHiToArg C.initV empO sB
            (mkUParams ℓ m0 nLo0 nHi0 Tcur) C.empF C.empG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, List.head?_nil, List.tail_nil, setOpt, cfgV,
          update_idem]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk empO sB f C.empF C.empG)
        funext k; cases k <;> simp [mkUParams, update]
      exact rIn_mono (rIn_step_trans h1 (rIn_step h2)) (by omega)
    | succ j ih =>
      intro m0 nLo0 nHi0 Tcur
      have h2pow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      rw [h2pow]
      have hst := C.checkPow2_step_even ℓ (2 ^ j) m0 nLo0 nHi0 Tcur Nat.one_le_two_pow
        C.initV sB
      rw [hvi] at hst
      have hrec := ih (2 ^ (C.c + 1) * m0) (2 ^ (C.c + 2) * nLo0)
        (2 ^ (C.c + 2) * nHi0) (2 ^ (C.c + 2 + (C.c + 2) * C.k) * Tcur)
      have hm_eq : 2 ^ ((C.c + 1) * j) * (2 ^ (C.c + 1) * m0) = 2 ^ ((C.c + 1) * (j + 1)) * m0 := by
        rw [← mul_assoc, ← pow_add]; ring_nf
      have hnlo_eq : 2 ^ ((C.c + 2) * j) * (2 ^ (C.c + 2) * nLo0) = 2 ^ ((C.c + 2) * (j + 1)) * nLo0 := by
        rw [← mul_assoc, ← pow_add]; ring_nf
      have hnhi_eq : 2 ^ ((C.c + 2) * j) * (2 ^ (C.c + 2) * nHi0) = 2 ^ ((C.c + 2) * (j + 1)) * nHi0 := by
        rw [← mul_assoc, ← pow_add]; ring_nf
      have ht_eq : 2 ^ ((C.c + 2 + (C.c + 2) * C.k) * j) * (2 ^ (C.c + 2 + (C.c + 2) * C.k) * Tcur) =
          2 ^ ((C.c + 2 + (C.c + 2) * C.k) * (j + 1)) * Tcur := by
        rw [← mul_assoc, ← pow_add]; ring_nf
      rw [hm_eq, hnlo_eq, hnhi_eq, ht_eq] at hrec
      have htot := rIn_trans hst hrec
      have hstep_le :
          3 * 2 ^ j + 3 * 2 ^ (C.c + 1) * m0 + 3 * 2 ^ (C.c + 2) * nLo0 + 3 * 2 ^ (C.c + 2) * nHi0 +
            3 * 2 ^ (C.c + 2 + (C.c + 2) * C.k) * Tcur + 2 * (4 * C.c + 7 + (C.c + 2) * C.k) + 10 ≤
          3 * (2 * 2 ^ j) + 3 * (2 ^ ((C.c + 1) * (j + 1)) * m0) +
            3 * (2 ^ ((C.c + 2) * (j + 1)) * nLo0) + 3 * (2 ^ ((C.c + 2) * (j + 1)) * nHi0) +
            3 * (2 ^ ((C.c + 2 + (C.c + 2) * C.k) * (j + 1)) * Tcur) +
            2 * (4 * C.c + 7 + (C.c + 2) * C.k) + 10 := by
        have h1 : 2 ^ (C.c + 1) ≤ 2 ^ ((C.c + 1) * (j + 1)) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
        have h2 : 2 ^ (C.c + 2) ≤ 2 ^ ((C.c + 2) * (j + 1)) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
        have h3 : 2 ^ (C.c + 2 + (C.c + 2) * C.k) ≤ 2 ^ ((C.c + 2 + (C.c + 2) * C.k) * (j + 1)) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
        have hm1 : 3 * 2 ^ (C.c + 1) * m0 ≤ 3 * (2 ^ ((C.c + 1) * (j + 1)) * m0) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right m0 h1)
        have hn1 : 3 * 2 ^ (C.c + 2) * nLo0 ≤ 3 * (2 ^ ((C.c + 2) * (j + 1)) * nLo0) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right nLo0 h2)
        have hn2 : 3 * 2 ^ (C.c + 2) * nHi0 ≤ 3 * (2 ^ ((C.c + 2) * (j + 1)) * nHi0) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right nHi0 h2)
        have ht1 : 3 * 2 ^ (C.c + 2 + (C.c + 2) * C.k) * Tcur ≤
            3 * (2 ^ ((C.c + 2 + (C.c + 2) * C.k) * (j + 1)) * Tcur) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right Tcur h3)
        omega
      have hrec_le :
          (j + 1) * (3 * 2 ^ j + 3 * (2 ^ ((C.c + 1) * (j + 1)) * m0) +
            3 * (2 ^ ((C.c + 2) * (j + 1)) * nLo0) + 3 * (2 ^ ((C.c + 2) * (j + 1)) * nHi0) +
            3 * (2 ^ ((C.c + 2 + (C.c + 2) * C.k) * (j + 1)) * Tcur) +
            2 * (4 * C.c + 7 + (C.c + 2) * C.k) + 10) ≤
          (j + 1) * (3 * (2 * 2 ^ j) + 3 * (2 ^ ((C.c + 1) * (j + 1)) * m0) +
            3 * (2 ^ ((C.c + 2) * (j + 1)) * nLo0) + 3 * (2 ^ ((C.c + 2) * (j + 1)) * nHi0) +
            3 * (2 ^ ((C.c + 2 + (C.c + 2) * C.k) * (j + 1)) * Tcur) +
            2 * (4 * C.c + 7 + (C.c + 2) * C.k) + 10) :=
        Nat.mul_le_mul_left _ (by omega)
      have hcomb : ∀ A B : ℕ, A ≤ B → A + (j + 1) * B ≤ (j + 1 + 1) * B := by
        intro A B h; nlinarith
      exact rIn_mono htot (le_trans (Nat.add_le_add_left hrec_le _) (hcomb _ _ hstep_le))
  have hloop := hpow_loop e 2 2 (2 ^ (C.c + 3)) T0
  rw [← hℓ] at hloop
  have hm_f : 2 ^ ((C.c + 1) * e) * 2 = 2 ^ ((C.c + 1) * e + 1) := by ring
  have hnlo_f : 2 ^ ((C.c + 2) * e) * 2 = 2 ^ ((C.c + 2) * e + 1) := by ring
  have hnhi_f : 2 ^ ((C.c + 2) * e) * 2 ^ (C.c + 3) = 2 ^ ((C.c + 2) * (e + 1) + 1) := by
    rw [← pow_add]; ring_nf
  have ht_f : 2 ^ ((C.c + 2 + (C.c + 2) * C.k) * e) * T0 = (ampTPoly C.c C.k).eval ℓ := by
    simp only [T0, ampTPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, hℓ, ← pow_mul]
    have h4 : 4 * 2 ^ ((C.c + 3) * C.k) = 2 ^ (2 + (C.c + 3) * C.k) := by
      rw [pow_add]; norm_num
    rw [h4, mul_comm, ← pow_add]
    congr 1; ring
  rw [hm_f, hnlo_f, hnhi_f, ht_f] at hloop
  have htot := rIn_trans hinit hloop
  have he_le : e ≤ ℓ := by rw [hℓ]; exact Nat.le_of_lt Nat.lt_two_pow_self
  have hm_le : 2 ^ ((C.c + 1) * e + 1) ≤ 2 ^ ((C.c + 2) * (e + 1) + 1) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hnlo_le : 2 ^ ((C.c + 2) * e + 1) ≤ 2 ^ ((C.c + 2) * (e + 1) + 1) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hnhi0_le : 2 ^ (C.c + 3) ≤ 2 ^ ((C.c + 2) * (e + 1) + 1) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have ht0_le : T0 ≤ (ampTPoly C.c C.k).eval ℓ := by
    rw [← ht_f]; exact Nat.le_mul_of_pos_left T0 (Nat.two_pow_pos _)
  have hℓ_le : ℓ ≤ 2 ^ ((C.c + 2) * (e + 1) + 1) := by
    rw [hℓ]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hbd_step :
      3 * ℓ + 3 * 2 ^ ((C.c + 1) * e + 1) + 3 * 2 ^ ((C.c + 2) * e + 1) +
        3 * 2 ^ ((C.c + 2) * (e + 1) + 1) + 3 * (ampTPoly C.c C.k).eval ℓ +
        2 * (4 * C.c + 7 + (C.c + 2) * C.k) + 10 ≤
      15 * (2 ^ ((C.c + 2) * (e + 1) + 1) + (ampTPoly C.c C.k).eval ℓ + C.c + (C.c + 3) * C.k + 10) := by
    nlinarith
  have hbd_init :
      3 * (2 ^ (C.c + 3) - 1) + 2 * (C.c + 3) + (3 * (T0 - 1) + 2 * (2 + (C.c + 3) * C.k)) + 1 ≤
      5 * (2 ^ ((C.c + 2) * (e + 1) + 1) + (ampTPoly C.c C.k).eval ℓ + C.c + (C.c + 3) * C.k + 10) := by
    have h1 : 2 ^ (C.c + 3) - 1 ≤ 2 ^ ((C.c + 2) * (e + 1) + 1) := le_trans (Nat.sub_le _ _) hnhi0_le
    have h2 : T0 - 1 ≤ (ampTPoly C.c C.k).eval ℓ := le_trans (Nat.sub_le _ _) ht0_le
    nlinarith
  have hbd_all :
      3 * (2 ^ (C.c + 3) - 1) + 2 * (C.c + 3) +
        (3 * (T0 - 1) + 2 * (2 + (C.c + 3) * C.k)) + 1 +
          (e + 1) * (3 * ℓ + 3 * 2 ^ ((C.c + 1) * e + 1) + 3 * 2 ^ ((C.c + 2) * e + 1) +
            3 * 2 ^ ((C.c + 2) * (e + 1) + 1) + 3 * (ampTPoly C.c C.k).eval ℓ +
            2 * (4 * C.c + 7 + (C.c + 2) * C.k) + 10) ≤
      20 * (ℓ + 1) * (2 ^ ((C.c + 2) * (e + 1) + 1) + (ampTPoly C.c C.k).eval ℓ +
        C.c + (C.c + 3) * C.k + 10) := by
    set B := 2 ^ ((C.c + 2) * (e + 1) + 1) + (ampTPoly C.c C.k).eval ℓ + C.c + (C.c + 3) * C.k + 10
    have hmul : (e + 1) * (3 * ℓ + 3 * 2 ^ ((C.c + 1) * e + 1) + 3 * 2 ^ ((C.c + 2) * e + 1) +
        3 * 2 ^ ((C.c + 2) * (e + 1) + 1) + 3 * (ampTPoly C.c C.k).eval ℓ +
        2 * (4 * C.c + 7 + (C.c + 2) * C.k) + 10) ≤ (ℓ + 1) * (15 * B) :=
      Nat.mul_le_mul (by omega) hbd_step
    have h5 : 5 * B ≤ 5 * (ℓ + 1) * B := by nlinarith
    nlinarith
  exact rIn_mono htot hbd_all
lemma auxLenSum_mkUParams (ℓ m nLo nHi Tcur uTmpLen : ℕ) (y r_f : List Bool) :
    C.auxLenSum empO (update (update empB .yStk y) .rStk r_f)
      (update (update (mkUParams ℓ m nLo nHi Tcur) .lCur [])
        .uTmp (List.replicate uTmpLen ())) =
    y.length + r_f.length + ℓ + m + nLo + nHi + Tcur + uTmpLen := by
  unfold auxLenSum
  simp [Fin.sum_univ_succ, clearAuxKeyI, mkStk, empO, empB, mkUParams, update]
  omega
lemma checkPow2_nonpow_run (ℓ : ℕ) (hnot : ℓ ≠ 2 ^ Nat.log 2 ℓ) (y r_f : List Bool) :
    let B := 2 ^ (C.c + 3) * (ℓ + 1) ^ (C.c + 2) + (ampTPoly C.c C.k).eval (ℓ + 1) +
      C.c + (C.c + 3) * C.k + 10
    rIn C.N
      (C.cfgV .initParams C.initV empO
        (update (update empB .yStk y) .rStk r_f)
        (update (update empU .lStk (List.replicate ℓ ())) .lCur (List.replicate ℓ ()))
        C.empF C.empG)
      (haltList C.N [])
      (25 * (ℓ + 1) * B + y.length + r_f.length + 5 * B + 50) := by
  let sB := update (update empB .yStk y) .rStk r_f
  have hsB_out : sB .ioOut = [] := by simp [sB, update, empB]
  have hsB_x : sB .xCand = [] := by simp [sB, update, empB]
  have hinit := C.initParams_run ℓ sB
  have hvi : C.setOpt C.initV none = C.initV := rfl
  let T0 := 2 ^ (2 + (C.c + 3) * C.k)
  let B := 2 ^ (C.c + 3) * (ℓ + 1) ^ (C.c + 2) + (ampTPoly C.c C.k).eval (ℓ + 1) +
    C.c + (C.c + 3) * C.k + 10
  have haux_bound : ∀ (m nLo nHi Tcur uTmpLen : ℕ),
      m ≤ B → nLo ≤ B → nHi ≤ B → Tcur ≤ B → uTmpLen ≤ ℓ →
      C.auxLenSum empO sB
        (update (update (mkUParams ℓ m nLo nHi Tcur) .lCur [])
          .uTmp (List.replicate uTmpLen ())) ≤
      y.length + r_f.length + 2 * ℓ + 4 * B := by
    intro m nLo nHi Tcur uTmpLen hm hnlo hnhi ht hu
    have hfin := C.auxLenSum_mkUParams ℓ m nLo nHi Tcur uTmpLen y r_f
    rw [hfin]; omega
  have hnonpow : ∀ (lCur : ℕ) (j : ℕ), (∀ e, lCur ≠ 2 ^ e) → 2 ^ j * lCur ≤ ℓ → 2 ^ j ≤ ℓ + 1 →
      rIn C.N
        (C.cfgV .checkPow2 C.initV empO sB
          (update
            (mkUParams ℓ (2 ^ ((C.c + 1) * j + 1)) (2 ^ ((C.c + 2) * j + 1))
              (2 ^ ((C.c + 2) * j + (C.c + 3))) (2 ^ ((C.c + 2 + (C.c + 2) * C.k) * j) * T0))
            .lCur (List.replicate lCur ())) C.empF C.empG)
        (haltList C.N [])
        ((lCur + 1) * (17 * B) + y.length + r_f.length + 5 * B + 40) := by
    intro lCur
    induction lCur using Nat.strong_induction_on with
    | h lCur ih =>
      intro j hne hmul_le h2j_le
      let m := 2 ^ ((C.c + 1) * j + 1)
      let nLo := 2 ^ ((C.c + 2) * j + 1)
      let nHi := 2 ^ ((C.c + 2) * j + (C.c + 3))
      let Tcur := 2 ^ ((C.c + 2 + (C.c + 2) * C.k) * j) * T0
      have hnhi_B : nHi ≤ B := by
        have h1 : nHi = 2 ^ (C.c + 3) * (2 ^ j) ^ (C.c + 2) := by
          dsimp only [nHi]; rw [← pow_mul, ← pow_add]; congr 1; ring
        have h2 : (2 ^ j) ^ (C.c + 2) ≤ (ℓ + 1) ^ (C.c + 2) := Nat.pow_le_pow_left h2j_le _
        have h3 : nHi ≤ 2 ^ (C.c + 3) * (ℓ + 1) ^ (C.c + 2) := by
          rw [h1]; exact Nat.mul_le_mul_left _ h2
        omega
      have hm_B : m ≤ B := le_trans (Nat.pow_le_pow_right (by omega) (by nlinarith)) hnhi_B
      have hnlo_B : nLo ≤ B := le_trans (Nat.pow_le_pow_right (by omega) (by nlinarith)) hnhi_B
      have hT_B : Tcur ≤ B := by
        have h1 : Tcur = (ampTPoly C.c C.k).eval (2 ^ j) := by
          simp only [Tcur, T0, ampTPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, ← pow_mul]
          have h4 : 4 * 2 ^ ((C.c + 3) * C.k) = 2 ^ (2 + (C.c + 3) * C.k) := by
            rw [pow_add]; norm_num
          rw [h4, mul_comm, ← pow_add]; ring_nf
        have h2 : (ampTPoly C.c C.k).eval (2 ^ j) ≤ (ampTPoly C.c C.k).eval (ℓ + 1) := by
          simp only [ampTPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2j_le _)
        have h3 : Tcur ≤ (ampTPoly C.c C.k).eval (ℓ + 1) := by rw [h1]; exact h2
        omega
      have hℓ_B : ℓ ≤ B := by
        have h1 : ℓ + 1 ≤ (ℓ + 1) ^ (C.c + 2) := Nat.le_self_pow (by omega) _
        have h2 : (ℓ + 1) ^ (C.c + 2) ≤ 2 ^ (C.c + 3) * (ℓ + 1) ^ (C.c + 2) :=
          Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
        omega
      rcases eq_or_ne lCur 0 with rfl | hl0
      · have hstep : C.N.step
            (C.cfgV .checkPow2 C.initV empO sB
              (update (mkUParams ℓ m nLo nHi Tcur) .lCur []) C.empF C.empG) =
            some (C.cfgV (.clearAux 0) C.initV empO sB
              (update (mkUParams ℓ m nLo nHi Tcur) .lCur []) C.empF C.empG) := by
          rw [step_ctrl]
          simp [ctrlStmt, TM2.stepAux, List.head?_nil, List.tail_nil, setOpt, cfgV,
            update_idem]; rfl
        have hclr := C.clearAux_from_run 0 (by omega) C.initV empO sB
          (update (mkUParams ℓ m nLo nHi Tcur) .lCur []) hsB_out
        simp only [show (0 : ℕ) < 27 from by omega, dite_true, ↓reduceIte, hsB_x,
          List.length_nil, mul_zero, add_zero] at hclr
        have haux := haux_bound m nLo nHi Tcur 0 hm_B hnlo_B hnhi_B hT_B (Nat.zero_le _)
        have hu0 : update (update (mkUParams ℓ m nLo nHi Tcur) .lCur [])
            .uTmp (List.replicate 0 ()) = update (mkUParams ℓ m nLo nHi Tcur) .lCur [] := by
          funext k; cases k <;> simp [mkUParams, update]
        rw [hu0] at haux
        exact rIn_mono (rIn_step_trans hstep hclr) (by omega)
      · have hl1 : lCur ≠ 1 := fun h => hne 0 (by simpa using h)
        have hlge2 : 2 ≤ lCur := by omega
        rcases Nat.even_or_odd' lCur with ⟨q, hq | hq⟩
        · have hq1 : 1 ≤ q := by omega
          have hq_lt : q < lCur := by omega
          have hq_ne : ∀ e, q ≠ 2 ^ e := fun e he => hne (e + 1) (by rw [hq, he]; ring)
          have hst := C.checkPow2_step_even ℓ q m nLo nHi Tcur hq1 C.initV sB
          rw [hvi] at hst
          have h2j1_mul : 2 ^ (j + 1) * q ≤ ℓ := by
            have : 2 ^ (j + 1) * q = 2 ^ j * (2 * q) := by ring
            rw [this, ← hq]; exact hmul_le
          have h2j1_le : 2 ^ (j + 1) ≤ ℓ + 1 :=
            le_trans (Nat.le_mul_of_pos_right _ hq1) (by omega)
          have hrec := ih q hq_lt (j + 1) hq_ne h2j1_mul h2j1_le
          have hm' : 2 ^ (C.c + 1) * m = 2 ^ ((C.c + 1) * (j + 1) + 1) := by
            dsimp only [m]; rw [← pow_add]; ring_nf
          have hnlo' : 2 ^ (C.c + 2) * nLo = 2 ^ ((C.c + 2) * (j + 1) + 1) := by
            dsimp only [nLo]; rw [← pow_add]; ring_nf
          have hnhi' : 2 ^ (C.c + 2) * nHi = 2 ^ ((C.c + 2) * (j + 1) + (C.c + 3)) := by
            dsimp only [nHi]; rw [← pow_add]; ring_nf
          have ht' : 2 ^ (C.c + 2 + (C.c + 2) * C.k) * Tcur =
              2 ^ ((C.c + 2 + (C.c + 2) * C.k) * (j + 1)) * T0 := by
            dsimp only [Tcur]; rw [← mul_assoc, ← pow_add]; ring_nf
          rw [hm', hnlo', hnhi', ht'] at hst
          have hnhi'_B : 2 ^ ((C.c + 2) * (j + 1) + (C.c + 3)) ≤ B := by
            have h1 : 2 ^ ((C.c + 2) * (j + 1) + (C.c + 3)) = 2 ^ (C.c + 3) * (2 ^ (j + 1)) ^ (C.c + 2) := by
              rw [← pow_mul, ← pow_add]; congr 1; ring
            have h2 : (2 ^ (j + 1)) ^ (C.c + 2) ≤ (ℓ + 1) ^ (C.c + 2) := Nat.pow_le_pow_left h2j1_le _
            have h3 : 2 ^ ((C.c + 2) * (j + 1) + (C.c + 3)) ≤ 2 ^ (C.c + 3) * (ℓ + 1) ^ (C.c + 2) := by
              rw [h1]; exact Nat.mul_le_mul_left _ h2
            omega
          have hm'_B : 2 ^ ((C.c + 1) * (j + 1) + 1) ≤ B :=
            le_trans (Nat.pow_le_pow_right (by omega) (by nlinarith)) hnhi'_B
          have hnlo'_B : 2 ^ ((C.c + 2) * (j + 1) + 1) ≤ B :=
            le_trans (Nat.pow_le_pow_right (by omega) (by nlinarith)) hnhi'_B
          have ht'_B : 2 ^ ((C.c + 2 + (C.c + 2) * C.k) * (j + 1)) * T0 ≤ B := by
            have h1 : 2 ^ ((C.c + 2 + (C.c + 2) * C.k) * (j + 1)) * T0 = (ampTPoly C.c C.k).eval (2 ^ (j + 1)) := by
              simp only [T0, ampTPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
                Polynomial.eval_X, ← pow_mul]
              have h4 : 4 * 2 ^ ((C.c + 3) * C.k) = 2 ^ (2 + (C.c + 3) * C.k) := by
                rw [pow_add]; norm_num
              rw [h4, mul_comm, ← pow_add]; ring_nf
            have h2 : (ampTPoly C.c C.k).eval (2 ^ (j + 1)) ≤ (ampTPoly C.c C.k).eval (ℓ + 1) := by
              simp only [ampTPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
                Polynomial.eval_X]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2j1_le _)
            omega
          have hq_B : q ≤ B := by
            have hql : q ≤ ℓ := le_trans (Nat.le_mul_of_pos_left q (Nat.two_pow_pos _)) h2j1_mul
            omega
          have hst_bd :
              3 * q + 3 * 2 ^ (C.c + 1) * m + 3 * 2 ^ (C.c + 2) * nLo + 3 * 2 ^ (C.c + 2) * nHi +
                3 * 2 ^ (C.c + 2 + (C.c + 2) * C.k) * Tcur + 2 * (4 * C.c + 7 + (C.c + 2) * C.k) + 10 ≤
              17 * B := by
            have h1 : 3 * 2 ^ (C.c + 1) * m = 3 * (2 ^ (C.c + 1) * m) := by ring
            have h2 : 3 * 2 ^ (C.c + 2) * nLo = 3 * (2 ^ (C.c + 2) * nLo) := by ring
            have h3 : 3 * 2 ^ (C.c + 2) * nHi = 3 * (2 ^ (C.c + 2) * nHi) := by ring
            have h4 : 3 * 2 ^ (C.c + 2 + (C.c + 2) * C.k) * Tcur =
                3 * (2 ^ (C.c + 2 + (C.c + 2) * C.k) * Tcur) := by ring
            rw [h1, h2, h3, h4, hm', hnlo', hnhi', ht']
            have hck : 2 * (4 * C.c + 7 + (C.c + 2) * C.k) + 10 ≤ 2 * B := by
              have h2c : 4 * (C.c + 1) ≤ 2 ^ (C.c + 3) := by
                have hgen : ∀ n : ℕ, 4 * (n + 1) ≤ 2 ^ (n + 3) := fun n => by
                  induction n with
                  | zero => norm_num
                  | succ n ihn =>
                    have : 2 ^ (n + 1 + 3) = 2 * 2 ^ (n + 3) := by ring
                    omega
                exact hgen C.c
              have h2cB : 2 ^ (C.c + 3) ≤ 2 ^ (C.c + 3) * (ℓ + 1) ^ (C.c + 2) :=
                Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
              have hck_le : (C.c + 2) * C.k ≤ (C.c + 3) * C.k :=
                Nat.mul_le_mul_right C.k (by omega)
              have hB_ge : 2 ^ (C.c + 3) * (ℓ + 1) ^ (C.c + 2) + C.c + (C.c + 3) * C.k + 10 ≤ B := by
                dsimp only [B]; omega
              omega
            omega
          rw [hq]
          have htot := rIn_trans hst hrec
          have hbd_mul : 17 * B + (q + 1) * (17 * B) ≤ (2 * q + 1) * (17 * B) := by nlinarith
          exact rIn_mono htot (by omega)
        · have hq1 : 1 ≤ q := by omega
          have hrep : List.replicate lCur () = () :: () :: List.replicate (2 * (q - 1) + 1) () := by
            have : lCur = 2 * (q - 1) + 1 + 2 := by omega
            rw [this, List.replicate_succ, List.replicate_succ]
          let sU0 := mkUParams ℓ m nLo nHi Tcur
          have hstep1 : C.N.step
              (C.cfgV .checkPow2 C.initV empO sB
                (update sU0 .lCur (() :: () :: List.replicate (2 * (q - 1) + 1) ())) C.empF C.empG) =
              some (C.cfgV .checkPow2b (C.setOpt C.initV (some none)) empO sB
                (update sU0 .lCur (() :: List.replicate (2 * (q - 1) + 1) ())) C.empF C.empG) := by
            rw [step_ctrl]
            simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
              update_idem]; rfl
          have hstep2 : C.N.step
              (C.cfgV .checkPow2b (C.setOpt C.initV (some none)) empO sB
                (update sU0 .lCur (() :: List.replicate (2 * (q - 1) + 1) ())) C.empF C.empG) =
              some (C.cfgV .halveL (C.setOpt C.initV (some none)) empO sB
                (update (update sU0 .lCur (List.replicate (2 * (q - 1) + 1) ()))
                  .uTmp (List.replicate 1 ())) C.empF C.empG) := by
            rw [step_ctrl]
            simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
              update_idem]; rfl
          have hodd := C.halveL_odd_run (C.setOpt C.initV (some none)) empO sB sU0 C.empF C.empG (q - 1) 1
          simp only [setOpt_setOpt, hvi, show q - 1 + 1 = q from by omega] at hodd
          have hclr := C.clearAux_from_run 0 (by omega) C.initV empO sB
            (update (update sU0 .lCur []) .uTmp (List.replicate q ())) hsB_out
          simp only [show (0 : ℕ) < 27 from by omega, dite_true, ↓reduceIte, hsB_x,
            List.length_nil, mul_zero, add_zero] at hclr
          have hql : q ≤ ℓ := by
            have : lCur ≤ ℓ := le_trans (Nat.le_mul_of_pos_left lCur (Nat.two_pow_pos _)) hmul_le
            omega
          have haux := haux_bound m nLo nHi Tcur q hm_B hnlo_B hnhi_B hT_B hql
          rw [hrep]
          have htot := rIn_step_trans hstep1 (rIn_step_trans hstep2 (rIn_trans hodd hclr))
          have hq_B : q ≤ B := by omega
          have h17 : 2 * q + 2 * ℓ ≤ (lCur + 1) * (17 * B) := by nlinarith
          have hstep_b : 2 * (q - 1) + 2 ≤ 2 * q := by omega
          have haux' : C.auxLenSum empO sB
              (update (update sU0 .lCur []) .uTmp (List.replicate q ())) ≤
              y.length + r_f.length + 2 * ℓ + 4 * B := haux
          exact rIn_mono htot (by omega)
  have hne_all : ∀ e, ℓ ≠ 2 ^ e := by
    intro e he; apply hnot
    rw [he, Nat.log_pow (by omega)]
  have hnp := hnonpow ℓ 0 hne_all (by simp) (by simp)
  have hsU_eq : update
      (mkUParams ℓ (2 ^ ((C.c + 1) * 0 + 1)) (2 ^ ((C.c + 2) * 0 + 1))
        (2 ^ ((C.c + 2) * 0 + (C.c + 3))) (2 ^ ((C.c + 2 + (C.c + 2) * C.k) * 0) * T0))
      .lCur (List.replicate ℓ ()) =
      update (mkUParams ℓ 2 2 (2 ^ (C.c + 3)) T0) .lCur (List.replicate ℓ ()) := by
    simp
  rw [hsU_eq] at hnp
  have htot := rIn_trans hinit hnp
  have hnhi0_B : 2 ^ (C.c + 3) ≤ B := by
    have h1 : 1 ≤ (ℓ + 1) ^ (C.c + 2) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ (C.c + 3) ≤ 2 ^ (C.c + 3) * (ℓ + 1) ^ (C.c + 2) := Nat.le_mul_of_pos_right _ h1
    omega
  have ht0_B : T0 ≤ B := by
    have h1 : T0 ≤ (ampTPoly C.c C.k).eval (ℓ + 1) := by
      simp only [T0, ampTPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, ← pow_mul]
      have h4 : 4 * 2 ^ ((C.c + 3) * C.k) = 2 ^ (2 + (C.c + 3) * C.k) := by
        rw [pow_add]; norm_num
      rw [← h4]
      exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    omega
  have hbd_init :
      3 * (2 ^ (C.c + 3) - 1) + 2 * (C.c + 3) +
        (3 * (2 ^ (2 + (C.c + 3) * C.k) - 1) + 2 * (2 + (C.c + 3) * C.k)) + 1 ≤
      8 * B := by
    have h1 : 2 ^ (C.c + 3) - 1 ≤ B := le_trans (Nat.sub_le _ _) hnhi0_B
    have h2 : 2 ^ (2 + (C.c + 3) * C.k) - 1 ≤ B := le_trans (Nat.sub_le _ _) ht0_B
    have hB_ge : C.c + (C.c + 3) * C.k + 10 ≤ B := by dsimp only [B]; omega
    omega
  have h8_le : 8 * B ≤ 8 * (ℓ + 1) * B := by nlinarith
  have h17_le : (ℓ + 1) * (17 * B) = 17 * (ℓ + 1) * B := by ring
  have h25 : 8 * (ℓ + 1) * B + 17 * (ℓ + 1) * B = 25 * (ℓ + 1) * B := by ring
  have htot_bd :
      3 * (2 ^ (C.c + 3) - 1) + 2 * (C.c + 3) +
        (3 * (2 ^ (2 + (C.c + 3) * C.k) - 1) + 2 * (2 + (C.c + 3) * C.k)) + 1 +
        ((ℓ + 1) * (17 * B) + y.length + r_f.length + 5 * B + 40) ≤
      25 * (ℓ + 1) * B + y.length + r_f.length + 5 * B + 50 := by omega
  exact rIn_mono htot htot_bd
/- ## Phase 2b: Setup `cMax = coins_g.eval nHi` and `nSpan = nHi - nLo` -/
def mkULoop (ℓ m nLo nSpan T cMax : ℕ) : AuxUnit → List Unit
  | .lStk => List.replicate ℓ ()
  | .mStk => List.replicate m ()
  | .nLoStk => List.replicate nLo ()
  | .nHiStk => List.replicate nSpan ()
  | .tStk => List.replicate T ()
  | .cMaxStk => List.replicate cMax ()
  | _ => []
lemma setup_cMax_nSpan_run (ℓ m nLo nHi T : ℕ) (hle : nLo ≤ nHi) (sB : AuxBool → List Bool) :
    let cMax := C.coins_g.eval nHi
    rIn C.N
      (C.cfgV .copyNHiToArg C.initV empO sB (mkUParams ℓ m nLo nHi T) C.empF C.empG)
      (C.cfgV .tryAllT C.initV empO sB (mkULoop ℓ m nLo (nHi - nLo) T cMax) C.empF C.empG)
      (4 * nHi + 2 * nLo + cMax + (C.D + 1) * (C.coins_g.eval (nHi + 1) * (3 * nHi + 4) + 5) + 20) := by
  let sU0 := mkUParams ℓ m nLo nHi T
  have hvi : C.setOpt C.initV none = C.initV := rfl
  have hcp := C.copyUnit_run (q := .copyNHiToArg) (next := .restNHi)
    (src := .nHiStk) (dst := .pArg) (tmp := .uTmp) (by decide) (by decide) (by decide) rfl
    C.initV empO sB sU0 C.empF C.empG (List.replicate nHi ()) [] []
  simp only [List.length_replicate, List.append_nil, hvi] at hcp
  have hs0 : update (update (update sU0 .nHiStk (List.replicate nHi ()))
      .pArg []) .uTmp [] = sU0 := by funext k; cases k <;> simp [sU0, mkUParams, update]
  rw [hs0] at hcp
  let sU1 := update sU0 .pArg (List.replicate nHi ())
  have hrest : ∀ (a b : ℕ) (v : C.σN),
      rIn C.N
        (C.cfgV .restNHi v empO sB
          (update (update sU1 .nHiStk (List.replicate b ()))
            .uTmp (List.replicate a ())) C.empF C.empG)
        (C.cfgV (.polyAdd ⟨0, Nat.zero_lt_succ _⟩) (none, v.2.1, false, v.2.2.2.1, v.2.2.2.2)
          empO sB (update (update sU1 .nHiStk (List.replicate (a + b) ())) .uTmp [])
          C.empF C.empG)
        (a + 1) := by
    intro a; induction a with
    | zero =>
      intro b v
      have hstep : C.N.step
          (C.cfgV .restNHi v empO sB
            (update (update sU1 .nHiStk (List.replicate b ())) .uTmp [])
            C.empF C.empG) =
          some (C.cfgV (.polyAdd ⟨0, Nat.zero_lt_succ _⟩) (none, v.2.1, false, v.2.2.2.1, v.2.2.2.2)
            empO sB (update (update sU1 .nHiStk (List.replicate b ())) .uTmp [])
            C.empF C.empG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, List.head?_nil, List.tail_nil, setOpt, cfgV,
          update_idem]; rfl
      simpa using rIn_step hstep
    | succ a ih =>
      intro b v
      have hstep : C.N.step
          (C.cfgV .restNHi v empO sB
            (update (update sU1 .nHiStk (List.replicate b ()))
              .uTmp (() :: List.replicate a ())) C.empF C.empG) =
          some (C.cfgV .restNHi (C.setOpt v (some none)) empO sB
            (update (update sU1 .nHiStk (List.replicate (b + 1) ()))
              .uTmp (List.replicate a ())) C.empF C.empG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
          List.replicate_succ]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk empO sB f C.empF C.empG)
        funext k; cases k <;> simp [update]
      have hrec := ih (b + 1) (C.setOpt v (some none))
      have har : a + (b + 1) = a + 1 + b := by omega
      rw [har] at hrec
      simpa [List.replicate_succ, setOpt] using rIn_step_trans hstep hrec
  have hr := hrest nHi 0 C.initV
  simp only [add_zero] at hr
  have hr_lhs : update (update sU1 .nHiStk (List.replicate 0 ()))
      .uTmp (List.replicate nHi ()) =
      update (update (update sU0 .nHiStk [])
        .pArg (List.replicate nHi ())) .uTmp (List.replicate nHi ()) := by
    funext k; cases k <;> simp [sU1, sU0, mkUParams, update]
  have hr_rhs : update (update sU1 .nHiStk (List.replicate nHi ())) .uTmp [] = sU1 := by
    funext k; cases k <;> simp [sU1, sU0, mkUParams, update]
  rw [hr_lhs, hr_rhs] at hr
  have hpoly := C.polyEval_run 0 false C.Mf.tm.initialState C.Mg.tm.initialState empO sB sU1
    C.empF C.empG nHi (by simp [sU1, update]) (by simp [sU1, sU0, mkUParams, update])
    (by simp [sU1, sU0, mkUParams, update]) (by simp [sU1, sU0, mkUParams, update])
  let cMax := C.coins_g.eval nHi
  let sU2 := update sU1 .pAcc (List.replicate cMax ())
  have hpd : C.N.step (C.cfgV .polyDone C.initV empO sB sU2 C.empF C.empG) =
      some (C.cfgV .moveAccToCMax C.initV empO sB sU2 C.empF C.empG) := by
    rw [step_ctrl]; simp [ctrlStmt, TM2.stepAux, initV, cfgV]; rfl
  have hmov := C.moveUnit_run (q := .moveAccToCMax) (next := .clearPArgMax)
    (src := .pAcc) (dst := .cMaxStk) (by decide) rfl
    C.initV empO sB sU1 C.empF C.empG (List.replicate cMax ()) []
  simp only [List.length_replicate, List.append_nil, hvi] at hmov
  have hmov_lhs : update (update sU1 .pAcc (List.replicate cMax ())) .cMaxStk [] = sU2 := by
    funext k; cases k <;> simp [sU2, sU1, sU0, mkUParams, update]
  rw [hmov_lhs] at hmov
  let sU3 := update sU0 .cMaxStk (List.replicate cMax ())
  have hclr := C.drainUnit_run (q := .clearPArgMax) (next := .subNLo) (u := .pArg) rfl
    C.initV empO sB sU3 C.empF C.empG (List.replicate nHi ())
  simp only [List.length_replicate, hvi] at hclr
  have hclr_lhs : update sU3 .pArg (List.replicate nHi ()) =
      update (update sU1 .pAcc []) .cMaxStk (List.replicate cMax ()) := by
    funext k; cases k <;> simp [sU3, sU1, sU0, mkUParams, update]
  have hclr_rhs : update sU3 .pArg [] = sU3 := by
    funext k; cases k <;> simp [sU3, sU0, mkUParams, update]
  rw [hclr_lhs, hclr_rhs] at hclr
  have hsub : ∀ (a b d : ℕ) (v : C.σN),
      rIn C.N
        (C.cfgV .subNLo v empO sB
          (update (update (update sU3 .nLoStk (List.replicate a ()))
            .uTmp (List.replicate b ())) .nHiStk (List.replicate (a + d) ())) C.empF C.empG)
        (C.cfgV .restNLoSub (C.setOpt v none) empO sB
          (update (update (update sU3 .nLoStk [])
            .uTmp (List.replicate (a + b) ())) .nHiStk (List.replicate d ())) C.empF C.empG)
        (a + 1) := by
    intro a; induction a with
    | zero =>
      intro b d v
      have hstep : C.N.step
          (C.cfgV .subNLo v empO sB
            (update (update (update sU3 .nLoStk [])
              .uTmp (List.replicate b ())) .nHiStk (List.replicate d ())) C.empF C.empG) =
          some (C.cfgV .restNLoSub (C.setOpt v none) empO sB
            (update (update (update sU3 .nLoStk [])
              .uTmp (List.replicate b ())) .nHiStk (List.replicate d ())) C.empF C.empG) := by
        rw [step_ctrl]
        have hsrc : update (update (update sU3 .nLoStk [])
            .uTmp (List.replicate b ())) .nHiStk (List.replicate d ()) .nLoStk = [] := by
          simp [update]
        simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk empO sB f C.empF C.empG)
        funext k; cases k <;> simp [update]
      simpa using rIn_step hstep
    | succ a ih =>
      intro b d v
      have hrep : List.replicate (a + 1 + d) () = () :: List.replicate (a + d) () := by
        have : a + 1 + d = a + d + 1 := by omega
        rw [this, List.replicate_succ]
      have hstep : C.N.step
          (C.cfgV .subNLo v empO sB
            (update (update (update sU3 .nLoStk (() :: List.replicate a ()))
              .uTmp (List.replicate b ())) .nHiStk (() :: List.replicate (a + d) ())) C.empF C.empG) =
          some (C.cfgV .subNLo (C.setOpt v (some none)) empO sB
            (update (update (update sU3 .nLoStk (List.replicate a ()))
              .uTmp (List.replicate (b + 1) ())) .nHiStk (List.replicate (a + d) ())) C.empF C.empG) := by
        rw [step_ctrl]
        have hsrc : update (update (update sU3 .nLoStk (() :: List.replicate a ()))
            .uTmp (List.replicate b ())) .nHiStk (() :: List.replicate (a + d) ()) .nLoStk =
            () :: List.replicate a () := by simp [update]
        simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV,
          List.replicate_succ]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk empO sB f C.empF C.empG)
        funext k; cases k <;> simp [update]
      have hrec := ih (b + 1) d (C.setOpt v (some none))
      simp only [setOpt_setOpt] at hrec
      have har : a + (b + 1) = a + 1 + b := by omega
      rw [har] at hrec
      rw [List.replicate_succ, hrep]
      exact rIn_step_trans hstep hrec
  have hsub0 := hsub nLo 0 (nHi - nLo) C.initV
  simp only [add_zero, hvi, List.replicate_zero, show nLo + (nHi - nLo) = nHi from by omega] at hsub0
  have hsub_lhs : update (update (update sU3 .nLoStk (List.replicate nLo ()))
      .uTmp []) .nHiStk (List.replicate nHi ()) = sU3 := by
    funext k; cases k <;> simp [sU3, sU0, mkUParams, update]
  rw [hsub_lhs] at hsub0
  let sU4 := mkULoop ℓ m nLo (nHi - nLo) T cMax
  have hrst := C.moveUnit_run (q := .restNLoSub) (next := .tryAllT)
    (src := .uTmp) (dst := .nLoStk) (by decide) rfl
    C.initV empO sB sU4 C.empF C.empG (List.replicate nLo ()) []
  simp only [List.length_replicate, List.append_nil, hvi] at hrst
  have hrst_lhs : update (update sU4 .uTmp (List.replicate nLo ())) .nLoStk [] =
      update (update (update sU3 .nLoStk [])
        .uTmp (List.replicate nLo ())) .nHiStk (List.replicate (nHi - nLo) ()) := by
    funext k; cases k <;> simp [sU4, sU3, sU0, mkULoop, mkUParams, update]
  have hrst_rhs : update (update sU4 .uTmp []) .nLoStk (List.replicate nLo ()) = sU4 := by
    funext k; cases k <;> simp [sU4, mkULoop, update]
  rw [hrst_lhs, hrst_rhs] at hrst
  have htot := rIn_trans hcp (rIn_trans hr (rIn_trans hpoly (rIn_step_trans hpd
    (rIn_trans hmov (rIn_trans hclr (rIn_trans hsub0 hrst))))))
  exact rIn_mono htot (by omega)
/- ## List & Polynomial monotonicity helpers for Phases 3–5 -/
lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)
lemma encList_append (l₁ l₂ : List (List Bool)) :
    encList (l₁ ++ l₂) = encList l₁ ++ encList l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a tl ih => simp [encList, ih, List.append_assoc]
lemma buildY_split (f : List Bool → List Bool) (y w : List Bool) (ℓ jCur jRem : ℕ) :
    buildY f y w ℓ (jCur + 1 + jRem) jCur =
      encList ((List.range jCur).map fun i => f ((w.drop (i * ℓ)).take ℓ)) ++
      delimit y ++
      encList ((List.range jRem).map fun i => f (((w.drop ((jCur + 1) * ℓ)).drop (i * ℓ)).take ℓ)) := by
  unfold buildY
  rw [List.range_add, List.range_add, List.map_append, List.map_append, encList_append, encList_append]
  congr 1
  · congr 1
    · congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      have hne : i ≠ jCur := by omega
      simp [hne]
    · simp [List.range_one, encList]
  · congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    have hne : jCur + 1 + i ≠ jCur := by omega
    simp only [hne, ↓reduceIte, List.drop_drop]
    have hmul : (jCur + 1) * ℓ + i * ℓ = (jCur + 1 + i) * ℓ := by ring
    rw [hmul]
def fOutMax (ℓ : ℕ) : ℕ := ℓ + tmMaxPush C.Mf.tm * C.Mf.time.eval ℓ
def gOutMax (L : ℕ) : ℕ := L + tmMaxPush C.Mg.tm * C.Mg.time.eval L
lemma f_len_le_fOutMax (x : List Bool) {ℓ : ℕ} (hx : x.length ≤ ℓ) :
    (C.f x).length ≤ C.fOutMax ℓ := by
  have h1 := tm2_output_length_le C.Mf x
  dsimp only [id_eq] at h1
  have h2 : C.Mf.time.eval x.length ≤ C.Mf.time.eval ℓ := poly_eval_mono C.Mf.time hx
  have h3 : tmMaxPush C.Mf.tm * C.Mf.time.eval x.length ≤ tmMaxPush C.Mf.tm * C.Mf.time.eval ℓ :=
    Nat.mul_le_mul_left _ h2
  dsimp only [fOutMax]; omega
lemma runMf_on_blk (v : C.σN) (ret : Fin 3) (sO sB sU subG) (x : List Bool) :
    rIn C.N
      ⟨some (Sum.inr (Sum.inl C.Mf.tm.main)),
        (v.1, ret, v.2.2.1, C.Mf.tm.initialState, v.2.2.2.2),
        C.mkStk sO sB sU
          (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
            (x.map C.Mf.inputAlphabet.invFun)) subG⟩
      (C.cfgV (C.mfRetTarget ret) (v.1, ret, v.2.2.1, C.Mf.tm.initialState, v.2.2.2.2) sO sB sU
        (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
          ((C.f x).map C.Mf.outputAlphabet.invFun)) subG)
      (C.Mf.time.eval x.length) := by
  obtain ⟨⟨n, hn⟩, htime⟩ := C.Mf.outputsFun x
  have hinit : initList C.Mf.tm (x.map C.Mf.inputAlphabet.invFun) =
      ⟨some C.Mf.tm.main, C.Mf.tm.initialState,
        @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
          (x.map C.Mf.inputAlphabet.invFun)⟩ := by
    unfold initList; congr 1
    funext k; letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK
    by_cases h : k = C.Mf.tm.k₀
    · subst h; simp [update]
    · simp [update, empF, h]
  have hhalt : haltList C.Mf.tm ((C.f x).map C.Mf.outputAlphabet.invFun) =
      ⟨none, C.Mf.tm.initialState,
        @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
          ((C.f x).map C.Mf.outputAlphabet.invFun)⟩ := by
    unfold haltList; congr 1
    funext k; letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK
    by_cases h : k = C.Mf.tm.k₁
    · subst h; simp [update]
    · simp [update, empF, h]
  have hn' : (Option.bind · C.Mf.tm.step)^[n]
      (some ⟨some C.Mf.tm.main, C.Mf.tm.initialState,
        @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
          (x.map C.Mf.inputAlphabet.invFun)⟩) =
      some ⟨none, C.Mf.tm.initialState,
        @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
          ((C.f x).map C.Mf.outputAlphabet.invFun)⟩ := by
    rw [← hinit, ← hhalt]; exact hn
  exact rIn_mono (C.iterate_liftF_to_halt n C.Mf.tm.main v.1 ret v.2.2.1
    C.Mf.tm.initialState C.Mf.tm.initialState v.2.2.2.2 sO sB sU _ _ subG hn') htime
lemma runMg_on_inp (v : C.σN) (sO sB sU subF) (p : ℕ × List Bool × List Bool) :
    rIn C.N
      ⟨some (Sum.inr (Sum.inr C.Mg.tm.main)),
        (v.1, v.2.1, v.2.2.1, v.2.2.2.1, C.Mg.tm.initialState),
        C.mkStk sO sB sU subF
          (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₀
            ((enc p).map C.Mg.inputAlphabet.invFun))⟩
      (C.cfgV .copyJCurSkip (v.1, v.2.1, v.2.2.1, v.2.2.2.1, C.Mg.tm.initialState) sO sB sU subF
        (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
          ((C.invert_g p).map C.Mg.outputAlphabet.invFun)))
      (C.Mg.time.eval (enc p).length) := by
  obtain ⟨⟨n, hn⟩, htime⟩ := C.Mg.outputsFun p
  have hinit : initList C.Mg.tm ((enc p).map C.Mg.inputAlphabet.invFun) =
      ⟨some C.Mg.tm.main, C.Mg.tm.initialState,
        @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₀
          ((enc p).map C.Mg.inputAlphabet.invFun)⟩ := by
    unfold initList; congr 1
    funext k; letI : DecidableEq C.Mg.tm.K := C.Mg.tm.decidableEqK
    by_cases h : k = C.Mg.tm.k₀
    · subst h; simp [update]
    · simp [update, empG, h]
  have hhalt : haltList C.Mg.tm ((C.invert_g p).map C.Mg.outputAlphabet.invFun) =
      ⟨none, C.Mg.tm.initialState,
        @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
          ((C.invert_g p).map C.Mg.outputAlphabet.invFun)⟩ := by
    unfold haltList; congr 1
    funext k; letI : DecidableEq C.Mg.tm.K := C.Mg.tm.decidableEqK
    by_cases h : k = C.Mg.tm.k₁
    · subst h; simp [update]
    · simp [update, empG, h]
  have hn' : (Option.bind · C.Mg.tm.step)^[n]
      (some ⟨some C.Mg.tm.main, C.Mg.tm.initialState,
        @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₀
          ((enc p).map C.Mg.inputAlphabet.invFun)⟩) =
      some ⟨none, C.Mg.tm.initialState,
        @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
          ((C.invert_g p).map C.Mg.outputAlphabet.invFun)⟩ := by
    rw [← hinit, ← hhalt]; exact hn
  exact rIn_mono (C.iterate_liftG_to_halt n C.Mg.tm.main v.1 v.2.1 v.2.2.1
    v.2.2.2.1 C.Mg.tm.initialState C.Mg.tm.initialState sO sB sU subF _ _ hn') htime
/- ## Phase 5a: `pushN`, `iBefore`, `emitY`, `iAfter`, `restW`, `pushRG`, `loadMg` -/
lemma pushN_run (v : C.σN) (sO sB sU) (nCur : ℕ)
    (hN : sU .nCurStk = List.replicate nCur ()) (hT : sU .uTmp = [])
    (hMg : sO .mgInRev = []) :
    rIn C.N
      (C.cfgV .pushN v sO sB sU C.empF C.empG)
      (C.cfgV .copyJCurToICnt (C.setOpt v none)
        (update sO .mgInRev (none :: List.replicate nCur (some true))) sB sU C.empF C.empG)
      (2 * nCur + 2) := by
  have hloop : ∀ (a b : ℕ) (acc : List (Option Bool)) (v' : C.σN),
      rIn C.N
        (C.cfgV .pushN v' (update sO .mgInRev acc) sB
          (update (update sU .nCurStk (List.replicate a ()))
            .uTmp (List.replicate b ())) C.empF C.empG)
        (C.cfgV .restNPush (C.setOpt v' none)
          (update sO .mgInRev (none :: List.replicate a (some true) ++ acc)) sB
          (update (update sU .nCurStk [])
            .uTmp (List.replicate (a + b) ())) C.empF C.empG)
        (a + 1) := by
    intro a; induction a with
    | zero =>
      intro b acc v'
      have hstep : C.N.step
          (C.cfgV .pushN v' (update sO .mgInRev acc) sB
            (update (update sU .nCurStk []) .uTmp (List.replicate b ()))
            C.empF C.empG) =
          some (C.cfgV .restNPush (C.setOpt v' none)
            (update sO .mgInRev (none :: acc)) sB
            (update (update sU .nCurStk []) .uTmp (List.replicate b ()))
            C.empF C.empG) := by
        rw [step_ctrl]
        have hsrc : update (update sU .nCurStk []) .uTmp (List.replicate b ()) .nCurStk = [] := by
          simp [update]
        simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV,
          update_idem]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk _ sB f C.empF C.empG)
        funext k; cases k <;> simp [update]
      simpa using rIn_step hstep
    | succ a ih =>
      intro b acc v'
      have hstep : C.N.step
          (C.cfgV .pushN v' (update sO .mgInRev acc) sB
            (update (update sU .nCurStk (() :: List.replicate a ()))
              .uTmp (List.replicate b ())) C.empF C.empG) =
          some (C.cfgV .pushN (C.setOpt v' (some none))
            (update sO .mgInRev (some true :: acc)) sB
            (update (update sU .nCurStk (List.replicate a ()))
              .uTmp (List.replicate (b + 1) ())) C.empF C.empG) := by
        rw [step_ctrl]
        have hsrc : update (update sU .nCurStk (() :: List.replicate a ()))
            .uTmp (List.replicate b ()) .nCurStk = () :: List.replicate a () := by
          simp [update]
        simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV,
          List.replicate_succ, update_idem]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk _ sB f C.empF C.empG)
        funext k; cases k <;> simp [update]
      have hrec := ih (b + 1) (some true :: acc) (C.setOpt v' (some none))
      simp only [setOpt_setOpt] at hrec
      have har : a + (b + 1) = a + 1 + b := by omega
      have hrep : none :: List.replicate a (some true) ++ some true :: acc =
          none :: List.replicate (a + 1) (some true) ++ acc := by
        rw [List.cons_append, List.cons_append, List.replicate_succ', List.append_assoc]; rfl
      rw [har, hrep] at hrec
      rw [List.replicate_succ]
      exact rIn_step_trans hstep hrec
  have h1 := hloop nCur 0 [] v
  simp only [add_zero, List.append_nil, List.replicate_zero] at h1
  have hsO0 : update sO .mgInRev [] = sO := by
    funext k; cases k <;> simp [update, hMg]
  have hsU0 : update (update sU .nCurStk (List.replicate nCur ())) .uTmp [] = sU := by
    funext k; cases k <;> simp [update, hN, hT]
  rw [hsO0, hsU0] at h1
  have h2 := C.moveUnit_run (q := .restNPush) (next := .copyJCurToICnt)
    (src := .uTmp) (dst := .nCurStk) (by decide) rfl
    (C.setOpt v none) (update sO .mgInRev (none :: List.replicate nCur (some true)))
    sB sU C.empF C.empG (List.replicate nCur ()) []
  simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at h2
  have hsU1 : update (update sU .uTmp (List.replicate nCur ())) .nCurStk [] =
      update (update sU .nCurStk []) .uTmp (List.replicate nCur ()) := by
    funext k; cases k <;> simp [update]
  have hsU2 : update (update sU .uTmp []) .nCurStk (List.replicate nCur ()) = sU := by
    funext k; cases k <;> simp [update, hN, hT]
  rw [hsU1, hsU2] at h2
  exact rIn_mono (rIn_trans h1 h2) (by omega)
lemma afterMfDelimit_run {q next : CtrlΛI C.c C.k C.D}
    (hm : C.ctrlStmt q =
      .pop (C.kF C.Mf.tm.k₁) (fun s o => C.setOpt s (o.map fun g => some (C.Mf.outputAlphabet g)))
        (.branch (fun s => s.1.isSome)
          (.push (C.kO .mgInRev) (fun _ => some true)
            (.push (C.kO .mgInRev) (fun s => some (s.1 == some (some true)))
              (.goto fun _ => Sum.inl q)))
          (.push (C.kO .mgInRev) (fun _ => some false) (.goto fun _ => Sum.inl next))))
    (v : C.σN) (sO sB sU) (out : List Bool) (acc : List (Option Bool)) :
    rIn C.N
      (C.cfgV q v (update sO .mgInRev acc) sB sU
        (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
          (out.map C.Mf.outputAlphabet.invFun)) C.empG)
      (C.cfgV next (C.setOpt v none)
        (update sO .mgInRev (((delimit out).map some).reverse ++ acc)) sB sU
        C.empF C.empG)
      (out.length + 1) := by
  induction out generalizing v acc with
  | nil =>
    have hstep : C.N.step
        (C.cfgV q v (update sO .mgInRev acc) sB sU
          (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁ []) C.empG) =
        some (C.cfgV next (C.setOpt v none)
          (update sO .mgInRev (some false :: acc)) sB sU C.empF C.empG) := by
      rw [step_ctrl, hm]
      have hsrc : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁ [] C.Mf.tm.k₁ = [] := by
        letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK; exact update_self _ _ _
      simp [TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV, update_idem]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk _ sB sU f C.empG)
      funext k; letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK
      by_cases hk : k = C.Mf.tm.k₁
      · subst hk; simp [update, empF]
      · simp [update, empF, hk]
    simpa [delimit] using rIn_step hstep
  | cons b tl ih =>
    have hstep : C.N.step
        (C.cfgV q v (update sO .mgInRev acc) sB sU
          (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
            (C.Mf.outputAlphabet.invFun b :: tl.map C.Mf.outputAlphabet.invFun)) C.empG) =
        some (C.cfgV q (C.setOpt v (some (some b)))
          (update sO .mgInRev (some b :: some true :: acc)) sB sU
          (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
            (tl.map C.Mf.outputAlphabet.invFun)) C.empG) := by
      rw [step_ctrl, hm]
      have hsrc : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
          (C.Mf.outputAlphabet.invFun b :: tl.map C.Mf.outputAlphabet.invFun) C.Mf.tm.k₁ =
          C.Mf.outputAlphabet.invFun b :: tl.map C.Mf.outputAlphabet.invFun := by
        letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK; exact update_self _ _ _
      cases b <;> (simp [TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV,
        update_idem]; rfl)
    have hrec := ih (C.setOpt v (some (some b))) (some b :: some true :: acc)
    simp only [setOpt_setOpt] at hrec
    have hdel : ((delimit tl).map some).reverse ++ some b :: some true :: acc =
        ((delimit (b :: tl)).map some).reverse ++ acc := by
      simp [delimit, List.reverse_append, List.append_assoc]
    rw [hdel] at hrec
    simpa [List.map_cons] using rIn_step_trans hstep hrec
lemma loadBlockW_run {qLoad qRest : CtrlΛI C.c C.k C.D}
    (hm : C.ctrlStmt qLoad =
      .pop (C.kU .lStk) (fun s o => C.setOpt s (o.map fun _ => none))
        (.branch (fun s => s.1.isSome)
          (.push (C.kU .uTmp) (fun _ => ())
            (.pop (C.kB .wStk) (fun s o => C.setOpt s (o.map some))
              (.branch (fun s => s.1.isSome)
                (.push (C.kB .wTmp) (fun s => s.1 == some (some true))
                  (.push (C.kB .blkRev) (fun s => s.1 == some (some true))
                    (.goto fun _ => Sum.inl qLoad)))
                (.goto fun _ => Sum.inl qLoad))))
          (.goto fun _ => Sum.inl qRest)))
    (v : C.σN) (sO sB sU) (n b : ℕ) (wRem wPre blk : List Bool) :
    rIn C.N
      (C.cfgV qLoad v sO
        (update (update (update sB .wStk wRem) .wTmp wPre) .blkRev blk)
        (update (update sU .lStk (List.replicate n ())) .uTmp (List.replicate b ()))
        C.empF C.empG)
      (C.cfgV qRest (C.setOpt v none) sO
        (update (update (update sB .wStk (wRem.drop n))
          .wTmp ((wRem.take n).reverse ++ wPre)) .blkRev ((wRem.take n).reverse ++ blk))
        (update (update sU .lStk []) .uTmp (List.replicate (n + b) ()))
        C.empF C.empG)
      (n + 1) := by
  induction n generalizing v b wRem wPre blk with
  | zero =>
    have hstep : C.N.step
        (C.cfgV qLoad v sO
          (update (update (update sB .wStk wRem) .wTmp wPre) .blkRev blk)
          (update (update sU .lStk []) .uTmp (List.replicate b ()))
          C.empF C.empG) =
        some (C.cfgV qRest (C.setOpt v none) sO
          (update (update (update sB .wStk wRem) .wTmp wPre) .blkRev blk)
          (update (update sU .lStk []) .uTmp (List.replicate b ()))
          C.empF C.empG) := by
      rw [step_ctrl, hm]
      have hsrc : update (update sU .lStk []) .uTmp (List.replicate b ()) .lStk = [] := by
        simp [update]
      simp [TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk sO _ f C.empF C.empG)
      funext k; cases k <;> simp [update]
    simpa using rIn_step hstep
  | succ n ih =>
    cases wRem with
    | nil =>
      have hstep : C.N.step
          (C.cfgV qLoad v sO
            (update (update (update sB .wStk []) .wTmp wPre) .blkRev blk)
            (update (update sU .lStk (() :: List.replicate n ()))
              .uTmp (List.replicate b ())) C.empF C.empG) =
          some (C.cfgV qLoad (C.setOpt v none) sO
            (update (update (update sB .wStk []) .wTmp wPre) .blkRev blk)
            (update (update sU .lStk (List.replicate n ()))
              .uTmp (List.replicate (b + 1) ())) C.empF C.empG) := by
        rw [step_ctrl, hm]
        have hsrcU : update (update sU .lStk (() :: List.replicate n ()))
            .uTmp (List.replicate b ()) .lStk = () :: List.replicate n () := by simp [update]
        have hsrcB : update (update (update sB .wStk []) .wTmp wPre)
            .blkRev blk .wStk = [] := by simp [update]
        simp [TM2.stepAux, hsrcU, hsrcB, List.head?_cons, List.tail_cons, List.head?_nil,
          List.tail_nil, setOpt, cfgV, List.replicate_succ]
        congr 1; congr 1; congr 1
        · funext k; cases k <;> simp [update]
        · funext k; cases k <;> simp [update]
      have hrec := ih (C.setOpt v none) (b + 1) [] wPre blk
      simp only [setOpt_setOpt, List.drop_nil, List.take_nil, List.reverse_nil, List.nil_append] at hrec
      have har : n + (b + 1) = n + 1 + b := by omega
      rw [har] at hrec
      simpa [List.replicate_succ, List.drop_nil, List.take_nil] using rIn_step_trans hstep hrec
    | cons a tl =>
      have hstep : C.N.step
          (C.cfgV qLoad v sO
            (update (update (update sB .wStk (a :: tl)) .wTmp wPre) .blkRev blk)
            (update (update sU .lStk (() :: List.replicate n ()))
              .uTmp (List.replicate b ())) C.empF C.empG) =
          some (C.cfgV qLoad (C.setOpt v (some (some a))) sO
            (update (update (update sB .wStk tl) .wTmp (a :: wPre))
              .blkRev (a :: blk))
            (update (update sU .lStk (List.replicate n ()))
              .uTmp (List.replicate (b + 1) ())) C.empF C.empG) := by
        rw [step_ctrl, hm]
        have hsrcU : update (update sU .lStk (() :: List.replicate n ()))
            .uTmp (List.replicate b ()) .lStk = () :: List.replicate n () := by simp [update]
        have hsrcB : update (update (update sB .wStk (a :: tl)) .wTmp wPre)
            .blkRev blk .wStk = a :: tl := by simp [update]
        cases a <;> (
          simp [TM2.stepAux, hsrcU, hsrcB, List.head?_cons, List.tail_cons, setOpt, cfgV,
            List.replicate_succ]
          congr 1; congr 1; congr 1
          · funext k; cases k <;> simp [update]
          · funext k; cases k <;> simp [update])
      have hrec := ih (C.setOpt v (some (some a))) (b + 1) tl (a :: wPre) (a :: blk)
      simp only [setOpt_setOpt, List.reverse_cons, List.append_assoc] at hrec
      have har : n + (b + 1) = n + 1 + b := by omega
      rw [har] at hrec
      simpa [List.replicate_succ, List.drop_succ_cons, List.take_succ_cons,
        List.reverse_cons, List.append_assoc] using rIn_step_trans hstep hrec
lemma pushBlkToMf_run {q : CtrlΛI C.c C.k C.D} {ret : Fin 3}
    (hm : C.ctrlStmt q =
      .pop (C.kB .blkRev) (fun s o => C.setOpt s (o.map some))
        (.branch (fun s => s.1.isSome)
          (.push (C.kF C.Mf.tm.k₀)
            (fun s => C.Mf.inputAlphabet.invFun (s.1 == some (some true)))
            (.goto fun _ => Sum.inl q))
          (.load (fun s => (s.1, ret, s.2.2.1, C.Mf.tm.initialState, s.2.2.2.2))
            (.goto fun _ => Sum.inr (Sum.inl C.Mf.tm.main)))))
    (v : C.σN) (sO sB sU) (blk acc : List Bool) :
    rIn C.N
      (C.cfgV q v sO (update sB .blkRev blk) sU
        (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
          (acc.map C.Mf.inputAlphabet.invFun)) C.empG)
      ⟨some (Sum.inr (Sum.inl C.Mf.tm.main)),
        (none, ret, v.2.2.1, C.Mf.tm.initialState, v.2.2.2.2),
        C.mkStk sO (update sB .blkRev []) sU
          (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
            ((blk.reverse ++ acc).map C.Mf.inputAlphabet.invFun)) C.empG⟩
      (blk.length + 1) := by
  induction blk generalizing v acc with
  | nil =>
    have hstep : C.N.step
        (C.cfgV q v sO (update sB .blkRev []) sU
          (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
            (acc.map C.Mf.inputAlphabet.invFun)) C.empG) =
        some ⟨some (Sum.inr (Sum.inl C.Mf.tm.main)),
          (none, ret, v.2.2.1, C.Mf.tm.initialState, v.2.2.2.2),
          C.mkStk sO (update sB .blkRev []) sU
            (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
              (acc.map C.Mf.inputAlphabet.invFun)) C.empG⟩ := by
      rw [step_ctrl, hm]
      simp [TM2.stepAux, List.head?_nil, List.tail_nil, setOpt, cfgV, update_idem]; rfl
    simpa using rIn_step hstep
  | cons a tl ih =>
    have hstep : C.N.step
        (C.cfgV q v sO (update sB .blkRev (a :: tl)) sU
          (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
            (acc.map C.Mf.inputAlphabet.invFun)) C.empG) =
        some (C.cfgV q (C.setOpt v (some (some a))) sO (update sB .blkRev tl) sU
          (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
            ((a :: acc).map C.Mf.inputAlphabet.invFun)) C.empG) := by
      rw [step_ctrl, hm]
      have hsrcF : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
          (acc.map C.Mf.inputAlphabet.invFun) C.Mf.tm.k₀ = acc.map C.Mf.inputAlphabet.invFun := by
        letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK; exact update_self _ _ _
      cases a <;> (simp [TM2.stepAux, hsrcF, List.head?_cons, List.tail_cons, setOpt, cfgV,
        update_idem]; rfl)
    have hrec := ih (C.setOpt v (some (some a))) (a :: acc)
    simpa [setOpt, List.reverse_cons, List.append_assoc] using rIn_step_trans hstep hrec
lemma iBlocks_run {qLoop qLoad qRestL qPush qAfter qExit : CtrlΛI C.c C.k C.D} {ret : Fin 3}
    (hmLoop : C.ctrlStmt qLoop =
      .pop (C.kU .iCnt) (fun s o => C.setOpt s (o.map fun _ => none))
        (.branch (fun s => s.1.isSome)
          (.goto fun _ => Sum.inl qLoad) (.goto fun _ => Sum.inl qExit)))
    (hmLoad : C.ctrlStmt qLoad =
      .pop (C.kU .lStk) (fun s o => C.setOpt s (o.map fun _ => none))
        (.branch (fun s => s.1.isSome)
          (.push (C.kU .uTmp) (fun _ => ())
            (.pop (C.kB .wStk) (fun s o => C.setOpt s (o.map some))
              (.branch (fun s => s.1.isSome)
                (.push (C.kB .wTmp) (fun s => s.1 == some (some true))
                  (.push (C.kB .blkRev) (fun s => s.1 == some (some true))
                    (.goto fun _ => Sum.inl qLoad)))
                (.goto fun _ => Sum.inl qLoad))))
          (.goto fun _ => Sum.inl qRestL)))
    (hmRestL : C.ctrlStmt qRestL = C.moveUnitStmt qRestL qPush .uTmp .lStk)
    (hmPush : C.ctrlStmt qPush =
      .pop (C.kB .blkRev) (fun s o => C.setOpt s (o.map some))
        (.branch (fun s => s.1.isSome)
          (.push (C.kF C.Mf.tm.k₀)
            (fun s => C.Mf.inputAlphabet.invFun (s.1 == some (some true)))
            (.goto fun _ => Sum.inl qPush))
          (.load (fun s => (s.1, ret, s.2.2.1, C.Mf.tm.initialState, s.2.2.2.2))
            (.goto fun _ => Sum.inr (Sum.inl C.Mf.tm.main)))))
    (hmAfter : C.ctrlStmt qAfter =
      .pop (C.kF C.Mf.tm.k₁) (fun s o => C.setOpt s (o.map fun g => some (C.Mf.outputAlphabet g)))
        (.branch (fun s => s.1.isSome)
          (.push (C.kO .mgInRev) (fun _ => some true)
            (.push (C.kO .mgInRev) (fun s => some (s.1 == some (some true)))
              (.goto fun _ => Sum.inl qAfter)))
          (.push (C.kO .mgInRev) (fun _ => some false) (.goto fun _ => Sum.inl qLoop))))
    (hret : C.mfRetTarget ret = qAfter)
    (cnt ℓ : ℕ) (v : C.σN) (sO sB sU) (wRem wPre : List Bool) (acc : List (Option Bool))
    (hL : sU .lStk = List.replicate ℓ ()) (hU : sU .uTmp = [])
    (hBlk : sB .blkRev = []) :
    ∃ v', v'.1 = none ∧ v'.2.2.1 = v.2.2.1 ∧ v'.2.2.2.2 = v.2.2.2.2 ∧
      rIn C.N
        (C.cfgV qLoop v (update sO .mgInRev acc)
          (update (update sB .wStk wRem) .wTmp wPre)
          (update sU .iCnt (List.replicate cnt ())) C.empF C.empG)
        (C.cfgV qExit v'
          (update sO .mgInRev
            (((encList ((List.range cnt).map fun i => C.f ((wRem.drop (i * ℓ)).take ℓ))).map some).reverse ++ acc))
          (update (update sB .wStk (wRem.drop (cnt * ℓ)))
            .wTmp ((wRem.take (cnt * ℓ)).reverse ++ wPre))
          (update sU .iCnt []) C.empF C.empG)
        (cnt * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) + 1) := by
  induction cnt generalizing v wRem wPre acc with
  | zero =>
    refine ⟨C.setOpt v none, rfl, rfl, rfl, ?_⟩
    have hstep : C.N.step
        (C.cfgV qLoop v (update sO .mgInRev acc)
          (update (update sB .wStk wRem) .wTmp wPre)
          (update sU .iCnt []) C.empF C.empG) =
        some (C.cfgV qExit (C.setOpt v none) (update sO .mgInRev acc)
          (update (update sB .wStk wRem) .wTmp wPre)
          (update sU .iCnt []) C.empF C.empG) := by
      rw [step_ctrl, hmLoop]
      simp [TM2.stepAux, List.head?_nil, List.tail_nil, setOpt, cfgV, update_idem]; rfl
    simpa [encList] using rIn_step hstep
  | succ cnt ih =>
    have hstep1 : C.N.step
        (C.cfgV qLoop v (update sO .mgInRev acc)
          (update (update sB .wStk wRem) .wTmp wPre)
          (update sU .iCnt (() :: List.replicate cnt ())) C.empF C.empG) =
        some (C.cfgV qLoad (C.setOpt v (some none)) (update sO .mgInRev acc)
          (update (update sB .wStk wRem) .wTmp wPre)
          (update sU .iCnt (List.replicate cnt ())) C.empF C.empG) := by
      rw [step_ctrl, hmLoop]
      simp [TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV, update_idem]; rfl
    let sO1 := update sO .mgInRev acc
    let sU1 := update sU .iCnt (List.replicate cnt ())
    have hload := C.loadBlockW_run hmLoad (C.setOpt v (some none)) sO1 sB sU1 ℓ 0 wRem wPre []
    simp only [add_zero, List.append_nil, List.replicate_zero, setOpt_setOpt] at hload
    have hload_lhsB : update (update (update sB .wStk wRem) .wTmp wPre) .blkRev [] =
        update (update sB .wStk wRem) .wTmp wPre := by
      funext k; cases k <;> simp [update, hBlk]
    have hload_lhsU : update (update sU1 .lStk (List.replicate ℓ ())) .uTmp [] = sU1 := by
      funext k; cases k <;> simp [sU1, update, hL, hU]
    rw [hload_lhsB, hload_lhsU] at hload
    let blk := wRem.take ℓ
    let sB1 := update (update sB .wStk (wRem.drop ℓ)) .wTmp (blk.reverse ++ wPre)
    have hrestL := C.moveUnit_run (q := qRestL) (next := qPush) (src := .uTmp) (dst := .lStk)
      (by decide) hmRestL (C.setOpt v none) sO1 (update sB1 .blkRev blk.reverse) sU1
      C.empF C.empG (List.replicate ℓ ()) []
    simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hrestL
    have hrL_lhs : update (update sU1 .uTmp (List.replicate ℓ ())) .lStk [] =
        update (update sU1 .lStk []) .uTmp (List.replicate ℓ ()) := by
      funext k; cases k <;> simp [update]
    have hrL_rhs : update (update sU1 .uTmp []) .lStk (List.replicate ℓ ()) = sU1 := by
      funext k; cases k <;> simp [sU1, update, hL, hU]
    rw [hrL_lhs, hrL_rhs] at hrestL
    have hpush := C.pushBlkToMf_run hmPush (C.setOpt v none) sO1 sB1 sU1 blk.reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.map_nil] at hpush
    have hpush_empF : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀ [] = C.empF := by
      funext k; letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK
      by_cases hk : k = C.Mf.tm.k₀
      · subst hk; simp [update, empF]
      · simp [update, empF, hk]
    have hpush_sB1 : update sB1 .blkRev [] = sB1 := by
      funext k; cases k <;> simp [sB1, update, hBlk]
    rw [hpush_empF, hpush_sB1] at hpush
    have hmf := C.runMf_on_blk (C.setOpt v none) ret sO1 sB1 sU1 C.empG blk
    rw [hret] at hmf
    have hafter := C.afterMfDelimit_run hmAfter
      (none, ret, v.2.2.1, C.Mf.tm.initialState, v.2.2.2.2) sO sB1 sU1 (C.f blk) acc
    let acc1 := ((delimit (C.f blk)).map some).reverse ++ acc
    obtain ⟨v', hv1, hv2, hv3, hrec⟩ := ih (none, ret, v.2.2.1, C.Mf.tm.initialState, v.2.2.2.2)
      (wRem.drop ℓ) (blk.reverse ++ wPre) acc1
    refine ⟨v', hv1, hv2, hv3, ?_⟩
    have hdrop_eq : (wRem.drop ℓ).drop (cnt * ℓ) = wRem.drop ((cnt + 1) * ℓ) := by
      rw [List.drop_drop]; congr 1; ring
    have htake_eq : ((wRem.drop ℓ).take (cnt * ℓ)).reverse ++ blk.reverse ++ wPre =
        (wRem.take ((cnt + 1) * ℓ)).reverse ++ wPre := by
      have h1 : blk ++ (wRem.drop ℓ).take (cnt * ℓ) = wRem.take ((cnt + 1) * ℓ) := by
        have hmul : (cnt + 1) * ℓ = ℓ + cnt * ℓ := by ring
        rw [hmul, List.take_add]
      rw [← h1, List.reverse_append, List.append_assoc]
    have henc_eq :
        ((encList ((List.range cnt).map fun i => C.f (((wRem.drop ℓ).drop (i * ℓ)).take ℓ))).map some).reverse ++
          acc1 =
        ((encList ((List.range (cnt + 1)).map fun i => C.f ((wRem.drop (i * ℓ)).take ℓ))).map some).reverse ++
          acc := by
      dsimp only [acc1]
      rw [← List.append_assoc, ← List.reverse_append, ← List.map_append]
      congr 2; congr 1
      simp only [encList, List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map,
        zero_mul, List.drop_zero, Function.comp_apply]
      apply congrArg (delimit (C.f blk) ++ ·)
      apply congrArg List.flatten
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      apply congrArg delimit; apply congrArg C.f; apply congrArg (List.take ℓ)
      rw [List.drop_drop]; congr 1; simp only [Nat.succ_eq_add_one]; ring
    have htake_eq' : ((wRem.drop ℓ).take (cnt * ℓ)).reverse ++ (blk.reverse ++ wPre) =
        (wRem.take ((cnt + 1) * ℓ)).reverse ++ wPre := by
      rw [← List.append_assoc, htake_eq]
    rw [hdrop_eq, htake_eq', henc_eq] at hrec
    have hblk_le : blk.length ≤ ℓ := List.length_take_le ℓ wRem
    have hmft_le : C.Mf.time.eval blk.length ≤ C.Mf.time.eval ℓ := poly_eval_mono C.Mf.time hblk_le
    have hfout_le : (C.f blk).length ≤ C.fOutMax ℓ := C.f_len_le_fOutMax blk hblk_le
    have hstep_comb := rIn_step_trans hstep1 (rIn_trans hload (rIn_trans hrestL
      (rIn_trans hpush (rIn_trans hmf (rIn_trans hafter hrec)))))
    rw [List.replicate_succ]
    have hbd :
        (ℓ + 1) + ((ℓ + 1) + ((blk.length + 1) + (C.Mf.time.eval blk.length + ((C.f blk).length + 1 +
          (cnt * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) + 1))))) + 1 ≤
        (cnt + 1) * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) + 1 := by
      have : (cnt + 1) * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) =
          cnt * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) +
          (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) := by ring
      omega
    exact rIn_mono hstep_comb hbd
lemma emitY_run (ℓ jRem : ℕ) (v : C.σN) (sO sB sU) (wRem wPre y : List Bool)
    (acc : List (Option Bool))
    (hL : sU .lStk = List.replicate ℓ ()) (hU : sU .uTmp = [])
    (hJRem : sU .jRemStk = List.replicate jRem ()) (hICnt : sU .iCnt = [])
    (hY : sB .yStk = y) (hYT : sB .yTmp = []) :
    rIn C.N
      (C.cfgV .emitYSkip v (update sO .mgInRev acc)
        (update (update sB .wStk wRem) .wTmp wPre) sU C.empF C.empG)
      (C.cfgV .iAfter (C.setOpt v none)
        (update sO .mgInRev (((delimit y).map some).reverse ++ acc))
        (update (update sB .wStk (wRem.drop ℓ))
          .wTmp ((wRem.take ℓ).reverse ++ wPre))
        (update sU .iCnt (List.replicate jRem ())) C.empF C.empG)
      (2 * ℓ + 2 * y.length + 2 * jRem + 8) := by
  have hskip : ∀ (n b : ℕ) (wR wP : List Bool) (v' : C.σN),
      rIn C.N
        (C.cfgV .emitYSkip v' (update sO .mgInRev acc)
          (update (update sB .wStk wR) .wTmp wP)
          (update (update sU .lStk (List.replicate n ())) .uTmp (List.replicate b ()))
          C.empF C.empG)
        (C.cfgV .emitYRestL (C.setOpt v' none) (update sO .mgInRev acc)
          (update (update sB .wStk (wR.drop n))
            .wTmp ((wR.take n).reverse ++ wP))
          (update (update sU .lStk []) .uTmp (List.replicate (n + b) ()))
          C.empF C.empG)
        (n + 1) := by
    intro n; induction n with
    | zero =>
      intro b wR wP v'
      have hstep : C.N.step
          (C.cfgV .emitYSkip v' (update sO .mgInRev acc)
            (update (update sB .wStk wR) .wTmp wP)
            (update (update sU .lStk []) .uTmp (List.replicate b ()))
            C.empF C.empG) =
          some (C.cfgV .emitYRestL (C.setOpt v' none) (update sO .mgInRev acc)
            (update (update sB .wStk wR) .wTmp wP)
            (update (update sU .lStk []) .uTmp (List.replicate b ()))
            C.empF C.empG) := by
        rw [step_ctrl]
        have hsrc : update (update sU .lStk []) .uTmp (List.replicate b ()) .lStk = [] := by
          simp [update]
        simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk _ _ f C.empF C.empG)
        funext k; cases k <;> simp [update]
      simpa using rIn_step hstep
    | succ n ih =>
      intro b wR wP v'
      cases wR with
      | nil =>
        have hstep : C.N.step
            (C.cfgV .emitYSkip v' (update sO .mgInRev acc)
              (update (update sB .wStk []) .wTmp wP)
              (update (update sU .lStk (() :: List.replicate n ()))
                .uTmp (List.replicate b ())) C.empF C.empG) =
            some (C.cfgV .emitYSkip (C.setOpt v' none) (update sO .mgInRev acc)
              (update (update sB .wStk []) .wTmp wP)
              (update (update sU .lStk (List.replicate n ()))
                .uTmp (List.replicate (b + 1) ())) C.empF C.empG) := by
          rw [step_ctrl]
          have hsrcU : update (update sU .lStk (() :: List.replicate n ()))
              .uTmp (List.replicate b ()) .lStk = () :: List.replicate n () := by simp [update]
          have hsrcB : update (update sB .wStk []) .wTmp wP .wStk = [] := by
            simp [update]
          simp [ctrlStmt, TM2.stepAux, hsrcU, hsrcB, List.head?_cons, List.tail_cons, List.head?_nil,
            List.tail_nil, setOpt, cfgV, List.replicate_succ]
          congr 1; congr 1; congr 1
          · funext k; cases k <;> simp [update]
          · funext k; cases k <;> simp [update]
        have hrec := ih (b + 1) [] wP (C.setOpt v' none)
        simp only [setOpt_setOpt, List.drop_nil, List.take_nil, List.reverse_nil, List.nil_append] at hrec
        have har : n + (b + 1) = n + 1 + b := by omega
        rw [har] at hrec
        simpa [List.replicate_succ, List.drop_nil, List.take_nil] using rIn_step_trans hstep hrec
      | cons a tl =>
        have hstep : C.N.step
            (C.cfgV .emitYSkip v' (update sO .mgInRev acc)
              (update (update sB .wStk (a :: tl)) .wTmp wP)
              (update (update sU .lStk (() :: List.replicate n ()))
                .uTmp (List.replicate b ())) C.empF C.empG) =
            some (C.cfgV .emitYSkip (C.setOpt v' (some (some a))) (update sO .mgInRev acc)
              (update (update sB .wStk tl) .wTmp (a :: wP))
              (update (update sU .lStk (List.replicate n ()))
                .uTmp (List.replicate (b + 1) ())) C.empF C.empG) := by
          rw [step_ctrl]
          have hsrcU : update (update sU .lStk (() :: List.replicate n ()))
              .uTmp (List.replicate b ()) .lStk = () :: List.replicate n () := by simp [update]
          have hsrcB : update (update sB .wStk (a :: tl)) .wTmp wP .wStk = a :: tl := by
            simp [update]
          cases a <;> (
            simp [ctrlStmt, TM2.stepAux, hsrcU, hsrcB, List.head?_cons, List.tail_cons, setOpt, cfgV,
              List.replicate_succ]
            congr 1; congr 1; congr 1
            · funext k; cases k <;> simp [update]
            · funext k; cases k <;> simp [update])
        have hrec := ih (b + 1) tl (a :: wP) (C.setOpt v' (some (some a)))
        simp only [setOpt_setOpt, List.reverse_cons, List.append_assoc] at hrec
        have har : n + (b + 1) = n + 1 + b := by omega
        rw [har] at hrec
        simpa [List.replicate_succ, List.drop_succ_cons, List.take_succ_cons,
          List.reverse_cons, List.append_assoc] using rIn_step_trans hstep hrec
  have h1 := hskip ℓ 0 wRem wPre v
  simp only [add_zero, List.replicate_zero] at h1
  have hsU0 : update (update sU .lStk (List.replicate ℓ ())) .uTmp [] = sU := by
    funext k; cases k <;> simp [update, hL, hU]
  rw [hsU0] at h1
  let sB1 := update (update sB .wStk (wRem.drop ℓ)) .wTmp ((wRem.take ℓ).reverse ++ wPre)
  have h2 := C.moveUnit_run (q := .emitYRestL) (next := .emitYCopy) (src := .uTmp) (dst := .lStk)
    (by decide) rfl (C.setOpt v none) (update sO .mgInRev acc) sB1 sU C.empF C.empG
    (List.replicate ℓ ()) []
  simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at h2
  have h2_lhs : update (update sU .uTmp (List.replicate ℓ ())) .lStk [] =
      update (update sU .lStk []) .uTmp (List.replicate ℓ ()) := by
    funext k; cases k <;> simp [update]
  have h2_rhs : update (update sU .uTmp []) .lStk (List.replicate ℓ ()) = sU := by
    funext k; cases k <;> simp [update, hL, hU]
  rw [h2_lhs, h2_rhs] at h2
  have hcopyY : ∀ (ys yPre : List Bool) (aO : List (Option Bool)) (v' : C.σN),
      rIn C.N
        (C.cfgV .emitYCopy v' (update sO .mgInRev aO)
          (update (update sB1 .yStk ys) .yTmp yPre) sU C.empF C.empG)
        (C.cfgV .emitYRest (C.setOpt v' none)
          (update sO .mgInRev (((delimit ys).map some).reverse ++ aO))
          (update (update sB1 .yStk []) .yTmp (ys.reverse ++ yPre))
          sU C.empF C.empG)
        (ys.length + 1) := by
    intro ys; induction ys with
    | nil =>
      intro yPre aO v'
      have hstep : C.N.step
          (C.cfgV .emitYCopy v' (update sO .mgInRev aO)
            (update (update sB1 .yStk []) .yTmp yPre) sU C.empF C.empG) =
          some (C.cfgV .emitYRest (C.setOpt v' none)
            (update sO .mgInRev (some false :: aO))
            (update (update sB1 .yStk []) .yTmp yPre) sU C.empF C.empG) := by
        rw [step_ctrl]
        have hsrc : update (update sB1 .yStk []) .yTmp yPre .yStk = [] := by
          simp [update]
        simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV,
          update_idem]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk _ f sU C.empF C.empG)
        funext k; cases k <;> simp [update]
      simpa [delimit] using rIn_step hstep
    | cons a tl ih =>
      intro yPre aO v'
      have hstep : C.N.step
          (C.cfgV .emitYCopy v' (update sO .mgInRev aO)
            (update (update sB1 .yStk (a :: tl)) .yTmp yPre) sU C.empF C.empG) =
          some (C.cfgV .emitYCopy (C.setOpt v' (some (some a)))
            (update sO .mgInRev (some a :: some true :: aO))
            (update (update sB1 .yStk tl) .yTmp (a :: yPre)) sU C.empF C.empG) := by
        rw [step_ctrl]
        have hsrc : update (update sB1 .yStk (a :: tl)) .yTmp yPre .yStk = a :: tl := by
          simp [update]
        cases a <;> (
          simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV,
            update_idem]
          congr 1; congr 1
          apply congrArg (fun f => C.mkStk _ f sU C.empF C.empG)
          funext k; cases k <;> simp [update])
      have hrec := ih (a :: yPre) (some a :: some true :: aO) (C.setOpt v' (some (some a)))
      simp only [setOpt_setOpt, List.reverse_cons, List.append_assoc] at hrec
      have hdel : ((delimit tl).map some).reverse ++ some a :: some true :: aO =
          ((delimit (a :: tl)).map some).reverse ++ aO := by
        simp [delimit, List.reverse_append, List.append_assoc]
      rw [hdel] at hrec
      simpa [List.reverse_cons, List.append_assoc] using rIn_step_trans hstep hrec
  have h3 := hcopyY y [] acc (C.setOpt v none)
  simp only [List.append_nil, setOpt_setOpt] at h3
  have h3_lhs : update (update sB1 .yStk y) .yTmp [] = sB1 := by
    funext k; cases k <;> simp [sB1, update, hY, hYT]
  rw [h3_lhs] at h3
  let sO2 := update sO .mgInRev (((delimit y).map some).reverse ++ acc)
  have h4 := C.moveBool_run (q := .emitYRest) (next := .copyJRemToICnt) (src := .yTmp) (dst := .yStk)
    (by decide) rfl (C.setOpt v none) sO2 sB1 sU C.empF C.empG y.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, setOpt_setOpt] at h4
  have h4_lhs : update (update sB1 .yTmp y.reverse) .yStk [] =
      update (update sB1 .yStk []) .yTmp y.reverse := by
    funext k; cases k <;> simp [update]
  have h4_rhs : update (update sB1 .yTmp []) .yStk y = sB1 := by
    funext k; cases k <;> simp [sB1, update, hY, hYT]
  rw [h4_lhs, h4_rhs] at h4
  have h5 := C.copyUnit_run (q := .copyJRemToICnt) (next := .restJRemICnt)
    (src := .jRemStk) (dst := .iCnt) (tmp := .uTmp) (by decide) (by decide) (by decide) rfl
    (C.setOpt v none) sO2 sB1 sU C.empF C.empG (List.replicate jRem ()) [] []
  simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at h5
  have h5_lhs : update (update (update sU .jRemStk (List.replicate jRem ()))
      .iCnt []) .uTmp [] = sU := by funext k; cases k <;> simp [update, hJRem, hICnt, hU]
  rw [h5_lhs] at h5
  let sU2 := update sU .iCnt (List.replicate jRem ())
  have h6 := C.moveUnit_run (q := .restJRemICnt) (next := .iAfter) (src := .uTmp) (dst := .jRemStk)
    (by decide) rfl (C.setOpt v none) sO2 sB1 sU2 C.empF C.empG (List.replicate jRem ()) []
  simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at h6
  have h6_lhs : update (update sU2 .uTmp (List.replicate jRem ())) .jRemStk [] =
      update (update (update sU .jRemStk []) .iCnt (List.replicate jRem ()))
        .uTmp (List.replicate jRem ()) := by
    funext k; cases k <;> simp [sU2, update]
  have h6_rhs : update (update sU2 .uTmp []) .jRemStk (List.replicate jRem ()) = sU2 := by
    funext k; cases k <;> simp [sU2, update, hJRem, hU]
  rw [h6_lhs, h6_rhs] at h6
  exact rIn_mono (rIn_trans h1 (rIn_trans h2 (rIn_trans h3 (rIn_trans h4 (rIn_trans h5 h6))))) (by omega)
lemma restW_pushRG_loadMg_run (v : C.σN) (sO sB sU) (wPre wRem rg : List Bool) (c_n : ℕ)
    (acc : List (Option Bool))
    (hW : sB .wStk = wRem) (hWT : sB .wTmp = wPre) (hRG : sB .rgBuf = rg)
    (hC : sU .cStk = List.replicate c_n ()) (hU : sU .uTmp = [])
    (hMg : sO .mgInRev = acc) :
    rIn C.N
      (C.cfgV .restW v sO sB sU C.empF C.empG)
      ⟨some (Sum.inr (Sum.inr C.Mg.tm.main)),
        (none, v.2.1, v.2.2.1, v.2.2.2.1, C.Mg.tm.initialState),
        C.mkStk (update sO .mgInRev [])
          (update (update sB .wStk (wPre.reverse ++ wRem)) .wTmp [])
          sU C.empF
          (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₀
            ((((rg.take c_n).map some).reverse ++ none :: acc).reverse.map C.Mg.inputAlphabet.invFun))⟩
      (wPre.length + 4 * c_n + acc.length + 10) := by
  have hrestW : ∀ (wp wr : List Bool) (v' : C.σN),
      rIn C.N
        (C.cfgV .restW v' sO (update (update sB .wStk wr) .wTmp wp) sU C.empF C.empG)
        (C.cfgV .pushRG (C.setOpt v' none) (update sO .mgInRev (none :: acc))
          (update (update sB .wStk (wp.reverse ++ wr)) .wTmp []) sU C.empF C.empG)
        (wp.length + 1) := by
    intro wp; induction wp with
    | nil =>
      intro wr v'
      have hstep : C.N.step
          (C.cfgV .restW v' sO (update (update sB .wStk wr) .wTmp []) sU C.empF C.empG) =
          some (C.cfgV .pushRG (C.setOpt v' none) (update sO .mgInRev (none :: acc))
            (update (update sB .wStk wr) .wTmp []) sU C.empF C.empG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, hMg, List.head?_nil, List.tail_nil, setOpt, cfgV,
          update_idem]; rfl
      simpa using rIn_step hstep
    | cons a tl ih =>
      intro wr v'
      have hstep : C.N.step
          (C.cfgV .restW v' sO (update (update sB .wStk wr) .wTmp (a :: tl)) sU C.empF C.empG) =
          some (C.cfgV .restW (C.setOpt v' (some (some a))) sO
            (update (update sB .wStk (a :: wr)) .wTmp tl) sU C.empF C.empG) := by
        rw [step_ctrl]
        cases a <;> (
          simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
            update_idem]
          congr 1; congr 1
          apply congrArg (fun f => C.mkStk sO f sU C.empF C.empG)
          funext k; cases k <;> simp [update])
      have hrec := ih (a :: wr) (C.setOpt v' (some (some a)))
      simpa [setOpt_setOpt, List.reverse_cons, List.append_assoc] using rIn_step_trans hstep hrec
  have h1 := hrestW wPre wRem v
  have h1_lhs : update (update sB .wStk wRem) .wTmp wPre = sB := by
    funext k; cases k <;> simp [update, hW, hWT]
  rw [h1_lhs] at h1
  let sB1 := update (update sB .wStk (wPre.reverse ++ wRem)) .wTmp []
  have hsB1_rg : sB1 .rgBuf = rg := by simp [sB1, update, hRG]
  have hsB1_wt : sB1 .wTmp = [] := by simp [sB1, update]
  have hpushRG : ∀ (n b : ℕ) (rRem rPre : List Bool) (aO : List (Option Bool)) (v' : C.σN),
      rIn C.N
        (C.cfgV .pushRG v' (update sO .mgInRev aO)
          (update (update sB1 .rgBuf rRem) .wTmp rPre)
          (update (update sU .cStk (List.replicate n ())) .uTmp (List.replicate b ()))
          C.empF C.empG)
        (C.cfgV .restCPushRG (C.setOpt v' none)
          (update sO .mgInRev (((rRem.take n).map some).reverse ++ aO))
          (update (update sB1 .rgBuf (rRem.drop n)) .wTmp ((rRem.take n).reverse ++ rPre))
          (update (update sU .cStk []) .uTmp (List.replicate (n + b) ()))
          C.empF C.empG)
        (n + 1) := by
    intro n; induction n with
    | zero =>
      intro b rRem rPre aO v'
      have hstep : C.N.step
          (C.cfgV .pushRG v' (update sO .mgInRev aO)
            (update (update sB1 .rgBuf rRem) .wTmp rPre)
            (update (update sU .cStk []) .uTmp (List.replicate b ()))
            C.empF C.empG) =
          some (C.cfgV .restCPushRG (C.setOpt v' none) (update sO .mgInRev aO)
            (update (update sB1 .rgBuf rRem) .wTmp rPre)
            (update (update sU .cStk []) .uTmp (List.replicate b ()))
            C.empF C.empG) := by
        rw [step_ctrl]
        have hsrc : update (update sU .cStk []) .uTmp (List.replicate b ()) .cStk = [] := by
          simp [update]
        simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk _ _ f C.empF C.empG)
        funext k; cases k <;> simp [update]
      simpa using rIn_step hstep
    | succ n ih =>
      intro b rRem rPre aO v'
      cases rRem with
      | nil =>
        have hstep : C.N.step
            (C.cfgV .pushRG v' (update sO .mgInRev aO)
              (update (update sB1 .rgBuf []) .wTmp rPre)
              (update (update sU .cStk (() :: List.replicate n ()))
                .uTmp (List.replicate b ())) C.empF C.empG) =
            some (C.cfgV .pushRG (C.setOpt v' none) (update sO .mgInRev aO)
              (update (update sB1 .rgBuf []) .wTmp rPre)
              (update (update sU .cStk (List.replicate n ()))
                .uTmp (List.replicate (b + 1) ())) C.empF C.empG) := by
          rw [step_ctrl]
          have hsrcU : update (update sU .cStk (() :: List.replicate n ()))
              .uTmp (List.replicate b ()) .cStk = () :: List.replicate n () := by simp [update]
          have hsrcB : update (update sB1 .rgBuf []) .wTmp rPre .rgBuf = [] := by
            simp [update]
          simp [ctrlStmt, TM2.stepAux, hsrcU, hsrcB, List.head?_cons, List.tail_cons, List.head?_nil,
            List.tail_nil, setOpt, cfgV, List.replicate_succ]
          congr 1; congr 1; congr 1
          · funext k; cases k <;> simp [update]
          · funext k; cases k <;> simp [update]
        have hrec := ih (b + 1) [] rPre aO (C.setOpt v' none)
        simp only [setOpt_setOpt, List.drop_nil, List.take_nil, List.map_nil, List.reverse_nil,
          List.nil_append] at hrec
        have har : n + (b + 1) = n + 1 + b := by omega
        rw [har] at hrec
        simpa [List.replicate_succ, List.drop_nil, List.take_nil] using rIn_step_trans hstep hrec
      | cons a tl =>
        have hstep : C.N.step
            (C.cfgV .pushRG v' (update sO .mgInRev aO)
              (update (update sB1 .rgBuf (a :: tl)) .wTmp rPre)
              (update (update sU .cStk (() :: List.replicate n ()))
                .uTmp (List.replicate b ())) C.empF C.empG) =
            some (C.cfgV .pushRG (C.setOpt v' (some (some a)))
              (update sO .mgInRev (some a :: aO))
              (update (update sB1 .rgBuf tl) .wTmp (a :: rPre))
              (update (update sU .cStk (List.replicate n ()))
                .uTmp (List.replicate (b + 1) ())) C.empF C.empG) := by
          rw [step_ctrl]
          have hsrcU : update (update sU .cStk (() :: List.replicate n ()))
              .uTmp (List.replicate b ()) .cStk = () :: List.replicate n () := by simp [update]
          have hsrcB : update (update sB1 .rgBuf (a :: tl)) .wTmp rPre .rgBuf = a :: tl := by
            simp [update]
          cases a <;> (
            simp [ctrlStmt, TM2.stepAux, hsrcU, hsrcB, List.head?_cons, List.tail_cons, setOpt, cfgV,
              List.replicate_succ, update_idem]
            congr 1; congr 1; congr 1
            · funext k; cases k <;> simp [update]
            · funext k; cases k <;> simp [update])
        have hrec := ih (b + 1) tl (a :: rPre) (some a :: aO) (C.setOpt v' (some (some a)))
        simp only [setOpt_setOpt, List.reverse_cons, List.append_assoc] at hrec
        have har : n + (b + 1) = n + 1 + b := by omega
        rw [har] at hrec
        simpa [List.replicate_succ, List.drop_succ_cons, List.take_succ_cons, List.map_cons,
          List.reverse_cons, List.append_assoc] using rIn_step_trans hstep hrec
  have h2 := hpushRG c_n 0 rg [] (none :: acc) (C.setOpt v none)
  simp only [add_zero, List.append_nil, List.replicate_zero, setOpt_setOpt] at h2
  have h2_lhsB : update (update sB1 .rgBuf rg) .wTmp [] = sB1 := by
    funext k; cases k <;> simp [update, hsB1_rg, hsB1_wt]
  have h2_lhsU : update (update sU .cStk (List.replicate c_n ())) .uTmp [] = sU := by
    funext k; cases k <;> simp [update, hC, hU]
  rw [h2_lhsB, h2_lhsU] at h2
  let mgList := ((rg.take c_n).map some).reverse ++ none :: acc
  let sO2 := update sO .mgInRev mgList
  let sB2 := update (update sB1 .rgBuf (rg.drop c_n)) .wTmp (rg.take c_n).reverse
  have h3 := C.moveUnit_run (q := .restCPushRG) (next := .restRGPush) (src := .uTmp) (dst := .cStk)
    (by decide) rfl (C.setOpt v none) sO2 sB2 sU C.empF C.empG (List.replicate c_n ()) []
  simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at h3
  have h3_lhs : update (update sU .uTmp (List.replicate c_n ())) .cStk [] =
      update (update sU .cStk []) .uTmp (List.replicate c_n ()) := by
    funext k; cases k <;> simp [update]
  have h3_rhs : update (update sU .uTmp []) .cStk (List.replicate c_n ()) = sU := by
    funext k; cases k <;> simp [update, hC, hU]
  rw [h3_lhs, h3_rhs] at h3
  have h4 := C.moveBool_run (q := .restRGPush) (next := .loadMg) (src := .wTmp) (dst := .rgBuf)
    (by decide) rfl (C.setOpt v none) sO2 sB1 sU C.empF C.empG (rg.take c_n).reverse (rg.drop c_n)
  simp only [List.reverse_reverse, List.take_append_drop, List.length_reverse, setOpt_setOpt] at h4
  have h4_lhs : update (update sB1 .wTmp (rg.take c_n).reverse) .rgBuf (rg.drop c_n) = sB2 := by
    funext k; cases k <;> simp [sB2, update]
  have h4_rhs : update (update sB1 .wTmp []) .rgBuf rg = sB1 := by
    funext k; cases k <;> simp [update, hsB1_rg, hsB1_wt]
  rw [h4_lhs, h4_rhs] at h4
  have hloadMg : ∀ (xs accG : List (Option Bool)) (v' : C.σN),
      rIn C.N
        (C.cfgV .loadMg v' (update sO .mgInRev xs) sB1 sU C.empF
          (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₀
            (accG.map C.Mg.inputAlphabet.invFun)))
        ⟨some (Sum.inr (Sum.inr C.Mg.tm.main)),
          (none, v'.2.1, v'.2.2.1, v'.2.2.2.1, C.Mg.tm.initialState),
          C.mkStk (update sO .mgInRev []) sB1 sU C.empF
            (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₀
              ((xs.reverse ++ accG).map C.Mg.inputAlphabet.invFun))⟩
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
      intro accG v'
      have hstep : C.N.step
          (C.cfgV .loadMg v' (update sO .mgInRev []) sB1 sU C.empF
            (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₀
              (accG.map C.Mg.inputAlphabet.invFun))) =
          some ⟨some (Sum.inr (Sum.inr C.Mg.tm.main)),
            (none, v'.2.1, v'.2.2.1, v'.2.2.2.1, C.Mg.tm.initialState),
            C.mkStk (update sO .mgInRev []) sB1 sU C.empF
              (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₀
                (accG.map C.Mg.inputAlphabet.invFun))⟩ := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, List.head?_nil, List.tail_nil, setOpt, cfgV,
          update_idem]; rfl
      simpa using rIn_step hstep
    | cons a tl ih =>
      intro accG v'
      have hstep : C.N.step
          (C.cfgV .loadMg v' (update sO .mgInRev (a :: tl)) sB1 sU C.empF
            (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₀
              (accG.map C.Mg.inputAlphabet.invFun))) =
          some (C.cfgV .loadMg (C.setOpt v' (some a)) (update sO .mgInRev tl) sB1 sU C.empF
            (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₀
              ((a :: accG).map C.Mg.inputAlphabet.invFun))) := by
        rw [step_ctrl]
        have hsrcG : @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₀
            (accG.map C.Mg.inputAlphabet.invFun) C.Mg.tm.k₀ = accG.map C.Mg.inputAlphabet.invFun := by
          letI : DecidableEq C.Mg.tm.K := C.Mg.tm.decidableEqK; exact update_self _ _ _
        rcases a with _ | (_ | _) <;>
          (simp [ctrlStmt, TM2.stepAux, hsrcG, List.head?_cons, List.tail_cons, setOpt, cfgV,
            update_idem]; rfl)
      have hrec := ih (a :: accG) (C.setOpt v' (some a))
      simpa [setOpt, List.reverse_cons, List.append_assoc] using rIn_step_trans hstep hrec
  have h5 := hloadMg mgList [] (C.setOpt v none)
  simp only [List.append_nil, List.map_nil, setOpt] at h5
  have h5_empG : @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₀ [] = C.empG := by
    funext k; letI : DecidableEq C.Mg.tm.K := C.Mg.tm.decidableEqK
    by_cases hk : k = C.Mg.tm.k₀
    · subst hk; simp [update, empG]
    · simp [update, empG, hk]
  rw [h5_empG] at h5
  have htake_le : (rg.take c_n).length ≤ c_n := List.length_take_le c_n rg
  have hmg_len : mgList.length ≤ c_n + acc.length + 1 := by
    simp only [mgList, List.length_append, List.length_reverse, List.length_map, List.length_cons]
    omega
  exact rIn_mono (rIn_trans h1 (rIn_trans h2 (rIn_trans h3 (rIn_trans h4 h5)))) (by omega)
/- ## Phase 5c: Extract `x' = (z'.drop (jCur * ℓ)).take ℓ`, run `Mf`, and compare with `y` -/
lemma skip_takeX_drainMg_run (ℓ jCur : ℕ) (v : C.σN) (sO sB sU) (z' : List Bool)
    (hL : sU .lStk = List.replicate ℓ ()) (hU : sU .uTmp = [])
    (hJCur : sU .jCurStk = List.replicate jCur ()) (hICnt : sU .iCnt = [])
    (hBlk : sB .blkRev = []) (hXC : sB .xCand = []) :
    let x' := (z'.drop (jCur * ℓ)).take ℓ
    rIn C.N
      (C.cfgV .copyJCurSkip v sO sB sU C.empF
        (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
          (z'.map C.Mg.outputAlphabet.invFun)))
      (C.cfgV .cmpY (none, 2, v.2.2.1, C.Mf.tm.initialState, v.2.2.2.2) sO
        (update sB .xCand x') sU
        (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
          ((C.f x').map C.Mf.outputAlphabet.invFun)) C.empG)
      (2 * jCur + jCur * (2 * ℓ + 3) + 3 * ℓ + z'.length + C.Mf.time.eval ℓ + 12) := by
  let subG0 := @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
    (z'.map C.Mg.outputAlphabet.invFun)
  have hcp := C.copyUnit_run (q := .copyJCurSkip) (next := .restJCurSkip)
    (src := .jCurStk) (dst := .iCnt) (tmp := .uTmp) (by decide) (by decide) (by decide) rfl
    v sO sB sU C.empF subG0 (List.replicate jCur ()) [] []
  simp only [List.length_replicate, List.append_nil] at hcp
  have hcp_lhs : update (update (update sU .jCurStk (List.replicate jCur ()))
      .iCnt []) .uTmp [] = sU := by funext k; cases k <;> simp [update, hJCur, hICnt, hU]
  rw [hcp_lhs] at hcp
  let sU1 := update sU .iCnt (List.replicate jCur ())
  have hrst := C.moveUnit_run (q := .restJCurSkip) (next := .skipBlocks)
    (src := .uTmp) (dst := .jCurStk) (by decide) rfl
    (C.setOpt v none) sO sB sU1 C.empF subG0 (List.replicate jCur ()) []
  simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hrst
  have hrst_lhs : update (update sU1 .uTmp (List.replicate jCur ())) .jCurStk [] =
      update (update (update sU .jCurStk []) .iCnt (List.replicate jCur ()))
        .uTmp (List.replicate jCur ()) := by funext k; cases k <;> simp [sU1, update]
  have hrst_rhs : update (update sU1 .uTmp []) .jCurStk (List.replicate jCur ()) = sU1 := by
    funext k; cases k <;> simp [sU1, update, hJCur, hU]
  rw [hrst_lhs, hrst_rhs] at hrst
  have hskipOne : ∀ (n b : ℕ) (zs : List Bool) (v' : C.σN) (sU' : AuxUnit → List Unit),
      rIn C.N
        (C.cfgV .skipOne v' sO sB
          (update (update sU' .lStk (List.replicate n ())) .uTmp (List.replicate b ()))
          C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
            (zs.map C.Mg.outputAlphabet.invFun)))
        (C.cfgV .skipRestL (C.setOpt v' none) sO sB
          (update (update sU' .lStk []) .uTmp (List.replicate (n + b) ()))
          C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
            ((zs.drop n).map C.Mg.outputAlphabet.invFun)))
        (n + 1) := by
    intro n; induction n with
    | zero =>
      intro b zs v' sU'
      have hstep : C.N.step
          (C.cfgV .skipOne v' sO sB
            (update (update sU' .lStk []) .uTmp (List.replicate b ()))
            C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
              (zs.map C.Mg.outputAlphabet.invFun))) =
          some (C.cfgV .skipRestL (C.setOpt v' none) sO sB
            (update (update sU' .lStk []) .uTmp (List.replicate b ()))
            C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
              (zs.map C.Mg.outputAlphabet.invFun))) := by
        rw [step_ctrl]
        have hsrc : update (update sU' .lStk []) .uTmp (List.replicate b ()) .lStk = [] := by
          simp [update]
        simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk sO sB f C.empF _)
        funext k; cases k <;> simp [update]
      simpa using rIn_step hstep
    | succ n ih =>
      intro b zs v' sU'
      have hsrcG : @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
          (zs.map C.Mg.outputAlphabet.invFun) C.Mg.tm.k₁ = zs.map C.Mg.outputAlphabet.invFun := by
        letI : DecidableEq C.Mg.tm.K := C.Mg.tm.decidableEqK; exact update_self _ _ _
      have htail : (zs.map C.Mg.outputAlphabet.invFun).tail = zs.tail.map C.Mg.outputAlphabet.invFun := by
        cases zs <;> rfl
      have hstep : C.N.step
          (C.cfgV .skipOne v' sO sB
            (update (update sU' .lStk (() :: List.replicate n ())) .uTmp (List.replicate b ()))
            C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
              (zs.map C.Mg.outputAlphabet.invFun))) =
          some (C.cfgV .skipOne (C.setOpt v' (some none)) sO sB
            (update (update sU' .lStk (List.replicate n ())) .uTmp (List.replicate (b + 1) ()))
            C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
              (zs.tail.map C.Mg.outputAlphabet.invFun))) := by
        rw [step_ctrl]
        have hsrcU : update (update sU' .lStk (() :: List.replicate n ()))
            .uTmp (List.replicate b ()) .lStk = () :: List.replicate n () := by simp [update]
        simp [ctrlStmt, TM2.stepAux, hsrcU, hsrcG, htail, List.head?_cons, List.tail_cons, setOpt,
          cfgV, List.replicate_succ, update_idem]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk sO sB f C.empF _)
        funext k; cases k <;> simp [update]
      have hrec := ih (b + 1) zs.tail (C.setOpt v' (some none)) sU'
      simp only [setOpt_setOpt] at hrec
      have har : n + (b + 1) = n + 1 + b := by omega
      have hdrop : zs.tail.drop n = zs.drop (n + 1) := by cases zs <;> simp
      rw [har, hdrop] at hrec
      rw [List.replicate_succ]
      exact rIn_step_trans hstep hrec
  have hskipBlks : ∀ (cnt : ℕ) (zs : List Bool) (v' : C.σN),
      rIn C.N
        (C.cfgV .skipBlocks v' sO sB (update sU .iCnt (List.replicate cnt ())) C.empF
          (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
            (zs.map C.Mg.outputAlphabet.invFun)))
        (C.cfgV .takeXCand (C.setOpt v' none) sO sB sU C.empF
          (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
            ((zs.drop (cnt * ℓ)).map C.Mg.outputAlphabet.invFun)))
        (cnt * (2 * ℓ + 3) + 1) := by
    intro cnt; induction cnt with
    | zero =>
      intro zs v'
      have hstep : C.N.step
          (C.cfgV .skipBlocks v' sO sB (update sU .iCnt []) C.empF
            (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
              (zs.map C.Mg.outputAlphabet.invFun))) =
          some (C.cfgV .takeXCand (C.setOpt v' none) sO sB sU C.empF
            (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
              (zs.map C.Mg.outputAlphabet.invFun))) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, List.head?_nil, List.tail_nil, setOpt, cfgV,
          update_idem]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk sO sB f C.empF _)
        funext k; cases k <;> simp [update, hICnt]
      simpa using rIn_step hstep
    | succ cnt ih =>
      intro zs v'
      have hstep : C.N.step
          (C.cfgV .skipBlocks v' sO sB (update sU .iCnt (() :: List.replicate cnt ())) C.empF
            (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
              (zs.map C.Mg.outputAlphabet.invFun))) =
          some (C.cfgV .skipOne (C.setOpt v' (some none)) sO sB
            (update sU .iCnt (List.replicate cnt ())) C.empF
            (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
              (zs.map C.Mg.outputAlphabet.invFun))) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
          update_idem]; rfl
      let sUc := update sU .iCnt (List.replicate cnt ())
      have hso := hskipOne ℓ 0 zs (C.setOpt v' (some none)) sUc
      simp only [add_zero, List.replicate_zero, setOpt_setOpt] at hso
      have hso_lhs : update (update sUc .lStk (List.replicate ℓ ())) .uTmp [] = sUc := by
        funext k; cases k <;> simp [sUc, update, hL, hU]
      rw [hso_lhs] at hso
      have hrl := C.moveUnit_run (q := .skipRestL) (next := .skipBlocks) (src := .uTmp) (dst := .lStk)
        (by decide) rfl (C.setOpt v' none) sO sB sUc C.empF
        (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
          ((zs.drop ℓ).map C.Mg.outputAlphabet.invFun)) (List.replicate ℓ ()) []
      simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hrl
      have hrl_lhs : update (update sUc .uTmp (List.replicate ℓ ())) .lStk [] =
          update (update sUc .lStk []) .uTmp (List.replicate ℓ ()) := by
        funext k; cases k <;> simp [update]
      have hrl_rhs : update (update sUc .uTmp []) .lStk (List.replicate ℓ ()) = sUc := by
        funext k; cases k <;> simp [sUc, update, hL, hU]
      rw [hrl_lhs, hrl_rhs] at hrl
      have hrec := ih (zs.drop ℓ) (C.setOpt v' none)
      simp only [setOpt_setOpt, List.drop_drop] at hrec
      have hmul : ℓ + cnt * ℓ = (cnt + 1) * ℓ := by ring
      rw [hmul] at hrec
      rw [List.replicate_succ]
      have htot := rIn_step_trans hstep (rIn_trans hso (rIn_trans hrl hrec))
      have hbd : (ℓ + 1) + ((ℓ + 1) + (cnt * (2 * ℓ + 3) + 1)) + 1 ≤
          (cnt + 1) * (2 * ℓ + 3) + 1 := by ring_nf; omega
      exact rIn_mono htot hbd
  have hsk := hskipBlks jCur z' (C.setOpt v none)
  simp only [setOpt_setOpt] at hsk
  let zRem := z'.drop (jCur * ℓ)
  have htakeX : ∀ (n b : ℕ) (zs acc : List Bool) (v' : C.σN),
      rIn C.N
        (C.cfgV .takeXCand v' sO (update sB .blkRev acc)
          (update (update sU .lStk (List.replicate n ())) .uTmp (List.replicate b ()))
          C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
            (zs.map C.Mg.outputAlphabet.invFun)))
        (C.cfgV .takeXRestL (C.setOpt v' none) sO
          (update sB .blkRev ((zs.take n).reverse ++ acc))
          (update (update sU .lStk []) .uTmp (List.replicate (n + b) ()))
          C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
            ((zs.drop n).map C.Mg.outputAlphabet.invFun)))
        (n + 1) := by
    intro n; induction n with
    | zero =>
      intro b zs acc v'
      have hstep : C.N.step
          (C.cfgV .takeXCand v' sO (update sB .blkRev acc)
            (update (update sU .lStk []) .uTmp (List.replicate b ()))
            C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
              (zs.map C.Mg.outputAlphabet.invFun))) =
          some (C.cfgV .takeXRestL (C.setOpt v' none) sO (update sB .blkRev acc)
            (update (update sU .lStk []) .uTmp (List.replicate b ()))
            C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
              (zs.map C.Mg.outputAlphabet.invFun))) := by
        rw [step_ctrl]
        have hsrc : update (update sU .lStk []) .uTmp (List.replicate b ()) .lStk = [] := by
          simp [update]
        simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk sO _ f C.empF _)
        funext k; cases k <;> simp [update]
      simpa using rIn_step hstep
    | succ n ih =>
      intro b zs acc v'
      cases zs with
      | nil =>
        have hstep : C.N.step
            (C.cfgV .takeXCand v' sO (update sB .blkRev acc)
              (update (update sU .lStk (() :: List.replicate n ()))
                .uTmp (List.replicate b ()))
              C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁ [])) =
            some (C.cfgV .takeXCand (C.setOpt v' none) sO (update sB .blkRev acc)
              (update (update sU .lStk (List.replicate n ()))
                .uTmp (List.replicate (b + 1) ()))
              C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁ [])) := by
          rw [step_ctrl]
          have hsrcU : update (update sU .lStk (() :: List.replicate n ()))
              .uTmp (List.replicate b ()) .lStk = () :: List.replicate n () := by simp [update]
          have hsrcG : @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁ [] C.Mg.tm.k₁ = [] := by
            letI : DecidableEq C.Mg.tm.K := C.Mg.tm.decidableEqK; exact update_self _ _ _
          simp [ctrlStmt, TM2.stepAux, hsrcU, hsrcG, List.head?_cons, List.tail_cons, List.head?_nil,
            List.tail_nil, setOpt, cfgV, List.replicate_succ, update_idem]
          congr 1; congr 1
          apply congrArg (fun f => C.mkStk sO _ f C.empF _)
          funext k; cases k <;> simp [update]
        have hrec := ih (b + 1) [] acc (C.setOpt v' none)
        simp only [setOpt_setOpt, List.drop_nil, List.take_nil, List.reverse_nil, List.nil_append,
          List.map_nil] at hrec
        have har : n + (b + 1) = n + 1 + b := by omega
        rw [har] at hrec
        simpa [List.replicate_succ, List.drop_nil, List.take_nil] using rIn_step_trans hstep hrec
      | cons a tl =>
        have hstep : C.N.step
            (C.cfgV .takeXCand v' sO (update sB .blkRev acc)
              (update (update sU .lStk (() :: List.replicate n ()))
                .uTmp (List.replicate b ()))
              C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
                (C.Mg.outputAlphabet.invFun a :: tl.map C.Mg.outputAlphabet.invFun))) =
            some (C.cfgV .takeXCand (C.setOpt v' (some (some a))) sO
              (update sB .blkRev (a :: acc))
              (update (update sU .lStk (List.replicate n ()))
                .uTmp (List.replicate (b + 1) ()))
              C.empF (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
                (tl.map C.Mg.outputAlphabet.invFun))) := by
          rw [step_ctrl]
          have hsrcU : update (update sU .lStk (() :: List.replicate n ()))
              .uTmp (List.replicate b ()) .lStk = () :: List.replicate n () := by simp [update]
          have hsrcG : @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
              (C.Mg.outputAlphabet.invFun a :: tl.map C.Mg.outputAlphabet.invFun) C.Mg.tm.k₁ =
              C.Mg.outputAlphabet.invFun a :: tl.map C.Mg.outputAlphabet.invFun := by
            letI : DecidableEq C.Mg.tm.K := C.Mg.tm.decidableEqK; exact update_self _ _ _
          cases a <;> (
            simp [ctrlStmt, TM2.stepAux, hsrcU, hsrcG, List.head?_cons, List.tail_cons, setOpt,
              cfgV, List.replicate_succ, update_idem]
            congr 1; congr 1
            apply congrArg (fun f => C.mkStk sO _ f C.empF _)
            funext k; cases k <;> simp [update])
        have hrec := ih (b + 1) tl (a :: acc) (C.setOpt v' (some (some a)))
        simp only [setOpt_setOpt, List.reverse_cons, List.append_assoc] at hrec
        have har : n + (b + 1) = n + 1 + b := by omega
        rw [har] at hrec
        simpa [List.replicate_succ, List.map_cons, List.drop_succ_cons, List.take_succ_cons,
          List.reverse_cons, List.append_assoc] using rIn_step_trans hstep hrec
  have htx := htakeX ℓ 0 zRem [] (C.setOpt v none)
  simp only [add_zero, List.append_nil, List.replicate_zero, setOpt_setOpt] at htx
  have htx_lhsB : update sB .blkRev [] = sB := by funext k; cases k <;> simp [update, hBlk]
  have htx_lhsU : update (update sU .lStk (List.replicate ℓ ())) .uTmp [] = sU := by
    funext k; cases k <;> simp [update, hL, hU]
  rw [htx_lhsB, htx_lhsU] at htx
  let x' := zRem.take ℓ
  let subG2 := @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁
    ((zRem.drop ℓ).map C.Mg.outputAlphabet.invFun)
  have htxR := C.moveUnit_run (q := .takeXRestL) (next := .drainMg) (src := .uTmp) (dst := .lStk)
    (by decide) rfl (C.setOpt v none) sO (update sB .blkRev x'.reverse) sU C.empF subG2
    (List.replicate ℓ ()) []
  simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at htxR
  have htxR_lhs : update (update sU .uTmp (List.replicate ℓ ())) .lStk [] =
      update (update sU .lStk []) .uTmp (List.replicate ℓ ()) := by
    funext k; cases k <;> simp [update]
  have htxR_rhs : update (update sU .uTmp []) .lStk (List.replicate ℓ ()) = sU := by
    funext k; cases k <;> simp [update, hL, hU]
  rw [htxR_lhs, htxR_rhs] at htxR
  have hdrain : ∀ (zs : List (C.Mg.tm.Γ C.Mg.tm.k₁)) (v' : C.σN),
      rIn C.N
        (C.cfgV .drainMg v' sO (update sB .blkRev x'.reverse) sU C.empF
          (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁ zs))
        (C.cfgV .loadXCand (C.setOpt v' none) sO (update sB .blkRev x'.reverse) sU
          C.empF C.empG)
        (zs.length + 1) := by
    intro zs; induction zs with
    | nil =>
      intro v'
      have hstep : C.N.step
          (C.cfgV .drainMg v' sO (update sB .blkRev x'.reverse) sU C.empF
            (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁ [])) =
          some (C.cfgV .loadXCand (C.setOpt v' none) sO (update sB .blkRev x'.reverse) sU
            C.empF C.empG) := by
        rw [step_ctrl]
        have hsrcG : @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁ [] C.Mg.tm.k₁ = [] := by
          letI : DecidableEq C.Mg.tm.K := C.Mg.tm.decidableEqK; exact update_self _ _ _
        simp [ctrlStmt, TM2.stepAux, hsrcG, List.head?_nil, List.tail_nil, setOpt, cfgV,
          update_idem]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk sO _ sU C.empF f)
        funext k; letI : DecidableEq C.Mg.tm.K := C.Mg.tm.decidableEqK
        by_cases hk : k = C.Mg.tm.k₁
        · subst hk; simp [update, empG]
        · simp [update, empG, hk]
      exact rIn_step hstep
    | cons a tl ih =>
      intro v'
      have hstep : C.N.step
          (C.cfgV .drainMg v' sO (update sB .blkRev x'.reverse) sU C.empF
            (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁ (a :: tl))) =
          some (C.cfgV .drainMg (C.setOpt v' (some none)) sO (update sB .blkRev x'.reverse) sU C.empF
            (@update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁ tl)) := by
        rw [step_ctrl]
        have hsrcG : @update C.Mg.tm.K _ C.Mg.tm.decidableEqK C.empG C.Mg.tm.k₁ (a :: tl) C.Mg.tm.k₁ =
            a :: tl := by
          letI : DecidableEq C.Mg.tm.K := C.Mg.tm.decidableEqK; exact update_self _ _ _
        simp [ctrlStmt, TM2.stepAux, hsrcG, List.head?_cons, List.tail_cons, setOpt, cfgV,
          update_idem]; rfl
      have hrec := ih (C.setOpt v' (some none))
      simpa [setOpt_setOpt] using rIn_step_trans hstep hrec
  have hdr := hdrain ((zRem.drop ℓ).map C.Mg.outputAlphabet.invFun) (C.setOpt v none)
  simp only [List.length_map, setOpt_setOpt] at hdr
  have hloadX : ∀ (blk acc : List Bool) (v' : C.σN),
      rIn C.N
        (C.cfgV .loadXCand v' sO (update (update sB .blkRev blk) .xCand acc) sU
          (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
            (acc.map C.Mf.inputAlphabet.invFun)) C.empG)
        ⟨some (Sum.inr (Sum.inl C.Mf.tm.main)),
          (none, 2, v'.2.2.1, C.Mf.tm.initialState, v'.2.2.2.2),
          C.mkStk sO (update sB .xCand (blk.reverse ++ acc)) sU
            (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
              ((blk.reverse ++ acc).map C.Mf.inputAlphabet.invFun)) C.empG⟩
        (blk.length + 1) := by
    intro blk; induction blk with
    | nil =>
      intro acc v'
      have hstep : C.N.step
          (C.cfgV .loadXCand v' sO (update (update sB .blkRev []) .xCand acc) sU
            (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
              (acc.map C.Mf.inputAlphabet.invFun)) C.empG) =
          some ⟨some (Sum.inr (Sum.inl C.Mf.tm.main)),
            (none, 2, v'.2.2.1, C.Mf.tm.initialState, v'.2.2.2.2),
            C.mkStk sO (update sB .xCand acc) sU
              (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
                (acc.map C.Mf.inputAlphabet.invFun)) C.empG⟩ := by
        rw [step_ctrl]
        have hsrc : update (update sB .blkRev []) .xCand acc .blkRev = [] := by
          simp [update]
        simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk sO f sU _ C.empG)
        funext k; cases k <;> simp [update, hBlk]
      simpa using rIn_step hstep
    | cons a tl ih =>
      intro acc v'
      have hstep : C.N.step
          (C.cfgV .loadXCand v' sO (update (update sB .blkRev (a :: tl)) .xCand acc) sU
            (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
              (acc.map C.Mf.inputAlphabet.invFun)) C.empG) =
          some (C.cfgV .loadXCand (C.setOpt v' (some (some a))) sO
            (update (update sB .blkRev tl) .xCand (a :: acc)) sU
            (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
              ((a :: acc).map C.Mf.inputAlphabet.invFun)) C.empG) := by
        rw [step_ctrl]
        have hsrc : update (update sB .blkRev (a :: tl)) .xCand acc .blkRev =
            a :: tl := by simp [update]
        have hsrcF : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀
            (acc.map C.Mf.inputAlphabet.invFun) C.Mf.tm.k₀ = acc.map C.Mf.inputAlphabet.invFun := by
          letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK; exact update_self _ _ _
        cases a <;> (
          simp [ctrlStmt, TM2.stepAux, hsrc, hsrcF, List.head?_cons, List.tail_cons, setOpt, cfgV,
            update_idem]
          congr 1; congr 1
          apply congrArg (fun f => C.mkStk sO f sU _ C.empG)
          funext k; cases k <;> simp [update])
      have hrec := ih (a :: acc) (C.setOpt v' (some (some a)))
      simpa [setOpt, List.reverse_cons, List.append_assoc] using rIn_step_trans hstep hrec
  have hlx := hloadX x'.reverse [] (C.setOpt v none)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.map_nil, setOpt] at hlx
  have hlx_lhsB : update (update sB .blkRev x'.reverse) .xCand [] =
      update sB .blkRev x'.reverse := by
    funext k; cases k <;> simp [update, hXC]
  have hlx_empF : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₀ [] = C.empF := by
    funext k; letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK
    by_cases hk : k = C.Mf.tm.k₀
    · subst hk; simp [update, empF]
    · simp [update, empF, hk]
  rw [hlx_lhsB, hlx_empF] at hlx
  have hmf := C.runMf_on_blk (C.setOpt v none) 2 sO (update sB .xCand x') sU C.empG x'
  have hret2 : C.mfRetTarget 2 = .cmpY := rfl
  rw [hret2] at hmf
  have hx_le : x'.length ≤ ℓ := List.length_take_le ℓ zRem
  have hmf_le : C.Mf.time.eval x'.length ≤ C.Mf.time.eval ℓ := poly_eval_mono C.Mf.time hx_le
  have hzdrop_le : (zRem.drop ℓ).length ≤ z'.length := by
    simp only [zRem, List.length_drop]; omega
  have htot := rIn_trans hcp (rIn_trans hrst (rIn_trans hsk (rIn_trans htx
    (rIn_trans htxR (rIn_trans hdr (rIn_trans hlx hmf))))))
  exact rIn_mono htot (by omega)
lemma cmpY_eq_run (v : C.σN) (sO sB sU) (y : List Bool)
    (hY : sB .yStk = y) (hYT : sB .yTmp = []) :
    rIn C.N
      (C.cfgV .cmpY v sO sB sU
        (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
          (y.map C.Mf.outputAlphabet.invFun)) C.empG)
      (C.cfgV (.clearAux ⟨1, by omega⟩) (C.setOpt v none) sO
        (update (update sB .yStk []) .yTmp y.reverse) sU C.empF C.empG)
      (y.length + 1) := by
  have hloop : ∀ (ys acc : List Bool) (v' : C.σN),
      rIn C.N
        (C.cfgV .cmpY v' sO (update (update sB .yStk ys) .yTmp acc) sU
          (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
            (ys.map C.Mf.outputAlphabet.invFun)) C.empG)
        (C.cfgV (.clearAux ⟨1, by omega⟩) (C.setOpt v' none) sO
          (update (update sB .yStk []) .yTmp (ys.reverse ++ acc)) sU
          C.empF C.empG)
        (ys.length + 1) := by
    intro ys; induction ys with
    | nil =>
      intro acc v'
      have hstep : C.N.step
          (C.cfgV .cmpY v' sO (update (update sB .yStk []) .yTmp acc) sU
            (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁ []) C.empG) =
          some (C.cfgV (.clearAux ⟨1, by omega⟩) (C.setOpt v' none) sO
            (update (update sB .yStk []) .yTmp acc) sU C.empF C.empG) := by
        rw [step_ctrl]
        have hsrcB : update (update sB .yStk []) .yTmp acc .yStk = [] := by
          simp [update]
        have hsrcF : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁ [] C.Mf.tm.k₁ = [] := by
          letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK; exact update_self _ _ _
        simp [ctrlStmt, TM2.stepAux, hsrcB, hsrcF, List.head?_nil, List.tail_nil, setOpt, cfgV]
        congr 1; congr 1; congr 1
        · funext k; cases k <;> simp [update]
        · funext k; letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK
          by_cases hk : k = C.Mf.tm.k₁
          · subst hk; simp [update, empF]
          · simp [update, empF, hk]
      simpa using rIn_step hstep
    | cons a tl ih =>
      intro acc v'
      have hstep : C.N.step
          (C.cfgV .cmpY v' sO (update (update sB .yStk (a :: tl)) .yTmp acc) sU
            (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
              (C.Mf.outputAlphabet.invFun a :: tl.map C.Mf.outputAlphabet.invFun)) C.empG) =
          some (C.cfgV .cmpY (C.setOpt v' (some (some a))) sO
            (update (update sB .yStk tl) .yTmp (a :: acc)) sU
            (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
              (tl.map C.Mf.outputAlphabet.invFun)) C.empG) := by
        rw [step_ctrl]
        have hsrcB : update (update sB .yStk (a :: tl)) .yTmp acc .yStk =
            a :: tl := by simp [update]
        have hsrcF : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
            (C.Mf.outputAlphabet.invFun a :: tl.map C.Mf.outputAlphabet.invFun) C.Mf.tm.k₁ =
            C.Mf.outputAlphabet.invFun a :: tl.map C.Mf.outputAlphabet.invFun := by
          letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK; exact update_self _ _ _
        cases a <;> (
          simp [ctrlStmt, TM2.stepAux, hsrcB, hsrcF, List.head?_cons, List.tail_cons, setOpt,
            cfgV, update_idem]
          congr 1; congr 1
          apply congrArg (fun f => C.mkStk sO f sU _ C.empG)
          funext k; cases k <;> simp [update])
      have hrec := ih (a :: acc) (C.setOpt v' (some (some a)))
      simpa [setOpt_setOpt, List.map_cons, List.reverse_cons, List.append_assoc] using
        rIn_step_trans hstep hrec
  have h0 := hloop y [] v
  simp only [List.append_nil] at h0
  have hs0 : update (update sB .yStk y) .yTmp [] = sB := by
    funext k; cases k <;> simp [update, hY, hYT]
  rw [hs0] at h0
  exact h0
lemma cmpY_ne_run (v : C.σN) (sO sB sU) (fx y x' : List Bool) (jCur : ℕ) (hne : fx ≠ y)
    (hY : sB .yStk = y) (hYT : sB .yTmp = []) (hXC : sB .xCand = x')
    (hJCur : sU .jCurStk = List.replicate jCur ()) :
    rIn C.N
      (C.cfgV .cmpY v sO sB sU
        (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
          (fx.map C.Mf.outputAlphabet.invFun)) C.empG)
      (C.cfgV .tryAllJ (C.setOpt v none) sO (update sB .xCand [])
        (update sU .jCurStk (List.replicate (jCur + 1) ())) C.empF C.empG)
      (fx.length + 2 * y.length + x'.length + 6) := by
  have hdrain : ∀ (rem : List (C.Mf.tm.Γ C.Mf.tm.k₁)) (yR yP : List Bool) (v' : C.σN),
      rIn C.N
        (C.cfgV .cmpFailDrainMf v' sO (update (update sB .yStk yR) .yTmp yP) sU
          (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁ rem) C.empG)
        (C.cfgV .cmpFailRestY (C.setOpt v' none) sO
          (update (update sB .yStk yR) .yTmp yP) sU C.empF C.empG)
        (rem.length + 1) := by
    intro rem; induction rem with
    | nil =>
      intro yR yP v'
      have hstep : C.N.step
          (C.cfgV .cmpFailDrainMf v' sO (update (update sB .yStk yR) .yTmp yP) sU
            (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁ []) C.empG) =
          some (C.cfgV .cmpFailRestY (C.setOpt v' none) sO
            (update (update sB .yStk yR) .yTmp yP) sU C.empF C.empG) := by
        rw [step_ctrl]
        have hsrcF : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁ [] C.Mf.tm.k₁ = [] := by
          letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK; exact update_self _ _ _
        simp [ctrlStmt, TM2.stepAux, hsrcF, List.head?_nil, List.tail_nil, setOpt, cfgV,
          update_idem]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk sO _ sU f C.empG)
        funext k; letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK
        by_cases hk : k = C.Mf.tm.k₁
        · subst hk; simp [update, empF]
        · simp [update, empF, hk]
      exact rIn_step hstep
    | cons a tl ih =>
      intro yR yP v'
      have hstep : C.N.step
          (C.cfgV .cmpFailDrainMf v' sO (update (update sB .yStk yR) .yTmp yP) sU
            (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁ (a :: tl)) C.empG) =
          some (C.cfgV .cmpFailDrainMf (C.setOpt v' (some none)) sO
            (update (update sB .yStk yR) .yTmp yP) sU
            (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁ tl) C.empG) := by
        rw [step_ctrl]
        have hsrcF : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁ (a :: tl) C.Mf.tm.k₁ =
            a :: tl := by
          letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK; exact update_self _ _ _
        simp [ctrlStmt, TM2.stepAux, hsrcF, List.head?_cons, List.tail_cons, setOpt, cfgV,
          update_idem]; rfl
      have hrec := ih yR yP (C.setOpt v' (some none))
      simpa [setOpt_setOpt] using rIn_step_trans hstep hrec
  have hclearX : ∀ (xs : List Bool) (v' : C.σN),
      rIn C.N
        (C.cfgV .cmpFailClearX v' sO (update sB .xCand xs) sU C.empF C.empG)
        (C.cfgV .tryAllJ (C.setOpt v' none) sO (update sB .xCand [])
          (update sU .jCurStk (List.replicate (jCur + 1) ())) C.empF C.empG)
        (xs.length + 1) := by
    intro xs; induction xs with
    | nil =>
      intro v'
      have hstep : C.N.step
          (C.cfgV .cmpFailClearX v' sO (update sB .xCand []) sU C.empF C.empG) =
          some (C.cfgV .tryAllJ (C.setOpt v' none) sO (update sB .xCand [])
            (update sU .jCurStk (List.replicate (jCur + 1) ())) C.empF C.empG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, hJCur, List.head?_nil, List.tail_nil, setOpt, cfgV,
          List.replicate_succ, update_idem]; rfl
      exact rIn_step hstep
    | cons a tl ih =>
      intro v'
      have hstep : C.N.step
          (C.cfgV .cmpFailClearX v' sO (update sB .xCand (a :: tl)) sU C.empF C.empG) =
          some (C.cfgV .cmpFailClearX (C.setOpt v' (some (some a))) sO (update sB .xCand tl)
            sU C.empF C.empG) := by
        rw [step_ctrl]
        simp [ctrlStmt, TM2.stepAux, List.head?_cons, List.tail_cons, setOpt, cfgV,
          update_idem]; rfl
      have hrec := ih (C.setOpt v' (some (some a)))
      simpa [setOpt_setOpt] using rIn_step_trans hstep hrec
  have hfinish : ∀ (yR yP : List Bool) (v' : C.σN), yP.reverse ++ yR = y →
      rIn C.N
        (C.cfgV .cmpFailRestY v' sO (update (update sB .yStk yR) .yTmp yP) sU
          C.empF C.empG)
        (C.cfgV .tryAllJ (C.setOpt v' none) sO (update sB .xCand [])
          (update sU .jCurStk (List.replicate (jCur + 1) ())) C.empF C.empG)
        (yP.length + x'.length + 2) := by
    intro yR yP v' hyEq
    have hr := C.moveBool_run (q := .cmpFailRestY) (next := .cmpFailClearX)
      (src := .yTmp) (dst := .yStk) (by decide) rfl v' sO sB sU C.empF C.empG yP yR
    have hr_lhs : update (update sB .yTmp yP) .yStk yR =
        update (update sB .yStk yR) .yTmp yP := by
      funext k; cases k <;> simp [update]
    have hr_rhs : update (update sB .yTmp []) .yStk (yP.reverse ++ yR) =
        update sB .xCand x' := by
      rw [hyEq]; funext k; cases k <;> simp [update, hY, hYT, hXC]
    rw [hr_lhs, hr_rhs] at hr
    have hcx := hclearX x' (C.setOpt v' none)
    simp only [setOpt_setOpt] at hcx
    exact rIn_mono (rIn_trans hr hcx) (by omega)
  have hcmp : ∀ (l₁ l₂ acc : List Bool) (v' : C.σN), l₁ ≠ l₂ → acc.reverse ++ l₂ = y →
      rIn C.N
        (C.cfgV .cmpY v' sO (update (update sB .yStk l₂) .yTmp acc) sU
          (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
            (l₁.map C.Mf.outputAlphabet.invFun)) C.empG)
        (C.cfgV .tryAllJ (C.setOpt v' none) sO (update sB .xCand [])
          (update sU .jCurStk (List.replicate (jCur + 1) ())) C.empF C.empG)
        (l₁.length + l₂.length + acc.length + x'.length + 4) := by
    intro l₁; induction l₁ with
    | nil =>
      intro l₂ acc v' hne' hyEq
      cases l₂ with
      | nil => exact absurd rfl hne'
      | cons b₂ t₂ =>
        have hstep : C.N.step
            (C.cfgV .cmpY v' sO (update (update sB .yStk (b₂ :: t₂)) .yTmp acc) sU
              (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁ []) C.empG) =
            some (C.cfgV .cmpFailRestY (C.setOpt v' (some (some b₂))) sO
              (update (update sB .yStk t₂) .yTmp (b₂ :: acc)) sU C.empF C.empG) := by
          rw [step_ctrl]
          have hsrcB : update (update sB .yStk (b₂ :: t₂)) .yTmp acc .yStk =
              b₂ :: t₂ := by simp [update]
          have hsrcF : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁ [] C.Mf.tm.k₁ = [] := by
            letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK; exact update_self _ _ _
          cases b₂ <;> (
            simp [ctrlStmt, TM2.stepAux, hsrcB, hsrcF, List.head?_nil, List.tail_nil,
              List.head?_cons, List.tail_cons, setOpt, cfgV]
            congr 1; congr 1; congr 1
            · funext k; cases k <;> simp [update]
            · funext k; letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK
              by_cases hk : k = C.Mf.tm.k₁
              · subst hk; simp [update, empF]
              · simp [update, empF, hk])
        have hfin := hfinish t₂ (b₂ :: acc) (C.setOpt v' (some (some b₂)))
          (by simpa [List.reverse_cons, List.append_assoc] using hyEq)
        simp only [setOpt_setOpt, List.length_cons] at hfin
        exact rIn_mono (rIn_step_trans hstep hfin) (by omega)
    | cons b₁ t₁ ih =>
      intro l₂ acc v' hne' hyEq
      cases l₂ with
      | nil =>
        have hstep : C.N.step
            (C.cfgV .cmpY v' sO (update (update sB .yStk []) .yTmp acc) sU
              (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
                (C.Mf.outputAlphabet.invFun b₁ :: t₁.map C.Mf.outputAlphabet.invFun)) C.empG) =
            some (C.cfgV .cmpFailDrainMf (C.setOpt v' none) sO
              (update (update sB .yStk []) .yTmp acc) sU
              (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
                (t₁.map C.Mf.outputAlphabet.invFun)) C.empG) := by
          rw [step_ctrl]
          have hsrcB : update (update sB .yStk []) .yTmp acc .yStk = [] := by
            simp [update]
          have hsrcF : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
              (C.Mf.outputAlphabet.invFun b₁ :: t₁.map C.Mf.outputAlphabet.invFun) C.Mf.tm.k₁ =
              C.Mf.outputAlphabet.invFun b₁ :: t₁.map C.Mf.outputAlphabet.invFun := by
            letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK; exact update_self _ _ _
          cases b₁ <;> (
            simp [ctrlStmt, TM2.stepAux, hsrcB, hsrcF, List.head?_nil, List.tail_nil,
              List.head?_cons, List.tail_cons, setOpt, cfgV, update_idem]
            congr 1; congr 1
            apply congrArg (fun f => C.mkStk sO f sU _ C.empG)
            funext k; cases k <;> simp [update])
        have hdr := hdrain (t₁.map C.Mf.outputAlphabet.invFun) [] acc (C.setOpt v' none)
        simp only [List.length_map, setOpt_setOpt] at hdr
        have hfin := hfinish [] acc (C.setOpt v' none) hyEq
        simp only [setOpt_setOpt] at hfin
        exact rIn_mono (rIn_step_trans hstep (rIn_trans hdr hfin)) (by simp; omega)
      | cons b₂ t₂ =>
        by_cases hb : b₁ = b₂
        · subst hb
          have hne_tl : t₁ ≠ t₂ := fun h => hne' (by rw [h])
          have hstep : C.N.step
              (C.cfgV .cmpY v' sO (update (update sB .yStk (b₁ :: t₂)) .yTmp acc) sU
                (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
                  (C.Mf.outputAlphabet.invFun b₁ :: t₁.map C.Mf.outputAlphabet.invFun)) C.empG) =
              some (C.cfgV .cmpY (C.setOpt v' (some (some b₁))) sO
                (update (update sB .yStk t₂) .yTmp (b₁ :: acc)) sU
                (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
                  (t₁.map C.Mf.outputAlphabet.invFun)) C.empG) := by
            rw [step_ctrl]
            have hsrcB : update (update sB .yStk (b₁ :: t₂)) .yTmp acc .yStk =
                b₁ :: t₂ := by simp [update]
            have hsrcF : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
                (C.Mf.outputAlphabet.invFun b₁ :: t₁.map C.Mf.outputAlphabet.invFun) C.Mf.tm.k₁ =
                C.Mf.outputAlphabet.invFun b₁ :: t₁.map C.Mf.outputAlphabet.invFun := by
              letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK; exact update_self _ _ _
            cases b₁ <;> (
              simp [ctrlStmt, TM2.stepAux, hsrcB, hsrcF, List.head?_cons, List.tail_cons, setOpt,
                cfgV, update_idem]
              congr 1; congr 1
              apply congrArg (fun f => C.mkStk sO f sU _ C.empG)
              funext k; cases k <;> simp [update])
          have hrec := ih t₂ (b₁ :: acc) (C.setOpt v' (some (some b₁))) hne_tl
            (by simpa [List.reverse_cons, List.append_assoc] using hyEq)
          simp only [setOpt_setOpt, List.length_cons] at hrec
          exact rIn_mono (rIn_step_trans hstep hrec) (by simp; omega)
        · have hstep : C.N.step
              (C.cfgV .cmpY v' sO (update (update sB .yStk (b₂ :: t₂)) .yTmp acc) sU
                (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
                  (C.Mf.outputAlphabet.invFun b₁ :: t₁.map C.Mf.outputAlphabet.invFun)) C.empG) =
              some (C.cfgV .cmpFailDrainMf (C.setOpt v' (some (some b₂))) sO
                (update (update sB .yStk t₂) .yTmp (b₂ :: acc)) sU
                (@update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
                  (t₁.map C.Mf.outputAlphabet.invFun)) C.empG) := by
            rw [step_ctrl]
            have hsrcB : update (update sB .yStk (b₂ :: t₂)) .yTmp acc .yStk =
                b₂ :: t₂ := by simp [update]
            have hsrcF : @update C.Mf.tm.K _ C.Mf.tm.decidableEqK C.empF C.Mf.tm.k₁
                (C.Mf.outputAlphabet.invFun b₁ :: t₁.map C.Mf.outputAlphabet.invFun) C.Mf.tm.k₁ =
                C.Mf.outputAlphabet.invFun b₁ :: t₁.map C.Mf.outputAlphabet.invFun := by
              letI : DecidableEq C.Mf.tm.K := C.Mf.tm.decidableEqK; exact update_self _ _ _
            cases b₁ <;> cases b₂
            · exact absurd rfl hb
            · simp [ctrlStmt, TM2.stepAux, hsrcB, hsrcF, List.head?_cons, List.tail_cons, setOpt,
                cfgV, update_idem]
              congr 1; congr 1
              apply congrArg (fun f => C.mkStk sO f sU _ C.empG)
              funext k; cases k <;> simp [update]
            · simp [ctrlStmt, TM2.stepAux, hsrcB, hsrcF, List.head?_cons, List.tail_cons, setOpt,
                cfgV, update_idem]
              congr 1; congr 1
              apply congrArg (fun f => C.mkStk sO f sU _ C.empG)
              funext k; cases k <;> simp [update]
            · exact absurd rfl hb
          have hdr := hdrain (t₁.map C.Mf.outputAlphabet.invFun) t₂ (b₂ :: acc)
            (C.setOpt v' (some (some b₂)))
          simp only [List.length_map, setOpt_setOpt] at hdr
          have hfin := hfinish t₂ (b₂ :: acc) (C.setOpt v' none)
            (by simpa [List.reverse_cons, List.append_assoc] using hyEq)
          simp only [setOpt_setOpt, List.length_cons] at hfin
          exact rIn_mono (rIn_step_trans hstep (rIn_trans hdr hfin)) (by simp; omega)
  have h0 := hcmp fx y [] v hne (by simp)
  have hs0 : update (update sB .yStk y) .yTmp [] = sB := by
    funext k; cases k <;> simp [update, hY, hYT]
  rw [hs0] at h0
  exact rIn_mono h0 (by simp; omega)
/- ## Phase 5d: `tryJ_run` and `tryAllJ_run` -/
lemma auxLenSum_le (sO : AuxOpt → List (Option Bool)) (sB : AuxBool → List Bool)
    (sU : AuxUnit → List Unit) (B : ℕ)
    (hO : ∀ k, (sO k).length ≤ B) (hB : ∀ k, (sB k).length ≤ B) (hU : ∀ k, (sU k).length ≤ B) :
    C.auxLenSum sO sB sU ≤ 27 * B := by
  unfold auxLenSum
  calc (Finset.univ : Finset (Fin 27)).sum
        (fun i => (C.mkStk sO sB sU C.empF C.empG (Sum.inl (clearAuxKeyI i))).length)
      ≤ (Finset.univ : Finset (Fin 27)).sum (fun _ => B) := by
        apply Finset.sum_le_sum
        intro i _
        fin_cases i <;> simp [clearAuxKeyI, mkStk, hO, hB, hU]
    _ = 27 * B := by simp
lemma encList_length_le (xs : List (List Bool)) (M : ℕ) (h : ∀ x ∈ xs, x.length ≤ M) :
    (encList xs).length ≤ xs.length * (2 * M + 1) := by
  induction xs with
  | nil => simp [encList]
  | cons a tl ih =>
    simp only [encList, List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have ha : (delimit a).length ≤ 2 * M + 1 := by
      have h1 := h a (by simp)
      have h2 : (delimit a).length = 2 * a.length + 1 := by
        clear h h1 ih
        induction a with
        | nil => simp [delimit]
        | cons b bs ihb => simp [delimit, ihb]; omega
      omega
    have htl := ih (fun x hx => h x (by simp [hx]))
    dsimp only [encList] at htl
    calc (delimit a).length + (List.map delimit tl).flatten.length
        ≤ (2 * M + 1) + tl.length * (2 * M + 1) := by omega
      _ = (tl.length + 1) * (2 * M + 1) := by ring
lemma buildY_length_le (y w : List Bool) (ℓ m j : ℕ) :
    (buildY C.f y w ℓ m j).length ≤ m * (2 * (y.length + C.fOutMax ℓ) + 1) := by
  unfold buildY
  have h := encList_length_le
    ((List.range m).map fun i => if i = j then y else C.f ((w.drop (i * ℓ)).take ℓ))
    (y.length + C.fOutMax ℓ)
    (by
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩
      split_ifs
      · omega
      · have hf := C.f_len_le_fOutMax ((w.drop (i * ℓ)).take ℓ) (List.length_take_le ℓ _)
        omega)
  simpa [List.length_map, List.length_range] using h
def mgInMax (ℓ m nHi cMax yLen : ℕ) : ℕ :=
  nHi + m * (2 * (yLen + C.fOutMax ℓ) + 1) + cMax + 2
def tryJStepBound (ℓ m nHi cMax yLen wLen : ℕ) : ℕ :=
  2 * nHi + 4 * m + m * (7 * ℓ + 2 * C.fOutMax ℓ + C.Mf.time.eval ℓ + 12) +
    6 * ℓ + 4 * yLen + wLen + 4 * cMax + C.mgInMax ℓ m nHi cMax yLen +
    C.Mg.time.eval (C.mgInMax ℓ m nHi cMax yLen) +
    C.gOutMax (C.mgInMax ℓ m nHi cMax yLen) +
    C.Mf.time.eval ℓ + C.fOutMax ℓ + 50
lemma tryJ_run (v : C.σN) (sB : AuxBool → List Bool) (sU : AuxUnit → List Unit)
    (y w r_g_buf : List Bool) (ℓ m nCur nHi cCur cMax jCur jRem B : ℕ)
    (hm : jCur + 1 + jRem = m) (hn : nCur ≤ nHi) (hc : cCur ≤ cMax)
    (hOut : sB .ioOut = []) (hY : sB .yStk = y) (hYT : sB .yTmp = [])
    (hW : sB .wStk = w) (hWT : sB .wTmp = []) (hRG : sB .rgBuf = r_g_buf)
    (hBlk : sB .blkRev = []) (hXC : sB .xCand = [])
    (hL : sU .lStk = List.replicate ℓ ()) (hNCur : sU .nCurStk = List.replicate nCur ())
    (hC : sU .cStk = List.replicate cCur ()) (hJCur : sU .jCurStk = List.replicate jCur ())
    (hJRem : sU .jRemStk = List.replicate jRem ()) (hIC : sU .iCnt = []) (hUT : sU .uTmp = [])
    (hBndB : ∀ k, (sB k).length ≤ B) (hBndU : ∀ k, (sU k).length ≤ B)
    (hBndL : ℓ ≤ B) (hBndY : y.length ≤ B) :
    match tryJ C.f C.invert_g y w (r_g_buf.take cCur) nCur ℓ m jCur with
    | some x' =>
      rIn C.N (C.cfgV .pushN v empO sB sU C.empF C.empG) (haltList C.N x')
        (C.tryJStepBound ℓ m nHi cMax y.length w.length + 27 * B + 2 * ℓ + 30)
    | none =>
      ∃ v', rIn C.N (C.cfgV .pushN v empO sB sU C.empF C.empG)
        (C.cfgV .tryAllJ v' empO sB
          (update sU .jCurStk (List.replicate (jCur + 1) ())) C.empF C.empG)
        (C.tryJStepBound ℓ m nHi cMax y.length w.length) := by
  let r_g := r_g_buf.take cCur
  let Y := buildY C.f y w ℓ m jCur
  let inp := enc (nCur, Y, r_g)
  let z' := C.invert_g (nCur, Y, r_g)
  let x' := (z'.drop (jCur * ℓ)).take ℓ
  have h1 := C.pushN_run v empO sB sU nCur hNCur hUT rfl
  let sO1 := update empO .mgInRev (none :: List.replicate nCur (some true))
  have h2a := C.copyUnit_run (q := .copyJCurToICnt) (next := .restJCurICnt)
    (src := .jCurStk) (dst := .iCnt) (tmp := .uTmp)
    (by decide) (by decide) (by decide) rfl
    (C.setOpt v none) sO1 sB sU C.empF C.empG (List.replicate jCur ()) [] []
  simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at h2a
  have h2a_lhs : update (update (update sU .jCurStk (List.replicate jCur ())) .iCnt []) .uTmp [] = sU := by
    funext k; cases k <;> simp [update, hJCur, hIC, hUT]
  rw [h2a_lhs] at h2a
  have h2b := C.moveUnit_run (q := .restJCurICnt) (next := .iBefore)
    (src := .uTmp) (dst := .jCurStk) (by decide) rfl
    (C.setOpt v none) sO1 sB (update sU .iCnt (List.replicate jCur ())) C.empF C.empG
    (List.replicate jCur ()) []
  simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at h2b
  have h2b_lhs : update (update (update sU .iCnt (List.replicate jCur ()))
      .uTmp (List.replicate jCur ())) .jCurStk [] =
      update (update (update sU .jCurStk []) .iCnt (List.replicate jCur ()))
        .uTmp (List.replicate jCur ()) := by
    funext k; cases k <;> simp [update]
  have h2b_rhs : update (update (update sU .iCnt (List.replicate jCur ()))
      .uTmp []) .jCurStk (List.replicate jCur ()) = update sU .iCnt (List.replicate jCur ()) := by
    funext k; cases k <;> simp [update, hJCur, hUT]
  rw [h2b_lhs, h2b_rhs] at h2b
  obtain ⟨v3, _, _, _, h3⟩ := C.iBlocks_run
    (qLoop := .iBefore) (qLoad := .iBeforeLoad) (qRestL := .iBeforeRestL)
    (qPush := .iBeforePushMf) (qAfter := .afterMfBefore) (qExit := .emitYSkip) (ret := 0)
    rfl rfl rfl rfl rfl rfl
    jCur ℓ (C.setOpt v none) empO sB sU w [] (none :: List.replicate nCur (some true))
    hL hUT hBlk
  have h3_lhs : update (update sB .wStk w) .wTmp [] = sB := by
    funext k; cases k <;> simp [update, hW, hWT]
  rw [h3_lhs] at h3
  let accBefore := ((encList ((List.range jCur).map fun i => C.f ((w.drop (i * ℓ)).take ℓ))).map some).reverse ++
    (none :: List.replicate nCur (some true))
  have h4 := C.emitY_run ℓ jRem v3 empO sB sU (w.drop (jCur * ℓ)) (w.take (jCur * ℓ)).reverse y accBefore
    hL hUT hJRem hIC hY hYT
  have h4_drop : (w.drop (jCur * ℓ)).drop ℓ = w.drop ((jCur + 1) * ℓ) := by
    rw [List.drop_drop]; congr 1; ring
  have h4_take : ((w.drop (jCur * ℓ)).take ℓ).reverse ++ (w.take (jCur * ℓ)).reverse =
      (w.take ((jCur + 1) * ℓ)).reverse := by
    rw [← List.reverse_append]; congr 1
    have hmul : (jCur + 1) * ℓ = jCur * ℓ + ℓ := by ring
    rw [hmul, List.take_add]
  rw [h4_drop, h4_take] at h4
  let accMid := ((delimit y).map some).reverse ++ accBefore
  obtain ⟨v6, _, _, _, h6⟩ := C.iBlocks_run
    (qLoop := .iAfter) (qLoad := .iAfterLoad) (qRestL := .iAfterRestL)
    (qPush := .iAfterPushMf) (qAfter := .afterMfAfter) (qExit := .restW) (ret := 1)
    rfl rfl rfl rfl rfl rfl
    jRem ℓ (C.setOpt v3 none) empO sB sU (w.drop ((jCur + 1) * ℓ)) (w.take ((jCur + 1) * ℓ)).reverse accMid
    hL hUT hBlk
  have hY_acc :
      ((encList ((List.range jRem).map fun i =>
          C.f (((w.drop ((jCur + 1) * ℓ)).drop (i * ℓ)).take ℓ))).map some).reverse ++ accMid =
        (Y.map some).reverse ++ (none :: List.replicate nCur (some true)) := by
    dsimp only [accMid, accBefore, Y]
    rw [← List.append_assoc, ← List.append_assoc]
    congr 1
    rw [← List.reverse_append, ← List.reverse_append, ← List.map_append, ← List.map_append]
    congr 2
    rw [← hm]
    simpa [List.append_assoc] using (buildY_split C.f y w ℓ jCur jRem).symm
  rw [hY_acc] at h6
  let wRem6 := (w.drop ((jCur + 1) * ℓ)).drop (jRem * ℓ)
  let wPre6 := ((w.drop ((jCur + 1) * ℓ)).take (jRem * ℓ)).reverse ++ (w.take ((jCur + 1) * ℓ)).reverse
  have hw_eq : wPre6.reverse ++ wRem6 = w := by
    dsimp only [wPre6, wRem6]
    rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse, List.append_assoc,
      List.take_append_drop, List.take_append_drop]
  have hwPre6_le : wPre6.length ≤ w.length := by
    have hrev : wPre6.reverse.length = wPre6.length := List.length_reverse
    have : wPre6.length + wRem6.length = w.length := by
      rw [← hrev, ← List.length_append, hw_eq]
    omega
  let acc6 := (Y.map some).reverse ++ (none :: List.replicate nCur (some true))
  let sO6 := update empO .mgInRev acc6
  let sB6 := update (update sB .wStk wRem6) .wTmp wPre6
  have h7 := C.restW_pushRG_loadMg_run v6 sO6 sB6 sU wPre6 wRem6 r_g_buf cCur acc6
    (by simp [sB6, update]) (by simp [sB6, update])
    (by simp [sB6, update, hRG]) hC hUT (by simp [sO6, update])
  have h7_sO : update sO6 .mgInRev [] = empO := by
    funext k; cases k <;> simp [sO6, empO, update]
  have h7_sB : update (update sB6 .wStk (wPre6.reverse ++ wRem6)) .wTmp [] = sB := by
    rw [hw_eq]; funext k; cases k <;> simp [sB6, update, hW, hWT]
  have h7_inp : (((r_g_buf.take cCur).map some).reverse ++ none :: acc6).reverse = inp := by
    dsimp only [acc6, inp, r_g, enc]
    simp [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc]
  rw [h7_sO, h7_sB, h7_inp] at h7
  have hacc6_le : acc6.length ≤ inp.length := by
    have hlen : inp.length = nCur + Y.length + r_g.length + 2 := by
      simp [inp, enc, List.length_append, List.length_replicate]; omega
    simp [acc6, List.length_append, List.length_replicate]; omega
  have h3_u : update sU .iCnt [] = sU := by
    funext k; cases k <;> simp [update, hIC]
  simp only [List.append_nil] at h3
  rw [h3_u] at h3 h6
  have h8 := C.runMg_on_inp (none, v6.2.1, v6.2.2.1, v6.2.2.2.1, C.Mg.tm.initialState)
    empO sB sU C.empF (nCur, Y, r_g)
  have h9 := C.skip_takeX_drainMg_run ℓ jCur
    (none, v6.2.1, v6.2.2.1, v6.2.2.2.1, C.Mg.tm.initialState)
    empO sB sU z' hL hUT hJCur hIC hBlk hXC
  have h1_9 := rIn_trans h1 (rIn_trans h2a (rIn_trans h2b (rIn_trans h3
    (rIn_trans h4 (rIn_trans h6 (rIn_trans h7 (rIn_trans h8 h9)))))))
  have hY_le : Y.length ≤ m * (2 * (y.length + C.fOutMax ℓ) + 1) := C.buildY_length_le y w ℓ m jCur
  have hrg_le : r_g.length ≤ cCur := List.length_take_le cCur r_g_buf
  have hinp_le : inp.length ≤ C.mgInMax ℓ m nHi cMax y.length := by
    have hlen : inp.length = nCur + Y.length + r_g.length + 2 := by
      simp [inp, enc, List.length_append, List.length_replicate]
      omega
    unfold mgInMax; omega
  have hMgTime_le : C.Mg.time.eval inp.length ≤ C.Mg.time.eval (C.mgInMax ℓ m nHi cMax y.length) :=
    poly_eval_mono C.Mg.time hinp_le
  have hz_le : z'.length ≤ C.gOutMax (C.mgInMax ℓ m nHi cMax y.length) := by
    have h1 := tm2_output_length_le C.Mg (nCur, Y, r_g)
    have h2 : C.Mg.time.eval inp.length ≤ C.Mg.time.eval (C.mgInMax ℓ m nHi cMax y.length) := hMgTime_le
    unfold gOutMax
    have hmul : tmMaxPush C.Mg.tm * C.Mg.time.eval inp.length ≤
        tmMaxPush C.Mg.tm * C.Mg.time.eval (C.mgInMax ℓ m nHi cMax y.length) :=
      Nat.mul_le_mul_left _ h2
    dsimp only [inp, z', id_eq] at h1 hmul hinp_le ⊢
    omega
  have hx_le : x'.length ≤ ℓ := List.length_take_le ℓ _
  have hfx_le : (C.f x').length ≤ C.fOutMax ℓ := C.f_len_le_fOutMax x' hx_le
  dsimp only [tryJ]
  change match (if C.f x' = y then some x' else none) with
    | some x'' => _
    | none => _
  let v9 : C.σN := (none, 2, v6.2.2.1, C.Mf.tm.initialState, C.Mg.tm.initialState)
  split_ifs with hfx
  · -- Succeed: `cmpY_eq_run` + `clearAux_from_run 1`
    rw [hfx] at h1_9
    have h10 := C.cmpY_eq_run v9
      empO (update sB .xCand x') sU y
      (by simp [update, hY]) (by simp [update, hYT])
    let sB10 := update (update (update sB .xCand x') .yStk []) .yTmp y.reverse
    have h11 := C.clearAux_from_run 1 (by omega)
      (C.setOpt v9 none)
      empO sB10 sU (by simp [sB10, update, hOut])
    simp only [show (1 : ℕ) < 27 from by omega, dite_true, show (1 : ℕ) ≠ 0 from by omega, ite_false] at h11
    have hx10 : sB10 .xCand = x' := by simp [sB10, update]
    rw [hx10] at h11
    have haux_le : C.auxLenSum empO sB10 sU ≤ 27 * B := by
      apply C.auxLenSum_le empO sB10 sU B
      · intro k; simp [empO]
      · intro k; cases k <;> simp [sB10, update, hBndB, hBndL, hBndY]
        exact le_trans hx_le hBndL
      · exact hBndU
    have htot := rIn_trans h1_9 (rIn_trans h10 h11)
    have hmul_j : jCur * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) +
        jRem * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) +
        jCur * (2 * ℓ + 3) ≤ m * (7 * ℓ + 2 * C.fOutMax ℓ + C.Mf.time.eval ℓ + 12) := by
      have h1 : jCur * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) +
          jCur * (2 * ℓ + 3) ≤ jCur * (7 * ℓ + 2 * C.fOutMax ℓ + C.Mf.time.eval ℓ + 12) := by
        have : jCur * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) + jCur * (2 * ℓ + 3) =
            jCur * (5 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 9) := by ring
        rw [this]; exact Nat.mul_le_mul_left jCur (by omega)
      have h2 : jRem * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) ≤
          jRem * (7 * ℓ + 2 * C.fOutMax ℓ + C.Mf.time.eval ℓ + 12) :=
        Nat.mul_le_mul_left jRem (by omega)
      have h3 : (jCur + jRem) * (7 * ℓ + 2 * C.fOutMax ℓ + C.Mf.time.eval ℓ + 12) ≤
          m * (7 * ℓ + 2 * C.fOutMax ℓ + C.Mf.time.eval ℓ + 12) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    exact rIn_mono htot (by unfold tryJStepBound; dsimp only [inp] at hMgTime_le; omega)
  · -- Fail: `cmpY_ne_run`
    have h10 := C.cmpY_ne_run v9
      empO (update sB .xCand x') sU
      (C.f x') y x' jCur hfx (by simp [update, hY]) (by simp [update, hYT])
      (by simp [update]) hJCur
    have hsB_eq : update (update sB .xCand x') .xCand [] = sB := by
      funext k; cases k <;> simp [update, hXC]
    rw [hsB_eq] at h10
    refine ⟨C.setOpt v9 none, ?_⟩
    have htot := rIn_trans h1_9 h10
    have hmul_j : jCur * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) +
        jRem * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) +
        jCur * (2 * ℓ + 3) ≤ m * (7 * ℓ + 2 * C.fOutMax ℓ + C.Mf.time.eval ℓ + 12) := by
      have h1 : jCur * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) +
          jCur * (2 * ℓ + 3) ≤ jCur * (7 * ℓ + 2 * C.fOutMax ℓ + C.Mf.time.eval ℓ + 12) := by
        have : jCur * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) + jCur * (2 * ℓ + 3) =
            jCur * (5 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 9) := by ring
        rw [this]; exact Nat.mul_le_mul_left jCur (by omega)
      have h2 : jRem * (3 * ℓ + C.Mf.time.eval ℓ + C.fOutMax ℓ + 6) ≤
          jRem * (7 * ℓ + 2 * C.fOutMax ℓ + C.Mf.time.eval ℓ + 12) :=
        Nat.mul_le_mul_left jRem (by omega)
      have h3 : (jCur + jRem) * (7 * ℓ + 2 * C.fOutMax ℓ + C.Mf.time.eval ℓ + 12) ≤
          m * (7 * ℓ + 2 * C.fOutMax ℓ + C.Mf.time.eval ℓ + 12) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    exact rIn_mono htot (by unfold tryJStepBound; dsimp only [inp] at hMgTime_le; omega)
lemma tryAllJ_run (jRem : ℕ) :
    ∀ (jCur : ℕ) (v : C.σN) (sB : AuxBool → List Bool) (sU : AuxUnit → List Unit)
      (y w r_g_buf : List Bool) (ℓ m nCur nHi cCur cMax B : ℕ),
      jCur + jRem = m → nCur ≤ nHi → cCur ≤ cMax →
      sB .ioOut = [] → sB .yStk = y → sB .yTmp = [] →
      sB .wStk = w → sB .wTmp = [] → sB .rgBuf = r_g_buf →
      sB .blkRev = [] → sB .xCand = [] →
      sU .lStk = List.replicate ℓ () → sU .nCurStk = List.replicate nCur () →
      sU .cStk = List.replicate cCur () → sU .jCurStk = List.replicate jCur () →
      sU .jRemStk = List.replicate jRem () → sU .iCnt = [] → sU .uTmp = [] →
      (∀ k, (sB k).length ≤ B) → (∀ k, (sU k).length ≤ B) →
      ℓ ≤ B → y.length ≤ B → m ≤ B →
      match tryAllJ C.f C.invert_g y w (r_g_buf.take cCur) nCur ℓ m jCur jRem with
      | some x' =>
        rIn C.N (C.cfgV .tryAllJ v empO sB sU C.empF C.empG) (haltList C.N x')
          (jRem * (C.tryJStepBound ℓ m nHi cMax y.length w.length + 1) + 27 * B + 2 * ℓ + 35)
      | none =>
        ∃ v', rIn C.N (C.cfgV .tryAllJ v empO sB sU C.empF C.empG)
          (C.cfgV .tryAllN v' empO sB
            (update (update (update (update sU .jRemStk [])
              .jCurStk []) .cStk []) .nCurStk (List.replicate (nCur + 1) ())) C.empF C.empG)
          (jRem * (C.tryJStepBound ℓ m nHi cMax y.length w.length + 1) + m + cMax + 4) := by
  induction jRem with
  | zero =>
    intro jCur v sB sU y w r_g_buf ℓ m nCur nHi cCur cMax B hm hn hc hOut hY hYT hW hWT hRG hBlk hXC
      hL hNCur hC hJCur hJRem hIC hUT hBndB hBndU hBndL hBndY hBndM
    dsimp only [tryAllJ]
    have hstep0 : C.N.step (C.cfgV .tryAllJ v empO sB sU C.empF C.empG) =
        some (C.cfgV .endJClearJCur (C.setOpt v none) empO sB sU C.empF C.empG) := by
      rw [step_ctrl]
      simp [ctrlStmt, TM2.stepAux, hJRem, List.head?_nil, List.tail_nil, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk empO sB f C.empF C.empG)
      funext k; cases k <;> simp [update, hJRem]
    have hclrJ := C.drainUnit_run (q := .endJClearJCur) (next := .endJClearC) (u := .jCurStk) rfl
      (C.setOpt v none) empO sB sU C.empF C.empG (List.replicate jCur ())
    simp only [List.length_replicate, setOpt_setOpt] at hclrJ
    have hclrJ_lhs : update sU .jCurStk (List.replicate jCur ()) = sU := by
      funext k; cases k <;> simp [update, hJCur]
    rw [hclrJ_lhs] at hclrJ
    have hclrC : ∀ (rem : ℕ) (v' : C.σN),
        rIn C.N
          (C.cfgV .endJClearC v' empO sB
            (update (update sU .jCurStk []) .cStk (List.replicate rem ())) C.empF C.empG)
          (C.cfgV .tryAllN (C.setOpt v' none) empO sB
            (update (update (update (update sU .jRemStk [])
              .jCurStk []) .cStk []) .nCurStk (List.replicate (nCur + 1) ())) C.empF C.empG)
          (rem + 1) := by
      intro rem; induction rem with
      | zero =>
        intro v'
        have hstep : C.N.step
            (C.cfgV .endJClearC v' empO sB
              (update (update sU .jCurStk []) .cStk []) C.empF C.empG) =
            some (C.cfgV .tryAllN (C.setOpt v' none) empO sB
              (update (update (update (update sU .jRemStk [])
                .jCurStk []) .cStk []) .nCurStk (List.replicate (nCur + 1) ())) C.empF C.empG) := by
          rw [step_ctrl]
          have hsrc : update (update sU .jCurStk []) .cStk [] .cStk = [] := by
            simp [update]
          simp [ctrlStmt, TM2.stepAux, hsrc, hNCur, List.head?_nil, List.tail_nil, setOpt, cfgV,
            List.replicate_succ]
          congr 1; congr 1
          apply congrArg (fun f => C.mkStk empO sB f C.empF C.empG)
          funext k; cases k <;> simp [update, hJRem]
        exact rIn_step hstep
      | succ r ih =>
        intro v'
        have hstep : C.N.step
            (C.cfgV .endJClearC v' empO sB
              (update (update sU .jCurStk []) .cStk (() :: List.replicate r ()))
              C.empF C.empG) =
            some (C.cfgV .endJClearC (C.setOpt v' (some none)) empO sB
              (update (update sU .jCurStk []) .cStk (List.replicate r ()))
              C.empF C.empG) := by
          rw [step_ctrl]
          have hsrc : update (update sU .jCurStk []) .cStk (() :: List.replicate r ()) .cStk =
              () :: List.replicate r () := by simp [update]
          simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV,
            update_idem]
          rfl
        have hrec := ih (C.setOpt v' (some none))
        simp only [setOpt_setOpt] at hrec
        rw [List.replicate_succ]
        exact rIn_step_trans hstep hrec
    have hclrC0 := hclrC cCur (C.setOpt v none)
    have hclrC_lhs : update (update sU .jCurStk []) .cStk (List.replicate cCur ()) =
        update sU .jCurStk [] := by
      funext k; cases k <;> simp [update, hC]
    rw [hclrC_lhs] at hclrC0
    refine ⟨C.setOpt v none, ?_⟩
    exact rIn_mono (rIn_step_trans hstep0 (rIn_trans hclrJ hclrC0)) (by omega)
  | succ jRem ih =>
    intro jCur v sB sU y w r_g_buf ℓ m nCur nHi cCur cMax B hm hn hc hOut hY hYT hW hWT hRG hBlk hXC
      hL hNCur hC hJCur hJRem hIC hUT hBndB hBndU hBndL hBndY hBndM
    let sU1 := update sU .jRemStk (List.replicate jRem ())
    have hstep0 : C.N.step (C.cfgV .tryAllJ v empO sB sU C.empF C.empG) =
        some (C.cfgV .pushN (C.setOpt v (some none)) empO sB sU1 C.empF C.empG) := by
      rw [step_ctrl]
      simp [ctrlStmt, TM2.stepAux, hJRem, List.replicate_succ, List.head?_cons, List.tail_cons,
        setOpt, cfgV, sU1]
      rfl
    have hBndU1 : ∀ k, (sU1 k).length ≤ B := by
      intro k; cases k <;> simp [sU1, update, hBndU]
      omega
    have htry := C.tryJ_run (C.setOpt v (some none)) sB sU1 y w r_g_buf ℓ m nCur nHi cCur cMax
      jCur jRem B (by omega) hn hc hOut hY hYT hW hWT hRG hBlk hXC
      (by simp [sU1, update, hL]) (by simp [sU1, update, hNCur])
      (by simp [sU1, update, hC]) (by simp [sU1, update, hJCur])
      (by simp [sU1, update]) (by simp [sU1, update, hIC])
      (by simp [sU1, update, hUT]) hBndB hBndU1 hBndL hBndY
    dsimp only [tryAllJ]
    cases hres : tryJ C.f C.invert_g y w (r_g_buf.take cCur) nCur ℓ m jCur with
    | some x' =>
      rw [hres] at htry
      have htot := rIn_step_trans hstep0 htry
      exact rIn_mono htot (by ring_nf; omega)
    | none =>
      rw [hres] at htry
      obtain ⟨v1, htry1⟩ := htry
      let sU2 := update sU1 .jCurStk (List.replicate (jCur + 1) ())
      have hBndU2 : ∀ k, (sU2 k).length ≤ B := by
        intro k; cases k <;> simp [sU2, sU1, update, hBndU]; all_goals omega
      have hrec := ih (jCur + 1) v1 sB sU2 y w r_g_buf ℓ m nCur nHi cCur cMax B
        (by omega) hn hc hOut hY hYT hW hWT hRG hBlk hXC
        (by simp [sU2, sU1, update, hL]) (by simp [sU2, sU1, update, hNCur])
        (by simp [sU2, sU1, update, hC]) (by simp [sU2, sU1, update])
        (by simp [sU2, sU1, update]) (by simp [sU2, sU1, update, hIC])
        (by simp [sU2, sU1, update, hUT]) hBndB hBndU2 hBndL hBndY hBndM
      cases hres2 : tryAllJ C.f C.invert_g y w (r_g_buf.take cCur) nCur ℓ m (jCur + 1) jRem with
      | some x' =>
        rw [hres2] at hrec
        have htot := rIn_step_trans hstep0 (rIn_trans htry1 hrec)
        exact rIn_mono htot (by ring_nf; omega)
      | none =>
        rw [hres2] at hrec
        obtain ⟨v2, hrec2⟩ := hrec
        have hsU_end : update (update (update (update sU2 .jRemStk [])
            .jCurStk []) .cStk []) .nCurStk (List.replicate (nCur + 1) ()) =
            update (update (update (update sU .jRemStk [])
              .jCurStk []) .cStk []) .nCurStk (List.replicate (nCur + 1) ()) := by
          funext k; cases k <;> simp [sU2, sU1, update]
        rw [hsU_end] at hrec2
        refine ⟨v2, ?_⟩
        exact rIn_mono (rIn_step_trans hstep0 (rIn_trans htry1 hrec2)) (by ring_nf; omega)
/- ## Phase 4: `tryAllN_run` -/
def tryNStepBound (ℓ m nHi cMax yLen wLen : ℕ) : ℕ :=
  3 * nHi + 2 * m + cMax +
    (C.D + 1) * (C.coins_g.eval (nHi + 1) * (3 * nHi + 4) + 5) +
    m * (C.tryJStepBound ℓ m nHi cMax yLen wLen + 1) + m + cMax + 15
lemma tryJStepBound_mono_wLen (ℓ m nHi cMax yLen : ℕ) {w1 w2 : ℕ} (h : w1 ≤ w2) :
    C.tryJStepBound ℓ m nHi cMax yLen w1 ≤ C.tryJStepBound ℓ m nHi cMax yLen w2 := by
  unfold tryJStepBound; omega
lemma tryAllN_run (nRem : ℕ) :
    ∀ (nCur : ℕ) (v : C.σN) (sB : AuxBool → List Bool) (sU : AuxUnit → List Unit)
      (y w r_g_buf : List Bool) (ℓ m nHi cMax wLen B : ℕ),
      nCur + nRem ≤ nHi → C.coins_g.eval nHi ≤ cMax →
      w.length ≤ wLen → r_g_buf.length ≤ cMax →
      sB .ioOut = [] → sB .yStk = y → sB .yTmp = [] →
      sB .wStk = w → sB .wTmp = [] → sB .rgBuf = r_g_buf →
      sB .blkRev = [] → sB .xCand = [] →
      sU .lStk = List.replicate ℓ () → sU .mStk = List.replicate m () →
      sU .nCurStk = List.replicate nCur () → sU .nRemStk = List.replicate nRem () →
      sU .cStk = [] → sU .jCurStk = [] → sU .jRemStk = [] →
      sU .iCnt = [] → sU .uTmp = [] →
      sU .pArg = [] → sU .pAcc = [] → sU .uTmp2 = [] →
      (∀ k, (sB k).length ≤ B) → (∀ k, (sU k).length ≤ B) →
      ℓ ≤ B → y.length ≤ B → m ≤ B → nHi ≤ B → cMax ≤ B →
      match tryAllN C.f C.invert_g C.coins_g y w r_g_buf ℓ m nCur nRem with
      | some x' =>
        rIn C.N (C.cfgV .tryAllN v empO sB sU C.empF C.empG) (haltList C.N x')
          (nRem * C.tryNStepBound ℓ m nHi cMax y.length wLen + 27 * B + 2 * ℓ + 35)
      | none =>
        ∃ v', rIn C.N (C.cfgV .tryAllN v empO sB sU C.empF C.empG)
          (C.cfgV .tryAllT v' empO
            (update (update sB .wStk []) .rgBuf [])
            (update (update sU .nRemStk []) .nCurStk []) C.empF C.empG)
          (nRem * C.tryNStepBound ℓ m nHi cMax y.length wLen + nHi + wLen + cMax + 5) := by
  induction nRem with
  | zero =>
    intro nCur v sB sU y w r_g_buf ℓ m nHi cMax wLen B hn hcMax hwLen hrgLen
      hOut hY hYT hW hWT hRG hBlk hXC
      hL hM hNCur hNRem hC hJCur hJRem hIC hUT hPA hPAc hUT2
      hBndB hBndU hBndL hBndY hBndM hBndN hBndC
    dsimp only [tryAllN]
    have hstep0 : C.N.step (C.cfgV .tryAllN v empO sB sU C.empF C.empG) =
        some (C.cfgV .endNClearNCur (C.setOpt v none) empO sB sU C.empF C.empG) := by
      rw [step_ctrl]
      simp [ctrlStmt, TM2.stepAux, hNRem, List.head?_nil, List.tail_nil, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk empO sB f C.empF C.empG)
      funext k; cases k <;> simp [update, hNRem]
    have hclrN := C.drainUnit_run (q := .endNClearNCur) (next := .endNClearW) (u := .nCurStk) rfl
      (C.setOpt v none) empO sB sU C.empF C.empG (List.replicate nCur ())
    simp only [List.length_replicate, setOpt_setOpt] at hclrN
    have hclrN_lhs : update sU .nCurStk (List.replicate nCur ()) = sU := by
      funext k; cases k <;> simp [update, hNCur]
    rw [hclrN_lhs] at hclrN
    have hclrW := C.drainBool_run (q := .endNClearW) (next := .endNClearRG) (b := .wStk) rfl
      (C.setOpt v none) empO sB (update sU .nCurStk []) C.empF C.empG w
    simp only [setOpt_setOpt] at hclrW
    have hclrW_lhs : update sB .wStk w = sB := by
      funext k; cases k <;> simp [update, hW]
    rw [hclrW_lhs] at hclrW
    have hclrRG := C.drainBool_run (q := .endNClearRG) (next := .tryAllT) (b := .rgBuf) rfl
      (C.setOpt v none) empO (update sB .wStk []) (update sU .nCurStk [])
      C.empF C.empG r_g_buf
    simp only [setOpt_setOpt] at hclrRG
    have hclrRG_lhs : update (update sB .wStk []) .rgBuf r_g_buf =
        update sB .wStk [] := by
      funext k; cases k <;> simp [update, hRG]
    rw [hclrRG_lhs] at hclrRG
    have hsU_end : update sU .nCurStk [] =
        update (update sU .nRemStk []) .nCurStk [] := by
      funext k; cases k <;> simp [update, hNRem]
    have htot := rIn_step_trans hstep0 (rIn_trans hclrN (rIn_trans hclrW hclrRG))
    rw [hsU_end] at htot
    refine ⟨C.setOpt v none, ?_⟩
    exact rIn_mono htot (by omega)
  | succ nRem ih =>
    intro nCur v sB sU y w r_g_buf ℓ m nHi cMax wLen B hn hcMax hwLen hrgLen
      hOut hY hYT hW hWT hRG hBlk hXC
      hL hM hNCur hNRem hC hJCur hJRem hIC hUT hPA hPAc hUT2
      hBndB hBndU hBndL hBndY hBndM hBndN hBndC
    let sU1 := update sU .nRemStk (List.replicate nRem ())
    have hstep0 : C.N.step (C.cfgV .tryAllN v empO sB sU C.empF C.empG) =
        some (C.cfgV .copyNCurToArg (C.setOpt v (some none)) empO sB sU1 C.empF C.empG) := by
      rw [step_ctrl]
      simp [ctrlStmt, TM2.stepAux, hNRem, List.replicate_succ, List.head?_cons, List.tail_cons,
        setOpt, cfgV, sU1]
      rfl
    have hcp := C.copyUnit_run (q := .copyNCurToArg) (next := .restNCurArg)
      (src := .nCurStk) (dst := .pArg) (tmp := .uTmp)
      (by decide) (by decide) (by decide) rfl
      (C.setOpt v (some none)) empO sB sU1 C.empF C.empG (List.replicate nCur ()) [] []
    simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hcp
    have hcp_lhs : update (update (update sU1 .nCurStk (List.replicate nCur ())) .pArg []) .uTmp [] = sU1 := by
      funext k; cases k <;> simp [sU1, update, hNCur, hPA, hUT]
    rw [hcp_lhs] at hcp
    have hrest : ∀ (a b : ℕ) (v' : C.σN),
        rIn C.N
          (C.cfgV .restNCurArg v' empO sB
            (update (update (update sU1 .pArg (List.replicate nCur ()))
              .uTmp (List.replicate a ())) .nCurStk (List.replicate b ())) C.empF C.empG)
          (C.cfgV (.polyAdd ⟨0, Nat.zero_lt_succ _⟩) (none, v'.2.1, true, v'.2.2.2.1, v'.2.2.2.2) empO sB
            (update (update (update sU1 .pArg (List.replicate nCur ()))
              .uTmp []) .nCurStk (List.replicate (a + b) ())) C.empF C.empG)
          (a + 1) := by
      intro a; induction a with
      | zero =>
        intro b v'
        have hstep : C.N.step
            (C.cfgV .restNCurArg v' empO sB
              (update (update (update sU1 .pArg (List.replicate nCur ()))
                .uTmp []) .nCurStk (List.replicate b ())) C.empF C.empG) =
            some (C.cfgV (.polyAdd ⟨0, Nat.zero_lt_succ _⟩)
              (none, v'.2.1, true, v'.2.2.2.1, v'.2.2.2.2) empO sB
              (update (update (update sU1 .pArg (List.replicate nCur ()))
                .uTmp []) .nCurStk (List.replicate b ())) C.empF C.empG) := by
          rw [step_ctrl]
          have hsrc : update (update (update sU1 .pArg (List.replicate nCur ()))
              .uTmp []) .nCurStk (List.replicate b ()) .uTmp = [] := by simp [update]
          simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
          congr 1; congr 1
          apply congrArg (fun f => C.mkStk empO sB f C.empF C.empG)
          funext k; cases k <;> simp [update]
        simpa using rIn_step hstep
      | succ a iha =>
        intro b v'
        have hstep : C.N.step
            (C.cfgV .restNCurArg v' empO sB
              (update (update (update sU1 .pArg (List.replicate nCur ()))
                .uTmp (() :: List.replicate a ())) .nCurStk (List.replicate b ())) C.empF C.empG) =
            some (C.cfgV .restNCurArg (C.setOpt v' (some none)) empO sB
              (update (update (update sU1 .pArg (List.replicate nCur ()))
                .uTmp (List.replicate a ())) .nCurStk (List.replicate (b + 1) ())) C.empF C.empG) := by
          rw [step_ctrl]
          have hsrc : update (update (update sU1 .pArg (List.replicate nCur ()))
              .uTmp (() :: List.replicate a ())) .nCurStk (List.replicate b ()) .uTmp =
              () :: List.replicate a () := by simp [update]
          simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV,
            List.replicate_succ]
          congr 1; congr 1
          apply congrArg (fun f => C.mkStk empO sB f C.empF C.empG)
          funext k; cases k <;> simp [update]
        have hrec := iha (b + 1) (C.setOpt v' (some none))
        have har : a + (b + 1) = a + 1 + b := by omega
        rw [har] at hrec
        rw [List.replicate_succ]
        exact rIn_step_trans hstep hrec
    have hr0 := hrest nCur 0 (C.setOpt v none)
    simp only [add_zero, List.replicate_zero] at hr0
    have hr0_lhs : update (update (update sU1 .pArg (List.replicate nCur ()))
        .uTmp (List.replicate nCur ())) .nCurStk [] =
        update (update (update sU1 .nCurStk []) .pArg (List.replicate nCur ()))
          .uTmp (List.replicate nCur ()) := by
      funext k; cases k <;> simp [update]
    let sU2 := update sU1 .pArg (List.replicate nCur ())
    have hr0_rhs : update (update (update sU1 .pArg (List.replicate nCur ()))
        .uTmp []) .nCurStk (List.replicate nCur ()) = sU2 := by
      funext k; cases k <;> simp [sU2, sU1, update, hNCur, hUT]
    rw [hr0_lhs, hr0_rhs] at hr0
    let vPoly : C.σN := (none, (C.setOpt v none).2.1, true, (C.setOpt v none).2.2.2.1, (C.setOpt v none).2.2.2.2)
    have hpoly := C.polyEval_run (C.setOpt v none).2.1 true (C.setOpt v none).2.2.2.1 (C.setOpt v none).2.2.2.2
      empO sB sU2 C.empF C.empG nCur
      (by simp [sU2, update]) (by simp [sU2, sU1, update, hPAc])
      (by simp [sU2, sU1, update, hUT]) (by simp [sU2, sU1, update, hUT2])
    let cCur := C.coins_g.eval nCur
    let sU3 := update sU2 .pAcc (List.replicate cCur ())
    have hpd : C.N.step (C.cfgV .polyDone vPoly empO sB sU3 C.empF C.empG) =
        some (C.cfgV .moveAccToCStk vPoly empO sB sU3 C.empF C.empG) := by
      rw [step_ctrl]; rfl
    have hmov := C.moveUnit_run (q := .moveAccToCStk) (next := .clearPArgN)
      (src := .pAcc) (dst := .cStk) (by decide) rfl
      vPoly empO sB sU2 C.empF C.empG (List.replicate cCur ()) []
    simp only [List.length_replicate, List.append_nil] at hmov
    have hmov_lhs : update (update sU2 .pAcc (List.replicate cCur ())) .cStk [] = sU3 := by
      funext k; cases k <;> simp [sU3, sU2, sU1, update, hC]
    have hmov_rhs : update (update sU2 .pAcc []) .cStk (List.replicate cCur ()) =
        update sU2 .cStk (List.replicate cCur ()) := by
      funext k; cases k <;> simp [sU2, sU1, update, hPAc]
    rw [hmov_lhs, hmov_rhs] at hmov
    have hclrP := C.drainUnit_run (q := .clearPArgN) (next := .copyMToJRem) (u := .pArg) rfl
      (C.setOpt vPoly none) empO sB (update sU1 .cStk (List.replicate cCur ()))
      C.empF C.empG (List.replicate nCur ())
    simp only [List.length_replicate, setOpt_setOpt] at hclrP
    have hclrP_lhs : update (update sU1 .cStk (List.replicate cCur ()))
        .pArg (List.replicate nCur ()) = update sU2 .cStk (List.replicate cCur ()) := by
      funext k; cases k <;> simp [sU2, update]
    have hclrP_rhs : update (update sU1 .cStk (List.replicate cCur ())) .pArg [] =
        update sU1 .cStk (List.replicate cCur ()) := by
      funext k; cases k <;> simp [sU1, update, hPA]
    rw [hclrP_lhs, hclrP_rhs] at hclrP
    let sU4 := update sU1 .cStk (List.replicate cCur ())
    have hcm := C.copyUnit_run (q := .copyMToJRem) (next := .restMJRem)
      (src := .mStk) (dst := .jRemStk) (tmp := .uTmp)
      (by decide) (by decide) (by decide) rfl
      (C.setOpt vPoly none) empO sB sU4 C.empF C.empG (List.replicate m ()) [] []
    simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hcm
    have hcm_lhs : update (update (update sU4 .mStk (List.replicate m ()))
        .jRemStk []) .uTmp [] = sU4 := by
      funext k; cases k <;> simp [sU4, sU1, update, hM, hJRem, hUT]
    rw [hcm_lhs] at hcm
    let sU5 := update sU4 .jRemStk (List.replicate m ())
    have hrm := C.moveUnit_run (q := .restMJRem) (next := .tryAllJ)
      (src := .uTmp) (dst := .mStk) (by decide) rfl
      (C.setOpt vPoly none) empO sB sU5 C.empF C.empG (List.replicate m ()) []
    simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hrm
    have hrm_lhs : update (update sU5 .uTmp (List.replicate m ())) .mStk [] =
        update (update (update sU4 .mStk []) .jRemStk (List.replicate m ()))
          .uTmp (List.replicate m ()) := by
      funext k; cases k <;> simp [sU5, update]
    have hrm_rhs : update (update sU5 .uTmp []) .mStk (List.replicate m ()) = sU5 := by
      funext k; cases k <;> simp [sU5, sU4, sU1, update, hM, hUT]
    rw [hrm_lhs, hrm_rhs] at hrm
    have hcCur_le : cCur ≤ cMax := le_trans (poly_eval_mono C.coins_g (by omega)) hcMax
    have hBndU5 : ∀ k, (sU5 k).length ≤ B := by
      intro k; cases k <;> simp [sU5, sU4, sU1, update, hBndU]; all_goals omega
    have hJ := C.tryAllJ_run m 0 (C.setOpt vPoly none) sB sU5 y w r_g_buf ℓ m nCur nHi cCur cMax B
      (by omega) (by omega) hcCur_le hOut hY hYT hW hWT hRG hBlk hXC
      (by simp [sU5, sU4, sU1, update, hL])
      (by simp [sU5, sU4, sU1, update, hNCur])
      (by simp [sU5, sU4, sU1, update])
      (by simp [sU5, sU4, sU1, update, hJCur])
      (by simp [sU5, sU4, sU1, update])
      (by simp [sU5, sU4, sU1, update, hIC])
      (by simp [sU5, sU4, sU1, update, hUT])
      hBndB hBndU5 hBndL hBndY hBndM
    have hsetup := rIn_step_trans hstep0 (rIn_trans hcp (rIn_trans hr0 (rIn_trans hpoly
      (rIn_step_trans hpd (rIn_trans hmov (rIn_trans hclrP (rIn_trans hcm hrm)))))))
    have hpoly_le : (C.D + 1) * (C.coins_g.eval (nCur + 1) * (3 * nCur + 4) + 5) ≤
        (C.D + 1) * (C.coins_g.eval (nHi + 1) * (3 * nHi + 4) + 5) := by
      apply Nat.mul_le_mul_left
      have h1 := poly_eval_mono C.coins_g (show nCur + 1 ≤ nHi + 1 by omega)
      have h2 : C.coins_g.eval (nCur + 1) * (3 * nCur + 4) ≤ C.coins_g.eval (nHi + 1) * (3 * nHi + 4) :=
        Nat.mul_le_mul h1 (by omega)
      omega
    have htryJ_mono : m * (C.tryJStepBound ℓ m nHi cMax y.length w.length + 1) ≤
        m * (C.tryJStepBound ℓ m nHi cMax y.length wLen + 1) :=
      Nat.mul_le_mul_left m (by have := C.tryJStepBound_mono_wLen ℓ m nHi cMax y.length hwLen; omega)
    have hnRem_succ : (nRem + 1) * C.tryNStepBound ℓ m nHi cMax y.length wLen =
        C.tryNStepBound ℓ m nHi cMax y.length wLen +
          nRem * C.tryNStepBound ℓ m nHi cMax y.length wLen := by ring
    dsimp only [tryAllN]
    cases hres : tryAllJ C.f C.invert_g y w (r_g_buf.take cCur) nCur ℓ m 0 m with
    | some x' =>
      rw [hres] at hJ
      have htot := rIn_trans hsetup hJ
      have hstep_le : 1 + (nCur + 1) + (nCur + 1) +
          (C.D + 1) * (C.coins_g.eval (nCur + 1) * (3 * nCur + 4) + 5) + 1 + (cCur + 1) +
          (nCur + 1) + (m + 1) + (m + 1) +
          (m * (C.tryJStepBound ℓ m nHi cMax y.length w.length + 1) + 27 * B + 2 * ℓ + 35) ≤
          C.tryNStepBound ℓ m nHi cMax y.length wLen + 27 * B + 2 * ℓ + 35 := by
        unfold tryNStepBound; omega
      exact rIn_mono htot (by omega)
    | none =>
      rw [hres] at hJ
      obtain ⟨v1, hJ1⟩ := hJ
      let sU6 := update (update (update (update sU5 .jRemStk [])
        .jCurStk []) .cStk []) .nCurStk (List.replicate (nCur + 1) ())
      have hBndU6 : ∀ k, (sU6 k).length ≤ B := by
        intro k; cases k <;> simp [sU6, sU5, sU4, sU1, update, hBndU]; all_goals omega
      have hrec := ih (nCur + 1) v1 sB sU6 y w r_g_buf ℓ m nHi cMax wLen B
        (by omega) hcMax hwLen hrgLen hOut hY hYT hW hWT hRG hBlk hXC
        (by simp [sU6, sU5, sU4, sU1, update, hL])
        (by simp [sU6, sU5, sU4, sU1, update, hM])
        (by simp [sU6, sU5, sU4, sU1, update])
        (by simp [sU6, sU5, sU4, sU1, update])
        (by simp [sU6, sU5, sU4, sU1, update])
        (by simp [sU6, sU5, sU4, sU1, update])
        (by simp [sU6, sU5, sU4, sU1, update])
        (by simp [sU6, sU5, sU4, sU1, update, hIC])
        (by simp [sU6, sU5, sU4, sU1, update, hUT])
        (by simp [sU6, sU5, sU4, sU1, update, hPA])
        (by simp [sU6, sU5, sU4, sU1, update, hPAc])
        (by simp [sU6, sU5, sU4, sU1, update, hUT2])
        hBndB hBndU6 hBndL hBndY hBndM hBndN hBndC
      have hstep_none_le : 1 + (nCur + 1) + (nCur + 1) +
          (C.D + 1) * (C.coins_g.eval (nCur + 1) * (3 * nCur + 4) + 5) + 1 + (cCur + 1) +
          (nCur + 1) + (m + 1) + (m + 1) +
          (m * (C.tryJStepBound ℓ m nHi cMax y.length w.length + 1) + m + cMax + 4) ≤
          C.tryNStepBound ℓ m nHi cMax y.length wLen := by
        unfold tryNStepBound; omega
      cases hres2 : tryAllN C.f C.invert_g C.coins_g y w r_g_buf ℓ m (nCur + 1) nRem with
      | some x' =>
        rw [hres2] at hrec
        have htot := rIn_trans hsetup (rIn_trans hJ1 hrec)
        exact rIn_mono htot (by omega)
      | none =>
        rw [hres2] at hrec
        obtain ⟨v2, hrec2⟩ := hrec
        have hsU_end : update (update sU6 .nRemStk []) .nCurStk [] =
            update (update sU .nRemStk []) .nCurStk [] := by
          funext k; cases k <;> simp [sU6, sU5, sU4, sU1, update, hC, hJCur, hJRem]
        rw [hsU_end] at hrec2
        refine ⟨v2, ?_⟩
        exact rIn_mono (rIn_trans hsetup (rIn_trans hJ1 hrec2)) (by omega)
/- ## Phase 3: `takeBool_run` and `tryAllT_run` -/
lemma takeBool_run (qTake qRest qRev qNext : CtrlΛI C.c C.k C.D)
    (cntK : AuxUnit) (dstK : AuxBool)
    (hcnt : cntK ≠ .uTmp) (hdstR : dstK ≠ .rStk) (hdstW : dstK ≠ .wTmp)
    (hmTake : C.ctrlStmt qTake =
      .pop (C.kU cntK) (fun s o => C.setOpt s (o.map fun _ => none))
        (.branch (fun s => s.1.isSome)
          (.push (C.kU .uTmp) (fun _ => ())
            (.pop (C.kB .rStk) (fun s o => C.setOpt s (o.map some))
              (.branch (fun s => s.1.isSome)
                (.push (C.kB .wTmp) (fun s => s.1 == some (some true)) (.goto fun _ => Sum.inl qTake))
                (.goto fun _ => Sum.inl qTake))))
          (.goto fun _ => Sum.inl qRest)))
    (hmRest : C.ctrlStmt qRest = C.moveUnitStmt qRest qRev .uTmp cntK)
    (hmRev : C.ctrlStmt qRev = C.moveBoolStmt qRev qNext .wTmp dstK)
    (v : C.σN) (sB : AuxBool → List Bool) (sU : AuxUnit → List Unit)
    (k : ℕ) (rs : List Bool)
    (hCnt : sU cntK = List.replicate k ()) (hUT : sU .uTmp = [])
    (hR : sB .rStk = rs) (hWT : sB .wTmp = []) (hDst : sB dstK = []) :
    rIn C.N (C.cfgV qTake v empO sB sU C.empF C.empG)
      (C.cfgV qNext (C.setOpt v none) empO
        (update (update sB .rStk (rs.drop k)) dstK (rs.take k)) sU C.empF C.empG)
      (3 * k + 3) := by
  have hloop : ∀ (a b : ℕ) (rem pre : List Bool) (v' : C.σN),
      rIn C.N
        (C.cfgV qTake v' empO
          (update (update sB .rStk rem) .wTmp pre)
          (update (update sU cntK (List.replicate a ())) .uTmp (List.replicate b ()))
          C.empF C.empG)
        (C.cfgV qRest (C.setOpt v' none) empO
          (update (update sB .rStk (rem.drop a)) .wTmp ((rem.take a).reverse ++ pre))
          (update (update sU cntK []) .uTmp (List.replicate (a + b) ()))
          C.empF C.empG)
        (a + 1) := by
    intro a; induction a with
    | zero =>
      intro b rem pre v'
      have hstep : C.N.step
          (C.cfgV qTake v' empO
            (update (update sB .rStk rem) .wTmp pre)
            (update (update sU cntK []) .uTmp (List.replicate b ()))
            C.empF C.empG) =
          some (C.cfgV qRest (C.setOpt v' none) empO
            (update (update sB .rStk rem) .wTmp pre)
            (update (update sU cntK []) .uTmp (List.replicate b ()))
            C.empF C.empG) := by
        rw [step_ctrl, hmTake]
        have hsrc : update (update sU cntK []) .uTmp (List.replicate b ()) cntK = [] := by
          simp [update, hcnt]
        simp [TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
        congr 1; congr 1
        apply congrArg (fun f => C.mkStk empO _ f C.empF C.empG)
        funext j; by_cases hj : j = .uTmp
        · subst hj; simp [update, hcnt, hcnt.symm]
        · by_cases hj2 : j = cntK
          · subst hj2; simp [update, hj]
          · simp [update, hj, hj2]
      simpa using rIn_step hstep
    | succ a iha =>
      intro b rem pre v'
      cases rem with
      | nil =>
        have hstep : C.N.step
            (C.cfgV qTake v' empO
              (update (update sB .rStk []) .wTmp pre)
              (update (update sU cntK (() :: List.replicate a ())) .uTmp (List.replicate b ()))
              C.empF C.empG) =
            some (C.cfgV qTake (C.setOpt v' none) empO
              (update (update sB .rStk []) .wTmp pre)
              (update (update sU cntK (List.replicate a ())) .uTmp (List.replicate (b + 1) ()))
              C.empF C.empG) := by
          rw [step_ctrl, hmTake]
          have hsrcU : update (update sU cntK (() :: List.replicate a ()))
              .uTmp (List.replicate b ()) cntK = () :: List.replicate a () := by
            simp [update, hcnt]
          have hsrcB : update (update sB .rStk []) .wTmp pre .rStk = [] := by
            simp [update]
          simp [TM2.stepAux, hsrcU, hsrcB, List.head?_cons, List.tail_cons, List.head?_nil,
            List.tail_nil, setOpt, cfgV, List.replicate_succ]
          congr 1; congr 1; congr 1
          · funext j; cases j <;> simp [update]
          · funext j; by_cases hj : j = .uTmp
            · subst hj; simp [update, hcnt, hcnt.symm]
            · by_cases hj2 : j = cntK
              · subst hj2; simp [update, hj]
              · simp [update, hj, hj2]
        have hrec := iha (b + 1) [] pre (C.setOpt v' none)
        simp only [setOpt_setOpt] at hrec
        have har : a + (b + 1) = a + 1 + b := by omega
        rw [har] at hrec
        rw [List.replicate_succ]
        simpa using rIn_step_trans hstep hrec
      | cons c cs =>
        have hstep : C.N.step
            (C.cfgV qTake v' empO
              (update (update sB .rStk (c :: cs)) .wTmp pre)
              (update (update sU cntK (() :: List.replicate a ())) .uTmp (List.replicate b ()))
              C.empF C.empG) =
            some (C.cfgV qTake (C.setOpt v' (some (some c))) empO
              (update (update sB .rStk cs) .wTmp (c :: pre))
              (update (update sU cntK (List.replicate a ())) .uTmp (List.replicate (b + 1) ()))
              C.empF C.empG) := by
          rw [step_ctrl, hmTake]
          have hsrcU : update (update sU cntK (() :: List.replicate a ()))
              .uTmp (List.replicate b ()) cntK = () :: List.replicate a () := by
            simp [update, hcnt]
          have hsrcB : update (update sB .rStk (c :: cs)) .wTmp pre .rStk =
              c :: cs := by simp [update]
          cases c <;> (
            simp [TM2.stepAux, hsrcU, hsrcB, List.head?_cons, List.tail_cons, setOpt, cfgV,
              List.replicate_succ]
            congr 1; congr 1; congr 1
            · funext j; cases j <;> simp [update]
            · funext j; by_cases hj : j = .uTmp
              · subst hj; simp [update, hcnt, hcnt.symm]
              · by_cases hj2 : j = cntK
                · subst hj2; simp [update, hj]
                · simp [update, hj, hj2])
        have hrec := iha (b + 1) cs (c :: pre) (C.setOpt v' (some (some c)))
        simp only [setOpt_setOpt] at hrec
        have har : a + (b + 1) = a + 1 + b := by omega
        rw [har] at hrec
        rw [List.replicate_succ]
        simpa [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc] using
          rIn_step_trans hstep hrec
  have h1 := hloop k 0 rs [] v
  simp only [add_zero, List.replicate_zero, List.append_nil] at h1
  have h1_lhsB : update (update sB .rStk rs) .wTmp [] = sB := by
    funext j; cases j <;> simp [update, hR, hWT]
  have h1_lhsU : update (update sU cntK (List.replicate k ())) .uTmp [] = sU := by
    funext j; by_cases hj : j = .uTmp
    · subst hj; simp [update, hUT, hcnt, hcnt.symm]
    · by_cases hj2 : j = cntK
      · subst hj2; simp [update, hCnt, hj]
      · simp [update, hj, hj2]
  rw [h1_lhsB, h1_lhsU] at h1
  let sB1 := update (update sB .rStk (rs.drop k)) .wTmp (rs.take k).reverse
  have h2 := C.moveUnit_run (q := qRest) (next := qRev) (src := .uTmp) (dst := cntK)
    hcnt.symm hmRest (C.setOpt v none) empO sB1 sU C.empF C.empG (List.replicate k ()) []
  simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at h2
  have h2_lhs : update (update sU .uTmp (List.replicate k ())) cntK [] =
      update (update sU cntK []) .uTmp (List.replicate k ()) := by
    funext j; by_cases hj : j = cntK
    · subst hj; simp [update, hcnt, hcnt.symm]
    · by_cases hj2 : j = .uTmp
      · subst hj2; simp [update, hcnt, hcnt.symm]
      · simp [update, hj, hj2]
  have h2_rhs : update (update sU .uTmp []) cntK (List.replicate k ()) = sU := by
    funext j; by_cases hj : j = cntK
    · subst hj; simp [update, hCnt, hcnt, hcnt.symm]
    · by_cases hj2 : j = .uTmp
      · subst hj2; simp [update, hUT, hj]
      · simp [update, hj, hj2]
  rw [h2_lhs, h2_rhs] at h2
  have h3 := C.moveBool_run (q := qRev) (next := qNext) (src := .wTmp) (dst := dstK)
    hdstW.symm hmRev (C.setOpt v none) empO (update sB .rStk (rs.drop k)) sU C.empF C.empG
    (rs.take k).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, setOpt_setOpt] at h3
  have h3_lhs : update (update (update sB .rStk (rs.drop k))
      .wTmp (rs.take k).reverse) dstK [] = sB1 := by
    funext j; by_cases hj : j = dstK
    · subst hj; simp [sB1, update, hdstR, hdstW, hDst]
    · simp [sB1, update, hj]
  have h3_rhs : update (update (update sB .rStk (rs.drop k)) .wTmp [])
      dstK (rs.take k) = update (update sB .rStk (rs.drop k)) dstK (rs.take k) := by
    funext j; by_cases hj : j = dstK
    · subst hj; simp [update]
    · by_cases hj2 : j = .wTmp
      · subst hj2; simp [update, hWT]
      · simp [update, hj, hj2]
  rw [h3_lhs, h3_rhs] at h3
  have htk_le : (rs.take k).length ≤ k := List.length_take_le k rs
  exact rIn_mono (rIn_trans h1 (rIn_trans h2 h3)) (by omega)
def tryTStepBound (ℓ m nLo nHi cMax yLen : ℕ) : ℕ :=
  5 * nLo + 3 * nHi + 4 * cMax +
    nHi * C.tryNStepBound ℓ m nHi cMax yLen nLo + 20
lemma tryAllT_run (tRem : ℕ) :
    ∀ (r_f : List Bool) (v : C.σN) (y : List Bool) (ℓ m nLo nSpan cMax B : ℕ),
      C.coins_g.eval (nLo + nSpan) ≤ cMax →
      ℓ ≤ B → m ≤ B → nLo + nSpan ≤ B → cMax ≤ B → tRem ≤ B →
      y.length ≤ B → r_f.length ≤ B →
      let sB : AuxBool → List Bool :=
        update (update empB .yStk y) .rStk r_f
      let sU : AuxUnit → List Unit := mkULoop ℓ m nLo nSpan tRem cMax
      rIn C.N (C.cfgV .tryAllT v empO sB sU C.empF C.empG)
        (haltList C.N
          (match tryAllT C.f C.invert_g C.coins_g y ℓ m nLo nSpan cMax tRem r_f with
           | some x' => x'
           | none => []))
        (tRem * C.tryTStepBound ℓ m nLo (nLo + nSpan) cMax y.length + 27 * B + 2 * ℓ + 35) := by
  induction tRem with
  | zero =>
    intro r_f v y ℓ m nLo nSpan cMax B hcMax hBndL hBndM hBndN hBndC hBndT hBndY hBndR sB sU
    dsimp only [tryAllT]
    have hstep0 : C.N.step (C.cfgV .tryAllT v empO sB sU C.empF C.empG) =
        some (C.cfgV (.clearAux 0) (C.setOpt v none) empO sB sU C.empF C.empG) := by
      rw [step_ctrl]
      have hsrc : sU .tStk = [] := by simp [sU, mkULoop]
      simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_nil, List.tail_nil, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk empO sB f C.empF C.empG)
      funext k; cases k <;> simp [sU, mkULoop, update]
    have hclr := C.clearAux_from_run 0 (by omega) (C.setOpt v none) empO sB sU
      (by simp [sB, empB, update])
    simp only [show (0 : ℕ) < 27 from by omega, dite_true, ↓reduceIte] at hclr
    have hx0 : sB .xCand = [] := by simp [sB, empB, update]
    rw [hx0] at hclr
    have haux_le : C.auxLenSum empO sB sU ≤ 27 * B := by
      apply C.auxLenSum_le empO sB sU B
      · intro k; simp [empO]
      · intro k; cases k <;> simp [sB, empB, update, hBndY, hBndR]
      · intro k; cases k <;> simp [sU, mkULoop, hBndL, hBndM, hBndC]; all_goals omega
    exact rIn_mono (rIn_step_trans hstep0 hclr) (by simp; omega)
  | succ tRem ih =>
    intro r_f v y ℓ m nLo nSpan cMax B hcMax hBndL hBndM hBndN hBndC hBndT hBndY hBndR sB sU
    let nHi := nLo + nSpan
    let sU1 := mkULoop ℓ m nLo nSpan tRem cMax
    have hstep0 : C.N.step (C.cfgV .tryAllT v empO sB sU C.empF C.empG) =
        some (C.cfgV .takeW (C.setOpt v (some none)) empO sB sU1 C.empF C.empG) := by
      rw [step_ctrl]
      have hsrc : sU .tStk = () :: List.replicate tRem () := by simp [sU, mkULoop, List.replicate_succ]
      simp [ctrlStmt, TM2.stepAux, hsrc, List.head?_cons, List.tail_cons, setOpt, cfgV]
      congr 1; congr 1
      apply congrArg (fun f => C.mkStk empO sB f C.empF C.empG)
      funext k; cases k <;> simp [sU1, sU, mkULoop, update]
    let w := r_f.take nLo
    let rest1 := r_f.drop nLo
    have htkW := C.takeBool_run .takeW .restNLoW .revW .takeRG .nLoStk .wStk
      (by decide) (by decide) (by decide) rfl rfl rfl
      (C.setOpt v (some none)) sB sU1 nLo r_f
      (by simp [sU1, mkULoop]) (by simp [sU1, mkULoop])
      (by simp [sB, update]) (by simp [sB, empB, update]) (by simp [sB, empB, update])
    simp only [setOpt_setOpt] at htkW
    let sB1 := update (update sB .rStk rest1) .wStk w
    let r_g_buf := rest1.take cMax
    let rest2 := rest1.drop cMax
    have htkRG := C.takeBool_run .takeRG .restCMaxRG .revRG .copyNLoToNCur .cMaxStk .rgBuf
      (by decide) (by decide) (by decide) rfl rfl rfl
      (C.setOpt v none) sB1 sU1 cMax rest1
      (by simp [sU1, mkULoop]) (by simp [sU1, mkULoop])
      (by simp [sB1, update]) (by simp [sB1, sB, empB, update])
      (by simp [sB1, sB, empB, update])
    simp only [setOpt_setOpt] at htkRG
    let sB2 := update (update sB1 .rStk rest2) .rgBuf r_g_buf
    have hcn1 := C.copyUnit_run (q := .copyNLoToNCur) (next := .restNLoNCur)
      (src := .nLoStk) (dst := .nCurStk) (tmp := .uTmp)
      (by decide) (by decide) (by decide) rfl
      (C.setOpt v none) empO sB2 sU1 C.empF C.empG (List.replicate nLo ()) [] []
    simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hcn1
    have hcn1_lhs : update (update (update sU1 .nLoStk (List.replicate nLo ()))
        .nCurStk []) .uTmp [] = sU1 := by
      funext k; cases k <;> simp [sU1, mkULoop, update]
    rw [hcn1_lhs] at hcn1
    let sU2 := update sU1 .nCurStk (List.replicate nLo ())
    have hrn1 := C.moveUnit_run (q := .restNLoNCur) (next := .copyNHiToNRem)
      (src := .uTmp) (dst := .nLoStk) (by decide) rfl
      (C.setOpt v none) empO sB2 sU2 C.empF C.empG (List.replicate nLo ()) []
    simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hrn1
    have hrn1_lhs : update (update sU2 .uTmp (List.replicate nLo ())) .nLoStk [] =
        update (update (update sU1 .nLoStk []) .nCurStk (List.replicate nLo ()))
          .uTmp (List.replicate nLo ()) := by
      funext k; cases k <;> simp [sU2, update]
    have hrn1_rhs : update (update sU2 .uTmp []) .nLoStk (List.replicate nLo ()) = sU2 := by
      funext k; cases k <;> simp [sU2, sU1, mkULoop, update]
    rw [hrn1_lhs, hrn1_rhs] at hrn1
    have hcn2 := C.copyUnit_run (q := .copyNHiToNRem) (next := .restNHiNRem)
      (src := .nHiStk) (dst := .nRemStk) (tmp := .uTmp)
      (by decide) (by decide) (by decide) rfl
      (C.setOpt v none) empO sB2 sU2 C.empF C.empG (List.replicate nSpan ()) [] []
    simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hcn2
    have hcn2_lhs : update (update (update sU2 .nHiStk (List.replicate nSpan ()))
        .nRemStk []) .uTmp [] = sU2 := by
      funext k; cases k <;> simp [sU2, sU1, mkULoop, update]
    rw [hcn2_lhs] at hcn2
    let sU3 := update sU2 .nRemStk (List.replicate nSpan ())
    have hrn2 := C.moveUnit_run (q := .restNHiNRem) (next := .tryAllN)
      (src := .uTmp) (dst := .nHiStk) (by decide) rfl
      (C.setOpt v none) empO sB2 sU3 C.empF C.empG (List.replicate nSpan ()) []
    simp only [List.length_replicate, List.append_nil, setOpt_setOpt] at hrn2
    have hrn2_lhs : update (update sU3 .uTmp (List.replicate nSpan ())) .nHiStk [] =
        update (update (update sU2 .nHiStk []) .nRemStk (List.replicate nSpan ()))
          .uTmp (List.replicate nSpan ()) := by
      funext k; cases k <;> simp [sU3, update]
    have hrn2_rhs : update (update sU3 .uTmp []) .nHiStk (List.replicate nSpan ()) = sU3 := by
      funext k; cases k <;> simp [sU3, sU2, sU1, mkULoop, update]
    rw [hrn2_lhs, hrn2_rhs] at hrn2
    have hw_le : w.length ≤ nLo := List.length_take_le nLo r_f
    have hrg_le : r_g_buf.length ≤ cMax := List.length_take_le cMax rest1
    have hrest2_le : rest2.length ≤ r_f.length := by
      dsimp only [rest2, rest1]; simp [List.length_drop]
    have hBndB2 : ∀ k, (sB2 k).length ≤ B := by
      intro k; cases k <;> simp [sB2, sB1, sB, empB, update, hBndY]; all_goals omega
    have hBndU3 : ∀ k, (sU3 k).length ≤ B := by
      intro k; cases k <;> simp [sU3, sU2, sU1, mkULoop, update, hBndL, hBndM, hBndC]; all_goals omega
    have hN := C.tryAllN_run nSpan nLo (C.setOpt v none) sB2 sU3 y w r_g_buf ℓ m nHi cMax nLo B
      (by omega) hcMax hw_le hrg_le
      (by simp [sB2, sB1, sB, empB, update])
      (by simp [sB2, sB1, sB, empB, update])
      (by simp [sB2, sB1, sB, empB, update])
      (by simp [sB2, sB1, sB, empB, update])
      (by simp [sB2, sB1, sB, empB, update])
      (by simp [sB2, sB1, sB, empB, update])
      (by simp [sB2, sB1, sB, empB, update])
      (by simp [sB2, sB1, sB, empB, update])
      (by simp [sU3, sU2, sU1, mkULoop, update])
      (by simp [sU3, sU2, sU1, mkULoop, update])
      (by simp [sU3, sU2, sU1, mkULoop, update])
      (by simp [sU3, sU2, sU1, mkULoop, update])
      (by simp [sU3, sU2, sU1, mkULoop, update])
      (by simp [sU3, sU2, sU1, mkULoop, update])
      (by simp [sU3, sU2, sU1, mkULoop, update])
      (by simp [sU3, sU2, sU1, mkULoop, update])
      (by simp [sU3, sU2, sU1, mkULoop, update])
      (by simp [sU3, sU2, sU1, mkULoop, update])
      (by simp [sU3, sU2, sU1, mkULoop, update])
      (by simp [sU3, sU2, sU1, mkULoop, update])
      hBndB2 hBndU3 hBndL hBndY hBndM hBndN hBndC
    have hsetup := rIn_step_trans hstep0 (rIn_trans htkW (rIn_trans htkRG
      (rIn_trans hcn1 (rIn_trans hrn1 (rIn_trans hcn2 hrn2)))))
    have hnSpan_mul : nSpan * C.tryNStepBound ℓ m nHi cMax y.length nLo ≤
        nHi * C.tryNStepBound ℓ m nHi cMax y.length nLo :=
      Nat.mul_le_mul_right _ (by omega)
    have htRem_succ : (tRem + 1) * C.tryTStepBound ℓ m nLo nHi cMax y.length =
        C.tryTStepBound ℓ m nLo nHi cMax y.length +
          tRem * C.tryTStepBound ℓ m nLo nHi cMax y.length := by ring
    dsimp only [tryAllT]
    cases hres : tryAllN C.f C.invert_g C.coins_g y w r_g_buf ℓ m nLo nSpan with
    | some x' =>
      rw [hres] at hN
      have htot := rIn_trans hsetup hN
      have hstep_le : 1 + (3 * nLo + 3) + (3 * cMax + 3) + (nLo + 1) + (nLo + 1) +
          (nSpan + 1) + (nSpan + 1) +
          (nSpan * C.tryNStepBound ℓ m nHi cMax y.length nLo + 27 * B + 2 * ℓ + 35) ≤
          C.tryTStepBound ℓ m nLo nHi cMax y.length + 27 * B + 2 * ℓ + 35 := by
        unfold tryTStepBound; omega
      dsimp only [nHi] at htRem_succ hstep_le
      exact rIn_mono htot (by dsimp only [nHi]; omega)
    | none =>
      rw [hres] at hN
      obtain ⟨v1, hN1⟩ := hN
      have hrec := ih rest2 v1 y ℓ m nLo nSpan cMax B hcMax hBndL hBndM hBndN hBndC
        (by omega) hBndY (le_trans hrest2_le hBndR)
      have hsB_eq : update (update sB2 .wStk []) .rgBuf [] =
          update (update empB .yStk y) .rStk rest2 := by
        funext k; cases k <;> simp [sB2, sB1, sB, empB, update]
      have hsU_eq : update (update sU3 .nRemStk []) .nCurStk [] =
          mkULoop ℓ m nLo nSpan tRem cMax := by
        funext k; cases k <;> simp [sU3, sU2, sU1, mkULoop, update]
      rw [hsB_eq, hsU_eq] at hN1
      have htot := rIn_trans hsetup (rIn_trans hN1 hrec)
      have hstep_none_le : 1 + (3 * nLo + 3) + (3 * cMax + 3) + (nLo + 1) + (nLo + 1) +
          (nSpan + 1) + (nSpan + 1) +
          (nSpan * C.tryNStepBound ℓ m nHi cMax y.length nLo + nHi + nLo + cMax + 5) ≤
          C.tryTStepBound ℓ m nLo nHi cMax y.length := by
        unfold tryTStepBound; omega
      dsimp only [nHi] at htRem_succ hstep_none_le
      exact rIn_mono htot (by dsimp only [nHi]; linarith [htRem_succ, hstep_none_le])
/- ## Main Polynomial-Time Theorem for `ampInvertF` -/
lemma ampInvertF_isPolyTime :
    Nonempty (TM2ComputableInPolyTime enc id (ampInvertF C.c C.k C.f C.invert_g C.coins_g)) := by
  let P_m : Polynomial ℕ := Polynomial.C 2 * (Polynomial.X + 1) ^ (C.c + 1)
  let P_nLo : Polynomial ℕ := Polynomial.C 2 * (Polynomial.X + 1) ^ (C.c + 2)
  let P_nHi : Polynomial ℕ := Polynomial.C (2 ^ (C.c + 3)) * (Polynomial.X + 1) ^ (C.c + 2)
  let P_T : Polynomial ℕ := ampTPoly C.c C.k
  let P_cMax : Polynomial ℕ := C.coins_g.comp P_nHi
  let P_cMax1 : Polynomial ℕ := C.coins_g.comp (P_nHi + 1)
  let P_B : Polynomial ℕ :=
    Polynomial.X + P_m + P_nLo + P_nHi + P_T + P_cMax + Polynomial.C 2 * Polynomial.X + 1
  let P_fOut : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush C.Mf.tm) * C.Mf.time
  let P_mgIn : Polynomial ℕ :=
    P_nHi + P_m * (Polynomial.C 2 * (Polynomial.X + P_fOut) + 1) + P_cMax + Polynomial.C 2
  let P_gOut : Polynomial ℕ := P_mgIn + Polynomial.C (tmMaxPush C.Mg.tm) * C.Mg.time.comp P_mgIn
  let P_tryJ : Polynomial ℕ :=
    Polynomial.C 2 * P_nHi + Polynomial.C 4 * P_m +
      P_m * (Polynomial.C 7 * Polynomial.X + Polynomial.C 2 * P_fOut + C.Mf.time + Polynomial.C 12) +
      Polynomial.C 6 * Polynomial.X + Polynomial.C 4 * Polynomial.X + P_nLo +
      Polynomial.C 4 * P_cMax + P_mgIn + C.Mg.time.comp P_mgIn + P_gOut + C.Mf.time + P_fOut +
      Polynomial.C 50
  let P_tryN : Polynomial ℕ :=
    Polynomial.C 3 * P_nHi + Polynomial.C 2 * P_m + P_cMax +
      Polynomial.C (C.D + 1) * (P_cMax1 * (Polynomial.C 3 * P_nHi + Polynomial.C 4) + Polynomial.C 5) +
      P_m * (P_tryJ + 1) + P_m + P_cMax + Polynomial.C 15
  let P_tryT : Polynomial ℕ :=
    Polynomial.C 5 * P_nLo + Polynomial.C 3 * P_nHi + Polynomial.C 4 * P_cMax +
      P_nHi * P_tryN + Polynomial.C 20
  let P_Bnp : Polynomial ℕ :=
    P_nHi + P_T.comp (Polynomial.X + 1) + Polynomial.C (C.c + (C.c + 3) * C.k + 10)
  let P_nonpow : Polynomial ℕ :=
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) +
      (Polynomial.C 25 * (Polynomial.X + 1) * P_Bnp + Polynomial.C 2 * Polynomial.X +
        Polynomial.C 5 * P_Bnp + Polynomial.C 50)
  let P_pow : Polynomial ℕ :=
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) +
      (Polynomial.C 20 * (Polynomial.X + 1) *
        (P_nHi + P_T + Polynomial.C (C.c + (C.c + 3) * C.k + 10))) +
      (Polynomial.C 4 * P_nHi + Polynomial.C 2 * P_nLo + P_cMax +
        Polynomial.C (C.D + 1) * (P_cMax1 * (Polynomial.C 3 * P_nHi + Polynomial.C 4) + Polynomial.C 5) +
        Polynomial.C 20) +
      (P_T * P_tryT + Polynomial.C 27 * P_B + Polynomial.C 2 * Polynomial.X + Polynomial.C 35)
  let P_time : Polynomial ℕ := P_nonpow + P_pow
  refine ⟨{
    tm := C.N
    inputAlphabet := Equiv.refl (Option Bool)
    outputAlphabet := Equiv.refl Bool
    time := P_time
    outputsFun := fun p => ?_
  }⟩
  rcases p with ⟨ℓ, y, r_f⟩
  let L := (enc (ℓ, y, r_f)).length
  have hL_eq : L = ℓ + y.length + r_f.length + 2 := by
    simp [L, enc, List.length_append, List.length_replicate]; omega
  have hℓ_le : ℓ ≤ L := by omega
  have hy_le : y.length ≤ L := by omega
  have hr_le : r_f.length ≤ L := by omega
  have hrun : rIn C.N (initList C.N (enc (ℓ, y, r_f)))
      (haltList C.N (ampInvertF C.c C.k C.f C.invert_g C.coins_g (ℓ, y, r_f)))
      (P_time.eval L) := by
    have hparse := C.parse_run ℓ y r_f
    let e := Nat.log 2 ℓ
    by_cases hpow : ℓ = 2 ^ e
    · -- Power-of-two case
      have hamp_eq : ampInvertF C.c C.k C.f C.invert_g C.coins_g (ℓ, y, r_f) =
          match tryAllT C.f C.invert_g C.coins_g y ℓ (2 ^ ((C.c + 1) * e + 1))
            (2 ^ ((C.c + 2) * e + 1)) (2 ^ ((C.c + 2) * (e + 1) + 1) - 2 ^ ((C.c + 2) * e + 1))
            (C.coins_g.eval (2 ^ ((C.c + 2) * (e + 1) + 1))) ((ampTPoly C.c C.k).eval ℓ) r_f with
          | some x' => x'
          | none => [] := by
        unfold ampInvertF
        dsimp only
        rw [if_pos hpow]
      rw [hamp_eq]
      let m := 2 ^ ((C.c + 1) * e + 1)
      let nLo := 2 ^ ((C.c + 2) * e + 1)
      let nHi := 2 ^ ((C.c + 2) * (e + 1) + 1)
      let T := (ampTPoly C.c C.k).eval ℓ
      let cMax := C.coins_g.eval nHi
      let sB0 := update (update empB .yStk y) .rStk r_f
      have hchk := C.checkPow2_pow_run ℓ e hpow sB0
      have hnLo_le_nHi : nLo ≤ nHi := Nat.pow_le_pow_right (by omega) (by nlinarith)
      have hsetup := C.setup_cMax_nSpan_run ℓ m nLo nHi T hnLo_le_nHi sB0
      let B := ℓ + m + nLo + nHi + T + cMax + y.length + r_f.length + 1
      have htryT := C.tryAllT_run T r_f C.initV y ℓ m nLo (nHi - nLo) cMax B
        (by rw [show nLo + (nHi - nLo) = nHi by omega])
        (by dsimp only [B]; linarith) (by dsimp only [B]; linarith)
        (by rw [show nLo + (nHi - nLo) = nHi by omega]; dsimp only [B]; linarith)
        (by dsimp only [B]; linarith) (by dsimp only [B]; linarith) (by dsimp only [B]; linarith)
        (by dsimp only [B]; linarith)
      simp only [show nLo + (nHi - nLo) = nHi by omega] at htryT
      have htot := rIn_trans hparse (rIn_trans hchk (rIn_trans hsetup htryT))
      have hm_le : m ≤ P_m.eval L := by
        have h1 : m = 2 * (2 ^ e) ^ (C.c + 1) := by
          dsimp only [m]; rw [pow_add, pow_one, mul_comm, mul_comm (C.c + 1) e, pow_mul]
        rw [h1, ← hpow]
        simp only [P_m, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _)
      have hnLo_le : nLo ≤ P_nLo.eval L := by
        have h1 : nLo = 2 * (2 ^ e) ^ (C.c + 2) := by
          dsimp only [nLo]; rw [pow_add, pow_one, mul_comm, mul_comm (C.c + 2) e, pow_mul]
        rw [h1, ← hpow]
        simp only [P_nLo, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _)
      have hnHi_le : nHi ≤ P_nHi.eval L := by
        have h1 : nHi = 2 ^ (C.c + 3) * (2 ^ e) ^ (C.c + 2) := by
          dsimp only [nHi]
          rw [show (C.c + 2) * (e + 1) + 1 = (C.c + 3) + e * (C.c + 2) by ring, pow_add, pow_mul]
        rw [h1, ← hpow]
        simp only [P_nHi, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have hT_le : T ≤ P_T.eval L := poly_eval_mono (ampTPoly C.c C.k) hℓ_le
      have hcMax_le : cMax ≤ P_cMax.eval L := by
        simpa [P_cMax, Polynomial.eval_comp] using poly_eval_mono C.coins_g hnHi_le
      have hcMax1_le : C.coins_g.eval (nHi + 1) ≤ P_cMax1.eval L := by
        simpa [P_cMax1, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one] using
          poly_eval_mono C.coins_g (show nHi + 1 ≤ P_nHi.eval L + 1 by omega)
      have hB_le : B ≤ P_B.eval L := by
        simp only [P_B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, B]
        omega
      have hfTime_le : C.Mf.time.eval ℓ ≤ C.Mf.time.eval L := poly_eval_mono C.Mf.time hℓ_le
      have hfOut_le : C.fOutMax ℓ ≤ P_fOut.eval L := by
        simp only [fOutMax, P_fOut, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        have hmul := Nat.mul_le_mul_left (tmMaxPush C.Mf.tm) hfTime_le
        omega
      have hmgIn_le : C.mgInMax ℓ m nHi cMax y.length ≤ P_mgIn.eval L := by
        simp only [mgInMax, P_mgIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one]
        have hmul : m * (2 * (y.length + C.fOutMax ℓ) + 1) ≤
            P_m.eval L * (2 * (L + P_fOut.eval L) + 1) :=
          Nat.mul_le_mul hm_le (by omega)
        omega
      have hMgTime_le : C.Mg.time.eval (C.mgInMax ℓ m nHi cMax y.length) ≤
          (C.Mg.time.comp P_mgIn).eval L := by
        simpa [Polynomial.eval_comp] using poly_eval_mono C.Mg.time hmgIn_le
      have hgOut_le : C.gOutMax (C.mgInMax ℓ m nHi cMax y.length) ≤ P_gOut.eval L := by
        simp only [gOutMax, P_gOut, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        have hmul := Nat.mul_le_mul_left (tmMaxPush C.Mg.tm) hMgTime_le
        omega
      have htryJ_le : C.tryJStepBound ℓ m nHi cMax y.length nLo ≤ P_tryJ.eval L := by
        simp only [tryJStepBound, P_tryJ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        have hmul : m * (7 * ℓ + 2 * C.fOutMax ℓ + C.Mf.time.eval ℓ + 12) ≤
            P_m.eval L * (7 * L + 2 * P_fOut.eval L + C.Mf.time.eval L + 12) :=
          Nat.mul_le_mul hm_le (by omega)
        omega
      have htryN_le : C.tryNStepBound ℓ m nHi cMax y.length nLo ≤ P_tryN.eval L := by
        simp only [tryNStepBound, P_tryN, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_one]
        have hmul1 : C.coins_g.eval (nHi + 1) * (3 * nHi + 4) ≤
            P_cMax1.eval L * (3 * P_nHi.eval L + 4) :=
          Nat.mul_le_mul hcMax1_le (by omega)
        have hmul2 : (C.D + 1) * (C.coins_g.eval (nHi + 1) * (3 * nHi + 4) + 5) ≤
            (C.D + 1) * (P_cMax1.eval L * (3 * P_nHi.eval L + 4) + 5) :=
          Nat.mul_le_mul_left _ (by omega)
        have hmul3 : m * (C.tryJStepBound ℓ m nHi cMax y.length nLo + 1) ≤
            P_m.eval L * (P_tryJ.eval L + 1) :=
          Nat.mul_le_mul hm_le (by omega)
        omega
      have htryT_le : C.tryTStepBound ℓ m nLo nHi cMax y.length ≤ P_tryT.eval L := by
        simp only [tryTStepBound, P_tryT, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        have hmul : nHi * C.tryNStepBound ℓ m nHi cMax y.length nLo ≤
            P_nHi.eval L * P_tryN.eval L :=
          Nat.mul_le_mul hnHi_le htryN_le
        omega
      have hT_tryT : T * C.tryTStepBound ℓ m nLo nHi cMax y.length ≤ P_T.eval L * P_tryT.eval L :=
        Nat.mul_le_mul hT_le htryT_le
      have hchk_le : 20 * (ℓ + 1) * (nHi + T + C.c + (C.c + 3) * C.k + 10) ≤
          20 * (L + 1) * (P_nHi.eval L + P_T.eval L + (C.c + (C.c + 3) * C.k + 10)) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 20 (by omega)) (by omega)
      have hsetup_mul : (C.D + 1) * (C.coins_g.eval (nHi + 1) * (3 * nHi + 4) + 5) ≤
          (C.D + 1) * (P_cMax1.eval L * (3 * P_nHi.eval L + 4) + 5) :=
        Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul hcMax1_le (show 3 * nHi + 4 ≤ 3 * P_nHi.eval L + 4 by omega); omega)
      have hP_eval : P_pow.eval L ≤ P_time.eval L := by
        simp only [P_time, Polynomial.eval_add]; omega
      have hP_pow : P_pow.eval L =
          (2 * L + 10) +
          (20 * (L + 1) * (P_nHi.eval L + P_T.eval L + (C.c + (C.c + 3) * C.k + 10))) +
          (4 * P_nHi.eval L + 2 * P_nLo.eval L + P_cMax.eval L +
            (C.D + 1) * (P_cMax1.eval L * (3 * P_nHi.eval L + 4) + 5) + 20) +
          (P_T.eval L * P_tryT.eval L + 27 * P_B.eval L + 2 * L + 35) := by
        simp [P_pow]
      dsimp only [m, nLo, nHi, T, cMax, B] at hchk_le hsetup_mul hT_tryT hnHi_le hnLo_le hcMax_le hB_le
      exact rIn_mono htot (by dsimp only [m, nLo, nHi, T, cMax, B]; linarith [hP_eval, hP_pow, hchk_le, hsetup_mul, hT_tryT, hnHi_le, hnLo_le, hcMax_le, hB_le, hℓ_le, hL_eq])
    · -- Non-power-of-two case
      have hamp_eq : ampInvertF C.c C.k C.f C.invert_g C.coins_g (ℓ, y, r_f) = [] := by
        unfold ampInvertF
        dsimp only
        rw [if_neg hpow]
      rw [hamp_eq]
      have hchk := C.checkPow2_nonpow_run ℓ hpow y r_f
      have htot := rIn_trans hparse hchk
      let B_np := 2 ^ (C.c + 3) * (ℓ + 1) ^ (C.c + 2) + (ampTPoly C.c C.k).eval (ℓ + 1) +
        C.c + (C.c + 3) * C.k + 10
      have hBnp_le : B_np ≤ P_Bnp.eval L := by
        simp only [P_Bnp, P_nHi, P_T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp, B_np]
        have h1 : 2 ^ (C.c + 3) * (ℓ + 1) ^ (C.c + 2) ≤ 2 ^ (C.c + 3) * (L + 1) ^ (C.c + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        have h2 : (ampTPoly C.c C.k).eval (ℓ + 1) ≤ (ampTPoly C.c C.k).eval (L + 1) :=
          poly_eval_mono (ampTPoly C.c C.k) (by omega)
        omega
      have hP_eval : P_nonpow.eval L ≤ P_time.eval L := by
        simp only [P_time, Polynomial.eval_add]; omega
      have hP_np : P_nonpow.eval L =
          (2 * L + 10) + (25 * (L + 1) * P_Bnp.eval L + 2 * L + 5 * P_Bnp.eval L + 50) := by
        simp [P_nonpow]
      have hmul : 25 * (ℓ + 1) * B_np ≤ 25 * (L + 1) * P_Bnp.eval L :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 25 (by omega)) hBnp_le
      dsimp only [B_np] at hmul hBnp_le
      exact rIn_mono htot (by linarith [hP_eval, hP_np, hmul, hBnp_le, hy_le, hr_le, hL_eq])
  have hrun' : rIn C.N
      (initList C.N (List.map (Equiv.refl (Option Bool)).invFun (enc (ℓ, y, r_f))))
      (haltList C.N (List.map (Equiv.refl Bool).invFun
        (ampInvertF C.c C.k C.f C.invert_g C.coins_g (ℓ, y, r_f))))
      (P_time.eval (enc (ℓ, y, r_f)).length) := by
    have h1 : ∀ {α : Type} (l : List α), List.map (Equiv.refl α).invFun l = l := fun l => by
      induction l with
      | nil => rfl
      | cons a t ih => exact congrArg (a :: ·) ih
    have hi : initList C.N (List.map (Equiv.refl (Option Bool)).invFun (enc (ℓ, y, r_f))) =
        initList C.N (enc (ℓ, y, r_f)) := congrArg (initList C.N) (h1 (enc (ℓ, y, r_f)))
    have ho : haltList C.N (List.map (Equiv.refl Bool).invFun
        (ampInvertF C.c C.k C.f C.invert_g C.coins_g (ℓ, y, r_f))) =
        haltList C.N (ampInvertF C.c C.k C.f C.invert_g C.coins_g (ℓ, y, r_f)) :=
      congrArg (haltList C.N) (h1 _)
    exact hi ▸ ho ▸ hrun
  exact ⟨⟨Classical.choose hrun', (Classical.choose_spec hrun').2⟩, (Classical.choose_spec hrun').1⟩
end ICtx
theorem ampInvertF_poly (c k : ℕ) (f : List Bool → List Bool)
    (invert_g : ℕ × List Bool × List Bool → List Bool) (coins_g : Polynomial ℕ)
    (hf : Nonempty (TM2ComputableInPolyTime id id f))
    (hinv : Nonempty (TM2ComputableInPolyTime enc id invert_g)) :
    Nonempty (TM2ComputableInPolyTime enc id (ampInvertF c k f invert_g coins_g)) := by
  rcases hf with ⟨Mf⟩
  rcases hinv with ⟨Mg⟩
  exact (ICtx.mk c k f invert_g coins_g Mf Mg).ampInvertF_isPolyTime
end YaoPartC
end

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H2 := by
  intro f c hf hweak
  cases c with
  | zero => exact False.elim (YaoPartA.case_c_zero f hweak YaoPartB.invert0_poly)
  | succ c' =>
    refine ⟨YaoPartA.ampG (c' + 1) f, YaoPartB.ampG_poly (c' + 1) f hf, ?_⟩
    intro invert_g coins_g hinv k
    exact YaoPartA.yao_amplification_security f (c' + 1) (Nat.succ_pos c') hweak invert_g coins_g k
      (YaoPartC.ampInvertF_poly (c' + 1) k f invert_g coins_g hf hinv)
