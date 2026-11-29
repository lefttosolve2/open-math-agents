import OMAStatements.S_arxiv_2510_01696

open OMA.S_arxiv_2510_01696

namespace SMIRWitness

private lemma binade (x : ℚ) (e : ℤ) (hx : 0 < x)
    (lo : (2 : ℚ)^e ≤ x) (hi : x < (2 : ℚ)^(e + 1)) : Int.log 2 x = e := by
  have h₁ := (Int.zpow_le_iff_le_log (R := ℚ) (b := 2) (by decide) hx).1 lo
  have h₂ := (Int.lt_zpow_iff_log_lt (R := ℚ) (b := 2) (by decide) hx).1 hi
  omega

private lemma nearestAt (x : ℚ) (k : ℤ) (lo : (k : ℚ) ≤ x)
    (hi : x < (k : ℚ) + 1 / 2) : nearestEven x = k := by
  have hf : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨lo, by linarith⟩
  unfold nearestEven
  simp only [hf]
  exact if_pos (by linarith)

private lemma nearestCast (k : ℤ) : nearestEven (k : ℚ) = k :=
  nearestAt _ _ le_rfl (by linarith)

private lemma flOne (p : ℕ) : fl p 1 = 1 := by
  have h := binade 1 0 (by norm_num) (by norm_num) (by norm_num)
  unfold fl
  simp only [one_ne_zero, ↓reduceIte, abs_one, h, zpow_zero, div_one, mul_one]
  have he : (2 : ℚ)^p = ((2^p : ℕ) : ℚ) := by push_cast; rfl
  rw [he]
  rw [show ((2^p : ℕ) : ℚ) = ((↑(2^p : ℕ) : ℤ) : ℚ) by push_cast; rfl, nearestCast]
  simp

private lemma flAdd (p : ℕ) (hp : 3 ≤ p) : fl p (1 + 1 / (2:ℚ)^p) = 1 + 1 / (2:ℚ)^p := by
  let q : ℚ := 2^p
  have hq : 8 ≤ q := by
    have hh : (2:ℚ)^3 ≤ (2:ℚ)^p := pow_le_pow_right₀ (by norm_num) hp
    norm_num at hh
    exact hh
  have qpos : 0 < q := by linarith
  have hi : 1 / q < 1 := (div_lt_iff₀ qpos).2 (by linarith)
  have hx : 0 < 1 + 1 / q := by positivity
  have hl : Int.log 2 |1 + 1 / q| = 0 := by
    rw [abs_of_pos hx]
    apply binade _ _ hx
    · change 1 ≤ 1 + 1 / q
      have : 0 ≤ 1 / q := by positivity
      linarith
    · change 1 + 1 / q < 2
      linarith
  have eq : q * (1 + 1 / q) = ((↑(2^p : ℕ) + 1 : ℤ) : ℚ) := by
    push_cast
    change q * (1 + 1 / q) = q + 1
    field_simp
  change fl p (1 + 1 / q) = _
  unfold fl
  rw [if_neg hx.ne', hl]
  simp only [zpow_zero, div_one]
  change (nearestEven (q * (1 + 1 / q)) : ℚ) / q = _
  rw [eq, nearestCast, ← eq]
  change _ = 1 + 1/q
  field_simp

private lemma flSub (p : ℕ) (hp : 3 ≤ p) : fl p (-1 + 1 / (2:ℚ)^p) = -1 + 1 / (2:ℚ)^p := by
  let q : ℚ := 2^p
  have hq : 8 ≤ q := by
    have hh : (2:ℚ)^3 ≤ (2:ℚ)^p := pow_le_pow_right₀ (by norm_num) hp
    norm_num at hh
    exact hh
  have qpos : 0 < q := by linarith
  have hi : 1 / q < 1 / 2 := (div_lt_iff₀ qpos).2 (by linarith)
  have hl : Int.log 2 |-1 + 1 / q| = -1 := by
    rw [abs_of_neg (by linarith)]
    apply binade
    · linarith
    · rw [show (2 : ℚ)^(-1 : ℤ) = 1/2 by norm_num]
      linarith
    · change -(-1 + 1/q) < 1
      have : 0 < 1 / q := by positivity
      linarith
  have eq : (q * 2) * (-1 + 1 / q) = ((-2 * ↑(2^p : ℕ) + 2 : ℤ) : ℚ) := by
    push_cast
    change (q * 2) * (-1 + 1 / q) = -2 * q + 2
    field_simp
  change fl p (-1 + 1 / q) = _
  unfold fl
  rw [if_neg (show -1 + 1 / q ≠ 0 by linarith), hl]
  rw [show (2 : ℚ) ^ (-1 : ℤ) = 1/2 by norm_num,
    show (2:ℚ)^p / (1/2) = q * 2 by dsimp [q]; ring]
  change (nearestEven ((q * 2) * (-1 + 1 / q)) : ℚ) / (q * 2) = _
  rw [eq, nearestCast, ← eq]
  change _ = -1 + 1/q
  field_simp

private lemma flProd (p : ℕ) (hp : 3 ≤ p) :
    fl p ((-1 + 1 / (2:ℚ)^p) * (1 + 1 / (2:ℚ)^p)) = -1 := by
  let q : ℚ := 2^p
  have hq : 8 ≤ q := by
    have hh : (2:ℚ)^3 ≤ (2:ℚ)^p := pow_le_pow_right₀ (by norm_num) hp
    norm_num at hh
    exact hh
  have qpos : 0 < q := by linarith
  have hi : 1 / q < 1 / 2 := (div_lt_iff₀ qpos).2 (by linarith)
  have hz : 0 < 1 / q := by positivity
  let t := (-1 + 1 / q) * (1 + 1 / q)
  have ht : t = -1 + (1 / q)^2 := by dsimp [t]; ring
  have tn : t < 0 := by rw [ht]; nlinarith
  have hl : Int.log 2 |t| = -1 := by
    rw [abs_of_neg tn, ht]
    apply binade
    · nlinarith
    · rw [show (2 : ℚ)^(-1 : ℤ) = 1/2 by norm_num]
      nlinarith
    · change -(-1 + (1/q)^2) < 1
      nlinarith
  let k : ℤ := -2 * ↑(2^p : ℕ)
  have hk : (k : ℚ) = -2 * q := by push_cast [k]; rfl
  have eq : (q * 2) * t = (k : ℚ) + 2 / q := by
    rw [ht, hk]
    field_simp
  have hr : nearestEven ((q * 2) * t) = k := by
    rw [eq]
    apply nearestAt
    · have : 0 ≤ 2 / q := by positivity
      linarith
    · have : 2 / q < 1 / 2 := (div_lt_iff₀ qpos).2 (by linarith)
      linarith
  change fl p t = -1
  unfold fl
  rw [if_neg tn.ne, hl]
  rw [show (2 : ℚ) ^ (-1 : ℤ) = 1/2 by norm_num,
    show (2:ℚ)^p / (1/2) = q * 2 by dsimp [q]; ring]
  change (nearestEven ((q * 2) * t) : ℚ) / (q * 2) = _
  rw [hr, hk]
  field_simp

private lemma scalarSafe (p : ℕ) {m a : ℚ} (ha : a ≠ 0) (hm : eps p ≤ m)
    (hm0 : 0 < m) : safe (n := 1) p m (fun _ _ => a) := by
  have e0 : 0 ≤ (eps p : ℝ) := by unfold eps; positivity
  have hm' : (eps p : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0' : 0 < (m : ℝ) := by exact_mod_cast hm0
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have apos : 0 < (a : ℝ)^2 := sq_pos_of_ne_zero ha'
  refine ⟨(a : ℝ)^2, (a : ℝ)^2, apos, ?_, ?_⟩
  · gcongr
  · intro x
    simp only [normSq, mulVec, Fin.sum_univ_one, mul_pow, and_self, le_refl]

private lemma identitySolve (p : ℕ) : stableSolve (n := 1) p 1 (fun _ _ => 1) id := by
  intro b hb
  refine ⟨hb, fun _ _ => 0, ?_, ?_⟩
  · have hzero : opNorm (fun (_ _ : Fin 1) => 0) = 0 := by
      unfold opNorm
      rw [show {r : ℝ | ∃ x : Fin 1 → ℝ, normSq x ≤ 1 ∧
        r = Real.sqrt (normSq (mulVec (fun _ _ => 0) x))} = {0} by
          ext r
          simp [normSq, mulVec]
          exact fun _ => ⟨fun _ => 0, by norm_num⟩,
        csSup_singleton]
    have hpos : 0 ≤ opNorm (fun (_ _ : Fin 1) => ((1 : ℚ) : ℝ)) := by
      unfold opNorm
      apply Real.sSup_nonneg
      rintro _ ⟨_, _, rfl⟩
      exact Real.sqrt_nonneg _
    rw [hzero]
    have : 0 ≤ (eps p : ℝ) := by unfold eps; positivity
    positivity
  · funext i
    simp [mulVec, Fin.eq_zero i]

private lemma scalarDot (p : ℕ) (x y : ℚ) :
    dot (n := 1) p (fun _ => x) (fun _ => y) = fl p (fl p (x * y)) := by
  simp [dot, List.ofFn_succ]

private lemma failure (p : ℕ) (hp : 3 ≤ p) :
    ∀ k, smIR (n := 1) p (fun _ _ => 1) (fun _ => 1 + 1 / (2:ℚ)^p)
      (fun _ => -1 + 1 / (2:ℚ)^p) (fun _ => 1) id k = none := by
  have hn : fl p (-1) = -1 := by
    have hl := binade 1 0 (by norm_num) (by norm_num) (by norm_num)
    unfold fl
    rw [if_neg (by norm_num), abs_neg, abs_one, hl, zpow_zero, div_one]
    dsimp only
    rw [mul_neg_one]
    have he : -(2:ℚ)^p = ((-(↑(2^p : ℕ) : ℤ)) : ℚ) := by push_cast; rfl
    have hr : nearestEven (-(2:ℚ)^p) = -(↑(2^p : ℕ) : ℤ) :=
      (congrArg nearestEven he).trans (nearestCast _)
    rw [hr]
    push_cast
    field_simp
  have hd : denominator (n := 1) p (fun _ => -1 + 1 / (2:ℚ)^p)
      (fun _ => 1 + 1 / (2:ℚ)^p) = 0 := by
    rw [denominator, scalarDot, flProd p hp, hn, add_neg_cancel]
    simp [fl]
  intro k
  induction k with
  | zero =>
      simp only [smIR, id_eq, hd, divide, ↓reduceIte]
      rfl
  | succ k ih =>
      simp only [smIR, ih]
      rfl

end SMIRWitness

open SMIRWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_01696.main) := by
  intro h
  obtain ⟨m, C, p₀, hm, _, _, h⟩ := h 1 1 (by norm_num) (by norm_num)
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / m)
  let p := max (max p₀ 3) j
  have hp : 3 ≤ p := by omega
  have hpp : p₀ ≤ p := by omega
  have hε : eps p ≤ m := by
    have hjp : (j : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show j ≤ p by omega)
    have hpq : (p : ℚ) < (2 : ℚ)^p := by exact_mod_cast (Nat.lt_two_pow_self (n := p))
    have hq : 0 < (2 : ℚ)^p := by positivity
    have hb : 1 < (2 : ℚ)^p * m := (div_lt_iff₀ hm).1 ((hj.trans_le hjp).trans hpq)
    unfold eps
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hB : (update (n := 1) (fun _ _ => 1) (fun _ => 1 + 1 / (2:ℚ)^p)
      (fun _ => -1 + 1 / (2:ℚ)^p)) = fun _ _ => (1 / (2:ℚ)^p)^2 := by
    funext i j
    unfold update
    ring
  obtain ⟨k, x, hk, _⟩ := h p hpp (fun _ _ => 1)
    (fun _ => 1 + 1 / (2:ℚ)^p) (fun _ => -1 + 1 / (2:ℚ)^p) (fun _ => 1) id
    (fun _ _ => flOne p) (fun _ => flAdd p hp) (fun _ => flSub p hp) (fun _ => flOne p)
    (identitySolve p) (scalarSafe p one_ne_zero hε hm)
    (hB ▸ scalarSafe p (by positivity) hε hm)
  rw [failure p hp k] at hk
  cases hk
