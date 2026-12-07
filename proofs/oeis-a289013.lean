import OMAStatements.S_oeis_a289013

namespace OMA.S_oeis_a289013

abbrev ones := Nat.count (fun i => W i = 1)

variable {l r : List ℕ} {x : ℕ}

abbrev good (l : List ℕ) := l.IsChain (fun x y => x + y ≤ 1)

-- Each complete pair contributes one 1, and passing to a longer input preserves the prefix.
lemma pass (r : List ℕ) : ∀ u : List ℕ, good u →
    step u <+: step (u ++ r) ∧ good (step u) ∧ (step u).head? = u.head? ∧
    u.length + u.length / 2 ≤ (step u).length ∧
    (u.length % 2 = 0 → step (u ++ r) = step u ++ step r ∧
      (step u).count 1 = u.length / 2 ∧ (step u).length + u.count 1 = 2 * u.length ∧
      u.count 1 ≤ u.length / 2)
  | [], _ => by simp [step, good]
  | [x], _ => by
    rcases r with _ | ⟨y, r⟩ <;> rcases x with _ | _ | x <;> (try rcases y with _ | _ | y) <;> simp [step, good]
  | x :: y :: u, h => by
    obtain ⟨hp, hg, hh, hl, he⟩ := pass r u h.tail.tail
    rcases x with _ | _ | x <;> rcases y with _ | _ | y <;>
      simp [step, good, List.isChain_cons, hp, hh] at h hg ⊢ <;> (repeat' apply And.intro) <;>
      first | omega | grind

lemma iter_spec : ∀ k, good (iter k) ∧ k + 2 ≤ (iter k).length ∧ iter k <+: iter (k + 1)
  | 0 => by decide
  | k + 1 => by
    obtain ⟨g, n, r, e⟩ := iter_spec k
    obtain ⟨p, h, _, z, _⟩ := pass r _ g
    refine ⟨h, ?_, ?_⟩
    · change _ ≤ (step _).length; omega
    · change step _ <+: step (iter (k + 1)); rwa [← e]

lemma iter_prefix {i j : ℕ} (h : i ≤ j) : iter i <+: iter j :=
  Nat.rel_of_forall_rel_succ_of_le _ (fun k => (iter_spec k).2.2) h

open List

lemma letter {k} (h : l ++ x :: r <+: iter k) : W l.length = x := by
  let i := l.length
  have := (iter_spec (i + 1)).2.1
  have hi : i < (iter (i + 1)).length := by omega
  have e := (h.trans (iter_prefix (le_max_left k (i + 1)))).getElem (i := i) (by simp [i])
  rw [W, getD_eq_getElem _ _ hi, (iter_prefix (le_max_right k (i + 1))).getElem hi, ← e]
  simp [i]

lemma read_prefix {k} (h : l ++ x :: r <+: iter k) : W l.length = x ∧ ones l.length = l.count 1 := by
  refine ⟨letter h, ?_⟩
  induction l using reverseRecOn generalizing x r with
  | nil => rfl
  | append_singleton l y ih =>
    have h' : l ++ y :: x :: r <+: iter k := by simpa using h
    simpa [ones, Nat.count_succ, count_singleton, letter h'] using ih h'

lemma a_of (t k : ℕ) (h : W t = 1) (hc : ones t + 1 = k) : a k = t + 1 := by
  simp [a, ← hc]
  exact Nat.nth_count h

-- In a pair beginning with x, the output's unique 1 has offset 2 - 2*x.
lemma pair (m : ℕ) : W (2 * m) ≤ 1 ∧ ones (2 * m) ≤ m ∧ ∃ t,
    t + ones (2 * m) + 2 * W (2 * m) = 4 * m + 2 ∧
    W t = 1 ∧ ones t = m := by
  let c := iter (2 * m + 1)
  have hc : 2 * m + 1 + 2 ≤ c.length := (iter_spec _).2.1
  let u := c.take (2 * m)
  have hu : u.length = 2 * m := by simp [u]; omega
  rcases h : c.drop (2 * m) with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> have hl := congrArg length h <;> simp at hl <;> try omega
  have hL : u ++ [x, y] <+: c := ⟨r, by simpa [u, h] using take_append_drop (2 * m) c⟩
  have hi := read_prefix hL
  obtain ⟨rest, hr⟩ := hL
  have g : good c := (iter_spec _).1
  rw [← hr] at g
  have hg := g.left_of_append
  have hxy : x + y ≤ 1 := by simpa [isChain_pair] using hg.right_of_append
  obtain ⟨ha, hb, hd, he⟩ := (pass [x, y] u hg.left_of_append).2.2.2.2 (by omega)
  have hpre : step u ++ step [x, y] <+: iter (2 * m + 2) := by
    change _ <+: step c
    rw [← hr, ← ha]
    exact (pass _ _ hg).1
  simp [hu] at hi hb hd he
  obtain ⟨z, s, e, hz, hn⟩ : ∃ z s : List ℕ, step [x, y] = z ++ 1 :: s ∧ z.length + 2 * x = 2 ∧ z.count 1 = 0 := by
    rcases x with _ | _ | x <;> rcases y with _ | _ | y <;>
      first | omega | exact ⟨[], _, rfl, rfl, rfl⟩ | exact ⟨[0, 0], _, rfl, rfl, rfl⟩
  have ⟨hw, ho⟩ := read_prefix (l := step u ++ z) (r := s) (x := 1) (by simpa [e] using hpre)
  simp [hn, hb] at hw ho
  exact ⟨by omega, by omega, _, by omega, hw, ho⟩

lemma pos_le (n N : ℕ) : a (n + 1) ≤ N ↔ n < ones N := by
  simpa [a] using (Nat.lt_nth_iff_count_lt (a := n) (b := N)
    (Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => by
      obtain ⟨-, -, t, -, h1, h2⟩ := pair (B + 1)
      have := hB h1
      have : ones t ≤ t := Nat.count_le _
      omega)).symm

noncomputable abbrev ρ := 2 + √2

-- The identity ρ * (4 - ρ) = 2 converts count bounds into position bounds.
lemma bounds (m : ℕ) : ρ * m < a (m + 1) ∧ (a (m + 1) : ℝ) < ρ * (m + 1) := by
  have s := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have h : 3 < ρ ∧ ρ < 4 := by dsimp [ρ]; constructor <;> nlinarith [Real.sqrt_nonneg 2]
  have p : 0 < ρ := by linarith [h.1]
  have d : 0 < 4 - ρ := by linarith [h.2]
  have e : ρ * (4 - ρ) = 2 := by dsimp [ρ]; nlinarith
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨hw, hc, t, ht, h₁, h₂⟩ := pair m
    have eq := a_of t (m + 1) h₁ (by omega)
    have lo : (ones (2 * m) : ℝ) < (4 - ρ) * m + 1 := by
      cases z : ones (2 * m) with
      | zero => simp; positivity
      | succ j =>
        have h₃ := (pos_le j (2 * m)).2 (by omega)
        rify at h₃
        apply (mul_lt_mul_iff_right₀ p).mp
        push_cast; rw [mul_add, mul_add, ← mul_assoc, e]; linarith [(ih j (by omega)).1]
    let j := ones (2 * m + 1)
    have hi : (4 - ρ) * (m + 1) < (j : ℝ) + 1 := by
      by_cases hj : j < m
      · have hn : 2 * m + 1 < a (j + 1) := lt_of_not_ge fun u => (Nat.lt_irrefl j) ((pos_le j _).1 u)
        have hn := Nat.succ_le_of_lt hn
        rify at hn
        apply (mul_lt_mul_iff_right₀ p).mp
        rw [← mul_assoc, e]; linarith [(ih _ hj).2]
      · push Not at hj; rify at hj
        nlinarith [mul_nonneg (sub_nonneg.mpr h.1.le) (Nat.cast_nonneg m)]
    have k : j = ones (2 * m) + W (2 * m) := by dsimp [j, ones]; rw [Nat.count_succ]; split <;> omega
    rify at k ht eq hw
    constructor <;> linarith

lemma window (n : ℕ) (hn : 1 ≤ n) : a n / n < ρ ∧ ρ - ρ / n < a n / n := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨hl, hu⟩ := bounds m
    rw [div_lt_iff₀ (by positivity), sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (by positivity)]
    push_cast; constructor <;> linarith

end OMA.S_oeis_a289013

open Filter OMA.S_oeis_a289013 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289013.main := by
  have b := (eventually_ge_atTop 1).mono window
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat ρ))
    tendsto_const_nhds (b.mono fun _ h => h.2.le) (b.mono fun _ h => h.1.le),
    fun n hn => ⟨sub_pos.mpr (window n hn).1, ?_⟩⟩
  have hs : √2 < 1.5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  by_cases h : 4 ≤ n
  · have : (4 : ℝ) ≤ n := by exact_mod_cast h
    linarith [(window n hn).2, (div_lt_one (by linarith : 0 < (n : ℝ))).mpr (show ρ < n by dsimp [ρ]; linarith)]
  interval_cases n <;> simp [a_of 2 1 (by decide) (by decide), a_of 4 2 (by decide) (by decide),
    a_of 7 3 (by decide) (by decide)] <;> linarith

