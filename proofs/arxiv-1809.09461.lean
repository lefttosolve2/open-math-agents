import OMAStatements.S_arxiv_1809_09461

open scoped Function
open OMA.S_arxiv_1809_09461

private lemma odd_den (m : ℤ) (hm : Odd m) (e : ℕ) :
    ((m : ℚ) / (2 : ℚ) ^ e).den = 2 ^ e := by
  have hp : (0 : ℤ) < 2 ^ e := by positivity
  have hc : Nat.Coprime m.natAbs ((2 : ℤ) ^ e).natAbs := by
    simpa [Int.natAbs_pow] using (hm.natAbs.coprime_two_right.pow_right e)
  exact_mod_cast Rat.den_div_eq_of_coprime hp hc

private lemma odd_orbit (b d : ℤ) (hb : Odd b) (n : ℕ) :
    ∃ m : ℤ, Odd m ∧
      ((quadratic b d)^[n]) (-(b : ℚ) / 2) = (m : ℚ) / (2 : ℚ) ^ ((2 : ℕ) ^ n) := by
  induction n with
  | zero => exact ⟨-b, hb.neg, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm, heq⟩ := ih
    let q : ℤ := 2 ^ ((2 : ℕ) ^ n)
    have hq : Even q := (Int.even_pow' (by positivity)).mpr (by decide)
    have hm₂ : Odd (m ^ 2) := hm.pow
    have hq₂ : Even (q ^ 2) := hq.pow_of_ne_zero (by decide)
    refine ⟨m ^ 2 + b * m * q + d * q ^ 2,
      (hm₂.add_even (hq.mul_left _)).add_even (hq₂.mul_left _), ?_⟩
    have hqQ : (q : ℚ) = (2 : ℚ) ^ ((2 : ℕ) ^ n) := by simp [q]
    rw [Function.iterate_succ_apply', heq, quadratic, pow_succ (2 : ℕ), pow_mul]
    push_cast
    rw [hqQ]
    field_simp

private lemma normalized_parameter (c : ℤ)
    (hfin : (Set.range (fun n : ℕ => ((fun x : ℚ => x ^ 2 + c)^[n]) 0)).Finite) :
    c = 0 ∨ c = -1 ∨ c = -2 := by
  let g (x : ℤ) := x ^ 2 + c
  let u (n : ℕ) := (g^[n]) 0
  have step (n : ℕ) : u (n + 1) = (u n) ^ 2 + c := Function.iterate_succ_apply' g n 0
  have hcast (n : ℕ) : (u n : ℚ) = ((fun x : ℚ => x ^ 2 + c)^[n]) 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step, Function.iterate_succ_apply', Int.cast_add, Int.cast_pow, ih]
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have escape (N : ℕ) (a : ℤ) (ha : a ≤ u N)
      (hg : ∀ x : ℤ, a ≤ x → x + 1 ≤ g x) : False := by
    have hlower (n : ℕ) : a + n ≤ u (N + n) := by
      induction n with
      | zero => simpa using ha
      | succ n ih =>
        change a + ((n + 1 : ℕ) : ℤ) ≤ u ((N + n) + 1)
        rw [step (N + n), Int.natCast_succ]
        have hg' := hg (u (N + n)) (by omega)
        change u (N + n) + 1 ≤ u (N + n) ^ 2 + c at hg'
        omega
    obtain ⟨n, hn⟩ := exists_nat_gt (B - a)
    have hub := hB (Set.mem_range_self (N + n))
    rw [← hcast] at hub
    have hlo : (a : ℚ) + n ≤ (u (N + n) : ℚ) := by exact_mod_cast hlower n
    linarith
  by_contra! hc
  have hcases : 1 ≤ c ∨ c ≤ -3 := by omega
  rcases hcases with hcpos | hcneg
  · apply escape 0 0 (by rfl)
    intro x hx
    change x + 1 ≤ x ^ 2 + c
    by_cases hzero : x = 0
    · simpa [hzero] using hcpos
    · have hx1 : 1 ≤ x := by omega
      nlinarith [mul_nonneg (show 0 ≤ x - 1 by omega) hx]
  · apply escape 2 (-c)
    · change -c ≤ (0 ^ 2 + c) ^ 2 + c
      nlinarith [mul_nonneg (show 0 ≤ -c by omega) (show 0 ≤ -c - 2 by omega)]
    · intro x hx
      change x + 1 ≤ x ^ 2 + c
      have hx3 : 3 ≤ x := by omega
      nlinarith [mul_nonneg (show 0 ≤ x - 2 by omega) (show 0 ≤ x - 1 by omega)]

private lemma translated_orbit (b d a c : ℤ)
    (h : ∀ x : ℚ, quadratic b d (x - a) + a = x ^ 2 + c)
    (hcrit : -(b : ℚ) / 2 = -(a : ℚ)) (n : ℕ) :
    ((quadratic b d)^[n]) (-(b : ℚ) / 2) + a =
      ((fun x : ℚ => x ^ 2 + c)^[n]) 0 := by
  induction n with
  | zero => simp [hcrit]
  | succ n ih =>
    have hx := h (((quadratic b d)^[n]) (-(b : ℚ) / 2) + a)
    rw [add_sub_cancel_right, ih] at hx
    simpa only [Function.iterate_succ_apply'] using hx

private lemma finite_of_invariant (g : ℚ → ℚ) (S : Set ℚ) (hS : S.Finite)
    (hz : (0 : ℚ) ∈ S) (hstep : ∀ x ∈ S, g x ∈ S) :
    (Set.range (fun n : ℕ => (g^[n]) 0)).Finite := by
  apply hS.subset
  rintro _ ⟨n, rfl⟩
  change (g^[n]) 0 ∈ S
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hstep _ ih

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_09461.main := by
  intro b d
  constructor
  · intro hfinite
    have hb : Even b := by
      by_contra h
      have hodd := Int.not_even_iff_odd.mp h
      have hi : Function.Injective (fun n : ℕ => ((quadratic b d)^[n]) (-(b : ℚ) / 2)) := by
        intro i j hij
        obtain ⟨m, hm, hmi⟩ := odd_orbit b d hodd i
        obtain ⟨m', hm', hmj⟩ := odd_orbit b d hodd j
        change ((quadratic b d)^[i]) (-(b : ℚ) / 2) =
          ((quadratic b d)^[j]) (-(b : ℚ) / 2) at hij
        rw [hmi, hmj] at hij
        have hd := congrArg Rat.den hij
        rw [odd_den m hm, odd_den m' hm'] at hd
        have hp := Nat.pow_right_injective (show 1 < 2 by decide)
        exact hp (hp hd)
      exact Set.infinite_range_of_injective hi hfinite
    obtain ⟨a, ha⟩ := hb
    let c : ℤ := d + a - a ^ 2
    have h : ∀ x : ℚ, quadratic b d (x - a) + a = x ^ 2 + c := by
      intro x
      simp only [quadratic, c, ha, Int.cast_sub, Int.cast_add, Int.cast_pow]
      ring
    have hcrit : -(b : ℚ) / 2 = -(a : ℚ) := by rw [ha, Int.cast_add]; ring
    have hf := hfinite.image (fun x => x + (a : ℚ))
    have heq :
        (fun n : ℕ => ((quadratic b d)^[n]) (-(b : ℚ) / 2) + (a : ℚ)) =
          (fun n : ℕ => ((fun x : ℚ => x ^ 2 + c)^[n]) 0) :=
      funext (translated_orbit b d a c h hcrit)
    rw [← Set.range_comp', heq] at hf
    exact ⟨a, c, normalized_parameter c hf, h⟩
  · rintro ⟨a, c, hc, h⟩
    have hcrit : -(b : ℚ) / 2 = -(a : ℚ) := by
      have h0 := h 0
      have h1 := h 1
      simp only [quadratic] at h0 h1
      nlinarith
    have hf : (Set.range (fun n : ℕ => ((fun x : ℚ => x ^ 2 + c)^[n]) 0)).Finite := by
      rcases hc with rfl | rfl | rfl
      · apply finite_of_invariant _ ({0} : Set ℚ) (by simp) (by simp)
        intro x hx
        have hx' := Set.mem_singleton_iff.mp hx
        subst x
        norm_num
      · apply finite_of_invariant _ ({0, -1} : Set ℚ) (by simp) (by simp)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl <;> norm_num
      · apply finite_of_invariant _ ({0, -2, 2} : Set ℚ) (by simp) (by simp)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> norm_num
    apply (hf.image (fun x => x - (a : ℚ))).subset
    rintro _ ⟨n, rfl⟩
    refine ⟨_, Set.mem_range_self n, ?_⟩
    change ((fun x : ℚ => x ^ 2 + c)^[n]) 0 - (a : ℚ) =
      ((quadratic b d)^[n]) (-(b : ℚ) / 2)
    rw [← translated_orbit b d a c h hcrit n, add_sub_cancel_right]
