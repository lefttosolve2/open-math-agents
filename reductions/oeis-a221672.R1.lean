import OMAStatements.S_oeis_a221672

namespace OMA.R_oeis_a221672_R1

open OMA.S_oeis_a221672

private def indices (a d : ℤ) (L : ℕ) : Set ℕ :=
  {k | k < L ∧ ∃ r : ℤ, a + k * d = r ^ 2}

private theorem finiteIndices (a d : ℤ) (L : ℕ) : (indices a d L).Finite :=
  (Set.finite_lt_nat L).subset fun _ hk => hk.1

private theorem count_transfer {a d b e : ℤ} {L M : ℕ} (f : ℕ → ℕ)
    (hf : ∀ k ∈ indices a d L, f k ∈ indices b e M)
    (hi : Set.InjOn f (indices a d L)) : numSq a d L ≤ numSq b e M :=
  Set.ncard_le_ncard_of_injOn f hf hi (finiteIndices b e M)

private def root (i : ℕ) : ℤ := 3 * (i : ℤ) + 1 + (i % 2 : ℕ)

private theorem root_pos (i : ℕ) : 0 < root i := by unfold root; positivity

private theorem root_mono : StrictMono root := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold root
  omega

private theorem root_square (i : ℕ) : root i ^ 2 = 1 + 24 * (G i : ℤ) := by
  unfold root G
  by_cases hi : i % 2 = 1
  · rw [if_pos hi, hi]
    let k := (i + 1) / 2
    have hk : i + 1 = 2 * k := by dsimp [k]; omega
    have hkpos : 0 < k := by omega
    have hthree : 1 ≤ 3 * k := by omega
    have heven : (k * (3 * k - 1)) % 2 = 0 := by
      rw [Nat.mul_mod]
      by_cases h : k % 2 = 0
      · simp [h]
      · have h' : k % 2 = 1 := by omega
        have h'' : (3 * k - 1) % 2 = 0 := by omega
        simp [h', h'']
    have hhalf : 2 * (k * (3 * k - 1) / 2) = k * (3 * k - 1) := by omega
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hhalf
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hthree, Nat.cast_one] at hcast
    change (3 * (i : ℤ) + 1 + (1 : ℕ)) ^ 2 = 1 + 24 * ((k * (3 * k - 1) / 2 : ℕ) : ℤ)
    have hki : (i : ℤ) + 1 = 2 * (k : ℤ) := by exact_mod_cast hk
    rw [show (i : ℤ) = 2 * (k : ℤ) - 1 by omega]
    norm_num only [Nat.cast_one]
    calc
      _ = 1 + 12 * ((k : ℤ) * (3 * (k : ℤ) - 1)) := by ring
      _ = _ := by rw [← hcast]; ring
  · have hi0 : i % 2 = 0 := by omega
    rw [if_neg hi, hi0]
    let k := i / 2
    have hk : i = 2 * k := by dsimp [k]; omega
    have heven : (k * (3 * k + 1)) % 2 = 0 := by
      rw [Nat.mul_mod]
      by_cases h : k % 2 = 0
      · simp [h]
      · have h' : k % 2 = 1 := by omega
        have h'' : (3 * k + 1) % 2 = 0 := by omega
        simp [h', h'']
    have hhalf : 2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := by omega
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hhalf
    push_cast at hcast
    change (3 * (i : ℤ) + 1 + (0 : ℕ)) ^ 2 = 1 + 24 * ((k * (3 * k + 1) / 2 : ℕ) : ℤ)
    have hki : (i : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
    rw [hki]
    push_cast
    nlinarith only [hcast]

private theorem G_mono : StrictMono G := by
  intro i j hij
  have hroot := root_mono hij
  have hsq : root i ^ 2 < root j ^ 2 := by
    have h := mul_pos (sub_pos.mpr hroot) (add_pos (root_pos j) (root_pos i))
    nlinarith only [h]
  rw [root_square, root_square] at hsq
  omega

/-- All candidate lengths are attained by the progression with start 1 and step 24. -/
theorem constructive_upper (n : ℕ) : n ≤ numSq 1 24 (G (n - 1) + 1) := by
  have hn : (Set.Iio n).ncard = n := by rw [← Finset.coe_range]; simp
  calc n = (Set.Iio n).ncard := hn.symm
       _ ≤ numSq 1 24 (G (n - 1) + 1) := ?_
  apply Set.ncard_le_ncard_of_injOn G _ G_mono.injective.injOn (finiteIndices 1 24 _)
  intro i hi
  change i < n at hi
  refine ⟨by have := G_mono.monotone (show i ≤ n - 1 by omega); omega, root i, ?_⟩
  rw [root_square]
  ring

private theorem reverse_count (a d : ℤ) (L : ℕ) :
    numSq a d L ≤ numSq (a + ((L : ℤ) - 1) * d) (-d) L := by
  apply count_transfer (fun k => L - 1 - k)
  · intro k hk
    obtain ⟨hk, r, hr⟩ := hk
    refine ⟨by omega, r, ?_⟩
    have he : ((L - 1 - k : ℕ) : ℤ) + k = (L : ℤ) - 1 := by omega
    calc
      _ = a + (((L : ℤ) - 1) - (L - 1 - k : ℕ)) * d := by ring
      _ = a + k * d := by rw [show (L : ℤ) - 1 - (L - 1 - k : ℕ) = k by omega]
      _ = r ^ 2 := hr
  · intro i hi j hj he
    have hil : i < L := hi.1
    have hjl : j < L := hj.1
    dsimp at he
    omega

private theorem cancel_square {p : ℕ} (hp : p.Prime) {v r : ℤ}
    (h : (p : ℤ) ^ 2 * v = r ^ 2) : ∃ s : ℤ, v = s ^ 2 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr : (p : ℤ) ∣ r := by
    apply Int.natCast_dvd.mpr (Int.Prime.dvd_natAbs_of_coe_dvd_sq hp r ?_)
    exact ⟨(p : ℤ) * v, by rw [← h]; ring⟩
  obtain ⟨s, hs⟩ := hr
  refine ⟨s, mul_left_cancel₀ (pow_ne_zero 2 hp0) ?_⟩
  calc
    (p : ℤ) ^ 2 * v = r ^ 2 := h
    _ = (p : ℤ) ^ 2 * s ^ 2 := by rw [hs]; ring

private theorem index_square_dvd {p : ℕ} (hp : p.Prime) {a d : ℤ}
    (ha : (p : ℤ) ∣ a) (hd : (p : ℤ) ∣ d) {L k : ℕ} (hk : k ∈ indices a d L) :
    (p : ℤ) ^ 2 ∣ a + k * d := by
  obtain ⟨_, r, hr⟩ := hk
  have hterm : (p : ℤ) ∣ r ^ 2 := by
    rw [← hr]
    exact dvd_add ha (hd.trans (dvd_mul_left _ _))
  have hpr : (p : ℤ) ∣ r := Int.natCast_dvd.mpr
    (Int.Prime.dvd_natAbs_of_coe_dvd_sq hp r hterm)
  rw [hr]
  exact pow_dvd_pow_of_dvd hpr 2

private theorem divDecomp (k p : ℕ) : (k : ℤ) = (k % p : ℕ) + (p : ℤ) * (k / p : ℕ) := by
  exact_mod_cast (Nat.mod_add_div k p).symm

-- If the step contains only one factor p, every square lies in one index residue
-- class modulo p. Extract that class before dividing the terms by p².
private theorem compress {a d : ℤ} {n L p : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hc : n ≤ numSq a d L) (hp : p.Prime) (hpa : (p : ℤ) ∣ a) (hpd : (p : ℤ) ∣ d) :
    ∃ b e : ℤ, 0 < e ∧ e < d ∧ n ≤ numSq b e L := by
  obtain ⟨e, he⟩ := hpd
  have hpZ : 1 < (p : ℤ) := by exact_mod_cast hp.one_lt
  have hepos : 0 < e := by
    by_contra! h
    have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (p : ℤ) by omega) h
    omega
  have he_lt : e < d := by nlinarith only [he, mul_pos (show 0 < (p : ℤ) - 1 by omega) hepos]
  have hcard : 0 < (indices a d L).ncard := lt_of_lt_of_le hn hc
  obtain ⟨i, hi⟩ := (Set.ncard_pos (finiteIndices a d L)).mp hcard
  have hsq (k : ℕ) (hk : k ∈ indices a d L) : (p : ℤ) ^ 2 ∣ a + k * d :=
    index_square_dvd hp hpa ⟨e, he⟩ hk
  by_cases hcase : (p : ℤ) ∣ e
  · obtain ⟨f, hf⟩ := hcase
    have hdf : d = (p : ℤ) ^ 2 * f := by rw [he, hf]; ring
    have hfpos : 0 < f := by
      by_contra! h
      have hneg := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (p : ℤ)) h
      omega
    have hflt : f < d := by
      have hpp : 0 < (p : ℤ) ^ 2 - 1 := by nlinarith
      nlinarith only [hdf, mul_pos hpp hfpos]
    have ha : (p : ℤ) ^ 2 ∣ a := by
      have h := dvd_sub (hsq i hi) (show (p : ℤ) ^ 2 ∣ (i : ℤ) * d from
        (show (p : ℤ) ^ 2 ∣ d from ⟨f, hdf⟩).trans (dvd_mul_left _ _))
      simpa using h
    obtain ⟨b, hb⟩ := ha
    refine ⟨b, f, hfpos, hflt, hc.trans (count_transfer id ?_ (Set.injOn_id _))⟩
    intro k hk
    obtain ⟨hk, r, hr⟩ := hk
    refine ⟨hk, cancel_square hp (r := r) ?_⟩
    change (p : ℤ) ^ 2 * (b + (k : ℤ) * f) = r ^ 2
    calc
      _ = a + k * d := by rw [hb, hdf]; ring
      _ = r ^ 2 := hr
  · let r : ℕ := i % p
    have hres (k : ℕ) (hk : k ∈ indices a d L) : k % p = r := by
      have hsub := dvd_sub (hsq i hi) (hsq k hk)
      have hmul : (p : ℤ) ^ 2 ∣ (p : ℤ) * (((i : ℤ) - k) * e) := by
        rw [show (p : ℤ) * (((i : ℤ) - k) * e) = (a + i * d) - (a + k * d) by
          rw [he]; ring]
        exact hsub
      have hcancel : (p : ℤ) ∣ ((i : ℤ) - k) * e :=
        (mul_dvd_mul_iff_left (show (p : ℤ) ≠ 0 by omega)).mp (by simpa only [sq] using hmul)
      have hdiv := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hcancel).resolve_right hcase
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdiv)
    have heq (k : ℕ) (hk : k ∈ indices a d L) :
        a + (k : ℤ) * d = a + (r : ℤ) * d + (p : ℤ) ^ 2 * ((k / p : ℕ) * e) := by
      have hk' := divDecomp k p
      rw [hres k hk] at hk'
      conv_lhs => rw [hk', he]
      rw [he]
      ring
    have hstart : (p : ℤ) ^ 2 ∣ a + (r : ℤ) * d := by
      have hi' := hsq i hi
      rw [heq i hi] at hi'
      have h := dvd_sub hi' (dvd_mul_right ((p : ℤ) ^ 2) ((i / p : ℕ) * e))
      simpa using h
    obtain ⟨b, hb⟩ := hstart
    refine ⟨b, e, hepos, he_lt, hc.trans (count_transfer (fun k => k / p) ?_ ?_)⟩
    · intro k hk
      have h := heq k hk
      obtain ⟨hklt, s, hs⟩ := hk
      refine ⟨(Nat.div_le_self k p).trans_lt hklt, cancel_square hp (r := s) ?_⟩
      rw [hb, hs] at h
      linarith only [h, mul_add ((p : ℤ) ^ 2) b ((k / p : ℕ) * e)]
    · intro j hj k hk hjk
      change j / p = k / p at hjk
      have hj' := Nat.mod_add_div j p
      have hk' := Nat.mod_add_div k p
      rw [hres j hj, hjk] at hj'
      rw [hres k hk] at hk'
      exact hj'.symm.trans hk'

/-- At each feasible length a positive-step progression can be chosen primitive. -/
theorem primitive_witness {n L : ℕ} (hn : 0 < n)
    (h : ∃ a d : ℤ, d ≠ 0 ∧ n ≤ numSq a d L) :
    ∃ a : ℤ, ∃ d : ℕ, 0 < d ∧ a.natAbs.Coprime d ∧ n ≤ numSq a d L := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ a : ℤ, n ≤ numSq a d L := by
    obtain ⟨a, d, hd, hc⟩ := h
    by_cases hdpos : 0 < d
    · exact ⟨d.toNat, by omega, a, by simpa [Int.toNat_of_nonneg hdpos.le] using hc⟩
    · have hneg : 0 < -d := by omega
      exact ⟨(-d).toNat, by omega, a + ((L : ℤ) - 1) * d,
        by simpa [Int.toNat_of_nonneg hneg.le] using hc.trans (reverse_count a d L)⟩
  obtain ⟨hdpos, a, hc⟩ := Nat.find_spec hex
  refine ⟨a, Nat.find hex, hdpos, ?_, hc⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hcop
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hcop
  have hpa := Int.natCast_dvd.mpr (hpg.trans (Nat.gcd_dvd_left _ _))
  have hpd := Int.natCast_dvd_natCast.mpr (hpg.trans (Nat.gcd_dvd_right _ _))
  obtain ⟨b, e, he, hlt, hnew⟩ := compress hn (by exact_mod_cast hdpos) hc hp hpa hpd
  have hnlt : e.toNat < Nat.find hex := by omega
  exact Nat.find_min hex hnlt ⟨by omega, b, by simpa [Int.toNat_of_nonneg he.le] using hnew⟩

/-- The lower bound for primitive progressions whose step is divisible by 24. -/
def H1 : Prop := ∀ (n L : ℕ) (a : ℤ) (d : ℕ), 5 ≤ n → 0 < d →
  a.natAbs.Coprime d → 24 ∣ d → n ≤ numSq a d L → G (n - 1) + 1 ≤ L

/-- The lower bound for the remaining primitive progressions. -/
def H2 : Prop := ∀ (n L : ℕ) (a : ℤ) (d : ℕ), 5 ≤ n → 0 < d →
  a.natAbs.Coprime d → ¬24 ∣ d → n ≤ numSq a d L → G (n - 1) + 1 ≤ L

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a221672.main := by
  intro h₁ h₂ n hn
  have hw : ∃ a d : ℤ, d ≠ 0 ∧ n ≤ numSq a d (G (n - 1) + 1) :=
    ⟨1, 24, by decide, constructive_upper n⟩
  unfold A
  refine le_antisymm (csInf_le' hw) (le_csInf ⟨_, hw⟩ ?_)
  intro L hL
  obtain ⟨a, d, hd, hc, hs⟩ := primitive_witness (by omega : 0 < n) hL
  by_cases h : 24 ∣ d
  · exact h₁ n L a d hn hd hc h hs
  · exact h₂ n L a d hn hd hc h hs

end OMA.R_oeis_a221672_R1
