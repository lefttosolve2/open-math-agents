import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2
/- References:
Left to Solve contributors, low-digit count, 2026.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1.R1.H2.R1.lean
Left to Solve contributors, affine congruence count and carry from a digit, 2026.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R2.H2.R3.lean
Left to Solve contributors, shell incidence, 2026.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H3.R1.H1.R2.lean
Left to Solve contributors, cofactor carry equivalence, 2026.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R2.lean
-/

open Finset
open scoped Classical

private theorem card_low_digits_le {p : ℕ} (hp : 0 < p) :
    ∀ L : ℕ,
      ((range (p ^ L)).filter fun m => ∀ r < L, 2 * ((m / p ^ r) % p) < p).card ≤
        ((p + 1) / 2) ^ L
  | 0 => by
      calc ((range (p ^ 0)).filter _).card ≤ (range (p ^ 0)).card := card_filter_le _ _
        _ = 1 := by simp
        _ = ((p + 1) / 2) ^ 0 := by simp
  | L + 1 => by
      set S := (range (p ^ (L + 1))).filter fun m => ∀ r < L + 1, 2 * ((m / p ^ r) % p) < p
      set V := (range (p ^ L)).filter fun m => ∀ r < L, 2 * ((m / p ^ r) % p) < p
      have hcard : S.card ≤ (range ((p + 1) / 2) ×ˢ V).card := by
        refine Finset.card_le_card_of_injOn (fun m => (m % p, m / p)) ?_ ?_
        · intro m hm
          obtain ⟨hmr, hmd⟩ := mem_filter.mp hm
          have hmlt : m < p ^ (L + 1) := mem_range.mp hmr
          refine mem_product.mpr ⟨?_, ?_⟩
          · refine mem_range.mpr ?_
            dsimp only
            have h0 := hmd 0 (Nat.succ_pos L)
            simp only [pow_zero, Nat.div_one] at h0
            omega
          · refine mem_filter.mpr ⟨mem_range.mpr ?_, fun r hr => ?_⟩
            · dsimp only
              rw [pow_succ] at hmlt
              exact (Nat.div_lt_iff_lt_mul hp).mpr hmlt
            · dsimp only
              have hstep : m / p / p ^ r = m / p ^ (r + 1) := by
                rw [Nat.div_div_eq_div_mul, ← pow_succ']
              rw [hstep]
              exact hmd (r + 1) (Nat.succ_lt_succ hr)
        · intro m₁ _ m₂ _ hEq
          have h1 : m₁ % p = m₂ % p := congrArg Prod.fst hEq
          have h2 : m₁ / p = m₂ / p := congrArg Prod.snd hEq
          rw [← Nat.div_add_mod m₁ p, ← Nat.div_add_mod m₂ p, h1, h2]
      calc S.card ≤ (range ((p + 1) / 2) ×ˢ V).card := hcard
        _ = ((p + 1) / 2) * V.card := by rw [card_product, card_range]
        _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ L := Nat.mul_le_mul_left _ (card_low_digits_le hp L)
        _ = ((p + 1) / 2) ^ (L + 1) := (pow_succ' _ _).symm

private lemma congruence_count (M T q a : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M * (t + 1) ≡ a [MOD q])).card ≤ T / q + 1 := by
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t / q = u / q at heq
    rw [heq, hmod] at ht'
    omega

private lemma digit_mod (p q d r : ℕ) (hr : r < d) :
    ((q % p ^ d) / p ^ r) % p = (q / p ^ r) % p := by
  have hsplit : p ^ d = p ^ r * p ^ (d - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

private lemma sieve_prime_offset {M T p d i : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (hiM : i < M)
    (hlow : ((range (p ^ d)).filter (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p)).card ≤
      ((p + 1) / 2) ^ d) :
    ((range T).filter (fun t =>
      p ∣ M * (t + 1) - 1 - i ∧
      ∀ r ∈ range d, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p) < p)).card ≤
      (T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d := by
  have hcop : (p ^ (d + 1)).Coprime M :=
    Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hpM)
  let low := (range (p ^ d)).filter (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p)
  have hsub : ((range T).filter (fun t =>
      p ∣ M * (t + 1) - 1 - i ∧
      ∀ r ∈ range d, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p) < p)) ⊆
      low.biUnion (fun c => (range T).filter (fun t => M * (t + 1) ≡ p * c + i + 1 [MOD p ^ (d + 1)])) := by
    intro t ht
    obtain ⟨htT, hdvd, hdigits⟩ := mem_filter.mp ht
    let q := (M * (t + 1) - 1 - i) / p
    let c := q % p ^ d
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hpq : p * q = M * (t + 1) - 1 - i := Nat.mul_div_cancel' hdvd
    have hq_decomp : q = c + p ^ d * (q / p ^ d) := (Nat.mod_add_div q (p ^ d)).symm
    have hMt_eq : M * (t + 1) = (p * c + i + 1) + p ^ (d + 1) * (q / p ^ d) := by
      have hmul : p * q = p * c + p ^ (d + 1) * (q / p ^ d) := by
        conv_lhs => rw [hq_decomp]
        rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_succ']
      omega
    refine mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos d)), ?_⟩,
      mem_filter.mpr ⟨htT, ?_⟩⟩
    · intro r hr
      rw [digit_mod p q d r (mem_range.mp hr)]
      exact hdigits r hr
    · change M * (t + 1) % p ^ (d + 1) = (p * c + i + 1) % p ^ (d + 1)
      rw [hMt_eq, Nat.add_mul_mod_self_left]
  calc
    ((range T).filter (fun t =>
        p ∣ M * (t + 1) - 1 - i ∧
        ∀ r ∈ range d, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p) < p)).card
      ≤ (low.biUnion (fun c =>
          (range T).filter (fun t => M * (t + 1) ≡ p * c + i + 1 [MOD p ^ (d + 1)]))).card :=
        card_le_card hsub
    _ ≤ ∑ c ∈ low, ((range T).filter (fun t => M * (t + 1) ≡ p * c + i + 1 [MOD p ^ (d + 1)])).card :=
        card_biUnion_le
    _ ≤ ∑ _c ∈ low, (T / p ^ (d + 1) + 1) :=
        sum_le_sum fun c _ => congruence_count M T _ (p * c + i + 1) hcop
    _ = low.card * (T / p ^ (d + 1) + 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ ((p + 1) / 2) ^ d * (T / p ^ (d + 1) + 1) := Nat.mul_le_mul_right _ hlow
    _ = (T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d := Nat.mul_comm _ _

private theorem shell_incidence (X t : ℕ) (P : Finset ℕ)
    (primes : ∀ p ∈ P, p.Prime ∧ X < p ^ (t + 2)) :
    (∑ p ∈ P, X / p) ≤ (t + 1) * X := by
  let edge := fun p a : ℕ => p ∣ a + 1
  have fiber (a : ℕ) (ha : a ∈ range X) : (P.bipartiteBelow edge a).card ≤ t + 1 := by
    let D := P.filter (fun p => p ∣ a + 1)
    change D.card ≤ t + 1
    rcases D.eq_empty_or_nonempty with e|hn
    · simp [e]
    let q := D.min' hn
    have qD : q ∈ D := min'_mem _ _
    have prop := primes q (mem_filter.mp qD).1
    have sub : D ⊆ (a + 1).primeFactors := by
      intro p hp
      obtain ⟨pP, pd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(primes p pP).1, pd, Nat.succ_ne_zero _⟩
    have divides : (∏ p ∈ D, p) ∣ a + 1 := (prod_dvd_prod_of_subset D (a + 1).primeFactors (fun p => p) sub).trans (Nat.prod_primeFactors_dvd _)
    have lower : q ^ D.card ≤ ∏ p ∈ D, p := by
      calc q ^ D.card = ∏ _p ∈ D, q := (prod_const q).symm
           _ ≤ _ := prod_le_prod' (fun p hp => D.min'_le p hp)
    by_contra! more
    have bound := (Nat.pow_le_pow_right prop.1.pos (show t + 2 ≤ D.card by omega)).trans lower
    have top := bound.trans (Nat.le_of_dvd (Nat.succ_pos _) divides)
    have small := mem_range.mp ha
    omega
  have double := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=P) (t:=range X) edge
  calc (∑ p ∈ P, X / p) = ∑ p ∈ P, ((range X).bipartiteAbove edge p).card := by
           apply sum_congr rfl
           intro p _
           exact (Nat.card_multiples X p).symm
       _ = _ := double
       _ ≤ ∑ _a ∈ range X, (t + 1) := sum_le_sum fiber
       _ = (t + 1) * X := by simp [mul_comm]

private lemma carry_of_digit_exists {q p r : ℕ} (hd : p ≤ 2 * ((q / p ^ r) % p)) :
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j) := by
  have hquot := Nat.div_mul_le_self (q % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  refine ⟨r + 1, by omega, ?_⟩
  rw [pow_succ]
  calc
    p ^ r * p ≤ p ^ r * (2 * ((q / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
    _ = 2 * (((q / p ^ r) % p) * p ^ r) := by ring
    _ ≤ 2 * (q % (p ^ r * p)) := Nat.mul_le_mul_left _ hquot

private noncomputable def badAt (M T i p : ℕ) : Finset ℕ :=
  (range T).filter (fun t =>
    p ∣ M * (t + 1) - 1 - i ∧
    ∀ j : ℕ, 2 ≤ j → 2 * ((M * (t + 1) - 1) % p ^ j) < p ^ j)

private lemma badAt_card {M T i p e : ℕ} (hp : p.Prime) (hthree : 3 ≤ p)
    (hc : ¬ p ∣ M) (hiM : i + 1 < M) (hip : i < p) (scale : p ^ (e + 1) ≤ T) :
    ((badAt M T i p).card : ℚ) ≤ 2 * (2 / 3 : ℚ) ^ e * ((T / p : ℕ) : ℚ) := by
  have inc : badAt M T i p ⊆ (range T).filter (fun t =>
      p ∣ M * (t + 1) - 1 - i ∧
      ∀ r ∈ range e, 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p) < p) := by
    intro t ht
    obtain ⟨ht, hdvd, hquiet⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨ht, hdvd, fun r _ => ?_⟩
    let n := M * (t + 1) - 1
    have below : i ≤ n := by
      have large : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      dsimp [n]
      omega
    have last : n % p = i := by
      conv_lhs => rw [← Nat.sub_add_cancel below]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hip]
    by_contra! hdigit
    obtain ⟨j, hj, carry⟩ := carry_of_digit_exists hdigit
    let u := ((n - i) / p) % p ^ j
    have lift : p ^ (j + 1) ≤ 2 * (p * u + i) := by
      calc
        _ = p * p ^ j := pow_succ' _ _
        _ ≤ p * (2 * u) := Nat.mul_le_mul_left p carry
        _ = 2 * (p * u) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    obtain ⟨j', hj', carry'⟩ :=
      (OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2.higher_cofactor
        hp.pos last).2.mpr ⟨j, hj, lift⟩
    exact (Nat.not_lt_of_ge carry') (hquiet j' hj')
  have count := (card_le_card inc).trans (sieve_prime_offset hp hc (by omega) (by
    refine (card_le_card ?_).trans (card_low_digits_le hp.pos e)
    intro c hc
    obtain ⟨hc, quiet⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc, fun r hr => quiet r (mem_range.mpr hr)⟩))
  let Q := p ^ (e + 1)
  let b := (p + 1) / 2
  have qpos : 0 < Q := pow_pos hp.pos _
  have blocks : T / Q + 1 ≤ 2 * (T / Q) := by
    have : 1 ≤ T / Q := (Nat.le_div_iff_mul_le qpos).mpr (by simpa using scale)
    omega
  have slots : (T / Q) * p ^ e ≤ T / p := by
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    rw [Nat.mul_assoc, ← pow_succ, ← show Q = p ^ (e + 1) from rfl]
    exact Nat.div_mul_le_self T Q
  have pc : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  have small : (b : ℚ) / p ≤ 2 / 3 := by
    rw [div_le_div_iff₀ pc (by norm_num : (0 : ℚ) < 3)]
    exact_mod_cast (show b * 3 ≤ 2 * p by dsimp [b]; omega)
  have factor : (b : ℚ) ^ e ≤ (2 / 3 : ℚ) ^ e * (p : ℚ) ^ e := by
    apply (div_le_iff₀ (pow_pos pc e)).mp
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) small e
  have countQ : ((badAt M T i p).card : ℚ) ≤ ((T / Q : ℕ) + 1 : ℚ) * (b : ℚ) ^ e := by
    exact_mod_cast count
  have blocksQ : ((T / Q : ℕ) + 1 : ℚ) ≤ 2 * ((T / Q : ℕ) : ℚ) := by exact_mod_cast blocks
  have slotsQ : ((T / Q : ℕ) : ℚ) * (p : ℚ) ^ e ≤ ((T / p : ℕ) : ℚ) := by exact_mod_cast slots
  calc
    _ ≤ ((T / Q : ℕ) + 1 : ℚ) * (b : ℚ) ^ e := countQ
    _ ≤ (2 * ((T / Q : ℕ) : ℚ)) * ((2 / 3 : ℚ) ^ e * (p : ℚ) ^ e) :=
      mul_le_mul blocksQ factor (by positivity) (by positivity)
    _ = (2 * (2 / 3 : ℚ) ^ e) * (((T / Q : ℕ) : ℚ) * (p : ℚ) ^ e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left slotsQ (by positivity)
private def shellWeight (m : ℕ) : ℚ := 2 * ((4 : ℚ) * m + 21) * (2 / 3 : ℚ) ^ (4 * m + 17)

private lemma shellWeight_le (m : ℕ) : shellWeight m ≤ (1 / 2 : ℚ) ^ (m + 1) := by
  induction m with
  | zero => norm_num [shellWeight]
  | succ m ih =>
    have step : shellWeight (m + 1) ≤ shellWeight m * (1 / 2) := by
      unfold shellWeight
      rw [show 4 * (m + 1) + 17 = (4 * m + 17) + 4 by omega, pow_add]
      push_cast
      have h : (2 * (4 * ((m : ℚ) + 1) + 21)) * (2 / 3 : ℚ) ^ 4 ≤
          2 * (4 * (m : ℚ) + 21) * (1 / 2) := by
        norm_num
        linarith [Nat.cast_nonneg (α := ℚ) m]
      calc
        _ = (2 * (4 * ((m : ℚ) + 1) + 21) * (2 / 3 : ℚ) ^ 4) *
            (2 / 3 : ℚ) ^ (4 * m + 17) := by ring
        _ ≤ (2 * (4 * (m : ℚ) + 21) * (1 / 2)) * (2 / 3 : ℚ) ^ (4 * m + 17) :=
          mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring
    rw [pow_succ]
    exact step.trans (mul_le_mul_of_nonneg_right ih (by norm_num))

private lemma half_tail (A N : ℕ) :
    (∑ s ∈ range N, (1 / 2 : ℚ) ^ (A + s + 1)) ≤ (1 / 2 : ℚ) ^ A := by
  have geometric : (∑ s ∈ range N, (1 / 2 : ℚ) ^ (s + 1)) + (1 / 2 : ℚ) ^ N = 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, pow_succ (1 / 2 : ℚ) N]
      linarith
  calc
    _ = (1 / 2 : ℚ) ^ A * (∑ s ∈ range N, (1 / 2 : ℚ) ^ (s + 1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      rw [Nat.add_assoc, pow_add]
    _ ≤ (1 / 2 : ℚ) ^ A * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2) N]
    _ = _ := mul_one _
private lemma shell_card {M T i m : ℕ} (P : Finset ℕ) (hiM : i + 1 < M)
    (spec : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ M ∧ i < p ∧
      p ^ (4 * m + 18) ≤ T ∧ T < p ^ (4 * m + 22)) :
    ((P.biUnion (badAt M T i)).card : ℚ) ≤ shellWeight m * T := by
  classical
  have count := card_biUnion_le (s := P) (t := badAt M T i)
  have incidence := shell_incidence T (4 * m + 20) P fun p hp =>
    ⟨(spec p hp).1, (spec p hp).2.2.2.2.2⟩
  have castCount : ((P.biUnion (badAt M T i)).card : ℚ) ≤
      ∑ p ∈ P, ((badAt M T i p).card : ℚ) := by exact_mod_cast count
  have castInc : (∑ p ∈ P, ((T / p : ℕ) : ℚ)) ≤ (4 * (m : ℚ) + 21) * (T : ℚ) := by
    exact_mod_cast incidence
  calc
    _ ≤ ∑ p ∈ P, ((badAt M T i p).card : ℚ) := castCount
    _ ≤ ∑ p ∈ P, (2 * (2 / 3 : ℚ) ^ (4 * m + 17)) * ((T / p : ℕ) : ℚ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨prime, three, hc, hip, scale, _⟩ := spec p hp
      exact badAt_card prime three hc hiM hip scale
    _ = (2 * (2 / 3 : ℚ) ^ (4 * m + 17)) * (∑ p ∈ P, ((T / p : ℕ) : ℚ)) :=
      (mul_sum ..).symm
    _ ≤ (2 * (2 / 3 : ℚ) ^ (4 * m + 17)) * ((4 * (m : ℚ) + 21) * T) :=
      mul_le_mul_of_nonneg_left castInc (by positivity)
    _ = _ := by unfold shellWeight; ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  classical
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2.H1
  intro Pass k h d B M L depth base hM smooth T
  let A := h + Nat.clog 2 (8 * (k + 1))
  let X := (range T).filter (fun t => Pass k (2 ^ L) (M * (t + 1) - 1) ∧
    ¬Pass k B (M * (t + 1) - 1))
  let P := fun m : ℕ => (Ioc B (2 ^ L)).filter (fun p =>
    p.Prime ∧ p ^ (4 * m + 18) ≤ T ∧ T < p ^ (4 * m + 22))
  let row := fun i : ℕ => (range (T + 1)).biUnion (fun s => (P (A + s)).biUnion (badAt M T i))
  have cover : X ⊆ (range (k + 1)).biUnion row := by
    intro t ht
    obtain ⟨ht, good, fail⟩ := mem_filter.mp ht
    let n := M * (t + 1) - 1
    change ¬ (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
      ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) at fail
    push Not at fail
    obtain ⟨p, hp, hBp, i, hik, hdvd, quiet⟩ := fail
    have cutoff : p ≤ 2 ^ L := by
      by_contra! above
      obtain ⟨j,hj,carry⟩ := good p hp above i hik hdvd
      exact (Nat.not_lt_of_ge carry) (quiet j hj)
    have scale : p ^ d ≤ T := by
      change p ^ d ≤ 2 ^ (d * L)
      rw [Nat.mul_comm d L, pow_mul]
      exact Nat.pow_le_pow_left cutoff d
    have logLower := Nat.le_log_of_pow_le hp.one_lt scale
    have logUpper := Nat.log_le_self p T
    let s := (Nat.log p T - (4 * A + 18)) / 4
    have lo : 4 * (A + s) + 18 ≤ Nat.log p T := by dsimp [A, s]; omega
    have hi : Nat.log p T + 1 ≤ 4 * (A + s) + 22 := by dsimp [A, s]; omega
    have sRange : s ∈ range (T + 1) := mem_range.mpr (by dsimp [s]; omega)
    have Tpos : 0 < T := pow_pos (by decide : 0 < 2) _
    have pmem : p ∈ P (A + s) := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp,cutoff⟩, hp,
      (Nat.pow_le_pow_right hp.pos lo).trans (Nat.pow_log_le_self p Tpos.ne'),
      (Nat.lt_pow_succ_log_self hp.one_lt T).trans_le (Nat.pow_le_pow_right hp.pos hi)⟩
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_biUnion.mpr ⟨s,sRange,
      mem_biUnion.mpr ⟨p,pmem,mem_filter.mpr ⟨ht,hdvd,quiet⟩⟩⟩⟩
  have rowBound (i : ℕ) (hi : i ∈ range (k + 1)) :
      ((row i).card : ℚ) ≤ (1 / 2 : ℚ) ^ A * T := by
    have hik : i ≤ k := by have := mem_range.mp hi; omega
    have each (s : ℕ) : (((P (A + s)).biUnion (badAt M T i)).card : ℚ) ≤
        (1 / 2 : ℚ) ^ (A + s + 1) * T := by
      refine (shell_card (P (A + s)) (by omega) ?_).trans
        (mul_le_mul_of_nonneg_right (shellWeight_le _) (by positivity))
      intro p hp
      obtain ⟨iv, prime, lower, upper⟩ := mem_filter.mp hp
      have high := (mem_Ioc.mp iv).1
      exact ⟨prime, by omega, fun hd => (not_le_of_gt high) (smooth p prime hd),
        by omega, lower, upper⟩
    have count := card_biUnion_le (s := range (T + 1)) (t := fun s =>
      (P (A + s)).biUnion (badAt M T i))
    calc
      _ ≤ ∑ s ∈ range (T + 1), (((P (A + s)).biUnion (badAt M T i)).card : ℚ) := by
        exact_mod_cast count
      _ ≤ ∑ s ∈ range (T + 1), (1 / 2 : ℚ) ^ (A + s + 1) * T :=
        sum_le_sum (fun s _ => each s)
      _ = (∑ s ∈ range (T + 1), (1 / 2 : ℚ) ^ (A + s + 1)) * T := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (half_tail A (T + 1)) (by positivity)
  have allRows : (X.card : ℚ) ≤ ((k : ℚ) + 1) * ((1 / 2 : ℚ) ^ A * T) := by
    have count := (card_le_card cover).trans card_biUnion_le
    calc
      _ ≤ ∑ i ∈ range (k + 1), ((row i).card : ℚ) := by exact_mod_cast count
      _ ≤ ∑ _i ∈ range (k + 1), (1 / 2 : ℚ) ^ A * T := sum_le_sum rowBound
      _ = _ := by simp [nsmul_eq_mul]
  have cost : 2 ^ h * (k + 1) ≤ 2 ^ A := by
    dsimp [A]
    rw [pow_add]
    apply Nat.mul_le_mul_left
    exact (show k + 1 ≤ 8 * (k + 1) by omega).trans (Nat.le_pow_clog (by decide) _)
  have costQ : (2 : ℚ) ^ h * ((k : ℚ) + 1) ≤ (2 : ℚ) ^ A := by exact_mod_cast cost
  have boundQ : (2 : ℚ) ^ h * (X.card : ℚ) ≤ T := by
    calc
      _ ≤ (2 : ℚ) ^ h * (((k : ℚ) + 1) * ((1 / 2 : ℚ) ^ A * T)) :=
        mul_le_mul_of_nonneg_left allRows (by positivity)
      _ = ((2 : ℚ) ^ h * ((k : ℚ) + 1)) * ((1 / 2 : ℚ) ^ A * T) := by ring
      _ ≤ (2 : ℚ) ^ A * ((1 / 2 : ℚ) ^ A * T) :=
        mul_le_mul_of_nonneg_right costQ (by positivity)
      _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  exact_mod_cast boundQ
