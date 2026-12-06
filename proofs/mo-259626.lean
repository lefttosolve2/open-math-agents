import OMAStatements.S_mo_259626

/-!
# Proof of MathOverflow 259626 (Local value distributions and gaps of integer polynomials)

1. `ValueGaps`: We construct infinitely many primes `p₀ < p₁ < ⋯` congruent to `3 (mod 4)` (using
   `4 * (M !) - 1` having a prime factor `≡ 3 (mod 4)` exceeding `M`). By an inductive Chinese
   Remainder construction, for any `L, B : ℕ` we find `N ≥ B` with `N + i ≡ p_i (mod p_i^2)` for
   all `i < L`. Since `p_i ≡ 3 (mod 4)` cannot divide `x^2 + y^2` unless `p_i^2 ∣ x^2 + y^2`, no
   `N + i` is a sum of two squares, so `(N : ℤ) + i + 1 ≠ 1 + x^2 + y^2`.
2. `LocalBound`: Partitioning `ℤ^k` into residue cubes `a * q + [0, q - 1]^k`, every interior cube
   contributes `0` discrepancy (`q^k * ν - ν * q^k = 0`), every boundary cube has discrepancy at
   most `ν * (q^k - ν) ≤ q^k * min ν (q^k - ν)`, and walking coordinatewise from an inside point to
   an outside point injects every boundary cube into `Fin k × (Fin (k - 1) → Icc (-R) R) × Fin (q - 1)`,
   bounding the boundary cube count by `k * (q - 1) * (2R + 1)^(k - 1)`.
-/

namespace OMA.P_mo_259626

open OMA.S_mo_259626

/-! ### Part 1: `ValueGaps` -/

private lemma list_prod_mod_four_eq_one :
    ∀ L : List ℕ, (∀ p ∈ L, p % 4 = 1) → L.prod % 4 = 1
  | [], _ => by simp
  | p :: ps, h => by
    rw [List.prod_cons, Nat.mul_mod]
    have hp := h p List.mem_cons_self
    have hps := list_prod_mod_four_eq_one ps (fun q hq => h q (List.mem_cons_of_mem p hq))
    rw [hp, hps]

private lemma exists_prime_mod_four_eq_three_gt (M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 4 = 3 := by
  let M' := max M 2
  let N := 4 * M'.factorial - 1
  have hN_gt1 : 1 < N := by
    have h2 : 2 ≤ M'.factorial := by
      have : 2 ≤ M' := le_max_right M 2
      exact le_trans this (Nat.self_le_factorial M')
    dsimp [N]
    omega
  have hN_mod : N % 4 = 3 := by
    dsimp [N]
    have h4 : 4 ≤ 4 * M'.factorial := by omega
    omega
  have hex : ∃ p ∈ N.primeFactorsList, p % 4 = 3 := by
    by_contra hno
    push Not at hno
    have hne2 : ∀ p ∈ N.primeFactorsList, p ≠ 2 := by
      intro p hp hp2
      subst hp2
      have hdvd : 2 ∣ N := Nat.dvd_of_mem_primeFactorsList hp
      omega
    have hall1 : ∀ p ∈ N.primeFactorsList, p % 4 = 1 := by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactorsList hp
      have hp2 := hne2 p hp
      have hp3 := hno p hp
      have hodd : p % 2 = 1 := by
        rcases hprime.eq_two_or_odd with rfl | h
        · exact absurd rfl hp2
        · exact h
      omega
    have hprod := list_prod_mod_four_eq_one N.primeFactorsList hall1
    rw [Nat.prod_primeFactorsList (by omega)] at hprod
    omega
  obtain ⟨p, hp_mem, hp_mod⟩ := hex
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
  have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactorsList hp_mem
  have hp_gt : M < p := by
    by_contra hle
    have hp_le_M' : p ≤ M' := le_trans (Nat.le_of_not_lt hle) (le_max_left M 2)
    have hp_dvd_fac : p ∣ M'.factorial := Nat.dvd_factorial hp_prime.pos hp_le_M'
    have hp_dvd_4fac : p ∣ 4 * M'.factorial := dvd_mul_of_dvd_right hp_dvd_fac 4
    have hsub : 4 * M'.factorial - N = 1 := by
      dsimp [N]
      omega
    have hp_dvd_1 : p ∣ 1 := by
      rw [← hsub]
      exact Nat.dvd_sub hp_dvd_4fac hp_dvd
    exact hp_prime.not_dvd_one hp_dvd_1
  exact ⟨p, hp_gt, hp_prime, hp_mod⟩

private noncomputable def prime3Mod4 : ℕ → ℕ
  | 0 => 3
  | n + 1 => Classical.choose (exists_prime_mod_four_eq_three_gt (prime3Mod4 n))

private lemma prime3Mod4_spec (n : ℕ) :
    (prime3Mod4 n).Prime ∧ prime3Mod4 n % 4 = 3 := by
  cases n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n =>
    have h := Classical.choose_spec (exists_prime_mod_four_eq_three_gt (prime3Mod4 n))
    exact ⟨h.2.1, h.2.2⟩

private lemma prime3Mod4_strictMono : StrictMono prime3Mod4 := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  exact (Classical.choose_spec (exists_prime_mod_four_eq_three_gt (prime3Mod4 n))).1

private lemma not_dvd_sum_sq_of_prime_mod_four {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    {x y : ℤ} (hdvd : (p : ℤ) ∣ x ^ 2 + y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hy_ne
    have hdiv : ((x : ZMod p) / (y : ZMod p)) ^ 2 = (-1 : ZMod p) := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hy_ne)]
      linear_combination hz
    have hpow1 : (((x : ZMod p) / (y : ZMod p)) ^ 2) ^ ((p - 1) / 2) = 1 := by
      have hne0 : (x : ZMod p) / (y : ZMod p) ≠ 0 := by
        intro h0
        rw [h0, zero_pow two_ne_zero] at hdiv
        have h10 : (1 : ZMod p) = 0 := by
          have : (-1 : ZMod p) = 0 := hdiv.symm
          linear_combination -this
        exact one_ne_zero h10
      have hmul : 2 * ((p - 1) / 2) = p - 1 := by omega
      rw [← pow_mul, hmul]
      exact ZMod.pow_card_sub_one_eq_one hne0
    have hodd : Odd ((p - 1) / 2) := by
      rw [Nat.odd_iff]
      omega
    rw [hdiv, hodd.neg_one_pow] at hpow1
    have h2 : (2 : ZMod p) = 0 := by linear_combination -hpow1
    have hp_dvd_2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hp_le_2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd_2
    omega
  have hx0 : (x : ZMod p) = 0 := by
    rw [hy0, zero_pow two_ne_zero, add_zero] at hz
    exact sq_eq_zero_iff.mp hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx0 hy0
  exact ⟨hx0, hy0⟩

private lemma exists_crt_nat (k : ℕ) (a : ℕ → ℤ) :
    ∃ N : ℕ, ∀ i < k, (N : ℤ) ≡ a i [ZMOD ((prime3Mod4 i : ℤ) ^ 2)] := by
  induction k with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨N₀, hN₀⟩ := ih
    let M : ℕ := ∏ i ∈ Finset.range k, (prime3Mod4 i) ^ 2
    have hcop : Nat.Coprime M ((prime3Mod4 k) ^ 2) := by
      refine Nat.Coprime.prod_left fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hne : prime3Mod4 i ≠ prime3Mod4 k := (prime3Mod4_strictMono hik).ne
      exact ((prime3Mod4_spec i).1.coprime_iff_not_dvd.mpr fun hd =>
        hne (((prime3Mod4_spec k).1.eq_one_or_self_of_dvd _ hd).resolve_left
          (prime3Mod4_spec i).1.ne_one)).pow 2 2
    let u : ZMod ((prime3Mod4 k) ^ 2) := (M : ZMod ((prime3Mod4 k) ^ 2))
    have hu : IsUnit u := (ZMod.isUnit_iff_coprime M ((prime3Mod4 k) ^ 2)).mpr hcop
    let t : ℕ := (hu.unit⁻¹ * ((a k - (N₀ : ℤ) : ℤ) : ZMod ((prime3Mod4 k) ^ 2))).val
    refine ⟨N₀ + M * t, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
    · have hdvd : ((prime3Mod4 i : ℤ) ^ 2) ∣ (M : ℤ) := by
        exact_mod_cast Finset.dvd_prod_of_mem (fun j => (prime3Mod4 j) ^ 2)
          (Finset.mem_range.mpr hik)
      have hmod0 : ((M * t : ℕ) : ℤ) ≡ 0 [ZMOD ((prime3Mod4 i : ℤ) ^ 2)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_left hdvd (t : ℤ)
      have hadd := (hN₀ i hik).add hmod0
      simpa using hadd
    · have : NeZero ((prime3Mod4 i) ^ 2) := ⟨pow_ne_zero 2 (prime3Mod4_spec i).1.ne_zero⟩
      rw [show ((prime3Mod4 i : ℤ) ^ 2) = (((prime3Mod4 i ^ 2 : ℕ) : ℤ)) by push_cast; rfl]
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      have ht_val : (t : ZMod ((prime3Mod4 i) ^ 2)) =
          hu.unit⁻¹ * ((a i - (N₀ : ℤ) : ℤ) : ZMod ((prime3Mod4 i) ^ 2)) :=
        ZMod.natCast_zmod_val _
      rw [ht_val]
      have hcancel : (M : ZMod ((prime3Mod4 i) ^ 2)) * ↑(hu.unit⁻¹) = 1 := by
        have hs : u * ↑(hu.unit⁻¹) = 1 := by
          calc
            u * ↑(hu.unit⁻¹) = (hu.unit : ZMod ((prime3Mod4 i) ^ 2)) * ↑(hu.unit⁻¹) := by
              rw [hu.unit_spec]
            _ = 1 := hu.unit.mul_inv
        exact hs
      calc
        (N₀ : ZMod ((prime3Mod4 i) ^ 2)) +
            (M : ZMod ((prime3Mod4 i) ^ 2)) *
              (↑(hu.unit⁻¹) * ((a i - (N₀ : ℤ) : ℤ) : ZMod ((prime3Mod4 i) ^ 2)))
          = (N₀ : ZMod ((prime3Mod4 i) ^ 2)) +
              ((M : ZMod ((prime3Mod4 i) ^ 2)) * ↑(hu.unit⁻¹)) *
                ((a i : ZMod ((prime3Mod4 i) ^ 2)) - (N₀ : ZMod ((prime3Mod4 i) ^ 2))) := by
            push_cast; ring
        _ = (N₀ : ZMod ((prime3Mod4 i) ^ 2)) +
              1 * ((a i : ZMod ((prime3Mod4 i) ^ 2)) - (N₀ : ZMod ((prime3Mod4 i) ^ 2))) := by rw [hcancel]
        _ = (a i : ZMod ((prime3Mod4 i) ^ 2)) := by ring

private lemma value_gaps_proof : ValueGaps := by
  intro L B
  let a : ℕ → ℤ := fun i => (prime3Mod4 i : ℤ) - (i : ℤ)
  obtain ⟨N₀, hN₀⟩ := exists_crt_nat L a
  let M : ℕ := ∏ i ∈ Finset.range L, (prime3Mod4 i) ^ 2
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => pow_pos (prime3Mod4_spec i).1.pos 2
  let N := N₀ + B * M
  refine ⟨N, ?_, fun i x y heq => ?_⟩
  · have hBM : B ≤ B * M := Nat.le_mul_of_pos_right B hM_pos
    omega
  · have hsum_eq : (N : ℤ) + (i.val : ℤ) = x ^ 2 + y ^ 2 := by linarith
    have hN_mod : (N : ℤ) ≡ a i.val [ZMOD ((prime3Mod4 i.val : ℤ) ^ 2)] := by
      have hdvd : ((prime3Mod4 i.val : ℤ) ^ 2) ∣ (M : ℤ) := by
        exact_mod_cast Finset.dvd_prod_of_mem (fun j => (prime3Mod4 j) ^ 2)
          (Finset.mem_range.mpr i.isLt)
      have hmod0 : ((B * M : ℕ) : ℤ) ≡ 0 [ZMOD ((prime3Mod4 i.val : ℤ) ^ 2)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right hdvd (B : ℤ)
      simpa [N] using (hN₀ i.val i.isLt).add hmod0
    have hNi_mod : (N : ℤ) + (i.val : ℤ) ≡ (prime3Mod4 i.val : ℤ)
        [ZMOD ((prime3Mod4 i.val : ℤ) ^ 2)] := by
      have hadd := hN_mod.add_right (i.val : ℤ)
      simpa [a] using hadd
    have hp_dvd_sum : (prime3Mod4 i.val : ℤ) ∣ x ^ 2 + y ^ 2 := by
      rw [← hsum_eq]
      have hdvd_sq : ((prime3Mod4 i.val : ℤ) ^ 2) ∣
          ((N : ℤ) + (i.val : ℤ) - (prime3Mod4 i.val : ℤ)) :=
        Int.modEq_iff_dvd.mp hNi_mod.symm
      have hdvd_p : (prime3Mod4 i.val : ℤ) ∣
          ((N : ℤ) + (i.val : ℤ) - (prime3Mod4 i.val : ℤ)) :=
        dvd_trans (dvd_pow_self _ two_ne_zero) hdvd_sq
      have hdecomp : (N : ℤ) + (i.val : ℤ) =
          ((N : ℤ) + (i.val : ℤ) - (prime3Mod4 i.val : ℤ)) + (prime3Mod4 i.val : ℤ) := by ring
      rw [hdecomp]
      exact dvd_add hdvd_p dvd_rfl
    obtain ⟨hx, hy⟩ := not_dvd_sum_sq_of_prime_mod_four
      (prime3Mod4_spec i.val).1 (prime3Mod4_spec i.val).2 hp_dvd_sum
    have hp2_dvd : ((prime3Mod4 i.val : ℤ) ^ 2) ∣ (N : ℤ) + (i.val : ℤ) := by
      rw [hsum_eq]
      exact dvd_add (pow_dvd_pow_of_dvd hx 2) (pow_dvd_pow_of_dvd hy 2)
    have hdvd_diff : ((prime3Mod4 i.val : ℤ) ^ 2) ∣
        ((N : ℤ) + (i.val : ℤ) - (prime3Mod4 i.val : ℤ)) :=
      Int.modEq_iff_dvd.mp hNi_mod.symm
    have hp2_dvd_p : ((prime3Mod4 i.val : ℤ) ^ 2) ∣ (prime3Mod4 i.val : ℤ) := by
      have hsub := dvd_sub hp2_dvd hdvd_diff
      have hring : ((N : ℤ) + (i.val : ℤ)) - ((N : ℤ) + (i.val : ℤ) - (prime3Mod4 i.val : ℤ)) =
          (prime3Mod4 i.val : ℤ) := by ring
      rwa [hring] at hsub
    have hp_ge3 : 3 ≤ prime3Mod4 i.val := by
      have hp_m := (prime3Mod4_spec i.val).2
      omega
    have hle := Int.le_of_dvd (by positivity) hp2_dvd_p
    nlinarith

/-! ### Part 2: `LocalBound` -/

private def blk (q : ℕ) {k : ℕ} (u : Fin k → ℤ) : Fin k → ℤ :=
  fun j => u j / (q : ℤ)

private def res (q : ℕ) (hq : 0 < q) {k : ℕ} (u : Fin k → ℤ) : Fin k → Fin q :=
  fun j => ⟨(u j % (q : ℤ)).toNat, by
    have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
    have hlt := Int.emod_lt_of_pos (u j) hqZ
    have hnn := Int.emod_nonneg (u j) hqZ.ne'
    omega⟩

private def cubePt (q : ℕ) {k : ℕ} (a : Fin k → ℤ) (r : Fin k → Fin q) : Fin k → ℤ :=
  fun j => (q : ℤ) * a j + (r j : ℤ)

private lemma cubePt_blk {q : ℕ} (hq : 0 < q) {k : ℕ} (a : Fin k → ℤ) (r : Fin k → Fin q) :
    blk q (cubePt q a r) = a := by
  ext j
  dsimp [blk, cubePt]
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hr0 : (0 : ℤ) ≤ (r j : ℤ) := Int.natCast_nonneg _
  have hrq : (r j : ℤ) < (q : ℤ) := by exact_mod_cast (r j).isLt
  rw [Int.add_ediv_of_dvd_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hqZ.ne',
    Int.ediv_eq_zero_of_lt hr0 hrq, add_zero]

private lemma cubePt_res {q : ℕ} (hq : 0 < q) {k : ℕ} (a : Fin k → ℤ) (r : Fin k → Fin q) :
    res q hq (cubePt q a r) = r := by
  ext j
  dsimp [res, cubePt]
  have hrq : (r j : ℤ) < (q : ℤ) := by exact_mod_cast (r j).isLt
  have hmod : ((q : ℤ) * a j + (r j : ℤ)) % (q : ℤ) = (r j : ℤ) := by
    rw [Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hrq]
  rw [hmod]
  simp

private lemma blk_cubePt_res {q : ℕ} (hq : 0 < q) {k : ℕ} (u : Fin k → ℤ) :
    cubePt q (blk q u) (res q hq u) = u := by
  ext j
  dsimp [cubePt, blk, res]
  have hnn : 0 ≤ u j % (q : ℤ) := Int.emod_nonneg _ (Int.natCast_pos.mpr hq).ne'
  rw [Int.toNat_of_nonneg hnn]
  exact Int.mul_ediv_add_emod (u j) (q : ℤ)

private lemma eval_mod_cubePt {k q : ℕ} (hq : 0 < q) (P : MvPolynomial (Fin k) ℤ)
    (a : Fin k → ℤ) (r : Fin k → Fin q) :
    MvPolynomial.eval (cubePt q a r) P % (q : ℤ) =
      MvPolynomial.eval (fun j => (r j : ℤ)) P % (q : ℤ) := by
  have : NeZero q := ⟨hq.ne'⟩
  have heq_zmod :
      ((MvPolynomial.eval (cubePt q a r) P : ℤ) : ZMod q) =
        ((MvPolynomial.eval (fun j => (r j : ℤ)) P : ℤ) : ZMod q) := by
    let f := Int.castRingHom (ZMod q)
    change f (MvPolynomial.eval₂ (RingHom.id ℤ) (cubePt q a r) P) =
      f (MvPolynomial.eval₂ (RingHom.id ℤ) (fun j => (r j : ℤ)) P)
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    ext j
    dsimp [f, Function.comp, cubePt]
    push_cast
    simp
  have hmeq : MvPolynomial.eval (cubePt q a r) P ≡
      MvPolynomial.eval (fun j => (r j : ℤ)) P [ZMOD (q : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ q).mp heq_zmod
  exact hmeq

private lemma cube_discrepancy_le {q k ν g m : ℕ} (hν : ν ≤ q ^ k) (hgν : g ≤ ν)
    (hmg : m - g ≤ q ^ k - ν) (hgm : g ≤ m) :
    |((q : ℤ) ^ k) * (g : ℤ) - (ν : ℤ) * (m : ℤ)| ≤
      ((q : ℤ) ^ k) * ((min ν (q ^ k - ν) : ℕ) : ℤ) := by
  have h1 : ((q : ℤ) ^ k) * (g : ℤ) - (ν : ℤ) * (m : ℤ) =
      ((q : ℤ) ^ k - (ν : ℤ)) * (g : ℤ) - (ν : ℤ) * ((m : ℤ) - (g : ℤ)) := by ring
  have hq_sub : (0 : ℤ) ≤ (q : ℤ) ^ k - (ν : ℤ) := by
    have : (ν : ℤ) ≤ (q : ℤ) ^ k := by exact_mod_cast hν
    linarith
  have hmgZ : (0 : ℤ) ≤ (m : ℤ) - (g : ℤ) := by
    have : (g : ℤ) ≤ (m : ℤ) := by exact_mod_cast hgm
    linarith
  have hmg_le : (m : ℤ) - (g : ℤ) ≤ (q : ℤ) ^ k - (ν : ℤ) := by
    have hm1 : ((m - g : ℕ) : ℤ) = (m : ℤ) - (g : ℤ) := Int.ofNat_sub hgm
    have hm2 : ((q ^ k - ν : ℕ) : ℤ) = (q : ℤ) ^ k - (ν : ℤ) := by
      rw [Int.ofNat_sub hν]
      push_cast
      rfl
    have hle : ((m - g : ℕ) : ℤ) ≤ ((q ^ k - ν : ℕ) : ℤ) := Int.ofNat_le.mpr hmg
    linarith
  have hgZ : (g : ℤ) ≤ (ν : ℤ) := Int.ofNat_le.mpr hgν
  have hub : ((q : ℤ) ^ k) * (g : ℤ) - (ν : ℤ) * (m : ℤ) ≤
      (ν : ℤ) * ((q : ℤ) ^ k - (ν : ℤ)) := by
    rw [h1]
    nlinarith
  have hlb : -((ν : ℤ) * ((q : ℤ) ^ k - (ν : ℤ))) ≤
      ((q : ℤ) ^ k) * (g : ℤ) - (ν : ℤ) * (m : ℤ) := by
    rw [h1]
    nlinarith
  have habs : |((q : ℤ) ^ k) * (g : ℤ) - (ν : ℤ) * (m : ℤ)| ≤
      (ν : ℤ) * ((q : ℤ) ^ k - (ν : ℤ)) := abs_le.mpr ⟨hlb, hub⟩
  have hmin : (ν : ℤ) * ((q : ℤ) ^ k - (ν : ℤ)) ≤
      ((q : ℤ) ^ k) * ((min ν (q ^ k - ν) : ℕ) : ℤ) := by
    rcases le_total ν (q ^ k - ν) with h | h
    · rw [min_eq_left h]
      have hle : (q : ℤ) ^ k - (ν : ℤ) ≤ (q : ℤ) ^ k := by linarith
      rw [mul_comm ((q : ℤ) ^ k)]
      exact mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg _)
    · rw [min_eq_right h]
      rw [Int.ofNat_sub hν]
      push_cast
      have hle : (ν : ℤ) ≤ (q : ℤ) ^ k := by exact_mod_cast hν
      exact mul_le_mul_of_nonneg_right hle hq_sub
  exact le_trans habs hmin

private lemma two_block_split {M : ℤ} (_hM : 0 ≤ M) {x y : ℤ}
    (hxy_div : x / 2 = y / 2) (hx : -M ≤ x ∧ x ≤ M) (hy : ¬ (-M ≤ y ∧ y ≤ M)) :
    (M % 2 = 0 ∧ x / 2 = M / 2) ∨ (M % 2 = 1 ∧ x / 2 = (-M - 1) / 2) := by
  have hx_lo : 2 * (x / 2) ≤ x := by omega
  have hx_hi : x ≤ 2 * (x / 2) + 1 := by omega
  have hy_lo : 2 * (y / 2) ≤ y := by omega
  have hy_hi : y ≤ 2 * (y / 2) + 1 := by omega
  rw [← hxy_div] at hy_lo hy_hi
  rcases Int.emod_two_eq_zero_or_one M with hm0 | hm1
  · left
    refine ⟨hm0, ?_⟩
    rcases not_and_or.mp hy with hy1 | hy2
    · omega
    · omega
  · right
    refine ⟨hm1, ?_⟩
    rcases not_and_or.mp hy with hy1 | hy2
    · omega
    · omega

private lemma ediv_eq_of_mul_le_lt {z b q : ℤ} (hq : 0 < q)
    (hlo : q * b ≤ z) (hhi : z < q * (b + 1)) : z / q = b := by
  have h1 : z = q * b + (z - q * b) := by ring
  have hr0 : 0 ≤ z - q * b := by linarith
  have hrq : z - q * b < q := by linarith
  rw [h1, Int.add_ediv_of_dvd_left (dvd_mul_right q b), Int.mul_ediv_cancel_left _ hq.ne',
    Int.ediv_eq_zero_of_lt hr0 hrq, add_zero]

private lemma partial_block_cases {q : ℕ} (hq : 2 ≤ q) {M : ℤ} (hM : 0 ≤ M) {x y : ℤ}
    (hxy_div : x / (q : ℤ) = y / (q : ℤ)) (hx : -M ≤ x ∧ x ≤ M)
    (hy : ¬ (-M ≤ y ∧ y ≤ M)) :
    (q = 2 ∧ x / 2 = if M % 2 = 0 then M / 2 else (-M - 1) / 2) ∨
      (3 ≤ q ∧ (x / (q : ℤ) = M / (q : ℤ) ∨ x / (q : ℤ) = (-M - 1) / (q : ℤ))) := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hq3
  · left
    refine ⟨rfl, ?_⟩
    rcases two_block_split hM hxy_div hx hy with ⟨hm0, h⟩ | ⟨hm1, h⟩
    · simp [hm0, h]
    · have hne : M % 2 ≠ 0 := by omega
      simp [hne, h]
  · right
    refine ⟨hq3, ?_⟩
    have hqZ : (0 : ℤ) < (q : ℤ) := by omega
    have hx_lo : (q : ℤ) * (x / (q : ℤ)) ≤ x := by
      have h := Int.mul_ediv_add_emod x (q : ℤ)
      have hm := Int.emod_nonneg x hqZ.ne'
      linarith
    have hx_hi : x ≤ (q : ℤ) * (x / (q : ℤ)) + ((q : ℤ) - 1) := by
      have h := Int.mul_ediv_add_emod x (q : ℤ)
      have hm := Int.emod_lt_of_pos x hqZ
      linarith
    have hy_lo : (q : ℤ) * (x / (q : ℤ)) ≤ y := by
      rw [hxy_div]
      have h := Int.mul_ediv_add_emod y (q : ℤ)
      have hm := Int.emod_nonneg y hqZ.ne'
      linarith
    have hy_hi : y ≤ (q : ℤ) * (x / (q : ℤ)) + ((q : ℤ) - 1) := by
      rw [hxy_div]
      have h := Int.mul_ediv_add_emod y (q : ℤ)
      have hm := Int.emod_lt_of_pos y hqZ
      linarith
    rcases not_and_or.mp hy with hy1 | hy2
    · right
      have hd1 : (q : ℤ) * (x / (q : ℤ)) ≤ -M - 1 := by omega
      have hd2 : -M - 1 < (q : ℤ) * (x / (q : ℤ) + 1) := by linarith
      exact (ediv_eq_of_mul_le_lt hqZ hd1 hd2).symm
    · left
      have hd1 : (q : ℤ) * (x / (q : ℤ)) ≤ M := by linarith
      have hd2 : M < (q : ℤ) * (x / (q : ℤ) + 1) := by linarith
      exact (ediv_eq_of_mul_le_lt hqZ hd1 hd2).symm

private lemma local_bound_proof : LocalBound := by
  classical
  intro k R q hk hq P S good ν T
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let cube : (Fin (k' + 1) → ℤ) → Finset (Fin (k' + 1) → ℤ) := fun a =>
    Finset.univ.image (cubePt q a)
  have hcube_inj : ∀ a : Fin (k' + 1) → ℤ, Function.Injective (cubePt q a) := by
    intro a r₁ r₂ h
    have hr := congrArg (res q hq) h
    simpa [cubePt_res] using hr
  have hcube_card : ∀ a : Fin (k' + 1) → ℤ, (cube a).card = q ^ (k' + 1) := by
    intro a
    rw [Finset.card_image_of_injective _ (hcube_inj a), Finset.card_univ, Fintype.card_fun]
    simp only [Fintype.card_fin]
  have hcube_good_card : ∀ a : Fin (k' + 1) → ℤ, ((cube a).filter good).card = ν := by
    intro a
    dsimp [ν]
    refine Finset.card_bij (fun u hu => res q hq u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      obtain ⟨hu_cube, hu_good⟩ := hu
      rw [Finset.mem_image] at hu_cube
      obtain ⟨r, _, rfl⟩ := hu_cube
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [cubePt_res]
      dsimp [good] at hu_good
      rwa [eval_mod_cubePt hq] at hu_good
    · intro u₁ hu₁ u₂ hu₂ hres
      have h1 := Finset.mem_image.mp (Finset.mem_filter.mp hu₁).1
      have h2 := Finset.mem_image.mp (Finset.mem_filter.mp hu₂).1
      obtain ⟨r₁, _, rfl⟩ := h1
      obtain ⟨r₂, _, rfl⟩ := h2
      rw [cubePt_res, cubePt_res] at hres
      rw [hres]
    · intro r hr
      rw [Finset.mem_filter] at hr
      refine ⟨cubePt q a r, ?_, cubePt_res hq a r⟩
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨r, Finset.mem_univ r, rfl⟩, ?_⟩
      dsimp [good]
      rw [eval_mod_cubePt hq]
      exact hr.2
  have hν_le : ν ≤ q ^ (k' + 1) := by
    rw [← hcube_card (fun _ => 0), ← hcube_good_card (fun _ => 0)]
    exact Finset.card_filter_le _ _
  let Blocks : Finset (Fin (k' + 1) → ℤ) := T.image (blk q)
  have hT_part : T = Blocks.biUnion (fun a => T ∩ cube a) := by
    ext u
    simp only [Finset.mem_biUnion, Blocks, Finset.mem_image, Finset.mem_inter]
    constructor
    · intro hu
      refine ⟨blk q u, ⟨u, hu, rfl⟩, hu, Finset.mem_image.mpr ⟨res q hq u, Finset.mem_univ _, ?_⟩⟩
      exact blk_cubePt_res hq u
    · rintro ⟨a, _, hu, _⟩
      exact hu
  have hpart_disj : (Blocks : Set (Fin (k' + 1) → ℤ)).PairwiseDisjoint (fun a => T ∩ cube a) := by
    intro a₁ _ a₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hc1 := Finset.mem_image.mp (Finset.mem_inter.mp hu₁).2
    have hc2 := Finset.mem_image.mp (Finset.mem_inter.mp hu₂).2
    obtain ⟨r₁, _, rfl⟩ := hc1
    obtain ⟨r₂, _, heq⟩ := hc2
    apply hne
    have hblk := congrArg (blk q) heq
    rw [cubePt_blk hq, cubePt_blk hq] at hblk
    exact hblk.symm
  have hT_card : T.card = ∑ a ∈ Blocks, (T ∩ cube a).card := by
    conv_lhs => rw [hT_part]
    exact Finset.card_biUnion hpart_disj
  have hTgood_part : T.filter good = Blocks.biUnion (fun a => (T ∩ cube a).filter good) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, Blocks, Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨hu, hgu⟩
      refine ⟨blk q u, ⟨u, hu, rfl⟩, ⟨hu, ?_⟩, hgu⟩
      exact Finset.mem_image.mpr ⟨res q hq u, Finset.mem_univ _, blk_cubePt_res hq u⟩
    · rintro ⟨a, _, ⟨hu, _⟩, hgu⟩
      exact ⟨hu, hgu⟩
  have hgood_disj : (Blocks : Set (Fin (k' + 1) → ℤ)).PairwiseDisjoint
      (fun a => (T ∩ cube a).filter good) := by
    intro a₁ ha₁ a₂ ha₂ hne
    exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (hpart_disj ha₁ ha₂ hne))
  have hTgood_card : (T.filter good).card = ∑ a ∈ Blocks, ((T ∩ cube a).filter good).card := by
    conv_lhs => rw [hTgood_part]
    exact Finset.card_biUnion hgood_disj
  let disc : (Fin (k' + 1) → ℤ) → ℤ := fun a =>
    (q : ℤ) ^ (k' + 1) * (((T ∩ cube a).filter good).card : ℤ) -
      (ν : ℤ) * ((T ∩ cube a).card : ℤ)
  have hsum_disc :
      (q : ℤ) ^ (k' + 1) * ((T.filter good).card : ℤ) - (ν : ℤ) * (T.card : ℤ) =
        ∑ a ∈ Blocks, disc a := by
    rw [hTgood_card, hT_card]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let Bdry : Finset (Fin (k' + 1) → ℤ) := Blocks.filter (fun a => ¬ cube a ⊆ T)
  have hsplit : ∑ a ∈ Blocks, disc a = ∑ a ∈ Bdry, disc a := by
    rw [← Finset.sum_filter_add_sum_filter_not Blocks (fun a => ¬ cube a ⊆ T)]
    have hzero : ∑ a ∈ Blocks.filter (fun a => ¬ ¬ cube a ⊆ T), disc a = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hsub : cube a ⊆ T := by simpa using (Finset.mem_filter.mp ha).2
      have hinter : T ∩ cube a = cube a := Finset.inter_eq_right.mpr hsub
      dsimp [disc]
      rw [hinter, hcube_card a, hcube_good_card a]
      push_cast
      ring
    rw [hzero, add_zero]
  have hdisc_le : ∀ a ∈ Bdry,
      |disc a| ≤ (q : ℤ) ^ (k' + 1) * ((min ν (q ^ (k' + 1) - ν) : ℕ) : ℤ) := by
    intro a _
    have hgν : ((T ∩ cube a).filter good).card ≤ ν := by
      rw [← hcube_good_card a]
      exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right)
    have hmg : (T ∩ cube a).card - ((T ∩ cube a).filter good).card ≤ q ^ (k' + 1) - ν := by
      have hcompl1 : (T ∩ cube a).card - ((T ∩ cube a).filter good).card =
          ((T ∩ cube a).filter (fun u => ¬ good u)).card := by
        have hs := Finset.card_filter_add_card_filter_not (s := T ∩ cube a) (p := good)
        omega
      have hcompl2 : q ^ (k' + 1) - ν = ((cube a).filter (fun u => ¬ good u)).card := by
        have hs := Finset.card_filter_add_card_filter_not (s := cube a) (p := good)
        rw [hcube_card a, hcube_good_card a] at hs
        exact Nat.sub_eq_of_eq_add (by linarith [hs])
      rw [hcompl1, hcompl2]
      exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right)
    exact cube_discrepancy_le hν_le hgν hmg (Finset.card_filter_le _ _)
  have hsum_abs : |∑ a ∈ Bdry, disc a| ≤
      (q : ℤ) ^ (k' + 1) * ((min ν (q ^ (k' + 1) - ν) : ℕ) : ℤ) * (Bdry.card : ℤ) := by
    calc
      |∑ a ∈ Bdry, disc a| ≤ ∑ a ∈ Bdry, |disc a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Bdry, ((q : ℤ) ^ (k' + 1) * ((min ν (q ^ (k' + 1) - ν) : ℕ) : ℤ)) :=
          Finset.sum_le_sum fun a ha => hdisc_le a ha
      _ = (q : ℤ) ^ (k' + 1) * ((min ν (q ^ (k' + 1) - ν) : ℕ) : ℤ) * (Bdry.card : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hBdry_card : (Bdry.card : ℤ) ≤
      ((k' + 1 : ℕ) : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1) ^ k' := by
    rcases Nat.eq_or_lt_of_le hq with rfl | hq2
    · have hB0 : Bdry = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        have haB : a ∈ Blocks := (Finset.mem_filter.mp ha).1
        have hnsub : ¬ cube a ⊆ T := (Finset.mem_filter.mp ha).2
        obtain ⟨u, huT, rfl⟩ := Finset.mem_image.mp haB
        have hcube1 : cube (blk 1 u) = {u} := by
          ext v
          simp only [cube, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨r, rfl⟩
            ext j
            have hr0 : (r j : Fin 1) = 0 := Subsingleton.elim _ _
            simp [cubePt, blk, hr0]
          · rintro rfl
            exact ⟨fun _ => 0, by ext j; simp [cubePt, blk]⟩
        rw [hcube1] at hnsub
        exact hnsub (Finset.singleton_subset_iff.mpr huT)
      rw [hB0, Finset.card_empty]
      simp
    · let Target : Finset (Fin (k' + 1) × (Fin k' → ℤ) × Fin (q - 1)) :=
        Finset.univ.product
          ((Fintype.piFinset fun _ : Fin k' => Finset.Icc (-(R : ℤ)) R).product Finset.univ)
      have hTarget_card : Target.card = (k' + 1) * (2 * R + 1) ^ k' * (q - 1) := by
        dsimp [Target]
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Finset.card_univ, Fintype.card_fin, Fintype.card_piFinset]
        have hIcc : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by
          rw [Int.card_Icc]
          omega
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hIcc]
        ring
      let otherAt (j : Fin (k' + 1)) (other : Fin k' → ℤ) (i : Fin (k' + 1)) : ℤ :=
        if hij : i = j then 0
        else if hlt : i.1 < j.1 then other ⟨i.1, by omega⟩
        else other ⟨i.1 - 1, by omega⟩
      let MOf (j : Fin (k' + 1)) (other : Fin k' → ℤ) : ℤ :=
        (Nat.sqrt ((R : ℤ) ^ 2 - ∑ i ∈ Finset.univ.erase j, (otherAt j other i) ^ 2).toNat : ℤ)
      let reconstruct : Fin (k' + 1) × (Fin k' → ℤ) × Fin (q - 1) → (Fin (k' + 1) → ℤ) :=
        fun ⟨j, other, choice⟩ i =>
          if i = j then
            let M := MOf j other
            if q = 2 then (if M % 2 = 0 then M / 2 else (-M - 1) / 2)
            else (if choice.1 = 0 then M / (q : ℤ) else (-M - 1) / (q : ℤ))
          else otherAt j other i / (q : ℤ)
      have hBdry_sub : Bdry ⊆ Target.image reconstruct := by
        intro a ha
        have haB : a ∈ Blocks := (Finset.mem_filter.mp ha).1
        have hnsub : ¬ cube a ⊆ T := (Finset.mem_filter.mp ha).2
        obtain ⟨u, huT, rfl⟩ := Finset.mem_image.mp haB
        obtain ⟨v, hv_cube, hvT⟩ := Finset.not_subset.mp hnsub
        let w : ℕ → (Fin (k' + 1) → ℤ) := fun t i => if i.1 < t then v i else u i
        have hw0 : w 0 = u := by ext i; simp [w]
        have hwk : w (k' + 1) = v := by ext i; simp [w, i.isLt]
        have hw_cube : ∀ t ≤ k' + 1, w t ∈ cube (blk q u) := by
          intro t _
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hv_cube
          refine Finset.mem_image.mpr ⟨fun i => if i.1 < t then r i else res q hq u i,
            Finset.mem_univ _, ?_⟩
          ext i
          dsimp [cubePt, w]
          by_cases hi : i.1 < t
          · simp only [hi, ↓reduceIte]
            exact congrFun hr i
          · simp only [hi, ↓reduceIte]
            exact congrFun (blk_cubePt_res hq u) i
        have hex : ∃ j : Fin (k' + 1), w j.1 ∈ T ∧ w (j.1 + 1) ∉ T := by
          by_contra hno
          push Not at hno
          have hall : ∀ t ≤ k' + 1, w t ∈ T := by
            intro t ht
            induction t with
            | zero => rwa [hw0]
            | succ t ih => exact hno ⟨t, ht⟩ (ih (Nat.le_of_lt ht))
          exact hvT (by simpa [hwk] using hall (k' + 1) le_rfl)
        let j : Fin (k' + 1) := hex.choose
        have hj_spec := hex.choose_spec
        let x := w j.1
        let y := w (j.1 + 1)
        have hxT : x ∈ T := hj_spec.1
        have hyT : y ∉ T := hj_spec.2
        have hxy_eq : ∀ i : Fin (k' + 1), i ≠ j → x i = y i := by
          intro i hij
          dsimp [x, y, w]
          have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          have h1 : i.1 < j.1 ↔ i.1 < j.1 + 1 := by omega
          simp [h1]
        have hx_box : ∀ i : Fin (k' + 1), x i ∈ Finset.Icc (-(R : ℤ)) R :=
          fun i => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hxT).1 i
        let other : Fin k' → ℤ := fun s => x (j.succAbove s)
        have hother_eq : ∀ i : Fin (k' + 1), i ≠ j → otherAt j other i = x i := by
          intro i hij
          dsimp [otherAt, other]
          rw [dif_neg hij]
          by_cases hlt : i.1 < j.1
          · rw [dif_pos hlt]
            congr 1
            have hcs : (⟨i.1, by omega⟩ : Fin k').castSucc < j :=
              Fin.lt_def.mpr (by simpa using hlt)
            rw [Fin.succAbove_of_castSucc_lt _ _ hcs]
            ext; rfl
          · rw [dif_neg hlt]
            congr 1
            have hgt : j.1 < i.1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
              (fun h => hij (Fin.ext h.symm))
            have hle : j ≤ (⟨i.1 - 1, by omega⟩ : Fin k').castSucc :=
              Fin.le_def.mpr (by simp; omega)
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            ext; simp; omega
        have hsum_other_eq : ∑ i ∈ Finset.univ.erase j, (otherAt j other i) ^ 2 =
            ∑ i ∈ Finset.univ.erase j, (x i) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hother_eq i (Finset.mem_erase.mp hi).1]
        have hsum_other : ∑ i ∈ Finset.univ.erase j, (x i) ^ 2 ≤ (R : ℤ) ^ 2 := by
          have hle := (Finset.mem_filter.mp hxT).2
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => sq_nonneg _) hle
        let R_rem : ℤ := (R : ℤ) ^ 2 - ∑ i ∈ Finset.univ.erase j, (x i) ^ 2
        have hR_rem_nn : 0 ≤ R_rem := by linarith
        let Mnat : ℕ := Nat.sqrt R_rem.toNat
        let M : ℤ := (Mnat : ℤ)
        have hM_eq : MOf j other = M := by
          dsimp [MOf, M, Mnat, R_rem]
          rw [hsum_other_eq]
        have hM_nn : 0 ≤ M := Int.natCast_nonneg _
        have hM_iff : ∀ z : ℤ,
            (Function.update x j z ∈ T ↔ -M ≤ z ∧ z ≤ M) := by
          intro z
          have hsum_upd : ∑ i : Fin (k' + 1), (Function.update x j z i) ^ 2 =
              z ^ 2 + ∑ i ∈ Finset.univ.erase j, (x i) ^ 2 := by
            rw [← Finset.add_sum_erase Finset.univ (fun i => (Function.update x j z i) ^ 2)
              (Finset.mem_univ j)]
            simp only [Function.update_self]
            congr 1
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
          have hM_sq : M ^ 2 ≤ R_rem ∧ R_rem < (M + 1) ^ 2 := by
            have h1 : Mnat ^ 2 ≤ R_rem.toNat := by
              rw [sq]
              exact Nat.sqrt_le _
            have h2 : R_rem.toNat < (Mnat + 1) ^ 2 := by
              rw [sq]
              exact Nat.lt_succ_sqrt _
            have hto : (R_rem.toNat : ℤ) = R_rem := Int.toNat_of_nonneg hR_rem_nn
            have h1Z : M ^ 2 ≤ (R_rem.toNat : ℤ) := by dsimp [M]; exact_mod_cast h1
            have h2Z : (R_rem.toNat : ℤ) < (M + 1) ^ 2 := by dsimp [M]; exact_mod_cast h2
            exact ⟨by linarith, by linarith⟩
          have hz_sq_iff : z ^ 2 ≤ R_rem ↔ -M ≤ z ∧ z ≤ M := by
            have hz_abs : z ^ 2 ≤ R_rem ↔ |z| ≤ M := by
              rw [← sq_abs z]
              constructor
              · intro hz2
                by_contra hlt
                have hge : M + 1 ≤ |z| := by omega
                have hsq1 : (M + 1) ^ 2 ≤ |z| ^ 2 := by nlinarith [abs_nonneg z]
                linarith
              · intro hzM
                nlinarith [abs_nonneg z]
            rw [hz_abs, abs_le]
          constructor
          · intro hmem
            have hle := (Finset.mem_filter.mp hmem).2
            rw [hsum_upd] at hle
            exact hz_sq_iff.mp (by linarith)
          · intro hzM
            have hz2 := hz_sq_iff.mpr hzM
            dsimp only [T, ball]
            rw [Finset.mem_filter]
            refine ⟨?_, ?_⟩
            · rw [Fintype.mem_piFinset]
              intro i
              by_cases hij : i = j
              · subst hij
                simp only [Function.update_self]
                have hM_le_R : M ≤ R := by
                  have hR2 : M ^ 2 ≤ (R : ℤ) ^ 2 := by
                    have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase j, (x i) ^ 2 :=
                      Finset.sum_nonneg fun _ _ => sq_nonneg _
                    linarith
                  nlinarith [Int.natCast_nonneg R]
                rw [Finset.mem_Icc]
                omega
              · rw [Function.update_of_ne hij]
                exact hx_box i
            · rw [hsum_upd]
              linarith
        have hx_upd : Function.update x j (x j) = x := Function.update_eq_self j x
        have hy_upd : Function.update x j (y j) = y := by
          ext i
          by_cases hij : i = j
          · subst hij; simp
          · rw [Function.update_of_ne hij, hxy_eq i hij]
        have hxM : -M ≤ x j ∧ x j ≤ M := (hM_iff (x j)).mp (by rwa [hx_upd])
        have hyM : ¬ (-M ≤ y j ∧ y j ≤ M) := by
          intro h
          have hmem := (hM_iff (y j)).mpr h
          rw [hy_upd] at hmem
          exact hyT hmem
        have hx_blk : ∀ i : Fin (k' + 1), x i / (q : ℤ) = blk q u i := by
          intro i
          obtain ⟨rx, _, hrx⟩ := Finset.mem_image.mp (hw_cube j.1 (Nat.le_of_lt j.isLt))
          have hblk_eq : blk q (w j.1) = blk q u := by
            rw [← hrx, cubePt_blk hq]
          exact congrFun hblk_eq i
        have hxy_div : x j / (q : ℤ) = y j / (q : ℤ) := by
          obtain ⟨ry, _, hry⟩ := Finset.mem_image.mp (hw_cube (j.1 + 1) j.isLt)
          have hblk_eq : blk q (w (j.1 + 1)) = blk q u := by
            rw [← hry, cubePt_blk hq]
          have hy_blk := congrFun hblk_eq j
          change x j / (q : ℤ) = blk q (w (j.1 + 1)) j
          rw [hx_blk j, hy_blk]
        have hcases := partial_block_cases hq2 hM_nn hxy_div hxM hyM
        let choice : Fin (q - 1) :=
          if hq2' : q = 2 then ⟨0, by omega⟩
          else if x j / (q : ℤ) = M / (q : ℤ) then ⟨0, by omega⟩
          else ⟨1, by omega⟩
        refine Finset.mem_image.mpr ⟨(j, other, choice), ?_, ?_⟩
        · dsimp [Target]
          refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
          rw [Fintype.mem_piFinset]
          intro s
          exact hx_box _
        · ext i
          dsimp [reconstruct]
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl, hM_eq, ← hx_blk j]
            rcases hcases with ⟨rfl, h2⟩ | ⟨hq3, h3⟩
            · simp [h2]
            · have hne2 : q ≠ 2 := by omega
              rw [if_neg hne2]
              by_cases heq : x j / (q : ℤ) = M / (q : ℤ)
              · simp [choice, dif_neg hne2, heq]
              · simp [choice, dif_neg hne2, if_neg heq]
                rcases h3 with h3a | h3b
                · exact absurd h3a heq
                · exact h3b.symm
          · rw [if_neg hij, hother_eq i hij, hx_blk i]
      have hcard_le : Bdry.card ≤ Target.card :=
        le_trans (Finset.card_le_card hBdry_sub) Finset.card_image_le
      rw [hTarget_card] at hcard_le
      have hcardZ : (Bdry.card : ℤ) ≤ (((k' + 1) * (2 * R + 1) ^ k' * (q - 1) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hcard_le
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Int.ofNat_sub (by omega)
      push_cast at hcardZ
      rw [hq1] at hcardZ
      calc
        (Bdry.card : ℤ) ≤ ((k' : ℤ) + 1) * (2 * (R : ℤ) + 1) ^ k' * ((q : ℤ) - 1) := hcardZ
        _ = ((k' + 1 : ℕ) : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1) ^ k' := by
            push_cast
            ring
  rw [hsum_disc, hsplit]
  have hnonneg : 0 ≤ (q : ℤ) ^ (k' + 1) * ((min ν (q ^ (k' + 1) - ν) : ℕ) : ℤ) :=
    mul_nonneg (pow_nonneg (Int.natCast_nonneg q) _) (Int.natCast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hBdry_card hnonneg
  calc
    |∑ a ∈ Bdry, disc a|
      ≤ (q : ℤ) ^ (k' + 1) * ((min ν (q ^ (k' + 1) - ν) : ℕ) : ℤ) * (Bdry.card : ℤ) := hsum_abs
    _ ≤ (q : ℤ) ^ (k' + 1) * ((min ν (q ^ (k' + 1) - ν) : ℕ) : ℤ) *
          (((k' + 1 : ℕ) : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1) ^ k') := hmul
    _ = (q : ℤ) ^ k'.succ * ((min ν (q ^ k'.succ - ν) : ℕ) : ℤ) *
          (k'.succ : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1) ^ (k'.succ - 1) := by
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        ring

private theorem all_props : LocalBound ∧ ValueGaps :=
  ⟨local_bound_proof, value_gaps_proof⟩

end OMA.P_mo_259626

theorem OMA.solution : type_of% @OMA.S_mo_259626.main :=
  OMA.P_mo_259626.all_props
